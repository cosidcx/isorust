"""Locate one reviewed caller and its loader relocation in a frame release image."""
import struct

from release_gate import mapped_offset, program_headers, require


def loader_relocations(image, headers):
    dynamic = [p for p in headers if p.kind == 2]  # PT_DYNAMIC
    require(len(dynamic) == 1, "expected one PT_DYNAMIC segment")
    p, = dynamic
    start = mapped_offset(image, headers, p.addr, p.filesz, 6)
    require(start == p.offset and p.filesz % 16 == 0, "invalid PT_DYNAMIC mapping")
    tags = {}
    for tag, value in struct.iter_unpack("<QQ", image[start:start+p.filesz]):
        if tag == 0:
            break
        tags.setdefault(tag, []).append(value)
    else:
        raise ValueError("unterminated PT_DYNAMIC")

    def one(tag):
        values = tags.get(tag, [])
        require(len(values) == 1, f"missing or repeated dynamic tag {tag}")
        return values[0]

    # Both tables used by this PIE carry Elf64_Rela. No REL or packed RELR stream.
    require(not tags.keys() & {17, 18, 19, 35, 36, 37}, "unsupported loader relocation stream")
    require(one(9) == 24 and one(20) == 7, "expected ELF64 RELA and PLT RELA")
    for addr, size in ((one(7), one(8)), (one(23), one(2))):
        require(size % 24 == 0, "partial relocation record")
        off = mapped_offset(image, headers, addr, size, 4)
        for i in range(off, off + size, 24):
            yield i, struct.unpack_from("<QQq", image, i)


def locate(image, layout):
    headers = program_headers(image)
    site, size = layout["caller_rva"], layout["caller_size"]
    start = mapped_offset(image, headers, site, size, 5)
    code = image[start:start+size]
    # The review selected a contiguous argument transfer and call within main.
    # Propose its slot. The Lean handoff checks both this code and the raw Rela.
    require(code[:6] == bytes.fromhex("4c89f2 4c89e1"), "unexpected slice register moves")
    if size == 12 and code[6:8] == bytes.fromhex("ff15"):
        after_load, disp = site + 12, code[8:12]
    elif size == 15 and code[6:9] == bytes.fromhex("488b2d") and code[13:] == bytes.fromhex("ffd5"):
        after_load, disp = site + 13, code[9:13]
    else:
        raise ValueError("unsupported caller sequence")
    slot = after_load + int.from_bytes(disp, "little", signed=True)
    mapped_offset(image, headers, slot, 8, 6)
    require(any(p.kind == 0x6474e552 and p.addr <= slot and slot + 8 <= p.addr + p.memsz
                for p in headers), "GOT slot outside GNU_RELRO")
    hits = [(i, row) for i, row in loader_relocations(image, headers) if abs(row[0] - slot) < 8]
    require(len(hits) == 1 and hits[0][1] == (slot, 8, layout["entry"]),
            "caller needs one symbol-free R_X86_64_RELATIVE relocation to the certified entry")
    return dict(caller_rva=site, caller_size=size, caller_offset=start, return_rva=site+size,
                got_rva=slot, rela_offset=hits[0][0])


def image_module(link):
    return f'''import Span
namespace CallImage
def site : Nat := {link["caller_rva"]}
def resume : Nat := {link["return_rva"]}
def caller := elf_bytes "artifact.elf" {link["caller_offset"]} {link["caller_size"]}
def relocation := elf_bytes "artifact.elf" {link["rela_offset"]} 24
end CallImage
'''
