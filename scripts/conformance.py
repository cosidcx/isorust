"""Independent oracle paths: actual Rust sources compiled by rustc vs IsoRust.eval.
Generate each file once and hand those exact files to both processes."""
import argparse
import hashlib
import itertools
import os
from pathlib import Path
import random
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
P = "::iso_primitives::"


def program(family, n):
    c = [0,1,2,126,127,128,253,254,255][n%9] if n<9 else 3 + ((n-9)*7)%120
    d = [0,1,255,256,32767,32768,65534,65535][n%8] if n<8 else 1000+(n-8)*1501
    const = f"{c}u8"; word = f"{d}u16"; tag=f"{n+103}u16"
    head = ""
    if family == 0:
        body=f"{P}wrapping_add16(y, {P}widen8({P}wrapping_add8(x, {const})))"
    elif family == 1:
        body=f"{P}wrapping_sub16({word}, {P}widen8({P}wrapping_sub8(x, {const})))"
    elif family == 2:
        body=f"match {P}checked_add8(x, {const}) {{ Option::Some(b) => {P}wrapping_add16(y, {P}widen8(b)), Option::None => {tag}, }}"
    elif family == 3:
        body=f"match {P}checked_add16(y,{word}) {{ Option::Some(w) => w, Option::None => {P}widen8(x), }}"
    elif family in (4,5):
        arms=[f"({const}, _) => {tag}",f"(_, {word}) => {n+501}u16"]
        if family==5:arms.reverse()
        body="match (x,y) { "+", ".join(arms)+f", (_,_) => {P}wrapping_sub16(y,{tag}), }}"
    elif family==6:
        body=f"match {P}bounded_view(raw,y,{n%7}u16) {{ Option::Some(v) => match {P}split_first(v) {{ Option::Some((b,_)) => {P}wrapping_add16({tag},{P}widen8(b)), Option::None => {word}, }}, Option::None => {P}widen8(x), }}"
    elif family==7:
        body=f"match {P}split_first(raw) {{ Option::Some((a,tail)) => match {P}length8(tail) {{ Option::Some(b) => {P}widen8({P}wrapping_add8(a,b)), Option::None => {word}, }}, Option::None => {tag}, }}"
    elif family==8:
        head=f"fn step(s:u16,b:&u8)->Result<u16,u16> {{ match *b {{ {const} => Result::Err({tag}), 17u8 => Result::Err(999u16), _ => Result::Ok({P}wrapping_add16(s,{P}widen8(*b))), }} }}\n"
        body=f"match {P}try_fold_slice(raw,y,step) {{ Result::Ok(sum) => sum, Result::Err(e) => e, }}"
    elif family==9:
        head="struct Inner { a:u8, w:u16 }\nstruct Outer { inner:Inner, flag:bool, z:u16 }\n"
        body=f"let v:Outer = Outer {{ inner:Inner {{ a:x, w:y }}, flag: {P}lt8(x,{const}), z:{tag} }}; match v {{ Outer {{ inner:Inner {{ a:q,w:_ }},flag:true,z:k }} => {P}wrapping_add16(k,{P}widen8(q)), Outer {{inner:_,flag:false,z:_}} => v.inner.w, }}"
    elif family==10:
        head=f"fn choice(x:u8)->Option<Result<u8,u16>> {{ match x {{ 0u8 => Option::None, 1u8 => Option::Some(Result::Err({word})), _ => Option::Some(Result::Ok(x)), }} }}\n"
        body=f"match choice(x) {{ Option::Some(Result::Err(e)) => e, Option::None => {tag}, Option::Some(Result::Ok(v)) => {P}widen8(v), }}"
    else:
        body=f"if {P}lt8({P}low8(y), {const}) {{ {P}wrapping_add16(y,{tag}) }} else {{ if {P}eq8(x,{const}) {{ {word} }} else {{ y }} }}"
    return head+"pub fn test(x:u8,y:u16,raw:&[u8])->u16 {\n    "+body+"\n}\n"


def cases():
    rng=random.Random(0x150256)
    buffers=[[],[0],[255],[17,0],[0,17,255],[255,17,0],list(range(255)),list(range(256)),[1]*257]
    out=[(x,y,buffers[i%len(buffers)]) for i,(x,y) in enumerate((x,y) for x in (0,1,2,126,127,128,253,254,255) for y in (0,1,2,3,254,255,256,32767,32768,65534,65535))]
    for n in range(32):
        c=[0,1,2,126,127,128,253,254,255][n%9] if n<9 else 3 + ((n-9)*7)%120
        d=[0,1,255,256,32767,32768,65534,65535][n%8] if n<8 else 1000+(n-8)*1501
        out.extend([(c,d,[c,17]),(c,0,[17,c]),(c,1,[1,c,17,2]),(c,2,[0,1,2])])
    out.extend((rng.randrange(256),rng.randrange(65536),[rng.randrange(256) for _ in range(rng.randrange(18))]) for _ in range(32))
    return out


def control_expressions():
    table = ROOT / "fixtures/language/control-expressions.tsv"
    for line in table.read_text().splitlines():
        yield line.split("\t")

    # Compose both operands independently of the parser and of the hand-written cases.
    byte = {"value": "x", "block": "{ y }", "if": "if b { z } else { x }",
            "chain": "if a { z } else if c { x } else { y }",
            "match": "match b { true => x, false => y, }"}
    flag = {"value": "c", "block": "{ a }", "if": "if c { b } else { !a }",
            "match": "match a { true => b, false => c, }"}
    operators = [(byte, [("band", "&", "u8"), ("bor", "|", "u8"), ("xor", "^", "u8"), ("lt", "<", "bool")]),
                 (flag, [("and", "&&", "bool"), ("or", "||", "bool")])]
    for operands, ops in operators:
        for (left, lhs), (right, rhs) in itertools.product(operands.items(), repeat=2):
            for name, op, kind in ops:
                yield kind, f"pair_{left}_{name}_{right}", f"{lhs} {op} {rhs}"


def control_programs():
    for kind, name, expr in control_expressions():
        result = {"bool": "if selected { 1u16 } else { 0u16 }",
                  "u8": "::iso_primitives::widen8(selected)"}[kind]
        yield name, f"""struct ReviewPair {{ left: u8, right: u8 }}
pub fn test(x: u8, word: u16, raw: &[u8]) -> u16 {{
    let y: u8 = ::iso_primitives::low8(word);
    let z: u8 = match ::iso_primitives::split_first(raw) {{
        Option::Some((v,_)) => v, Option::None => 0u8,
    }};
    let a: bool = (x & 1u8) != 0u8;
    let b: bool = (y & 1u8) != 0u8;
    let c: bool = (z & 1u8) != 0u8;
    let selected: {kind} = {expr};
    {result}
}}
"""


def native_outputs(work, runner, flags):
    lib, exe = work / "libiso_primitives.rlib", work / "native"
    rustc = ["rustc", "--edition=2021", *flags]
    subprocess.run([*rustc, "--crate-type=lib", "--crate-name", "iso_primitives",
                    ROOT / "primitives/implementation.rs", "-o", lib], check=True)
    subprocess.run([*rustc, "--extern", f"iso_primitives={lib}", runner, "-o", exe], check=True)
    return subprocess.check_output([exe], text=True).splitlines()


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--objects",type=Path,required=True,help="IsoRust build proof/ directory, or compiled language modules")
    ap.add_argument("--work",type=Path)
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--per-family",type=int,default=32)
    mode.add_argument("--control-expressions",action="store_true",
                      help="compare nested control expressions and operator boundaries in debug and optimized rustc")
    a=ap.parse_args()
    if not 1<=a.per_family<=32: ap.error("choose 1..32 templates per family")
    work=(a.work or Path(tempfile.mkdtemp(prefix="isorust-corpus-"))).resolve();work.mkdir(parents=True,exist_ok=True)
    source_dir=work/"sources";source_dir.mkdir(exist_ok=True)
    if a.control_expressions:
        programs = control_programs()
        values = [0, 1, 2, 7, 128, 255]
        corpus = [(x, y, [z]) for x, y, z in itertools.product(values, repeat=3)]
    else:
        programs = ((f"p{f:02}_{n:02}", program(f,n)) for f in range(12) for n in range(a.per_family))
        corpus = cases()
    paths, hashes, mods = [], set(), []
    for name, source in programs:
        path = source_dir / f"{name}.rs"
        data = source.encode()
        path.write_bytes(data)
        hashes.add(hashlib.sha256(data).digest())
        paths.append(path)
        mods.append(f'#[path="sources/{path.name}"] mod {path.stem};')
    assert len(hashes)==len(paths)
    (work/"inputs").write_text("".join(f"{x} {y} "+(",".join(map(str,bs)) or "-")+"\n" for x,y,bs in corpus))
    (work/"manifest").write_text("\n".join(map(str,paths))+"\n")
    runner=work/"main.rs"
    runner.write_text("#![allow(unused_variables,dead_code,unreachable_patterns,unused_parens,unused_braces)]\n"+"\n".join(mods)+
        "\nfn main(){ let fs: &[fn(u8,u16,&[u8])->u16]=&["+",".join(p.stem+"::test" for p in paths)+
        """ ]; let mut inputs=Vec::new(); for l in include_str!("inputs").lines(){
          let mut v=l.split_whitespace();let x:u8=v.next().unwrap().parse().unwrap();let y:u16=v.next().unwrap().parse().unwrap();
          let raw=v.next().unwrap(); let bs:Vec<u8>=if raw=="-"{vec![]}else{raw.split(',').map(|n|n.parse().unwrap()).collect()};
          inputs.push((x,y,bs)); } for f in fs { for (x,y,bs) in &inputs {println!("{}",f(*x,*y,bs));} } }""")

    env=dict(os.environ,LEAN_PATH=str(a.objects.resolve()))
    lean=env.get("ISORUST_LEAN") or shutil.which("lean")
    result=subprocess.run([lean,"--run",ROOT/"lean/Conformance.lean",work/"manifest",work/"inputs"],cwd=work,env=env,text=True,capture_output=True)
    if result.returncode:raise RuntimeError(result.stdout[-1500:]+result.stderr[-1500:])
    expected=result.stdout.splitlines()
    assert len(expected)==len(paths)*len(corpus)
    profiles = [("debug", []), ("optimized", ["-O"])] if a.control_expressions else [("optimized", ["-O"])]
    for profile, flags in profiles:
        actual = native_outputs(work, runner, flags)
        for i, (native, model) in enumerate(zip(actual, expected, strict=True)):
            if native != model:
                program_index, input_index = divmod(i, len(corpus))
                raise AssertionError((profile, paths[program_index].name, corpus[input_index], native, model))
    if a.control_expressions:
        names = [p.stem for p in paths]
        index = corpus.index((1, 0, [0]))
        assert expected[names.index("whole_if_or")*len(corpus)+index] == "1"
        assert expected[names.index("or_in_else")*len(corpus)+index] == "0"
        print(f"{len(paths)} expressions, {len(corpus)} inputs, {len(expected)} matching outputs in each rustc profile")
        return
    # At (x=c,y=d) the two orders of overlapping patterns must actually differ.
    ix=next(i for i,(x,y,bs) in enumerate(corpus) if x==0 and y==0)
    assert actual[(4*a.per_family)*len(corpus)+ix]!=actual[(5*a.per_family)*len(corpus)+ix]
    print(f"{len(paths)} distinct rustc modules, 12 families, {len(corpus)} inputs each, {len(actual)} equal outputs; shadow-order control distinguished",flush=True)
if __name__=="__main__":main()
