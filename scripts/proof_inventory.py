"""Read a published Cargo gate inventory and verify the corresponding Lean objects."""
import csv
import hashlib
import re


EXTENSIONS = ("olean", "olean.private", "olean.server", "ir")


def published_modules(out):
    rows = {}
    with (out / "dependencies.tsv").open(encoding="utf-8", newline="") as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            name = row["module"]
            if not re.fullmatch(r"[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*", name) or name in rows:
                raise ValueError(f"invalid or duplicate module in dependencies.tsv: {name!r}")
            if row["action"] not in ("checked", "reused") or not re.fullmatch(r"[0-9a-f]{64}", row["key"]):
                raise ValueError(f"invalid inventory entry for {name}")
            rows[name] = row["key"], row["action"]
    if not {"Seal", "DomainContract", "DomainSeal"} <= rows.keys():
        raise ValueError("missing source or contract seal in dependencies.tsv")
    return rows


def checked_inventory(out, rows, sdk_objects=None):
    """Match each receipt to the published key and all of its files to that receipt.

    Callers reading a live Cargo output hold gate.lock until they finish using the objects.
    The shared-cache test also checks that restored objects are independent copies.
    """
    proof = out / "proof"
    objects = {}
    for name, (key, action) in rows.items():
        stem = proof.joinpath(*name.split("."))
        receipt = stem.with_suffix(".receipt").read_text().splitlines()
        if not receipt or receipt[0] != key:
            raise ValueError(f"{name} receipt differs from the last successful gate")
        recorded = dict(line.split() for line in receipt[1:])
        actual = {}
        for ext in EXTENSIONS:
            path = stem.with_suffix("." + ext)
            if path.is_symlink() or (path.exists() and not path.is_file()):
                raise ValueError(f"expected a regular object file: {path}")
            if path.is_file():
                digest = hashlib.sha256(path.read_bytes()).hexdigest()
                actual[ext] = digest
                objects[path.relative_to(proof)] = digest
                if sdk_objects is not None and action == "reused":
                    shared = sdk_objects[name].with_suffix("." + ext)
                    if path.samefile(shared) or digest != hashlib.sha256(shared.read_bytes()).hexdigest():
                        raise ValueError(f"invalid copy of shared object: {path}")
        if "olean" not in actual or actual != recorded or len(actual) != len(receipt) - 1:
            raise ValueError(f"{name} objects differ from their receipt")
    return objects
