"""Verify the submitted sources, comparison targets and pinned dependencies offline."""
import csv
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import tomllib

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PAPER = "5fb739ebf92513be8e6740fc92b2ddad6bdede5d49b299b53ea5e0143f66b558"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def read(path):
    return (ROOT / path).read_text(encoding="utf-8")


def lean_files():
    for path, dirs, files in os.walk(ROOT):
        dirs[:] = [d for d in dirs if d not in {".lake", ".git"}]
        for name in files:
            if name.endswith(".lean"):
                f = Path(path) / name
                require(not f.is_symlink(), f"Symlinked source {f}")
                yield f.relative_to(ROOT).as_posix()


def main():
    require(read("lean-toolchain").strip() == "leanprover/lean4:v4.37.1", "Unexpected toolchain")
    lake = tomllib.loads(read("lakefile.toml"))
    lock = json.loads(read("lake-manifest.json"))
    pins = {
        "mathlib": "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf",
        "plausible": "a8bf4891aaf66ddc65658bd750547a9bf92d24e9",
        "LeanSearchClient": "bb1df0f7eae8bd95584b37b5f6bd33c6440d2e3c",
        "importGraph": "f0ec96a5dd1e6b3bc30b24b8d4a8654f44400fb4",
        "proofwidgets": "b73b2425e20b658d63cd5ae2ed30be6348834470",
        "aesop": "ca855b22e68cfea2e5c1c10cc7df40ed293e1cc2",
        "Qq": "18f91fdfbd847b5caa9f53cab0431d61a070bb7e",
        "batteries": "18769424d1fbdc9c879be31a1c59d2f3aa5622b1",
        "Cli": "34f029c3662d55f9d83b8231c636030769aaa555"
    }
    require(len(pins) == len(lock["packages"]), "Changed dependency count")
    for d in lock["packages"] + lake.get("require", []):
        name = d["name"].strip("«»")
        require(re.fullmatch(r"[a-f0-9]{40}", d["rev"]) and pins.get(name) == d["rev"],
                f"Unexpected pin for {name}")
    require(sha256((ROOT / "paper.pdf").read_bytes()).hexdigest() == PAPER, "Preprint changed")
    cfg = json.loads(read("comparator.json"))
    require(set(cfg["permitted_axioms"]) == ALLOWED, "Unexpected axiom policy")
    expected = cfg["theorem_names"]
    require(expected and len(set(expected)) == len(expected), "Missing or duplicate targets")
    challenge = read(cfg["challenge_module"] + ".lean")
    solution = read(cfg["solution_module"] + ".lean")
    def definitions(text):
        return re.findall(r"^(?:abbrev |def |@\[instance_reducible\] def ).+?(?=\n\n|\n(?:abbrev |def ))", text, re.M | re.S)
    require(len(definitions(challenge)) == 28 and definitions(challenge) == definitions(solution),
            "Check definitions in the Challenge and Solution")
    def statements(text):
        return re.findall(r"^theorem .+?(?= :=(?: by)?\n)", text, re.M | re.S)
    require(len(statements(challenge)) == len(expected) and statements(challenge) == statements(solution),
            "Check statements in the Challenge and Solution")
    require(len(challenge.splitlines()) <= 1000 and len(challenge.encode()) <= 100 * 1024,
            "Challenge exceeds the size limit")
    imports = re.findall(r"^(?:public )?import (\S+)", challenge, re.M)
    require(imports and all(m.startswith("Mathlib.") for m in imports), "Check Challenge imports")
    require(len(re.findall(r"^\s*sorry$", challenge, re.M)) == len(expected),
            "Check Challenge placeholders")
    require(re.findall(r"^#print axioms (\S+)", solution, re.M) == expected, "Audit out of sync")
    for name in expected:
        tail = re.escape(name.rsplit(".", 1)[-1])
        require(re.search(r"^theorem " + tail + r"\b", challenge, re.M), f"Missing {name}")
    with (ROOT / "provenance/sources.tsv").open(encoding="utf-8") as file:
        inventory = {row["path"]: row["sha256"] for row in csv.DictReader(file, delimiter="\t")}
    sources = set(lean_files())
    require(sources == set(inventory), f"Inventory differs at {sorted(sources ^ set(inventory))}")
    for path in sorted(sources):
        raw = (ROOT / path).read_bytes()
        require(sha256(raw).hexdigest() == inventory[path], f"Source changed at {path}")
        require(len(raw.splitlines()) <= 10000, f"Long source file {path}")
        require(re.search(rb"(?m)^module\s*$", raw), f"Missing module header in {path}")
        if path != "Challenge.lean":
            require(not re.search(rb"(?m)^(?:public )?import Challenge\b", raw),
                    f"Proof imports the Challenge in {path}")
            require(not re.search(rb"\b(?:sorry|sorryAx|native_decide)\b|(?m:^\s*admit\b)", raw),
                    f"Check proof at {path}")
    print(f"Checked {len(sources)} Lean files and {len(expected)} comparison targets.")


if __name__ == "__main__":
    main()
