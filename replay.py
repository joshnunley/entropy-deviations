"""Reproduce the verification. See VERIFY.md for installation and trust boundary."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
IGNORED = {".git", ".lake", "__pycache__"}
PINS = ("leanprover/lean4:v4.33.1", "0df444a360eaa60ab8c11dca51a86af692955474")


def inventory(root):
    actual = {}
    for path in root.rglob("*"):
        rel = path.relative_to(root)
        if set(rel.parts) & IGNORED:
            continue
        if path.is_symlink():
            raise ValueError("symlink")
        if path.is_file() and rel.as_posix() != "SHA256SUMS":
            actual[rel.as_posix()] = sha256(path.read_bytes()).hexdigest()
    expected = {}
    for line in (root/"SHA256SUMS").read_text().splitlines():
        if not re.fullmatch(r"[a-f0-9]{64}  \S+", line):
            raise ValueError("invalid digest line")
        h, name = line.split("  ", 1)
        if name in expected:
            raise ValueError("duplicate")
        expected[name] = h
    if actual.keys() != expected.keys():
        raise ValueError("file set")
    for name in expected:
        if actual[name] != expected[name]:
            raise ValueError("digest " + name)
    return len(expected)


def mutations():
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        lines = (ROOT/"SHA256SUMS").read_text().splitlines()
        for line in lines:
            name = line.split("  ", 1)[1]
            (root/name).parent.mkdir(exist_ok=True, parents=True)
            (root/name).write_bytes((ROOT/name).read_bytes())
        manifest = root/"SHA256SUMS"
        manifest.write_bytes((ROOT/"SHA256SUMS").read_bytes())
        inventory(root)

        def reject(reason):
            try:
                inventory(root)
            except ValueError as err:
                if str(err) == reason:
                    return
                raise
            raise RuntimeError("accepted damaged input")

        for name in ["lean/Sharp.lean", "lean/Orders.lean", "lean-toolchain",
                     "checks/rates.py", "records/kernel.log"]:
            (root/name).write_bytes(b"")
            reject("digest " + name)
            (root/name).write_bytes((ROOT/name).read_bytes())
        (root/"lean/Audit.lean").unlink()
        reject("file set")
        (root/"lean/Audit.lean").write_bytes((ROOT/"lean/Audit.lean").read_bytes())
        (root/"Extra.lean").touch()
        reject("file set")
        (root/"Extra.lean").unlink()
        manifest.write_text(manifest.read_text()+lines[0]+"\n")
        reject("duplicate")
    print("PASS 8 inventory fault tests", flush=True)


def record(target):
    path = ROOT/"records"/(target+".log")
    run = subprocess.run([sys.executable, "-B", "checks/"+target+".py"], cwd=ROOT,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(run.stdout, end="", flush=True)
    run.check_returncode()
    observed, expected = run.stdout.splitlines(), path.read_text().splitlines()
    if target == "kernel":
        # Platform triples differ. The executable revision is checked by kernel.py.
        observed, expected = observed[1:], expected[1:]
    if observed != expected:
        raise SystemExit("reference output mismatch for " + target)


def main():
    if sys.flags.optimize:
        raise SystemExit("Run without Python optimization")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--quick", action="store_true", help="omit compilation and kernel replay")
    flags = parser.parse_args()
    count = inventory(ROOT)
    pin = (ROOT/"lean-toolchain").read_text().strip()
    deps = json.loads((ROOT/"lake-manifest.json").read_text())["packages"]
    if (pin != PINS[0] or len(deps) != 9 or deps[0]["name"] != "mathlib"
            or deps[0]["rev"] != PINS[1]):
        raise SystemExit("pin mismatch")
    print("PASS inventory", count, "files and release pins", flush=True)
    mutations()
    record("examples")
    record("rates")
    if not flags.quick:
        record("kernel")
    if inventory(ROOT) != count:
        raise SystemExit("changed inventory")
    print("PASS quick checks only" if flags.quick else "PASS complete replay")


if __name__ == "__main__":
    main()
