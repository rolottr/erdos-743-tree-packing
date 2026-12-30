"""Verify the upstream definition, source policy, Gate 0 controls and axiom sets."""
import hashlib
from pathlib import Path
import re
import subprocess
import sys


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def sources():
    files = [Path("Erdos743.lean"), *sorted(Path("Erdos743").glob("*.lean")),
             Path("checks/Audit.lean")]
    for path in files:
        bad = re.search(r"\b(sorry|admit|native_decide|sorryAx|axiom)\b", path.read_text())
        require(not bad, f"Disallowed Lean source token in {path}")
    for path in [Path("Erdos743/Basics.lean"), Path("checks/Audit.lean")]:
        block = path.read_bytes().split(b"def IsPacking ")
        require(len(block) == 2, f"Expected exactly one definition in {path}")
        definition = b"def IsPacking " + block[1].split(b"\n\n", 1)[0] + b"\n"
        require(hashlib.sha256(definition).hexdigest() ==
                "4704757d5eafc1b3ff4ad897f7281594846897ec851efdf16bbfcda3ea094aab",
                f"Upstream IsPacking mismatch in {path}")
    print("PASS Lean source scan and pinned IsPacking definition", flush=True)


def finite():
    for name in ("cover_two", "spiders", "hubs", "relocation", "witnesses"):
        cmd = [sys.executable, f"checks/{name}/verify.py"]
        print(f"Checking {name}", flush=True)
        subprocess.run(cmd, check=True)
        fault = subprocess.run(cmd + ["--self-test"], capture_output=True, text=True)
        require(fault.returncode == 10 and fault.stdout.startswith("VIOLATION:"),
                f"Failed to reject planted fault in {name}")
        control = subprocess.run(cmd + ["--self-test", "--control"], check=True,
                                 capture_output=True, text=True)
        require(control.stdout.startswith("CONTROL_OK"), f"Failed control in {name}")
    print("PASS Gate 0 checks and controls", flush=True)


def axioms():
    expected = re.findall(r"^#print axioms (\S+)$", Path("checks/Audit.lean").read_text(), re.M)
    require(len(set(expected)) == len(expected) == 12, "Unexpected audit declaration count")
    result = subprocess.run(["lake", "env", "lean", "checks/Audit.lean"],
                            stdout=subprocess.PIPE, text=True)
    print(result.stdout, end="")
    result.check_returncode()
    rows = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", result.stdout)
    require([name for name, _ in rows] == expected, "Incomplete or unexpected axiom output")
    for name, deps in rows:
        require({dep.strip() for dep in deps.split(",")} ==
                {"propext", "Classical.choice", "Quot.sound"}, f"Unexpected axioms for {name}")
    print("PASS all five packing signatures and twelve axiom checks")


if __name__ == "__main__":
    {"sources": sources, "finite": finite, "axioms": axioms}[sys.argv[1]]()
