"""Rebuild the public project, replay its proof closure, run the finite examples."""
import argparse
from graphlib import TopologicalSorter
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"


def command(args, cwd, *, quiet=False):
    run = subprocess.run(args, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log = run.stdout.decode("utf-8", errors="replace")
    failed = run.returncode != 0 or "sorryAx" in log
    if failed or not quiet:
        print(log, end="", flush=True)
    if failed:
        raise SystemExit(f"Failed to verify {args}")
    return log


def module_order(files):
    # The Lake configuration and standalone replay program run through their own entry points.
    modules = {path.stem: path for path in files if path.stem not in {"lakefile", "ReplayProject"}}
    dependencies = {}
    for name, path in modules.items():
        imports = re.findall(r"^import[ \t]+([\w.]+)", path.read_text(encoding="utf-8"), re.M)
        dependencies[name] = [dep for dep in imports if dep in modules]
    return TopologicalSorter(dependencies).static_order()


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--serial", action="store_true", help="prebuild local proof modules one at a time")
    options = parser.parse_args()
    expected = set()
    for entry in (ROOT / "checks/Sources.sha256").read_text(encoding="utf-8").splitlines():
        digest, name = entry.split("  ", 1)
        path = ROOT / name
        if name in expected or sha256(path.read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Source mismatch: {name}")
        expected.add(name)
    files = sorted(LEAN.glob("*.lean"))
    if {p.relative_to(ROOT).as_posix() for p in files} != {x for x in expected if x.endswith(".lean")}:
        raise SystemExit("Unexpected or missing Lean source file")
    for p in files:
        if re.search(r"\b(sorry|admit|native_decide)\b", p.read_text(encoding="utf-8")):
            raise SystemExit(f"Unchecked proof in {p.name}")
    lake = os.environ.get("LAKE", "lake")
    if options.serial:
        for module in module_order(files):
            print(f"Building {module}", flush=True)
            command([lake, "build", "+" + module], LEAN, quiet=True)
    command([lake, "build"], LEAN)
    log = command([lake, "env", "lean", "--run", "ReplayProject.lean", "PointReuseResults"], LEAN)
    result = re.search(r"kernel replay passed: (\d+) declarations, (\d+) theorems; project axioms 0", log)
    if not result or result.group(0) not in (ROOT / "checks/Kernel-replay.txt").read_text(encoding="utf-8"):
        raise SystemExit("Kernel replay differs from the recorded proof closure")
    for name in ("directions", "arc8"):
        text = command([sys.executable, "-I", "-B", str(ROOT / f"checks/{name}.py")], ROOT)
        if text.splitlines() != (ROOT / f"checks/{name}-result.txt").read_text(encoding="utf-8").splitlines():
            raise SystemExit(f"Independent finite check differs for {name}")
    print(f"Verified {len(files)} Lean source files, the full project kernel replay, and two finite checks.")


if __name__ == "__main__":
    main()
