"""Rebuild every project module and audit its transitive axioms. Python 3.9+."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
IMPORT = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+([\w.]+)", re.M)


def run(args, env=None, capture=False):
    return subprocess.run(args, cwd=ROOT, env=env, check=True, text=True,
                          stdout=subprocess.PIPE if capture else None)


def order(files):
    result = []
    active = set()
    def visit(m):
        if m in result:
            return
        if m in active:
            raise ValueError("cyclic import: " + m)
        active.add(m)
        for d in IMPORT.findall(files[m].read_text()):
            if d in files:
                visit(d)
        result.append(m)
        active.remove(m)
    for m in sorted(files):
        visit(m)
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--fetch", action="store_true", help="fetch official mathlib object cache first")
    args = p.parse_args()
    manifest = json.loads((ROOT / "source-hashes.json").read_text())
    for name, digest in manifest.items():
        actual = hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
        if actual != digest:
            raise SystemExit("Source hash mismatch: " + name)
    files = {f.stem: f for f in ROOT.glob("*.lean")}
    if {f.name for f in files.values()} != {n for n in manifest if n.endswith(".lean")}:
        raise SystemExit("Local Lean modules differ from the source manifest")
    if args.fetch:
        external = {i for f in files.values() for i in IMPORT.findall(f.read_text()) if i.startswith("Mathlib.")}
        run(["lake", "exe", "cache", "get", *sorted(external)])
    output = run(["lake", "env", sys.executable, "-c",
                  "import os,json; print(json.dumps(dict(os.environ)))"], capture=True)
    env = json.loads(output.stdout.splitlines()[-1])
    lean = shutil.which("lean", path=env["PATH"])
    if not lean:
        raise SystemExit("Lean executable not found")
    version = run([lean, "--version"], env, capture=True).stdout.strip()
    if "version 4.24.0," not in version:
        raise SystemExit("Unexpected toolchain: " + version)
    print(version, flush=True)
    # Use only external dependency objects and the new objects produced below.
    # The root project's Lake build cache is deliberately absent from LEAN_PATH.
    paths = [str(Path(d).resolve()) for d in env.get("LEAN_PATH", "").split(os.pathsep) if d]
    own_build = (ROOT / ".lake" / "build").resolve()
    paths = [d for d in paths if own_build not in (Path(d), *Path(d).parents) and Path(d) != ROOT]
    started = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="lean-proof-check-") as out:
        env["LEAN_PATH"] = os.pathsep.join([out, *paths])
        for m in order(files):
            print("Checking " + m, flush=True)
            run([lean, "-j1", "-o", str(Path(out) / (m + ".olean")), files[m].name], env)
    print(f"PASS  {len(files)} modules checked in {time.monotonic() - started:.1f} s", flush=True)


if __name__ == "__main__":
    main()
