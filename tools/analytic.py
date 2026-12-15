"""Compile the two pinned analytic targets and their source closure."""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
ML = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
ANALYTIC = "f34a5482921096c7f0a7c40e43aca1dc21987635"
COMPILER = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def validate(repo, rev):
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repo, text=True).strip()
    require(head == rev, f"Wrong revision for {repo.name}")
    subprocess.run(["git", "diff", "--quiet", "HEAD", "--"], cwd=repo, check=True)
    print(repo.name, head, flush=True)


def environment(work):
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    print(version, flush=True)
    require(COMPILER in version and "4.36.0" in version and "x86_64-unknown-linux-gnu" in version,
            "Expected stock Linux x86-64 Lean 4.36.0")
    ml = work / "mathlib"
    validate(ml, ML)
    validate(work / "analytic", ANALYTIC)
    manifest = (ml / "lake-manifest.json").read_bytes()
    require(hashlib.sha256(manifest).hexdigest() ==
            "11887e45895bc6c521059db7957e78e9fd7aec1884e8c931db4a42be6c1af9b5", "Mathlib manifest")
    paths = [work / "lib", ml / ".lake/build/lib/lean"]
    for pkg in json.loads(manifest)["packages"]:
        directory = ml / ".lake/packages" / pkg["name"]
        validate(directory, pkg["rev"])
        paths.append(directory / ".lake/build/lib/lean")
    os.environ.update(LEAN_PATH=os.pathsep.join(map(str, paths)), LEAN_ABORT_ON_PANIC="1",
                      LEAN_NUM_THREADS="1")
    return work / "lib"


def build(work, jobs):
    lib = environment(work)
    roots = {}
    for folder in ["erdos-985", "lindelof-rh", "littlewood-rh", "mertens-rh"]:
        root = work / "analytic/conjectures" / folder
        require((root / "lean-toolchain").read_bytes() == (ROOT / "lean-toolchain").read_bytes(),
                f"Toolchain mismatch for {folder}")
        for path in root.glob("*.lean"):
            roots[path.stem] = root
        for path in root.iterdir():
            if path.is_dir():
                roots[path.name] = root
    graph = {}
    files = {}

    def visit(name):
        if name in graph:
            return
        base = roots[name.split(".")[0]]
        rel = Path(name.replace(".", "/") + ".lean")
        files[name] = (base, rel)
        imports = re.findall(r"(?m)^(?:(?:public|private|meta) )*import (?:all )?([\w.]+)",
                             (base / rel).read_text())
        graph[name] = [n for n in imports if n.split(".")[0] in roots]
        for n in graph[name]:
            visit(n)

    visit("Littlewood.Main")
    visit("Mertens.SharpInvZetaHalf")
    require(len(graph) == 90, f"Unexpected analytic closure size {len(graph)}")
    lib.mkdir()
    order = TopologicalSorter(graph)
    order.prepare()

    def compile_one(name):
        base, rel = files[name]
        obj = lib / rel.with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(["lean", "-j1", "-R", ".", "-o", obj, rel], cwd=base, check=True)
        return name

    futures = set()
    count = 0
    with ThreadPoolExecutor(jobs) as pool:
        while order.is_active():
            futures.update(pool.submit(compile_one, n) for n in order.get_ready())
            done, futures = wait(futures, return_when=FIRST_COMPLETED)
            for future in done:
                name = future.result()
                count += 1
                print(f"{count}/90 {name}", flush=True)
                order.done(name)
    print("Analytic closure complete")


if __name__ == "__main__":
    build(Path(sys.argv[1]).resolve(), int(os.environ.get("JOBS", "2")))
