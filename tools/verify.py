"""Build the Karatsuba sources with exact-type checks, then replay each module."""
import hashlib
import os
from pathlib import Path
import re
import resource
import subprocess
import sys
import time

from analytic import ROOT, environment, require
from restore import DIGEST

BLOB = "c8db1684456cc46bf4d7089e4c9ac5e0397c311a"
GUARDED = "a3b09eef2b8d2360ac031a99b6e55499a055b58245bc00aa09616a0471a0c7e7"
MODULES = ("Karatsuba PoissonTransfer HeightSelection HorizontalLine ShortInterval "
           "XiPoisson XiWindow Anchor Conditional").split()
INTERMEDIATE = ["Karatsuba." + n for n in (
    "strong_short_interval_of_estimates xi_poisson xi_gap_to_zeta "
    "eventually_xi_gap eventually_anchor_bounds horizontal_transfer karatsuba_of_RH").split()]
FINAL = ["riemannHypothesis", "Karatsuba.karatsuba_of_RH", "Karatsuba.strong_short_interval"]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def generate(directory):
    raw = (ROOT / "registry/mo-273412.lean.txt").read_bytes()
    blob = hashlib.sha1(b"blob %d\0" % len(raw) + raw).hexdigest()
    require(blob == BLOB, "Registry blob mismatch")
    print("Registry Git blob", blob)
    typ, = re.findall(r"(?ms)^theorem main\s*:\s*(.*?)\s*:= by\s+sorry\b", raw.decode())
    directory.mkdir()
    for module in MODULES + ["KaratsubaAudit", "Unconditional"]:
        path = ROOT / "src" / (module + ".lean")
        print("SHA-256", sha(path), path.name)
        (directory / path.name).write_bytes(path.read_bytes())
    closed = directory / "Unconditional.lean"
    with closed.open("a") as out:
        out.write("\nexample : " + typ + " := Karatsuba.strong_short_interval\n")
    require(sha(closed) == GUARDED, "Unexpected guarded source")
    print("Guarded Unconditional.lean SHA-256", sha(closed))
    (directory / "ConditionalAudit.lean").write_text(
        "import Conditional\n\nexample (h : RiemannHypothesis) : " + typ +
        " := Karatsuba.karatsuba_of_RH h\n" +
        "".join("#print axioms " + n + "\n" for n in INTERMEDIATE))


def run(*args, expected=None):
    print("+", *args, flush=True)
    start = time.monotonic()
    proc = subprocess.run(["lean", "-j1", *args], stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True)
    print(proc.stdout, end="", flush=True)
    require(proc.returncode == 0, f"Lean exit {proc.returncode}")
    if expected is not None:
        reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", proc.stdout)
        require([name for name, _ in reports] == expected, "Missing or unexpected axiom report")
        for name, axioms in reports:
            require(sorted(a.strip() for a in axioms.split(",")) ==
                    ["Classical.choice", "Quot.sound", "propext"], f"Unexpected axioms for {name}")
    print(f"Exit 0 ({time.monotonic() - start:.1f} s)", flush=True)
    return proc.stdout


def compile_replay(name, expected=None):
    obj = Path(name + ".olean")
    require(not obj.exists(), f"Old output for {name}")
    run("-R", ".", "-o", obj.name, name + ".lean", expected=expected)
    digest = sha(obj)
    print(obj, "SHA-256", digest)
    os.environ["LEAN_REPLAY_MODULE"] = name
    output = run("ReplayNamed.lean")
    require(f"Kernel replay passed for {name}" in output.splitlines() and sha(obj) == digest,
            f"Replay failed or object changed for {name}")


def verify(work, stage):
    environment(work)
    directory = work / "proof"
    if stage == "conditional":
        generate(directory)
        for file in ("ReplayNamed.lean", "BodyAxioms.lean"):
            (directory / file).write_bytes((ROOT / "tools" / file).read_bytes())
    os.chdir(directory)
    os.environ["LEAN_PATH"] = str(directory) + ":" + os.environ["LEAN_PATH"]
    if stage == "conditional":
        for name in MODULES:
            compile_replay(name)
        earlier = re.findall(r"^#print axioms (\S+)", Path("KaratsubaAudit.lean").read_text(), re.M)
        require(len(earlier) == 12, "Incomplete elementary checks")
        run("KaratsubaAudit.lean", expected=earlier)
        run("ConditionalAudit.lean", expected=INTERMEDIATE)
        run("--run", "BodyAxioms.lean", "Conditional", "Karatsuba.karatsuba_of_RH")
        print("Conditional proof and exact type verified")
    elif stage == "closed":
        require(sha(Path("Unconditional.lean")) == GUARDED, "Guarded source mismatch")
        require((work / "rh/receipt").read_text().strip() == DIGEST, "RH receipt mismatch")
        rh = work / "rh/lib/lean"
        require((rh / "Main.olean").is_file(), "Missing Main")
        os.environ["LEAN_PATH"] = str(rh) + ":" + os.environ["LEAN_PATH"]
        limit = resource.getrlimit(resource.RLIMIT_NOFILE)[1]
        resource.setrlimit(resource.RLIMIT_NOFILE, (limit, limit))
        print("nofile", limit, "max_map_count", Path("/proc/sys/vm/max_map_count").read_text().strip())
        print("RH manifest SHA-256", DIGEST)
        print("Guarded Unconditional.lean SHA-256", GUARDED)
        compile_replay("Unconditional", FINAL)
        print("Closed theorem, exact type, axiom checks and kernel replay passed")
    else:
        raise SystemExit("Expected conditional or closed")


if __name__ == "__main__":
    verify(Path(sys.argv[1]).resolve(), sys.argv[2])
