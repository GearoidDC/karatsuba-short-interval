# Reproducing the proof

Use a fresh Linux x86-64 environment with Git, Bash, Python 3.10 or later, curl 7.71 or later, a C toolchain, CA certificates and [elan](https://github.com/leanprover/elan). Run as an ordinary user in an isolated environment appropriate for third-party Lean code. The scripts use the Python standard library. The repository has no submodules and needs no credentials.

## One command after toolchain installation

From the repository root, on a native Linux filesystem, run

```bash
elan toolchain install "$(cat lean-toolchain)"
ulimit -Hn
cat /proc/sys/vm/max_map_count
bash reproduce.sh
```

The two limit checks should each give at least 1,048,576 for the large RH import. The verifier raises its own soft file limit to the hard limit. Provision the host accordingly before starting. Allow ample disk space (a 100 GiB free working volume is advisable), at least 15 GiB RAM with substantial swap or a larger-memory machine, and several hours. The historical closed compile and replay alone took about two hours combined. Using a mounted Windows folder for the build can be much slower.

The default output is `.build/`. To use another new directory, run `bash reproduce.sh /absolute/path/to/new-build`. The directory must not already exist. No system settings are changed by the script. Set `JOBS=1` to compile the analytic dependencies serially. The default is two processes, each with a single Lean worker.

## Stages and inputs

1. [reproduce.sh](reproduce.sh) selects the exact compiler, fetches [fixed Git revisions](DEPENDENCIES.md) and runs `lake exe cache get Mathlib` in the pinned Mathlib checkout. [rh-pin.sh](tools/rh-pin.sh) uses a partial Git fetch to check the community RH source tree, Main blob, toolchain and Lake files.
2. [analytic.py](tools/analytic.py) verifies the Mathlib manifest and the actual Git revisions of its dependencies. It compiles the 90-module import closure of the two analytic targets from source in dependency order, writing only to a new library directory. The script constructs `LEAN_PATH` explicitly. No existing project library is searched.
3. [verify.py](tools/verify.py) copies the original Lean sources into a fresh proof directory. It recomputes the Git blob ID of [the registered file](registry/mo-273412.lean.txt) over its raw bytes, extracts only the type of `theorem main` and creates two examples. The first uses `Karatsuba.karatsuba_of_RH h` under `h : RiemannHypothesis`. The second is appended to the build copy of [Unconditional.lean](src/Unconditional.lean) and uses `Karatsuba.strong_short_interval` with no premise. The fixture’s `sorry` is never compiled. The generated closed source must have SHA-256 `a3b09eef2b8d2360ac031a99b6e55499a055b58245bc00aa09616a0471a0c7e7`.
4. The conditional stage compiles and individually replays Karatsuba, PoissonTransfer, HeightSelection, HorizontalLine, ShortInterval, XiPoisson, XiWindow, Anchor and Conditional. It checks [the elementary audit](src/KaratsubaAudit.lean), the generated conditional example, seven intermediate axiom reports and [a traversal of the conditional theorem’s proof bodies](tools/BodyAxioms.lean) with imported axiom summaries disabled.
5. [restore.py](tools/restore.py) downloads the compressed public RH manifest by SHA-256 and checks each of 149,395 archives before invoking stock `leantar`. To reuse downloads, set `RH_ARCHIVES` to an absolute directory containing `modules.jsonl.gz` and `artifacts/*.ltar`. Missing files are fetched. A digest mismatch stops the build. The extracted library always starts empty.
6. The closed stage loads that library, compiles the guarded file, checks all three final axiom reports, hashes the object, and launches [ReplayNamed.lean](tools/ReplayNamed.lean) in a separate Lean process. It checks for successful replay and an unchanged object hash.

## Inspecting or repeating a stage

The logs are `pin.log`, `mathlib.log`, `analytic.log`, `conditional.log`, `restore.log` and `closed.log` in the build directory. The final line of a successful run is

```text
Closed theorem, exact type, axiom checks and kernel replay passed
```

To replay the final object again after a successful run, use this from the repository root, adjusting `work` if needed.

```bash
set -euo pipefail
work="$PWD/.build"
export PATH="$(dirname "$(elan which lean)"):$PATH"
export LEAN_ABORT_ON_PANIC=1 LEAN_NUM_THREADS=1
ulimit -Sn "$(ulimit -Hn)"
export LEAN_PATH="$work/rh/lib/lean:$work/proof:$work/lib:$work/mathlib/.lake/build/lib/lean"
for dir in "$work"/mathlib/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$dir"
done
cd "$work/proof"
sha256sum Unconditional.lean Unconditional.olean
LEAN_REPLAY_MODULE=Unconditional lean -j1 ReplayNamed.lean
```

The last command should print `Kernel replay passed for Unconditional`. To replay another proof module, use its exact module name. Compare source hashes and axiom reports with the [recorded runs](verification/). Object hashes identify the particular binaries replayed and may vary across environments.

## What the checks establish

Lean must report exactly `propext`, `Classical.choice` and `Quot.sound` for `riemannHypothesis`, `Karatsuba.karatsuba_of_RH` and `Karatsuba.strong_short_interval`. The separate kernel processes use stock [LeanChecker.replayFromImports](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/lean/LeanChecker.lean#L17) on each local proof module against its imports. The audit drivers use Lean metaprogramming and are outside the proof’s imports.

This procedure reproduces the complete Karatsuba proof using external Mathlib and community RH objects. Hash checks establish archive identity. They cannot certify mathematical correctness. The procedure does not rebuild or kernel-replay the full upstream RH or Mathlib projects. See the [community project’s verification notes](https://github.com/leanprover-community/riemann-hypothesis/tree/507a75d91d131d627b380df4e32f6e9fb21dd067/verification) for the separate upstream work. Registry acceptance is a separate maintainer decision.
