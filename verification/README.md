# Verification record

Both the 2 December 2026 run and the clean 15 December 2026 reproduction checked the same registered proposition. The [closed theorem](../src/Unconditional.lean) and its generated registry example compiled together. A separate Lean kernel process then replayed that module.

| Item | Result in both runs |
| --- | --- |
| Frozen statement Git blob | `c8db1684456cc46bf4d7089e4c9ac5e0397c311a` |
| Guarded source SHA-256 | `a3b09eef2b8d2360ac031a99b6e55499a055b58245bc00aa09616a0471a0c7e7` |
| Replayed object SHA-256 | `8441bd770d3b44ac02601cdf4fdbb64120ca398c9f62d6e10e83a4f1b90ba49b` |
| Axioms for RH, the implication and the closed theorem | `propext`, `Classical.choice`, `Quot.sound` |
| Kernel replay of Unconditional | Passed |

## Records

- [2 December transcript](2026-12-02.txt) reproduces the original final audit with one local cache provenance line omitted. The public RH manifest is identified in [Dependencies](../DEPENDENCIES.md).
- [RH revision check](2026-12-15/pin.log) records the source tree and Main blob. Its two checksum lines cover the Lake manifest and lakefile, respectively. [Archive verification](2026-12-15/restore.log) covers all 149,395 files.
- [Mathlib cache excerpt](2026-12-15/mathlib-excerpt.log) retains the last two lines of the download output. [Analytic build](2026-12-15/analytic.log) records compiler, package pins, 90 modules and three upstream linter warnings.
- [Conditional proof](2026-12-15/conditional.log) records nine module replays, the exact-type check, 19 axiom reports and the extra traversal of the conditional proof bodies.
- [Closed proof](2026-12-15/closed.log) records the final compile, three transitive axiom reports, object digest and separate kernel replay. The compile took 2,272.9 seconds and replay took 1,739.4 seconds.

## Scope of the clean run

The 15 December run used an empty native Linux build directory, the installed stock 4.36.0 toolchain, fresh Git fetches, a fresh Mathlib cache restore and a fresh extraction of digest-checked community RH archives from local compressed storage. All 90 analytic dependency modules and all local proof modules were rebuilt. No earlier Karatsuba or analytic objects were inputs. The newly compiled final object was compared byte for byte with the archived one after replay.

The [reproduction stages](../REPRODUCE.md) were run separately, with three analytic workers and the RH restore overlapping compilation. The repository wrapper runs them sequentially by default. Each local replay checks a module against its imports. The external Mathlib and RH objects remain trusted inputs to this check.

The public download path was tested separately with an empty cache. After the host rejected the initial Python client, the released curl client fetched the pinned manifest and the first 512 archives and verified their digests. The complete restore used the local compressed archives described above.
