# Sources, versions and licences

The original Karatsuba proof, verification tools and documentation in this repository are © 2026 GearoidDC and distributed under [GPL-3.0-only](LICENSE). The following third-party materials retain their own terms.

| Component | Fixed version and use |
| --- | --- |
| [Lean and Lake](https://github.com/leanprover/lean4/tree/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) | Linux x86-64, Lean 4.36.0, compiler `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. Stock LeanChecker and leantar from that toolchain. |
| [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, Apache-2.0. The build checks the [Lake manifest](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/lake-manifest.json) by SHA-256 and checks all eight package revisions. |
| [conjectures-lean](https://github.com/senamakel/conjectures-lean/tree/f34a5482921096c7f0a7c40e43aca1dc21987635/conjectures) | `f34a5482921096c7f0a7c40e43aca1dc21987635`. The [GPLv3 upstream](https://github.com/senamakel/conjectures-lean/blob/f34a5482921096c7f0a7c40e43aca1dc21987635/LICENSE) supplies erdos-985, lindelof-rh, littlewood-rh and mertens-rh. The relevant analytic targets are `Littlewood.Main` and `Mertens.SharpInvZetaHalf`. |
| [Community RH](https://github.com/leanprover-community/riemann-hypothesis/tree/507a75d91d131d627b380df4e32f6e9fb21dd067) | `507a75d91d131d627b380df4e32f6e9fb21dd067`. The exact `src` tree is `0ba0b4d44fa26b97a376ec10889be6b553237103`. The [manifest](https://rh-cache.taucetiproject.org/ci/module-manifests/af49e586c8a073ca0de4669cc68e32604a014b00bf574c931b0a47c2d0fe81f9.jsonl.gz) has SHA-256 `af49e586c8a073ca0de4669cc68e32604a014b00bf574c931b0a47c2d0fe81f9`. |
| [Left to Solve](https://github.com/lefttosolve2/open-math-agents/blob/2b76c869512a541c68a9f90a3558b144faa059c4/statements/mo-273412.lean) | `2b76c869512a541c68a9f90a3558b144faa059c4`, Git blob `c8db1684456cc46bf4d7089e4c9ac5e0397c311a`. The same blob occurs in the [original checker snapshot](https://github.com/lefttosolve2/open-math-agents/blob/f42c3706496c0c2102a87ee4d8f6745fbf3ac20d/statements/mo-273412.lean). |

The [statement fixture](registry/mo-273412.lean.txt) is an unmodified copy with a text extension. Its header, [upstream notice](registry/NOTICE) and [Apache-2.0 licence](licenses/Apache-2.0.txt) are preserved. Copyright 2026 Guillaume Baud and the Left to Solve contributors. The generated examples in the build directory use its proposition with new proof terms.

The Erdős 985 project includes an Apache-2.0 port of [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/a4fb6989b07e9c76b511807ae93e33e25b820e9b). See its [dependency notice](https://github.com/senamakel/conjectures-lean/blob/f34a5482921096c7f0a7c40e43aca1dc21987635/conjectures/erdos-985/Vendor/PNT/NOTICE.md).

The [community RH licence note](https://github.com/leanprover-community/riemann-hypothesis/blob/507a75d91d131d627b380df4e32f6e9fb21dd067/README.md#license) says the original submission was published without a licence and mirrored for verification. No RH source, archive or compiled module is redistributed here. The verification procedure obtains the external dependency separately. This repository’s licence grants no rights over it.
