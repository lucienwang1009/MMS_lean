# The Manickam–Miklós–Singhi theorem in Lean 4

[中文说明](README.zh-CN.md) · [Read the Lean proof alongside the paper](docs/proof-map.md)

Let $k$ be a positive integer and $n\ge 4k$. Among the $k$-element subsets of any $n$ labelled real numbers with nonnegative total, at least $\binom{n-1}{k-1}$ have nonnegative sum. Subsets are counted by their labels, so repeated values are allowed and a sum of zero counts.

This repository formalizes that counting bound from *Counting Nonnegative k-Sums for n ≥ 4k*. Both entry points export the same statement.

| Proof | Lean import | Public theorem | Small ranks |
|---|---|---|---|
| Paper (default) | `import MMSFormal` | `MMSFormal.manickam_miklos_singhi` | Cites the small-rank result |
| Complete | `import MMSFormal.Complete` | `MMSFormal.Complete.manickam_miklos_singhi` | Proves the small-rank result in Lean |

Both proofs reduce the problem to the open starting interval $4k<n<5k$. For $1\le k\le7$ on that interval, the paper entry uses one additional axiom, `MMSFormal.Literature.small_rank`. The complete entry proves the same premise. Its audited axiom list is `propext`, `Classical.choice`, and `Quot.sound`. [Shared induction](MMSFormal/Edition24/Routing.lean) · [Literature assumption](MMSFormal/Literature/SmallRank.lean) · [Complete proof](MMSFormal/Complete.lean)

The main reduction and the arguments from Appendices A and B live in [MMSFormal/Edition24](MMSFormal/Edition24). [MMSFormal/Certificates](MMSFormal/Certificates) contains the numerical witnesses and the proofs that turn them into probability bounds. [MMS37](MMS37) retains its historical name from the $(37,8)$ case and supplies finite-population lemmas for general sizes.

## Build and audit

From the repository root, use Lean 4.24.0 and Python 3.10 or newer. With elan installed, the pinned toolchain is selected automatically. The first command fetches mathlib's precompiled dependencies. [Toolchain](lean-toolchain) · [Dependency lock](lake-manifest.json)

```sh
./lakew exe cache get
./check                  # paper entry
./check complete         # complete entry
```

Each check compares the 61 Appendix C records with the Lean declarations, builds the selected proof and audits its statement, axioms and certificate dependencies. The complete proof also uses 204 small-rank fixed records and 55 small-rank two-mark rectangles. To reduce parallel memory use, set `MMS_CHECK_JOBS=1` before the check. To build just an entry point, use `lake build` or `lake build +MMSFormal.Complete`. [Paper audit](Audit.lean) · [Complete audit](AuditComplete.lean)

## Reproduce Appendix C

The original supplementary programs and data are bundled in [paper/verification](paper/verification). The following two commands can be run independently of Lean.

```sh
python3 scripts/check_edition24_sources.py   # compare paper inputs with Lean, standard library only
python3 paper/verification/verify.py         # run the paper's four verification groups, requires NumPy and SymPy
```

To compare a separate copy of the supplement, pass its directory to the comparison script or set `MMS_EDITION24_SOURCES` when running `./check`. Run the paper verifier with Python assertions enabled. The paper supplement reports Python 3.12.14, NumPy 2.3.5 and SymPy 1.14.0. For the proof of how these inequalities imply the count, including the few places Lean uses a different argument, see the [section-by-section proof map](docs/proof-map.md).
