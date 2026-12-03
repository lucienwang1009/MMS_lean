Before I tell the story of this proof, __I want to thank my boyfriend, Jacopo Guidolin. He has been by my side through the hardest years of my PhD. I’ve learned from him that there’s more to life than whether I succeed or fail, and that some things are worth doing just for the fun of it.__

My name is Jianhang Ai, and I’m a PhD student at the Czech Technical University in Prague. For several years, I’ve worked on questions related to the Manickam–Miklós–Singhi (MMS) conjecture under the guidance of Professor Ondřej Kuželka and Professor Christos Pelekis. Thank you for all the help they've given me. I am very grateful to get to know them. Ondřej has always been patient and tolerant to me. Christos has imparted a lot of wisdom to me. 

__How the proof came together__
On November 17, the day Astra 6.2 was released, I was working on a conjecture related to MMS. With Astra’s help, I found a proof of MMS itself for \(n \ge 22k\). By the end of that night, I’d brought the bound down to \(n \ge 4.15k\).

On November 22, I completed the proof for the full conjectured range of \(n \ge 4k\). I’m grateful to my friend Lucien Wang (Yuanhong Wang), who helped me set up this repository for the Lean formalization.

My collaborator and I thought of that first proof as a mine. We wanted to keep digging in the hope of finding a proof from the Book, one that would let us see at a glance why \(4k\) is enough.

On November 30, a group from Nanjing University posted a paper proving MMS for \(n \ge 4k\). That’s when I decided to make this repository public. 

I’m sad about how this turned out. I suppose this is part of doing mathematics in the age of AI, and I imagine things will only get wilder from here. __I want to thank my boyfriend again, and hope everybody happy everyday.__

__ Good news updates: We are collaborating now. Thank you for involving me, Dr. Fan and Dr. Chen__

# Badminton is not bad, suckers:)


# The Manickam–Miklós–Singhi theorem in Lean 4

[Read the Lean proof alongside the paper](docs/proof-map.md)

Let $k$ be a positive integer and $n\ge 4k$. Among the $k$-element subsets of any $n$ labelled real numbers with nonnegative total, at least $\binom{n-1}{k-1}$ have nonnegative sum. Subsets are counted by their labels, so repeated values are allowed and a sum of zero counts.

This repository formalizes that counting bound from *Counting Nonnegative k-Sums for n ≥ 4k*. Both entry points export the same statement.

| Proof | Lean import | Public theorem | Small ranks |
|---|---|---|---|
| Paper (default) | `import MMSFormal` | `MMSFormal.manickam_miklos_singhi` | Cites the small-rank result |
| Complete | `import MMSFormal.Complete` | `MMSFormal.Complete.manickam_miklos_singhi` | Proves the small-rank result in Lean |

Both proofs reduce the problem to the open starting interval $4k<n<5k$. For $1\le k\le7$ on that interval, the paper entry uses one additional axiom, `MMSFormal.Literature.small_rank`. The complete entry proves the same premise. Its audited axiom list is `propext`, `Classical.choice`, and `Quot.sound`. [Shared induction](MMSFormal/Part05StartingInterval/StartingInterval.lean) · [Complete proof](MMSFormal/Complete.lean)

## Source in paper order

| Paper | Lean sources |
|---|---|
| §1 | [Indexed populations and winning samples](MMSFormal/Part01Preliminaries) |
| §2 | [Counting, propagation and grouping](MMSFormal/Part02MainResults) |
| §3 | [Sampling moments and disjoint samples](MMSFormal/Part03Sampling) |
| §4 | [Large positive and negative entries](MMSFormal/Part04LargeEntries) |
| §5 | [Three density ranges and eight fixed pairs](MMSFormal/Part05StartingInterval) |
| Appendix A | [Conditioning on two extreme entries](MMSFormal/PartA_TwoMarkedEntries) |
| Appendix B | [Averaged moments and boundary estimates](MMSFormal/PartB_AveragedMoments) |
| Appendix C | [Exact checks of the archived probability rows](MMSFormal/PartC_ExactVerification) |

Within `SmallRank/`, the default entry needs one module, `Literature.lean`, which declares the cited assumption. The complete entry imports the modules proving the small-rank bound on the same starting interval. [Literature assumption](MMSFormal/SmallRank/Literature.lean) · [Small-rank proofs](MMSFormal/SmallRank)

## Build and audit

From the repository root, use Lean 4.24.0 and Python 3.10 or newer. With elan installed, the pinned toolchain is selected automatically. The first command fetches mathlib's precompiled dependencies. [Toolchain](lean-toolchain) · [Dependency lock](lake-manifest.json)

```sh
./lakew exe cache get
./check                  # paper entry
./check complete         # complete entry
```

Each check compares the 61 Appendix C records with the Lean declarations, builds the selected proof and audits its statement, axioms and certificate dependencies. The complete proof also uses 204 small-rank fixed records and 55 small-rank two-mark rectangles. To reduce parallel memory use, set `MMS_CHECK_JOBS=1` before the check. To build just an entry point, use `lake build` or `lake build +MMSFormal.Complete`. [Paper audit](Audit.lean) · [Complete audit](AuditComplete.lean)

## Requirements

Measured on the latest `school_server` reference run. Your results will vary.

| Resource | Incremental check | Clean project build |
|---|---|---|
| Wall-clock time | 3.51 s paper edition / 3.30 s complete edition | 48 min 20 s for both entries in one parallel run |
| Single Lean process RAM | Unrecorded | 22.7 GiB RSS observed for `MomentTwelveCheckTwelve` |
| Total build RAM | Unrecorded | At least 210 GiB observed across the parallel build |
| Disk | 9.4 GiB for the retained `.lake` directory | Same retained build, including mathlib and the Lean toolchain |

Three qualifications on those figures:

- The clean-build timing reused mathlib and two bootstrap modules.
- The RAM figures are observed samples, not recorded peaks. The build does not establish a minimum RAM requirement.
- The parallel reference run used a separate 328 GiB cap.

`MMS_CHECK_JOBS` defaults to `2` and controls certificate concurrency. Set it to `1` to process one heavy module at a time, which lowers peak memory at the cost of wall-clock time. `MMS_MEMORY_MAX` defaults to `64G` for the managed `systemd-run` scope, where `systemd-run` is available.

If you only want to inspect the formal statement or run the Appendix C comparison, neither the full build nor this memory budget is needed: `python3 scripts/check_edition24_sources.py` uses the standard library alone.

## Reproduce Appendix C

The original supplementary programs and data are bundled in [paper/verification](paper/verification). The following two commands can be run independently of Lean.

```sh
python3 scripts/check_edition24_sources.py   # compare paper inputs with Lean, standard library only
python3 paper/verification/verify.py         # run the paper's four verification groups, requires NumPy and SymPy
```

To compare a separate copy of the supplement, pass its directory to the comparison script or set `MMS_EDITION24_SOURCES` when running `./check`. Run the paper verifier with Python assertions enabled. The paper supplement reports Python 3.12.14, NumPy 2.3.5 and SymPy 1.14.0. For the proof of how these inequalities imply the count, including the few places Lean uses a different argument, see the [section-by-section proof map](docs/proof-map.md).
