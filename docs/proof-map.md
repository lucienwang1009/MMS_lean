# From the 24-page proof to Lean

Theorem 2.1 concerns a labelled population of size $n$. When $n \ge 4k$ and its total is nonnegative, at least `(n-1).choose (k-1)` of its $k$-subsets have nonnegative sum. Both public Lean theorems state this counting inequality. The equivalence with the manuscript’s probability bound $F \ge k/n$ is `MMS.star_iff_probability`. The extremal equalities for $p_k(n)$ and $m(n,k)$ and the hypergeometric consequence in Corollary 2.4 are outside the public statements. [Counting and probability](../MMSFormal/Counting.lean)

| Entry point | Small-rank input on `4*k < n ∧ n < 5*k` |
|---|---|
| [MMSFormal.manickam_miklos_singhi](../MMSFormal.lean) | Follows the paper in citing the result for ranks 1–7, represented by the explicit [literature axiom](../MMSFormal/Literature/SmallRank.lean). |
| [MMSFormal.Complete.manickam_miklos_singhi](../MMSFormal/Complete.lean) | Supplies the same premise with `MMSFormal.Complete.small_rank`, proved in Lean. |

## Following the main argument

| Manuscript | Mathematical step and Lean source |
|---|---|
| §§1–2, Theorem 2.2 and Lemma 2.3 | The open interval $4k<n<5k$ supplies the starting cases. `star_multiple`, `star_add_sample` and `star_packets` handle divisibility, propagation from $n-k$, and grouping. `star_of_inductive_strip` combines these by strong induction, and `star_of_small_rank` discharges the remaining starting cases. [Counting](../MMSFormal/Counting.lean) · [Grouping](../MMSFormal/Packets.lean) · [Induction](../MMSFormal/Edition24/Induction.lean) · [Starting cases](../MMSFormal/Edition24/Routing.lean) |
| §3, Lemmas 3.1–3.3 | Sampling moments and the lower bound at the mean are used to bound win probabilities. Lemma 3.3 controls the covariance of two disjoint samples. [Second and fourth moments and finite Veraar bound](../MMS.lean) · [Third moment](../MMS37/Population.lean) · [joint_covariance](../MMSFormal/Spectral/Comparison.lean) |
| §4, Lemma 4.1 and Proposition 4.2 | Omitting a large negative entry gives a one-sided bound. A large positive entry uses the disjoint-sample comparison and a complement bound. [negative_exit](../MMSFormal/NegativeExit.lean) · [continuous_positive](../MMSFormal/Spectral/Continuous.lean) |
| §§5.1–5.2, Lemma 5.1 and Propositions 5.2–5.3 | Sampling-moment identities convert eighth- and twelfth-degree polynomial bounds into probability estimates. The lower, middle and upper density ranges are then covered separately. [Degree eight](../MMSFormal/Certificates/MomentEightSampling.lean) · [Degree twelve](../MMSFormal/Certificates/MomentTwelveSampling.lean) · [Lower range](../MMSFormal/Edition24/Routing.lean) · [Middle and upper ranges](../MMSFormal/Edition24/Continuous.lean) |
| §§5.3–5.4, Theorem 5.4 and Lemmas 5.5–5.6 | At population size $3s+1$, `boundary_population` proves the lower bound for $2 \le s \le 10$, and `boundary_attained` gives the equality example. Deletion of a random marked negative supplies the other complement estimates. `FixedEight.certified_population` finishes the eight individual pairs. [Boundary and complement estimates](../MMSFormal/Edition24/NegativeComplements.lean) · [marked_deletion](../MMSFormal/Edition24/NegativeLayers.lean) · [Eight fixed pairs](../MMSFormal/Edition24/FixedEight.lean) |

The `MMS37` namespace originates in the size-37 case. Its branch probabilities and moment identities quantify over arbitrary finite populations and sample sizes. The specific estimate at $(37,8)$ lives in Appendix B.5’s `Pair37` module. [Population definitions](../MMS37/Population.lean) · [Conditional bounds](../MMS37/Branch.lean)

## Two marked entries and averaged moments

**Appendix A, Proposition 5.2.** The paper states its two-mark rectangles directly. Lean proves the bounds needed in Proposition 5.3 inside the strong induction. On the largest lower rectangle, `Largest.inductive_population` uses `diagonal_frame` for $M \le D$. For $D \le M$ it splits into three regions and uses the smaller-population hypothesis on the branch containing both marks. The middle and upper rectangles also take this hypothesis explicitly. Lemma A.1 gives the quartic bound used in the moment estimates. The boundary $n=4k+1$ uses the one-label padding argument of §A.4. [Quartic bound](../MMSFormal/Edition24/Quartic.lean) · [Largest lower rectangle](../MMSFormal/Edition24/PaddingLargest.lean) · [Large minimum magnitude](../MMSFormal/Edition24/TwoUpperHighD.lean) · [Large maximum](../MMSFormal/Edition24/TwoUpperLargeM.lean) · [Padding and coupling](../MMSFormal/Edition24/Padding.lean)

**Appendix B.** Lemma B.1 becomes `variance_identity_six`. The paper uses endpoint estimates and a one-variable square for the twelve small-maximum cases in §B.3. Lean clears the positive denominators and checks a quartic at each of $9 \times 7 = 63$ pairs of Bernstein indices per row, for $12 \times 63 = 756$ control quartics. These checks support the analytic argument and are counted separately from Appendix C’s archived probability rows. [Variance identity (§B.1)](../MMSFormal/Edition24/Sextic.lean) · [Fixed-size omission (§B.2)](../MMSFormal/Edition24/FixedOmission.lean) · [Uniform controls (§B.3)](../MMSFormal/Edition24/SexticUniformControls.lean) · [Twelve cases](../MMSFormal/Edition24/SexticUniformTable.lean) · [Boundary (§B.4)](../MMSFormal/Edition24/SexticBoundaryCover.lean) · [Two residual draws at (37,8) (§B.5)](../MMSFormal/Edition24/Pair37.lean)

## Appendix C and the 61 probability rows

| Manuscript group | Continuous moment rows | Continuous one-mark octics | Fixed rows | Total |
|---|---:|---:|---:|---:|
| Lower | 16 | 0 | 0 | 16 |
| Middle, including the four complement rows | 5 | 5 | 0 | 10 |
| Upper | 0 | 10 | 0 | 10 |
| Fixed | 0 | 0 | 25 | 25 |
| **Total** | **21** | **15** | **25** | **61** |

The middle group has five continuous moment rows and five one-mark octics. Of the five moment rows, one is the degree-twelve unmarked middle estimate and four bound the complements in §4. The middle-range complement uses degree eight, and each of the three lower-range complements uses degree twelve. The fixed group contains 23 one-mark rows and two unmarked rows. The complete entry additionally uses 204 fixed small-rank rows and 55 small-rank two-mark rectangles. The audits traverse the proofs from their public declarations and compare the individual row identifiers. [Audit logic](../MMSAudit.lean) · [Literature entry audit](../Audit.lean) · [Complete entry audit](../AuditComplete.lean) · [Coefficient comparison with the supplement](../scripts/check_edition24_sources.py)
