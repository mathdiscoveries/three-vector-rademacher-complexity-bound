# Sharp (1 + sqrt(2))/2 Three-Vector Finite-Class Rademacher Complexity Bound

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/three-vector-rademacher-complexity-bound
- **Toolchain:** `leanprover/lean4:v4.35.0` (Mathlib `v4.35.0`)
- **Coverage:** **7 of 7 (100%)** compared theorems (**3 of 3** main results: two core theorems `rademacher_max_three_le` and `rademacher_hinge_le`, and universal sharpness `rademacher_max_three_sharp_all_n`; plus **4** supporting compared results: the 6-state non-Rademacher obstruction `non_rademacher_symmetric_obstruction`, an instance of the construction in Papadatos (2016), Example 3.1; the direct `n = 2` pigeonhole proof `rademacher_max_three_n2_exact`, the sufficient radius counterexample `strict_necessity_unit_ball` for `R > (1 + sqrt(2))/2`, and the named hybrid witness `rademacher_max_three_sharp_hybrid` using `hybridV1`, `hybridV2`, `hybridV3` defined in `ThreeVectorRademacher/Defs.lean`; the **4 of 4** abstract claims are the 3 main results and the obstruction), `14` explicitly queried declarations in `ThreeVectorRademacher/Verify.lean` (`4` named public definitions and the `3` witness definitions in `ThreeVectorRademacher/Defs.lean`, and the `7` compared theorems in `ThreeVectorRademacher/Basic.lean`), plus `20` separately compiled public tests and non-vacuity witnesses in `ThreeVectorRademacher/Sanity.lean`, `0` `sorry` outside `Challenge.lean`, `0` `native_decide`, standard Lean axioms `{propext, Classical.choice, Quot.sound}` only.
- **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Structure

- `Challenge.lean`: Standalone Palomar Comparator specification exposing `7` tactic-free public definitions (`sign`, `IsUnitBall`, `radMaxThree`, `radHinge`, `hybridV1`, `hybridV2`, `hybridV3`) and `7` compared theorems (`rademacher_max_three_le`, `rademacher_hinge_le`, `rademacher_max_three_sharp_all_n`, `rademacher_max_three_sharp_hybrid`, `rademacher_max_three_n2_exact`, `strict_necessity_unit_ball`, `non_rademacher_symmetric_obstruction`).
- `Solution.lean`: Re-exports `ThreeVectorRademacher` with complete pure-kernel proofs matching `Challenge.lean` (`comparator.json`).
- `ThreeVectorRademacher/Defs.lean`: Tactic-free public definitions, the named witness `hybridV1`, `hybridV2`, `hybridV3` included, matching `Challenge.lean` verbatim.
- `ThreeVectorRademacher/Basic.lean`: Pure-kernel proofs of all `7` compared theorems (lossless hinge decoupling, exact 2nd/4th and Khintchine 6th-moment upper bound, sextic sum-of-squares majorant for the spread regime, four-point orbit peeling and three quadratic interval majorants for the peaked regime, universal sharpness, `n = 2` pigeonhole proof, sufficient radius counterexample for every `n >= 1` and `R > (1 + sqrt(2))/2` — the identifier `strict_necessity_unit_ball` formalizes only this uniform `R > (1 + sqrt(2))/2` witness, not strict unit-radius necessity at `n = 1` — and a 6-state equiprobable mean-zero unit-variance triple attaining expected maximum `sqrt(3/2) > (1 + sqrt(2))/2`, where joint sign symmetry is a property of the explicit 6-row proof witness rather than an explicit conjunct of the compared existential statement).
- `ThreeVectorRademacher/Sanity.lean`: Affirmative and negative tests for all `7` public definitions and hypothesis-satisfiability witnesses for all `6` binder-bearing compared theorems.
- `ThreeVectorRademacher/Verify.lean`: `#check` and `#print axioms` audit covering the `4` named public definitions and the `3` witness definitions in `ThreeVectorRademacher/Defs.lean` and the `7` compared theorems in `ThreeVectorRademacher/Basic.lean` (`14` explicitly queried declarations; the `20` public theorems in `ThreeVectorRademacher/Sanity.lean` are compiled separately outside those queries).

## Building Locally

```bash
lake build
lake env lean ThreeVectorRademacher/Verify.lean
lake env lean ThreeVectorRademacher/Sanity.lean
```

For Palomar Comparator verification of `Challenge.lean` against `Solution.lean`, use the standalone `comparator.json` manifest at the repository root (comparing all `7` theorem declarations against `ThreeVectorRademacher`).

## Prior Work

The [companion archive](https://mathdiscoveries.org/results/three-vector-rademacher-complexity-bound) lists the following mathematical works cited in the manuscript. Unless an entry says otherwise, the manuscript’s reference screening covered only abstracts or metadata.

- **Barry C. Arnold (1980),** *Distribution-free bounds on the mean of the maximum of a dependent sample*, SIAM J. Appl. Math. 38, no. 1, 163–167 (`doi:10.1137/0138014`) — Sharp bounds `sqrt(n - 1)` and, for symmetric variables, `sqrt(n / 2)` on the mean maximum of `n >= 2` identically distributed variables with mean 0 and variance 1. For comparison, Arnold’s symmetric bound at `n = 3` equals `sqrt(3/2)`, the expected maximum in `non_rademacher_symmetric_obstruction`. The proof checks the six rows directly and neither invokes nor proves Arnold’s bounds. Only the abstract in the Crossref record was read.
- **Nickos Papadatos (2016),** *Maximizing the expected range from dependent observations under mean-variance information*, Statistics 50, no. 3, 596–629 (`doi:10.1080/02331888.2015.1074234`, `arXiv:1405.6884`) — Example 3.1 characterizes all extremal vectors of the expected range, in the homogeneous case of equal means and equal variances, by derangement matrices; the average of the two 3-cycle derangements is the six-state triple of `non_rademacher_symmetric_obstruction`. The Lean proof checks that triple directly; the characterization is not formalized. Read in full (arXiv version 2).
- **Anonymous (2026),** *A sharp stop-loss bound for Rademacher sums, the constant two in a concave comparison, and local extremal sets on the discrete cube*, Zenodo preprint (`doi:10.5281/zenodo.24548728`) — Proves `E(|S| - t)_+ <= (sqrt(2) - t)/2` for `t` in `[1/sqrt(2), 201/200]` and conjectures it on `[2 - sqrt(2), 2 sqrt(2) - sqrt(3)]` (Conjecture 10.1). By sign symmetry `rademacher_hinge_le` gives the lower endpoint `t = 2 - sqrt(2)`; that step is not in Lean. Background, not formalized in Lean. Read in full; unrefereed.
- **Pascal Massart (2000),** *Some applications of concentration inequalities to statistics*, Ann. Fac. Sci. Toulouse Math. (6) 9, no. 2, 245–303 (`doi:10.5802/afst.961`) — Classical Massart Finite Class Lemma (`sqrt(2 ln m)`).
- **Vidmantas Kastytis Bentkus and Dainius Dzindzalieta (2015),** *A tight Gaussian bound for weighted sums of Rademacher random variables*, Bernoulli 21, no. 2, 1231–1237 (`doi:10.3150/14-BEJ603`, `Zbl 1332.60064`) — Contextual background on tight Rademacher-Gaussian tail comparisons.
- **Nikita Zhivotovskiy and Steve Hanneke (2018),** *Localization of VC classes: beyond local Rademacher complexities*, Theoretical Computer Science 742, 27–49 (`doi:10.1016/j.tcs.2017.12.029`, `Zbl 1398.68471`; the 2016 conference version is `Zbl 1398.68472`) — Contextual background on local Rademacher complexities.
- **Friedrich Götze, Holger Sambale, and Arthur Sinulis (2021),** *Concentration inequalities for bounded functionals via log-Sobolev-type inequalities*, Journal of Theoretical Probability 34, no. 3, 1623–1652 (`doi:10.1007/s10959-020-01016-x`, `arXiv:1812.01092`) — Contextual background on generalized log-Sobolev concentration inequalities.
- **Giorgos Chasapis, Ruoyuan Liu, and Tomasz Tkocz (2022, published online 2021),** *Rademacher-Gaussian tail comparison for complex coefficients and related problems*, Proc. Amer. Math. Soc. 150, no. 3, 1339–1349 (`doi:10.1090/proc/15718`) — Contextual background on complex Rademacher-Gaussian tail comparisons.
- **Jacek Jakimiuk (2025),** *Stability of Khintchine inequalities with optimal constants between the second and the p-th moment for p >= 3* (`arXiv:2503.07001`) — Contextual background on Khintchine stability.
- **Lei Yu (2025; rev. 2026),** *On Average Distance, Level-1 Fourier Weight, and Chang's Lemma* (`arXiv:2504.02593v2`) — Contextual background on eventual Gaussian stop-loss domination for normalized Rademacher sums.
- **Soufiane Fafe (2026),** *Convex order under majorization for projections of ell-p balls* (`arXiv:2605.11451`) — Contextual background on convex order for projections of unit balls.
- **Woonyoung Chang (2026),** *Notes on constants for maxima of Rademacher averages* (`arXiv:2606.30411`) — Contextual background on maxima of independent equally weighted Rademacher averages.
- **Peigan Gao and Jian Qian (2026),** *Fourth-Moment Geometry of Rademacher Sums* (`arXiv:2608.17802`) — Contextual background on fourth-moment geometry of Rademacher sums.
- **Xinyuan Xie (2026),** *Stability of Szarek's inequality with best constant* (`arXiv:2610.07526`) — Contextual background on sharp Szarek stability.

The manuscript does not cite the following five works. The separate novelty check on December 26, 2026 recorded full-text reads of both Pinelis papers, Fang–Wang and Fang–Huang. It consulted Eaton’s result through Pinelis (2014) because the publisher blocked access to Eaton’s paper.

- Iosif Pinelis, "On the Bennett-Hoeffding inequality" ([arXiv:0902.4058](https://arxiv.org/abs/0902.4058)).
- Iosif Pinelis, "Optimum bounds for the distributions of martingales in Banach spaces" ([arXiv:1208.2200](https://arxiv.org/abs/1208.2200)).
- Xuan Fang, Tianyu Wang, "A Two-regime Khintchine Inequality and an Improved Bound on the Degree-1 Fourier Weight for Linear Threshold Functions" ([arXiv:2608.27908](https://arxiv.org/abs/2608.27908)).
- Yijia Fang, Hao Huang, "Average pairwise Hamming distance of a subset in a hypercube" ([arXiv:2610.40486](https://arxiv.org/abs/2610.40486)).
- Morris L. Eaton, "A Note on Symmetric Bernoulli Random Variables" ([doi:10.1214/aoms/1177696897](https://doi.org/10.1214/aoms/1177696897)).

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
