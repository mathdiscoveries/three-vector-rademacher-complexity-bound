# Sharp (1 + sqrt(2))/2 Three-Vector Finite-Class Rademacher Complexity Bound

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/three-vector-rademacher-complexity-bound
- **Toolchain:** `leanprover/lean4:v4.35.0` (Mathlib `v4.35.0`)
- **Coverage:** **6 of 6 (100%)** compared theorems (**6 of 6** main results, **6 of 6** abstract claims), `10` explicitly queried declarations in `ThreeVectorRademacher/Verify.lean` (`4` named public definitions in `ThreeVectorRademacher/Defs.lean` and `6` compared theorems in `ThreeVectorRademacher/Basic.lean`), plus `13` separately compiled public tests and non-vacuity witnesses in `ThreeVectorRademacher/Sanity.lean`, `0` `sorry` outside `Challenge.lean`, `0` `native_decide`, standard Lean axioms `{propext, Classical.choice, Quot.sound}` only.
- **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Structure

- `Challenge.lean`: Standalone Palomar Comparator specification exposing `4` tactic-free public definitions (`sign`, `IsUnitBall`, `radMaxThree`, `radHinge`) and `6` compared theorems (`rademacher_max_three_le`, `rademacher_hinge_le`, `rademacher_max_three_sharp_all_n`, `rademacher_max_three_n2_exact`, `strict_necessity_unit_ball`, `non_rademacher_symmetric_obstruction`).
- `Solution.lean`: Re-exports `ThreeVectorRademacher` with complete pure-kernel proofs matching `Challenge.lean` (`comparator.json`).
- `ThreeVectorRademacher/Defs.lean`: Tactic-free public definitions matching `Challenge.lean` verbatim.
- `ThreeVectorRademacher/Basic.lean`: Pure-kernel proofs of all `6` compared theorems (lossless hinge decoupling, exact 2nd/4th and Khintchine 6th-moment upper bound, sextic sum-of-squares majorant for the spread regime, four-point orbit peeling and three quadratic interval majorants for the peaked regime, universal sharpness, `n = 2` pigeonhole proof, failure of the bound for every `n >= 1` and radius `R > (1 + sqrt(2))/2`, and a 6-state equiprobable mean-zero unit-variance triple attaining expected maximum `sqrt(3/2) > (1 + sqrt(2))/2`, where joint sign symmetry is a property of the explicit 6-row proof witness rather than an explicit conjunct of the compared existential statement).
- `ThreeVectorRademacher/Sanity.lean`: Affirmative and negative tests for all `4` public definitions and hypothesis-satisfiability witnesses for all `5` binder-bearing compared theorems.
- `ThreeVectorRademacher/Verify.lean`: `#check` and `#print axioms` audit covering the `4` named public definitions in `ThreeVectorRademacher/Defs.lean` and the `6` compared theorems in `ThreeVectorRademacher/Basic.lean` (`10` explicitly queried declarations; the `13` public theorems in `ThreeVectorRademacher/Sanity.lean` are compiled separately outside those queries).

## Building Locally

```bash
lake build
lake env lean ThreeVectorRademacher/Verify.lean
lake env lean ThreeVectorRademacher/Sanity.lean
```

For Palomar Comparator verification of `Challenge.lean` against `Solution.lean`, use the standalone `comparator.json` manifest at the repository root (comparing all `6` theorem declarations against `ThreeVectorRademacher`).

## Prior Work

Related background works logged in the companion archive (https://mathdiscoveries.org/results/three-vector-rademacher-complexity-bound; abstracts or metadata checked, full texts unread):

- **Pascal Massart (2000),** *Some applications of concentration inequalities to statistics*, Ann. Fac. Sci. Toulouse Math. (6) 9, no. 2, 245–303 (`doi:10.5802/afst.961`) — Classical Massart Finite Class Lemma (`sqrt(2 ln m)`).
- **Vidmantas Kastytis Bentkus and Dainius Dzindzalieta (2015),** *A tight Gaussian bound for weighted sums of Rademacher random variables*, Bernoulli 21, no. 2, 1231–1237 (`doi:10.3150/14-BEJ603`, `Zbl 1332.60064`) — Contextual background on tight Rademacher-Gaussian tail comparisons.
- **Nikita Zhivotovskiy and Steve Hanneke (2018),** *Localization of VC classes: beyond local Rademacher complexities*, Theoretical Computer Science 742, 27–49 (`doi:10.1016/j.tcs.2017.12.029`, `Zbl 1398.68471` / `Zbl 1398.68472`) — Contextual background on local Rademacher complexities.
- **Friedrich Götze, Holger Sambale, and Arthur Sinulis (2021),** *Concentration inequalities for bounded functionals via log-Sobolev-type inequalities*, Journal of Theoretical Probability 34, no. 3, 1623–1652 (`doi:10.1007/s10959-020-01016-x`, `arXiv:1812.01092`) — Contextual background on generalized log-Sobolev concentration inequalities.
- **Giorgos Chasapis, Ruoyuan Liu, and Tomasz Tkocz (2021),** *Rademacher-Gaussian tail comparison for complex coefficients and related problems*, Proc. Amer. Math. Soc. 150, no. 3, 1339–1349 (`doi:10.1090/proc/15718`) — Contextual background on complex Rademacher-Gaussian tail comparisons.
- **Jacek Jakimiuk (2025),** *Stability of Khintchine inequalities with optimal constants between the second and the p-th moment for p >= 3* (`arXiv:2503.07001`) — Contextual background on Khintchine stability.
- **Soufiane Fafe (2026),** *Convex order under majorization for projections of ell-p balls* (`arXiv:2605.11451`) — Contextual background on convex order for projections of unit balls.
- **Woonyoung Chang (2026),** *Notes on constants for maxima of Rademacher averages* (`arXiv:2606.30411`) — Contextual background on maxima of independent equally weighted Rademacher averages.
- **Peigan Gao and Jian Qian (2026),** *Fourth-Moment Geometry of Rademacher Sums* (`arXiv:2608.17802`) — Contextual background on fourth-moment geometry of Rademacher sums.
- **Xinyuan Xie (2026),** *Stability of Szarek's inequality with best constant* (`arXiv:2610.07526`) — Contextual background on sharp Szarek stability.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
