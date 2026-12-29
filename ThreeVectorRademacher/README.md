# `ThreeVectorRademacher`: Pure-Kernel Lean 4 Formalization (Sharp `(1 + √2) / 2` Three-Vector Rademacher Complexity)

This library is a standalone, pure-kernel Lean 4 (`v4.35.0`) formalization for `three-vector-rademacher-complexity-bound`, packaged with a standalone Palomar Comparator specification (`Challenge.lean`, `Solution.lean`, `comparator.json`) and kernel-checked hypothesis-satisfiability and definition tests (`ThreeVectorRademacher/Sanity.lean`). `Challenge.lean` intentionally holds the `7` Palomar Comparator specification `sorry` placeholders (`7/7` compared theorems, `7` `.lean` files total), while `Solution.lean` and the `14` explicitly queried declarations in `Verify.lean` (`4` named public definitions and `3` witness definitions in `Defs.lean`, and `7` compared theorems in `Basic.lean`) compile under default kernel limits, depend solely on Lean 4's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and use zero `sorry`, `admit`, custom `axiom`, `opaque`, `unsafe`, `implemented_by`, `extern`, `set_option maxHeartbeats`, `set_option maxRecDepth`, or `native_decide`.

**Coverage Summary:** **`3` of `3` (`100%`)** main results and **`4` of `4` (`100%`)** abstract claims, with **`4`** supporting compared results (**`7` of `7` [`100%`] compared theorems**, with `6` of `6` binder-bearing hypothesis-satisfiability witnesses checked in `Sanity.lean` and `C06` closed), are proved `exact` unconditionally in pure Lean 4 kernel:

Main results (`3` of `3`):
- Main sharp upper bound `radMaxThree v₁ v₂ v₃ ≤ (1 + √2) / 2` for every `n ≥ 1` and three unit-ball vectors (`rademacher_max_three_le`, `C01`).
- Sharp single-vector shifted-hinge theorem `radHinge v ≤ (√2 - 1) / 2` for every `n` and unit-ball vector (`rademacher_hinge_le`, `C02`).
- Universal exact attainment `(1 + √2) / 2` for all `n ≥ 2` (`rademacher_max_three_sharp_all_n`, `C03`).

Supporting compared results (`4`):
- Six-state equiprobable mean-zero unit-variance triple attaining expected maximum `√(3 / 2) > (1 + √2) / 2` (`non_rademacher_symmetric_obstruction`, `C06`; `in_main: false`, `in_abstract: true`; the proof directly checks the six-state witness obtained by averaging the two 3-cycle derangements in N. Papadatos (2016), Example 3.1; joint sign symmetry holds for the concrete 6-row proof witness in `Basic.lean` rather than as an explicit conjunct of the compared existential statement).
- Direct dimension-`2` pigeonhole proof specializing `C01` (`rademacher_max_three_n2_exact`, `C04`; `in_main: false`, `in_abstract: false`).
- Sufficient radius counterexample for `R > (1 + √2) / 2` in every dimension `n ≥ 1` (`strict_necessity_unit_ball`, `C05`; `in_main: false`, `in_abstract: false`, formalizing only this uniform `R > (1 + √2) / 2` witness rather than strict necessity of unit radius at `n = 1`).
- Universal sharpness at the named hybrid witness `hybridV1`, `hybridV2`, `hybridV3` defined in `Defs.lean` (`rademacher_max_three_sharp_hybrid`, `C07`; `in_main: false`, `in_abstract: false`).

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
