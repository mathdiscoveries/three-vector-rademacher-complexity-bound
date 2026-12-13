# `ThreeVectorRademacher`: Pure-Kernel Lean 4 Formalization (Sharp `(1 + √2) / 2` Three-Vector Rademacher Complexity)

This library is a standalone, pure-kernel Lean 4 (`v4.35.0`) formalization for `three-vector-rademacher-complexity-bound`, packaged with a standalone Palomar Comparator specification (`Challenge.lean`, `Solution.lean`, `comparator.json`) and kernel-checked hypothesis-satisfiability and definition tests (`ThreeVectorRademacher/Sanity.lean`). `Challenge.lean` intentionally holds the `6` Palomar Comparator specification `sorry` placeholders (`6/6` total claims, `7` `.lean` files total), while `Solution.lean` and the `10` explicitly queried declarations in `Verify.lean` (`4` named public definitions in `Defs.lean` and `6` compared theorems in `Basic.lean`) compile under default kernel limits, depend solely on Lean 4's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and use zero `sorry`, `admit`, custom `axiom`, `opaque`, `unsafe`, `implemented_by`, `extern`, `set_option maxHeartbeats`, `set_option maxRecDepth`, or `native_decide`.

**Coverage Summary:** **`6` of `6` (`100%`)** main results and **`6` of `6` (`100%`)** abstract claims (**`6` of `6` [`100%`] total compared claims**) are proved `exact` unconditionally in pure Lean 4 kernel:
- Main sharp upper bound `radMaxThree v₁ v₂ v₃ ≤ (1 + √2) / 2` for every `n ≥ 1` and three unit-ball vectors (`rademacher_max_three_le`).
- Sharp single-vector shifted-hinge theorem `radHinge v ≤ (√2 - 1) / 2` for every `n` and unit-ball vector (`rademacher_hinge_le`).
- Universal exact attainment `(1 + √2) / 2` for all `n ≥ 2` (`rademacher_max_three_sharp_all_n`).
- Direct dimension-`2` exactness (`rademacher_max_three_n2_exact`).
- Explicit failure above the bound for radius `R > (1 + √2) / 2` in every dimension `n ≥ 1` (`strict_necessity_unit_ball`).
- Six-state equiprobable mean-zero unit-variance triple attaining expected maximum `√(3 / 2) > (1 + √2) / 2` (`non_rademacher_symmetric_obstruction`; joint sign symmetry holds for the concrete 6-row proof witness in `Basic.lean` rather than as an explicit conjunct of the compared existential statement).

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
