/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeVectorRademacher

/-!
# Implementation Axiom Audit for `ThreeVectorRademacher`

Audits all 14 public declarations across `ThreeVectorRademacher.Defs` (7 definitions, including
the 3 named witness definitions) and `ThreeVectorRademacher.Basic` (the 7 compared theorems declared
in `Challenge.lean`) via `#check` and `#print axioms`.
Generated and checked by AI systems.
-/

#check @ThreeVectorRademacher.sign
#print axioms ThreeVectorRademacher.sign
#check @ThreeVectorRademacher.IsUnitBall
#print axioms ThreeVectorRademacher.IsUnitBall
#check @ThreeVectorRademacher.radMaxThree
#print axioms ThreeVectorRademacher.radMaxThree
#check @ThreeVectorRademacher.radHinge
#print axioms ThreeVectorRademacher.radHinge
#check @ThreeVectorRademacher.hybridV1
#print axioms ThreeVectorRademacher.hybridV1
#check @ThreeVectorRademacher.hybridV2
#print axioms ThreeVectorRademacher.hybridV2
#check @ThreeVectorRademacher.hybridV3
#print axioms ThreeVectorRademacher.hybridV3

#check @ThreeVectorRademacher.rademacher_max_three_le
#print axioms ThreeVectorRademacher.rademacher_max_three_le
#check @ThreeVectorRademacher.rademacher_hinge_le
#print axioms ThreeVectorRademacher.rademacher_hinge_le
#check @ThreeVectorRademacher.rademacher_max_three_sharp_all_n
#print axioms ThreeVectorRademacher.rademacher_max_three_sharp_all_n
#check @ThreeVectorRademacher.rademacher_max_three_sharp_hybrid
#print axioms ThreeVectorRademacher.rademacher_max_three_sharp_hybrid
#check @ThreeVectorRademacher.rademacher_max_three_n2_exact
#print axioms ThreeVectorRademacher.rademacher_max_three_n2_exact
#check @ThreeVectorRademacher.strict_necessity_unit_ball
#print axioms ThreeVectorRademacher.strict_necessity_unit_ball
#check @ThreeVectorRademacher.non_rademacher_symmetric_obstruction
#print axioms ThreeVectorRademacher.non_rademacher_symmetric_obstruction
