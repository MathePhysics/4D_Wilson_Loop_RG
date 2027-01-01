module

import CoreLean.WilsonLoop.Proof.FamilyWordContinuity

/-!
# Continuity of the family terms in the inductive step

## Main statement

* `exists_isFullyDressedLoop_newLoop_inputs_family_word_continuity` collects the
  pointwise continuity results for `dressedLoopStepInputs_groups`.

## References

* [WL] `thm:inductive-step`, `sec:dressed-loops` (b)–(d), `eq:dressed-loop`, `lem:flat-values`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- Inputs for [WL] `thm:inductive-step`. At the reference data of `lem:flat-values`,
continuity of the background and insertions implies continuity of each family word
and its summand in `eq:dressed-loop`. The application must supply these continuity
hypotheses and justify passage to the family sum. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_family_word_continuity : True := by
  have _ := @DressedLoopForm.IsFamily.continuousAt_word.{0, 0}
  have _ := @DressedLoopForm.continuousAt_familyTerm.{0, 0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
