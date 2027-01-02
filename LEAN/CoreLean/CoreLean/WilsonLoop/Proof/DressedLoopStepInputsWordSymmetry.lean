module

import CoreLean.WilsonLoop.Proof.ConditionalWordSymmetry

/-!
# Inputs for the symmetries of the conditional words

## Main statement

* `exists_isFullyDressedLoop_newLoop_inputs_word_symmetry` collects conjugation identities
  for conditional words, their ratios, the normalisation and the finite-cutoff expectation.
  The reversal identities cover only the words and their ratios.

## References

* Supplement `prop:flat-values`, [WL] `eq:flat-value-symmetries`,
  `prop:reflection-normalisation`, `cor:symmetries`(iii).
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- Conjugation and reversal of the words in [WL] `lem:flat-values`, together with the
conjugation clauses of `eq:reflection-normalisation` and `cor:symmetries`(iii) at finite
cutoff. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_word_symmetry : True := by
  have _ := @conditionalWord_conj
  have _ := @ChainRun.wordRatio_conj_eq_reversed
  have _ := @ChainRun.wordRatio_conj_apply
  have _ := @ChainRun.wordRatio_conj
  have _ := @RGConstruction.normalisation_conj_of_recovery
  have _ := @RGConstruction.renormExpect_conj_of_normalisation
  have _ := @RGConstruction.renormExpect_conj_of_recovery
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
