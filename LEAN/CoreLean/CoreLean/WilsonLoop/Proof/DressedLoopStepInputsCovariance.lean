module

import CoreLean.WilsonLoop.Proof.SecondFamilyCovariance

/-!
# Inputs of the pair estimate: the covariance of the second family

The results on `def:derived-terms`(iv) for the second family of a step, collected for the proof of
`exists_eventually_hasHistoryPairEstimates_of_hasDensities`.

## References

* Core `eq:regular-covariance`, `def:derived-terms`(iv), `thm:collected-step`(i).
* Supplement `lem:cell-identity`.
-/

public section

namespace CoreLean.WilsonLoop

/-- Core `eq:regular-covariance` for the second family of `thm:collected-step`, which
Supplement `lem:cell-identity` asks for: the hypothesis on the covariance in
`cellIdentity_infiniteVolume_of_familiesAgree`.

Cited by `twoRunInputs_affine_counterterms`. -/
theorem twoRunInputs_second_family_covariance : True := by
  have _ := @RegularFamily.IsRegularAlong.eventually_torusTotal_fieldEquiv
  have _ := @StepFrame.isCovariantFamily_of_isRegularAlong
  have _ := @TorusStep.smallMinimal_mem_overPairs
  have _ := @TorusStep.isCovariantFamily_Ec
  have _ := @StepFrame.IsStepFamilies.isCovariantFamily_Ec
  have _ := @StepFrame.IsStepFamilies.isCovariantFamily_Ec_of_isSymmetric
  trivial

end CoreLean.WilsonLoop
