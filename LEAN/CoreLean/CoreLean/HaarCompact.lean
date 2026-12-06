import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.ModularCharacter

/-!
# Haar measure on a compact group: right invariance and inversion invariance

Copied from the local library `Libraries/PeterWeyl` v0.1 (`PeterWeyl/Basic.lean`, the instances
`isMulRightInvariant_of_compactSpace` and `isInvInvariant_of_compactSpace`), written for mathlib `8d52ea9a`
(Lean v4.34.0-rc2); the statements and proofs are unchanged, the namespace is `CoreLean.HaarCompact`.
Provenance: `vendor-docs/PeterWeyl/PROVENANCE.md`.
-/

open MeasureTheory
open scoped ENNReal

namespace CoreLean
namespace HaarCompact

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- A Haar measure on a compact group is right invariant: right translation multiplies it by the
modular character, and it preserves the finite nonzero total mass. -/
instance (priority := 100) isMulRightInvariant_of_compactSpace (μ : Measure G)
    [μ.IsHaarMeasure] : μ.IsMulRightInvariant := by
  refine ⟨fun g => ?_⟩
  have hmap := Measure.map_right_mul_eq_modularCharacterFun_smul μ g
  have huniv := congrArg (fun ν : Measure G => ν Set.univ) hmap
  simp only [Measure.map_apply (measurable_mul_const g) MeasurableSet.univ, Set.preimage_univ,
    Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at huniv
  have hne : μ Set.univ ≠ 0 := isOpen_univ.measure_ne_zero μ Set.univ_nonempty
  have hone : (Measure.modularCharacterFun g : ℝ≥0∞) = 1 := by
    rw [← ENNReal.mul_left_inj hne (measure_ne_top μ Set.univ), one_mul]
    exact huniv.symm
  rw [hmap, ENNReal.coe_eq_one.1 hone, one_smul]

/-- A Haar measure on a compact group is invariant under inversion: its image is a Haar measure
of the same total mass. -/
instance (priority := 100) isInvInvariant_of_compactSpace (μ : Measure G) [μ.IsHaarMeasure] :
    μ.IsInvInvariant := by
  refine ⟨?_⟩
  have h := Measure.isMulInvariant_eq_smul_of_compactSpace μ.inv μ
  have huniv : μ.inv Set.univ = μ Set.univ := by rw [Measure.inv_apply, Set.inv_univ]
  rw [h, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at huniv
  have hne : μ Set.univ ≠ 0 := isOpen_univ.measure_ne_zero μ Set.univ_nonempty
  have hone : ((μ.inv.haarScalarFactor μ : NNReal) : ℝ≥0∞) = 1 := by
    rw [← ENNReal.mul_left_inj hne (measure_ne_top μ Set.univ), one_mul]
    exact huniv
  rw [h, ENNReal.coe_eq_one.1 hone, one_smul]

end HaarCompact
end CoreLean
