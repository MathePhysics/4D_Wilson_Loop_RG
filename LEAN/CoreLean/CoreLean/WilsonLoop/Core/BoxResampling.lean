module

public import CoreLean.WilsonLoop.Core.RTerm
public import CoreLean.WilsonLoop.Lattice.ResamplePi

/-!
# The resampling of the boxes with the densities `w^r_X/𝒩^r_X`

By `lem:r-term` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) a part of the operation `𝐑`
resamples the field in the boxes `Λ_X` of its components at once, those of the first class with the
laws `ν̄^r_X` and those of the second class with `ν^r_X` (`Label.boxResampleKernelProd`).  By
`lem:box-slice` both laws have the density `w^r_X/𝒩^r_X` (`Label.boxDensity`), with respect to the
Haar measure and to that of the slice `V = 1` on `G_r`.  So the new field has independent values on
the bonds of the boxes, times the product of the densities (`eq:box-density`).

## Main definitions

* `Label.boxBondLaw`: the law of the new field on a bond of a box, for this product measure: the
  Dirac mass at `1` on the sets `G_r` of the components of the second class, and the Haar measure
  off these sets.

## Main statements

* `Label.boxDensity_glue_treatedBoxBonds`: the density of the box of `X` does not read the field on
  the box of another component.
* `Label.boxResampleKernelProd_apply_eq_withDensity`: the law of the new field;
  `Label.integral_boxResampleKernelProd`: the integrals against it.

## References

* Core, `def:box-weight`, `lem:box-slice`, `lem:r-term`, `eq:r-term`, `eq:box-density`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace Label

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N}
  [CompactSpace G.carrier] {P : ROperationParams} {𝔫 : StageNumbers C G} {s : ℝ}

/-! ### The density reads the field in `X` only -/

section Congr

variable {X : Finset (C.pi n ℓ.ord_le).Idx} {R : SignedPerm (Fin 4)}
  (hX : ℓ.IsSmallOld P.toOperationParams X)
include hX

/-- The density of the box of `X` does not read the field on the box of another small and old
component. -/
theorem boxDensity_glue_treatedBoxBonds {Y : Finset (C.pi n ℓ.ord_le).Idx}
    (hY : ℓ.IsSmallOld P.toOperationParams Y) (hXY : X ≠ Y) (v : ℓ.treatedBoxBonds P Y → G.carrier)
    (V : GField G (C.cellNum n)) :
    ℓ.boxDensity P X 𝔫 R s (GField.glue _ v V) = ℓ.boxDensity P X 𝔫 R s V :=
  boxDensity_congr hX fun _ hb ↦ GField.glue_of_notMem (disjoint_right.1
    (hX.disjoint_treatedBoxBonds_bondsWithin hY hXY) (Scales.mem_bondsWithin_iff_mem_bondsIn.2 hb))

end Congr

/-! ### The law of the new field on the boxes -/

variable (ℓ P G) in
open Classical in
/-- **The law of the new field on a bond of a box** (Core, `lem:box-slice`), without the density
`w^r_X/𝒩^r_X`: the Dirac mass at `1` on the sets `G_r` of the boxes of the components `𝒴` (those of
the second class), and the Haar measure off these sets, also on the other bonds of the boxes. -/
def boxBondLaw (r : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4))
    (𝒴 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (b : Fin 4 × Site (C.cellNum n)) :
    Measure G.carrier :=
  if ∃ Y ∈ 𝒴, b ∈ ℓ.boxGaugeTreeAt P Y (r Y) then .dirac 1 else haar G

variable {r : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
  {𝒴 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {b : Fin 4 × Site (C.cellNum n)}

instance : IsProbabilityMeasure (ℓ.boxBondLaw G P r 𝒴 b) := by
  unfold boxBondLaw
  split_ifs <;> infer_instance

theorem boxBondLaw_of_mem {Y : Finset (C.pi n ℓ.ord_le).Idx} (hY : Y ∈ 𝒴)
    (hb : b ∈ ℓ.boxGaugeTreeAt P Y (r Y)) : ℓ.boxBondLaw G P r 𝒴 b = .dirac 1 :=
  ite_eq_left ⟨Y, hY, hb⟩

theorem boxBondLaw_of_forall_notMem (hb : ∀ Y ∈ 𝒴, b ∉ ℓ.boxGaugeTreeAt P Y (r Y)) :
    ℓ.boxBondLaw G P r 𝒴 b = haar G :=
  ite_eq_right fun ⟨Y, hY, h⟩ ↦ hb Y hY h

/-- The law is the Haar measure on the bonds with no end in the boxes of the components `𝒴`. -/
theorem boxBondLaw_of_forall_notMem_treatedBoxBonds (hb : ∀ Y ∈ 𝒴, b ∉ ℓ.treatedBoxBonds P Y) :
    ℓ.boxBondLaw G P r 𝒴 b = haar G :=
  boxBondLaw_of_forall_notMem fun Y hY h ↦
    hb Y hY (C.gaugeTree_pointsIn_subset_bondsMeeting _ _ h)

variable [NeZero N] {𝒳 𝒳₁ : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

/-- **The law of the new field in a part of the operation** (Core, `lem:r-term`, `eq:r-term`, with
the densities of `lem:box-slice`): from the field `V`, the resampling of the boxes of the components
`𝒳`, with the laws `ν̄^r_X` for the first class `𝒳₁` and `ν^r_X` for the others, draws independent
values on the bonds of all the boxes, with the laws `boxBondLaw`, and has the density
`∏ w^r_X/𝒩^r_X` at the new field. -/
theorem boxResampleKernelProd_apply_eq_withDensity
    (h𝒳 : ∀ X ∈ 𝒳, ℓ.IsSmallOld P.toOperationParams X)
    (H : ∀ X ∈ 𝒳, ℓ.IsBoxWeightMeasurable P X 𝔫 (r X) s) (V : GField G (C.cellNum n)) :
    ℓ.boxResampleKernelProd P 𝔫 r s 𝒳 𝒳₁ h𝒳 V =
      ((Measure.pi fun b : 𝒳.biUnion (ℓ.treatedBoxBonds P) ↦
        ℓ.boxBondLaw G P r (𝒳 \ 𝒳₁) b).map fun v ↦ GField.glue _ v V).withDensity
          fun W ↦ ENNReal.ofReal (ℓ.rBoxDensity P 𝔫 r s 𝒳 W) := by
  have hne {X Y} (hX : X ∈ 𝒳) (hY : Y ∈ 𝒳) {b} (hb : b ∈ ℓ.treatedBoxBonds P X)
      (hbY : b ∈ ℓ.boxGaugeTreeAt P Y (r Y)) : X = Y := by
    by_contra hXY
    exact disjoint_left.1 ((h𝒳 X hX).disjoint_treatedBoxBonds (h𝒳 Y hY) hXY) hb
      (C.gaugeTree_pointsIn_subset_bondsMeeting _ _ hbY)
  have h := GField.resampleKernelProd_apply_eq_withDensity
    (ℓ.disjointResamplings_boxKernelAt P 𝔫 r s 𝒳 𝒳₁ h𝒳) (μ := ℓ.boxBondLaw G P r (𝒳 \ 𝒳₁))
    (w := fun X W ↦ ENNReal.ofReal (ℓ.boxDensity P X 𝔫 (r X) s W))
    (fun X hX ↦ (measurable_boxDensity (H X hX)).ennreal_ofReal)
    (fun X hX Y hY hXY v V ↦ by
      rw [boxDensity_glue_treatedBoxBonds (h𝒳 X hX) (h𝒳 Y hY) hXY])
    (fun X hX V ↦ ?_) V
  · refine h.trans (congrArg _ (funext fun W ↦ ?_))
    rw [rBoxDensity_eq H, ENNReal.ofReal_prod_of_nonneg fun X _ ↦ boxDensity_nonneg W]
  · by_cases hX₁ : X ∈ 𝒳₁
    · have hlaw (b : ℓ.treatedBoxBonds P X) : ℓ.boxBondLaw G P r (𝒳 \ 𝒳₁) b = haar G :=
        boxBondLaw_of_forall_notMem fun Y hY hb ↦
          (mem_sdiff.1 hY).2 (hne hX (mem_sdiff.1 hY).1 b.2 hb ▸ hX₁)
      rw [decide_eq_true hX₁, boxKernelAt_true, boxMeasureGaugeAtKernel_apply (H X hX),
        (h𝒳 X hX).boxMeasureGaugeAt_eq_withDensity (H X hX)]
      simp_rw [hlaw]
    · have hlaw : ℓ.boxHaar P X G (r X) =
          Measure.pi fun b : ℓ.treatedBoxBonds P X ↦ ℓ.boxBondLaw G P r (𝒳 \ 𝒳₁) b := by
        refine Measure.piDiracOn_eq_pi_of _ _ _ (fun b hb ↦
          boxBondLaw_of_mem (mem_sdiff.2 ⟨hX, hX₁⟩) hb) fun b hb ↦
            boxBondLaw_of_forall_notMem fun Y hY hbY ↦ hb ?_
        obtain rfl := hne hX (mem_sdiff.1 hY).1 b.2 hbY
        exact hbY
      rw [decide_eq_false hX₁, boxKernelAt_false, boxMeasureAtKernel_apply (H X hX),
        boxMeasureAt_eq_withDensity ((h𝒳 X hX).boxGaugeForest (r X)), hlaw]

/-- **The integrals of the new field in a part of the operation** (Core, `lem:r-term`,
`eq:r-term`, `eq:box-density`): over independent values on the bonds of the boxes, with the density
`∏ w^r_X/𝒩^r_X` in the integrand. -/
theorem integral_boxResampleKernelProd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h𝒳 : ∀ X ∈ 𝒳, ℓ.IsSmallOld P.toOperationParams X)
    (H : ∀ X ∈ 𝒳, ℓ.IsBoxWeightMeasurable P X 𝔫 (r X) s) (V : GField G (C.cellNum n))
    {g : GField G (C.cellNum n) → E} (hg : StronglyMeasurable g) :
    ∫ W, g W ∂ℓ.boxResampleKernelProd P 𝔫 r s 𝒳 𝒳₁ h𝒳 V =
      ∫ v, ℓ.rBoxDensity P 𝔫 r s 𝒳 (GField.glue _ v V) • g (GField.glue _ v V)
        ∂Measure.pi fun b : 𝒳.biUnion (ℓ.treatedBoxBonds P) ↦ ℓ.boxBondLaw G P r (𝒳 \ 𝒳₁) b := by
  have hm := ℓ.measurable_rBoxDensity P 𝔫 r s 𝒳
  have h₀ (W) : (ENNReal.ofReal (ℓ.rBoxDensity P 𝔫 r s 𝒳 W)).toReal = ℓ.rBoxDensity P 𝔫 r s 𝒳 W :=
    ENNReal.toReal_ofReal (ℓ.rBoxDensity_nonneg P 𝔫 r s 𝒳 W)
  rw [boxResampleKernelProd_apply_eq_withDensity h𝒳 H,
    integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [h₀]
  exact integral_map (GField.measurable_glue_left V).aemeasurable
    (hm.stronglyMeasurable.smul hg).aestronglyMeasurable

/-- The integral of `∏ w^r_X/𝒩^r_X` over the values on the bonds of the boxes is the total mass of
the resampling of the boxes. -/
theorem lintegral_rBoxDensity_glue (h𝒳 : ∀ X ∈ 𝒳, ℓ.IsSmallOld P.toOperationParams X)
    (H : ∀ X ∈ 𝒳, ℓ.IsBoxWeightMeasurable P X 𝔫 (r X) s) (V : GField G (C.cellNum n)) :
    ∫⁻ v, ENNReal.ofReal (ℓ.rBoxDensity P 𝔫 r s 𝒳 (GField.glue _ v V))
        ∂(Measure.pi fun b : 𝒳.biUnion (ℓ.treatedBoxBonds P) ↦ ℓ.boxBondLaw G P r (𝒳 \ 𝒳₁) b) =
      ℓ.boxResampleKernelProd P 𝔫 r s 𝒳 𝒳₁ h𝒳 V Set.univ := by
  rw [boxResampleKernelProd_apply_eq_withDensity h𝒳 H, withDensity_apply _ .univ,
    Measure.restrict_univ, lintegral_map (ℓ.measurable_rBoxDensity P 𝔫 r s 𝒳).ennreal_ofReal
      (GField.measurable_glue_left V)]

end Label

end WilsonLoop

end CoreLean
