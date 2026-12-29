module

public import CoreLean.WilsonLoop.Core.OperationHistory
public import CoreLean.WilsonLoop.Core.BoxDensityBound
public import CoreLean.WilsonLoop.Core.History

/-!
# The density of the new field near a relic region

The operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:r-operation`)
leaves a treated component `Y` of the second class in the region of large fields, as the relic
region `(Y, n)`.  In the new term the field `V_n` on the bonds with an end in `Y` is a field of the
component `Y`.  Here its measure has the density
`κ_Y(V_n) = (1 - χ_n(Y^{∼-6})) 1{χ_{n,Λ}(V_n) ≠ 0} w^r_Y(V_n)/𝒩^r_Y`
with respect to the Haar measure off `G_r` on the slice `V_n = 1` on `G_r`: the factor of `Y` in
`eq:r-term`, where `w^r_Y/𝒩^r_Y` is the density of `ν^r_Y` on its slice (`def:box-weight`(ii),
`eq:box-density`), with the condition on `χ_{n,Λ}` of `def:history`(iii)(c).  This file defines this
density and connects it with that clause.

## Main definitions

* `CoreLean.WilsonLoop.Label.relicDensity`: the density `κ_Y`.

## Main statements

* `Label.relicDensity_eq`: it is given by its formula if the weight of the box is a Borel function;
  `Label.relicDensity_eq_mul_boxDensity`: on the slice it is the factor of `Y` in `eq:r-term`.
* `Label.relicDensity_congr`, `Label.relicDensity_relicField`: for a small and old `Y` it reads the
  field on the bonds in `Y` only.
* `HistoryNumbers.relicTestsPass_of_relicDensity_ne_zero`: a field on the slice at which `κ_Y` does
  not vanish passes the tests of the relic region `(Y, n)`.

## Implementation notes

* **The measure of `thm:r-operation`(v) is another one.**  It has the cut-offs `k^r_Y` in place of
  `w^r_Y/𝒩^r_Y`: the exponential of `eq:box-density` belongs there to the exponent of the new term,
  the two actions to the terms left behind (`def:left-behind`(K4)), the constant `c_Y` to `-Ẽ`, and
  `I^r_Y` to `𝖥_Y`.  It has also the values of `χ_{n,Λ}`, the remaining tests `Π^♭_Y` and
  `e^{𝖥_Y}`, which are factors of the integrand here.  `𝖥_Y` is not formed yet.  Since
  `def:component-factor` integrates against the Core's measure, this is a debt until then.
* **`def:history`(iii)(c)** asks that `χ_{n,Λ}` and `w^r_Y` do not vanish at the field `V_n` near
  `Y`.  `κ_Y ≠ 0` asks also `1 - χ_n(Y^{∼-6}) ≠ 0`, which is harmless: it is a factor of the term.
* `κ_Y` takes values in `ℝ≥0`, so that a measure with this density is `σ`-finite if the measure
  without it is.  It is replaced by `0` if it is not a Borel function (`measurableOrConst`), as
  `Label.rBoxDensity`; it is one under `Label.IsBoxWeightMeasurable`.

## References

* Core, `def:r-operation`, `def:box-weight`(i), (ii), `lem:r-term`, `eq:r-term`, `eq:box-density`,
  `thm:r-operation`(v), `def:history`(iii)(c).
-/

@[expose] public section

open scoped NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace Label

variable (ℓ : Label C n) (P : ROperationParams) (Y : Finset (C.pi n ℓ.ord_le).Idx)
  (𝔫 : StageNumbers C G) (R : SignedPerm (Fin 4)) (s : ℝ)

/-- **The density `κ_Y` of the new field `V_n` near a component `Y` of the second class** (Core,
`lem:r-term`, `eq:r-term`), on the slice `V_n = 1` on `G_r`:
`κ_Y = (1 - χ_n(Y^{∼-6})) 1{χ_{n,Λ} ≠ 0} w^r_Y/𝒩^r_Y`, and `0` if this is not a Borel function of
the field (it is one under `IsBoxWeightMeasurable`, `relicDensity_eq`).  Here `w^r_Y/𝒩^r_Y` is the
density of `ν^r_Y` on its slice (`def:box-weight`(ii), `eq:box-density`), and the condition
`χ_{n,Λ} ≠ 0` is the one which the histories record (`def:history`(iii)(c)).  By
`def:box-weight`(i) `w^r_Y = 0` where the background `V^r_Λ` is not defined.

This is not the density of `thm:r-operation`(v), which has only the cut-offs `k^r_Y` of
`w^r_Y/𝒩^r_Y`, and has also the values of `χ_{n,Λ}`, the remaining tests `Π^♭_Y` and `e^{𝖥_Y}`: see
the implementation notes. -/
def relicDensity : GField G (C.cellNum n) → ℝ≥0 :=
  measurableOrConst (fun V ↦ ((1 - ℓ.componentTest Y 𝔫.toHistoryTests V) *
    {V | ℓ.boxTestFactorAt P Y 𝔫 V ≠ 0}.indicator
      (fun V ↦ ℓ.boxWeight P Y 𝔫 R s V / (ℓ.boxNormaliser P Y 𝔫 R s V).toReal) V).toNNReal) 0

@[fun_prop]
theorem measurable_relicDensity : Measurable (ℓ.relicDensity P Y 𝔫 R s) :=
  measurable_measurableOrConst _ _

variable {ℓ P Y 𝔫 R s}

/-- **The formula of `κ_Y`** (Core, `eq:r-term`, `eq:box-density`, `def:history`(iii)(c)), where
the weight of the box is a Borel function of the field. -/
theorem relicDensity_eq [NeZero N] (H : ℓ.IsBoxWeightMeasurable P Y 𝔫 R s)
    (V : GField G (C.cellNum n)) :
    (ℓ.relicDensity P Y 𝔫 R s V : ℝ) = (1 - ℓ.componentTest Y 𝔫.toHistoryTests V) *
      {V | ℓ.boxTestFactorAt P Y 𝔫 V ≠ 0}.indicator
        (fun V ↦ ℓ.boxWeight P Y 𝔫 R s V / (ℓ.boxNormaliser P Y 𝔫 R s V).toReal) V := by
  have hm : Measurable fun V ↦ ((1 - ℓ.componentTest Y 𝔫.toHistoryTests V) *
      {V | ℓ.boxTestFactorAt P Y 𝔫 V ≠ 0}.indicator
        (fun V ↦ ℓ.boxWeight P Y 𝔫 R s V / (ℓ.boxNormaliser P Y 𝔫 R s V).toReal) V).toNNReal :=
    ((measurable_const.sub (ℓ.measurable_componentTest Y 𝔫.toHistoryTests)).mul
      (((measurable_boxWeight H).div (measurable_boxNormaliser H).ennreal_toReal).indicator
        (measurable_boxTestFactorAt ℓ H.toIsFreeMinimiserContinuous
          (measurableSet_singleton 0).compl))).real_toNNReal
  rw [relicDensity, measurableOrConst_of_measurable hm]
  exact Real.coe_toNNReal _ (mul_nonneg (sub_nonneg.2 (ℓ.componentTest_mem_Icc Y _ V).2)
    (Set.indicator_nonneg (fun V _ ↦ div_nonneg (boxWeight_mem_Icc V).1 ENNReal.toReal_nonneg) V))

/-- **`κ_Y` is the factor of `Y` in `eq:r-term`** (Core, `lem:r-term`, `lem:box-slice`), at a field
on the slice `V_n = 1` on `G_r` at which `χ_{n,Λ}` does not vanish, for a small and old component
`Y` whose weight is a Borel function. -/
theorem relicDensity_eq_mul_boxDensity [NeZero N] (hY : ℓ.IsSmallOld P.toOperationParams Y)
    (H : ℓ.IsBoxWeightMeasurable P Y 𝔫 R s) {V : GField G (C.cellNum n)}
    (hV : ∀ b ∈ ℓ.boxGaugeTreeAt P Y R, V b.1 b.2 = 1) (hχ : ℓ.boxTestFactorAt P Y 𝔫 V ≠ 0) :
    (ℓ.relicDensity P Y 𝔫 R s V : ℝ) =
      (1 - ℓ.componentTest Y 𝔫.toHistoryTests V) * ℓ.boxDensity P Y 𝔫 R s V := by
  rw [relicDensity_eq H, Set.indicator_of_mem (s := {V | ℓ.boxTestFactorAt P Y 𝔫 V ≠ 0}) hχ,
    boxDensity_of_eq_one (hY.boxGaugeForest R) hV]

/-- **Where `κ_Y` does not vanish** none of its factors does. -/
theorem ne_zero_of_relicDensity_ne_zero {V : GField G (C.cellNum n)}
    (h : ℓ.relicDensity P Y 𝔫 R s V ≠ 0) :
    ℓ.boxTestFactorAt P Y 𝔫 V ≠ 0 ∧ ℓ.boxWeight P Y 𝔫 R s V ≠ 0 := by
  rw [relicDensity] at h
  replace h := apply_ne_of_measurableOrConst_ne h
  have h' := right_ne_zero_of_mul (Real.toNNReal_pos.1 (pos_iff_ne_zero.2 h)).ne'
  have hV := Set.mem_of_indicator_ne_zero h'
  rw [Set.indicator_of_mem hV] at h'
  exact ⟨hV, (div_ne_zero_iff.1 h').1⟩

/-- **`κ_Y` reads the field on the bonds in `Y` only** (Core, `lem:box-tests`, `def:box-weight`(ii),
`def:box-background`(i)), for a small and old component `Y`. -/
theorem relicDensity_congr (hY : ℓ.IsSmallOld P.toOperationParams Y)
    {V V' : GField G (C.cellNum n)}
    (h : ∀ b ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites Y), V b.1 b.2 = V' b.1 b.2) :
    ℓ.relicDensity P Y 𝔫 R s V = ℓ.relicDensity P Y 𝔫 R s V' := by
  have h' : EqOnBondsIn (n := C.cellNum n)
      ((C.cells n ℓ.ord_le).pointsIn ((C.pi n ℓ.ord_le).unionSites Y)) V V' :=
    fun b hb ↦ h b (Scales.mem_bondsWithin_iff_mem_bondsIn.2 hb)
  refine measurableOrConst_apply_congr ?_
  have hχ : ℓ.boxTestFactorAt P Y 𝔫 V = ℓ.boxTestFactorAt P Y 𝔫 V' :=
    boxTestFactorAt_congr hY h'
  have hw : ℓ.boxWeight P Y 𝔫 R s V = ℓ.boxWeight P Y 𝔫 R s V' := boxWeight_congr hY h'
  have hN : ℓ.boxNormaliser P Y 𝔫 R s V = ℓ.boxNormaliser P Y 𝔫 R s V' :=
    boxNormaliser_congr hY fun b hb ↦ h b (Scales.mem_outerBonds.1 hb).1
  simp only [componentTest_congr Y _ h', Set.indicator_apply, Set.mem_ofPred_eq, hχ, hw, hN]

/-- `κ_Y` at the field of the relic region, equal to `V_n` on the bonds with an end in `Y`, is `κ_Y`
at `V_n`, for a small and old component `Y`. -/
theorem relicDensity_relicField (hY : ℓ.IsSmallOld P.toOperationParams Y)
    (V : GField G (C.cellNum n)) :
    ℓ.relicDensity P Y 𝔫 R s (ℓ.relicField Y V) = ℓ.relicDensity P Y 𝔫 R s V :=
  relicDensity_congr hY fun _ hb ↦ relicField_of_mem (Scales.bondsWithin_subset_bondsMeeting _ hb)

end Label

/-- **The tests of a relic region pass where `κ_Y` does not vanish on the slice** (Core,
`def:history`(iii)(c)): at a field `V_n` equal to `1` on `G_r`, if `κ_Y` with the numbers which the
histories record does not vanish at the field near `Y`. -/
theorem HistoryNumbers.relicTestsPass_of_relicDensity_ne_zero {H : HistoryNumbers C G}
    {ℓ : Label C n} {Y : Finset (C.pi n ℓ.ord_le).Idx} {𝔫 : StageNumbers C G}
    (h𝔫 : 𝔫.toHistoryTests = H.toHistoryTests) {R : SignedPerm (Fin 4)}
    {V : GField G (C.cellNum n)}
    (hκ : ℓ.relicDensity (H.op n) Y 𝔫 R H.boxSmallness (ℓ.relicField Y V) ≠ 0)
    (hV : ∀ b ∈ ℓ.boxGaugeTreeAt (H.op n) Y R, ℓ.relicField Y V b.1 b.2 = 1) :
    H.RelicTestsPass ℓ Y V := by
  obtain ⟨hχ, hw⟩ := Label.ne_zero_of_relicDensity_ne_zero hκ
  rw [HistoryNumbers.RelicTestsPass, ← h𝔫]
  exact ⟨hχ, R, hV, Label.isBoxWeightSupport_iff.2 hw⟩

end WilsonLoop

end CoreLean
