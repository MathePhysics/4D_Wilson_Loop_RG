module

public import CoreLean.WilsonLoop.Core.OperationHistory
public import CoreLean.WilsonLoop.Core.RelicDensity
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.PiDiracOnMarginal

/-!
# The mass of the density of the new field near a relic region

The density `κ_Y = (1 - χ_n(Y^{∼-6})) 1{χ_{n,Λ} ≠ 0} w^r_Y/𝒩^r_Y` of the new field `V_n` near a
component `Y` of the second class (Core, `lem:r-term`, `eq:r-term`; `Label.relicDensity`) is at
most `w^r_Y/𝒩^r_Y` (`Label.coe_relicDensity_le`), and `𝒩^r_Y` is the integral of `w^r_Y` over the
fields on the bonds with an end in the box, equal to `1` on `G_r` (`def:box-weight`(ii)).  So at
every field outside the box the integral of `κ_Y` over the fields of the box is at most `1`
(`Label.lintegral_relicDensity_glue_le_one`): the measure `κ_Y dU` is a sub-probability measure on
each fibre (Core, `lem:r-normalisation`(i), `def:component-measure`).

## Main statements

* `Label.coe_relicDensity_le`: `κ_Y ≤ w^r_Y/𝒩^r_Y`.
* `Label.lintegral_relicDensity_glue_le_one`: the mass of `κ_Y` on each fibre is at most `1`.
* `Label.relicField_glue`: the field of the relic region commutes with gluing on the bonds with an
  end in the region.

## References

* Core, `def:box-weight`(ii), `lem:r-term`, `eq:r-term`, `lem:r-normalisation`(i),
  `def:component-measure`.
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

namespace Label

variable {ℓ : Label C n} {P : ROperationParams} {Y : Finset (C.pi n ℓ.ord_le).Idx}
  {𝔫 : StageNumbers C G} {R : SignedPerm (Fin 4)} {s : ℝ}

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The field of a relic region commutes with gluing on bonds with an end in the region.** -/
theorem relicField_glue {B : Finset (Fin 4 × Site (C.cellNum n))}
    (hB : B ⊆ C.bondsMeeting n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites Y)) (u : B → G.carrier)
    (W : GField G (C.cellNum n)) :
    ℓ.relicField Y (GField.glue B u W) = GField.glue B u (ℓ.relicField Y W) := by
  funext μ x
  by_cases hb : (μ, x) ∈ B
  · rw [relicField_of_mem (hB hb), GField.glue_of_mem hb, GField.glue_of_mem hb]
  · rw [GField.glue_of_notMem hb]
    by_cases hm : (μ, x) ∈ C.bondsMeeting n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites Y)
    · rw [relicField_of_mem hm, relicField_of_mem hm, GField.glue_of_notMem hb]
    · rw [relicField_of_notMem hm, relicField_of_notMem hm]

/-- **`κ_Y ≤ w^r_Y/𝒩^r_Y`** (Core, `eq:r-term`): the other factors of `κ_Y` lie in `[0, 1]`, and
`κ_Y` is `0` where it is not a Borel function. -/
theorem coe_relicDensity_le (V : GField G (C.cellNum n)) :
    (ℓ.relicDensity P Y 𝔫 R s V : ℝ≥0∞) ≤
      ENNReal.ofReal (ℓ.boxWeight P Y 𝔫 R s V / (ℓ.boxNormaliser P Y 𝔫 R s V).toReal) := by
  rcases measurableOrConst_apply_eq_or (fun V ↦ ((1 - ℓ.componentTest Y 𝔫.toHistoryTests V) *
      {V | ℓ.boxTestFactorAt P Y 𝔫 V ≠ 0}.indicator
        (fun V ↦ ℓ.boxWeight P Y 𝔫 R s V / (ℓ.boxNormaliser P Y 𝔫 R s V).toReal) V).toNNReal)
      0 V with h | h
  · rw [relicDensity, h]
    have hnn : ∀ V, 0 ≤ ℓ.boxWeight P Y 𝔫 R s V / (ℓ.boxNormaliser P Y 𝔫 R s V).toReal :=
      fun V ↦ div_nonneg (boxWeight_mem_Icc V).1 ENNReal.toReal_nonneg
    exact ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_left
      (Set.indicator_nonneg (fun V _ ↦ hnn V) V)
      (sub_le_self _ (ℓ.componentTest_mem_Icc Y _ V).1)).trans
      (Set.indicator_le_self' (fun V _ ↦ hnn V) V))
  · rw [relicDensity, h]
    simp

/-- **The density `κ_Y` has mass at most `1` on each fibre** (Core, `lem:r-normalisation`(i),
`def:component-measure`): at every field `W`, the integral of `κ_Y` at the field glued from the
values `u` on the bonds with an end in the box and `W` is at most `1`, against the Haar measure of
the fields `u` equal to `1` on `G_r`.  It is `𝒩^r_Y/𝒩^r_Y`, or `0` where `𝒩^r_Y = 0`
(`coe_relicDensity_le`, `boxNormaliser_eq_lintegral`). -/
theorem lintegral_relicDensity_glue_le_one (W : GField G (C.cellNum n)) :
    ∫⁻ u, (ℓ.relicDensity P Y 𝔫 R s (GField.glue _ u W) : ℝ≥0∞) ∂ℓ.boxHaar P Y G R ≤ 1 := by
  refine (lintegral_mono fun u ↦ coe_relicDensity_le _).trans ?_
  simp only [boxNormaliser_glue]
  by_cases h : ℓ.boxNormaliser P Y 𝔫 R s W = 0
  · simp [h]
  have hN := boxNormaliser_ne_top (ℓ := ℓ) (P := P) (X := Y) (𝔫 := 𝔫) (R := R) (s := s) W
  calc ∫⁻ u, ENNReal.ofReal (ℓ.boxWeight P Y 𝔫 R s (GField.glue _ u W) /
          (ℓ.boxNormaliser P Y 𝔫 R s W).toReal) ∂ℓ.boxHaar P Y G R
      = ∫⁻ u, ENNReal.ofReal (ℓ.boxWeight P Y 𝔫 R s (GField.glue _ u W)) *
          (ℓ.boxNormaliser P Y 𝔫 R s W)⁻¹ ∂ℓ.boxHaar P Y G R := by
        refine lintegral_congr fun u ↦ ?_
        rw [ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos h hN), ENNReal.ofReal_toReal hN,
          div_eq_mul_inv]
    _ = ℓ.boxNormaliser P Y 𝔫 R s W * (ℓ.boxNormaliser P Y 𝔫 R s W)⁻¹ := by
        rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 h), ← boxNormaliser_eq_lintegral]
    _ ≤ 1 := ENNReal.mul_inv_le_one _

end Label

end WilsonLoop

end CoreLean
