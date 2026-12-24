module

public import CoreLean.P3B24d

@[expose] public section

/-! # `lem:layer-pair`(i), P3B25: `‖Ad_{T(x)}^{±1}Z‖ ≤ 3‖Z‖`

`T(x) = w_B(x)⁻¹W(y, x)`. For `‖w - id‖ ≤ 1/8`, `‖w‖ ≤ 9/8` and `‖w⁻¹‖ ≤ 8/7`, so `Ad_w^{±1}` change the norm by a
factor of at most `9/7`; with `‖Ad_W^{±1}Z‖ ≤ 2‖Z‖`, `‖Ad_{T(x)}^{±1}Z‖ ≤ (18/7)‖Z‖ ≤ 3‖Z‖`.
* `Ad_near_one`, `chart_transport_Ad`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  LatticeKappa WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `Ad_w^{±1}` for `‖w - id‖ ≤ 1/8`. -/
theorem Ad_near_one (w : Matˣ) (hw : ‖(w : Mat) - 1‖ ≤ 1 / 8) (Y : Mat) :
    ‖Ad w Y‖ ≤ 9 / 7 * ‖Y‖ ∧ ‖Ad w⁻¹ Y‖ ≤ 9 / 7 * ‖Y‖ := by
  have h1 : ‖(w : Mat)‖ ≤ 9 / 8 := by
    calc ‖(w : Mat)‖ = ‖((w : Mat) - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖(w : Mat) - 1‖ + ‖(1 : Mat)‖ := norm_add_le _ _
      _ ≤ 1 / 8 + 1 := add_le_add hw opNorm_one_le
      _ = 9 / 8 := by norm_num
  have h2 : ‖((w⁻¹ : Matˣ) : Mat)‖ ≤ 8 / 7 := by
    have h := norm_inv_le w (by linarith)
    have hpos : 0 < 1 - ‖(w : Mat) - 1‖ := by linarith
    have h3 : ‖((w⁻¹ : Matˣ) : Mat)‖ ≤ 1 / (1 - ‖(w : Mat) - 1‖) := by
      rw [le_div_iff₀ hpos]; exact h
    calc ‖((w⁻¹ : Matˣ) : Mat)‖ ≤ 1 / (1 - ‖(w : Mat) - 1‖) := h3
      _ ≤ 1 / (1 - 1 / 8) := by
          apply one_div_le_one_div_of_le (by norm_num); linarith
      _ = 8 / 7 := by norm_num
  have hY := norm_nonneg Y
  have hn1 := norm_nonneg (w : Mat)
  have hn2 := norm_nonneg ((w⁻¹ : Matˣ) : Mat)
  constructor
  · calc ‖Ad w Y‖ = ‖(w : Mat) * Y * ((w⁻¹ : Matˣ) : Mat)‖ := rfl
      _ ≤ ‖(w : Mat)‖ * ‖Y‖ * ‖((w⁻¹ : Matˣ) : Mat)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) hn2)
      _ ≤ 9 / 8 * ‖Y‖ * (8 / 7) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right h1 hY) h2 hn2 (by positivity)
      _ = 9 / 7 * ‖Y‖ := by ring
  · calc ‖Ad w⁻¹ Y‖ = ‖((w⁻¹ : Matˣ) : Mat) * Y * (((w⁻¹)⁻¹ : Matˣ) : Mat)‖ := rfl
      _ = ‖((w⁻¹ : Matˣ) : Mat) * Y * (w : Mat)‖ := by rw [inv_inv]
      _ ≤ ‖((w⁻¹ : Matˣ) : Mat)‖ * ‖Y‖ * ‖(w : Mat)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) hn1)
      _ ≤ 8 / 7 * ‖Y‖ * (9 / 8) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right h2 hY) h1 hn1 (by positivity)
      _ = 9 / 7 * ‖Y‖ := by ring

/-- **`‖Ad_{T(x)}^{±1}Z‖ ≤ 3‖Z‖`** from the bounds of `w_B` and of `W(y, x)`. -/
theorem chart_transport_Ad {hG : G.LieInput} {Q : SeqDom} {P : DerivedConstants hG Q.L}
    {hm : P.m₁ ≤ Q.mM} {Y : Set (Tor (ellT Q.L Q.mT))}
    {U V : SupportedConfig (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
      (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ⁻¹' Y) N}
    (d : SupportChart hG Q P hm Y U V) (x : Site (SequenceAverages.N0 (retainedBaseReblock Q P.m₁ hm
      (retained_base_cells hm))))
    (hw : ‖((d.wB x : Matˣ) : Mat) - 1‖ ≤ 1 / 8)
    (hW : ∀ Z : Mat, ‖Ad (blockChainTransport (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
        (supportedConfigValue _ _ V) x) Z‖ ≤ 2 * ‖Z‖ ∧
      ‖Ad (blockChainTransport (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
        (supportedConfigValue _ _ V) x)⁻¹ Z‖ ≤ 2 * ‖Z‖) (Z : Mat) :
    ‖Ad (d.transport x) Z‖ ≤ 3 * ‖Z‖ ∧ ‖Ad (d.transport x)⁻¹ Z‖ ≤ 3 * ‖Z‖ := by
  set W := blockChainTransport (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
    (supportedConfigValue _ _ V) x
  have hT : d.transport x = (d.wB x)⁻¹ * W := rfl
  have hZ := norm_nonneg Z
  rw [hT]
  constructor
  · rw [Ad_mul]
    have h1 := (Ad_near_one (d.wB x) hw (Ad W Z)).2
    have h2 := (hW Z).1
    nlinarith
  · rw [mul_inv_rev, inv_inv, Ad_mul]
    have h1 := (Ad_near_one (d.wB x) hw Z).1
    have h2 := (hW (Ad (d.wB x) Z)).2
    nlinarith

end CoreLean.RetainedSmallField

end
