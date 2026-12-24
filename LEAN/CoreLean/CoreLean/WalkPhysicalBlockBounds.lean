module

public import CoreLean.WalkBlockDirichlet
public import CoreLean.WalkLocalCUnif
public import CoreLean.WalkUnitsL2WDD

@[expose] public section

/-! Physical spacings and common decay rates for the walk estimates. -/

namespace CoreLean.WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SFBox BlockCalc
open scoped Matrix.Norms.L2Operator

/-- Choose a common small-field rate below the available rates of the scalar
terms, block inverse, vector inverse and the two other remainders. -/
theorem common_walk_decay_of_rates {δsf rScalar rBlock rVector rBlockRem rVectorRem : ℝ}
    (hδsf : 0 < δsf) (hScalar : 0 < rScalar) (hBlock : 0 < rBlock) (hVector : 0 < rVector)
    (hBlockRem : 0 < rBlockRem) (hVectorRem : 0 < rVectorRem) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ δsf ∧ δ / 2 ≤ rScalar ∧ δ / 32 ≤ rBlock ∧
      δ / 2 ^ (15 : ℕ) ≤ rVector ∧ δ / 16 ≤ rBlockRem ∧ δ / 2 ^ (11 : ℕ) ≤ rVectorRem := by
  let δ := min δsf (min (2 * rScalar) (min (32 * rBlock)
    (min (2 ^ (15 : ℕ) * rVector) (min (16 * rBlockRem) (2 ^ (11 : ℕ) * rVectorRem)))))
  refine ⟨δ, by dsimp only [δ]; positivity, min_le_left _ _, ?_, ?_, ?_, ?_, ?_⟩
  · have h : δ ≤ 2 * rScalar := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [h]
  · have h : δ ≤ 32 * rBlock := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [h]
  · have h : δ ≤ 2 ^ (15 : ℕ) * rVector := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
    exact (div_le_iff₀ (by norm_num)).2 (by simpa only [mul_comm] using h)
  · have h : δ ≤ 16 * rBlockRem := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
    linarith only [h]
  · have h : δ ≤ 2 ^ (11 : ℕ) * rVectorRem := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    exact (div_le_iff₀ (by norm_num)).2 (by simpa only [mul_comm] using h)

/-- For a positive common rate, take the large-block threshold high enough
for both the walk count and the scale comparison. -/
theorem common_walk_size_of_rate (L : ℕ) (hL : 3 ≤ L) {δ Cw Mbase : ℝ} (hδ : 0 < δ) :
    let N' := (5 : ℝ) ^ 4 + 3 ^ 4 + (2 * L + 3) ^ 4
    ∃ mw : ℕ, 3 ≤ mw ∧ ∀ m ≥ mw, Mbase ≤ (L : ℝ) ^ m ∧
      2 * N' * Cw ≤ (L : ℝ) ^ m ∧ 2 ^ (20 : ℕ) * Real.log L ≤ δ * (L : ℝ) ^ m := by
  intro N'
  have hL' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  let target := max Mbase (max (2 * N' * Cw) (2 ^ (20 : ℕ) * Real.log L / δ))
  obtain ⟨m₀, hm₀⟩ := pow_unbounded_of_one_lt target hL'
  refine ⟨max 3 m₀, le_max_left _ _, fun m hm => ?_⟩
  have hm' := hm₀.trans_le (pow_le_pow_right₀ hL'.le ((le_max_right _ _).trans hm))
  refine ⟨(le_max_left _ _).trans hm'.le, (le_max_left _ _).trans ((le_max_right _ _).trans hm'.le), ?_⟩
  have hp : 2 ^ (20 : ℕ) * Real.log L / δ ≤ (L : ℝ) ^ m :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hm'.le)
  simpa only [mul_comm] using (div_le_iff₀ hδ).1 hp

/-- The manuscript spacing comparison at rate `2⁻²⁰ δ`. -/
theorem walk_spacing_ratio_at_rate (S : SeqDom) {δ : ℝ}
    (hRM : 2 ^ (20 : ℕ) * Real.log S.L ≤ δ * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (y z : Bp S) :
    aB S z ≤ S.L * Real.exp (δ / 2 ^ (20 : ℕ) * dB S y z) * aB S y := by
  have hε : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ δ / 2 ^ (20 : ℕ) := by
    rw [div_le_div_iff₀ S.RMS_pos (by norm_num)]
    simpa only [mul_comm] using hRM
  have hd := S.dF_nonneg y.1 z.1
  have he := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hε hd)
  refine (pow_sc_le_dF S y.1 z.1).1.trans ?_
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by unfold aB dB; ring)

/-- Absorb the ratio between the source and output spacings into the
decay left over from the walk estimate. -/
theorem walk_weighted_source_spacing (S : SeqDom) {δ r Dω : ℝ}
    (hδ : 0 ≤ δ) (hDω : 0 ≤ Dω) (hRate : δ / 2 + δ / 2 ^ (20 : ℕ) ≤ r)
    (y z : Bp S)
    (hScale : aB S z ≤ S.L * Real.exp (δ / 2 ^ (20 : ℕ) * dB S y z) * aB S y) :
    aB S z * Real.exp (-(r * max Dω (dB S y z))) ≤
      (S.L : ℝ) * aB S y * Real.exp (-(δ / 2 * Dω)) := by
  let D := max Dω (dB S y z)
  have hD : 0 ≤ D := hDω.trans (le_max_left _ _)
  have ha := (aB_pos S y).le
  have hθ : 0 ≤ δ / 2 ^ (20 : ℕ) := div_nonneg hδ (by norm_num)
  have h₁ := mul_le_mul_of_nonneg_left (le_max_right Dω (dB S y z)) hθ
  have h₂ := mul_le_mul_of_nonneg_left (le_max_left Dω (dB S y z)) (div_nonneg hδ (by norm_num : (0 : ℝ) ≤ 2))
  have h₃ := mul_le_mul_of_nonneg_right hRate hD
  have he : Real.exp (δ / 2 ^ (20 : ℕ) * dB S y z) * Real.exp (-(r * D)) ≤
      Real.exp (-(δ / 2 * Dω)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith only [h₁, h₂, h₃])
  calc
    _ ≤ (S.L * Real.exp (δ / 2 ^ (20 : ℕ) * dB S y z) * aB S y) * Real.exp (-(r * D)) :=
      mul_le_mul_of_nonneg_right hScale (Real.exp_pos _).le
    _ = (S.L * aB S y) * (Real.exp (δ / 2 ^ (20 : ℕ) * dB S y z) * Real.exp (-(r * D))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- Rescale the order-minus-four block bound to physical block spacings.
The coefficient becomes `96 Bsf` and the rate can be any common `δ/32`
below the established block-inverse rate. -/
theorem block_inverse_physical_bound_of_weighted (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (D : Set (Site (SequenceAverages.N0 S))) (U : Config N (SequenceAverages.N0 S))
    {Bsf δ : ℝ} (hBsf : Real.sqrt N * (2 / xiC N) ≤ Bsf)
    (hδ : δ / 32 ≤ thetaC S N / 4)
    (h : BB (aB S) (dB S) (blockSiteInverse hG S D U) (nrmD S) (nrmD S)
      Finset.univ Finset.univ (2 * (48 * (Real.sqrt N * KcC S N))) (-4) (thetaC S N / 4)) :
    BB (fun y => SequenceAverages.a0 S * aB S y) (dB S)
      (blockSiteInverse hG S D U) (nrmD S) (nrmD S) Finset.univ Finset.univ (96 * Bsf) (-4) (δ / 32) := by
  classical
  intro f y
  refine ⟨(h f y).1, fun hy => (h f y).2 hy |>.trans ?_⟩
  let a₀ := SequenceAverages.a0 S
  have ha₀ : 0 < a₀ := SequenceAverages.a0_pos S
  have hB : 0 ≤ Bsf := (by unfold xiC; positivity : 0 ≤ Real.sqrt N * (2 / xiC N)).trans hBsf
  have hscale : (a₀ * aB S y) ^ (-4 : ℤ) = (a₀ ^ 4)⁻¹ * aB S y ^ (-4 : ℤ) := by
    rw [mul_zpow, show (-4 : ℤ) = -(4 : ℕ) by norm_num, zpow_neg, zpow_natCast]
  have hC : (2 * (48 * (Real.sqrt N * KcC S N))) * aB S y ^ (-4 : ℤ) ≤
      (96 * Bsf) * (a₀ * aB S y) ^ (-4 : ℤ) := by
    rw [hscale]
    unfold KcC
    calc
      _ = (96 * (Real.sqrt N * (2 / xiC N))) * ((a₀ ^ 4)⁻¹ * aB S y ^ (-4 : ℤ)) := by unfold a₀; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBsf (by norm_num))
        (by unfold aB; positivity)
  refine mul_le_mul hC (Finset.sum_le_sum fun z _ => ?_)
    (Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    (by unfold aB; positivity)
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
    (neg_le_neg (mul_le_mul_of_nonneg_right hδ (S.dF_nonneg y.1 z.1)))) (norm_nonneg _)

omit [NeZero N] in
/-- A data remainder with a block bound of order zero has the corresponding
physical kernel bound with the inverse fourth power of the source spacing. -/
theorem block_data_remainder_entry_normalized (S : SeqDom)
    (R : (Site (SequenceAverages.N0 S) → Mat) → (Site (SequenceAverages.N0 S) → Mat))
    {B τ : ℝ} (h : BB (aB S) (dB S) R (nrmD S) (nrmD S) Finset.univ Finset.univ B 0 τ)
    (y z : Bp S) (Z : Mat) :
    ‖R (Pi.single z.1 ((((SequenceAverages.a0 S * aB S z) ^ (-4 : ℤ) : ℝ) : ℂ) • Z)) y.1‖ ≤
      B * (SequenceAverages.a0 S * aB S z) ^ (-4 : ℤ) * Real.exp (-(τ * dB S y z)) * ‖Z‖ := by
  classical
  let s := (SequenceAverages.a0 S * aB S z) ^ (-4 : ℤ)
  let f : Site (SequenceAverages.N0 S) → Mat := Pi.single z.1 ((s : ℂ) • Z)
  have hs : 0 ≤ s := by dsimp only [s, aB]; positivity
  have h₁ := (h f y).2 (Finset.mem_univ y)
  have hsum : (∑ w : Bp S, Real.exp (-(τ * dB S y w)) * nrmD S f w) =
      Real.exp (-(τ * dB S y z)) * (s * ‖Z‖) := by
    rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
    · simp only [f, nrmD, Pi.single_eq_same, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs]
    · intro w _ hw
      have hv : w.1 ≠ z.1 := fun e => hw (Subtype.ext e)
      simp [f, nrmD, Pi.single_eq_of_ne hv]
  have h₁' : ‖R f y.1‖ ≤ B * Real.exp (-(τ * dB S y z)) * (s * ‖Z‖) := by
    rw [hsum] at h₁
    simpa only [nrmD, zpow_zero, mul_one, mul_assoc] using h₁
  exact h₁'.trans_eq (by dsimp only [s]; ring)

end CoreLean.WalkLocal
