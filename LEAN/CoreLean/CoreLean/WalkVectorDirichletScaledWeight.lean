import CoreLean.WalkVectorDirichletGradientSeries

/-! Weighted profiles with powers of the physical block spacing. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ}

/-- The physical block spacing at a fine site. -/
noncomputable def vectorBlockSpacing (S : SeqDom) (x : Site (SequenceAverages.N0 S)) : ℝ :=
  SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc x

theorem vectorBlockSpacing_pos (S : SeqDom) (x : Site (SequenceAverages.N0 S)) :
    0 < vectorBlockSpacing S x := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  exact mul_pos (SequenceAverages.a0_pos S) (pow_pos hL _)

set_option maxHeartbeats 3000000 in
-- The weighted scale comparison pays for the power of the output spacing.
/-- The order-zero vector remainder preserves an exponentially weighted
profile with a fixed power of the block spacing. -/
theorem vector_operator_integer_spacing_profile (S : SeqDom)
    (R : Module.End ℂ (Form1 N (SequenceAverages.N0 S))) (k : ℤ)
    {b τ σ c : ℝ} (hb : 0 ≤ b) (hσ : 0 ≤ σ)
    (hστ : σ + k.natAbs * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ τ / 2)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(τ / 2 * dB S y z)) ≤ c)
    (hR : ∀ (p : Bp S) (J : Form1 N (SequenceAverages.N0 S)) (m : ℝ),
      (∀ i x, ‖J i x‖ ≤ m) → (∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) →
      ∀ i x, ‖R J i x‖ ≤ b * Real.exp (-(τ * S.dF (bc S.toDomSeq x) p.1)) * m)
    (p : Bp S) (J : Form1 N (SequenceAverages.N0 S)) {m : ℝ} (hm : 0 ≤ m)
    (hJ : ∀ i x, ‖J i x‖ ≤ m * vectorBlockSpacing S x ^ k *
      Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)))
    (i : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    ‖R J i x‖ ≤ (b * (S.L : ℝ) ^ k.natAbs * c) * m * vectorBlockSpacing S x ^ k *
      Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) := by
  classical
  let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  let bl (z : Site (SequenceAverages.N0 S)) : Bp S := ⟨bc S.toDomSeq z, bc_mem_detB S z⟩
  let Jb (z : Bp S) := WalkGSeries.rst bl z J
  let w (z : Bp S) := Real.exp (-(σ * dB S z p))
  let s (z : Site (SequenceAverages.N0 S)) := vectorBlockSpacing S z
  let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  have hpos (z) : 0 < s z := vectorBlockSpacing_pos S z
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hsc (z : Site (SequenceAverages.N0 S)) : s (bc S.toDomSeq z) = s z := by
    dsimp only [s, vectorBlockSpacing]
    rw [sc_bc]
  have hJb (z : Bp S) (j : Fin 4) (t : Site (SequenceAverages.N0 S)) :
      ‖Jb z j t‖ ≤ m * s z.1 ^ k * w z := by
    dsimp only [Jb, WalkGSeries.rst]
    split_ifs with h
    · have he : bc S.toDomSeq t = z.1 := congrArg Subtype.val h
      have hst := hsc t
      rw [he] at hst
      have hh := hJ j t
      change ‖J j t‖ ≤ m * s t ^ k * Real.exp (-(σ * S.dF (bc S.toDomSeq t) p.1)) at hh
      rw [← hst, he] at hh
      exact hh
    · rw [norm_zero]
      exact mul_nonneg (mul_nonneg hm ((zpow_pos (hpos z.1) _).le)) (Real.exp_pos _).le
  have hs (z : Bp S) (j : Fin 4) (t : Site (SequenceAverages.N0 S)) (ht : bc S.toDomSeq t ≠ z.1) :
      Jb z j t = 0 := ite_eq_right fun h => ht (congrArg Subtype.val h)
  have ht (z : Bp S) : ‖R (Jb z) i x‖ ≤ b * Real.exp (-(τ * dB S y z)) * (m * s z.1 ^ k * w z) :=
    hR z (Jb z) _ (hJb z) (hs z) i x
  have hsumJ : ∑ z : Bp S, Jb z = J := WalkGSeries.sum_rst bl J
  rw [← hsumJ, map_sum, Finset.sum_apply, Finset.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun z _ => ht z).trans ?_)
  have hScale (z : Bp S) : s z.1 ^ k ≤ (S.L : ℝ) ^ k.natAbs * s x ^ k *
      Real.exp (k.natAbs * ε * dB S y z) := by
    let a := SequenceAverages.a0 S
    have ha := SequenceAverages.a0_pos S
    have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    have hε : 0 ≤ ε := div_nonneg (Real.log_nonneg hL₁) (by positivity)
    have he := BlockCalc.zpow_ratio_le (aB_pos S) (dB_nonneg S) hL₁ hε (aB_up S) (aB_dn S) k y z
    rw [← hsc x]
    change (a * aB S z) ^ k ≤ (S.L : ℝ) ^ k.natAbs * (a * aB S y) ^ k *
      Real.exp (k.natAbs * ε * dB S y z)
    rw [mul_zpow, mul_zpow]
    exact (mul_le_mul_of_nonneg_left he (zpow_pos ha _).le).trans_eq (by ring)
  have hexp (z : Bp S) : Real.exp (-(τ * dB S y z)) * Real.exp (k.natAbs * ε * dB S y z) * w z ≤
      Real.exp (-(τ / 2 * dB S y z)) * w y := by
    dsimp only [w]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h₁ := mul_le_mul_of_nonneg_left (S.dF_triangle y.1 z.1 p.1) hσ
    have h₂ := mul_le_mul_of_nonneg_right hστ (dB_nonneg S y z)
    dsimp only [dB] at h₂ ⊢
    linarith only [h₁, h₂]
  let B := b * (S.L : ℝ) ^ k.natAbs * m * s x ^ k
  have hB : 0 ≤ B := by
    have hsx := (hpos x).le
    dsimp only [B]
    positivity
  calc
    _ ≤ ∑ z : Bp S, B * w y * Real.exp (-(τ / 2 * dB S y z)) := by
      refine Finset.sum_le_sum fun z _ => ?_
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hScale z) hm) (Real.exp_pos _).le) (by positivity)).trans ?_
      have h := mul_le_mul_of_nonneg_left (hexp z) hB
      convert h using 1 <;> dsimp only [B] <;> ring
    _ ≤ (B * w y) * c := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hsum y) (by positivity)
    _ = _ := by dsimp only [B, w, dB, y, s]; ring


set_option maxHeartbeats 3000000 in
-- The weighted scale comparison pays for the power of the output spacing.
/-- The order-zero vector remainder preserves an exponentially weighted
profile with a fixed power of the block spacing. -/
theorem vector_operator_scaled_profile (S : SeqDom)
    (R : Module.End ℂ (Form1 N (SequenceAverages.N0 S))) (k : ℕ)
    {b τ σ c : ℝ} (hb : 0 ≤ b) (hσ : 0 ≤ σ)
    (hστ : σ + k * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ τ / 2)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(τ / 2 * dB S y z)) ≤ c)
    (hR : ∀ (p : Bp S) (J : Form1 N (SequenceAverages.N0 S)) (m : ℝ),
      (∀ i x, ‖J i x‖ ≤ m) → (∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) →
      ∀ i x, ‖R J i x‖ ≤ b * Real.exp (-(τ * S.dF (bc S.toDomSeq x) p.1)) * m)
    (p : Bp S) (J : Form1 N (SequenceAverages.N0 S)) {m : ℝ} (hm : 0 ≤ m)
    (hJ : ∀ i x, ‖J i x‖ ≤ m * vectorBlockSpacing S x ^ k *
      Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)))
    (i : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    ‖R J i x‖ ≤ (b * (S.L : ℝ) ^ k * c) * m * vectorBlockSpacing S x ^ k *
      Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) := by
  have he := vector_operator_integer_spacing_profile S R (k : ℤ) hb hσ
    (by simpa only [Int.natAbs_natCast] using hστ) hsum hR p J hm
    (by simpa only [zpow_natCast] using hJ) i x
  simpa only [Int.natAbs_natCast, zpow_natCast] using he

end WalkLocal
end CoreLean
