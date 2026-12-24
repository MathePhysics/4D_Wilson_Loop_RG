module

public import CoreLean.WalkVectorDirichletMixedProjection

@[expose] public section

/-! Weighted application of the order-minus-two vector projection. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SmallFieldBlocks SFBounds BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
/-- An order-minus-two block row maps an order-two weighted value profile
to an order-zero pointwise profile. -/
theorem vector_BB_order_minus_two_of_spacing_two
    (Q : Module.End ℂ Forms) {b ρ σ c m : ℝ}
    (hb : 0 ≤ b) (hσ : 0 ≤ σ) (hc : 0 ≤ c) (hm : 0 ≤ m)
    (hRate : σ + 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ ρ / 2)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 2 * dB S y z)) ≤ c)
    (hQ : BB (aB S) (dB S) Q (nrmB1 S) (nrmB1 S) Finset.univ Finset.univ b (-2) ρ)
    (p : Bp S) (J : Forms) (hJ : ∀ i x, ‖J i x‖ ≤
      m * (vectorBlockSpacing S x) ^ 2 * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)))
    (i : Fin 4) (x : Fine) :
    ‖Q J i x‖ ≤ (4 * b * SequenceAverages.a0 S ^ 2 * (S.L : ℝ) ^ 2 * c) *
      Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) * m := by
  classical
  let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  let a := SequenceAverages.a0 S
  let L := (S.L : ℝ)
  let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let E (z : Bp S) := Real.exp (-(σ * dB S z p))
  have ha : 0 < a := SequenceAverages.a0_pos S
  have hl : 0 < L := by dsimp only [L]; exact_mod_cast S.Lpos
  have hJz (z : Bp S) : nrmB1 S J z ≤ 4 * (m * (a * aB S z) ^ 2 * E z) := by
    unfold nrmB1
    calc
      _ ≤ ∑ _k : Fin 4, m * (a * aB S z) ^ 2 * E z := by
        refine Finset.sum_le_sum fun k _ => nrmB_le_of (by dsimp only [E]; positivity) fun t ht => ?_
        have hbc := bc_of_mem_blk S.toDomSeq z.2 ht
        have hsc := sc_of_mem_blk S z.2 ht
        have h := hJ k t
        rw [hbc] at h
        simpa only [vectorBlockSpacing, aB, hsc, E, dB, a] using h
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hX : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 := mem_blk_bc S x
  have hSite : ‖Q J i x‖ ≤ nrmB1 S (Q J) y :=
    (norm_le_nrmB (Q J i) y hX).trans
      (Finset.single_le_sum (f := fun j => nrmB S (Q J j) y)
        (fun _ _ => nrmB_nonneg _ _) (Finset.mem_univ i))
  let K := 4 * m * a ^ 2 * L ^ 2 * aB S y ^ 2 * E y
  have hK : 0 ≤ K := by dsimp only [K, E]; positivity
  have hTerm (z : Bp S) : Real.exp (-(ρ * dB S y z)) * nrmB1 S J z ≤
      K * Real.exp (-(ρ / 2 * dB S y z)) := by
    have hSp : (a * aB S z) ^ 2 ≤ a ^ 2 * L ^ 2 * aB S y ^ 2 * Real.exp (2 * ε * dB S y z) := by
      have he := pow_le_pow_left₀ (aB_pos S z).le (aB_up S y z) 2
      have hExpSq : (Real.exp (ε * dB S y z)) ^ 2 = Real.exp (2 * ε * dB S y z) := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
      calc
        _ = a ^ 2 * (aB S z) ^ 2 := mul_pow _ _ _
        _ ≤ a ^ 2 * (L * aB S y * Real.exp (ε * dB S y z)) ^ 2 :=
          mul_le_mul_of_nonneg_left he (sq_nonneg a)
        _ = _ := by
          rw [mul_pow, mul_pow, hExpSq]
          ring
    have hExp : Real.exp (-(ρ * dB S y z)) * Real.exp (2 * ε * dB S y z) * E z ≤
        E y * Real.exp (-(ρ / 2 * dB S y z)) := by
      dsimp only [E]
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have ht := mul_le_mul_of_nonneg_left (S.dF_triangle y.1 z.1 p.1) hσ
      have hR := mul_le_mul_of_nonneg_right hRate (dB_nonneg S y z)
      dsimp only [dB] at hR ⊢
      linarith only [ht, hR]
    calc
      _ ≤ Real.exp (-(ρ * dB S y z)) * (4 * (m * (a * aB S z) ^ 2 * E z)) :=
        mul_le_mul_of_nonneg_left (hJz z) (Real.exp_pos _).le
      _ ≤ Real.exp (-(ρ * dB S y z)) *
          (4 * (m * (a ^ 2 * L ^ 2 * aB S y ^ 2 * Real.exp (2 * ε * dB S y z)) * E z)) := by
        gcongr
      _ = (4 * m * a ^ 2 * L ^ 2 * aB S y ^ 2) *
          (Real.exp (-(ρ * dB S y z)) * Real.exp (2 * ε * dB S y z) * E z) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hExp (by positivity)).trans_eq (by dsimp only [K]; ring)
  have hsum' : ∑ z : Bp S, Real.exp (-(ρ * dB S y z)) * nrmB1 S J z ≤ K * c := by
    refine (Finset.sum_le_sum fun z _ => hTerm z).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hsum y) hK
  refine hSite.trans (((hQ J y).2 (Finset.mem_univ _)).trans ?_)
  refine (mul_le_mul_of_nonneg_left hsum' (mul_nonneg hb (zpow_pos (aB_pos S y) _).le)).trans_eq ?_
  have hCancel : aB S y ^ (-2 : ℤ) * (aB S y) ^ 2 = 1 := by
    rw [zpow_neg]
    exact inv_mul_cancel₀ (pow_ne_zero _ (aB_pos S y).ne')
  calc
    _ = (aB S y ^ (-2 : ℤ) * (aB S y) ^ 2) * (4 * b * a ^ 2 * L ^ 2 * c * E y * m) := by
      dsimp only [K]
      ring
    _ = _ := by rw [hCancel, one_mul]; rfl

end CoreLean.WalkLocal
