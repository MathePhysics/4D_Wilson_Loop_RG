import CoreLean.WalkVecConstr
import CoreLean.WalkVectorDirichletScaledWeight

/-! The constraint operator at a weighted vector Green profile. -/

namespace CoreLean.SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SmallFieldDecay SequenceOperators WalkLocal
open Finset Matrix
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option maxHeartbeats 3200000 in
/-- A bound on each average controls the constraint operator at a bond.
Only boxes containing the observed bond enter the resulting sum. -/
theorem constraint_site_bound_of_averages (S : SeqDom)
    (U : Config N (SequenceAverages.N0 S)) (aa : ℂ)
    (A : Form1 N (SequenceAverages.N0 S)) (μ₀ : Fin 4) (x₀ : Site (SequenceAverages.N0 S))
    {K : ℝ} (hK : 0 ≤ K) (H : ℕ × Site (SequenceAverages.N0 S) × Fin 4 → ℝ)
    (hH : ∀ q, 0 ≤ H q)
    (hQ : ∀ (B : Form1 N (SequenceAverages.N0 S)) (q : ℕ × Site (SequenceAverages.N0 S) × Fin 4),
      q ∈ QB S → ‖Qat S U B q‖ ≤ K * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ *
        ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖B b.2 b.1‖)
    (hBox : ∀ q ∈ QB S, (x₀, μ₀) ∈ Bq S q.1 q.2.1 q.2.2 → ‖Qat S U A q‖ ≤ H q) :
    ‖SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) U aa A μ₀ x₀‖ ≤
      N * ‖aa‖ * ((SequenceAverages.a0 S) ^ 2)⁻¹ *
        ∑ q ∈ (QB S).filter (fun q => (x₀, μ₀) ∈ Bq S q.1 q.2.1 q.2.2),
          ((S.L : ℝ) ^ q.1) ^ 2 * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ * (K * H q) := by
  classical
  let NF := SequenceAverages.N0 S
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hN0 : 0 < N := NeZero.pos N
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have ha0 := SequenceAverages.a0_pos S
  let O := SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) U aa
  let Y := O A μ₀ x₀
  let B := sgl S μ₀ x₀ Y
  let κ : ℂ := aa * (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2)⁻¹
  have hκ : κ = aa * (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2)⁻¹ := rfl
  have hB : B = sgl S μ₀ x₀ Y := rfl
  have hP : inner ℂ (emb (N := N) Y) (emb Y) = κ * QBUc S U B A := by
    rw [← pair1V_sgl S μ₀ x₀ Y (O A)]
    exact pair1V_constraintOp_QBUc S U aa B A
  let X (q : ℕ × Site NF × Fin 4) := Qat S U (Bstar S B) q
  let V (q : ℕ × Site NF × Fin 4) := Qat S U A q
  have hBs : ∀ b : Site NF × Fin 4, ‖Bstar S B b.2 b.1‖ = if b = (x₀, μ₀) then ‖Y‖ else 0 := fun b => by
    obtain ⟨x, μ⟩ := b
    simp only [Bstar, hB, sgl, Prod.mk.injEq]
    by_cases h1 : μ = μ₀ ∧ x = x₀
    · rw [if_pos h1, if_pos ⟨h1.2, h1.1⟩, Matrix.l2_opNorm_conjTranspose]
    · rw [if_neg h1, if_neg (fun h2 => h1 ⟨h2.2, h2.1⟩), Matrix.conjTranspose_zero, norm_zero]
  have hXb : ∀ q ∈ QB S, ‖X q‖ ≤ K * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ *
      (if (x₀, μ₀) ∈ Bq S q.1 q.2.1 q.2.2 then ‖Y‖ else 0) := fun q hq => by
    refine (hQ _ q hq).trans (le_of_eq ?_)
    congr 1
    simp only [hBs]
    rw [Finset.sum_ite_eq']
  -- the bound of `‖emb Y‖²`
  set T := ‖aa‖ * ((SequenceAverages.a0 S) ^ 2)⁻¹ *
    ∑ q ∈ (QB S).filter (fun q => (x₀, μ₀) ∈ Bq S q.1 q.2.1 q.2.2),
      ((S.L : ℝ) ^ q.1) ^ 2 * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ * (K * H q) with hT
  have hT0 : 0 ≤ T := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun q hq => ?_)
    have := hH q
    positivity
  have hE : ‖emb (N := N) Y‖ ^ 2 ≤ N * ‖Y‖ * T := by
    have e : ((‖emb (N := N) Y‖ ^ 2 : ℝ) : ℂ) = inner ℂ (emb (N := N) Y) (emb Y) := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    have h1 : ‖emb (N := N) Y‖ ^ 2 = ‖inner ℂ (emb (N := N) Y) (emb Y)‖ := by
      rw [← e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [h1, hP, QBUc, norm_mul]
    have hκn : ‖κ‖ = ‖aa‖ * ((SequenceAverages.a0 S) ^ 2)⁻¹ := by
      rw [hκ, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
    rw [hκn]
    have hsum : ‖∑ q ∈ QB S, (((S.L ^ q.1 : ℕ) : ℝ) ^ 2 : ℂ) * inner ℂ (emb (N := N) (X q)ᴴ) (emb (V q))‖ ≤
        ∑ q ∈ (QB S).filter (fun q => (x₀, μ₀) ∈ Bq S q.1 q.2.1 q.2.2),
          ((S.L : ℝ) ^ q.1) ^ 2 * (N * (K * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ * ‖Y‖) * H q) := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun q hq => ?_
      rw [norm_mul]
      have hw : ‖(((S.L ^ q.1 : ℕ) : ℝ) ^ 2 : ℂ)‖ = ((S.L : ℝ) ^ q.1) ^ 2 := by
        rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        push_cast; ring
      rw [hw]
      have hin : ‖inner ℂ (emb (N := N) (X q)ᴴ) (emb (V q))‖ ≤ N * ‖X q‖ * ‖V q‖ := by
        refine (norm_inner_le_norm _ _).trans ?_
        rw [norm_emb, norm_emb, hs_conjTranspose]
        calc Real.sqrt N * hs (X q) * (Real.sqrt N * hs (V q))
            = (Real.sqrt N * Real.sqrt N) * hs (X q) * hs (V q) := by ring
          _ ≤ (Real.sqrt N * Real.sqrt N) * ‖X q‖ * ‖V q‖ :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hs_le_opNorm hN0 _) (by positivity)) (hs_le_opNorm hN0 _)
                (hs_nonneg _) (by positivity)
          _ = N * ‖X q‖ * ‖V q‖ := by rw [Real.mul_self_sqrt hN.le]
      split_ifs with hb
      · refine mul_le_mul_of_nonneg_left (hin.trans ?_) (by positivity)
        have hx := hXb q hq
        rw [if_pos hb] at hx
        gcongr
        exact hBox q hq hb
      · have hx := hXb q hq
        rw [if_neg hb, mul_zero] at hx
        have hX0 : X q = 0 := norm_le_zero_iff.1 hx
        rw [hX0, Matrix.conjTranspose_zero, emb_zero_loc, inner_zero_left, norm_zero, mul_zero]
    calc ‖aa‖ * ((SequenceAverages.a0 S) ^ 2)⁻¹ *
          ‖∑ q ∈ QB S, (((S.L ^ q.1 : ℕ) : ℝ) ^ 2 : ℂ) * inner ℂ (emb (N := N) (X q)ᴴ) (emb (V q))‖
        ≤ ‖aa‖ * ((SequenceAverages.a0 S) ^ 2)⁻¹ *
          ∑ q ∈ (QB S).filter (fun q => (x₀, μ₀) ∈ Bq S q.1 q.2.1 q.2.2),
            ((S.L : ℝ) ^ q.1) ^ 2 * (N * (K * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ * ‖Y‖) * H q) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = N * ‖Y‖ * T := by
          rw [hT]
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          ring
  -- `‖Y‖ ≤ N T`
  have hYs : ‖Y‖ ≤ Real.sqrt N * hs Y := opNorm_le_sqrt_mul_hs Y
  have hE' : N * hs Y ^ 2 ≤ N * (Real.sqrt N * hs Y) * T := by
    have := hE
    rw [norm_emb, mul_pow, Real.sq_sqrt hN.le] at this
    exact this.trans (by gcongr)
  have hs1 : hs Y ≤ Real.sqrt N * T := by
    by_cases h0 : hs Y = 0
    · rw [h0]; positivity
    · have hpos : 0 < hs Y := lt_of_le_of_ne (hs_nonneg Y) (Ne.symm h0)
      have : hs Y ^ 2 ≤ Real.sqrt N * hs Y * T := by
        have := hE'
        rw [mul_assoc (N : ℝ)] at this
        exact le_of_mul_le_mul_left this hN
      nlinarith
  calc ‖Y‖ ≤ Real.sqrt N * hs Y := hYs
    _ ≤ Real.sqrt N * (Real.sqrt N * T) := mul_le_mul_of_nonneg_left hs1 hsN
    _ = N * T := by rw [← mul_assoc, Real.mul_self_sqrt hN.le]
    _ = _ := by rw [hT]; ring


set_option maxHeartbeats 3900000 in
/-- Applying the constraint operator to a weighted physical order-two
profile gives a weighted order-zero profile on the original lattice. -/
theorem constraint_weighted_value_profile (S : SeqDom)
    (U : Config N (SequenceAverages.N0 S))
    (hRM : 18 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {K σ m : ℝ} (hK : 0 ≤ K) (hσ : 0 ≤ σ) (hm : 0 ≤ m)
    (hQ : ∀ (B : Form1 N (SequenceAverages.N0 S)) (q : ℕ × Site (SequenceAverages.N0 S) × Fin 4),
      q ∈ QB S → ‖Qat S U B q‖ ≤ K * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ *
        ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖B b.2 b.1‖)
    (p : Bp S) (A : Form1 N (SequenceAverages.N0 S))
    (hA : ∀ j z, ‖A j z‖ ≤ m * (vectorBlockSpacing S z) ^ 2 *
      Real.exp (-(σ * S.dF (bc S.toDomSeq z) p.1)))
    (i : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    ‖SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) U 1 A i x‖ ≤
      (192 * (N : ℝ) * K ^ 2 * (S.L : ℝ) ^ 2 * Real.exp (σ * (16 * S.L + 4))) *
        Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) * m := by
  classical
  let a := SequenceAverages.a0 S
  let L := (S.L : ℝ)
  let E := Real.exp (σ * (16 * L + 4)) * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1))
  have ha : 0 < a := SequenceAverages.a0_pos S
  have hL : 0 < L := by dsimp only [L]; exact_mod_cast S.Lpos
  have hL₁ : 1 ≤ L := by dsimp only [L]; exact_mod_cast S.Lpos
  have hRM₁ : 1 ≤ S.R * S.L ^ S.mM :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.ne_of_gt (zero_lt_one.trans_le S.one_le_R))
      (pow_ne_zero _ S.Lpos.ne'))
  have hRM₂ : 2 * S.L ≤ S.R * S.L ^ S.mM := by
    exact_mod_cast (show 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) by
      dsimp only [L] at hL
      linarith only [hRM, hL])
  let NF := SequenceAverages.N0 S
  let H (q : ℕ × Site NF × Fin 4) := 8 * K * (a ^ 2 * (L ^ (q.1 + 1)) ^ 2 * E * m)
  have hH (q) : 0 ≤ H q := by dsimp only [H, E]; positivity
  have hBox (q : ℕ × Site NF × Fin 4) (hq : q ∈ QB S)
      (hx : (x, i) ∈ Bq S q.1 q.2.1 q.2.2) : ‖Qat S U A q‖ ≤ H q := by
    have hq' := hq
    simp only [QB, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_univ, true_and] at hq'
    obtain ⟨hjk, hlat, _⟩ := hq'
    have hcard : ((Bq S q.1 q.2.1 q.2.2).card : ℝ) ≤ 8 * (L ^ q.1) ^ 4 := by
      dsimp only [L]
      exact_mod_cast card_Bq S (Nat.lt_succ_iff.1 hjk.1) hlat q.2.2
    let W := a ^ 2 * (L ^ (q.1 + 1)) ^ 2 * E * m
    have hW : 0 ≤ W := by dsimp only [W, E]; positivity
    have he (b : Site NF × Fin 4) (hb : b ∈ Bq S q.1 q.2.1 q.2.2) : ‖A b.2 b.1‖ ≤ W := by
      have hsc : S.toDomSeq.sc b.1 ≤ q.1 + 1 := (card_QB_bond S hRM₂ b).2 q hq hb
      have hd := Xc_dF S hRM hRM₁ hq (Finset.mem_filter.mp hx).2.1 (Finset.mem_filter.mp hb).2.1
      have hdist : S.dF (bc S.toDomSeq x) p.1 ≤
          S.dF (bc S.toDomSeq b.1) p.1 + (16 * L + 4) := by
        have hx' := dF_bc_le S x
        rw [S.dF_comm] at hx'
        have hz := dF_bc_le S b.1
        dsimp only [L]
        linarith only [hx', hz, hd, S.dF_triangle (bc S.toDomSeq x) x (bc S.toDomSeq b.1),
          S.dF_triangle x b.1 (bc S.toDomSeq b.1),
          S.dF_triangle (bc S.toDomSeq x) (bc S.toDomSeq b.1) p.1]
      have hExp : Real.exp (-(σ * S.dF (bc S.toDomSeq b.1) p.1)) ≤ E := by
        dsimp only [E]
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hdist hσ])
      have hS : vectorBlockSpacing S b.1 ≤ a * L ^ (q.1 + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL₁ hsc) ha.le
      have hP := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (vectorBlockSpacing_pos S b.1).le hS 2) hm
      refine (hA b.2 b.1).trans ((mul_le_mul hP hExp (Real.exp_pos _).le (by positivity)).trans_eq ?_)
      dsimp only [W]
      ring
    refine (hQ A q hq).trans ?_
    have hn : 0 < (L ^ q.1) ^ 4 := pow_pos (pow_pos hL _) _
    calc
      _ ≤ K * ((L ^ q.1) ^ 4)⁻¹ * (((Bq S q.1 q.2.1 q.2.2).card : ℝ) * W) := by
        refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum he).trans_eq ?_) (by positivity)
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ K * ((L ^ q.1) ^ 4)⁻¹ * (8 * (L ^ q.1) ^ 4 * W) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hW) (by positivity)
      _ = H q := by
        change K * ((L ^ q.1) ^ 4)⁻¹ * (8 * (L ^ q.1) ^ 4 * W) = 8 * K * W
        calc
          _ = 8 * K * W * (((L ^ q.1) ^ 4)⁻¹ * (L ^ q.1) ^ 4) := by ring
          _ = _ := by rw [inv_mul_cancel₀ hn.ne', mul_one]
  let Y := (QB S).filter fun q => (x, i) ∈ Bq S q.1 q.2.1 q.2.2
  let B := 8 * K ^ 2 * a ^ 2 * L ^ 2 * E * m
  have hB : 0 ≤ B := by dsimp only [B, E]; positivity
  have hTerm (q : ℕ × Site NF × Fin 4) :
      ((L ^ q.1) ^ 2) * ((L ^ q.1) ^ 4)⁻¹ * (K * H q) = B := by
    dsimp only [H, B]
    rw [pow_succ]
    have h := (pow_pos hL q.1).ne'
    field_simp [h]
    <;> ring
  have hY : (Y.card : ℝ) ≤ 24 := by exact_mod_cast (card_QB_bond S hRM₂ (x, i)).1
  have h := constraint_site_bound_of_averages S U 1 A i x hK H hH hQ hBox
  refine h.trans ?_
  change (N : ℝ) * ‖(1 : ℂ)‖ * (a ^ 2)⁻¹ *
      ∑ q ∈ Y, (L ^ q.1) ^ 2 * ((L ^ q.1) ^ 4)⁻¹ * (K * H q) ≤ _
  simp only [norm_one, mul_one, hTerm, Finset.sum_const, nsmul_eq_mul]
  calc
    _ ≤ (N : ℝ) * (a ^ 2)⁻¹ * (24 * B) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hY hB) (by positivity)
    _ = _ := by
      dsimp only [B, E, L]
      have hCancel : (a ^ 2)⁻¹ * a ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero _ ha.ne')
      calc
        _ = ((a ^ 2)⁻¹ * a ^ 2) *
            ((192 * (N : ℝ) * K ^ 2 * (S.L : ℝ) ^ 2 * Real.exp (σ * (16 * S.L + 4))) *
              Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) * m) := by ring
        _ = _ := by rw [hCancel, one_mul]

end CoreLean.SFBounds
