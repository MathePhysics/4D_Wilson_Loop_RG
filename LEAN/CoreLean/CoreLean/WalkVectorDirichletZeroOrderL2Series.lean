import CoreLean.WalkVectorDirichletL2Series

/-! Order-zero weighted block convolution and the corresponding Neumann bound. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SFBounds SmallFieldBlocks VecUnits BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms
local notation "block(" y ")" => Blk S.toDomSeq (S.toDomSeq.sc y) y

omit [NeZero N] in
set_option maxHeartbeats 1800000 in
/-- Apply an exponentially decaying order-zero block kernel to an
order-zero weighted Hilbert–Schmidt profile. -/
theorem vector_operator_l2_profile (R : Op)
    {b δ τ c M : ℝ} (hb : 0 ≤ b) (hτ : 0 ≤ τ) (hM : 0 ≤ M) (hRate : 2 * τ ≤ δ)
    (hRow : ∀ y p : Bp S, ∀ f : Forms, SuppIn (↑(block(p.1)) : Set Fine) f →
      n2 (restr (↑(block(y.1)) : Set Fine) (R f)) ≤ b * Real.exp (-(δ * S.dF y.1 p.1)) * n2 f)
    (y p₀ : Bp S) (hsum : ∑ p : Bp S, Real.exp (-(τ * S.dF y.1 p.1)) ≤ c) (f : Forms)
    (hf : ∀ p : Bp S, n2 (restr (↑(block(p.1)) : Set Fine) f) ≤ M * Real.exp (-(τ * S.dF p.1 p₀.1))) :
    n2 (restr (↑(block(y.1)) : Set Fine) (R f)) ≤ b * c * M * Real.exp (-(τ * S.dF y.1 p₀.1)) := by
  classical
  let Bk (p : Bp S) : Set Fine := ↑(block(p.1))
  let fB (p : Bp S) := restr (Bk p) f
  let E (x z : Bp S) := Real.exp (-(τ * S.dF x.1 z.1))
  have hTerm (p : Bp S) : n2 (restr (Bk y) (R (fB p))) ≤ (b * M * E y p₀) * E y p := by
    let W := Real.exp (-(δ * S.dF y.1 p.1))
    have hExp : W * E p p₀ ≤ E y p₀ * E y p := by
      dsimp only [W, E]
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_right hRate (S.dF_nonneg y.1 p.1)
      linarith only [h, mul_le_mul_of_nonneg_left (S.dF_triangle y.1 p.1 p₀.1) hτ]
    calc
      _ ≤ b * W * n2 (fB p) := hRow y p _ (restr_supp _ _)
      _ ≤ b * W * (M * E p p₀) := mul_le_mul_of_nonneg_left (hf p) (by dsimp only [W]; positivity)
      _ = b * M * (W * E p p₀) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hExp (mul_nonneg hb hM)).trans_eq (by ring)
  have hDecomp : f = ∑ p : Bp S, fB p := by
    refine split_eq Finset.univ Bk ?_ f ?_
    · intro i _ j _ hij
      refine Set.disjoint_left.mpr fun x hi hj => hij (Subtype.ext ?_)
      exact (bc_of_mem_blk S.toDomSeq i.2 hi).symm.trans (bc_of_mem_blk S.toDomSeq j.2 hj)
    · intro i x hx
      exact (hx ⟨bc S.toDomSeq x, bc_mem_detB S x⟩ (Finset.mem_univ _) (mem_blk_bc S x)).elim
  have hSum : restr (Bk y) (R f) = ∑ p : Bp S, restr (Bk y) (R (fB p)) := by
    rw [hDecomp, map_sum]
    funext i x
    simp only [restr, Finset.sum_apply]
    split_ifs <;> simp
  change n2 (restr (Bk y) (R f)) ≤ b * c * M * E y p₀
  rw [hSum]
  refine (Finset.le_sum_of_subadditive (fun v : Forms => n2 v) n2_zero.le n2_add _ _).trans ?_
  refine (Finset.sum_le_sum fun p _ => hTerm p).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hsum (by dsimp only [E]; positivity)).trans_eq (by ring)

set_option maxHeartbeats 2000000 in
/-- The Neumann sum retains the order-zero weighted block profile. -/
theorem vector_remainder_neumann_l2_profile (R : Op)
    {b δ τ c M : ℝ} (hb : 0 ≤ b) (hτ : 0 ≤ τ) (hc : 0 ≤ c) (hM : 0 ≤ M)
    (hSmall : b * c < 1) (hR : ‖LinearMap.toContinuousLinearMap R‖ < 1) (hRate : 2 * τ ≤ δ)
    (hRow : ∀ y p : Bp S, ∀ f : Forms, SuppIn (↑(block(p.1)) : Set Fine) f →
      n2 (restr (↑(block(y.1)) : Set Fine) (R f)) ≤ b * Real.exp (-(δ * S.dF y.1 p.1)) * n2 f)
    (p₀ : Bp S) (hsum : ∀ y : Bp S, ∑ p : Bp S, Real.exp (-(τ * S.dF y.1 p.1)) ≤ c)
    (f : Forms) (hf : ∀ p : Bp S, n2 (restr (↑(block(p.1)) : Set Fine) f) ≤ M * Real.exp (-(τ * S.dF p.1 p₀.1)))
    (y : Bp S) :
    let Z := ∑' n : ℕ, (LinearMap.toContinuousLinearMap R) ^ n
    n2 (restr (↑(block(y.1)) : Set Fine) (Z f)) ≤ M / (1 - b * c) * Real.exp (-(τ * S.dF y.1 p₀.1)) := by
  classical
  dsimp only
  let T := LinearMap.toContinuousLinearMap R
  let Z : Forms →L[ℂ] Forms := ∑' n : ℕ, T ^ n
  let θ := b * c
  let E (z : Bp S) := Real.exp (-(τ * S.dF z.1 p₀.1))
  let W := M * E y
  let Y := (↑(block(y.1)) : Set Fine)
  let ev := ContinuousLinearMap.apply ℂ Forms f
  have hθ : 0 ≤ θ := mul_nonneg hb hc
  have hW : 0 ≤ W := mul_nonneg hM (Real.exp_nonneg _)
  have hGeom := summable_geometric_of_lt_one hθ hSmall
  have hSum : HasSum (fun n : ℕ => (T ^ n) f) (Z f) :=
    ev.hasSum (summable_geometric_of_norm_lt_one hR).hasSum
  have hPow (n : ℕ) (z : Bp S) :
      n2 (restr (↑(block(z.1)) : Set Fine) ((T ^ n) f)) ≤ (θ ^ n * M) * E z := by
    induction n generalizing z with
    | zero => simpa only [pow_zero, ContinuousLinearMap.one_apply, one_mul] using hf z
    | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply]
      have h := vector_operator_l2_profile R hb hτ (show 0 ≤ θ ^ n * M by positivity)
        hRate hRow z p₀ (hsum z) ((T ^ n) f) ih
      exact h.trans_eq (by dsimp only [θ]; ring)
  have hPart (I : Finset ℕ) : n2 (restr Y (∑ n ∈ I, (T ^ n) f)) ≤ W * (1 - θ)⁻¹ := by
    have he : restr Y (∑ n ∈ I, (T ^ n) f) = ∑ n ∈ I, restr Y ((T ^ n) f) := by
      funext i x
      simp only [restr, Finset.sum_apply]
      split_ifs <;> simp
    rw [he]
    refine (Finset.le_sum_of_subadditive (fun v : Forms => n2 v) n2_zero.le n2_add _ _).trans ?_
    have hTerm (n : ℕ) : n2 (restr Y ((T ^ n) f)) ≤ W * θ ^ n :=
      (hPow n y).trans_eq (by dsimp only [W]; ring)
    refine (Finset.sum_le_sum fun n _ => hTerm n).trans ?_
    rw [← Finset.mul_sum, ← tsum_geometric_of_lt_one hθ hSmall]
    exact mul_le_mul_of_nonneg_left (hGeom.sum_le_tsum I (fun n _ => pow_nonneg hθ n)) hW
  have hLim : n2 (restr Y (Z f)) ≤ W * (1 - θ)⁻¹ :=
    le_of_tendsto ((continuous_n2_restr (block(y.1))).tendsto _ |>.comp hSum) (Filter.Eventually.of_forall hPart)
  exact hLim.trans_eq (by dsimp only [θ, E, W]; ring)

end WalkLocal
end CoreLean
