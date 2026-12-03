import CoreLean.WalkVectorDirichletLaplacianL2

/-! Propagation of an inverse-spacing block Hilbert–Schmidt profile
through powers of a vector remainder. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SFBounds SmallFieldBlocks VecUnits BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms
local notation "block(" y ")" => Blk S.toDomSeq (S.toDomSeq.sc y) y

set_option maxHeartbeats 2500000 in
-- Use the triangle inequality in the physical block norm before the weighted convolution.
/-- An order-zero block Hilbert–Schmidt kernel preserves an
inverse-spacing profile. The ratio of two block spacings spends
part of the exponent, and the block summability controls the norm. -/
theorem vector_operator_l2_inverse_spacing_profile (R : Op)
    {b δ τ c M : ℝ} (hb : 0 ≤ b) (hτ : 0 ≤ τ) (hM : 0 ≤ M)
    (hRate : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) + 2 * τ ≤ δ)
    (hRow : ∀ y p : Bp S, ∀ f : Forms, SuppIn (↑(block(p.1)) : Set Fine) f →
      n2 (restr (↑(block(y.1)) : Set Fine) (R f)) ≤ b * Real.exp (-(δ * S.dF y.1 p.1)) * n2 f)
    (y p₀ : Bp S) (hsum : ∑ p : Bp S, Real.exp (-(τ * S.dF y.1 p.1)) ≤ c) (f : Forms)
    (hf : ∀ p : Bp S, n2 (restr (↑(block(p.1)) : Set Fine) f) ≤
      (SequenceAverages.a0 S * aB S p)⁻¹ * M * Real.exp (-(τ * S.dF p.1 p₀.1))) :
    n2 (restr (↑(block(y.1)) : Set Fine) (R f)) ≤
      (SequenceAverages.a0 S * aB S y)⁻¹ * (b * S.L * c * M) * Real.exp (-(τ * S.dF y.1 p₀.1)) := by
  classical
  let s := SequenceAverages.a0 S
  let a (z : Bp S) := s * aB S z
  let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let E := Real.exp (-(τ * S.dF y.1 p₀.1))
  let Bk (p : Bp S) : Set Fine := ↑(block(p.1))
  let fb (p : Bp S) := restr (Bk p) f
  let K := (a y)⁻¹ * (b * S.L * M) * E
  have hs : 0 < s := SequenceAverages.a0_pos S
  have ha (p : Bp S) : 0 < a p := mul_pos hs (aB_pos S p)
  have hK : 0 ≤ K := by have h := ha y; dsimp only [K, E]; positivity
  have hDiff (p : Bp S) : (a p)⁻¹ ≤ S.L * (a y)⁻¹ * Real.exp (ε * S.dF y.1 p.1) := by
    have hSplit (p : Bp S) : (a p)⁻¹ = s⁻¹ * (aB S p)⁻¹ := by
      have hp := aB_pos S p
      dsimp only [a]
      field_simp [hs.ne', hp.ne']
    rw [hSplit, hSplit]
    have he := aB_dn S y p
    change (aB S p)⁻¹ ≤ (S.L : ℝ) * (aB S y)⁻¹ * Real.exp (ε * S.dF y.1 p.1) at he
    exact (mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hs.le)).trans_eq (by ring)
  have hTerm (p : Bp S) : n2 (restr (Bk y) (R (fb p))) ≤ K * Real.exp (-(τ * S.dF y.1 p.1)) := by
    let W := Real.exp (-(δ * S.dF y.1 p.1))
    let Ep := Real.exp (-(τ * S.dF p.1 p₀.1))
    let H := Real.exp (ε * S.dF y.1 p.1)
    have hE : W * H * Ep ≤ E * Real.exp (-(τ * S.dF y.1 p.1)) := by
      dsimp only [W, H, Ep, E]
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_right (show ε + 2 * τ ≤ δ from hRate) (S.dF_nonneg y.1 p.1)
      linarith only [h, mul_le_mul_of_nonneg_left (S.dF_triangle y.1 p.1 p₀.1) hτ]
    have hCoef : 0 ≤ b * S.L * (a y)⁻¹ * M := by have h := ha y; positivity
    calc
      _ ≤ b * W * n2 (fb p) := hRow y p _ (restr_supp _ _)
      _ ≤ b * W * ((a p)⁻¹ * M * Ep) := mul_le_mul_of_nonneg_left (hf p) (by dsimp only [W]; positivity)
      _ ≤ b * W * ((S.L * (a y)⁻¹ * H) * M * Ep) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hDiff p) hM) (Real.exp_nonneg _))
          (by dsimp only [W]; positivity)
      _ = (b * S.L * (a y)⁻¹ * M) * (W * H * Ep) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hE hCoef).trans_eq (by dsimp only [K]; ring)
  have hf₀ : f = ∑ p : Bp S, fb p := by
    refine split_eq Finset.univ Bk ?_ f ?_
    · intro i _ j _ hij
      refine Set.disjoint_left.mpr fun x hi hj => hij (Subtype.ext ?_)
      exact (bc_of_mem_blk S.toDomSeq i.2 hi).symm.trans (bc_of_mem_blk S.toDomSeq j.2 hj)
    · intro i x hx
      exact (hx ⟨bc S.toDomSeq x, bc_mem_detB S x⟩ (Finset.mem_univ _) (mem_blk_bc S x)).elim
  have hSum : restr (Bk y) (R f) = ∑ p : Bp S, restr (Bk y) (R (fb p)) := by
    rw [hf₀, map_sum]
    funext i x
    simp only [restr, Finset.sum_apply]
    split_ifs <;> simp
  change n2 (restr (Bk y) (R f)) ≤ (a y)⁻¹ * (b * S.L * c * M) * E
  rw [hSum]
  refine (Finset.le_sum_of_subadditive (fun v : Forms => n2 v) n2_zero.le n2_add _ _).trans ?_
  refine (Finset.sum_le_sum fun p _ => hTerm p).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hsum hK).trans_eq (by dsimp only [K]; ring)

/-- Each power of the remainder gains one more power of the
block convolution coefficient on the inverse-spacing profile. -/
theorem vector_remainder_pow_l2_inverse_spacing_profile (R : Op)
    {b δ τ c M : ℝ} (hb : 0 ≤ b) (hτ : 0 ≤ τ) (hc : 0 ≤ c) (hM : 0 ≤ M)
    (hRate : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) + 2 * τ ≤ δ)
    (hRow : ∀ y p : Bp S, ∀ f : Forms, SuppIn (↑(block(p.1)) : Set Fine) f →
      n2 (restr (↑(block(y.1)) : Set Fine) (R f)) ≤ b * Real.exp (-(δ * S.dF y.1 p.1)) * n2 f)
    (p₀ : Bp S) (hsum : ∀ y : Bp S, ∑ p : Bp S, Real.exp (-(τ * S.dF y.1 p.1)) ≤ c) (f : Forms)
    (hf : ∀ p : Bp S, n2 (restr (↑(block(p.1)) : Set Fine) f) ≤
      (SequenceAverages.a0 S * aB S p)⁻¹ * M * Real.exp (-(τ * S.dF p.1 p₀.1))) :
    ∀ (n : ℕ) (y : Bp S), n2 (restr (↑(block(y.1)) : Set Fine) ((R ^ n) f)) ≤
      (SequenceAverages.a0 S * aB S y)⁻¹ * ((b * S.L * c) ^ n * M) * Real.exp (-(τ * S.dF y.1 p₀.1)) := by
  intro n
  induction n with
  | zero => intro y; simpa only [pow_zero, one_apply_eq_self, one_mul] using hf y
  | succ n ih =>
    intro y
    have hMn : 0 ≤ (b * S.L * c) ^ n * M := by positivity
    have h := vector_operator_l2_inverse_spacing_profile R hb hτ hMn hRate hRow y p₀ (hsum y) ((R ^ n) f) ih
    rw [pow_succ', mul_apply_eq_comp]
    exact h.trans_eq (by ring)

set_option maxHeartbeats 1600000 in
-- Compare both differences of the block norms with the supremum norm of the field difference.
/-- The block Hilbert–Schmidt norm is continuous in the fine-form
supremum topology used to sum the operator series. -/
theorem continuous_n2_restr (Y : Finset Fine) :
    Continuous (fun f : Forms => n2 (restr (↑Y : Set Fine) f)) := by
  have hEntry (i : Fin 4) (x : Fine) (a b : Fin N) : Continuous (fun f : Forms => f i x a b) := by
    let E : Forms →ₗ[ℂ] ℂ :=
      { toFun := fun f => f i x a b
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact LinearMap.continuous_of_finiteDimensional E
  have hSum {ι : Type} (I : Finset ι) (f : ι → Forms → ℝ)
      (hf : ∀ i ∈ I, Continuous (f i)) : Continuous (fun v => ∑ i ∈ I, f i v) := by
    classical
    induction I using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (continuous_const : Continuous (fun _ : Forms => (0 : ℝ)))
    | insert i I hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self _ _)).add (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))
  simp_rw [n2_restr_finset, hs2_eq_sum, Complex.normSq_eq_norm_sq]
  refine Real.continuous_sqrt.comp (hSum Y _ fun x _ => hSum Finset.univ _ fun i _ => ?_)
  exact continuous_const.mul (hSum Finset.univ _ fun a _ =>
    hSum Finset.univ _ fun b _ => (hEntry i x b a).norm.pow 2)

set_option maxHeartbeats 2500000 in
-- Pass from uniformly bounded finite partial sums to the operator sum.
/-- The Neumann sum preserves the inverse-spacing block profile
with the geometric-series coefficient. -/
theorem vector_remainder_neumann_l2_inverse_spacing_profile (R : Op)
    {b δ τ c M : ℝ} (hb : 0 ≤ b) (hτ : 0 ≤ τ) (hc : 0 ≤ c) (hM : 0 ≤ M)
    (hSmall : b * S.L * c < 1) (hR : ‖LinearMap.toContinuousLinearMap R‖ < 1)
    (hRate : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) + 2 * τ ≤ δ)
    (hRow : ∀ y p : Bp S, ∀ f : Forms, SuppIn (↑(block(p.1)) : Set Fine) f →
      n2 (restr (↑(block(y.1)) : Set Fine) (R f)) ≤ b * Real.exp (-(δ * S.dF y.1 p.1)) * n2 f)
    (p₀ : Bp S) (hsum : ∀ y : Bp S, ∑ p : Bp S, Real.exp (-(τ * S.dF y.1 p.1)) ≤ c) (f : Forms)
    (hf : ∀ p : Bp S, n2 (restr (↑(block(p.1)) : Set Fine) f) ≤
      (SequenceAverages.a0 S * aB S p)⁻¹ * M * Real.exp (-(τ * S.dF p.1 p₀.1))) (y : Bp S) :
    let Z := ∑' n : ℕ, (LinearMap.toContinuousLinearMap R) ^ n
    n2 (restr (↑(block(y.1)) : Set Fine) (Z f)) ≤
      (SequenceAverages.a0 S * aB S y)⁻¹ * (M / (1 - b * S.L * c)) * Real.exp (-(τ * S.dF y.1 p₀.1)) := by
  classical
  dsimp only
  let T := LinearMap.toContinuousLinearMap R
  let Z : Forms →L[ℂ] Forms := ∑' n : ℕ, T ^ n
  let θ := b * S.L * c
  let W := (SequenceAverages.a0 S * aB S y)⁻¹ * M * Real.exp (-(τ * S.dF y.1 p₀.1))
  let Y := (↑(block(y.1)) : Set Fine)
  let ev := ContinuousLinearMap.apply ℂ Forms f
  have hθ : 0 ≤ θ := by dsimp only [θ]; positivity
  have hW : 0 ≤ W := by
    have hs := SequenceAverages.a0_pos S
    have ha := aB_pos S y
    dsimp only [W]
    positivity
  have hGeom := summable_geometric_of_lt_one hθ hSmall
  have hSum : HasSum (fun n : ℕ => (T ^ n) f) (Z f) :=
    ev.hasSum ((summable_geometric_of_norm_lt_one hR).hasSum)
  have hT (n : ℕ) : n2 (restr Y ((T ^ n) f)) ≤ W * θ ^ n := by
    have he : (T ^ n) f = (R ^ n) f := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', pow_succ', ContinuousLinearMap.mul_apply, Module.End.mul_apply, ih]
        rfl
    rw [he]
    refine (vector_remainder_pow_l2_inverse_spacing_profile R hb hτ hc hM hRate hRow p₀ hsum f hf n y).trans_eq ?_
    dsimp only [W, θ]
    ring
  have hPart (I : Finset ℕ) :
      n2 (restr Y (∑ n ∈ I, (T ^ n) f)) ≤ W * (1 - θ)⁻¹ := by
    have he : restr Y (∑ n ∈ I, (T ^ n) f) = ∑ n ∈ I, restr Y ((T ^ n) f) := by
      funext i x
      simp only [restr, Finset.sum_apply]
      split_ifs <;> simp
    rw [he]
    refine (Finset.le_sum_of_subadditive (fun v : Forms => n2 v) n2_zero.le n2_add _ _).trans ?_
    refine (Finset.sum_le_sum fun n _ => hT n).trans ?_
    rw [← Finset.mul_sum, ← tsum_geometric_of_lt_one hθ hSmall]
    exact mul_le_mul_of_nonneg_left (hGeom.sum_le_tsum I (fun n _ => pow_nonneg hθ n)) hW
  have hlim : n2 (restr Y (Z f)) ≤ W * (1 - θ)⁻¹ :=
    le_of_tendsto ((continuous_n2_restr (block(y.1))).tendsto _ |>.comp hSum) (Filter.Eventually.of_forall hPart)
  refine hlim.trans_eq ?_
  dsimp only [W, θ]
  ring

end WalkLocal
end CoreLean
