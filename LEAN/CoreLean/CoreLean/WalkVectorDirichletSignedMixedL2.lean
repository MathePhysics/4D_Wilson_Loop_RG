import CoreLean.WalkVectorDirichletGreenMixedL2

/-! Transporting the mixed block bound between the four choices of
forward and backward covariant differences. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SFBounds SmallFieldBlocks VecUnits BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms
local notation "block(" y ")" => Blk S.toDomSeq (S.toDomSeq.sc y) y

/-- The forward difference equals minus the backward difference
applied to the forward transported source. -/
theorem vectorDfw_eq_Dbw_shift (U : Config N (SequenceAverages.N0 S)) (a : ℂ)
    (κ : Fin 4) (J : Forms) :
    vectorDfw a U κ J = -vectorDbw a U κ (fun i => Tsh true U κ (J i)) := by
  funext i x
  simp only [Pi.neg_apply, vectorDfw_apply, vectorDbw_apply, Dfw, Dbw, Tsh, ite_true,
    Config.val, Bool.false_eq_true, ite_false,
    sub_add_cancel, Ad_inv_Ad, ← smul_neg, neg_sub]

/-- A forward translation is a bijection and its transport costs
only the Hilbert–Schmidt bound of the link conjugation. -/
theorem n2_Tsh_true_le (U : Config N (SequenceAverages.N0 S)) (κ : Fin 4) (J : Forms)
    (hAd : ∀ x Z, hs (Ad (U κ x) Z) ≤ 2 * hs Z) :
    n2 (fun i => Tsh true U κ (J i)) ≤ 2 * n2 J := by
  have hsq : (∑ p : Fin 4 × Fine, hs2 (Tsh true U κ (J p.1) p.2)) ≤
      (2 : ℝ) ^ 2 * ∑ p : Fin 4 × Fine, hs2 (J p.1 p.2) := by
    simp only [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have he : ∑ x : Fine, hs2 (J i (x + unit _ κ)) = ∑ x : Fine, hs2 (J i x) :=
      Fintype.sum_equiv (Equiv.addRight (unit _ κ)) _ _ (fun _ => rfl)
    rw [← Finset.mul_sum, ← he, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    change hs2 (Ad (U κ x) (J i (x + unit _ κ))) ≤ _
    rw [← hs_sq, ← hs_sq, ← mul_pow]
    exact pow_le_pow_left₀ (hs_nonneg _) (hAd _ _) 2
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (by rw [Real.sqrt_mul (sq_nonneg (2 : ℝ)), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; rfl)

set_option maxHeartbeats 2500000 in
-- The transported source may meet several blocks, all at bounded distance from its input block.
/-- Transfer a block bound for a backward source difference to the
forward source difference, without a fine-site count. -/
theorem vector_operator_forward_source_l2_at (T : Op) (U : Config N (SequenceAverages.N0 S))
    (a : ℂ) (κ : Fin 4) (hRM : 1 ≤ S.R * S.L ^ S.mM)
    {B τ c : ℝ} (hB : 0 ≤ B) (hτ : 0 ≤ τ)
    (hsum : ∀ y : Bp S, ∑ p : Bp S, Real.exp (-(τ * S.dF y.1 p.1)) ≤ c)
    (hAd : ∀ x Z, hs (Ad (U κ x) Z) ≤ 2 * hs Z)
    (y : Bp S)
    (hBack : ∀ p : Bp S, ∀ J : Forms, SuppIn (↑(block(p.1)) : Set Fine) J →
      n2 (restr (↑(block(y.1)) : Set Fine) (T (vectorDbw a U κ J))) ≤
        B * Real.exp (-(τ * S.dF y.1 p.1)) * n2 J)
    (p : Bp S) (J : Forms) (hJ : SuppIn (↑(block(p.1)) : Set Fine) J) :
    n2 (restr (↑(block(y.1)) : Set Fine) (T (vectorDfw a U κ J))) ≤
      (2 * Real.exp (2 * τ * (S.L + 4)) * c * B) * Real.exp (-(τ * S.dF y.1 p.1)) * n2 J := by
  classical
  let R := (S.L : ℝ) + 4
  let E := Real.exp (τ * R)
  let W := Real.exp (-(τ * S.dF y.1 p.1))
  let I := Finset.univ.filter fun z : Bp S => S.dF p.1 z.1 ≤ R
  let Bk (z : Bp S) : Set Fine := ↑(block(z.1))
  let Jp : Forms := fun i => Tsh true U κ (J i)
  let D := T * vectorDbw a U κ
  let w := B * (E * W) * (2 * n2 J)
  have hn := n2_nonneg J
  have hw : 0 ≤ w := by dsimp only [w, E, W]; positivity
  have hDisj (i : Bp S) (_ : i ∈ I) (j : Bp S) (_ : j ∈ I) (hij : i ≠ j) : Disjoint (Bk i) (Bk j) := by
    refine Set.disjoint_left.mpr fun x hi hj => hij (Subtype.ext ?_)
    exact (bc_of_mem_blk S.toDomSeq i.2 hi).symm.trans (bc_of_mem_blk S.toDomSeq j.2 hj)
  have hSupp (i : Fin 4) (x : Fine) (hx : ∀ z ∈ I, x ∉ Bk z) : Jp i x = 0 := by
    let t := x + unit (SequenceAverages.N0 S) κ
    have ht : t ∉ block(p.1) := by
      intro h
      have h₀ := dF_bc_le S t
      rw [bc_of_mem_blk S.toDomSeq p.2 h, S.dF_comm t p.1] at h₀
      have h₁ := dF_bc_le S x
      have h₂ : S.dF t x ≤ S.L := by
        have hh := (dF_unit_le S hRM x κ).1
        rw [S.dF_comm]
        exact hh
      have h₃ := S.dF_triangle p.1 t (bc S.toDomSeq x)
      have h₄ := S.dF_triangle t x (bc S.toDomSeq x)
      have hI : (⟨bc S.toDomSeq x, bc_mem_detB S x⟩ : Bp S) ∈ I := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only [R]
        linarith only [h₀, h₁, h₂, h₃, h₄]
      exact hx _ hI (mem_blk_bc S x)
    change Ad (U κ x) (J i t) = 0
    rw [hJ i t ht]
    simp [Ad]
  have hCard : (I.card : ℝ) ≤ E * c := by
    calc
      _ = ∑ _z ∈ I, (1 : ℝ) := by simp
      _ ≤ ∑ z ∈ I, E * Real.exp (-(τ * S.dF p.1 z.1)) := by
        refine Finset.sum_le_sum fun z hz => ?_
        have hd := (Finset.mem_filter.mp hz).2
        dsimp only [E]
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith only [mul_le_mul_of_nonneg_left hd hτ])
      _ = E * ∑ z ∈ I, Real.exp (-(τ * S.dF p.1 z.1)) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
          (fun _ _ _ => Real.exp_nonneg _)).trans (hsum p)) (Real.exp_nonneg _)
  have hAdd (f g : Forms) : restr (Bk y) (f + g) = restr (Bk y) f + restr (Bk y) g := by
    funext i x
    simp only [restr, Pi.add_apply]
    split_ifs <;> simp
  have hZero : restr (Bk y) (0 : Forms) = 0 := by funext i x; simp [restr]
  have hkey := split_bound I Bk hDisj (fun f : Forms => n2 (restr (Bk y) f)) (by rw [hZero, n2_zero])
    (fun f g => by rw [hAdd]; exact n2_add _ _) D Jp hSupp (K := w) (fun z hz => by
      have hzJ := (n2_restr_le (Bk z) Jp).trans (n2_Tsh_true_le U κ J hAd)
      have hd := (Finset.mem_filter.mp hz).2
      have hd' : S.dF y.1 p.1 ≤ S.dF y.1 z.1 + R := by
        rw [S.dF_comm p.1 z.1] at hd
        exact (S.dF_triangle y.1 z.1 p.1).trans (add_le_add le_rfl hd)
      have he : Real.exp (-(τ * S.dF y.1 z.1)) ≤ E * W := by
        dsimp only [E, W]
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hd' hτ])
      exact (hBack z _ (restr_supp _ _)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left he hB) hzJ (n2_nonneg _) (by dsimp only [E, W]; positivity)))
  have hNeg (f : Forms) : restr (Bk y) (-f) = -restr (Bk y) f := by
    funext i x
    simp only [restr, Pi.neg_apply]
    split_ifs <;> simp
  change n2 (restr (Bk y) (T (vectorDfw a U κ J))) ≤ _
  rw [vectorDfw_eq_Dbw_shift, map_neg, hNeg, n2_neg]
  refine (hkey.trans (mul_le_mul_of_nonneg_right hCard hw)).trans_eq ?_
  dsimp only [w, E, W]
  rw [show Real.exp (2 * τ * R) = Real.exp (τ * R) ^ 2 by rw [pow_two, ← Real.exp_add]; congr 1; ring]
  ring

/-- Transfer a uniform backward-source bound at all blocks. -/
theorem vector_operator_forward_source_l2 (T : Op) (U : Config N (SequenceAverages.N0 S))
    (a : ℂ) (κ : Fin 4) (hRM : 1 ≤ S.R * S.L ^ S.mM)
    {B τ c : ℝ} (hB : 0 ≤ B) (hτ : 0 ≤ τ)
    (hsum : ∀ y : Bp S, ∑ p : Bp S, Real.exp (-(τ * S.dF y.1 p.1)) ≤ c)
    (hAd : ∀ x Z, hs (Ad (U κ x) Z) ≤ 2 * hs Z)
    (hBack : ∀ y p : Bp S, ∀ J : Forms, SuppIn (↑(block(p.1)) : Set Fine) J →
      n2 (restr (↑(block(y.1)) : Set Fine) (T (vectorDbw a U κ J))) ≤
        B * Real.exp (-(τ * S.dF y.1 p.1)) * n2 J)
    (y p : Bp S) (J : Forms) (hJ : SuppIn (↑(block(p.1)) : Set Fine) J) :
    n2 (restr (↑(block(y.1)) : Set Fine) (T (vectorDfw a U κ J))) ≤
      (2 * Real.exp (2 * τ * (S.L + 4)) * c * B) * Real.exp (-(τ * S.dF y.1 p.1)) * n2 J :=
  vector_operator_forward_source_l2_at T U a κ hRM hB hτ hsum hAd y (hBack y) p J hJ

/-- Transfer a forward-output block bound to a backward-output bound
by transporting the translated block. -/
theorem vector_operator_backward_output_l2 (U : Config N (SequenceAverages.N0 S))
    (a : ℂ) (ν : Fin 4) (hRM : 1 ≤ S.R * S.L ^ S.mM)
    {B τ c : ℝ} (hB : 0 ≤ B) (hτ : 0 ≤ τ)
    (hsum : ∀ y : Bp S, ∑ p : Bp S, Real.exp (-(τ * S.dF y.1 p.1)) ≤ c)
    (hAd : ∀ x Z, hs (Ad (U ν x)⁻¹ Z) ≤ 2 * hs Z)
    (y p : Bp S) (v : Forms)
    (hv : ∀ z : Bp S, n2 (restr (↑(block(z.1)) : Set Fine) (vectorDfw a U ν v)) ≤
      B * Real.exp (-(τ * S.dF z.1 p.1))) :
    n2 (restr (↑(block(y.1)) : Set Fine) (vectorDbw a U ν v)) ≤
      (2 * Real.exp (2 * τ * (S.L + 4)) * c * B) * Real.exp (-(τ * S.dF y.1 p.1)) := by
  classical
  let Y := block(y.1)
  have h := n2_translated_block_profile_le y p Y (by exact Finset.Subset.refl _) (-unit _ ν)
    (vectorDfw a U ν v)
    (fun x _ => by simpa only [← sub_eq_add_neg] using (dF_unit_le S hRM x ν).2)
    hτ hB (hsum y) (fun z _ => hv z)
  refine (n2_restr_bwd U a ν Y v hAd).trans ?_
  have h' := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)
  simpa only [← sub_eq_add_neg, mul_assoc] using h'

set_option maxHeartbeats 1600000 in
-- The forward-source and backward-output transfers spend independent factors.
/-- Extend a mixed forward-output and backward-source block bound
to both choices of covariant difference at either end. -/
theorem vector_mixed_l2_signed (Q : Op) (U : Config N (SequenceAverages.N0 S))
    (a : ℂ) (ν κ : Fin 4) (hRM : 1 ≤ S.R * S.L ^ S.mM)
    {B τ c : ℝ} (hB : 0 ≤ B) (hτ : 0 ≤ τ) (hc : 0 ≤ c)
    (hsum : ∀ y : Bp S, ∑ p : Bp S, Real.exp (-(τ * S.dF y.1 p.1)) ≤ c)
    (hAdIn : ∀ x Z, hs (Ad (U κ x) Z) ≤ 2 * hs Z)
    (hAdOut : ∀ x Z, hs (Ad (U ν x)⁻¹ Z) ≤ 2 * hs Z)
    (hBase : ∀ y p : Bp S, ∀ J : Forms, SuppIn (↑(block(p.1)) : Set Fine) J →
      n2 (restr (↑(block(y.1)) : Set Fine) (vectorDfw a U ν (Q (vectorDbw a U κ J)))) ≤
        B * Real.exp (-(τ * S.dF y.1 p.1)) * n2 J)
    (y p : Bp S) (J : Forms) (hJ : SuppIn (↑(block(p.1)) : Set Fine) J)
    (outForward inForward : Bool) :
    let D (fw : Bool) (i : Fin 4) := if fw then vectorDfw a U i else vectorDbw a U i
    let K := 2 * Real.exp (2 * τ * (S.L + 4)) * c
    n2 (restr (↑(block(y.1)) : Set Fine) (D outForward ν (Q (D inForward κ J)))) ≤
      ((if outForward then 1 else K) * (if inForward then K else 1) * B) *
        Real.exp (-(τ * S.dF y.1 p.1)) * n2 J := by
  dsimp only
  let K := 2 * Real.exp (2 * τ * (S.L + 4)) * c
  let Bi := (if inForward then K else 1) * B
  let v := Q ((if inForward then vectorDfw a U κ else vectorDbw a U κ) J)
  let L := vectorDfw a U ν * Q
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hBi : 0 ≤ Bi := mul_nonneg (by cases inForward <;> simp [hK]) hB
  have hF (z : Bp S) : n2 (restr (↑(block(z.1)) : Set Fine) (vectorDfw a U ν v)) ≤
      Bi * Real.exp (-(τ * S.dF z.1 p.1)) * n2 J := by
    cases inForward
    · simpa only [v, Bi, Bool.false_eq_true, ite_false, one_mul] using hBase z p J hJ
    · have he := vector_operator_forward_source_l2 L U a κ hRM hB hτ hsum hAdIn hBase z p J hJ
      change n2 (restr (↑(block(z.1)) : Set Fine) (vectorDfw a U ν (Q (vectorDfw a U κ J)))) ≤
        K * B * Real.exp (-(τ * S.dF z.1 p.1)) * n2 J at he
      simpa only [v, Bi, ite_true] using he
  change n2 (restr (↑(block(y.1)) : Set Fine) ((if outForward then vectorDfw a U ν else vectorDbw a U ν) v)) ≤ _
  cases outForward
  · simp only [Bool.false_eq_true, ite_false]
    have hp (z : Bp S) : n2 (restr (↑(block(z.1)) : Set Fine) (vectorDfw a U ν v)) ≤
        (Bi * n2 J) * Real.exp (-(τ * S.dF z.1 p.1)) := (hF z).trans_eq (by ring)
    have h := vector_operator_backward_output_l2 U a ν hRM (mul_nonneg hBi (n2_nonneg _)) hτ hsum hAdOut y p v hp
    refine h.trans_eq ?_
    change K * (Bi * n2 J) * Real.exp (-(τ * S.dF y.1 p.1)) =
      K * (if inForward then K else 1) * B * Real.exp (-(τ * S.dF y.1 p.1)) * n2 J
    dsimp only [Bi]
    ring
  · simpa only [Bi, ite_true, one_mul] using hF y

end WalkLocal
end CoreLean
