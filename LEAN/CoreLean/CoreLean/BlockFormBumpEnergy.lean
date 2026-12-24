module

public import CoreLean.BlockFormBumpTest

@[expose] public section

/-! The curl and divergence contributions to the concrete test-field energy. -/

namespace CoreLean
namespace BlockFormDirichlet
namespace LayerBump

open Lattices SequenceAverages SequenceOperators ConcretePairing

variable (S : SeqDom) {N : ℕ}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "a" => SequenceAverages.a0 S

/-- The squared Hilbert–Schmidt norm of the covariant forward differences. -/
noncomputable def gradientSq (U : Config N (SequenceAverages.N0 S))
    (f : Form1 N (SequenceAverages.N0 S)) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, ∑ x : Fine, a ^ 4 * hs2 (Dfw (a : ℂ) U i (f j) x)

private lemma pair0_self_re_le (f : Form0 N (SequenceAverages.N0 S)) :
    (pair0 (a : ℂ) f f).re ≤ ∑ x, a ^ 4 * hs2 (f x) := by
  simp only [pair0, Complex.re_sum, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← hs_sq, pow_two]
  exact (Complex.re_le_norm _).trans (norm_ntr_mul_le _ _)

private lemma hs2_sub_le (X Y : Mat) : hs2 (X - Y) ≤ 2 * (hs2 X + hs2 Y) := by
  simp only [← hs_sq]
  exact (pow_le_pow_left₀ (hs_nonneg _) (RegularAverages.hs_sub_le' X Y) 2).trans
    (by nlinarith only [sq_nonneg (hs X - hs Y)])

/-- The covariant curl energy is at most twice the forward gradient energy. -/
theorem curl_energy_le_gradient (U : Config N (SequenceAverages.N0 S))
    (f : Form1 N (SequenceAverages.N0 S)) :
    (pair2 (a : ℂ) (D1 (a : ℂ) U f) (D1 (a : ℂ) U f)).re ≤ 2 * gradientSq S U f := by
  classical
  let g (i j : Fin 4) := ∑ x : Fine, a ^ 4 * hs2 (Dfw (a : ℂ) U i (f j) x)
  have hg (i j : Fin 4) : 0 ≤ g i j :=
    Finset.sum_nonneg fun x _ => mul_nonneg (by positivity) (hs2_nonneg _)
  have h (i j : Fin 4) :
      (pair0 (a : ℂ) (D1 (a : ℂ) U f i j) (D1 (a : ℂ) U f i j)).re ≤
        2 * (g i j + g j i) := by
    refine (pair0_self_re_le S _).trans ?_
    unfold g
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [show 2 * (a ^ 4 * hs2 (Dfw (a : ℂ) U i (f j) x) +
        a ^ 4 * hs2 (Dfw (a : ℂ) U j (f i) x)) =
        a ^ 4 * (2 * (hs2 (Dfw (a : ℂ) U i (f j) x) +
          hs2 (Dfw (a : ℂ) U j (f i) x))) by ring]
    exact mul_le_mul_of_nonneg_left (hs2_sub_le _ _) (by positivity)
  unfold pair2
  simp only [Complex.re_sum, apply_ite Complex.re, Complex.zero_re]
  calc
    _ ≤ ∑ i : Fin 4, ∑ j : Fin 4, if i < j then 2 * (g i j + g j i) else 0 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      split_ifs
      · exact h i j
      · rfl
    _ = 2 * ((∑ i : Fin 4, ∑ j : Fin 4, if i < j then g i j else 0) +
        (∑ i : Fin 4, ∑ j : Fin 4, if i < j then g j i else 0)) := by
      simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> ring
    _ ≤ _ := by
      rw [Finset.sum_comm (f := fun i j : Fin 4 => if i < j then g j i else 0)]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      change (if i < j then g i j else 0) + (if j < i then g i j else 0) ≤ g i j
      split_ifs with h₁ h₂
      · omega
      · simp
      · simp
      · simpa using hg i j

private lemma Dbw_eq_forward (U : Config N (SequenceAverages.N0 S)) (i : Fin 4)
    (f : Form0 N (SequenceAverages.N0 S)) (x : Fine) :
    Dbw (a : ℂ) U i f x =
      -Ad (U i (x - unit _ i))⁻¹ (Dfw (a : ℂ) U i f (x - unit _ i)) := by
  unfold Dbw Dfw
  change (a : ℂ)⁻¹ • (Ad (U i (x - unit _ i))⁻¹ (f (x - unit _ i)) - f x) = _
  rw [sub_add_cancel, Ad_smul, Ad_sub, Ad_inv_Ad, ← smul_neg, neg_sub]

private lemma hs2_divergence_le_at (U : Config N (SequenceAverages.N0 S))
    (hU : U.IsGaugeField) (f : Form1 N (SequenceAverages.N0 S)) (x : Fine) :
    hs2 (Ds1 (a : ℂ) U f x) ≤
      4 * ∑ i : Fin 4, hs2 (Dfw (a : ℂ) U i (f i) (x - unit _ i)) := by
  classical
  have hd (i : Fin 4) : hs (Dbw (a : ℂ) U i (f i) x) =
      hs (Dfw (a : ℂ) U i (f i) (x - unit _ i)) := by
    rw [Dbw_eq_forward S, SupportCont.hs_neg,
      SFBounds.hs_Ad_unitary (SupportCont.unitary_inv (hU _ _))]
  let v (i : Fin 4) := Dbw (a : ℂ) U i (f i) x
  have hv : hs (∑ i, v i) ≤ ∑ i, hs (v i) := RegularAverages.hs_sum_le _ _
  change hs2 (∑ i, v i) ≤ _
  simp only [← hs_sq]
  refine (pow_le_pow_left₀ (hs_nonneg _) hv 2).trans ?_
  simpa only [v, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, hd] using
    (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 4))) (f := fun i => hs (v i)))

/-- The divergence energy is at most four times the forward gradient energy. -/
theorem divergence_energy_le_gradient (U : Config N (SequenceAverages.N0 S))
    (hU : U.IsGaugeField) (f : Form1 N (SequenceAverages.N0 S)) :
    (pairForm0 (a : ℂ) (Ds1L (a : ℂ) U f) (Ds1L (a : ℂ) U f)).re ≤
      4 * gradientSq S U f := by
  classical
  have hpair : pairForm0 (a : ℂ) (Ds1L (a : ℂ) U f) (Ds1L (a : ℂ) U f) =
      pair0 (a : ℂ) (Ds1 (a : ℂ) U f) (Ds1 (a : ℂ) U f) := by
    rw [pairForm0, wpair_apply, Ds1L_apply, pair0]
  rw [hpair]
  refine (pair0_self_re_le S _).trans ?_
  calc
    _ ≤ ∑ x : Fine, a ^ 4 * (4 * ∑ i : Fin 4, hs2 (Dfw (a : ℂ) U i (f i)
        (x - unit _ i))) := Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (hs2_divergence_le_at S U hU f x) (by positivity)
    _ = 4 * ∑ x : Fine, ∑ i : Fin 4, a ^ 4 * hs2 (Dfw (a : ℂ) U i (f i)
        (x - unit _ i)) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    _ = 4 * ∑ i : Fin 4, ∑ x : Fine, a ^ 4 * hs2 (Dfw (a : ℂ) U i (f i) x) := by
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact Fintype.sum_equiv (Equiv.subRight (unit _ i)) _ _ fun x => rfl
    _ ≤ _ := by
      unfold gradientSq
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine Finset.sum_le_sum fun i _ => ?_
      exact Finset.single_le_sum (f := fun j : Fin 4 => ∑ x : Fine,
        a ^ 4 * hs2 (Dfw (a : ℂ) U i (f j) x)) (fun j _ => Finset.sum_nonneg fun x _ =>
        mul_nonneg (by positivity) (hs2_nonneg _)) (Finset.mem_univ i)

/-- The divergence of a real fine form has values in the real Lie algebra. -/
theorem divergence_mem_lie {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) (hU : LatticeKappa.IsGField G U)
    (f : Form1 N (SequenceAverages.N0 S)) (hf : ∀ i x, f i x ∈ G.lie) (x : Fine) :
    Ds1L (a : ℂ) U f x ∈ G.lie := by
  classical
  have hi (i : Fin 4) : Dbw (a : ℂ) U i (f i) x ∈ G.lie := by
    unfold Dbw
    rw [← Complex.ofReal_inv, sub_eq_add_neg]
    exact G.smul_mem_lie (hG.add_mem _ (GaugeGroup.Ad_mem_lie
      (hU.val_mem ⟨x, i, false⟩) (hf _ _)) _ (G.neg_mem_lie (hf _ _))) _
  have hsum (T : Finset (Fin 4)) : ∑ i ∈ T, Dbw (a : ℂ) U i (f i) x ∈ G.lie := by
    induction T using Finset.induction_on with
    | empty => simpa using G.zero_mem_lie
    | insert i T hT ih => rw [Finset.sum_insert hT]; exact hG.add_mem _ (hi i) _ ih
  exact hsum Finset.univ

/-- The concrete Hessian energy separates into the curl energy and the
curvature form. -/
theorem hessian_energy_split [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) (f : Form1 N (SequenceAverages.N0 S))
    (hf : ∀ i x, f i x ∈ G.lie) :
    (pairForm1 (a : ℂ) (hessLin (a : ℂ) hG (Complex.ofReal_ne_zero.mpr (a0_pos S).ne') U f) f).re =
      (pair2 (a : ℂ) (D1 (a : ℂ) U f) (D1 (a : ℂ) U f)).re +
        (hessBil (a : ℂ) f f U).re := by
  rw [pairForm1_symm (a : ℂ), pairForm1_apply]
  change (pair1 (a : ℂ) f (hessOp (a : ℂ) hG U f)).re = _
  rw [pair1_hessOp_eq (a : ℂ) hG (Complex.ofReal_ne_zero.mpr (a0_pos S).ne') U f
    (fun i x => GaugeGroup.lie_subset_lieC (hf i x)), Complex.add_re]

end LayerBump
end BlockFormDirichlet
end CoreLean
