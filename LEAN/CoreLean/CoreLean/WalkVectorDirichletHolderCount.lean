module

public import CoreLean.WalkVectorDirichletHolderCutoffTests
public import CoreLean.WalkCount
public import CoreLean.WalkUnitsSecG

@[expose] public section

/-! Uniform overlap on the enlarged output blocks used by the Hölder norm. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom PartitionUnity SFBounds SmallFieldBlocks WalkBridge

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)

open Classical in
/-- Cubes whose cutoff or one-bond stencil can meet the enlarged block. -/
noncomputable def holderCutoffCubes (y : Bp S) : Finset (WalkBridge.toScales S hM hR).Idx :=
  Finset.univ.filter fun q => y.1 ∈ ptsQt hM hR (q := q)

/-- The scale of a cube meeting the enlarged output block differs by at
most one from the block scale. -/
theorem holderCutoffCube_scales (hM3 : 3 ≤ S.mM) (y : Bp S)
    {q : (WalkBridge.toScales S hM hR).Idx} (hq : q ∈ holderCutoffCubes hM hR y) :
    (q.1 : ℕ) ≤ S.toDomSeq.sc y.1 + 1 ∧ S.toDomSeq.sc y.1 ≤ (q.1 : ℕ) + 1 := by
  classical
  have hyQ : y.1 ∈ ptsQt hM hR (q := q) := (Finset.mem_filter.mp hq).2
  obtain ⟨-, x, hx, x', hstep, hne⟩ := Finset.mem_filter.mp hyQ
  have hIn : (WalkBridge.toDomains S hM hR).InD q := by
    by_contra hn
    exact hne (by simp [hW, Domains.hpu, hn])
  have hNear := near_of_ptsQt hM hR hIn hM3 hyQ (p := y.1)
    (by rw [dinf_self'' S]; push_cast; positivity)
  have hNear' : dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ 10 * sM S q.1 := by
    linarith only [hNear, sM_pos (S := S) q.1]
  exact ⟨sc_ge_of_near hM hR hIn hNear', sc_le_of_near hM hR hIn hNear'⟩
-- Bound the scales and locate the cube centre in each coordinate.
/-- The enlarged block and one-bond stencil can meet at most 48 walk cubes. -/
theorem card_holderCutoffCubes_le (hM3 : 3 ≤ S.mM) (y : Bp S) :
    (holderCutoffCubes hM hR y).card ≤ 48 := by
  classical
  let T := WalkBridge.toScales S hM hR
  let j := S.toDomSeq.sc y.1
  let I := (Finset.univ : Finset (Fin (T.k + 1))).filter
    fun (i : Fin (T.k + 1)) => (i : ℕ) ≤ j + 1 ∧ j ≤ (i : ℕ) + 1
  let F (i : Fin (T.k + 1)) := Fintype.piFinset fun μ =>
    Finset.univ.filter fun m : ZMod (T.P i) =>
      |rep T.hℓ (WalkBridge.lift S y.1 μ - corner (T.s i) m)| < T.s i
  have hsub : holderCutoffCubes hM hR y ⊆ I.sigma F := by
    intro q hq
    have hyQ : y.1 ∈ ptsQt hM hR (q := q) := (Finset.mem_filter.mp hq).2
    obtain ⟨-, x, hx, x', hstep, hne⟩ := Finset.mem_filter.mp hyQ
    have hIn : (WalkBridge.toDomains S hM hR).InD q := by
      by_contra hn
      exact hne (by simp [hW, Domains.hpu, hn])
    have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
    have hL₁ : (1 : ℝ) ≤ S.L := by linarith
    have hη := eta_pos (k := S.k) S.Lpos
    have hS := sM_pos (S := S) q.1
    let Q := (S.L : ℝ) ^ (q.1 : ℕ)
    let M := (S.L : ℝ) ^ S.mM
    have hM₃ : (S.L : ℝ) ^ 3 ≤ M := pow_le_pow_right₀ hL₁ hM3
    have hs : T.s q.1 = M * Q * eta S.L S.k := by
      change sM S q.1 = _
      dsimp only [sM, sp, M, Q]
      push_cast
      ring
    obtain ⟨hlo, hhi⟩ := holderCutoffCube_scales hM hR hM3 y hq
    apply Finset.mem_sigma.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo, hhi⟩, ?_⟩
    apply Fintype.mem_piFinset.mpr
    intro μ
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have hφ : T.φ q (WalkBridge.lift S x') ≠ 0 := by
      intro hz
      apply hne
      show (WalkBridge.toDomains S hM hR).hpu q (WalkBridge.lift S x') = 0
      unfold Domains.hpu
      rw [ite_eq_left hIn]
      exact div_eq_zero_iff.mpr (Or.inl hz)
    have hxNat : Blocks.dinf x y.1 < S.L ^ j := by exact_mod_cast hx
    have hDist : (Blocks.dinf y.1 x' : ℝ) ≤ (S.L : ℝ) ^ j := by
      have ht := Blocks.dinf_triangle y.1 x x'
      rw [Blocks.dinf_comm y.1 x, Blocks.dinf_comm x x'] at ht
      exact_mod_cast (show Blocks.dinf y.1 x' ≤ S.L ^ j by omega)
    have hPow : (S.L : ℝ) ^ j ≤ (S.L : ℝ) * Q := by
      exact (pow_le_pow_right₀ hL₁ hhi).trans_eq (by dsimp only [Q]; rw [pow_succ, mul_comm])
    have hML : 3 * (S.L : ℝ) ≤ M := by
      have hh := mul_le_mul_of_nonneg_right hL (show 0 ≤ (S.L : ℝ) by positivity)
      have hs := mul_le_mul_of_nonneg_right hL₁ (sq_nonneg (S.L : ℝ))
      nlinarith only [hh, hs, hM₃]
    have hOne : dT T.hℓ (WalkBridge.lift S y.1) (WalkBridge.lift S x') ≤ T.s q.1 / 3 := by
      rw [dT_lift, hs]
      have hA := hDist.trans hPow
      have hB := mul_le_mul_of_nonneg_right hML (show 0 ≤ Q by dsimp only [Q]; positivity)
      refine (mul_le_mul_of_nonneg_right (show (Blocks.dinf y.1 x' : ℝ) ≤ M * Q / 3 by
        nlinarith only [hA, hB]) hη.le).trans_eq (by ring)
    have hClose := T.dT_lt_of_φ_ne hφ
    have ht := dT_triangle T.hℓ (WalkBridge.lift S y.1) (WalkBridge.lift S x') (cen (T.s q.1) q.2)
    have hcoord := le_dT T.hℓ (WalkBridge.lift S y.1) (cen (T.s q.1) q.2) μ
    change |rep T.hℓ (WalkBridge.lift S y.1 μ - cen (T.s q.1) q.2 μ)| < T.s q.1
    linarith only [ht, hcoord, hOne, hClose]
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_sigma]
  have hF (i : Fin (T.k + 1)) : (F i).card ≤ 16 := by
    dsimp only [F]
    rw [Fintype.card_piFinset]
    have : NeZero (T.P i) := ⟨by have := T.hP2 i; omega⟩
    calc
      _ ≤ ∏ _μ : Fin 4, 2 := Finset.prod_le_prod fun μ _ =>
        card_near_le T.hℓ (T.hP' i) (T.s_pos i) _
      _ = 16 := by simp
  have hI : I.card ≤ 3 := by
    have hc : I.card ≤ (Finset.Icc (j - 1) (j + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun i => (i : ℕ)) (fun i hi => ?_) (fun a _ b _ h => Fin.ext h)
      simp only [I, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
      simp only [Finset.coe_Icc, Set.mem_Icc]
      omega
    rw [Nat.card_Icc] at hc
    omega
  calc
    ∑ i ∈ I, (F i).card ≤ ∑ _i ∈ I, 16 := Finset.sum_le_sum fun i _ => hF i
    _ = I.card * 16 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 48 := by omega


end WalkLocal
end CoreLean

