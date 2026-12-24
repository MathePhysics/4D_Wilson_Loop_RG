/-
The count of the cubes whose factors reach a point of `𝐁` (BALABAN_CORE.tex, the count `48` of the proof of
`thm:walks`): a block lies within `s/3` of each cube `□` of side `s` whose `ptsQ` contains its centre, at most two
corners of a grid of side `s` per coordinate lie within `s` of a point, and the cubes have three scales.

* `card_near_le`: at most two corners `s(m + ½)`, `m ∈ ℤ/P`, of a circle of length `Ps` lie within `s` of a point.
-/
module

public import CoreLean.WalkOps
public import CoreLean.SFPosBlock

@[expose] public section

open Set

noncomputable section

namespace CoreLean
namespace WalkLocal

open PartitionUnity

/-- **At most two corners of the grid lie within `s` of a point of the circle.** -/
lemma card_near_le {ℓ : ℝ} (hℓ : 0 < ℓ) {P : ℕ} [NeZero P] {s : ℝ} (hP : ℓ = P * s) (hs : 0 < s) (t : ℝ) :
    (Finset.univ.filter fun m : ZMod P => |rep hℓ (t - corner s m)| < s).card ≤ 2 := by
  classical
  set k : ℤ := ⌊t / s - 1 / 2⌋ with hk
  have hsub : (Finset.univ.filter fun m : ZMod P => |rep hℓ (t - corner s m)| < s) ⊆
      {((k : ℤ) : ZMod P), ((k + 1 : ℤ) : ZMod P)} := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    obtain ⟨n, hn⟩ := rep_eq_sub hℓ (t - corner s m)
    rw [hn, hP] at hm
    set r : ℤ := (m.val : ℤ) + n * P with hr
    have hrr : (r : ℝ) = (m.val : ℝ) + n * P := by rw [hr]; push_cast; ring
    have h1 : |t / s - 1 / 2 - r| < 1 := by
      have e : t / s - 1 / 2 - r = (t - corner s m - n * (P * s)) / s := by
        rw [hrr]; unfold corner; field_simp; ring
      rw [e, abs_div, abs_of_pos hs, div_lt_one hs]
      exact hm
    rw [abs_lt] at h1
    have hf1 := Int.floor_le (t / s - 1 / 2)
    have hf2 := Int.lt_floor_add_one (t / s - 1 / 2)
    rw [← hk] at hf1 hf2
    have hr1 : k ≤ r := by
      have : ((k : ℤ) : ℝ) - 1 < r := by linarith
      have h' : k - 1 < r := by exact_mod_cast this
      omega
    have hr2 : r ≤ k + 1 := by
      have : (r : ℝ) < ((k : ℤ) : ℝ) + 2 := by linarith
      have h' : r < k + 2 := by exact_mod_cast this
      omega
    have hm' : ((r : ℤ) : ZMod P) = m := by
      rw [hr]; push_cast
      rw [ZMod.natCast_self, mul_zero, add_zero, ZMod.natCast_zmod_val]
    rcases (show r = k ∨ r = k + 1 by omega) with h | h
    · rw [← hm', h]; simp
    · rw [← hm', h]; simp
  exact (Finset.card_le_card hsub).trans (Finset.card_le_two)

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds WalkBridge in
/-- **The count**: the centre of a block lies in `ptsQ` of at most `48` cubes (`m_M ≥ 3`). -/
theorem card_ptsB_le {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) (hM3 : 3 ≤ S.mM) (y : Bp S) :
    (Finset.univ.filter fun q => y ∈ ptsB hM hR q).card ≤ 48 := by
  classical
  set T := WalkBridge.toScales S hM hR
  set j0 := (S.toDomSeq).sc y.1
  have hyy : bc S.toDomSeq y.1 = y.1 := SFBounds.bc_of_detB S y.2
  set sc3 : Finset (Fin (T.k + 1)) := Finset.univ.filter fun i => (i : ℕ) ≤ j0 + 1 ∧ j0 ≤ i + 1 with hsc3
  have hsub : (Finset.univ.filter fun q => y ∈ ptsB hM hR q) ⊆ sc3.sigma fun i =>
      Fintype.piFinset fun μ => Finset.univ.filter fun m : ZMod (T.P i) =>
        |rep T.hℓ (lift S y.1 μ - corner (T.s i) m)| < T.s i := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hyQ := (mem_ptsB hM hR).1 hq
    have hInD := InD_of_ptsQ hM hR hyQ
    have hyQ' := hyQ
    unfold ptsQ at hyQ'
    simp only [Finset.mem_filter] at hyQ'
    obtain ⟨-, x0, hx0, x', hx'x0, hne⟩ := hyQ'
    have hsM := sM_pos (S := S) q.1
    have hnear := near_of_ptsQ hM hR hInD hM3 hyQ hyy
    have hsc := sc_le_of_near hM hR hInD (x := y.1) (hnear.trans (by linarith))
    have hge : (q.1 : ℕ) ≤ j0 + 1 := by
      rcases Nat.eq_zero_or_pos (q.1 : ℕ) with h0 | h0
      · omega
      · have hmem := near_mem_prev hR (isWalkCube_of_InD hM hR hInD) h0 (y := S.ef y.1) (hnear.trans (by linarith))
        have : (q.1 : ℕ) - 1 ≤ j0 := by
          show (q.1 : ℕ) - 1 ≤ Nat.findGreatest (fun j => y.1 ∈ (S.toDomSeq).Ω j) (S.toDomSeq).k
          exact Nat.le_findGreatest (by have hq1 : (q.1 : ℕ) < S.k + 1 := q.1.2; show _ ≤ S.k; omega) hmem
        omega
    rw [Finset.mem_sigma]
    refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hge, hsc⟩, ?_⟩
    rw [Fintype.mem_piFinset]
    intro μ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hφ : T.φ q (lift S x') ≠ 0 := by
      intro h; apply hne
      show (WalkBridge.toDomains S hM hR).hpu q (lift S x') = 0
      unfold Domains.hpu
      rw [if_pos hInD]
      exact div_eq_zero_iff.2 (Or.inl h)
    have h1 := T.dT_lt_of_φ_ne hφ
    have heta := eta_pos (k := S.k) S.Lpos
    have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
    have hs : T.s q.1 = ((S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ)) * eta S.L S.k := by
      show sM S q.1 = _; simp only [sM, sp]; push_cast; ring
    -- the distance from `y` to `x'`
    have hd1 := dinf_le_half S (mem_blk_bc S x0)
    rw [hx0] at hd1
    have hhalf : (2 * Blocks.half S.L j0 + 1 : ℝ) = (S.L : ℝ) ^ j0 := by
      show (2 * Blocks.half S.L ((S.toDomSeq).sc y.1) + 1 : ℝ) = _
      exact_mod_cast Blocks.two_half_add_one S.L_odd _
    have hdyx : (Blocks.dinf y.1 x' : ℝ) ≤ Blocks.half S.L j0 + 1 := by
      have t := Blocks.dinf_triangle y.1 x0 x'
      rw [Blocks.dinf_comm y.1 x0, Blocks.dinf_comm x0 x'] at t
      have e1 : (Blocks.dinf x0 y.1 : ℝ) ≤ Blocks.half S.L j0 := by
        have : Blocks.dinf x0 y.1 ≤ Blocks.half S.L ((S.toDomSeq).sc y.1) := hd1
        exact_mod_cast this
      have e2 : (Blocks.dinf x' x0 : ℝ) ≤ 1 := by exact_mod_cast hx'x0
      have e3 : (Blocks.dinf y.1 x' : ℝ) ≤ Blocks.dinf x0 y.1 + Blocks.dinf x' x0 := by exact_mod_cast t
      linarith
    have h2 : dT T.hℓ (lift S y.1) (lift S x') ≤ (Blocks.half S.L j0 + 1) * eta S.L S.k := by
      rw [dT_lift]; exact mul_le_mul_of_nonneg_right hdyx heta.le
    have hpow : (S.L : ℝ) ^ j0 ≤ (S.L : ℝ) * (S.L : ℝ) ^ (q.1 : ℕ) := by
      calc (S.L : ℝ) ^ j0 ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) := pow_le_pow_right₀ (by linarith) hsc
        _ = _ := by ring
    have hLM : (S.L : ℝ) ^ 3 ≤ (S.L : ℝ) ^ S.mM := pow_le_pow_right₀ (by linarith) hM3
    have hj1 : (1 : ℝ) ≤ (S.L : ℝ) ^ (q.1 : ℕ) := one_le_pow₀ (by linarith)
    have h3 : (Blocks.half S.L j0 + 1) * eta S.L S.k < T.s q.1 / 3 := by
      have ha : (Blocks.half S.L j0 : ℝ) + 1 ≤ ((S.L : ℝ) * (S.L : ℝ) ^ (q.1 : ℕ) + 1) / 2 := by linarith
      have h9 : 9 * (S.L : ℝ) ≤ (S.L : ℝ) ^ S.mM := by
        have h9' : (3 : ℝ) * 3 ≤ S.L * S.L := mul_le_mul hL hL (by norm_num) (by linarith)
        have : (S.L : ℝ) ^ 3 = S.L * (S.L * S.L) := by ring
        nlinarith [mul_le_mul_of_nonneg_left h9' (by linarith : (0 : ℝ) ≤ S.L)]
      have hLq : 3 ≤ (S.L : ℝ) * (S.L : ℝ) ^ (q.1 : ℕ) := by nlinarith
      have hb : ((S.L : ℝ) * (S.L : ℝ) ^ (q.1 : ℕ) + 1) / 2 < (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ) / 3 := by
        have := mul_le_mul_of_nonneg_right h9 (by positivity : (0 : ℝ) ≤ (S.L : ℝ) ^ (q.1 : ℕ))
        nlinarith
      rw [hs]
      calc (Blocks.half S.L j0 + 1) * eta S.L S.k ≤ ((S.L : ℝ) * (S.L : ℝ) ^ (q.1 : ℕ) + 1) / 2 * eta S.L S.k :=
            mul_le_mul_of_nonneg_right ha heta.le
        _ < (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ) / 3 * eta S.L S.k := mul_lt_mul_of_pos_right hb heta
        _ = _ := by ring
    have h4 := le_dT T.hℓ (lift S y.1) (cen (T.s q.1) q.2) μ
    have h5 := dT_triangle T.hℓ (lift S y.1) (lift S x') (cen (T.s q.1) q.2)
    show |rep T.hℓ (lift S y.1 μ - cen (T.s q.1) q.2 μ)| < T.s q.1
    linarith
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_sigma]
  have hfib : ∀ i ∈ sc3, (Fintype.piFinset fun μ => Finset.univ.filter fun m : ZMod (T.P i) =>
      |rep T.hℓ (lift S y.1 μ - corner (T.s i) m)| < T.s i).card ≤ 16 := by
    intro i _
    rw [Fintype.card_piFinset]
    have : NeZero (T.P i) := ⟨by have := T.hP2 i; omega⟩
    calc ∏ μ, _ ≤ ∏ _μ : Fin 4, 2 := Finset.prod_le_prod' fun μ _ =>
          card_near_le T.hℓ (T.hP' i) (T.s_pos i) _
      _ = 16 := by simp
  have hsc3c : sc3.card ≤ 3 := by
    have : sc3.card ≤ (Finset.Icc (j0 - 1) (j0 + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun i => (i : ℕ)) (fun i hi => ?_) (fun a _ b _ h => Fin.ext h)
      simp only [hsc3, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi
      simp only [Finset.coe_Icc, Set.mem_Icc]
      omega
    rw [Nat.card_Icc] at this
    omega
  calc ∑ i ∈ sc3, _ ≤ ∑ _i ∈ sc3, 16 := Finset.sum_le_sum hfib
    _ = sc3.card * 16 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 48 := by omega

/-! ### `hloc` and `hpart` of the instance -/

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds WalkBridge WalksG in
/-- **`hpart`**: `Σ_□ h_□² = 1` as operators. -/
theorem hpart_inst {N : ℕ} {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) :
    ∑ q, hC (N := N) (hW S hM hR q) * hC (hW S hM hR q) = 1 := by
  refine ContinuousLinearMap.ext fun f => funext fun x => ?_
  rw [ContinuousLinearMap.sum_apply, Finset.sum_apply, ContinuousLinearMap.one_apply]
  have e : ∀ q, ((hC (N := N) (n := SequenceAverages.N0 S) (hW S hM hR q) * hC (hW S hM hR q) :
      (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (Site (SequenceAverages.N0 S) →
        Matrix (Fin N) (Fin N) ℂ))) f x = (((hW S hM hR q x ^ 2 : ℝ)) : ℂ) • f x :=
    fun q => by
      show hmul (hW S hM hR q) (hmul (hW S hM hR q) f) x = _
      simp only [hmul, smul_smul]; push_cast; ring_nf
  simp only [e]
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, hW_sum S hM hR x, Complex.ofReal_one, one_smul]

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds WalkBridge WalksG in
/-- **`hloc`** for a cube of `𝒟`, from `hloc_cube` with `r = 0`, given the invertibility of the local kernel. -/
theorem hloc_inst {N : ℕ} [NeZero N] {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ}
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM) (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx)
    (hK : ∀ hq : (WalkBridge.toDomains S hM hR).InD q,
      IsUnit (CompressedInverse.ckern (piD (cubeDir hM hR hme heM (r := 0) hq))
        (DeltaS (cubeDS hM hR hme heM (r := 0) hq) U (cubeW hM hR hme heM (r := 0) hq U)))) :
    hC (hW S hM hR q) * DeltaC S U * GC hM hR hme heM U q * hC (hW S hM hR q) =
      hC (hW S hM hR q) * hC (hW S hM hR q) := by
  classical
  by_cases hq : (WalkBridge.toDomains S hM hR).InD q
  · refine ContinuousLinearMap.ext fun f => funext fun x => ?_
    show hmul (hW S hM hR q) (DeltaS S.toDomSeq U (Wf S U) (GC hM hR hme heM U q (hmul (hW S hM hR q) f))) x =
      hmul (hW S hM hR q) (hmul (hW S hM hR q) f) x
    rw [GC_apply hM hR hme heM U hq]
    exact hloc_cube hM hR hme heM hq (by norm_num) U (hK hq) f x
  · have h0 : hW S hM hR q = 0 := by
      funext x; simp only [hW, Domains.hpu, if_neg hq]; rfl
    refine ContinuousLinearMap.ext fun f => funext fun x => ?_
    show hmul (hW S hM hR q) _ x = hmul (hW S hM hR q) (hmul (hW S hM hR q) f) x
    simp [hmul, h0]

end WalkLocal
end CoreLean

end
