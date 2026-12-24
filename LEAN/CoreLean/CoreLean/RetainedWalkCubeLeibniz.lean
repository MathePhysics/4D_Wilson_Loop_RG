module

public import CoreLean.RetainedWalkCube

@[expose] public section

/-! The signed product identities on the physical walk cube. -/

namespace CoreLean.WalkLocal

open Lattices Transports WalkCommutators
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Bnd" => Bond (SequenceAverages.N0 S)

/-- Both product identities share one shift, with a one-bond estimate
in the operator and Hilbert–Schmidt norms. -/
theorem retained_walk_cube_leibniz
    {U V : Config N (SequenceAverages.N0 S)} {j : ℕ} {c : Tor (ellT S.L S.mT)}
    {c_sf : ℝ} (hPath : RetainedWalkCubePathBounds U V j c c_sf) :
    RetainedWalkCubeLeibniz U j c := by
  intro b i x φ w
  let D : WalkCommutators.Shift N Fine := ⟨walkCubeShift (S := S) b i, fun x => U.val ⟨x, i, b⟩⟩
  let φC : Fine → ℂ := fun x => φ x
  let a := (SequenceAverages.a0 S : ℂ)
  have hD (f : Form0 N (SequenceAverages.N0 S)) :
      D.D a f = signedDiff b a U i f := by
    cases b <;> rfl
  have hdφ : WalkCommutators.dF a D.σ φC x = walkCubeCutoffDifference b i φ x := rfl
  have hmul : mulF φC w = hmulL φ w := rfl
  refine ⟨?_, ?_, ?_⟩
  · have h := congrFun (leibniz_first a D φC w) x
    rw [hmul, hD, hD] at h
    exact h
  · have h := congrFun (leibniz_second a D φC w) x
    rw [hmul, hD, hD] at h
    change signedDiff b a U i (hmulL φ w) x =
      (φ x : ℂ) • signedDiff b a U i w x + WalkCommutators.dF a D.σ φC x • D.T w x at h
    rw [hdφ] at h
    exact eq_sub_of_add_eq h.symm
  · intro hx
    let e : Bnd := ⟨x, i, b⟩
    have hdist : Blocks.dinf e.plus x ≤ 1 := by
      cases b
      · exact dinf_sub_unit x i
      · exact dinf_add_unit x i
    have hη : eta S.L S.k ≤ sM S j := by
      have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
      have hM : (1 : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by
        exact_mod_cast Nat.one_le_pow S.mM S.L S.Lpos
      have hsp : eta S.L S.k ≤ sp S.L S.k j :=
        le_mul_of_one_le_left (eta_pos S.Lpos).le (one_le_pow₀ hL)
      exact hsp.trans (le_mul_of_one_le_left (Lattices.sp_pos S.Lpos j).le hM)
    have he : dist (S.ef e.plus) (S.ef x) ≤ eta S.L S.k := by
      rw [dist_eq_norm, norm_emb_sub S.Lpos (SequenceAverages.N0_eq S)]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hdist : (Blocks.dinf e.plus x : ℝ) ≤ 1)
        (eta_pos S.Lpos).le).trans_eq (one_mul _)
    have hplus : e.plus ∈ tcube S j c 5 := by
      change dist (S.ef x) c ≤ (((1 : ℕ) : ℝ) + 1) * sM S j at hx
      rw [Nat.cast_one] at hx
      change dist (S.ef e.plus) c ≤ (((5 : ℕ) : ℝ) + 1) * sM S j
      rw [Nat.cast_ofNat]
      linarith only [dist_triangle (S.ef e.plus) (S.ef x) c, hx, he, hη, sM_pos (S := S) j]
    have hEnds : ∀ d ∈ [e], d.site ∈ tcube S j c 5 ∧ d.plus ∈ tcube S j c 5 := by
      intro d hd
      have hde : d = e := List.mem_singleton.mp hd
      subst d
      exact ⟨tcube_mono S j c (by decide : 1 ≤ 5) hx, hplus⟩
    have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    have hLen : ([e].length : ℝ) ≤ S.L * (S.L : ℝ)^j := by
      simpa using (one_le_mul_of_one_le_of_one_le hL (one_le_pow₀ hL) :
        (1 : ℝ) ≤ S.L * (S.L : ℝ)^j)
    have h := (hPath x [e] (by exact ⟨rfl, trivial⟩) hEnds (w (walkCubeShift b i x))).2.2.1 hLen
    simpa only [Config.hol, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      walkCubeShiftTransport, e] using h

end

end CoreLean.WalkLocal
