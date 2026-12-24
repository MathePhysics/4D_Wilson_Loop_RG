module

public import CoreLean.UnitFormLocal

@[expose] public section

/-! # The indices of the cubes of the walk sequence

The remark before `lem:unit-form-walks` (BALABAN_CORE.tex): the old sequence of the step has no domains of an index
`> n`, so every cube of the walk sequence has the index at most `n` (`index_le_of_InD`); and a cube whose `□̃⁰` contains
the first end of a bond of `𝖻(𝒪)` has the index `n` (`index_eq_of_enl0`): otherwise its grid cell has a point outside
`Ω_n` within `M_wa_j ≤ Ma_n` of its centre, and the first end is within `M_wa_j` of the centre and within `a_n` of a
point of `𝒪 = Ω_{n+1}`, against the separation `setDist(Ω_nᶜ, Ω_{n+1}) > RMa_n` of the new sequence (`R ≥ 4`). -/

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge

/-- **Every cube of the walk sequence has the index at most `n`.** -/
theorem index_le_of_InD (S : SeqDom) {n : ℕ} (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))}
    (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) (q : Cube (walkSeq S n mw hmw hC) hM hR)
    (hq : (toDomainsDirichlet _ hM hR hD).InD q) : (q.1 : ℕ) ≤ n := by
  set T := walkSeq S n mw hmw hC
  have hWC := isWalkCube_of_InD hM hR (inD_of_inDdir T hM hR hD hq)
  obtain ⟨G₀, -, -, hGΩ, hGn⟩ := hWC.cellb
  by_contra hj
  apply hGn
  have h0 : T.Ω (q.1 : ℕ) = ∅ := by
    show (if (q.1 : ℕ) ≤ n then S.Ω (q.1 : ℕ) else ∅) = ∅
    rw [if_neg hj]
  rw [h0] at hGΩ
  exact hGΩ.trans (Set.empty_subset _)

/-- **A cube whose `□̃⁰` contains the first end of a bond of `𝖻(𝒪)` has the index `n`.** -/
theorem index_eq_of_enl0 (S : SeqDom) {n : ℕ} (hn : n < S.k) (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))}
    (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) (hR4 : 4 ≤ S.R) (q : Cube (walkSeq S n mw hmw hC) hM hR)
    (hq : (toDomainsDirichlet _ hM hR hD).InD q) (c : LBond (oldSeq S n)) (hc : FromBO S n c)
    (h0 : LayerBump.initialFine (oldSeq S n) c ∈ enl (S := walkSeq S n mw hmw hC) q 0) : (q.1 : ℕ) = n := by
  set T := walkSeq S n mw hmw hC
  have hWC := isWalkCube_of_InD hM hR (inD_of_inDdir T hM hR hD hq)
  obtain ⟨G₀, -, hGc, -, hGn⟩ := hWC.cellb
  set j : ℕ := (q.1 : ℕ)
  have hjn : j ≤ n := index_le_of_InD S mw hmw hC hD q hq
  refine le_antisymm hjn ?_
  by_contra hlt
  push_neg at hlt
  -- a point of the cell outside `Ω_n`
  obtain ⟨p, hpc, hpn⟩ := Set.not_subset.1 hGn
  have hpn' : p ∉ S.Ω n := by
    intro hp
    apply hpn
    show p ∈ (if j + 1 ≤ n then S.Ω (j + 1) else ∅)
    rw [if_pos (by omega)]
    exact S.Ω_anti (by omega) hp
  have hpd : dist p (qT (ellT T.L T.mT) (cen ((WalkBridge.toScales T hM hR).s q.1) q.2)) ≤ sM T j :=
    Metric.mem_closedBall.1 (hGc hpc)
  -- the first end is within `a_n` of a point of `𝒪`
  have hbO := hc.choose_spec.1
  have hef : S.ef (LayerBump.initialFine (oldSeq S n) c) = levelPoint S n hc.choose.2 := by
    have h := LayerBump.ef_initialFine (oldSeq S n) c
    rw [← hc.choose_spec.2] at h
    exact h
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  obtain ⟨x', hx'O, hx'd⟩ : ∃ x' ∈ S.Ω (n + 1), dist (levelPoint S n hc.choose.2) x' ≤ sp S.L S.k n := by
    rcases hbO with h1 | h1
    · exact ⟨_, h1, by rw [dist_self]; exact hspn.le⟩
    · refine ⟨_, h1, ?_⟩
      rw [dist_levelPoint S hn.le, Blocks.dinf_comm]
      have := dinf_add_unit hc.choose.2 hc.choose.1
      have h1' : (Blocks.dinf (hc.choose.2 + unit _ hc.choose.1) hc.choose.2 : ℝ) ≤ 1 := by exact_mod_cast this
      nlinarith
  have hd : @dist (Tor (ellT S.L S.mT)) _ (S.ef (LayerBump.initialFine (oldSeq S n) c))
      (cubeC (S := T) hM hR (q := q)) ≤ (((0 : ℕ) : ℝ) + 1) * sM T j := h0
  -- the separation of the new sequence at the index `n`
  have hs := S.sep n (by omega) hn ⟨p, hpn'⟩ ⟨x', hx'O⟩
  have hsd := setDist_le (A := (S.Ω n)ᶜ) (B := S.Ω (n + 1)) hpn' hx'O
  have hpx : @dist (Tor (ellT S.L S.mT)) _ p x' ≤ sM T j + sM T j + sp S.L S.k n := by
    rw [hef] at hd
    have e1 : @dist (Tor (ellT S.L S.mT)) _ p (cubeC (S := T) hM hR (q := q)) ≤ sM T j := hpd
    have e2 : @dist (Tor (ellT S.L S.mT)) _ (cubeC (S := T) hM hR (q := q)) (levelPoint S n hc.choose.2) ≤
        sM T j :=
      (dist_comm _ _).trans_le (by simpa using hd)
    have a1 := dist_triangle (α := Tor (ellT S.L S.mT)) p (cubeC (S := T) hM hR (q := q)) x'
    have a2 := dist_triangle (α := Tor (ellT S.L S.mT)) (cubeC (S := T) hM hR (q := q))
      (levelPoint S n hc.choose.2) x'
    linarith
  -- `M_wa_j ≤ Ma_n`
  have hsMj : sM T j ≤ ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n := by
    have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    unfold sM
    refine mul_le_mul ?_ ?_ (Lattices.sp_pos (k := S.k) S.Lpos _).le (Nat.cast_nonneg _)
    · exact_mod_cast Nat.pow_le_pow_right S.Lpos hmw
    · unfold sp
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 hjn) (by unfold eta; positivity)
  have hM1 : (1 : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ S.Lpos
  have hR4' : (4 : ℝ) ≤ S.R := by exact_mod_cast hR4
  have hsep' : ((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n =
      (S.R : ℝ) * (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n) := by push_cast; ring
  rw [hsep'] at hs
  have hMa : 0 < ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n := by positivity
  have h3 := mul_le_mul_of_nonneg_right hR4' hMa.le
  have h1 : sp S.L S.k n ≤ ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n := by
    simpa using mul_le_mul_of_nonneg_right hM1 hspn.le
  linarith

end WalkFamilies
end CoreLean

end
