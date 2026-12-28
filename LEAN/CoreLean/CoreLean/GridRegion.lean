module

public import CoreLean.UnitFormIndex
public import CoreLean.WilsonLoop.Lattice.GaugeTransform
public import CoreLean.BGA5
public import CoreLean.OldTerms
public import CoreLean.GridWalks
public import CoreLean.ParamLocO

@[expose] public section

/-! # The cubes of the walks near the region of the step

The first step of the proof of `lem:walk-locality`: a cube of `𝒟` of the walk sequence (the old sequence with the block
size `M_w`) with a site of `□̃⁰` within `a_n` of the region `𝒪 = Ω_{n+1}` has the index `n`. Its index is at most `n`,
since the old sequence has no domain of an index above `n`, and a cube of a smaller index has a point outside `Ω_n`,
which contradicts the separation `dist(Ω_nᶜ, Ω_{n+1}) > RMa_n` (`eq:separation`).
* `index_eq_of_near`, `level_eq_of_inD`. -/

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  RetainedUnit

/-- **A cube of the walk sequence whose `□̃⁰` has a site within `a_n` of `𝒪 = Ω_{n+1}` has the index `n`** (the
argument of `index_eq_of_enl0` for an arbitrary site). -/
theorem index_eq_of_near (S : SeqDom) {n : ℕ} (hn : n < S.k) (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))}
    (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) (hR4 : 4 ≤ S.R) (q : Cube (walkSeq S n mw hmw hC) hM hR)
    (hq : (toDomainsDirichlet _ hM hR hD).InD q) (z : Site (SequenceAverages.N0 S))
    (h0 : z ∈ enl (S := walkSeq S n mw hmw hC) q 0) {x' : Tor (ellT S.L S.mT)} (hx'O : x' ∈ S.Ω (n + 1))
    (hx'd : dist (S.ef z) x' ≤ sp S.L S.k n) : (q.1 : ℕ) = n := by
  set T := walkSeq S n mw hmw hC
  have hWC := isWalkCube_of_InD hM hR (inD_of_inDdir T hM hR hD hq)
  obtain ⟨G₀, -, hGc, -, hGn⟩ := hWC.cellb
  set j : ℕ := (q.1 : ℕ)
  have hjn : j ≤ n := index_le_of_InD S mw hmw hC hD q hq
  refine le_antisymm hjn ?_
  by_contra hlt
  push Not at hlt
  -- a point of the cell outside `Ω_n`
  obtain ⟨p, hpc, hpn⟩ := Set.not_subset.1 hGn
  have hpn' : p ∉ S.Ω n := by
    intro hp
    apply hpn
    show p ∈ (if j + 1 ≤ n then S.Ω (j + 1) else ∅)
    simp only [show j + 1 ≤ n by omega, ↓reduceIte]
    exact S.Ω_anti (by omega) hp
  have hpd : dist p (qT (ellT T.L T.mT) (cen ((WalkBridge.toScales T hM hR).s q.1) q.2)) ≤ sM T j :=
    Metric.mem_closedBall.1 (hGc hpc)
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  have hd : @dist (Tor (ellT S.L S.mT)) _ (S.ef z)
      (cubeC (S := T) hM hR (q := q)) ≤ (((0 : ℕ) : ℝ) + 1) * sM T j := h0
  -- the separation of the new sequence at the index `n`
  have hs := S.sep n (by omega) hn ⟨p, hpn'⟩ ⟨x', hx'O⟩
  have hsd := setDist_le (A := (S.Ω n)ᶜ) (B := S.Ω (n + 1)) hpn' hx'O
  have hpx : @dist (Tor (ellT S.L S.mT)) _ p x' ≤ sM T j + sM T j + sp S.L S.k n := by
    have e1 : @dist (Tor (ellT S.L S.mT)) _ p (cubeC (S := T) hM hR (q := q)) ≤ sM T j := hpd
    have e2 : @dist (Tor (ellT S.L S.mT)) _ (cubeC (S := T) hM hR (q := q)) (S.ef z) ≤
        sM T j :=
      (dist_comm _ _).trans_le (by simpa using hd)
    have a1 := dist_triangle (α := Tor (ellT S.L S.mT)) p (cubeC (S := T) hM hR (q := q)) x'
    have a2 := dist_triangle (α := Tor (ellT S.L S.mT)) (cubeC (S := T) hM hR (q := q))
      (S.ef z) x'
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

open GridMaps in
/-- **A cube of `𝒟` whose centre site lies in `𝒪 = Ω_{n+1}` has the index `n`** (the first step of the proof of
`lem:walk-locality`). -/
theorem level_eq_of_inD (S : SeqDom) {n : ℕ} (hn : n < S.k) (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) (hR4 : 4 ≤ S.R)
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))}
    (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) (q : Cube (walkSeq S n mw hmw hC) hM hR)
    (hq : (toDomainsDirichlet _ hM hR hD).InD q)
    (hci : S.ef (ciSite (T := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) q) ∈ S.Ω (n + 1)) : (q.1 : ℕ) = n :=
  index_eq_of_near S hn mw hmw hC hD hR4 q hq (ciSite (T := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) q)
    (ciSite_mem_enl q 0) hci (by rw [dist_self]; exact (Lattices.sp_pos (k := S.k) S.Lpos n).le)

end WalkFamilies
end CoreLean
