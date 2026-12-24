module

public import CoreLean.UnitFormIndex

@[expose] public section

/-! # The index of a cube whose enlargement meets the bonds of `𝖻(𝒪)`

`lem:remainder-local`(ii): the rows read by the cube terms lie in `□̃⁴` of the cubes `□` with `□̃⁹ ⊆ Y(σ)`, and the maps
of the unit lattice at their bonds need the smallness of `𝔔(□, 0)` at the scale `n`. As `index_eq_of_enl0` for `□̃⁰`:
a cube of the walk sequence whose `□̃^r` contains the first end of a bond of `𝖻(𝒪)` has the index `n`, when the
separation of the new sequence is `R ≥ r + 3` (`index_eq_of_enl`).
* `index_eq_of_enl`. -/

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge

/-- **A cube whose `□̃^r` contains the first end of a bond of `𝖻(𝒪)` has the index `n`**, if `r + 3 ≤ R`. -/
theorem index_eq_of_enl (S : SeqDom) {n : ℕ} (hn : n < S.k) (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))}
    (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) (r : ℕ) (hRr : r + 3 ≤ S.R) (q : Cube (walkSeq S n mw hmw hC) hM hR)
    (hq : (toDomainsDirichlet _ hM hR hD).InD q) (c : LBond (oldSeq S n)) (hc : FromBO S n c)
    (h0 : LayerBump.initialFine (oldSeq S n) c ∈ enl (S := walkSeq S n mw hmw hC) q r) : (q.1 : ℕ) = n := by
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
      (cubeC (S := T) hM hR (q := q)) ≤ (((r : ℕ) : ℝ) + 1) * sM T j := h0
  -- the separation of the new sequence at the index `n`
  have hs := S.sep n (by omega) hn ⟨p, hpn'⟩ ⟨x', hx'O⟩
  have hsd := setDist_le (A := (S.Ω n)ᶜ) (B := S.Ω (n + 1)) hpn' hx'O
  have hpx : @dist (Tor (ellT S.L S.mT)) _ p x' ≤ sM T j + ((r : ℝ) + 1) * sM T j + sp S.L S.k n := by
    rw [hef] at hd
    have e1 : @dist (Tor (ellT S.L S.mT)) _ p (cubeC (S := T) hM hR (q := q)) ≤ sM T j := hpd
    have e2 : @dist (Tor (ellT S.L S.mT)) _ (cubeC (S := T) hM hR (q := q)) (levelPoint S n hc.choose.2) ≤
        ((r : ℝ) + 1) * sM T j :=
      (dist_comm _ _).trans_le hd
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
  have hR4' : (r : ℝ) + 3 ≤ S.R := by exact_mod_cast hRr
  have hsep' : ((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n =
      (S.R : ℝ) * (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n) := by push_cast; ring
  rw [hsep'] at hs
  have hMa : 0 < ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n := by positivity
  have h3 := mul_le_mul_of_nonneg_right hR4' hMa.le
  have h1 : sp S.L S.k n ≤ ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n := by
    simpa using mul_le_mul_of_nonneg_right hM1 hspn.le
  have hr0 : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
  have h4 := mul_le_mul_of_nonneg_left hsMj hr0
  have e : ((r : ℝ) + 3) * (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n) =
      ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n + ((r : ℝ) + 1) * (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n) +
        ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n := by ring
  linarith only [hs, hsd, hpx, hsMj, h1, h3, h4, e]


end WalkFamilies
end CoreLean
