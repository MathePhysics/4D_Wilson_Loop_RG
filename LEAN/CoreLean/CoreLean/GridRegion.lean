module

public import CoreLean.UnitFormIndex
public import CoreLean.GridWalks
public import CoreLean.ParamLocR

@[expose] public section

/-! # The cubes of the walks near the region of the step

The first step of the proof of `lem:walk-locality`, the converse half: a cube of the grid of the walk sequence (the old
sequence with the block size `M_w`) at the level `n` whose centre lies within `ρM_wa_n` of a point of
`𝒪 = Ω_{n+1}`, with `(1 + ρ)M_w ≤ RM`, belongs to `𝒟`: its corner cell lies within `(1 + ρ)M_wa_n` of `Ω_{n+1}`, hence
in `Ω_n` by the separation `dist(Ω_nᶜ, Ω_{n+1}) > RMa_n` (`eq:separation`), it is not in `Ω_{n+1}` of the old sequence,
which has no domain of an index above `n`, and the Dirichlet domain is the torus.
* `inD_of_near`, `index_eq_of_near`, `inD_cubeMap`. -/

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  RetainedUnit

/-- **A cube of level `n` near the region of the step belongs to `𝒟`** (see the module documentation). -/
theorem inD_of_near (S : SeqDom) {n : ℕ} (hn : n < S.k) (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR Set.univ) (q : Cube (walkSeq S n mw hmw hC) hM hR)
    (hlev : (q.1 : ℕ) = n) {ρ : ℝ} {x' : Tor (ellT S.L S.mT)} (hx' : x' ∈ S.Ω (n + 1))
    (hd : dist (cubeC (S := walkSeq S n mw hmw hC) hM hR (q := q)) x' ≤ ρ * sM (walkSeq S n mw hmw hC) n)
    (hρ : (1 + ρ) * ((S.L ^ mw : ℕ) : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) :
    (toDomainsDirichlet _ hM hR hD).InD q := by
  set T := walkSeq S n mw hmw hC
  obtain ⟨-, hcell, hiff⟩ := walk_gridCell hM hR q (fun _ => false)
  set g := gc (WalkBridge.toScales T hM hR) q.1 q.2 (fun _ => false) with hg
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  refine ⟨fun _ => false, fun y hy => ?_, fun hsub => ?_, fun _ y _ => ?_⟩
  · -- the corner cell lies in `Ω_n`
    have hyc : qT (ellT T.L T.mT) y ∈ cell (sM T q.1) (qT (ellT T.L T.mT) g) := (hiff y).2 hy
    have hyb := Metric.mem_closedBall.1 (hcell hyc)
    show qT (ellT T.L T.mT) y ∈ T.Ω q.1
    rw [hlev]
    show qT (ellT T.L T.mT) y ∈ (oldSeq S n).Ω n
    rw [oldSeq_Ω_le S le_rfl]
    by_contra hyn
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; rw [S.Ω_zero] at hyn; exact hyn trivial
    have hs := S.sep n hpos hn ⟨_, hyn⟩ ⟨x', hx'⟩
    have hsd := setDist_le (A := (S.Ω n)ᶜ) (B := S.Ω (n + 1)) hyn hx'
    have hyb' : @dist (Tor (ellT S.L S.mT)) _ (qT (ellT T.L T.mT) y) (cubeC (S := T) hM hR (q := q)) ≤ sM T n := by
      rw [← hlev]; exact hyb
    have hsMn : sM T n = ((S.L ^ mw : ℕ) : ℝ) * sp S.L S.k n := rfl
    have hdist : @dist (Tor (ellT S.L S.mT)) _ (qT (ellT T.L T.mT) y) x' ≤
        ((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n := by
      have h1 := dist_triangle (α := Tor (ellT S.L S.mT)) (qT (ellT T.L T.mT) y) (cubeC (S := T) hM hR (q := q)) x'
      have h2 := mul_le_mul_of_nonneg_right hρ hspn.le
      have hd' : @dist (Tor (ellT S.L S.mT)) _ (cubeC (S := T) hM hR (q := q)) x' ≤ ρ * sM T n := hd
      have e : sM T n + ρ * sM T n = (1 + ρ) * ((S.L ^ mw : ℕ) : ℝ) * sp S.L S.k n := by rw [hsMn]; ring
      linarith
    linarith
  · -- the corner cell is not in `Ω_{n+1}` of the old sequence, which is empty
    have hgm : g ∈ gcube (WalkBridge.toScales T hM hR) q.1 g := mem_gcube_self _ _ _
    have := hsub hgm
    show False
    have e : T.Ω ((q.1 : ℕ) + 1) = ∅ := by
      show (oldSeq S n).Ω ((q.1 : ℕ) + 1) = ∅
      rw [oldSeq_Ω_gt S (by omega)]
    change qT (ellT T.L T.mT) g ∈ T.Ω ((q.1 : ℕ) + 1) at this
    rw [e] at this
    exact this
  · -- the Dirichlet domain is the torus
    trivial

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
/-- **The cubes of `𝒟` in `X` and their images** (the first step of the proof of `lem:walk-locality`): for a grid map
`τ` of a set `X` of sites in `𝒪` with `τ(X) ⊂ 𝒪'`, a cube `□ ∈ 𝒟` with `□̃⁰ ⊂ X` has the index `n`, and its image
cube belongs to `𝒟'`. -/
theorem inD_cubeMap (S S' : SeqDom) {n : ℕ} (hn : n < S.k) (hn' : n < S'.k) (hk : S'.k = S.k) (hL : S'.L = S.L)
    (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hmw' : mw ≤ (oldSeq S' n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    (hC' : RetainedBaseCells (oldSeq S' n) mw) (hR4 : 4 ≤ S.R) (hR4' : 4 ≤ S'.R)
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {hM' : 12 ≤ (walkSeq S' n mw hmw' hC').L ^ (walkSeq S' n mw hmw' hC').mM}
    {hR' : 12 * (walkSeq S' n mw hmw' hC').L ≤ (walkSeq S' n mw hmw' hC').R}
    (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR Set.univ)
    (hD' : GridDirichlet (walkSeq S' n mw hmw' hC') hM' hR' Set.univ)
    {X : Set (Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)))}
    (τ : GridMap (walkSeq S n mw hmw hC) (walkSeq S' n mw hmw' hC') n X)
    (hO : ∀ x ∈ X, S.ef x ∈ S.Ω (n + 1)) (hO' : ∀ x ∈ X, S'.ef (τ.map x) ∈ S'.Ω (n + 1))
    (q : Cube (walkSeq S n mw hmw hC) hM hR) (hq : (toDomainsDirichlet _ hM hR hD).InD q) (hX : enl q 0 ⊆ X) :
    (q.1 : ℕ) = n ∧ (toDomainsDirichlet _ hM' hR' hD').InD (τ.cubeMap (hM' := hM') (hR' := hR') hk q) := by
  have hci : ciSite (T := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) q ∈ X := hX (ciSite_mem_enl q 0)
  have hlev : (q.1 : ℕ) = n :=
    index_eq_of_near S hn mw hmw hC hD hR4 q hq (ciSite (T := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) q)
      (ciSite_mem_enl q 0) (hO _ hci) (by rw [dist_self]; exact (Lattices.sp_pos (k := S.k) S.Lpos n).le)
  refine ⟨hlev, ?_⟩
  have href : refSite (N := SequenceAverages.N0 (walkSeq S n mw hmw hC)) S.L mw q.1 q.2 ∈ X :=
    hX (refSite_mem_enl q 0)
  have hcc := τ.ciSite_cubeMap (hM' := hM') (hR' := hR') hk hL rfl q (by omega) href hci
  have hq' := ciSite_mem_enl (τ.cubeMap (hM' := hM') (hR' := hR') hk q) 0
  rw [hcc] at hq'
  have hlev' : ((τ.cubeMap (hM' := hM') (hR' := hR') hk q).1 : ℕ) = n := hlev
  have hd0 : @dist (Tor (ellT S'.L S'.mT)) _ (S'.ef (show Site (SequenceAverages.N0 S') from
        τ.map (ciSite (T := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) q)))
      (cubeC (S := walkSeq S' n mw hmw' hC') hM' hR' (q := τ.cubeMap (hM' := hM') (hR' := hR') hk q)) ≤
      (((0 : ℕ) : ℝ) + 1) * sM (walkSeq S' n mw hmw' hC') (τ.cubeMap (hM' := hM') (hR' := hR') hk q).1 := hq'
  have hd : @dist (Tor (ellT S'.L S'.mT)) _
      (cubeC (S := walkSeq S' n mw hmw' hC') hM' hR' (q := τ.cubeMap (hM' := hM') (hR' := hR') hk q))
      (S'.ef (show Site (SequenceAverages.N0 S') from
        τ.map (ciSite (T := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) q))) ≤
      1 * sM (walkSeq S' n mw hmw' hC') n := by
    have e : sM (walkSeq S' n mw hmw' hC') ((τ.cubeMap (hM' := hM') (hR' := hR') hk q).1 : ℕ) =
        sM (walkSeq S' n mw hmw' hC') n := congrArg _ hlev'
    refine (dist_comm _ _).le.trans (hd0.trans (le_of_eq ?_))
    rw [e]; push_cast; ring
  refine inD_of_near S' hn' mw hmw' hC' hD' _ hlev' (ρ := 1) (hO' _ hci) hd ?_
  have hmM : mw ≤ S'.mM := hmw'
  have h1 : (S'.L ^ mw : ℕ) ≤ S'.L ^ S'.mM := Nat.pow_le_pow_right S'.Lpos hmM
  have h2 : 2 * (S'.L ^ mw : ℕ) ≤ S'.R * S'.L ^ S'.mM := by
    have := Nat.mul_le_mul_right (S'.L ^ S'.mM) hR4'
    omega
  have h3 : ((2 * S'.L ^ mw : ℕ) : ℝ) ≤ ((S'.R * S'.L ^ S'.mM : ℕ) : ℝ) := by exact_mod_cast h2
  push_cast at h3 ⊢
  linarith

end WalkFamilies
end CoreLean
