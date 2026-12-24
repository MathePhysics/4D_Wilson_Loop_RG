module

public import CoreLean.WalkScalarWalks
public import CoreLean.KindsBlockNorm0

@[expose] public section

/-! # The reversed walks of `G'^T` and the source norms in the walk bounds

BALABAN_CORE.tex, l. 9826. The reversed walk `(□_n, …, □₁, □₀)` of a sequence of adjacent cubes is again a sequence of
adjacent cubes (`adj_symm`, `rev_chain`), so it is the walk `scalarWalk` from `□_n` (`scalarWalkRev_cubes`) and its walk
distance bounds the chains through its cubes from below (`rev_isLow`, `rev_isLow_nil`); its first cube is `□_n` and its
last `□₀` (`rev_first`, `rev_first_nil`, `rev_last`). The points of `𝐁` of a cube lie in `□̃⁴` (`ptsB_mem_enl4`), and
the block maximum `[k]_z` is the source norm of `k` at `z` (`nrmB_le_sourceKind`), so a sum over the points of the
last cube is a sum of the kind of (W1) (`sum_ptsB_le_enl`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldBlocks

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The adjacency of the cubes is symmetric. -/
lemma adj_symm {a b : Cube S hM hR} (h : scalarDirichletAdjacent hM hR hD a b) :
    scalarDirichletAdjacent hM hR hD b a := by
  obtain ⟨ha, hb, z, h1, h2⟩ := h
  exact ⟨hb, ha, z, h2, h1⟩

/-- The reversed sequence of a chain of adjacent cubes is a chain of adjacent cubes. -/
lemma rev_chain {q qn : Cube S hM hR} {l m : List (Cube S hM hR)}
    (hc : List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: l)) (hl : l.reverse = qn :: m) :
    List.IsChain (scalarDirichletAdjacent hM hR hD) (qn :: (m ++ [q])) := by
  have h1 : List.IsChain (flip (scalarDirichletAdjacent hM hR hD)) (q :: l) := hc.imp fun _ _ h => adj_symm h
  have h2 : List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: l).reverse := List.isChain_reverse.2 h1
  rw [List.reverse_cons, hl] at h2
  simpa using h2

/-- The first cube of the reversed sequence is in the domain. -/
lemma rev_inD {q qn : Cube S hM hR} {l m : List (Cube S hM hR)}
    (hc : List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: l)) (hl : l.reverse = qn :: m) :
    (toDomainsDirichlet S hM hR hD).InD qn := by
  have h := rev_chain hc hl
  rcases hm : m ++ [q] with _ | ⟨a, t⟩
  · simp at hm
  · rw [hm] at h
    exact (List.isChain_cons_cons.1 h).1.1

/-- **The reversed walk is the walk of the reversed sequence.** -/
lemma scalarWalkRev_cubes (hwide : WideDom S (S.ef ⁻¹' ΩD)) {q qn : Cube S hM hR} {l m : List (Cube S hM hR)}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (hc : List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: l))
    (hl : l.reverse = qn :: m) :
    (scalarWalkRev hD RW hwide q l hq hc).cubes =
      (scalarWalk hD RW hwide qn (m ++ [q]) (rev_inD hc hl) (rev_chain hc hl)).cubes := by
  change ((q :: l).map fun c => (c, 0)).reverse = (qn :: (m ++ [q])).map fun c => (c, 0)
  rw [← List.map_reverse, List.reverse_cons, hl]
  simp

/-- **The walk distance of the reversed walk bounds the chains through its cubes from below.** -/
lemma rev_isLow (hwide : WideDom S (S.ef ⁻¹' ΩD)) (hM3 : 3 ≤ S.mM) {q qn : Cube S hM hR}
    {l m : List (Cube S hM hR)} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hc : List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: l)) (hl : l.reverse = qn :: m) (y z : Bp S)
    (hy : y.1 ∈ enl qn 9) :
    WalksG.IsLow (ptsB hM hR) (fun x p : Bp S => S.dF x.1 p.1) (m ++ [q]) y z
      ((scalarWalkRev hD RW hwide q l hq hc).dist y.1 z.1) := by
  rw [RWalk.dist_congr (scalarWalkRev_cubes hwide hq hc hl)]
  exact scalarWalk_isLow hwide hM3 (m ++ [q]) qn (rev_inD hc hl) (rev_chain hc hl) y z hy

/-- **The walk distance of a reversed walk of length `0`** is at most the distance. -/
lemma rev_isLow_nil (hwide : WideDom S (S.ef ⁻¹' ΩD)) (hM3 : 3 ≤ S.mM) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (hc : List.IsChain (scalarDirichletAdjacent hM hR hD) [q])
    (y z : Bp S) (hy : y.1 ∈ enl q 9) :
    (scalarWalkRev hD RW hwide q [] hq hc).dist y.1 z.1 ≤ S.dF y.1 z.1 := by
  have hcub : (scalarWalkRev hD RW hwide q [] hq hc).cubes = (scalarWalk hD RW hwide q [] hq hc).cubes := rfl
  rw [RWalk.dist_congr hcub]
  exact scalarWalk_isLow hwide hM3 [] q hq hc y z hy

lemma rev_first (hwide : WideDom S (S.ef ⁻¹' ΩD)) {q qn : Cube S hM hR} {l m : List (Cube S hM hR)}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (hc : List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: l))
    (hl : l.reverse = qn :: m) : (scalarWalkRev hD RW hwide q l hq hc).first = (qn, 0) := by
  unfold RWalk.first
  simp only [scalarWalkRev_cubes hwide hq hc hl]
  rfl

lemma rev_first_nil (hwide : WideDom S (S.ef ⁻¹' ΩD)) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (hc : List.IsChain (scalarDirichletAdjacent hM hR hD) [q]) :
    (scalarWalkRev hD RW hwide q [] hq hc).first = (q, 0) := rfl

lemma rev_last (hwide : WideDom S (S.ef ⁻¹' ΩD)) {q : Cube S hM hR} {l : List (Cube S hM hR)}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (hc : List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: l)) :
    (scalarWalkRev hD RW hwide q l hq hc).last = (q, 0) := by
  have key : ∀ h : ((q :: l).map fun c => (c, 0)).reverse ≠ [],
      (((q :: l).map fun c => (c, 0)).reverse).getLast h = (q, 0) := fun h => by
    rw [List.getLast_reverse]
    rfl
  exact key _

/-- **The points of `𝐁` of a cube lie in `□̃⁴`.** -/
lemma ptsB_mem_enl4 (hM3 : 3 ≤ S.mM) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {z : Bp S}
    (hz : z ∈ ptsB hM hR q) : z.1 ∈ enl q 4 := by
  classical
  have hzQ := (mem_ptsB hM hR).1 hz
  obtain ⟨-, x, hx, x', hx'x, hh⟩ := Finset.mem_filter.1 hzQ
  have hq' := inD_of_inDdir S hM hR hD hq
  have hxz : (Blocks.dinf x z.1 : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc z.1 := by
    have hm := mem_blk_bc S x
    rw [hx] at hm
    have h1 := dinf_le_half_j S hm
    have h2 := PartitionUnity.half_le_pow S ((S.toDomSeq).sc z.1)
    exact_mod_cast h1.trans h2
  have hd := near_of_close hM hR hq' hM3 hxz hx'x hh (p := z.1) (by
    rw [SFBounds.dinf_self'' S]; push_cast; positivity)
  have := sM_pos (S := S) q.1
  show dist (S.ef z.1) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1
  push_cast; linarith

/-- **The block maximum is the source norm.** -/
lemma nrmB_le_sourceKind (U : Config N (SequenceAverages.N0 S)) (k : Site (SequenceAverages.N0 S) → Mat)
    (z : Bp S) : nrmB S k z ≤ (sourceKind (N := N) (S := S)).blk U k z := by
  have hnn : 0 ≤ (sourceKind (N := N) (S := S)).blk U k z :=
    (sourceKind_isBlockNorm (N := N) (S := S)).nonneg U k z
  refine nrmB_le_of hnn fun x hx => ?_
  have hb : BddAbove {t | ∃ x' ∈ (Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1 : Set _),
      t = ‖fun _ : Unit => k x'‖} := by
    obtain ⟨M, hM⟩ := bdd_of_finset (Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1) (fun x' => ‖fun _ : Unit => k x'‖)
    exact ⟨M, fun t ht => hM (by obtain ⟨x', hx', rfl⟩ := ht; exact ⟨x', hx', rfl⟩)⟩
  exact (norm_le_pi_norm (fun _ : Unit => k x) ()).trans (le_csSup hb ⟨x, hx, rfl⟩)

open Classical in
/-- **A sum over the points of a cube is a sum of the kind of (W1)** over the points of `□̃⁴`. -/
lemma sum_ptsB_le_enl (hM3 : 3 ≤ S.mM) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (U : Config N (SequenceAverages.N0 S)) (k : Site (SequenceAverages.N0 S) → Mat) (a : Bp S → ℝ) :
    ∑ z ∈ ptsB hM hR q, Real.exp (-(a z)) * nrmB S k z ≤
      ∑ z ∈ Finset.univ.filter (fun z : Bp S => z.1 ∈ enl q (0 + 4)),
        Real.exp (-(a z)) * (sourceKind (N := N) (S := S)).blk U k z := by
  have hsub : ptsB hM hR q ⊆ Finset.univ.filter (fun z : Bp S => z.1 ∈ enl q (0 + 4)) := fun z hz =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, ptsB_mem_enl4 (hD := hD) hM3 hq hz⟩
  refine (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (nrmB_le_sourceKind U k z)
    (Real.exp_pos _).le).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ =>
    mul_nonneg (Real.exp_pos _).le ((sourceKind_isBlockNorm (N := N) (S := S)).nonneg U k z)

end WalkFamilies
end CoreLean
