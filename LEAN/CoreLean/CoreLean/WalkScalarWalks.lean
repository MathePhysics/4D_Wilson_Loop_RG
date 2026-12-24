module

public import CoreLean.WalkFirstLocal
public import CoreLean.ScalarWalkExpansionStatementT
public import CoreLean.WalkProductDist
public import CoreLean.WalkOneCube
public import CoreLean.WalksGL1

@[expose] public section

/-!
# The Walks of the Expansion of `G′`

The index `(q, l)` of a term of the expansion of `G′` (`thm:walks`) is a chain `q, q₁, …, q_n` of adjacent cubes of
`𝒟`. As a walk of `def:walk-expansion` it carries the radii `0`: two adjacent cubes are within `sM_q + sM_{q'}` of each
other, so their fourth enlargements meet. The distance `d_ω(y, y')` of the walk is at most the length of every chain
`y, z₁, …, z_n, y'` with `z_i` a point of `𝐁` of the cube `q_i`, when `y` lies in `□̃⁹`: these points lie in the
enlarged cubes. This is how the decay `e^{-δD}` of the walk bounds of `thm:walks`, stated with such chains
(`WalksG.IsLow`), becomes the decay `e^{-δd_ω}` of (W1).
-/

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldBlocks

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

/-- In a chain for a relation whose right members satisfy `P`, every member satisfies `P` if the first does. -/
lemma chain_forall {α : Type*} {R : α → α → Prop} {P : α → Prop} (hRP : ∀ a b, R a b → P b) :
    ∀ {a : α} {l : List α}, P a → List.IsChain R (a :: l) → ∀ x ∈ a :: l, P x
  | a, [], ha, _, x, hx => by
      rw [List.mem_singleton] at hx
      exact hx ▸ ha
  | a, b :: l, ha, h, x, hx => by
      rw [List.isChain_cons_cons] at h
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ha
      · exact chain_forall hRP (hRP a b h.1) h.2 x hx

/-- **Two adjacent cubes of `𝒟` have meeting fourth enlargements**: a site of the cube of the smaller scale within
`sM` of its centre (`site_of_dirichlet_walkCube`) lies in both. -/
lemma adj_enl (hwide : WideDom S (S.ef ⁻¹' ΩD)) {q q' : Cube S hM hR}
    (h : scalarDirichletAdjacent hM hR hD q q') : (enl q 4 ∩ enl q' 4).Nonempty := by
  obtain ⟨hq, hq', z, hz, hz'⟩ := h
  have hs := sM_pos (S := S) q.1
  have hs' := sM_pos (S := S) q'.1
  have hcc : dist (cubeC hM hR (q := q)) (cubeC hM hR (q := q')) ≤ sM S q.1 + sM S q'.1 := by
    have t := dist_triangle (cubeC hM hR (q := q)) z (cubeC hM hR (q := q'))
    rw [dist_comm] at hz
    linarith
  rcases le_total (sM S q.1) (sM S q'.1) with hle | hle
  · obtain ⟨x, hx, -, -⟩ := site_of_dirichlet_walkCube (hM := hM) (hR := hR) (hD := hD) hwide hq
    have t := dist_triangle (S.ef x) (cubeC hM hR (q := q)) (cubeC hM hR (q := q'))
    refine ⟨x, ?_, ?_⟩
    · show dist (S.ef x) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1
      push_cast; linarith
    · show dist (S.ef x) (cubeC hM hR (q := q')) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q'.1
      push_cast; linarith
  · obtain ⟨x, hx, -, -⟩ := site_of_dirichlet_walkCube (hM := hM) (hR := hR) (hD := hD) hwide hq'
    have t := dist_triangle (S.ef x) (cubeC hM hR (q := q')) (cubeC hM hR (q := q))
    rw [dist_comm (cubeC hM hR (q := q'))] at t
    refine ⟨x, ?_, ?_⟩
    · show dist (S.ef x) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1
      push_cast; linarith
    · show dist (S.ef x) (cubeC hM hR (q := q')) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q'.1
      push_cast; linarith

variable (hD RW) in
/-- **The walk of an index of the expansion of `G′`**: the cubes `q, q₁, …, q_n` with the radii `0`. -/
def scalarWalk (hwide : WideDom S (S.ef ⁻¹' ΩD)) (q : Cube S hM hR) (l : List (Cube S hM hR))
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (hc : List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: l)) :
    RWalk hD RW where
  cubes := (q :: l).map fun c => (c, 0)
  ne := by simp
  mem := by
    intro c hc'
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc'
    exact ⟨chain_forall (fun a b h => h.2.1) hq hc c0 hc0, Nat.zero_le _⟩
  chain := by
    rw [List.isChain_map]
    exact hc.imp fun a b h => by simpa using adj_enl hwide h

variable (hD RW) in
/-- **The reversed walk** `q_n, …, q₁, q`, the walk of the transposed term. -/
def scalarWalkRev (hwide : WideDom S (S.ef ⁻¹' ΩD)) (q : Cube S hM hR) (l : List (Cube S hM hR))
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (hc : List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: l)) :
    RWalk hD RW where
  cubes := ((q :: l).map fun c => (c, 0)).reverse
  ne := by simp
  mem := fun c hc' => (scalarWalk hD RW hwide q l hq hc).mem c (List.mem_reverse.1 hc')
  chain := by
    rw [List.isChain_reverse]
    exact (scalarWalk hD RW hwide q l hq hc).chain.imp fun a b h => by rwa [Set.inter_comm]

/-- The walk distance depends on the cubes only. -/
lemma RWalk.dist_congr {ω ω' : RWalk hD RW} (h : ω.cubes = ω'.cubes) (y y' : Site (SequenceAverages.N0 S)) :
    ω.dist y y' = ω'.dist y y' := by
  rw [RWalk.dist_eq, RWalk.dist_eq]
  unfold RWalk.costs
  rw [h]

/-- **A point of `𝐁` of the cube `q` lies in `□̃²`**, so in `□̃⁹`. -/
lemma ptsB_mem_enl (hM3 : 3 ≤ S.mM) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {z : Bp S}
    (hz : z ∈ ptsB hM hR q) : z.1 ∈ enl q 9 := by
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
  show dist (S.ef z.1) (cubeC hM hR (q := q)) ≤ (((9 : ℕ) : ℝ) + 1) * sM S q.1
  push_cast; linarith

/-- **`d_ω(y, y')` is at most the length of every chain through the points of `𝐁` of the cubes `q₁, …, q_n`** when
`y ∈ □̃⁹`: `IsLow l y y' (d_ω(y, y'))`. -/
theorem scalarWalk_isLow (hwide : WideDom S (S.ef ⁻¹' ΩD)) (hM3 : 3 ≤ S.mM) :
    ∀ (l : List (Cube S hM hR)) (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q)
      (hc : List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: l)) (y y' : Bp S), y.1 ∈ enl q 9 →
      WalksG.IsLow (ptsB hM hR) (fun x z : Bp S => S.dF x.1 z.1) l y y'
        ((scalarWalk hD RW hwide q l hq hc).dist y.1 y'.1)
  | [], q, hq, hc, y, y', hy => by
      show _ ≤ S.dF y.1 y'.1
      exact dist_single_le (by rfl) hy y'.1
  | q1 :: l, q, hq, hc, y, y', hy => by
      intro z hz
      have hc' := List.isChain_cons_cons.1 hc
      have hq1 : (toDomainsDirichlet S hM hR hD).InD q1 := hc'.1.2.1
      have ih := scalarWalk_isLow hwide hM3 l q1 hq1 hc'.2 z y' (ptsB_mem_enl hM3 hq1 hz)
      refine WalksG.IsLow_mono _ _ l z y' ?_ ih
      -- the walk splits at its first cube
      let ω1 := scalarWalk hD RW hwide q [] hq (List.isChain_singleton _)
      let ω' := scalarWalk hD RW hwide q1 l hq1 hc'.2
      have hj : (enl ω1.last.1 (ω1.last.2 + 4) ∩ enl ω'.first.1 (ω'.first.2 + 4)).Nonempty := by
        simpa [ω1, ω', RWalk.last, RWalk.first, scalarWalk] using adj_enl hwide hc'.1
      have hcub : (scalarWalk hD RW hwide q (q1 :: l) hq hc).cubes = (ω1.append ω' hj).cubes := by
        simp [ω1, ω', RWalk.append, scalarWalk]
      have h1 := dist_append_le ω1 ω' hj y.1 z.1 y'.1
      have h2 := dist_single_le (ω := ω1) (by rfl) hy z.1
      rw [RWalk.dist_congr hcub]
      linarith

end WalkFamilies
end CoreLean
