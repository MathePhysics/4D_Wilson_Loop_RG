module

public import CoreLean.WalkLemmaStatements
public import CoreLean.WalkProduct
public import CoreLean.WalkSmallSite
public import CoreLean.WalkHloc

@[expose] public section

/-! # The distance `d_ω` of a walk and the composed walk

BALABAN_CORE.tex, `lem:parameter-walks` (l. 9697) and `lem:walk-expansion-product` (l. 9780): `d_ω(y, y')` is the least
weighted length of a path from `y` to `y'` visiting the enlarged cubes `□̃_l^{r_l+9}` in their order.

* `RWalk.dist_eq`: `d_ω` as the infimum over `ℕ`-indexed sequences of sites (`pathCost`);
* `exists_mem_enl`: every enlarged cube of a cube of `𝒟` contains a site, so the infimum is over a nonempty set;
* `dF_le_dist`: `d(y, y') ≤ d_ω(y, y')` (the triangle inequality along the path);
* `RWalk.append`, `dist_append_le`: the walk of the cubes of `ω` followed by those of `ω'` (consecutive enlarged cubes
  `□̃^{r+4}` meeting at the junction), with `d_{ωω'}(y, y') ≤ d_ω(y, y'') + d_{ω'}(y'', y')` for every `y''`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Fine" => Site (SequenceAverages.N0 S)

omit hD in
/-- Every enlarged cube of a cube of `𝒟` contains a site. -/
lemma exists_mem_enl (hD : GridDirichlet S hM hR ΩD) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (r : ℕ) : ∃ x : Fine, x ∈ enl q r := by
  obtain ⟨G, hG, hGc, -, hGn⟩ := (isWalkCube_of_InD hM hR (inD_of_inDdir S hM hR hD hq)).cellb
  obtain ⟨x, hx, -⟩ := site_of_walk_gridCell hG hGn
  have hs := sM_pos (S := S) q.1
  have hGG : G ∈ cell (sM S q.1) G :=
    mem_cell.2 (by rw [sub_self, norm_zero]; exact (div_pos hs two_pos).le)
  have h1 : dist (S.ef x) (cubeC hM hR (q := q)) ≤ sM S q.1 := by
    rw [hx]; exact Metric.mem_closedBall.1 (hGc hGG)
  refine ⟨x, ?_⟩
  show dist (S.ef x) (cubeC hM hR (q := q)) ≤ ((r : ℝ) + 1) * sM S q.1
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  nlinarith

omit hM hR in
/-- The triangle inequality along a path. -/
lemma dF_chain (w : ℕ → Fine) (m : ℕ) : S.dF (w 0) (w m) ≤ ∑ k ∈ Finset.range m, S.dF (w k) (w (k + 1)) := by
  induction m with
  | zero => simp [S.dF_self]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    exact (S.dF_triangle _ (w m) _).trans (by linarith)

omit hM hR in
/-- The weighted length of the path `y, z₀, …, z_{n-1}, y'`. -/
def pathCost (y y' : Fine) (n : ℕ) (z : ℕ → Fine) : ℝ :=
  S.dF y (z 0) + ∑ l ∈ Finset.range (n - 1), S.dF (z l) (z (l + 1)) + S.dF (z (n - 1)) y'

omit hM hR in
lemma pathCost_nonneg (y y' : Fine) (n : ℕ) (z : ℕ → Fine) : 0 ≤ pathCost (S := S) y y' n z := by
  unfold pathCost
  have := S.dF_nonneg y (z 0)
  have := S.dF_nonneg (z (n - 1)) y'
  have := Finset.sum_nonneg fun l (_ : l ∈ Finset.range (n - 1)) => S.dF_nonneg (z l) (z (l + 1))
  linarith

omit hM hR in
/-- `d(y, y') ≤` the length of every path from `y` to `y'`. -/
lemma dF_le_pathCost (y y' : Fine) (n : ℕ) (z : ℕ → Fine) : S.dF y y' ≤ pathCost (S := S) y y' n z := by
  unfold pathCost
  have h1 := S.dF_triangle y (z 0) y'
  have h2 := S.dF_triangle (z 0) (z (n - 1)) y'
  have h3 := dF_chain (S := S) z (n - 1)
  linarith

/-- The set of the lengths of the paths through the enlarged cubes of a walk (`ℕ`-indexed). -/
def RWalk.costs (ω : RWalk hD RW) (y y' : Fine) : Set ℝ :=
  {d | ∃ z : ℕ → Fine, (∀ l (h : l < ω.cubes.length), z l ∈ enl (ω.cubes[l]).1 ((ω.cubes[l]).2 + 9)) ∧
    d = pathCost y y' ω.cubes.length z}

/-- **`d_ω` as an infimum over `ℕ`-indexed sequences.** -/
lemma RWalk.dist_eq (ω : RWalk hD RW) (y y' : Fine) : ω.dist y y' = sInf (ω.costs y y') := by
  unfold RWalk.dist RWalk.costs
  congr 1
  ext d
  constructor
  · rintro ⟨z, hz, hl, rfl⟩
    refine ⟨fun l => if h : l < ω.cubes.length then z ⟨l, h⟩ else z ⟨0, hl⟩, fun l h => ?_, ?_⟩
    · dsimp only
      rw [dif_pos h]; simpa [List.get_eq_getElem] using hz ⟨l, h⟩
    · unfold pathCost
      dsimp only
      rw [dif_pos hl, dif_pos (by omega)]
      congr 2
      rw [Finset.sum_range (fun l => S.dF _ _)]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [dif_pos (by omega), dif_pos (by omega)]
  · rintro ⟨z, hz, rfl⟩
    have hl : 0 < ω.cubes.length := List.length_pos_of_ne_nil ω.ne
    refine ⟨fun l => z l.1, fun l => by simpa [List.get_eq_getElem] using hz l.1 l.2, hl, ?_⟩
    unfold pathCost
    congr 2
    rw [Finset.sum_range (fun l => S.dF _ _)]

lemma RWalk.costs_nonempty (ω : RWalk hD RW) (y y' : Fine) : (ω.costs y y').Nonempty := by
  classical
  have hex : ∀ l (h : l < ω.cubes.length), ∃ x : Fine, x ∈ enl (ω.cubes[l]).1 ((ω.cubes[l]).2 + 9) :=
    fun l h => exists_mem_enl hD (ω.mem _ (List.getElem_mem h)).1 _
  let z : ℕ → Fine := fun l => if h : l < ω.cubes.length then (hex l h).choose else (hex 0
    (List.length_pos_of_ne_nil ω.ne)).choose
  exact ⟨_, z, fun l h => by simp only [z, dif_pos h]; exact (hex l h).choose_spec, rfl⟩

lemma RWalk.costs_bdd (ω : RWalk hD RW) (y y' : Fine) : BddBelow (ω.costs y y') :=
  ⟨0, by rintro d ⟨z, -, rfl⟩; exact pathCost_nonneg y y' _ z⟩

/-- **`d(y, y') ≤ d_ω(y, y')`.** -/
lemma dF_le_dist (ω : RWalk hD RW) (y y' : Fine) : S.dF y y' ≤ ω.dist y y' := by
  rw [ω.dist_eq]
  exact le_csInf (ω.costs_nonempty y y') (by rintro d ⟨z, -, rfl⟩; exact dF_le_pathCost y y' _ z)

lemma RWalk.dist_nonneg (ω : RWalk hD RW) (y y' : Fine) : 0 ≤ ω.dist y y' :=
  (S.dF_nonneg y y').trans (dF_le_dist ω y y')

/-! ### The composed walk -/

/-- **The walk of the cubes of `ω` followed by those of `ω'`**, if the enlarged cubes `□̃^{r+4}` of the last cube of `ω`
and of the first cube of `ω'` meet. -/
def RWalk.append (ω ω' : RWalk hD RW)
    (h : (enl ω.last.1 (ω.last.2 + 4) ∩ enl ω'.first.1 (ω'.first.2 + 4)).Nonempty) : RWalk hD RW where
  cubes := ω.cubes ++ ω'.cubes
  ne := by simp [ω.ne]
  mem := fun c hc => by
    rcases List.mem_append.1 hc with h1 | h1
    · exact ω.mem c h1
    · exact ω'.mem c h1
  chain := by
    refine List.IsChain.append ω.chain ω'.chain ?_
    intro a ha b hb
    have ha' : a = ω.last := by
      rw [List.getLast?_eq_getLast ω.ne] at ha
      exact (Option.some_inj.1 ha).symm
    have hb' : b = ω'.first := by
      rw [List.head?_eq_head ω'.ne] at hb
      exact (Option.some_inj.1 hb).symm
    subst ha' hb'
    exact h

lemma RWalk.append_first (ω ω' : RWalk hD RW) (h) : (ω.append ω' h).first = ω.first := by
  unfold RWalk.first RWalk.append
  exact List.head_append_of_ne_nil ω.ne

lemma RWalk.append_last (ω ω' : RWalk hD RW) (h) : (ω.append ω' h).last = ω'.last := by
  unfold RWalk.last RWalk.append
  exact List.getLast_append_of_ne_nil _ ω'.ne

lemma RWalk.append_X (ω ω' : RWalk hD RW) (h) : (ω.append ω' h).X = ω.X ∪ ω'.X := by
  unfold RWalk.X RWalk.append
  ext x
  simp only [Set.mem_iUnion, Set.mem_union, List.mem_append, exists_prop]
  constructor
  · rintro ⟨c, hc | hc, hx⟩
    · exact Or.inl ⟨c, hc, hx⟩
    · exact Or.inr ⟨c, hc, hx⟩
  · rintro (⟨c, hc, hx⟩ | ⟨c, hc, hx⟩)
    · exact ⟨c, Or.inl hc, hx⟩
    · exact ⟨c, Or.inr hc, hx⟩

/-- The concatenated path costs at most the sum of the two costs through an intermediate point. -/
lemma pathCost_append (y y'' y' : Fine) {n n' : ℕ} (hn : 0 < n) (hn' : 0 < n') (z z' : ℕ → Fine) :
    pathCost (S := S) y y' (n + n') (fun l => if l < n then z l else z' (l - n)) ≤
      pathCost (S := S) y y'' n z + pathCost (S := S) y'' y' n' z' := by
  unfold pathCost
  dsimp only
  have hz0 : (if 0 < n then z 0 else z' (0 - n)) = z 0 := if_pos hn
  have hlast : (if n + n' - 1 < n then z (n + n' - 1) else z' (n + n' - 1 - n)) = z' (n' - 1) := by
    rw [if_neg (by omega)]; congr 1; omega
  rw [hz0, hlast]
  -- the sum over the first `n + n' - 1` steps
  have hsplit : n + n' - 1 = (n - 1) + 1 + (n' - 1) := by omega
  rw [hsplit, Finset.sum_range_add, Finset.sum_range_succ]
  have hA : ∑ l ∈ Finset.range (n - 1), S.dF (if l < n then z l else z' (l - n))
      (if l + 1 < n then z (l + 1) else z' (l + 1 - n)) = ∑ l ∈ Finset.range (n - 1), S.dF (z l) (z (l + 1)) := by
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_range] at hl
    rw [if_pos (by omega), if_pos (by omega)]
  have hB : S.dF (if n - 1 < n then z (n - 1) else z' (n - 1 - n))
      (if n - 1 + 1 < n then z (n - 1 + 1) else z' (n - 1 + 1 - n)) = S.dF (z (n - 1)) (z' 0) := by
    rw [if_pos (by omega), if_neg (by omega)]
    congr 2; omega
  have hC : ∑ l ∈ Finset.range (n' - 1), S.dF (if n - 1 + 1 + l < n then z (n - 1 + 1 + l) else
      z' (n - 1 + 1 + l - n)) (if n - 1 + 1 + l + 1 < n then z (n - 1 + 1 + l + 1) else z' (n - 1 + 1 + l + 1 - n)) =
      ∑ l ∈ Finset.range (n' - 1), S.dF (z' l) (z' (l + 1)) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [if_neg (by omega), if_neg (by omega)]
    congr 2 <;> omega
  rw [hA, hB, hC]
  have ht := S.dF_triangle (z (n - 1)) y'' (z' 0)
  linarith

/-- **`d_{ωω'}(y, y') ≤ d_ω(y, y'') + d_{ω'}(y'', y')`.** -/
lemma dist_append_le (ω ω' : RWalk hD RW) (h) (y y'' y' : Fine) :
    (ω.append ω' h).dist y y' ≤ ω.dist y y'' + ω'.dist y'' y' := by
  have hn : 0 < ω.cubes.length := List.length_pos_of_ne_nil ω.ne
  have hn' : 0 < ω'.cubes.length := List.length_pos_of_ne_nil ω'.ne
  -- every pair of costs bounds the infimum of the composed walk
  have key : ∀ a ∈ ω.costs y y'', ∀ b ∈ ω'.costs y'' y', (ω.append ω' h).dist y y' ≤ a + b := by
    rintro a ⟨z, hz, rfl⟩ b ⟨z', hz', rfl⟩
    rw [RWalk.dist_eq]
    refine csInf_le ((ω.append ω' h).costs_bdd y y') ⟨fun l => if l < ω.cubes.length then z l else
      z' (l - ω.cubes.length), fun l hl => ?_, rfl⟩ |>.trans ?_
    · have hl2 : l < (ω.cubes ++ ω'.cubes).length := hl
      change (if l < ω.cubes.length then z l else z' (l - ω.cubes.length)) ∈
        enl ((ω.cubes ++ ω'.cubes)[l]'hl2).1 (((ω.cubes ++ ω'.cubes)[l]'hl2).2 + 9)
      have hl3 := hl2
      rw [List.length_append] at hl3
      by_cases hl' : l < ω.cubes.length
      · rw [if_pos hl', List.getElem_append_left hl']
        exact hz l hl'
      · rw [if_neg hl', List.getElem_append_right (by omega)]
        exact hz' _ (by omega)
    · show pathCost y y' (ω.cubes ++ ω'.cubes).length _ ≤ _
      rw [List.length_append]
      exact pathCost_append y y'' y' hn hn' z z'
  -- pass to the infima
  rw [ω.dist_eq, ω'.dist_eq]
  have h1 : ∀ b ∈ ω'.costs y'' y', (ω.append ω' h).dist y y' - b ≤ sInf (ω.costs y y'') :=
    fun b hb => le_csInf (ω.costs_nonempty y y'') fun a ha => by linarith [key a ha b hb]
  have h2 : (ω.append ω' h).dist y y' - sInf (ω.costs y y'') ≤ sInf (ω'.costs y'' y') :=
    le_csInf (ω'.costs_nonempty y'' y') fun b hb => by linarith [h1 b hb]
  linarith

end WalkFamilies
end CoreLean

end
