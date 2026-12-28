module

public import CoreLean.WalkLemmaStatements
public import CoreLean.WalkProductDist
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # The doubled walk `ω̂` (before `lem:minimiser-walks`)

BALABAN_CORE.tex, l. 10380–10382: for a walk `ω` with the cubes `□₀, …, □_m` and the radii `r₀, …, r_m`, the walk `ω̂` has
the cubes `□₀, …, □_m, □_{m-1}, …, □₀` with the radii `r₀, …, r_m, r_{m-1}, …, r₀` (`doubledCubes`); it is a walk
(consecutive enlarged cubes meet, the relation being symmetric), `X(ω̂) = X(ω)`, its first and last cube are the first
cube of `ω`, and (`eq:doubled-walk`) `d_ω̂(y, y') ≤ 2d_ω(y, y'') + d(y, y')`: the path for `d_ω(y, y'')` is followed
forth and back, and then `y` is joined to `y'`.
* `isChain_doubled`, `RWalk.double`, `RWalk.double_X`, `RWalk.double_first`, `RWalk.double_last`,
  `RWalk.double_dist_le`. -/

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Fine" => Site (SequenceAverages.N0 S)

omit hM hR in
/-- A chain for a symmetric relation, followed by its reversal without the last element, is a chain. -/
lemma isChain_doubled {α : Type*} {R : α → α → Prop} (hsym : ∀ a b, R a b → R b a) {l : List α}
    (h : l.IsChain R) : (l ++ l.dropLast.reverse).IsChain R := by
  rcases List.eq_nil_or_concat l with rfl | ⟨d, x, rfl⟩
  · simp
  · rw [List.concat_eq_append, List.dropLast_concat]
    rw [List.concat_eq_append] at h
    have hd := List.isChain_append.1 h
    refine List.isChain_append.2 ⟨h, List.isChain_reverse.2 (hd.1.imp fun a b hab => hsym a b hab), ?_⟩
    intro a ha b hb
    rw [List.getLast?_concat, Option.mem_some_iff] at ha
    subst ha
    rw [List.head?_reverse] at hb
    exact hsym _ _ (hd.2.2 b hb x (by simp))

/-- **The doubled walk** `ω̂`. -/
def RWalk.double (ω : RWalk hD RW) : RWalk hD RW where
  cubes := doubledCubes ω.cubes
  ne := List.append_ne_nil_of_left_ne_nil ω.ne _
  mem := fun c hc => by
    rcases List.mem_append.1 hc with h | h
    · exact ω.mem c h
    · exact ω.mem c (List.dropLast_subset _ (List.mem_reverse.1 h))
  chain := isChain_doubled (fun a b h => by rwa [Set.inter_comm]) ω.chain

lemma RWalk.double_cubes (ω : RWalk hD RW) : ω.double.cubes = doubledCubes ω.cubes := rfl

lemma RWalk.double_X (ω : RWalk hD RW) : ω.double.X = ω.X := by
  unfold RWalk.X
  ext x
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨c, hc, hx⟩
    rcases List.mem_append.1 hc with h | h
    · exact ⟨c, h, hx⟩
    · exact ⟨c, List.dropLast_subset _ (List.mem_reverse.1 h), hx⟩
  · rintro ⟨c, hc, hx⟩
    exact ⟨c, List.mem_append_left _ hc, hx⟩

lemma RWalk.double_first (ω : RWalk hD RW) : ω.double.first = ω.first := by
  unfold RWalk.first
  exact List.head_append_of_ne_nil ω.ne

lemma RWalk.double_last (ω : RWalk hD RW) : ω.double.last = ω.first := by
  unfold RWalk.last RWalk.first
  simp only [RWalk.double_cubes, doubledCubes]
  by_cases hd : ω.cubes.dropLast = []
  · have h1 : ω.cubes.length = 1 := by
      have h2 := List.length_dropLast (xs := ω.cubes)
      rw [hd] at h2
      have h3 := List.length_pos_of_ne_nil ω.ne
      simp only [List.length_nil] at h2
      omega
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 h1
    simp [ha]
  · have hr : ω.cubes.dropLast.reverse ≠ [] := by simpa using hd
    rw [List.getLast_append_of_ne_nil _ hr, List.getLast_reverse, List.head_dropLast]

/-- The sites of the doubled path: `z₀, …, z_m, z_{m-1}, …, z₀`. -/
def dblPath (m : ℕ) (z : ℕ → Fine) (k : ℕ) : Fine := if k ≤ m then z k else z (2 * m - k)

omit hM hR in
lemma dblPath_sum (m : ℕ) (z : ℕ → Fine) :
    ∑ l ∈ Finset.range (2 * m), S.dF (dblPath m z l) (dblPath m z (l + 1)) =
      2 * ∑ l ∈ Finset.range m, S.dF (z l) (z (l + 1)) := by
  rw [show 2 * m = m + m by ring, Finset.sum_range_add]
  have h1 : ∑ l ∈ Finset.range m, S.dF (dblPath m z l) (dblPath m z (l + 1)) =
      ∑ l ∈ Finset.range m, S.dF (z l) (z (l + 1)) := by
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := Finset.mem_range.1 hl
    simp only [dblPath, if_pos (show l ≤ m by omega), if_pos (show l + 1 ≤ m by omega)]
  have h2 : ∑ k ∈ Finset.range m, S.dF (dblPath m z (m + k)) (dblPath m z (m + k + 1)) =
      ∑ l ∈ Finset.range m, S.dF (z l) (z (l + 1)) := by
    have e : ∀ k ∈ Finset.range m, S.dF (dblPath m z (m + k)) (dblPath m z (m + k + 1)) =
        S.dF (z (m - 1 - k)) (z (m - 1 - k + 1)) := by
      intro k hk
      have hk' := Finset.mem_range.1 hk
      have ha : dblPath m z (m + k) = z (m - 1 - k + 1) := by
        unfold dblPath
        split_ifs with h
        · congr 1; omega
        · congr 1; omega
      have hb : dblPath m z (m + k + 1) = z (m - 1 - k) := by
        unfold dblPath
        rw [if_neg (by omega)]
        congr 1; omega
      rw [ha, hb, S.dF_comm]
    rw [Finset.sum_congr rfl e]
    exact Finset.sum_range_reflect (fun l => S.dF (z l) (z (l + 1))) m
  rw [h1, h2]
  ring

/-- **`eq:doubled-walk`**: `d_ω̂(y, y') ≤ 2d_ω(y, y'') + d(y, y')`. -/
lemma RWalk.double_dist_le (ω : RWalk hD RW) (y y' y'' : Fine) :
    ω.double.dist y y' ≤ 2 * ω.dist y y'' + S.dF y y' := by
  obtain ⟨m, hm⟩ : ∃ m, ω.cubes.length = m + 1 := ⟨ω.cubes.length - 1, by
    have := List.length_pos_of_ne_nil ω.ne; omega⟩
  have hlen : ω.double.cubes.length = 2 * m + 1 := by
    simp only [RWalk.double_cubes, doubledCubes, List.length_append, List.length_reverse,
      List.length_dropLast, hm]
    omega
  have key : ∀ d ∈ ω.costs y y'', ω.double.dist y y' ≤ 2 * d + S.dF y y' := by
    rintro d ⟨z, hz, rfl⟩
    have hmem : ∀ k (h : k < ω.double.cubes.length),
        dblPath m z k ∈ enl (ω.double.cubes[k]).1 ((ω.double.cubes[k]).2 + 9) := by
      intro k hk
      have hk' : k < 2 * m + 1 := hlen ▸ hk
      by_cases hkm : k ≤ m
      · have hkl : k < ω.cubes.length := by omega
        have e : ω.double.cubes[k] = ω.cubes[k] := by
          simp only [RWalk.double_cubes, doubledCubes]
          exact List.getElem_append_left hkl
        rw [e]
        simp only [dblPath, if_pos hkm]
        exact hz k hkl
      · have hjl : 2 * m - k < ω.cubes.length := by omega
        have e : ω.double.cubes[k] = ω.cubes[2 * m - k] := by
          simp only [RWalk.double_cubes, doubledCubes]
          rw [List.getElem_append_right (by omega), List.getElem_reverse, List.getElem_dropLast]
          congr 1
          simp only [List.length_dropLast, hm]
          omega
        rw [e]
        simp only [dblPath, if_neg hkm]
        exact hz _ hjl
    have hle : ω.double.dist y y' ≤ pathCost y y' ω.double.cubes.length (dblPath m z) := by
      rw [ω.double.dist_eq]
      exact csInf_le (ω.double.costs_bdd y y') ⟨dblPath m z, hmem, rfl⟩
    refine hle.trans ?_
    rw [hlen, hm]
    unfold pathCost
    simp only [Nat.add_sub_cancel]
    rw [dblPath_sum]
    have h0 : dblPath m z 0 = z 0 := by simp [dblPath]
    have h2m : dblPath m z (2 * m) = z 0 := by
      unfold dblPath
      split_ifs with h
      · congr 1; omega
      · congr 1; omega
    rw [h0, h2m]
    have t1 := S.dF_triangle (z 0) y y'
    have t2 := S.dF_nonneg (z m) y''
    rw [S.dF_comm (z 0) y] at t1
    linarith
  have h : (ω.double.dist y y' - S.dF y y') / 2 ≤ ω.dist y y'' := by
    rw [ω.dist_eq]
    exact le_csInf (ω.costs_nonempty y y'') fun d hd => by linarith [key d hd]
  linarith

end WalkFamilies
end CoreLean

end
