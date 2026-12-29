module

public import CoreLean.WilsonLoop.Core.EnlargeCount
public import CoreLean.WilsonLoop.Core.BoundarySupport
public import CoreLean.WilsonLoop.Core.CollectedTerms
public import CoreLean.WilsonLoop.Core.TouchConnected
public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.DominatingIndepSet

/-!
# The coarse cubes of a touch-connected union

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`) `lem:coarse-cubes`: a union
of `n` cubes of a grid, connected through touching cubes (`CoreLean.WilsonLoop.Cubes.IsTouchConn`),
has its sites within `n` sides of each other, and it meets at most `5⁴ max(1, n / t)` cubes of a
coarser grid whose sides are `t` times as long.

The proof of the count follows [WL].  Among the coarse cubes `𝒬` which the union `X` meets take a
maximal set `𝒬'` of cubes at distances of at least `3` from each other
(`Finset.exists_subset_pairwise_not_forall_exists`); every cube of `𝒬` lies within `2` of one of
`𝒬'`, so `#𝒬 ≤ 5⁴ #𝒬'`.  If `𝒬'` has two members, `X` reaches from each `Q ∈ 𝒬'` to a cube at
least `t` fine steps away, so that it has at least `t` cubes within `t` fine steps of `Q`
(`CoreLean.WilsonLoop.Cubes.IsTouchConn.le_card_filter_dinf_lt`), and these lie in the coarse
cubes touching `Q`, which are disjoint for different `Q`.  Hence `n ≥ t #𝒬'`.

## Main statements

* `CoreLean.WilsonLoop.Cubes.exists_subset_pairwise_not_near_subset_enlargeIter`: a maximal subset
  of a set of cubes at mutual distances of more than `r`, whose `r`-enlargement contains the set.
* `CoreLean.WilsonLoop.Cubes.IsTouchConn.dinf_le_card_mul_side`: the sites of a touch-connected
  union of `n` cubes are within `n` sides of each other.
* `CoreLean.WilsonLoop.Cubes.IsTouchConn.mul_card_meet_le`: `lem:coarse-cubes`, the count,
  `t #𝒬 ≤ 5⁴ max(t, n)` for the cubes `𝒬` of the coarser grid which meet the union.
* `CoreLean.WilsonLoop.CubeSystem.mul_dinf_le_of_isTouchConn`,
  `CoreLean.WilsonLoop.CubeSystem.mul_card_meet_le_of_isTouchConn`: `lem:coarse-cubes` as [WL]
  states it, for a union of `n` cubes of `π_j`, `j ≤ k`, in the units of the scale `k + 1`:
  `diam_∞(X) ≤ n M / L`, and `X` meets at most `625 (1 + n / L)` cubes of `π_{k+1}`.

## Implementation notes

The cubes of the torus `(ℤ / m ℤ)⁴` of the library have the fixed dimension `4`, so the constant
of the count is written `5⁴`, the number `(2 r + 1)⁴` of the cubes within the distance `r = 2` of
a cube (`CoreLean.WilsonLoop.Cubes.card_enlargeIter_le_two_mul_add_one`).  "Meets" is the meeting
of closed cubes, `CoreLean.WilsonLoop.CubeGrid.meet`; the cubes `CubeGrid.cover` which contain a
cube of the union are among them (`CubeGrid.cover_subset_meet`).

## References

* [WL] `lem:coarse-cubes` and its proof.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open Blocks

namespace Cubes

open CubeGrid

variable {m : ℕ} [NeZero m]

/-- **A maximal separated set of cubes**: every finite set `Q` of cubes has a subset whose
members are at distances of more than `r` from each other and whose `r`-enlargement contains
`Q`. -/
theorem exists_subset_pairwise_not_near_subset_enlargeIter (Q : Finset (Fin 4 → ZMod m))
    (r : ℕ) : ∃ S ⊆ Q, (S : Set (Fin 4 → ZMod m)).Pairwise (fun P P' ↦ ¬Near r P P') ∧
      Q ⊆ enlargeIter r S := by
  obtain ⟨S, hSQ, hS, hQ⟩ :=
    exists_subset_pairwise_not_forall_exists (near_refl r) (fun _ _ ↦ Near.symm) Q
  refine ⟨S, hSQ, hS, fun P hP ↦ mem_enlargeIter.2 ?_⟩
  obtain ⟨P', hP', h⟩ := hQ P hP
  exact ⟨P', hP', h.symm⟩

variable {n : ℕ} [NeZero n] {g G : CubeGrid n} {X : Finset g.Idx}

/-- **The sites of a touch-connected union of `n` cubes lie within `n` sides of each other**
([WL] `lem:coarse-cubes`, the first statement). -/
theorem IsTouchConn.dinf_le_card_mul_side (hX : IsTouchConn X) {x y : Site n}
    (hx : g.cubeOf x ∈ X) (hy : g.cubeOf y ∈ X) : dinf x y ≤ #X * g.side := by
  have h := dinf_le_of_near (g := g) (r := #X - 1) (Nat.le_sub_one_of_lt (hX.dinf_lt_card hx hy))
  rwa [Nat.sub_add_cancel (card_pos.2 ⟨_, hx⟩)] at h

/-- **[WL] `lem:coarse-cubes`, the count**: a touch-connected union of `n` cubes of a grid meets at
most `5⁴ max(1, n / t)` cubes of a coarser grid whose sides are `t` times as long,
`t #𝒬 ≤ 5⁴ max(t, n)`. -/
theorem IsTouchConn.mul_card_meet_le (h : g.side ∣ G.side) (hX : IsTouchConn X) :
    G.side / g.side * #(meet g G X) ≤ 5 ^ 4 * max (G.side / g.side) #X := by
  classical
  set t := G.side / g.side with ht
  have ht0 : 0 < t := (odd_div_side h).pos
  -- a maximal set of coarse cubes at distances of at least `3` from each other
  obtain ⟨S, hSQ, hSsep, hQS⟩ := exists_subset_pairwise_not_near_subset_enlargeIter (meet g G X) 2
  have hQ : #(meet g G X) ≤ 5 ^ 4 * #S :=
    (card_le_card hQS).trans (card_enlargeIter_le_two_mul_add_one 2 S)
  rcases Nat.lt_or_ge 1 #S with hS2 | hS1
  swap
  · calc t * #(meet g G X) ≤ t * 5 ^ 4 := Nat.mul_le_mul_left _ (hQ.trans (by omega))
      _ ≤ 5 ^ 4 * max t #X := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (le_max_left _ _)
  -- the cubes of `X` in the coarse cubes touching a member of `S`
  set A : G.Idx → Finset g.Idx := fun P ↦ X.filter fun e ↦ Near 1 (parent g G e) P
  have hdisj : (S : Set G.Idx).PairwiseDisjoint A := fun P hP P' hP' hPP' ↦
    disjoint_left.2 fun e he he' ↦ hSsep hP hP' hPP'
      (((mem_filter.1 he).2.symm.trans (mem_filter.1 he').2).mono le_rfl)
  have hA : ∀ P ∈ S, t ≤ #(A P) := fun P hP ↦ by
    obtain ⟨q, hqP, c, hc, hcq⟩ := mem_meet.1 (hSQ hP)
    obtain ⟨P', hP', hPP'⟩ := exists_mem_ne hS2 P
    obtain ⟨q', hqP', c', hc', hcq'⟩ := mem_meet.1 (hSQ hP')
    -- the fine cubes of two coarse cubes at a distance of at least `3` are `2t + 1` apart
    have hqq' : 2 * t < dinf q q' := by
      by_contra hle
      exact hSsep hP' hP hPP' (hqP ▸ hqP' ▸
        (Near.parent_of_le h (r' := 2) (by rw [mul_comm]) (not_lt.1 hle) : Near 2 _ _).symm)
    have hcc' : t ≤ dinf c c' + 1 := by
      have h1 := dinf_triangle q c c'
      have h2 := dinf_triangle q c' q'
      have h3 : dinf q c ≤ 1 := by rw [dinf_comm]; exact hcq
      have h4 : dinf c' q' ≤ 1 := hcq'
      omega
    refine (hX.le_card_filter_dinf_lt hc hc' hcc').trans (card_le_card fun e he ↦ ?_)
    obtain ⟨heX, hce⟩ := mem_filter.1 he
    refine mem_filter.2 ⟨heX, hqP ▸ (Near.parent_of_le h (r' := 1) (by rw [mul_one]) ?_).symm⟩
    exact (dinf_triangle q c e).trans (by rw [dinf_comm]; have : dinf c q ≤ 1 := hcq; omega)
  have key : t * #S ≤ #X := by
    calc t * #S = ∑ _ ∈ S, t := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ P ∈ S, #(A P) := sum_le_sum hA
      _ = #(S.biUnion A) := (card_biUnion hdisj).symm
      _ ≤ #X := card_le_card (biUnion_subset.2 fun _ _ ↦ filter_subset _ _)
  calc t * #(meet g G X) ≤ t * (5 ^ 4 * #S) := Nat.mul_le_mul_left _ hQ
    _ = 5 ^ 4 * (t * #S) := by ring
    _ ≤ 5 ^ 4 * #X := Nat.mul_le_mul_left _ key
    _ ≤ 5 ^ 4 * max t #X := Nat.mul_le_mul_left _ (le_max_right _ _)

/-- **[WL] `lem:coarse-cubes`, the count, for the cubes containing a cube of the union**:
`t #cover(X) ≤ 5⁴ max(t, n)`. -/
theorem IsTouchConn.mul_card_cover_le (h : g.side ∣ G.side) (hX : IsTouchConn X) :
    G.side / g.side * #(cover g G X) ≤ 5 ^ 4 * max (G.side / g.side) #X :=
  (Nat.mul_le_mul_left _ (card_le_card (cover_subset_meet X))).trans (hX.mul_card_meet_le h)

end Cubes

namespace CubeSystem

open Cubes CubeGrid

variable {C : CubeSystem} {j k : ℕ}

/-- The cubes of `π_{k+1}` are at least `L` times as large as those of `π_j`, `j ≤ k`.

A fact about the scales, whose home is `CoreLean.WilsonLoop.Core.Scales`; it stays here because
an edit of that module rebuilds the many modules downstream of it. -/
theorem L_le_pi_side_div (hjk : j ≤ k) (hk : k + 1 ≤ C.k) :
    C.L ≤ (C.pi (k + 1) hk).side / (C.pi j (by omega)).side := by
  rw [Nat.le_div_iff_mul_le (C.pi j _).side_pos, pi_side, pi_side]
  calc C.L * (C.M * C.L ^ j) = C.M * C.L ^ (j + 1) := by ring
    _ ≤ C.M * C.L ^ (k + 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos (by omega))

/-- **[WL] `lem:coarse-cubes`, the diameter**: the sites of a touch-connected union `X` of `n`
cubes of `π_j`, `j ≤ k`, are within `n M / L` of each other in the units `L^{k+1}` of the scale
`k + 1`, `L |x - y|_∞ ≤ n M L^{k+1}`. -/
theorem mul_dinf_le_of_isTouchConn (hj : j ≤ C.k) (hjk : j ≤ k) {X : Finset (C.pi j hj).Idx}
    (hX : IsTouchConn X) {x y : Site C.size} (hx : (C.pi j hj).cubeOf x ∈ X)
    (hy : (C.pi j hj).cubeOf y ∈ X) : C.L * dinf x y ≤ #X * C.M * C.L ^ (k + 1) := by
  have h := Nat.mul_le_mul_left C.L (hX.dinf_le_card_mul_side hx hy)
  rw [pi_side] at h
  refine h.trans ?_
  calc C.L * (#X * (C.M * C.L ^ j)) = #X * C.M * C.L ^ (j + 1) := by ring
    _ ≤ #X * C.M * C.L ^ (k + 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos (by omega))

/-- **[WL] `lem:coarse-cubes`, the count**: a touch-connected union `X` of `n` cubes of `π_j`,
`j ≤ k`, meets at most `625 (1 + n / L)` cubes of `π_{k+1}`, `L #𝒬 ≤ 625 (L + n)`. -/
theorem mul_card_meet_le_of_isTouchConn (hjk : j ≤ k) (hk : k + 1 ≤ C.k)
    {X : Finset (C.pi j (by omega)).Idx} (hX : IsTouchConn X) :
    C.L * #(meet (C.pi j _) (C.pi (k + 1) hk) X) ≤ 625 * (C.L + #X) := by
  have h := hX.mul_card_meet_le (C.pi_side_dvd_pi_of_le (by omega) hk)
  have hL := L_le_pi_side_div hjk hk
  set t := (C.pi (k + 1) hk).side / (C.pi j _).side
  set Q := #(meet (C.pi j _) (C.pi (k + 1) hk) X)
  rcases le_total #X t with hXt | htX
  · rw [max_eq_left hXt] at h
    have hQ : Q ≤ 625 := Nat.le_of_mul_le_mul_left (h.trans_eq (by norm_num [mul_comm]))
      (C.L_pos.trans_le hL)
    calc C.L * Q ≤ 625 * C.L := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hQ
      _ ≤ 625 * (C.L + #X) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  · rw [max_eq_right htX] at h
    calc C.L * Q ≤ t * Q := Nat.mul_le_mul_right _ hL
      _ ≤ 5 ^ 4 * #X := h
      _ ≤ 625 * (C.L + #X) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

end CubeSystem

end CoreLean.WilsonLoop
