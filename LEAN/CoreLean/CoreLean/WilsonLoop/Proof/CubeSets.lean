module

public import CoreLean.WilsonLoop.Core.CoarseCubes
public import CoreLean.WilsonLoop.Core.CyclicArcExtend
public import CoreLean.WilsonLoop.Core.LinfDiam
public import CoreLean.WilsonLoop.Proof.DressedLoopClass
public import CoreLean.WilsonLoop.Proof.StepLoops
public import CoreLean.WilsonLoop.Proof.TouchWidth

/-!
# Bodies, windows and cube sets of the groups of a term

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:count`, "Bodies,
windows, and cube sets") gives every constituent of a group of the step `k + 1` a set of cubes of
`π_{k+1}` which contains all that the constituent can add to a group, and whose number is bounded
by its size (`lem:cube-set-sizes`).  This file defines these objects for the constituents which
are groups `W` of the step `k` (the member vertices of `sec:count`):

* the body `B(W) = X^+_W`, the dependence set (`eq:bodies`), and its diameter `d(W)`;
* the window `win(W)`: the arc of `W` extended by `⌊2 Λ̄ d(W)⌋` fine bonds at each end, if `W`
  lies on a loop, and its intervals (its pieces) if it is a cross group;
* the cube set `K(W)`: the cubes which meet the body or a bond of the window;
* the number `n(W)` of the traversals of the step `k + 1` which meet the window, and
  `s(W) = |K(W)| + n(W) / M`.

The grid of the cube sets and the length of the traversals are parameters: [WL] takes the cubes
of `π_{k+1}` and the traversals of `L^{k+1}` fine bonds.

It proves the bounds of `lem:cube-set-sizes`(i) with the geometric count
`σ̂(W) = #_j(X_W) + n_j(W)/M` (`TaggedGroup.geomSize`) in place of [WL]'s `u_⋆ σ(W)`, which bounds
it (`def:dressed-loop`(vii)): `d(W) ≤ (σ̂(W) + 1) M / L` in the units of the
scale `k + 1`, the body meets at most `625 (1 + #X_W / L)` cubes of `π_{k+1}`, and
`s(W) ≤ 3000 Λ̄ + 3 · 10⁴ Λ̄ σ̂(W) / L`, from the counts along the loops of `IsStepLoops`.

## Main definitions

* `CoreLean.WilsonLoop.TermGroup.body`, `CoreLean.WilsonLoop.TermGroup.reach`: `B(W)` and
  `d(W) = diam_∞ B(W)`, in fine units.
* `CoreLean.WilsonLoop.TermGroup.window`: the places of `win(W)` on the loops.
* `CoreLean.WilsonLoop.TermGroup.cubeSet`, `CoreLean.WilsonLoop.TermGroup.windowTraversals`,
  `CoreLean.WilsonLoop.TermGroup.cubeSize`: `K(W)`, the traversals counted by `n(W)`, and `s(W)`.

## Main statements

* `CoreLean.WilsonLoop.Cubes.IsTouchConn.dinfDiam_unionSites_le`: the diameter of a touch-connected
  union of cubes.
* `CoreLean.WilsonLoop.TermGroup.reach_le_size`: [WL] `eq:member-cube-set`, the first bound.
* `CoreLean.WilsonLoop.TermGroup.mul_card_meeting_body_le`: the body meets at most
  `625 (1 + #X_W / L)` cubes of `π_{k+1}`.
* `CoreLean.WilsonLoop.TermGroup.cubeSize_le`: [WL] `eq:member-cube-set`, the second bound
  `s(W) ≤ 3000 Λ̄ + 3 · 10⁴ Λ̄ σ̂(W) / L`.
* `CoreLean.WilsonLoop.TermGroup.exists_traversal_near_of_mem_cubeSet`: the last statement of
  [WL] `lem:cube-set-sizes`(i), the distance of the cube set from the traversals of the group.

## Implementation notes

The body is a set of fine sites, and "a cube meets the body" is read on the sites: the cube
contains a site of the body (`CubeGrid.meeting`); "a cube meets a bond" is the meeting of closed
sets, the cube contains an end of the bond (`CubeGrid.bondCubes`), as in the domain `X_W` of
`InsertionGroup.domain`.  [WL] reads both in `ℝ⁴`.  For a bond the two readings agree (the faces
of the cubes are at half-integers); for the body the discrete reading gives a smaller cube set,
whence the body count `625 (1 + #X_W / L)`, sharper than [WL]'s `625 (1 + 81 N_W / L)`.  That the
smaller cube set has the properties which `lem:group-covering` asks of `K(W)` is to be checked when
that lemma is formalised.

[WL] states the bounds with `u_⋆ σ(W)`, where `u_⋆ σ(W) ≥ #_j(X_W) + n_j(W)/M` for the size `σ(W)`
of the group (`def:dressed-loop`(vii), the clause `DressedLoopForm.IsDressed.geomSize_le`).  The
proofs use only that count, and the bounds are stated with it (`TaggedGroup.geomSize`, `σ̂(W)`);
[WL]'s bounds follow, the right sides being monotone in it.

## References

* [WL] `sec:count`, `eq:bodies`, `lem:cube-set-sizes`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid

theorem InsertionGroup.traversalsAt_eq_placeTraversals {n : ℕ} {g : CubeGrid n} {κ : Type*}
    [DecidableEq κ] {γ : κ → List (Bond n)} (W : InsertionGroup g γ) (s : ℕ) :
    W.traversalsAt s = placeTraversals γ s W.places :=
  rfl

/-- Traversals meeting a family of cubes at a step, by the per-cube count of
[WL] `sec:count` used for cross groups and polymers in `lem:cube-set-sizes`. -/
theorem IsStepLoops.card_biUnion_traversalsMeeting_le {n m s a M : ℕ} [NeZero n] [NeZero m]
    {κ : Type*} [DecidableEq κ] [Fintype κ] [Nonempty κ] {γ : κ → List (Bond n)}
    {h : s * m = n} {ℓ : κ → Loop m} {Λ : ℝ} (hγ : IsStepLoops γ s m h ℓ Λ a)
    {g : CubeGrid n} (hg : g.side = M * s) (hM : 1 ≤ M) (hMa : M + 2 ≤ a)
    (Q : Finset g.Idx) :
    (#(Q.biUnion (traversalsMeeting g γ s)) : ℝ) ≤ #Q * (4 * Λ * M) := by
  calc
    _ ≤ ∑ Δ ∈ Q, (#(traversalsMeeting g γ s Δ) : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _Δ ∈ Q, 4 * Λ * M :=
      sum_le_sum fun Δ _ ↦ hγ.card_traversalsMeeting_le g hg hM hMa Δ
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- Counts along an arc, including an extended window ([WL] `lem:cubes-along-arc`,
`lem:cube-set-sizes`(i),(ii)). Use the actual length after truncation at the
perimeter. The traversal count is in units of `M`. -/
theorem IsStepLoops.card_placeCubes_and_traversals_le {n m s a M : ℕ} [NeZero n] [NeZero m]
    {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond n)} {h : s * m = n}
    {ℓ : κ → Loop m} {Λ : ℝ} (hγ : IsStepLoops γ s m h ℓ Λ a)
    {g : CubeGrid n} (hg : g.side = M * s) (hM : 2 ≤ M) (ha : 16 * M ≤ a)
    (c : κ) (A : CyclicArc (γ c).length) :
    (#(placeCubes g γ (CyclicArc.places ⟨c, A⟩)) : ℝ) ≤ 9 * (A.len / (g.side : ℝ)) + 32 ∧
      (#(placeTraversals γ s (CyclicArc.places ⟨c, A⟩)) : ℝ) / M ≤
        A.len / (g.side : ℝ) + 1 := by
  have hs : 0 < s := Nat.pos_of_mul_pos_left (hg ▸ g.side_pos : 0 < M * s)
  have ha' : (16 : ℝ) * M ≤ a := by exact_mod_cast ha
  have hm : (2 : ℝ) ≤ M := by exact_mod_cast hM
  constructor
  · refine (hγ.card_placeCubes_arc_le (by omega) g c A).trans ?_
    have hseg : 16 * (A.len : ℝ) / (a * s) ≤ A.len / (g.side : ℝ) := by
      rw [hg, Nat.cast_mul]
      have hpos : 0 < a := by omega
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right ha' (by positivity : 0 ≤ (A.len : ℝ) * s)]
    rw [mul_div_assoc 8]
    linarith
  · rw [div_le_iff₀ (by positivity)]
    refine (hγ.card_placeTraversals_arc_le c A).trans ?_
    rw [add_mul, one_mul, hg, Nat.cast_mul]
    exact add_le_add (le_of_eq (by field_simp)) hm

/-- **The diameter of a touch-connected union of `n` cubes** is at most `n` sides of the grid
([WL] `lem:coarse-cubes`, the first statement), between arbitrary fine sites. -/
theorem Cubes.IsTouchConn.dinfDiam_unionSites_le {n : ℕ} [NeZero n] {g : CubeGrid n}
    {X : Finset g.Idx} (hX : IsTouchConn X) : dinfDiam (g.unionSites X) ≤ #X * g.side :=
  Nat.le_of_succ_le hX.dinfDiam_unionSites_add_one_le

namespace TermGroup

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {k : ℕ}
  {hk : k ≤ C.k} (W : TermGroup C γ hk)

/-! ### The body and the window -/

/-- **The body of a group** `B(W) = X^+_W` ([WL] `eq:bodies`): its dependence set, the closed
`ℓ^∞`-neighbourhood of radius `8M` of its domain, a set of fine sites. -/
def body : Finset (Site C.size) := W.2.dependenceSet (8 * C.M)

/-- **The reach of a group** `d(W) = diam_∞ B(W)` ([WL] `sec:count`), in fine units. -/
def reach : ℕ := dinfDiam W.body

/-- **The places of the window of a group, extended by `e` positions**: the arc of a group which
lies on a loop extended by `e` positions at each end, and the intervals (the pieces) of a cross
group. -/
def windowPlaces (e : ℕ) : Finset (Σ c, Fin (γ c).length) :=
  W.2.intervals.biUnion fun I ↦
    CyclicArc.places ⟨I.1, if W.2.IsCross then I.2 else I.2.extend e⟩

/-- **The window of a group** `win(W)` ([WL] `sec:count`): for a group which lies on a loop, its
arc and the positions of the loop within `2 Λ̄ d(W)` of an end of the arc, measured along the
loop; for a cross group its intervals.  `Λ` is the bound `Λ̄` on the chord–arc constants of the
loops. -/
def window (Λ : ℝ) : Finset (Σ c, Fin (γ c).length) :=
  W.windowPlaces ⌊2 * Λ * W.reach⌋₊

/-- **The cube set of a group** `K(W)` ([WL] `sec:count`), on a grid `g`: the cubes which meet the
body, or a fine bond of the window.  [WL] takes `g = π_{k+1}`. -/
def cubeSet (g : CubeGrid C.size) (Λ : ℝ) : Finset g.Idx :=
  g.meeting W.body ∪ placeCubes g γ (W.window Λ)

/-- **The traversals which meet the window** ([WL] `sec:count`, `n(W)`), of `s` fine bonds: the
traversals `(c, ⌊p / s⌋)` of the places `p` of the window.  [WL] takes `s = L^{k+1}`. -/
def windowTraversals (s : ℕ) (Λ : ℝ) : Finset (κ × ℕ) :=
  placeTraversals γ s (W.window Λ)

/-- **The number of a group** `s(W) = |K(W)| + n(W) / M` ([WL] `lem:cube-set-sizes`(i)), for the
grid `g` of the cube sets and traversals of `s` fine bonds. -/
def cubeSize (g : CubeGrid C.size) (s : ℕ) (Λ : ℝ) : ℝ :=
  #(W.cubeSet g Λ) + #(W.windowTraversals s Λ) / C.M

theorem meeting_body_subset_cubeSet (g : CubeGrid C.size) (Λ : ℝ) :
    g.meeting W.body ⊆ W.cubeSet g Λ :=
  subset_union_left

/-- The intervals of a group lie in its window. -/
theorem places_subset_windowPlaces (e : ℕ) : W.2.places ⊆ W.windowPlaces e := by
  intro q hq
  obtain ⟨I, hI, hq⟩ := (W.2.mem_places).1 hq
  refine mem_biUnion.2 ⟨I, hI, ?_⟩
  obtain ⟨p, hp, rfl⟩ := mem_map.1 hq
  split_ifs
  · exact mem_map_of_mem _ hp
  · exact mem_map_of_mem _ (CyclicArc.positions_subset_extend _ _ hp)

/-- The window of a cross group consists of its intervals. -/
theorem windowPlaces_of_isCross (hW : W.2.IsCross) (e : ℕ) : W.windowPlaces e = W.2.places := by
  simp [windowPlaces, hW, InsertionGroup.places]

/-- The window of a group which lies on a loop is its arc extended at each end. -/
theorem windowPlaces_of_intervals_eq_singleton (hW : ¬W.2.IsCross)
    {I : Σ c, CyclicArc (γ c).length} (hI : W.2.intervals = {I}) (e : ℕ) :
    W.windowPlaces e = CyclicArc.places ⟨I.1, I.2.extend e⟩ := by
  simp [windowPlaces, hW, hI]

/-- **An interval of a group has at most `L^{j+1} n_{j+1}(W)` fine bonds**, for a group made at
the step `j + 1`: a traversal of that step has `L^{j+1}` fine bonds. -/
theorem len_le_of_mem_intervals {I : Σ c, CyclicArc (γ c).length} (hI : I ∈ W.2.intervals) :
    I.2.len ≤ C.L ^ ((W.1 : ℕ) + 1) * #(W.2.traversals C.M) := by
  have hside : (C.groupGrid hk W.1).side / C.M = C.L ^ ((W.1 : ℕ) + 1) := by
    rw [CubeSystem.groupGrid, CubeSystem.pi_side, Nat.mul_div_cancel_left _ (by
      unfold CubeSystem.M; exact pow_pos C.L_pos _)]
  rw [← CyclicArc.card_places, InsertionGroup.traversals_eq_placeTraversals, hside]
  exact (card_le_card (W.2.places_subset_of_mem hI)).trans
    (card_le_mul_card_placeTraversals (pow_pos C.L_pos _) _)

/-! ### `lem:cube-set-sizes`(i): the body -/

/-- The sites of the cubes of a touch-connected domain are within `#X_W` sides of the grid of the
group of each other. -/
theorem dinfDiam_unionSites_domain_le (hX : IsTouchConn W.2.domain) :
    dinfDiam ((C.groupGrid hk W.1).unionSites W.2.domain) ≤
      #W.2.domain * (C.groupGrid hk W.1).side :=
  hX.dinfDiam_unionSites_le

/-- **The reach of a group with a touch-connected domain**: `d(W) ≤ #X_W M L^j + 16 M` in fine
units, for a group made at the step `j`. -/
theorem reach_le (hX : IsTouchConn W.2.domain) :
    W.reach ≤ #W.2.domain * (C.groupGrid hk W.1).side + 16 * C.M := by
  refine dinfDiam_siteNbhd_le.trans ?_
  have := W.dinfDiam_unionSites_domain_le hX
  omega

/-- **[WL] `eq:member-cube-set`, the first bound**: a group of the step `k` with a touch-connected
domain has `d(W) ≤ (σ̂(W) + 1) M / L` in the units of the scale `k + 1`, `d(W) ≤ (σ̂(W) + 1) M L^k`
in fine units, if `16 ≤ L`. -/
theorem reach_le_size (hX : IsTouchConn W.2.domain) (hL : 16 ≤ C.L) :
    (W.reach : ℝ) ≤ (W.2.geomSize C.M + 1) * C.M * C.L ^ k := by
  have hj : (W.1 : ℕ) + 1 ≤ k := W.1.isLt
  have hside : (C.groupGrid hk W.1).side ≤ C.M * C.L ^ k := by
    rw [CubeSystem.pi_side]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos hj)
  have h16 : 16 ≤ C.L ^ k :=
    hL.trans (Nat.le_self_pow (by omega) _)
  have h := W.reach_le hX
  have hN : (#W.2.domain : ℝ) ≤ W.2.geomSize C.M := W.2.card_domain_le_geomSize C.M
  have hnat : W.reach ≤ (#W.2.domain + 1) * (C.M * C.L ^ k) := by
    calc W.reach ≤ #W.2.domain * (C.M * C.L ^ k) + 16 * C.M :=
          h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hside) _)
      _ ≤ #W.2.domain * (C.M * C.L ^ k) + C.M * C.L ^ k := by
          rw [mul_comm 16]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h16) _
      _ = (#W.2.domain + 1) * (C.M * C.L ^ k) := by ring
  calc (W.reach : ℝ) ≤ ((#W.2.domain + 1) * (C.M * C.L ^ k) : ℕ) := by exact_mod_cast hnat
    _ = (#W.2.domain + 1) * C.M * C.L ^ k := by push_cast; ring
    _ ≤ (W.2.geomSize C.M + 1) * C.M * C.L ^ k := by gcongr

/-- **The cubes of `π_{k+1}` which meet the body meet the domain** (as closed cubes): for a group
made at the step `j ≤ k`, if `8 ≤ L`, they lie in `meet π_j π_{k+1} X_W`. -/
theorem meeting_body_subset_meet (hk' : k + 1 ≤ C.k) (hL : 8 ≤ C.L) :
    (C.pi (k + 1) hk').meeting W.body ⊆
      meet (C.groupGrid hk W.1) (C.pi (k + 1) hk') W.2.domain := by
  intro Q hQ
  obtain ⟨x, hx, rfl⟩ := mem_meeting_iff_exists_cubeOf_eq.1 hQ
  have hdvd := C.pi_side_dvd_pi_of_le (j := (W.1 : ℕ) + 1) (i := k + 1) (by omega) hk'
  have h8 : 8 * C.M ≤ (C.groupGrid hk W.1).side := by
    rw [CubeSystem.pi_side, mul_comm]
    exact Nat.mul_le_mul_left _ (hL.trans (Nat.le_self_pow (by omega) _))
  rw [← parent_cubeOf hdvd]
  exact mem_image_of_mem _ (W.2.cubeOf_mem_enlarge_of_mem_dependenceSet h8 hx)

/-- **[WL] `lem:cube-set-sizes`(i), the cubes of the body**: the body of a group of the step `k`
with a touch-connected domain meets at most `625 (1 + #X_W / L)` cubes of `π_{k+1}`,
`L #𝒬 ≤ 625 (L + #X_W)`, if `8 ≤ L`.  This is sharper than [WL]'s `625 (1 + 81 N_W / L)`, the
body being read on the sites (see the implementation notes). -/
theorem mul_card_meeting_body_le (hk' : k + 1 ≤ C.k) (hL : 8 ≤ C.L)
    (hX : IsTouchConn W.2.domain) :
    C.L * #((C.pi (k + 1) hk').meeting W.body) ≤ 625 * (C.L + #W.2.domain) :=
  (Nat.mul_le_mul_left _ (card_le_card (W.meeting_body_subset_meet hk' hL))).trans
    (CubeSystem.mul_card_meet_le_of_isTouchConn (j := (W.1 : ℕ) + 1) (by omega) hk' hX)

/-! ### `lem:cube-set-sizes`(i) -/

/-- **[WL] `lem:cube-set-sizes`(i), the number** (`eq:member-cube-set`, the second bound): for a
group of the step `k` with a touch-connected domain and the loops of the term read at the step
`k + 1` (`IsStepLoops`, with segments and distances of at least `L² M` bonds of that step and the
chord–arc bound `Λ`, so that `Λ ≥ 2`), if `L ≥ 81 Λ`, then `s(W) ≤ 3000 Λ + 3 · 10⁴ Λ σ̂(W) / L`,
the cube set on `π_{k+1}` and the traversals of `L^{k+1}` fine bonds, with the geometric count
`σ̂(W) = #_j(X_W) + n_j(W)/M`, which [WL] bounds by `u_⋆ σ(W)` (see the implementation notes). -/
theorem cubeSize_le [Finite κ] (hk' : k + 1 ≤ C.k) {m : ℕ} [NeZero m]
    {h : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m} {Λ : ℝ}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m h ℓ Λ (C.L ^ 2 * C.M)) (hX : IsTouchConn W.2.domain)
    (hL : 81 * Λ ≤ C.L) :
    W.cubeSize (C.pi (k + 1) hk') (C.L ^ (k + 1)) Λ ≤
      3000 * Λ + 3 * 10 ^ 4 * Λ * W.2.geomSize C.M / C.L := by
  have := Fintype.ofFinite κ
  have := W.2.nonempty_index
  have hΛ := hγ.two_le
  set g := C.pi (k + 1) hk'
  set σ := W.2.geomSize C.M
  have hL0 : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  have hM1 : (1 : ℝ) ≤ C.M := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne'
  have hL162 : (162 : ℝ) ≤ C.L := by linarith
  have hLn : 162 ≤ C.L := by exact_mod_cast hL162
  have hσ1 : 1 ≤ σ := W.2.one_le_geomSize C.M
  have hM0 : 0 < C.M := pow_pos C.L_pos _
  -- the cubes which meet the body
  have hQ : (#(g.meeting W.body) : ℝ) ≤ 625 + 625 * (σ / C.L) := by
    have h := W.mul_card_meeting_body_le hk' (by omega) hX
    have hN : (#W.2.domain : ℝ) ≤ σ :=
      le_add_of_nonneg_right (by positivity)
    have h' : (C.L : ℝ) * #(g.meeting W.body) ≤ 625 * (C.L + σ) := by
      calc (C.L : ℝ) * #(g.meeting W.body) ≤ 625 * (C.L + #W.2.domain) := by exact_mod_cast h
        _ ≤ 625 * (C.L + σ) := by gcongr
    rw [show (625 : ℝ) + 625 * (σ / C.L) = 625 * (C.L + σ) / C.L by field_simp,
      le_div_iff₀ hL0]
    linarith
  have hu : 0 ≤ σ / C.L := by positivity
  have hΛu : 2 * (σ / C.L) ≤ Λ * (σ / C.L) := mul_le_mul_of_nonneg_right hΛ hu
  have hside : g.side = C.M * C.L ^ (k + 1) := CubeSystem.pi_side _
  rw [cubeSize, show 3 * 10 ^ 4 * Λ * σ / C.L = 30000 * (Λ * (σ / C.L)) by ring]
  by_cases hW : W.2.IsCross
  · -- a cross group: its window is its intervals, which lie in the body
    have hwin : W.window Λ = W.2.places := W.windowPlaces_of_isCross hW _
    have hsub : placeCubes g γ W.2.places ⊆ g.meeting W.body := by
      intro Δ hΔ
      obtain ⟨q, hq, hΔ⟩ := mem_biUnion.1 hΔ
      exact W.2.bondCubes_subset_meeting_dependenceSet g hq _ hΔ
    have hK : W.cubeSet g Λ = g.meeting W.body := by
      rw [cubeSet, hwin, union_eq_left.2 hsub]
    have hMa : C.M + 2 ≤ C.L ^ 2 * C.M := by
      have : 4 ≤ C.L ^ 2 := by nlinarith
      have : 1 ≤ C.M := by exact_mod_cast hM1
      nlinarith
    have hT : (#(W.windowTraversals (C.L ^ (k + 1)) Λ) : ℝ) ≤
        #(g.meeting W.body) * (4 * Λ * C.M) := by
      calc (#(W.windowTraversals (C.L ^ (k + 1)) Λ) : ℝ)
          ≤ #((g.meeting W.body).biUnion (traversalsMeeting g γ (C.L ^ (k + 1)))) := by
            rw [windowTraversals, hwin]
            exact_mod_cast card_le_card (placeTraversals_subset_biUnion hsub)
        _ ≤ _ := hγ.card_biUnion_traversalsMeeting_le hside hM0 hMa _
    rw [hK]
    calc (#(g.meeting W.body) : ℝ) + #(W.windowTraversals (C.L ^ (k + 1)) Λ) / C.M
        ≤ #(g.meeting W.body) + #(g.meeting W.body) * (4 * Λ * C.M) / C.M := by gcongr
      _ = #(g.meeting W.body) * (1 + 4 * Λ) := by field_simp
      _ ≤ (625 + 625 * (σ / C.L)) * (1 + 4 * Λ) := by gcongr
      _ ≤ 3000 * Λ + 30000 * (Λ * (σ / C.L)) := by nlinarith
  · -- a group on a loop: its window is its arc extended at each end
    obtain ⟨I, hI⟩ := W.2.exists_intervals_eq_singleton hW
    set A := I.2.extend ⌊2 * Λ * W.reach⌋₊
    have hwin : W.window Λ = CyclicArc.places ⟨I.1, A⟩ :=
      W.windowPlaces_of_intervals_eq_singleton hW hI _
    have hLk : (0 : ℝ) < C.L ^ k := by positivity
    set X := (A.len : ℝ) / (C.M * C.L ^ (k + 1))
    -- the length of the window
    have hXle : X ≤ σ / C.L + 4 * (Λ * (σ / C.L)) + 4 * (Λ / C.L) := by
      have hI' : (I.2.len : ℝ) ≤ C.L ^ k * (C.M * σ) := by
        have h1 := W.len_le_of_mem_intervals (hI ▸ mem_singleton_self I)
        have h2 : C.L ^ ((W.1 : ℕ) + 1) ≤ C.L ^ k := Nat.pow_le_pow_right C.L_pos W.1.isLt
        have h3 : (#(W.2.traversals C.M) : ℝ) ≤ C.M * σ := by
          have : (#(W.2.traversals C.M) : ℝ) / C.M ≤ σ :=
            le_add_of_nonneg_left (by positivity)
          rwa [div_le_iff₀ (by positivity), mul_comm] at this
        calc (I.2.len : ℝ) ≤ (C.L ^ ((W.1 : ℕ) + 1) : ℕ) * (#(W.2.traversals C.M) : ℝ) := by
              exact_mod_cast h1
          _ ≤ C.L ^ k * (C.M * σ) := by
              gcongr
              exact_mod_cast h2
      have he : (⌊2 * Λ * W.reach⌋₊ : ℝ) ≤ 2 * Λ * ((σ + 1) * C.M * C.L ^ k) := by
        refine (Nat.floor_le (by positivity)).trans ?_
        gcongr
        exact W.reach_le_size hX (by omega)
      have hA : (A.len : ℝ) ≤ C.M * C.L ^ k * (σ + 4 * Λ * (σ + 1)) := by
        have : (A.len : ℝ) ≤ I.2.len + 2 * ⌊2 * Λ * W.reach⌋₊ := by
          exact_mod_cast CyclicArc.len_extend_le _ _
        nlinarith
      rw [div_le_iff₀ (by positivity)]
      calc (A.len : ℝ) ≤ C.M * C.L ^ k * (σ + 4 * Λ * (σ + 1)) := hA
        _ = _ := by field_simp; ring
    have hM2 : 2 ≤ C.M := (show 2 ≤ C.L from C.one_lt_L).trans
      (Nat.le_self_pow (by have := C.eM₂_add_two_le; omega : C.eM ≠ 0) _)
    obtain ⟨hK, hT⟩ := hγ.card_placeCubes_and_traversals_le hside hM2
      (Nat.mul_le_mul_right _ (by nlinarith)) I.1 A
    rw [← hwin, hside, Nat.cast_mul, Nat.cast_pow] at hK hT
    have hU : (#(W.cubeSet g Λ) : ℝ) ≤ #(g.meeting W.body) + #(placeCubes g γ (W.window Λ)) := by
      exact_mod_cast card_union_le _ _
    rw [windowTraversals]
    have hv : Λ / C.L ≤ 1 / 81 := by
      rw [div_le_div_iff₀ hL0 (by norm_num)]
      linarith
    linarith

/-- **[WL] `lem:cube-set-sizes`(i), the last statement**: every cube of the cube set of a group of
the step `k` lies within `max(ext(W) M + 1, 2 Λ (σ̂(W) + 1) M)` of a traversal of the step `k` in an
interval of the group, in the units of the scale `k` (`L^k` fine bonds), under the hypotheses of
`cubeSize_le`.  The distance is that of a site of the cube and a site of the traversal, which is
at least the distance of the closed sets of [WL].  A cube which meets the body lies within
`ext(W) M L^j` of every traversal of the step `j` of `W`, because the comparison regions contain
the body (`InsertionGroup.dependenceSet_subset_comparisonRegion`); a cube which meets the window
of a group on a loop lies within `⌊2 Λ d(W)⌋` fine bonds of an end of a bond of its arc
(`IsStepLoops.exists_dinf_le_of_mem_placeCubes_extend`); and a cube which meets a bond of a cross
group contains an end of the bond. -/
theorem exists_traversal_near_of_mem_cubeSet [Finite κ] (hk' : k + 1 ≤ C.k) {m : ℕ} [NeZero m]
    {h : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m} {Λ : ℝ}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m h ℓ Λ (C.L ^ 2 * C.M)) (hX : IsTouchConn W.2.domain)
    (hL : 81 * Λ ≤ C.L) {Δ : (C.pi (k + 1) hk').Idx}
    (hΔ : Δ ∈ W.cubeSet (C.pi (k + 1) hk') Λ) :
    ∃ 𝔫 ∈ W.2.traversalsAt (C.L ^ k), ∃ x ∈ (C.pi (k + 1) hk').sites Δ,
      ∃ y ∈ traversalSites γ (C.L ^ k) 𝔫,
        (dinf x y : ℝ) ≤
          max (W.extent * C.M + 1) (2 * Λ * (W.2.geomSize C.M + 1) * C.M) * C.L ^ k := by
  classical
  have := W.2.nonempty_index
  have hΛ := hγ.two_le
  set D := max (W.extent * C.M + 1) (2 * Λ * (W.2.geomSize C.M + 1) * C.M) * C.L ^ k
  have hLk : (0 : ℝ) < C.L ^ k := by have := C.L_pos; positivity
  have hext : 0 ≤ W.extent := InsertionGroup.extent_nonneg _ _ _
  have hD : (W.extent * C.M + 1) * C.L ^ k ≤ D :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hLk.le
  -- the ends of a bond at a place of the group are sites of a traversal of the step `k`
  have hplace : ∀ p ∈ W.2.places,
      ∀ y ∈ ({((γ p.1).get p.2).site, ((γ p.1).get p.2).plus} : Finset (Site C.size)),
        (p.1, (p.2 : ℕ) / C.L ^ k) ∈ W.2.traversalsAt (C.L ^ k) ∧
          y ∈ traversalSites γ (C.L ^ k) (p.1, (p.2 : ℕ) / C.L ^ k) :=
    fun p hp y hy ↦ ⟨mem_image_of_mem _ hp, mem_biUnion.2 ⟨p.2, mem_filter.2 ⟨mem_univ _, rfl⟩, hy⟩⟩
  rcases mem_union.1 hΔ with hB | hw
  · -- a cube which meets the body: the body lies in the comparison regions
    obtain ⟨x, hx, rfl⟩ := mem_meeting_iff_exists_cubeOf_eq.1 hB
    obtain ⟨p, hp⟩ := W.2.places_nonempty
    set s₀ := (C.groupGrid hk W.1).side / C.M
    have hs₀ : s₀ = C.L ^ ((W.1 : ℕ) + 1) := (termGroupScale_eq_side_div W).symm
    have hs₀0 : 0 < s₀ := hs₀ ▸ pow_pos C.L_pos _
    have hM0 : 0 < C.M := pow_pos C.L_pos _
    have hdvd : s₀ ∣ C.L ^ k := hs₀ ▸ pow_dvd_pow _ W.1.isLt
    set 𝔪 := (p.1, (p.2 : ℕ) / s₀)
    have h𝔪 : 𝔪 ∈ W.2.traversals C.M := mem_image_of_mem _ hp
    have hbody : W.body ⊆ W.2.comparisonRegion C.M (boxConstant * C.M) 𝔪 :=
      W.2.dependenceSet_subset_comparisonRegion h𝔪 (by unfold boxConstant; positivity)
        (calc 8 * C.M ≤ 2916 * C.M * 1 := by omega
          _ ≤ boxConstant * C.M * s₀ := Nat.mul_le_mul_left _ hs₀0)
    obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 (W.2.extentRadius_spec h𝔪
      (mem_union_right _ (mem_biUnion.2 ⟨𝔪, h𝔪, hbody hx⟩)))
    have hlies : TraversalLiesIn s₀ (C.L ^ k) 𝔪 (𝔪.1, 𝔪.2 * s₀ / C.L ^ k) := ⟨rfl, rfl⟩
    refine ⟨_, W.2.mem_traversalsAt_of_liesIn hs₀0 hdvd h𝔪 hlies, x, mem_sites_cubeOf x, y,
      traversalSites_subset_of_liesIn γ hs₀0 hdvd hlies hy, ?_⟩
    -- the extent radius is `ext(W) M L^j ≤ ext(W) M L^k`
    have hρ : (W.2.extentRadius C.M (boxConstant * C.M) : ℝ) = W.extent * C.M * s₀ := by
      have h0 : ((C.M * s₀ : ℕ) : ℝ) ≠ 0 := by
        have := Nat.mul_pos hM0 hs₀0
        positivity
      rw [extent, InsertionGroup.extent, mul_assoc, show (C.M : ℝ) * s₀ = (C.M * s₀ : ℕ) by
        push_cast; ring, div_mul_cancel₀ _ h0]
    have hs₀k : (s₀ : ℝ) ≤ C.L ^ k := by
      rw [hs₀]; exact_mod_cast Nat.pow_le_pow_right C.L_pos W.1.isLt
    calc (dinf x y : ℝ) ≤ W.2.extentRadius C.M (boxConstant * C.M) := by exact_mod_cast hxy
      _ = W.extent * C.M * s₀ := hρ
      _ ≤ W.extent * C.M * C.L ^ k := by gcongr
      _ ≤ (W.extent * C.M + 1) * C.L ^ k := by nlinarith
      _ ≤ D := hD
  · by_cases hW : W.2.IsCross
    · -- a cross group: the cube contains an end of a bond of an interval
      rw [window, windowPlaces_of_isCross W hW] at hw
      obtain ⟨q, hq, hΔ⟩ := mem_biUnion.1 hw
      obtain ⟨y, hy, rfl⟩ : ∃ y ∈ ({((γ q.1).get q.2).site, ((γ q.1).get q.2).plus} :
          Finset (Site C.size)), (C.pi (k + 1) hk').cubeOf y = Δ := by
        rcases mem_bondCubes.1 hΔ with h | h
        · exact ⟨_, mem_insert_self _ _, h.symm⟩
        · exact ⟨_, mem_insert_of_mem (mem_singleton_self _), h.symm⟩
      refine ⟨_, (hplace q hq y hy).1, y, mem_sites_cubeOf y, y, (hplace q hq y hy).2, ?_⟩
      rw [dinf_self, Nat.cast_zero]
      exact (by positivity : (0 : ℝ) ≤ (W.extent * C.M + 1) * C.L ^ k).trans hD
    · -- a group on a loop: the cube lies within `2 Λ d(W)` of the arc
      obtain ⟨I, hI⟩ := W.2.exists_intervals_eq_singleton hW
      have hIm : I ∈ W.2.intervals := hI ▸ mem_singleton_self I
      rw [window, windowPlaces_of_intervals_eq_singleton W hW hI] at hw
      obtain ⟨p, hp, x, hx, y, hy, hxy⟩ :=
        hγ.exists_dinf_le_of_mem_placeCubes_extend _ I.1 (W.2.len_pos I hIm) _ hw
      have hp' : (⟨I.1, p⟩ : Σ c, Fin (γ c).length) ∈ W.2.places :=
        W.2.places_subset_of_mem hIm (CyclicArc.mem_places_mk.2 hp)
      refine ⟨_, (hplace _ hp' y hy).1, x, hx, y, (hplace _ hp' y hy).2, ?_⟩
      have hL16 : 16 ≤ C.L := by
        have : (16 : ℝ) ≤ C.L := by linarith
        exact_mod_cast this
      calc (dinf x y : ℝ) ≤ ⌊2 * Λ * W.reach⌋₊ := by exact_mod_cast hxy
        _ ≤ 2 * Λ * W.reach := Nat.floor_le (by positivity)
        _ ≤ 2 * Λ * ((W.2.geomSize C.M + 1) * C.M * C.L ^ k) := by
            gcongr
            exact W.reach_le_size hX hL16
        _ = 2 * Λ * (W.2.geomSize C.M + 1) * C.M * C.L ^ k := by ring
        _ ≤ D := mul_le_mul_of_nonneg_right (le_max_right _ _) hLk.le

end TermGroup

end CoreLean.WilsonLoop
