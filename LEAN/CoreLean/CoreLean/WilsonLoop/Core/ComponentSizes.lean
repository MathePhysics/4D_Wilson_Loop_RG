module

public import CoreLean.WilsonLoop.Core.CubeBoxCard
public import CoreLean.WilsonLoop.Core.CubeRadii
public import CoreLean.WilsonLoop.Core.TouchConnected

/-!
# Boxes covering a union of closed cubes

## Main definitions

* `Cubes.ComponentBox`, `Cubes.CoversPoints` and `Cubes.boxCount` give the boxes, coverings
  and minimum `D_j` of the Core, in units of the side of a grid cube.
* `CubeSystem.IsSmallComponent` and `CubeSystem.IsBigComponent` use the cutoff `σ_j`.
* `CubeGrid.componentStep` takes the meeting cubes of the next grid and adds ten layers.

## Main statements

* `Cubes.exists_boxCover` realizes the minimum by boxes with grid corners.
* `Cubes.card_le_mul_boxCount`, `Cubes.IsTouchConn.isSmall_of_boxCount_le_two` and
  `Cubes.IsSmall.boxCount_le` give the three size comparisons.

## Implementation notes

Take the lower corner of cube zero as origin. A point of the closed cube indexed by `z`
has coordinates `z + u` modulo the period `m`, with all four coordinates of `u` in `[0,1]`.
In a finite covering, test a point just inside the upper corner of each cube. Rounding
all box origins down then covers every whole cube. This works also across the seams of
the torus, so the comparisons need no lower bound on the period.

## References

Core, `def:component-weight`(ii), `def:component-sizes`(ii)–(iii), `lem:component-sizes`(ii).
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

namespace Cubes

/-- A box of order `j` (Core, `def:component-sizes`(ii)) on a grid of `m` cubes per side.
Its lower corner in units of `s_j` is an arbitrary real position modulo `m`, written as its
integer part and a fractional part in each direction. -/
structure ComponentBox (m : ℕ) where
  corner : Fin 4 → ZMod m
  offset : Fin 4 → Set.Ico (0 : ℝ) 1

variable {m : ℕ}

/-- Pointwise coverage (Core, `def:component-sizes`(ii)). The integer `d` lifts the difference
of grid indices in each direction, so the inequalities test membership in the image of a
closed interval of length 50. The covering box may depend on the point of the cube. -/
def CoversPoints (Z : Finset (Fin 4 → ZMod m)) (B : Finset (ComponentBox m)) : Prop :=
  ∀ z ∈ Z, ∀ u : Fin 4 → Set.Icc (0 : ℝ) 1, ∃ b ∈ B, ∀ μ, ∃ d : ℤ,
    z μ = b.corner μ + d ∧ (b.offset μ : ℝ) ≤ d + (u μ : ℝ) ∧
      (d : ℝ) + (u μ : ℝ) ≤ (b.offset μ : ℝ) + 50

/-- The least cardinality of a pointwise cover, `D_j(Z)` (Core, `def:component-sizes`(ii)).
We extend it to arbitrary unions, with value zero at the empty union. -/
noncomputable def boxCount (Z : Finset (Fin 4 → ZMod m)) : ℕ :=
  sInf {k | ∃ B, CoversPoints Z B ∧ #B = k}

variable {Z A : Finset (Fin 4 → ZMod m)}

/-- A cover by aligned boxes of fifty cubes per side bounds the pointwise minimum
(Core, `def:component-sizes`(ii)). -/
theorem boxCount_le_of_cover [NeZero m] (h : ∀ z ∈ Z, ∃ a ∈ A, z ∈ box a fun _ ↦ 50) :
    boxCount Z ≤ #A := by
  classical
  let f : (Fin 4 → ZMod m) → ComponentBox m := fun a ↦ ⟨a, fun _ ↦ ⟨0, le_rfl, zero_lt_one⟩⟩
  refine le_trans (b := #(A.image f)) (Nat.sInf_le ⟨_, ?_, rfl⟩) card_image_le
  intro z hz u
  obtain ⟨a, ha, hza⟩ := h z hz
  refine ⟨_, mem_image_of_mem f ha, fun μ ↦ ?_⟩
  obtain ⟨d, hd, hd', he⟩ := mem_arc_iff_exists_int.1 (mem_box.1 hza μ)
  have h₀ : (0 : ℝ) ≤ d := by exact_mod_cast hd
  have h₁ : (d : ℝ) ≤ 49 := by exact_mod_cast (show d ≤ 49 by omega)
  exact ⟨d, he, add_nonneg h₀ (u μ).property.1, by
    change (d : ℝ) + (u μ : ℝ) ≤ 0 + 50
    linarith [(u μ).property.2]⟩

/-- There is a minimum pointwise cover (Core, `def:component-sizes`(ii)). One aligned box
starting at each cube always suffices. -/
theorem exists_min_cover (Z : Finset (Fin 4 → ZMod m)) :
    ∃ B, CoversPoints Z B ∧ #B = boxCount Z := by
  classical
  let f : (Fin 4 → ZMod m) → ComponentBox m := fun a ↦ ⟨a, fun _ ↦ ⟨0, le_rfl, zero_lt_one⟩⟩
  refine Nat.sInf_mem (s := {k | ∃ B, CoversPoints Z B ∧ #B = k})
    ⟨_, Z.image f, ?_, rfl⟩
  intro z hz u
  refine ⟨_, mem_image_of_mem f hz, fun μ ↦ ⟨0, by simp [f], ?_, ?_⟩⟩
  · simpa [f] using (u μ).property.1
  · simpa [f] using (u μ).property.2.trans (show (1 : ℝ) ≤ 50 by norm_num)

/-- Test just below the upper face, beyond every fractional offset. -/
private theorem exists_test_offset (B : Finset (ComponentBox m)) (μ : Fin 4) :
    ∃ u : Set.Icc (0 : ℝ) 1, (u : ℝ) < 1 ∧ ∀ b ∈ B, (b.offset μ : ℝ) < (u : ℝ) := by
  classical
  let T := insert (0 : ℝ) (B.image fun b ↦ (b.offset μ : ℝ))
  have h0 : (0 : ℝ) ∈ T := mem_insert_self _ _
  have hT : T.Nonempty := ⟨_, h0⟩
  have hp : T.max' hT < 1 := by
    rcases mem_insert.1 (T.max'_mem hT) with h | h
    · rw [h]; exact zero_lt_one
    · obtain ⟨b, _, he⟩ := mem_image.1 h
      exact he ▸ (b.offset μ).property.2
  obtain ⟨u, hu, hu'⟩ := exists_between hp
  exact ⟨⟨u, (T.le_max' _ h0).trans hu.le, hu'.le⟩, hu', fun b hb ↦
    lt_of_le_of_lt (T.le_max' _ (mem_insert_of_mem
      (mem_image_of_mem (fun b ↦ (b.offset μ : ℝ)) hb))) hu⟩

variable [NeZero m]

/-- **Rounding a minimum cover down to grid corners** (Core, `def:component-sizes`(ii)).
The same number of aligned boxes covers the cubes even if the original boxes split them. -/
theorem exists_boxCover (Z : Finset (Fin 4 → ZMod m)) :
    ∃ A : Finset (Fin 4 → ZMod m), #A = boxCount Z ∧
      ∀ z ∈ Z, ∃ a ∈ A, z ∈ box a fun _ ↦ 50 := by
  obtain ⟨B, hc, hB⟩ := exists_min_cover Z
  choose u hu hlarge using exists_test_offset B
  have h : ∀ z ∈ Z, ∃ a ∈ B.image ComponentBox.corner, z ∈ box a fun _ ↦ 50 := by
    intro z hz
    obtain ⟨b, hb, hbu⟩ := hc z hz u
    refine ⟨_, mem_image_of_mem ComponentBox.corner hb, mem_box.2 fun μ ↦ ?_⟩
    obtain ⟨d, he, hlo, hhi⟩ := hbu μ
    have hl : (-1 : ℝ) < d := by linarith [(b.offset μ).property.1, hu μ]
    have hr : (d : ℝ) < 50 := by linarith [hlarge μ b hb]
    have hl' : (-1 : ℤ) < d := by exact_mod_cast hl
    exact mem_arc_iff_exists_int.2 ⟨d, by omega, by exact_mod_cast hr, he⟩
  exact ⟨_, le_antisymm (card_image_le.trans_eq hB) (boxCount_le_of_cover h), h⟩

/-- An empty union needs no boxes (Core, `def:component-sizes`(ii)). -/
@[simp] theorem boxCount_empty : boxCount (∅ : Finset (Fin 4 → ZMod m)) = 0 :=
  Nat.eq_zero_of_le_zero (boxCount_le_of_cover (A := ∅) (by simp))

/-- A single cube needs exactly one box (Core, `def:component-sizes`(ii)). -/
@[simp] theorem boxCount_singleton (z : Fin 4 → ZMod m) : boxCount {z} = 1 := by
  obtain ⟨A, hA, h⟩ := exists_boxCover {z}
  obtain ⟨a, ha, hza⟩ := h z (mem_singleton_self _)
  refine le_antisymm ?_ (hA ▸ card_pos.2 ⟨a, ha⟩)
  simpa using boxCount_le_of_cover (A := {a}) (Z := {z}) (by simpa using hza)

/-- **Number of cubes** (Core, `lem:component-sizes`(ii)). Rounding gives even `50^4`
per box, without connectedness or a restriction on the period. -/
theorem card_le_mul_boxCount (Z : Finset (Fin 4 → ZMod m)) :
    #Z ≤ 52 ^ 4 * boxCount Z := by
  obtain ⟨A, hA, h⟩ := exists_boxCover Z
  calc
    #Z ≤ #(A.biUnion fun a ↦ box a fun _ ↦ 50) :=
      card_le_card fun z hz ↦ mem_biUnion.2 (h z hz)
    _ ≤ ∑ a ∈ A, #(box a fun _ ↦ 50) := card_biUnion_le
    _ ≤ ∑ _ ∈ A, 52 ^ 4 := sum_le_sum fun a _ ↦ by
      refine (card_box_le a _).trans ?_
      norm_num
    _ = _ := by rw [sum_const, smul_eq_mul, hA, mul_comm]

/-- The two radius-49 neighbourhoods of touching cubes fit in a cube of side 100
(Core, `lem:component-sizes`(ii)). -/
private theorem isSmall_of_near_touch {x y : Fin 4 → ZMod m} (hxy : Touch x y)
    (h : ∀ z ∈ Z, Near 49 z x ∨ Near 49 z y) : IsSmall 100 Z := by
  choose e he hye using fun μ ↦ cd_sub_le_iff.1 (near_iff'.1 hxy μ)
  refine isSmall_iff_exists_subset_box.2
    ⟨fun μ ↦ x μ + ((min 0 (e μ) - 49 : ℤ) : ZMod m), fun z hz ↦ mem_box.2 fun μ ↦ ?_⟩
  have := he μ
  apply mem_arc_iff_exists_int.2
  rcases h z hz with hx | hy
  · obtain ⟨d, hd, hd'⟩ := cd_sub_le_iff.1 (near_iff.1 hx μ)
    refine ⟨d - (min 0 (e μ) - 49), by omega, by omega, ?_⟩
    rw [hd', Int.cast_sub d]
    abel
  · obtain ⟨d, hd, hd'⟩ := cd_sub_le_iff.1 (near_iff.1 hy μ)
    refine ⟨e μ + d - (min 0 (e μ) - 49), by omega, by omega, ?_⟩
    rw [hd', hye, Int.cast_sub (e μ + d), Int.cast_add]
    abel

/-- **Two boxes suffice only for a set in a grid cube of side 100** (Core,
`lem:component-sizes`(ii)). In the touching graph the two aligned boxes either touch
or are separated, in which case just one contains the connected union. -/
theorem IsTouchConn.isSmall_of_boxCount_le_two (hZ : IsTouchConn Z) (hD : boxCount Z ≤ 2) :
    IsSmall 100 Z := by
  obtain ⟨A, hA, h⟩ := exists_boxCover Z
  have hp : ∃ a b, A ⊆ {a, b} := by
    rcases Nat.eq_or_lt_of_le (hA.trans_le hD) with h2 | h1
    · obtain ⟨a, b, _, rfl⟩ := card_eq_two.1 h2
      exact ⟨a, b, Subset.rfl⟩
    · obtain ⟨a, ha⟩ := card_le_one_iff_subset_singleton.1 (Nat.le_of_lt_succ h1)
      exact ⟨a, a, ha.trans (subset_insert _ _)⟩
  obtain ⟨a, b, hab⟩ := hp
  let X := box a fun _ ↦ 50
  let Y := box b fun _ ↦ 50
  have hsub : (Z : Set _) ⊆ (↑X ∪ ↑Y : Set (Fin 4 → ZMod m)) := by
    intro z hz
    obtain ⟨c, hc, hzc⟩ := h z hz
    rcases mem_insert.1 (hab hc) with rfl | hc
    · exact Or.inl hzc
    · rw [mem_singleton.1 hc] at hzc
      exact Or.inr hzc
  by_cases ht : ∃ x ∈ X, ∃ y ∈ Y, Touch x y
  · obtain ⟨x, hx, y, hy, hxy⟩ := ht
    exact isSmall_of_near_touch hxy fun _ hz ↦ (hsub hz).imp
      (fun h ↦ near_of_mem_box (fun _ ↦ le_rfl) h hx)
      (fun h ↦ near_of_mem_box (fun _ ↦ le_rfl) h hy)
  have hs : (touchGraph m).Separated (X : Set _) (Y : Set _) :=
    fun x hx y hy ↦ ⟨fun he ↦ ht ⟨x, hx, y, hy, he ▸ near_refl _ _⟩,
      fun hadj ↦ ht ⟨x, hx, y, hy, (touchGraph_adj.1 hadj).2⟩⟩
  rcases hs.subset_or_subset hZ hsub with hx | hy
  · exact fun μ ↦ (arcLen_proj_le (show Z ⊆ X from hx) μ).trans (by norm_num)
  · exact fun μ ↦ (arcLen_proj_le (show Z ⊆ Y from hy) μ).trans (by norm_num)

/-- **Halving in each direction** (Core, `lem:component-sizes`(ii)). No connectivity
or bound on the period is needed. -/
theorem IsSmall.boxCount_le (hZ : IsSmall 100 Z) : boxCount Z ≤ 16 := by
  obtain ⟨a, ha⟩ := isSmall_iff_exists_subset_box.1 hZ
  let f : (Fin 4 → Bool) → Fin 4 → ZMod m := fun e μ ↦
    if e μ then a μ + 50 else a μ
  refine le_trans (b := #(univ.image f)) (boxCount_le_of_cover ?_)
    (card_image_le.trans (by simp))
  intro z hz
  choose d hd hd' he using fun μ ↦ mem_arc_iff_exists_int.1 (mem_box.1 (ha hz) μ)
  refine ⟨_, mem_image_of_mem f (mem_univ (fun μ ↦ decide (50 ≤ d μ))),
    mem_box.2 fun μ ↦ mem_arc_iff_exists_int.2 ?_⟩
  have := hd μ
  have := hd' μ
  by_cases hl : 50 ≤ d μ
  · refine ⟨d μ - 50, by omega, by omega, ?_⟩
    simp [f, hl, he, Int.cast_sub]
  · exact ⟨d μ, hd μ, by omega, by simp [f, hl, he]⟩

end Cubes

namespace CubeSystem

variable (C : CubeSystem) {j : ℕ}

/-- Smallness in the aligned cube of side `σ_j s_j` (Core, `def:component-sizes`(ii)).
For unions of grid cubes this is the index form of `CubeSystem.InCube`, as in
`CubeSystem.inCube_iff_isSmall`. -/
def IsSmallComponent (hj : j ≤ C.k) (Z : Finset (C.r j hj).Idx) : Prop :=
  Cubes.IsSmall (C.componentSigma j) Z

/-- Bigness (Core, `def:component-sizes`(ii)). -/
def IsBigComponent (hj : j ≤ C.k) (Z : Finset (C.r j hj).Idx) : Prop :=
  ¬ C.IsSmallComponent hj Z

end CubeSystem

/-- `S(Z)` for two nested grids, in particular `𝗋_j` and `𝗋_{j+1}` (Core,
`def:component-sizes`(iii)). The meeting cubes include boundary contacts:
`meet` takes the parents of the one-layer enlargement on the fine grid. -/
def CubeGrid.componentStep {n : ℕ} [NeZero n] (g G : CubeGrid n) (Z : Finset g.Idx) :
    Finset G.Idx :=
  Cubes.enlargeIter 10 (CubeGrid.meet g G Z)

end CoreLean.WilsonLoop
