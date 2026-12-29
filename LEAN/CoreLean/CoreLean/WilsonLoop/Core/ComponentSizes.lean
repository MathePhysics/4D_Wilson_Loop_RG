module

public import CoreLean.WilsonLoop.Core.CubeBoxCard
public import CoreLean.WilsonLoop.Core.CubeRadii
public import CoreLean.WilsonLoop.Core.TouchConnected

/-!
# Boxes covering a union of closed cubes

## Main definitions

* `Cubes.RealBox`, `Cubes.CoversPoints` and `Cubes.boxCount` give the boxes, coverings
  and minimum `D_j` of the Core, in units of the side of a grid cube.
* `CubeSystem.IsSmallComponent` and `CubeSystem.IsBigComponent` use the cutoff `σ_j`.
* `CubeGrid.componentStep` takes the meeting cubes of the next grid and adds ten layers.

## Main statements

* `Cubes.coversPoints_iff` identifies coverage with inclusion in the union of real boxes
  on the torus, including for periods shorter than a box.
* `Cubes.card_le_fifty_pow_four_mul_boxCount` sharpens the count to `50^4` per box.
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

/-- The position of a box on a grid of `m` cubes per side (Core, `def:component-sizes`(ii)).
Its lower corner in units of `s_j` is an arbitrary real position modulo `m`, written as its
integer part and a fractional part in each direction. -/
structure RealBox (m : ℕ) where
  corner : Fin 4 → ZMod m
  offset : Fin 4 → Set.Ico (0 : ℝ) 1

variable {m : ℕ}

/-- The aligned box at the lower corner of cube `a` (Core, `def:component-sizes`(ii)). -/
def RealBox.ofCorner (a : Fin 4 → ZMod m) : RealBox m :=
  ⟨a, fun _ ↦ ⟨0, le_rfl, zero_lt_one⟩⟩

@[simp] theorem RealBox.ofCorner_corner (a : Fin 4 → ZMod m) : (ofCorner a).corner = a := rfl

@[simp] theorem RealBox.ofCorner_offset (a : Fin 4 → ZMod m) (μ : Fin 4) :
    ((ofCorner a).offset μ : ℝ) = 0 := rfl

/-- Pointwise coverage (Core, `def:component-sizes`(ii)). The integer `d` lifts the difference
of grid indices in each direction, so the inequalities test membership in the image of a
closed interval of length 50. The covering box may depend on the point of the cube. -/
def CoversPoints (Z : Finset (Fin 4 → ZMod m)) (B : Finset (RealBox m)) : Prop :=
  ∀ z ∈ Z, ∀ u : Fin 4 → Set.Icc (0 : ℝ) 1, ∃ b ∈ B, ∀ μ, ∃ d : ℤ,
    z μ = b.corner μ + d ∧ (b.offset μ : ℝ) ≤ d + (u μ : ℝ) ∧
      (d : ℝ) + (u μ : ℝ) ≤ (b.offset μ : ℝ) + 50

/-! ### Closed boxes on the real torus -/

/-- The image of four closed intervals of length `side * s`. The default side of `50` grid
units gives a box of order `j` at `s = s_j` (Core, `def:component-sizes`(ii)). The grid index in
`CoreLean.cube` specifies the centre. The offset starts at the lower corner of that cube,
hence the shift by half a grid unit in each coordinate. -/
def RealBox.toSet (b : RealBox m) (s : ℝ) (side : ℝ := 50) : Set (Torus s m) :=
  CoreLean.proj s m '' {x | ∀ μ, x μ ∈ Set.Icc
    (CoreLean.lift s b.corner μ + s * ((b.offset μ : ℝ) - 1 / 2))
    (CoreLean.lift s b.corner μ + s * ((b.offset μ : ℝ) - 1 / 2) + side * s)}

/-- Position in a closed cube measured from its lower corner, in grid units. -/
private noncomputable def cubePoint (s : ℝ) (z : Fin 4 → ZMod m)
    (u : Fin 4 → Set.Icc (0 : ℝ) 1) : Torus s m :=
  CoreLean.proj s m fun μ ↦ CoreLean.lift s z μ + s * ((u μ : ℝ) - 1 / 2)

/-- The local coordinates used in `CoversPoints` parametrize the entire closed cube. -/
private theorem cube_eq_range_cubePoint [NeZero m] {s : ℝ} (hs : 0 < s)
    (z : Fin 4 → ZMod m) : cube s m z = Set.range (cubePoint s z) := by
  have he : cube s m z =
      CoreLean.proj s m '' Metric.closedBall (CoreLean.lift s z) (s / 2) :=
    Contracted.Grid.cube_eq_image (g := Contracted.Grid.unitGrid s m hs) z
  rw [he]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hu (μ : Fin 4) :
        (y μ - CoreLean.lift s z μ) / s + 1 / 2 ∈ Set.Icc (0 : ℝ) 1 := by
      have h := (dist_le_pi_dist y (CoreLean.lift s z) μ).trans (Metric.mem_closedBall.1 hy)
      rw [Real.dist_eq, abs_le] at h
      rw [Set.mem_Icc, ← sub_le_iff_le_add, le_div_iff₀ hs, ← le_sub_iff_add_le, div_le_iff₀ hs]
      constructor <;> linarith
    refine ⟨fun μ ↦ ⟨_, hu μ⟩, congrArg (CoreLean.proj s m) ?_⟩
    funext μ
    dsimp only
    rw [add_sub_cancel_right, mul_div_cancel₀ _ hs.ne', add_sub_cancel]
  · rintro ⟨u, rfl⟩
    refine ⟨fun μ ↦ CoreLean.lift s z μ + s * ((u μ : ℝ) - 1 / 2), ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_pi_le_iff (by positivity)]
    intro μ
    rw [Real.dist_eq, add_sub_cancel_left, abs_le]
    constructor <;> linarith [mul_nonneg hs.le (u μ).property.1,
      mul_le_mul_of_nonneg_left (u μ).property.2 hs.le]

private theorem mem_box_interval_iff {s : ℝ} (hs : 0 < s) (x u v side : ℝ) :
    x + s * (v - 1 / 2) ∈ Set.Icc (x + s * (u - 1 / 2))
      (x + s * (u - 1 / 2) + side * s) ↔ u ≤ v ∧ v ≤ u + side := by
  rw [show x + s * (u - 1 / 2) + side * s = x + s * (u + side - 1 / 2) by ring]
  simp only [Set.mem_Icc, add_le_add_iff_left, mul_le_mul_iff_right₀ hs, sub_le_sub_iff_right]

/-- The integer differences are arbitrary lifts, so a box may wind around the torus. -/
private theorem cubePoint_mem_toSet_iff [NeZero m] {s : ℝ} (hs : 0 < s)
    (z : Fin 4 → ZMod m) (u : Fin 4 → Set.Icc (0 : ℝ) 1) (b : RealBox m) (side : ℝ) :
    cubePoint s z u ∈ b.toSet s side ↔ ∀ μ, ∃ d : ℤ,
      z μ = b.corner μ + d ∧ (b.offset μ : ℝ) ≤ d + (u μ : ℝ) ∧
      (d : ℝ) + (u μ : ℝ) ≤ (b.offset μ : ℝ) + side := by
  constructor
  · rintro ⟨x, hx, he⟩ μ
    have hp : (x μ : AddCircle (s * m)) =
        ((CoreLean.lift s z μ + s * ((u μ : ℝ) - 1 / 2) : ℝ) : AddCircle (s * m)) :=
      congrFun he μ
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at hp
    obtain ⟨k, hk⟩ := hp
    rw [zsmul_eq_mul] at hk
    let d : ℤ := ((z μ).val : ℤ) - (b.corner μ).val + k * m
    refine ⟨d, ?_, ?_⟩
    · simp [d]
    · have hd : x μ = CoreLean.lift s b.corner μ + s * (d + (u μ : ℝ) - 1 / 2) := by
        simp only [CoreLean.lift, d] at hk ⊢
        push_cast
        linear_combination -hk
      apply (mem_box_interval_iff hs (CoreLean.lift s b.corner μ) _ _ side).1
      rw [← hd]
      exact hx μ
  · intro h
    choose d hd hlo hhi using h
    refine ⟨fun μ ↦ CoreLean.lift s b.corner μ + s * (d μ + (u μ : ℝ) - 1 / 2),
      fun μ ↦ (mem_box_interval_iff hs _ _ _ side).2 ⟨hlo μ, hhi μ⟩, ?_⟩
    have he : CoreLean.centre s m z = CoreLean.proj s m
        (CoreLean.lift s b.corner + fun μ ↦ s * (d μ : ℝ)) := by
      rw [show z = b.corner + fun μ ↦ (d μ : ZMod m) from funext hd]
      exact Contracted.Grid.centre_add_int (g := Contracted.Grid.unitGrid s m hs) b.corner d
    funext μ
    simp only [cubePoint, CoreLean.proj, add_sub_assoc, mul_add, ← add_assoc]
    rw [AddCircle.coe_add]
    conv_rhs => rw [AddCircle.coe_add]
    exact congrArg (· + _) (congrFun he.symm μ)

/-- **Pointwise covers on the real torus** (Core, `def:component-sizes`(ii)).
This holds for every positive period, even when one box covers the whole torus. -/
theorem coversPoints_iff [NeZero m] {s : ℝ} (hs : 0 < s)
    {Z : Finset (Fin 4 → ZMod m)} {B : Finset (RealBox m)} :
    CoversPoints Z B ↔ cubes s m Z ⊆ ⋃ b ∈ B, b.toSet s 50 := by
  constructor
  · intro h x hx
    obtain ⟨z, hz, hzx⟩ := Set.mem_iUnion₂.1 hx
    rw [cube_eq_range_cubePoint hs] at hzx
    obtain ⟨u, rfl⟩ := hzx
    obtain ⟨b, hb, hu⟩ := h z hz u
    exact Set.mem_iUnion₂.2 ⟨b, hb, (cubePoint_mem_toSet_iff hs z u b 50).2 hu⟩
  · intro h z hz u
    have hx : cubePoint s z u ∈ cube s m z := by
      rw [cube_eq_range_cubePoint hs]
      exact Set.mem_range_self u
    obtain ⟨b, hb, hu⟩ := Set.mem_iUnion₂.1 (h (Set.mem_iUnion₂.2 ⟨z, hz, hx⟩))
    exact ⟨b, hb, (cubePoint_mem_toSet_iff hs z u b 50).1 hu⟩

/-! ### Minimum covers -/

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
  refine le_trans (b := #(A.image RealBox.ofCorner)) (Nat.sInf_le ⟨_, ?_, rfl⟩) card_image_le
  intro z hz u
  obtain ⟨a, ha, hza⟩ := h z hz
  refine ⟨_, mem_image_of_mem RealBox.ofCorner ha, fun μ ↦ ?_⟩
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
  refine Nat.sInf_mem (s := {k | ∃ B, CoversPoints Z B ∧ #B = k})
    ⟨_, Z.image RealBox.ofCorner, ?_, rfl⟩
  intro z hz u
  refine ⟨_, mem_image_of_mem RealBox.ofCorner hz, fun μ ↦ ⟨0, by simp, ?_, ?_⟩⟩
  · simpa using (u μ).property.1
  · simpa using (u μ).property.2.trans (show (1 : ℝ) ≤ 50 by norm_num)

/-- Test just below the upper face, beyond every fractional offset. -/
private theorem exists_test_offset (B : Finset (RealBox m)) (μ : Fin 4) :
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
  have h : ∀ z ∈ Z, ∃ a ∈ B.image RealBox.corner, z ∈ box a fun _ ↦ 50 := by
    intro z hz
    obtain ⟨b, hb, hbu⟩ := hc z hz u
    refine ⟨_, mem_image_of_mem RealBox.corner hb, mem_box.2 fun μ ↦ ?_⟩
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

/-- **Number of cubes per aligned box** (Core, `lem:component-sizes`(ii)). Rounding
the cover gives the sharper constant `50^4` for any union and any period. -/
theorem card_le_fifty_pow_four_mul_boxCount (Z : Finset (Fin 4 → ZMod m)) :
    #Z ≤ 50 ^ 4 * boxCount Z := by
  obtain ⟨A, hA, h⟩ := exists_boxCover Z
  calc
    #Z ≤ #(A.biUnion fun a ↦ box a fun _ ↦ 50) :=
      card_le_card fun z hz ↦ mem_biUnion.2 (h z hz)
    _ ≤ ∑ a ∈ A, #(box a fun _ ↦ 50) := card_biUnion_le
    _ ≤ ∑ _ ∈ A, 50 ^ 4 := sum_le_sum fun a _ ↦ by
      refine (card_box_le a _).trans ?_
      norm_num
    _ = _ := by rw [sum_const, smul_eq_mul, hA, mul_comm]

/-- **Number of cubes** with the constant of Core `lem:component-sizes`(ii). -/
theorem card_le_mul_boxCount (Z : Finset (Fin 4 → ZMod m)) :
    #Z ≤ 52 ^ 4 * boxCount Z :=
  (card_le_fifty_pow_four_mul_boxCount Z).trans (Nat.mul_le_mul_right _ (by norm_num))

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

/-- **Halving a grid-aligned cube of side 100** (Core, `lem:component-sizes`(ii)).
For a union of grid cubes, containment in a cube of this side is equivalent to
containment in a grid-aligned one. In each direction one can round the lower end
down to the grid since both ends of every contained grid interval are grid points. -/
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

/-- At a rare step, smallness uses 78 sides (Core, `def:component-sizes`(i)–(ii)). -/
theorem isSmallComponent_iff_of_isRareStep (hj : j < C.k) (h : C.IsRareStep j)
    (Z : Finset (C.r j hj.le).Idx) : C.IsSmallComponent hj.le Z ↔ Cubes.IsSmall 78 Z := by
  rw [IsSmallComponent, C.componentSigma_of_isRareStep hj h]

/-- At an ordinary step, smallness uses 100 sides (Core, `def:component-sizes`(i)–(ii)). -/
theorem isSmallComponent_iff_of_not_isRareStep (hj : j ≤ C.k) (h : ¬ C.IsRareStep j)
    (Z : Finset (C.r j hj).Idx) : C.IsSmallComponent hj Z ↔ Cubes.IsSmall 100 Z := by
  rw [IsSmallComponent, C.componentSigma_of_not_isRareStep h]

/-- At the last order the cutoff is always 100 (Core, `def:component-sizes`(i)–(ii)). -/
@[simp] theorem isSmallComponent_last (Z : Finset (C.r C.k le_rfl).Idx) :
    C.IsSmallComponent le_rfl Z ↔ Cubes.IsSmall 100 Z := by
  rw [IsSmallComponent, C.componentSigma_last]

/-- Big means not small (Core, `def:component-sizes`(ii)). -/
theorem isBigComponent_iff (hj : j ≤ C.k) (Z : Finset (C.r j hj).Idx) :
    C.IsBigComponent hj Z ↔ ¬ C.IsSmallComponent hj Z := Iff.rfl

end CubeSystem

/-- `S(Z)` for two nested grids, in particular `𝗋_j` and `𝗋_{j+1}` (Core,
`def:component-sizes`(iii)). The meeting cubes include boundary contacts:
`meet` takes the parents of the one-layer enlargement on the fine grid. -/
def CubeGrid.componentStep {n : ℕ} [NeZero n] (g G : CubeGrid n) (Z : Finset g.Idx) :
    Finset G.Idx :=
  Cubes.enlargeIter 10 (CubeGrid.meet g G Z)

end CoreLean.WilsonLoop
