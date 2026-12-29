module

public import CoreLean.WilsonLoop.Core.CubeUnion
public import CoreLean.WilsonLoop.Core.Filling
public import CoreLean.WilsonLoop.Core.MinimalSequence

/-!
# Boxes, layers and inner parts of unions of cubes

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) describes its regions as products of
intervals, as enlargements `X^{∼k}` of unions of cubes, and as their inner parts `X^{∼-k}`
(`def:localisation`(ii)), and it reads distances off the layers of cubes between such sets.  This
file collects the facts about these operations which the operation on small regions of large
fields uses (`def:treated-components`, `def:reduced-regions`, `lem:reduced-regions`).

## Main definitions

* `CoreLean.WilsonLoop.Cubes.IsBox`: a set of points of `(ℤ / m ℤ)⁴`, sites of the torus or cubes
  of a grid, is a product of four intervals (arcs of the circles).
* `CoreLean.WilsonLoop.Cubes.InShortBox`: a set of points of `(ℤ / m ℤ)⁴` lies in a box whose
  sides are shorter than `m`; it does not wrap around the torus.

## Main results

* `CoreLean.WilsonLoop.Cubes.card_arc`: an arc of `l` points has `min l m` points.
* `CoreLean.WilsonLoop.Cubes.IsBox.exists_eq_box_of_subset_box`: a nonempty box inside a box of
  `w` points per side is a box with sides between `1` and `w`.
* `CoreLean.WilsonLoop.image_blockIdx_arc`: the arcs of a coarser division of the circle which
  meet an arc form an arc.
* `CoreLean.WilsonLoop.CubeGrid.isBox_unionSites_iff`: a union of cubes is a product of intervals
  of sites iff it is a product of intervals of cubes; `exists_arc_blockIdx_mem_arc_iff`: the
  points of the arcs of an arc form an arc; `exists_unionSites_box_eq`: the sites of a box of
  cubes of side `s` form a box with `s` times longer sides.
* `CoreLean.WilsonLoop.Cubes.IsBox.enlargeIter`, `Cubes.IsBox.shrink`, `Cubes.IsBox.cover`,
  `Cubes.IsBox.meet`: the enlargements, the inner part `X^{∼-1}`, and the cubes of a coarser grid
  which contain or meet a cube of a box are boxes.
* `CoreLean.WilsonLoop.Cubes.isSmall_iff_exists_subset_box`: `Cubes.IsSmall w` is lying in a box
  of side `w`; `Cubes.inShortBox_iff_isSmall`: lying in a short box is `Cubes.IsSmall (m - 1)`.
* `CoreLean.WilsonLoop.Cubes.Near.exists_mem_enlarge_notMem`: a chain of cubes which leaves a set
  passes the layer of cubes around it.
* `CoreLean.WilsonLoop.CubeGrid.distGE_unionSites_enlargeIter`,
  `CoreLean.WilsonLoop.CubeGrid.distGE_unionSites_shrink`: `r` layers of cubes of side `s`
  separate by the distance `r s`.
* `CoreLean.WilsonLoop.DistGE.compl_unionSites_shrink_inner`: removing the cubes which
  touch the outside costs one side of distance from the complement.
-/

@[expose] public section

open Finset

namespace CoreLean

open Blocks

namespace WilsonLoop

namespace Cubes

variable {m : ℕ} [NeZero m]

/-! ### Arcs and boxes -/

@[simp]
theorem arc_zero (a : ZMod m) : arc a 0 = ∅ := by
  ext v
  simp

/-- An arc of `l + 1` points is the arc of `l` points and the next point. -/
theorem arc_succ (a : ZMod m) (l : ℕ) : arc a (l + 1) = insert (a + l) (arc a l) := by
  ext v
  simp only [mem_arc, mem_insert]
  constructor
  · intro h
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
    · exact Or.inr h
    · left
      rw [← h, ZMod.natCast_zmod_val, add_sub_cancel]
  · rintro (rfl | h)
    · rw [add_sub_cancel_left, ZMod.val_natCast]
      exact Nat.lt_succ_of_le (Nat.mod_le _ _)
    · omega

/-- Arcs longer than the circle are the circle. -/
@[simp]
theorem arc_min (a : ZMod m) (l : ℕ) : arc a (min l m) = arc a l := by
  ext v
  simp [ZMod.val_lt]

/-- **An arc of `l` points has `min l m` points.** -/
theorem card_arc (a : ZMod m) (l : ℕ) : (arc a l).card = min l m := by
  have h : arc a l = (range (min l m)).image fun i : ℕ ↦ a + i := by
    ext v
    simp only [mem_arc, mem_image, mem_range]
    constructor
    · intro hv
      exact ⟨(v - a).val, lt_min hv (ZMod.val_lt _), by rw [ZMod.natCast_zmod_val, add_sub_cancel]⟩
    · rintro ⟨i, hi, rfl⟩
      rw [add_sub_cancel_left, ZMod.val_natCast, Nat.mod_eq_of_lt (hi.trans_le (min_le_right _ _))]
      exact hi.trans_le (min_le_left _ _)
  rw [h, card_image_of_injOn, card_range]
  intro i hi j hj hij
  simp only [coe_range, Set.mem_Iio] at hi hj
  have := congrArg ZMod.val (add_left_cancel hij)
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hi.trans_le (min_le_right _ _)),
    Nat.mod_eq_of_lt (hj.trans_le (min_le_right _ _))] at this

/-- A set of points of `(ℤ / m ℤ)⁴`, sites of the torus or cubes of a grid, is a *product of four
intervals* (Core, `def:label`, `def:treated-components`(ii)): a box `box c l` of arcs. -/
def IsBox (X : Finset (Fin 4 → ZMod m)) : Prop := ∃ c l, X = box c l

theorem isBox_box (c : Fin 4 → ZMod m) (l : Fin 4 → ℕ) : IsBox (box c l) := ⟨c, l, rfl⟩

/-- A set of points of `(ℤ / m ℤ)⁴` *lies in a short box*: it is contained in a box whose sides
are shorter than `m`, so it does not wrap around the torus. -/
def InShortBox (X : Finset (Fin 4 → ZMod m)) : Prop := ∃ c l, (∀ μ, l μ < m) ∧ X ⊆ box c l

/-- A box with sides shorter than `m` lies in a short box. -/
theorem inShortBox_box (c : Fin 4 → ZMod m) {l : Fin 4 → ℕ} (hl : ∀ μ, l μ < m) :
    InShortBox (box c l) :=
  ⟨c, l, hl, subset_rfl⟩

/-- A subset of a set in a short box lies in a short box. -/
theorem InShortBox.mono {X Y : Finset (Fin 4 → ZMod m)} (hY : InShortBox Y) (hXY : X ⊆ Y) :
    InShortBox X := by
  obtain ⟨c, l, hl, hY⟩ := hY
  exact ⟨c, l, hl, hXY.trans hY⟩

/-- The sides of a nonempty box inside a box lie in the sides of the larger box. -/
theorem arc_subset_of_box_subset {c c' : Fin 4 → ZMod m} {l l' : Fin 4 → ℕ}
    (hne : (box c l).Nonempty) (h : box c l ⊆ box c' l') (μ : Fin 4) :
    arc (c μ) (l μ) ⊆ arc (c' μ) (l' μ) := by
  obtain ⟨y, hy⟩ := hne
  intro v hv
  have hmem : Function.update y μ v ∈ box c l := mem_box.2 fun ν ↦ by
    rcases eq_or_ne ν μ with rfl | hν
    · simpa using hv
    · simpa [Function.update_of_ne hν] using mem_box.1 hy ν
  simpa using mem_box.1 (h hmem) μ

/-- **A nonempty box in a box of `w` points per side has sides between `1` and `w`.** -/
theorem IsBox.exists_eq_box_of_subset_box {X : Finset (Fin 4 → ZMod m)} (hX : IsBox X)
    (hne : X.Nonempty) {c' : Fin 4 → ZMod m} {w : ℕ} (h : X ⊆ box c' fun _ ↦ w) :
    ∃ c l, (∀ μ, 1 ≤ l μ ∧ l μ ≤ w) ∧ X = box c l := by
  obtain ⟨c, l, rfl⟩ := hX
  refine ⟨c, fun μ ↦ min (l μ) m, fun μ ↦ ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨y, hy⟩ := hne
    have := mem_arc.1 (mem_box.1 hy μ)
    exact le_min (by omega) (Nat.one_le_iff_ne_zero.2 (NeZero.ne m))
  · have := card_le_card (arc_subset_of_box_subset hne h μ)
    rw [card_arc, card_arc] at this
    exact this.trans (min_le_left _ _)
  · simp only [box, arc_min]

theorem isBox_empty : IsBox (∅ : Finset (Fin 4 → ZMod m)) :=
  ⟨0, 0, by ext c; simp⟩

theorem isBox_univ : IsBox (univ : Finset (Fin 4 → ZMod m)) :=
  ⟨0, fun _ ↦ m, by ext c; simp [ZMod.val_lt]⟩

/-- **The sets of cubes in a cube of `w` cubes per side** (`Cubes.IsSmall`) are those contained in
a box of side `w`. -/
theorem isSmall_iff_exists_subset_box {X : Finset (Fin 4 → ZMod m)} {w : ℕ} :
    IsSmall w X ↔ ∃ c, X ⊆ box c fun _ ↦ w := by
  constructor
  · intro h
    refine ⟨fun μ ↦ arcStart (proj X μ), (subset_hull X).trans fun c hc ↦ mem_box.2 fun μ ↦ ?_⟩
    exact mem_arc.2 ((mem_arc.1 (mem_box.1 hc μ)).trans_le (h μ))
  · rintro ⟨c, hc⟩ μ
    exact arcLen_proj_le hc μ

/-- **A set lies in a short box iff it lies in a box of side `m - 1`.** -/
theorem inShortBox_iff_isSmall {X : Finset (Fin 4 → ZMod m)} :
    InShortBox X ↔ IsSmall (m - 1) X := by
  have hm := NeZero.pos m
  constructor
  · rintro ⟨c, l, hl, hX⟩ μ
    exact (arcLen_proj_le hX μ).trans (Nat.le_sub_one_of_lt (hl μ))
  · intro h
    obtain ⟨c, hc⟩ := isSmall_iff_exists_subset_box.1 h
    exact ⟨c, _, fun _ ↦ Nat.sub_one_lt hm.ne', hc⟩

/-- Two points of a box with at most `w` points per side are within the distance `w - 1`. -/
theorem near_of_mem_box {a : Fin 4 → ZMod m} {l : Fin 4 → ℕ} {w : ℕ}
    (hl : ∀ μ, l μ ≤ w) {c d : Fin 4 → ZMod m} (hc : c ∈ box a l) (hd : d ∈ box a l) :
    Near (w - 1) c d := near_iff.2 fun μ ↦ by
  have hcμ : (c μ - a μ).val < w := lt_of_lt_of_le (mem_arc.1 (mem_box.1 hc μ)) (hl μ)
  have hdμ : (d μ - a μ).val < w := lt_of_lt_of_le (mem_arc.1 (mem_box.1 hd μ)) (hl μ)
  set t : ℤ := ((c μ - a μ).val : ℤ) - ((d μ - a μ).val : ℤ)
  have heq : c μ - d μ = (t : ZMod m) := by
    simp only [t, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_sub_sub_cancel_right]
  rw [heq]
  exact (cd_intCast_le t).trans (by omega)

/-! ### Arcs by integer representatives, and their neighbourhoods -/

/-- The points of an arc are `a + k`, `0 ≤ k < l`. -/
theorem mem_arc_iff_exists_int {a v : ZMod m} {l : ℕ} :
    v ∈ arc a l ↔ ∃ k : ℤ, 0 ≤ k ∧ k < l ∧ v = a + k := by
  constructor
  · intro h
    refine ⟨(v - a).val, by positivity, by exact_mod_cast mem_arc.1 h, ?_⟩
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, add_sub_cancel]
  · rintro ⟨k, hk0, hkl, rfl⟩
    lift k to ℕ using hk0
    rw [mem_arc, Int.cast_natCast, add_sub_cancel_left, ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans_lt (by exact_mod_cast hkl)

/-- `cd (x - d) ≤ r` iff `x = d + e` for an integer `|e| ≤ r`. -/
theorem cd_sub_le_iff {x d : ZMod m} {r : ℕ} :
    cd (x - d) ≤ r ↔ ∃ e : ℤ, e.natAbs ≤ r ∧ x = d + e := by
  constructor
  · intro h
    exact ⟨(x - d).valMinAbs, h, by rw [ZMod.coe_valMinAbs, add_sub_cancel]⟩
  · rintro ⟨e, he, rfl⟩
    rw [add_sub_cancel_left]
    exact (cd_intCast_le e).trans he

omit [NeZero m] in
/-- Two integers of the same class whose difference is less than `m` in absolute value are
equal. -/
private theorem int_eq_of_cast_eq {p q : ℤ} (h : (p : ZMod m) = q) (hpq : |p - q| < m) :
    p = q := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  have := Int.eq_zero_of_abs_lt_dvd h (by rwa [abs_sub_comm])
  omega

/-- The points within `1` of a nonempty arc of `l` points form the arc of `l + 2` points about
it. -/
theorem exists_mem_arc_cd_sub_le_one_iff {a x : ZMod m} {l : ℕ} (hl : 1 ≤ l) :
    (∃ d ∈ arc a l, cd (x - d) ≤ 1) ↔ x ∈ arc (a - 1) (l + 2) := by
  simp only [mem_arc_iff_exists_int, cd_sub_le_iff]
  constructor
  · rintro ⟨d, ⟨k, hk0, hkl, rfl⟩, e, he, rfl⟩
    exact ⟨k + e + 1, by omega, by push_cast; omega, by push_cast; ring⟩
  · rintro ⟨k', hk0, hkl, rfl⟩
    refine ⟨a + (max 0 (min (k' - 1) (l - 1)) : ℤ), ⟨_, by omega, by omega, rfl⟩,
      k' - 1 - max 0 (min (k' - 1) (l - 1)), by omega, by push_cast; ring⟩

/-- The points all of whose neighbours lie in an arc form an arc. -/
theorem exists_arc_forall_cd_sub_le_one (a : ZMod m) (l : ℕ) :
    ∃ b t, ∀ y, (∀ x, cd (x - y) ≤ 1 → x ∈ arc a l) ↔ y ∈ arc b t := by
  rcases lt_or_ge l m with hlm | hlm
  · refine ⟨a + 1, l - 2, fun y ↦ ⟨fun h ↦ ?_, fun h x hx ↦ ?_⟩⟩
    · have hnb : ∀ e : ℤ, e.natAbs ≤ 1 → ∃ k : ℤ, 0 ≤ k ∧ k < l ∧ y + e = a + k := fun e he ↦
        mem_arc_iff_exists_int.1 (h _ (cd_sub_le_iff.2 ⟨e, he, by ring⟩))
      obtain ⟨k₀, h0, h0l, hk₀⟩ := hnb 0 (by norm_num)
      obtain ⟨k₁, h1, h1l, hk₁⟩ := hnb 1 (by norm_num)
      obtain ⟨k₂, h2, h2l, hk₂⟩ := hnb (-1) (by norm_num)
      push_cast at hk₀ hk₁ hk₂
      have e1 : k₁ = k₀ + 1 := int_eq_of_cast_eq (by push_cast; linear_combination hk₀ - hk₁)
        (by rw [abs_lt]; constructor <;> omega)
      have e2 : k₂ = k₀ - 1 := int_eq_of_cast_eq (by push_cast; linear_combination hk₀ - hk₂)
        (by rw [abs_lt]; constructor <;> omega)
      exact mem_arc_iff_exists_int.2 ⟨k₀ - 1, by omega, by omega,
        by rw [add_zero] at hk₀; rw [hk₀]; push_cast; ring⟩
    · obtain ⟨k, hk0, hkl, rfl⟩ := mem_arc_iff_exists_int.1 h
      obtain ⟨e, he, rfl⟩ := cd_sub_le_iff.1 hx
      exact mem_arc_iff_exists_int.2 ⟨k + 1 + e, by omega, by omega,
        by push_cast; ring⟩
  · refine ⟨a, l, fun y ↦ ⟨fun _ ↦ ?_, fun _ x _ ↦ ?_⟩⟩ <;>
      exact mem_arc.2 ((ZMod.val_lt _).trans_le hlm)

/-- **The enlargement of a box is a box.** -/
theorem IsBox.enlarge {X : Finset (Fin 4 → ZMod m)} (hX : IsBox X) : IsBox (enlarge X) := by
  obtain ⟨c, l, rfl⟩ := hX
  by_cases hl : ∀ μ, 1 ≤ l μ
  · refine ⟨fun μ ↦ c μ - 1, fun μ ↦ l μ + 2, ?_⟩
    ext c'
    simp only [mem_enlarge, mem_box, near_iff']
    constructor
    · rintro ⟨d, hd, hdc⟩ μ
      exact (exists_mem_arc_cd_sub_le_one_iff (hl μ)).1 ⟨d μ, hd μ, hdc μ⟩
    · intro h
      choose d hd hdc using fun μ ↦ (exists_mem_arc_cd_sub_le_one_iff (hl μ)).2 (h μ)
      exact ⟨d, hd, hdc⟩
  · push Not at hl
    obtain ⟨μ, hμ⟩ := hl
    have he : box c l = ∅ := eq_empty_of_forall_notMem fun c' hc' ↦ by
      have := mem_arc.1 (mem_box.1 hc' μ)
      omega
    rw [he, enlarge_empty]
    exact isBox_empty

/-- **The enlargements of a box are boxes.** -/
theorem IsBox.enlargeIter {X : Finset (Fin 4 → ZMod m)} (hX : IsBox X) (k : ℕ) :
    IsBox (enlargeIter k X) := by
  induction k with
  | zero => exact hX
  | succ k ih => rw [enlargeIter_succ]; exact ih.enlarge

/-- **The inner part `X^{∼-1}` of a box is a box.** -/
theorem IsBox.shrink {X : Finset (Fin 4 → ZMod m)} (hX : IsBox X) : IsBox (shrink 1 X) := by
  obtain ⟨c, l, rfl⟩ := hX
  choose b t hbt using fun μ ↦ exists_arc_forall_cd_sub_le_one (c μ) (l μ)
  refine ⟨b, t, ?_⟩
  ext y
  rw [mem_shrink, mem_box]
  constructor
  · intro h μ
    refine (hbt μ (y μ)).1 fun x hx ↦ ?_
    have hnear : Near 1 y (Function.update y μ x) := near_iff'.2 fun ν ↦ by
      rcases eq_or_ne ν μ with rfl | hν
      · simpa using hx
      · simp [Function.update_of_ne hν, cd_zero]
    simpa using mem_box.1 (h _ hnear) μ
  · intro h c' hc'
    exact mem_box.2 fun μ ↦ (hbt μ (y μ)).2 (h μ) _ (near_iff'.1 hc' μ)

/-! ### The layer of cubes around a set -/

/-- **A chain of cubes which leaves a set `S` passes a cube of `S^∼ \ S`**: if `c ∈ S` and `c' ∉ S`
are at distance at most `r`, there is one at distance at most `r` from `c'`. -/
theorem Near.exists_mem_enlarge_notMem {r : ℕ} {c c' : Fin 4 → ZMod m}
    {S : Finset (Fin 4 → ZMod m)} (h : Near r c c') (hc : c ∈ S) (hc' : c' ∉ S) :
    ∃ q ∈ enlarge S, q ∉ S ∧ Near r q c' := by
  induction r generalizing c' with
  | zero => exact absurd (near_zero.1 h ▸ hc) hc'
  | succ r ih =>
    obtain ⟨d, hcd, hd⟩ := h.exists_mid
    by_cases hdS : d ∈ S
    · exact ⟨c', mem_enlarge.2 ⟨d, hdS, hd⟩, hc', near_refl _ _⟩
    · obtain ⟨q, hq, hqS, hqd⟩ := ih hcd hdS
      exact ⟨q, hq, hqS, hqd.trans hd⟩

end Cubes

/-! ### Arcs of a coarser division of the circle -/

/-- **The arcs of a coarser division which meet an arc form an arc**: the image of an arc of
`ℤ / n ℤ` under the index `blockIdx` of the division into `m` arcs of `s` points is an arc of
`ℤ / m ℤ`. -/
theorem image_blockIdx_arc {n m s : ℕ} [NeZero n] [NeZero m] (h : s * m = n) (hs : Odd s)
    (a : ZMod n) (l : ℕ) : ∃ b t, (Cubes.arc a l).image (blockIdx s m) = Cubes.arc b t := by
  have key : ∀ l : ℕ, ∃ t : ℕ,
      (Cubes.arc a (l + 1)).image (blockIdx s m) = Cubes.arc (blockIdx s m a) (t + 1) ∧
      blockIdx s m (a + (l : ZMod n)) = blockIdx s m a + (t : ZMod m) := by
    intro l
    induction l with
    | zero => exact ⟨0, by simp [Cubes.arc_succ], by simp⟩
    | succ l ih =>
      obtain ⟨t, ht, hft⟩ := ih
      have hnext : a + ((l + 1 : ℕ) : ZMod n) = a + (l : ZMod n) + 1 := by push_cast; ring
      rw [Cubes.arc_succ a (l + 1), image_insert, ht, hnext]
      rcases blockIdx_add_one h hs (a + (l : ZMod n)) with he | he
      · refine ⟨t, ?_, by rw [he, hft]⟩
        rw [he, hft, insert_eq_of_mem]
        rw [Cubes.mem_arc, add_sub_cancel_left, ZMod.val_natCast]
        exact Nat.lt_succ_of_le (Nat.mod_le _ _)
      · refine ⟨t + 1, ?_, by rw [he, hft]; push_cast; ring⟩
        rw [he, hft, Cubes.arc_succ (blockIdx s m a) (t + 1)]
        congr 1
        push_cast
        ring
  rcases l with _ | l
  · exact ⟨0, 0, by simp⟩
  · obtain ⟨t, ht, -⟩ := key l
    exact ⟨blockIdx s m a, t + 1, ht⟩

/-- **The points of the arcs of an arc form an arc**: the preimage under `blockIdx` of an arc of
`ℤ / m ℤ` of `t` points is an arc of `ℤ / n ℤ` of `s t` points, those of these arcs of `s`
points. -/
theorem exists_arc_blockIdx_mem_arc_iff {n m s : ℕ} [NeZero n] [NeZero m] (h : s * m = n)
    (hs : Odd s) (b : ZMod m) (t : ℕ) :
    ∃ a, ∀ v : ZMod n, blockIdx s m v ∈ Cubes.arc b t ↔ v ∈ Cubes.arc a (s * t) := by
  obtain ⟨k, hk⟩ := hs
  have hk' : (s - 1) / 2 = k := by omega
  have hctr (q : ℤ) : (blockCtr s (b + (q : ZMod m)) : ZMod n) =
      blockCtr s b + ((s * q : ℤ) : ZMod n) := by
    rw [blockCtr_add h, blockCtr_eq_intCast h (t := q) rfl]
  refine ⟨(blockCtr s b : ZMod n) - (k : ZMod n), fun v ↦ ?_⟩
  simp only [Cubes.mem_arc_iff_exists_int]
  constructor
  · rintro ⟨q, hq0, hqt, hq⟩
    obtain ⟨e, he, hve⟩ := Cubes.cd_sub_le_iff.1 (cd_sub_blockCtr_blockIdx_le h ⟨k, hk⟩ v)
    rw [hk'] at he
    have he1 : -(k : ℤ) ≤ e := by omega
    have he2 : e ≤ k := by omega
    have hsq : (0 : ℤ) ≤ s * q := by positivity
    have hst : (s : ℤ) * (q + 1) ≤ s * t :=
      mul_le_mul_of_nonneg_left (by omega) (by positivity)
    have hs' : (s : ℤ) = 2 * k + 1 := by rw [hk]; push_cast; ring
    refine ⟨s * q + k + e, by omega, by push_cast; nlinarith, ?_⟩
    rw [hve, hq, hctr]
    push_cast
    ring
  · rintro ⟨k', hk0, hkl, rfl⟩
    have hs0 : (0 : ℤ) < s := by omega
    have hkl' : k' < t * s := by push_cast at hkl; linarith
    refine ⟨k' / s, Int.ediv_nonneg hk0 hs0.le, Int.ediv_lt_of_lt_mul hs0 hkl', ?_⟩
    have hr0 := Int.emod_nonneg k' hs0.ne'
    have hrs := Int.emod_lt_of_pos k' hs0
    have hdiv : (s : ℤ) * (k' / s) + k' % s = k' := Int.mul_ediv_add_emod k' s
    have hv : (blockCtr s b : ZMod n) - (k : ZMod n) + (k' : ZMod n) =
        (blockCtr s (b + ((k' / s : ℤ) : ZMod m)) : ZMod n) + ((k' % s - k : ℤ) : ZMod n) := by
      rw [hctr]
      conv_lhs => rw [← hdiv]
      push_cast
      ring
    rw [hv, blockIdx_blockCtr_add_intCast h ⟨k, hk⟩ _ (by rw [hk']; omega)]

namespace CubeGrid

variable {n : ℕ} [NeZero n] {g : CubeGrid n}

/-- **A union of cubes which is a product of intervals of sites is a product of intervals of
cubes**: if the sites of `Y` form a box, then `Y` is a box of the cube indices. -/
theorem isBox_of_isBox_unionSites {Y : Finset g.Idx} (h : Cubes.IsBox (g.unionSites Y)) :
    Cubes.IsBox Y := by
  obtain ⟨x, l, hxl⟩ := h
  choose b t hbt using fun μ ↦ image_blockIdx_arc g.side_mul_num g.odd_side (x μ) (l μ)
  refine ⟨b, t, ?_⟩
  ext c
  rw [Cubes.mem_box]
  simp_rw [← hbt, mem_image]
  constructor
  · intro hc μ
    have hmem : g.centre c ∈ g.unionSites Y := mem_unionSites.2 (by rwa [cubeOf_centre])
    rw [hxl] at hmem
    exact ⟨g.centre c μ, Cubes.mem_box.1 hmem μ, congrFun (g.cubeOf_centre c) μ⟩
  · intro hc
    choose v hv hvc using hc
    have hmem : (v : Site n) ∈ g.unionSites Y := by
      rw [hxl]
      exact Cubes.mem_box.2 hv
    have hcube : g.cubeOf v = c := funext hvc
    rw [← hcube]
    exact mem_unionSites.1 hmem

/-- **The sites of a box of cubes form a box** whose sides are `s` times longer, `s` the side of
the cubes. -/
theorem exists_unionSites_box_eq (b : g.Idx) (t : Fin 4 → ℕ) :
    ∃ a, g.unionSites (Cubes.box b t) = Cubes.box a fun μ ↦ g.side * t μ := by
  choose a hal using fun μ ↦
    exists_arc_blockIdx_mem_arc_iff g.side_mul_num g.odd_side (b μ) (t μ)
  refine ⟨a, ?_⟩
  ext x
  simp only [mem_unionSites, Cubes.mem_box]
  exact forall_congr' fun μ ↦ hal μ (x μ)

/-- The sites of a box of cubes form a product of intervals. -/
theorem isBox_unionSites_of_isBox {Y : Finset g.Idx} (h : Cubes.IsBox Y) :
    Cubes.IsBox (g.unionSites Y) := by
  obtain ⟨b, t, rfl⟩ := h
  obtain ⟨a, ha⟩ := exists_unionSites_box_eq b t
  exact ha ▸ Cubes.isBox_box a _

/-- The sites of a box of cubes with sides shorter than the torus lie in a short box. -/
theorem inShortBox_unionSites_box (b : g.Idx) {t : Fin 4 → ℕ}
    (ht : ∀ μ, g.side * t μ < n) : Cubes.InShortBox (g.unionSites (Cubes.box b t)) := by
  obtain ⟨a, ha⟩ := exists_unionSites_box_eq b t
  exact ha ▸ Cubes.inShortBox_box a ht

/-- **A union of cubes is a product of intervals of sites iff it is a box of cubes.** -/
theorem isBox_unionSites_iff {Y : Finset g.Idx} :
    Cubes.IsBox (g.unionSites Y) ↔ Cubes.IsBox Y :=
  ⟨isBox_of_isBox_unionSites, isBox_unionSites_of_isBox⟩

section Nesting

variable {G : CubeGrid n}

/-- **The cubes of a coarser grid which contain a cube of a box form a box.** -/
theorem _root_.CoreLean.WilsonLoop.Cubes.IsBox.cover (h : g.side ∣ G.side) {Y : Finset g.Idx}
    (hY : Cubes.IsBox Y) : Cubes.IsBox (cover g G Y) := by
  obtain ⟨c, l, rfl⟩ := hY
  choose b t hbt using fun μ ↦ image_blockIdx_arc (div_side_mul_num (g := g) (G := G) h)
    (odd_div_side h) (c μ) (l μ)
  refine ⟨b, t, ?_⟩
  ext Q
  rw [mem_cover, Cubes.mem_box]
  simp only [← hbt, mem_image, Cubes.mem_box]
  constructor
  · rintro ⟨d, hd, rfl⟩ μ
    exact ⟨d μ, hd μ, rfl⟩
  · intro hQ
    choose d hd hdQ using hQ
    exact ⟨d, hd, funext hdQ⟩

/-- **The cubes of a coarser grid which meet a box form a box.** -/
theorem _root_.CoreLean.WilsonLoop.Cubes.IsBox.meet (h : g.side ∣ G.side) {Y : Finset g.Idx}
    (hY : Cubes.IsBox Y) : Cubes.IsBox (meet g G Y) :=
  hY.enlarge.cover h

end Nesting

/-! ### Layers of cubes and distances -/

variable (g)

/-- **`r` layers of cubes separate by `r` sides**: `X^{∼k}` is at the distance `r s` from the
complement of `X^{∼(k + r)}`, `s` the side of the grid. -/
theorem distGE_unionSites_enlargeIter (Y : Finset g.Idx) (k r : ℕ) :
    DistGE (r * g.side) (g.unionSites (Cubes.enlargeIter k Y))
      (g.unionSites (Cubes.enlargeIter (k + r) Y))ᶜ := by
  rw [← unionSites_compl]
  refine distGE_unionSites fun c hc c' hc' hnear ↦ ?_
  obtain ⟨d, hd, hdc⟩ := Cubes.mem_enlargeIter.1 hc
  exact mem_compl.1 hc' (Cubes.mem_enlargeIter.2 ⟨d, hd, hdc.trans hnear⟩)

/-- **`r` layers of cubes separate by `r` sides**: `X^{∼-r}` is at the distance `r s` from the
complement of `X`. -/
theorem distGE_unionSites_shrink (Y : Finset g.Idx) (r : ℕ) :
    DistGE (r * g.side) (g.unionSites (Cubes.shrink r Y)) (g.unionSites Y)ᶜ := by
  rw [← unionSites_compl]
  exact distGE_unionSites fun c hc c' hc' hnear ↦
    mem_compl.1 hc' (Cubes.mem_shrink.1 hc c' hnear)

variable {g}

/-- The cubes of a union `S` of cubes which touch no cube outside `S` are the cubes of `S` at a
positive distance from its complement. -/
theorem shrink_inner_eq_deepCubes {S : Finset (Site n)} (hS : g.IsUnion S) :
    Cubes.shrink 1 (g.inner S) = g.deepCubes S 1 := by
  ext c
  rw [Cubes.mem_shrink, mem_deepCubes]
  constructor
  · intro h
    refine ⟨mem_inner.1 (h c (Cubes.near_refl 1 c)), fun x hx y hy ↦ ?_⟩
    by_contra hlt
    have hnear := near_cubeOf_of_dinf_le (g := g) (r := 1) (by omega : dinf x y ≤ 1)
    rw [mem_sites.1 hy] at hnear
    exact mem_compl.1 hx (mem_inner.1 (h _ hnear.symm) (mem_sites_cubeOf x))
  · rintro ⟨-, hd⟩ c' hcc'
    obtain ⟨x, hx, y, hy, hxy⟩ := exists_dinf_le_one_of_touch hcc'
    by_cases hyS : y ∈ S
    · rw [← mem_sites.1 hy]
      exact mem_inner.2 (hS y hyS)
    · have := hd y (mem_compl.2 hyS) x hx
      rw [dinf_comm] at this
      omega

/-- For a union `S` of cubes, `S^{∼-1}` is the union of the cubes of `S` at a positive distance
from its complement. -/
theorem IsUnion.shrinkSites_one_eq_deep {S : Finset (Site n)} (hS : g.IsUnion S) :
    g.shrinkSites S 1 = g.deep S 1 := by
  rw [shrinkSites, shrink_inner_eq_deepCubes hS]
  rfl

end CubeGrid

/-- **Removing the cubes which touch the outside costs one side**: a set at the distance `s + e`
from the complement of a union `S` of cubes of side `s` is at the distance `e` from the complement
of `S^{∼-1}`. -/
theorem DistGE.compl_unionSites_shrink_inner {n : ℕ} [NeZero n] {g : CubeGrid n}
    {S A : Finset (Site n)} {e : ℕ} (hS : g.IsUnion S) (h : DistGE (g.side + e) Sᶜ A) :
    DistGE e (g.unionSites (Cubes.shrink 1 (g.inner S)))ᶜ A := by
  refine DistGE.compl_of_forall_distGE_mem (D := g.side) (fun w hw ↦ ?_) h
  rw [CubeGrid.shrink_inner_eq_deepCubes hS]
  exact CubeGrid.subset_deep_of_distGE (D := g.side) (by omega) g.side_pos hw
    (mem_singleton_self w)

end WilsonLoop

end CoreLean
