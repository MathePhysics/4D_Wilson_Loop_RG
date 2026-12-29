module

public import CoreLean.WilsonLoop.Core.CubeLayers
public import CoreLean.WilsonLoop.ForMathlib.Data.ZMod.ValMinAbs

/-!
# Inner parts of the enlargements of a short box

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) reads the inner parts of its regions off
their shape: in the proof of `lem:box-tests` it uses that `W` is a product of intervals of cubes
for "`(W^{∼10})^{∼-6} = W^{∼4}`".  For a box of cubes of `(ℤ / m ℤ)⁴` which, enlarged, does not
wrap around the torus, removing `k` layers from its enlargement by `j + k` layers gives back its
enlargement by `j` layers.  Without the shortness this fails: an enlargement which wraps around
the torus in a direction covers the whole circle there, and so does its inner part, which can then
be larger than the smaller enlargement (when that one does not wrap).

This file also gives the inner part `S^{∼-r}` of a set of sites from a distance to its complement,
the converse of `CubeGrid.distGE_unionSites_shrink`.

## Main statements

* `Cubes.inShortBox_of_forall_exists_ne`: a set which misses a hyperplane in each direction lies
  in a short box (the converse of `Cubes.InShortBox.exists_forall_ne`).
* `CubeGrid.inShortBox_of_inShortBox_unionSites`: a union of cubes whose sites lie in a short box
  lies, as a set of cubes, in a short box.
* `Cubes.enlarge_box`, `Cubes.enlargeIter_box`: the enlargement by `k` layers of a nonempty box
  `box c l` is `box (c - k) (l + 2k)`.
* `Cubes.IsBox.shrink_enlarge_subset`, `Cubes.IsBox.shrink_enlargeIter_add`: for a box `A` whose
  enlargement `A^{∼(j+k)}` lies in a short box, `(A^∼)^{∼-1} ⊆ A` and
  `(A^{∼(j+k)})^{∼-k} = A^{∼j}`.
* `Cubes.IsBox.exists_near_mem_enlargeIter_notMem`: a point of `A^{∼t}` outside `A^{∼s}` is within
  `d` of a point of `A^{∼t}` outside `A^{∼(s+d)}`, for `s + d < t` and `A^{∼t}` in a short box.
* `CubeGrid.subset_shrinkSites_of_distGE`: a set at the distance `(r + 1) s` from the complement
  of `S` lies in `S^{∼-r}`, `s` the side of the grid.
* `CubeGrid.cubeOf_mem_cover`: the cube of the coarser grid of a site of `Y` lies in the cover of
  `Y`.

## Implementation notes

`enlarge_box` states the computation inside the proof of `Cubes.IsBox.enlarge`, and
`box_eq_empty` the step `he` of that proof.  Both belong in `Core/CubeLayers.lean`, with
`IsBox.enlarge` proved from them; they are kept here because that file has many dependents.  A
form `(box c l).Nonempty ↔ ∀ μ, 1 ≤ l μ` would serve both.  The private lemma `int_eq_of_cast_eq`
of `Core/CubeLayers.lean` is `ZMod.intCast_eq_intCast_iff_of_abs_sub_lt`, and should be replaced
by it.

`CubeGrid.cubeOf_mem_cover` belongs in `Core/Grid.lean`, next to
`CubeGrid.unionSites_subset_cover`; it is kept here for the same reason.

## References

* Core, `def:localisation`(ii), the proof of `lem:box-tests`.
-/

@[expose] public section

open Finset

namespace CoreLean

open Blocks

namespace WilsonLoop

namespace Cubes

variable {m : ℕ} [NeZero m]

/-! ### Short boxes and hyperplanes -/

/-- **A set which misses a hyperplane in each direction lies in a short box**: the complement of
the point `w` of the circle is the arc of the `m - 1` points after it.  The converse of
`InShortBox.exists_forall_ne`. -/
theorem inShortBox_of_forall_exists_ne {X : Finset (Fin 4 → ZMod m)}
    (h : ∀ μ, ∃ w : ZMod m, ∀ x ∈ X, x μ ≠ w) : InShortBox X := by
  choose w hw using h
  have hm := NeZero.pos m
  refine ⟨fun μ ↦ w μ + 1, fun _ ↦ m - 1, fun _ ↦ Nat.sub_one_lt hm.ne',
    fun x hx ↦ mem_box.2 fun μ ↦ mem_arc.2 ?_⟩
  have hlt := ZMod.val_lt (x μ - (w μ + 1))
  refine lt_of_le_of_ne (Nat.le_sub_one_of_lt hlt) fun heq ↦ hw μ x hx ?_
  have hcast := ZMod.natCast_zmod_val (x μ - (w μ + 1))
  rw [heq, Nat.cast_sub hm, ZMod.natCast_self, Nat.cast_one, zero_sub] at hcast
  linear_combination -hcast

/-! ### The enlargement of a box -/

/-- **A box of `(ℤ / m ℤ)⁴` with an empty side is empty.** -/
theorem box_eq_empty {c : Fin 4 → ZMod m} {l : Fin 4 → ℕ} {μ : Fin 4} (hμ : l μ = 0) :
    box c l = ∅ :=
  eq_empty_of_forall_notMem fun _ h ↦ by simpa [hμ] using mem_box.1 h μ

/-- **The enlargement of a nonempty box** `box c l` is the box `box (c - 1) (l + 2)`. -/
theorem enlarge_box {c : Fin 4 → ZMod m} {l : Fin 4 → ℕ} (hl : ∀ μ, 1 ≤ l μ) :
    enlarge (box c l) = box (fun μ ↦ c μ - 1) fun μ ↦ l μ + 2 := by
  ext c'
  simp only [mem_enlarge, mem_box, near_iff']
  constructor
  · rintro ⟨d, hd, hdc⟩ μ
    exact (exists_mem_arc_cd_sub_le_one_iff (hl μ)).1 ⟨d μ, hd μ, hdc μ⟩
  · intro h
    choose d hd hdc using fun μ ↦ (exists_mem_arc_cd_sub_le_one_iff (hl μ)).2 (h μ)
    exact ⟨d, hd, hdc⟩

/-- **A point whose two neighbours on the circle lie in the arc of `l + 2` points about an arc of
`l` points lies in that arc**, if `l + 2 < m`: the arc of `l + 2` points is then not the whole
circle, and its two ends each lack a neighbour in it. -/
theorem mem_arc_of_add_one_of_sub_one {a v : ZMod m} {l : ℕ} (hl : l + 2 < m)
    (h₀ : v ∈ arc (a - 1) (l + 2)) (hp : v + 1 ∈ arc (a - 1) (l + 2))
    (hm : v - 1 ∈ arc (a - 1) (l + 2)) : v ∈ arc a l := by
  obtain ⟨k₀, hk₀, hk₀l, rfl⟩ := mem_arc_iff_exists_int.1 h₀
  obtain ⟨k₁, hk₁, hk₁l, hk₁e⟩ := mem_arc_iff_exists_int.1 hp
  obtain ⟨k₂, hk₂, hk₂l, hk₂e⟩ := mem_arc_iff_exists_int.1 hm
  -- two integers of the same class, closer than `m`, are equal
  have e₁ : k₁ = k₀ + 1 := (ZMod.intCast_eq_intCast_iff_of_abs_sub_lt (n := m) (a := k₁)
    (by rw [abs_lt]; constructor <;> omega)).1 (by push_cast; linear_combination -hk₁e)
  have e₂ : k₂ = k₀ - 1 := (ZMod.intCast_eq_intCast_iff_of_abs_sub_lt (n := m) (a := k₂)
    (by rw [abs_lt]; constructor <;> omega)).1 (by push_cast; linear_combination -hk₂e)
  exact mem_arc_iff_exists_int.2 ⟨k₀ - 1, by omega, by omega, by push_cast; ring⟩

/-- **Removing a layer from the enlargement of a box gives back the box**, if the enlargement lies
in a short box: `(A^∼)^{∼-1} ⊆ A`. -/
theorem IsBox.shrink_enlarge_subset {A : Finset (Fin 4 → ZMod m)} (hA : IsBox A)
    (h : InShortBox (Cubes.enlarge A)) : Cubes.shrink 1 (Cubes.enlarge A) ⊆ A := by
  obtain ⟨c, l, rfl⟩ := hA
  by_cases hl : ∀ μ, 1 ≤ l μ
  swap
  · push Not at hl
    obtain ⟨μ, hμ⟩ := hl
    rw [box_eq_empty (μ := μ) (by omega), enlarge_empty]
    exact shrink_subset 1 ∅
  rw [enlarge_box hl] at h ⊢
  -- the sides of the enlarged box are shorter than the torus
  obtain ⟨c', l', hl', hsub⟩ := h
  have hne : (box (fun μ ↦ c μ - 1) fun μ ↦ l μ + 2).Nonempty :=
    ⟨fun μ ↦ c μ - 1, mem_box.2 fun μ ↦ mem_arc.2 (by simp)⟩
  have hlm (μ : Fin 4) : l μ + 2 < m := by
    have := card_le_card (arc_subset_of_box_subset hne hsub μ)
    rw [card_arc, card_arc] at this
    have := hl' μ
    omega
  intro y hy
  have hnb (μ : Fin 4) (e : ℤ) (he : e.natAbs ≤ 1) : y μ + e ∈ arc (c μ - 1) (l μ + 2) := by
    have hnear : Near 1 y (Function.update y μ (y μ + e)) := near_iff'.2 fun ν ↦ by
      rcases eq_or_ne ν μ with rfl | hν
      · rw [Function.update_self]
        exact cd_sub_le_iff.2 ⟨e, he, rfl⟩
      · simp [Function.update_of_ne hν, cd_zero]
    simpa using mem_box.1 (mem_shrink.1 hy _ hnear) μ
  refine mem_box.2 fun μ ↦ mem_arc_of_add_one_of_sub_one (hlm μ) ?_ ?_ ?_
  · simpa using hnb μ 0 (by norm_num)
  · simpa using hnb μ 1 (by norm_num)
  · simpa [sub_eq_add_neg] using hnb μ (-1) (by norm_num)

/-- **Removing `k` layers from the enlargement of a box by `j + k` layers leaves its enlargement
by `j` layers**, `(A^{∼(j+k)})^{∼-k} ⊆ A^{∼j}`, if `A^{∼(j+k)}` lies in a short box. -/
theorem IsBox.shrink_enlargeIter_add_subset {A : Finset (Fin 4 → ZMod m)} (hA : IsBox A) (j k : ℕ)
    (h : InShortBox (Cubes.enlargeIter (j + k) A)) :
    Cubes.shrink k (Cubes.enlargeIter (j + k) A) ⊆ Cubes.enlargeIter j A := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [← shrink_shrink k 1, show j + (k + 1) = j + 1 + k by omega]
    rw [show j + (k + 1) = j + 1 + k by omega] at h
    refine (shrink_mono (ih (j + 1) h) 1).trans ?_
    rw [enlargeIter_succ]
    exact (hA.enlargeIter j).shrink_enlarge_subset
      (h.mono (by rw [← enlargeIter_succ]; exact enlargeIter_mono_left (by omega) _))

/-- **`(A^{∼(j+k)})^{∼-k} = A^{∼j}` for a box `A`** whose enlargement `A^{∼(j+k)}` lies in a short
box (Core, the proof of `lem:box-tests`: `(W^{∼10})^{∼-6} = W^{∼4}` for a product of intervals
`W`). -/
theorem IsBox.shrink_enlargeIter_add {A : Finset (Fin 4 → ZMod m)} (hA : IsBox A) (j k : ℕ)
    (h : InShortBox (Cubes.enlargeIter (j + k) A)) :
    Cubes.shrink k (Cubes.enlargeIter (j + k) A) = Cubes.enlargeIter j A := by
  refine (hA.shrink_enlargeIter_add_subset j k h).antisymm ?_
  rw [← enlargeIter_enlargeIter j k]
  exact subset_shrink_enlargeIter k _

/-! ### The layers of the enlargements of a box -/

/-- **The enlargement by `k` layers of a nonempty box** `box c l` is the box
`box (c - k) (l + 2k)`. -/
theorem enlargeIter_box {c : Fin 4 → ZMod m} {l : Fin 4 → ℕ} (hl : ∀ μ, 1 ≤ l μ) (k : ℕ) :
    enlargeIter k (box c l) = box (fun μ ↦ c μ - (k : ZMod m)) fun μ ↦ l μ + 2 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [enlargeIter_succ, ih, enlarge_box fun μ ↦ by have := hl μ; omega]
    congr 1
    ext μ
    push_cast
    ring

/-- The enlargement by `i` layers of a set of cubes in a cube of `w` cubes per side lies in a cube
of `w + 2i` cubes per side. -/
theorem IsSmall.exists_enlargeIter_subset_box {w : ℕ} {X : Finset (Fin 4 → ZMod m)}
    (hX : IsSmall w X) (i : ℕ) :
    ∃ c, enlargeIter i X ⊆ box c fun _ ↦ w + 2 * i := by
  obtain ⟨c, hc⟩ := isSmall_iff_exists_subset_box.1 hX
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · have : X = ∅ := by
      rw [← subset_empty, ← box_eq_empty (c := c) (l := fun _ ↦ 0) (μ := 0) rfl]
      exact hc
    refine ⟨c, fun x hx ↦ ?_⟩
    obtain ⟨y, hy, -⟩ := mem_enlargeIter.1 hx
    simp [this] at hy
  · exact ⟨_, (enlargeIter_mono hc i).trans (enlargeIter_box (fun _ ↦ hw) i).subset⟩

/-- **A point of the enlargement `A^{∼t}` of a box outside `A^{∼s}` is within `d` of a point of
`A^{∼t}` outside `A^{∼(s+d)}`**, for `s + d < t`, if `A^{∼t}` lies in a short box: in a direction
in which the point lies outside `A^{∼s}`, move it outwards to the layer `s + d + 1` of `A`, or
leave it where it is if it lies beyond that layer.  This is how a cube outside `W^{∼4}` in
`W^{∼10}` reaches the layers outside `W^{∼8}` (Core, the proof of `lem:box-tests`). -/
theorem IsBox.exists_near_mem_enlargeIter_notMem {A : Finset (Fin 4 → ZMod m)} (hA : IsBox A)
    {s d t : ℕ} (hsdt : s + d < t) (h : InShortBox (Cubes.enlargeIter t A))
    {p : Fin 4 → ZMod m} (hp : p ∈ Cubes.enlargeIter t A) (hps : p ∉ Cubes.enlargeIter s A) :
    ∃ q ∈ Cubes.enlargeIter t A, q ∉ Cubes.enlargeIter (s + d) A ∧ Near d p q := by
  obtain ⟨c, l, rfl⟩ := hA
  by_cases hl : ∀ μ, 1 ≤ l μ
  swap
  · push Not at hl
    obtain ⟨μ, hμ⟩ := hl
    rw [box_eq_empty (μ := μ) (by omega), Cubes.enlargeIter,
      Function.iterate_fixed enlarge_empty] at hp
    exact absurd hp (notMem_empty p)
  simp only [enlargeIter_box hl] at h hp hps ⊢
  -- the sides of `A^{∼t}` are shorter than the torus
  obtain ⟨c', l', hl', hsub⟩ := h
  have hlm (μ : Fin 4) : l μ + 2 * t < m := by
    have := card_le_card (arc_subset_of_box_subset ⟨p, hp⟩ hsub μ)
    rw [card_arc, card_arc] at this
    have := hl' μ
    omega
  -- a direction in which `p` lies outside `A^{∼s}`
  obtain ⟨μ, hμ⟩ := not_forall.1 fun h ↦ hps (mem_box.2 h)
  obtain ⟨k, hk0, hkl, hpk⟩ := mem_arc_iff_exists_int.1 (mem_box.1 hp μ)
  have hk : k < t - s ∨ l μ + t + s ≤ k := by
    by_contra hcon
    push Not at hcon
    exact hμ (mem_arc_iff_exists_int.2 ⟨k - (t - s), by omega, by push_cast; omega,
      by rw [hpk]; push_cast; ring⟩)
  -- the new coordinate, in the layers of `A^{∼t}` outside `A^{∼(s+d)}`
  set k' : ℤ := if k < t - s then min k (t - s - d - 1) else max k (l μ + t + s + d) with hk'
  have hk'0 : 0 ≤ k' := by rw [hk']; split_ifs <;> omega
  have hk'l : k' < l μ + 2 * t := by rw [hk']; split_ifs <;> omega
  have hk'out : k' < t - s - d ∨ l μ + t + s + d ≤ k' := by rw [hk']; split_ifs <;> omega
  have hkk' : (k' - k).natAbs ≤ d := by rw [hk']; split_ifs <;> omega
  refine ⟨Function.update p μ ((c μ - t) + k'), mem_box.2 fun ν ↦ ?_, fun hq ↦ ?_,
    near_iff'.2 fun ν ↦ ?_⟩
  · rcases eq_or_ne ν μ with rfl | hν
    · rw [Function.update_self]
      exact mem_arc_iff_exists_int.2 ⟨k', hk'0, by push_cast; omega, rfl⟩
    · rw [Function.update_of_ne hν]
      exact mem_box.1 hp ν
  · obtain ⟨j, hj0, hjl, hj⟩ := mem_arc_iff_exists_int.1 (mem_box.1 hq μ)
    rw [Function.update_self] at hj
    have hcast : ((k' - (t - (s + d)) : ℤ) : ZMod m) = (j : ℤ) := by
      push_cast at hj ⊢
      linear_combination hj
    push_cast at hjl
    have hlt : |(k' - (t - (s + d)) : ℤ) - j| < m := by
      have := hlm μ
      rw [abs_lt]
      constructor <;> omega
    have := (ZMod.intCast_eq_intCast_iff_of_abs_sub_lt hlt).1 hcast
    omega
  · rcases eq_or_ne ν μ with rfl | hν
    · rw [Function.update_self]
      exact cd_sub_le_iff.2 ⟨k' - k, hkk', by rw [hpk]; push_cast; ring⟩
    · simp [Function.update_of_ne hν, cd_zero]

end Cubes

namespace CubeGrid

variable {n : ℕ} [NeZero n] {g : CubeGrid n}

/-- **The cube of the coarser grid of a site of `Y` lies in the cover of `Y`**, the side of the
finer grid dividing that of the coarser: the pointwise form of `unionSites_subset_cover`. -/
theorem cubeOf_mem_cover {G : CubeGrid n} (h : g.side ∣ G.side) {Y : Finset g.Idx}
    {x : Site n} (hx : x ∈ g.unionSites Y) : G.cubeOf x ∈ cover g G Y :=
  mem_cover.2 ⟨_, mem_unionSites.1 hx, parent_cubeOf h x⟩

/-- **A union of cubes whose sites lie in a short box lies, as a set of cubes, in a short box**:
a hyperplane of sites which the sites miss lies in a hyperplane of cubes which the cubes miss. -/
theorem inShortBox_of_inShortBox_unionSites {Y : Finset g.Idx}
    (h : Cubes.InShortBox (g.unionSites Y)) : Cubes.InShortBox Y := by
  obtain ⟨a, l, hl, hY⟩ := h
  refine Cubes.inShortBox_of_forall_exists_ne fun μ ↦
    ⟨blockIdx g.side g.num (a μ - 1), fun c hc hcμ ↦ ?_⟩
  -- the site of `c` with the coordinate `a μ - 1` in the direction `μ`
  set x : Site n := Function.update (g.centre c) μ (a μ - 1)
  have hx : g.cubeOf x = c := funext fun ν ↦ by
    rcases eq_or_ne ν μ with rfl | hν
    · simp [x, cubeOf, hcμ]
    · simpa [x, cubeOf, Function.update_of_ne hν] using congrFun (g.cubeOf_centre c) ν
  have hmem := Cubes.mem_arc.1 (Cubes.mem_box.1 (hY (mem_unionSites.2 (hx ▸ hc))) μ)
  have hm := NeZero.pos n
  have hval : (a μ - 1 - a μ).val = n - 1 := by
    have : a μ - 1 - a μ = ((n - 1 : ℕ) : ZMod n) := by
      rw [Nat.cast_sub hm, ZMod.natCast_self]
      ring
    rw [this, ZMod.val_cast_of_lt (Nat.sub_one_lt hm.ne')]
  simp only [x, Function.update_self] at hmem
  have := hl μ
  omega

/-- **A set at the distance `(r + 1) s` from the complement of `S` lies in `S^{∼-r}`**, `s` the
side of the grid: the cubes within the index distance `r` of the cube of one of its sites lie
within the `ℓ^∞`-distance `(r + 1) s - 1` of that site, hence in `S`.  The converse of
`distGE_unionSites_shrink`. -/
theorem subset_shrinkSites_of_distGE {A S : Finset (Site n)} {r : ℕ}
    (h : DistGE ((r + 1) * g.side) A Sᶜ) : A ⊆ g.shrinkSites S r := by
  intro x hx
  refine mem_unionSites.2 (Cubes.mem_shrink.2 fun c' hc' ↦ mem_inner.2 fun y hy ↦ ?_)
  by_contra hyS
  have h₁ := near_cubeOf_iff_dinf_centre_le.1 hc'
  have h₂ := mem_siteBox.1 (sites_subset_siteBox c' hy)
  have htri := dinf_triangle x (g.centre c') y
  rw [dinf_comm (g.centre c') y] at htri
  have hD := h x hx y (mem_compl.2 hyS)
  rw [add_mul, one_mul, mul_comm r] at hD
  obtain ⟨a, ha⟩ := g.odd_side
  generalize g.side * r = sr at h₁ hD
  omega

end CubeGrid

end WilsonLoop

end CoreLean
