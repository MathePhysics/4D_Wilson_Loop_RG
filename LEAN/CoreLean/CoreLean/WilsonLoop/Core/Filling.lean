module

public import CoreLean.WilsonLoop.Core.LinearSize

@[expose] public section

/-!
# Boxes of cubes, the filling of a union of cubes, and the cascade of a step

This file formalises the combinatorial operations of `def:step-regions`(vi) and of the relic
regions of `def:label` in the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), for the cubes of
one grid, indexed by `(ℤ / m ℤ)⁴`.

## The definitions of the Core

* Relic regions (after `def:label`): a set `X` which is a union of cubes of `𝗋_m` and a
  *product of four intervals* with sides of at most `100 M R_m a_m`.  In the index model a
  product of intervals of cubes is a box `CoreLean.WilsonLoop.Cubes.box c l`: the cubes
  `c + t` with `0 ≤ t_μ < l_μ`.
* The filling (`def:step-regions`(vi)): "the set obtained from `Λ'` by adding to its
  complement, for every connected component of the complement which lies in a cube of side
  `100 M R_{n+1} a_{n+1}`, the remaining points of the smallest union of cubes of `𝗋_{n+1}` of
  the form of a product of intervals which contains the component".  A union of cubes of side
  `s` lies in a cube of side `w s` iff its projection on every axis lies in an arc of `w`
  cubes.  The smallest box containing a set `C` of cubes is
  `CoreLean.WilsonLoop.Cubes.hull C`, the product of the shortest arcs which contain the
  projections (`CoreLean.WilsonLoop.Cubes.arcLen`, `CoreLean.WilsonLoop.Cubes.arcStart`).
* The cascade (`def:step-regions`(vi)): `Λ^{(i+1)}` is the filling of the union of the cubes of
  `Λ^{(i)}` which touch no cube containing an end of a failing bond of `𝖻^∂(Λ^{(i)})`.  The
  field `A` of the step enters only through the cubes containing such ends; we take them as a
  function `bad` of the current region (`bad Λ'` is the set of cubes of `𝗋_{n+1}` which contain
  an end of a bond `b ∈ 𝖻^∂(Λ')` with `g_n ‖A(b)‖ ≥ ϑ_n / K_m`).  Then
  `Λ^{(i+1)} = fill (Λ^{(i)} \ (bad Λ^{(i)})^∼)`.

## Main results

* `CoreLean.WilsonLoop.Cubes.fill_subset`, `CoreLean.WilsonLoop.Cubes.subset_hull`.
* `CoreLean.WilsonLoop.Cubes.cascade_anti`, `CoreLean.WilsonLoop.Cubes.cascadeStep_cascadeLimit`:
  the sets of the cascade decrease and are constant from some `i` on; their final value
  `cascadeLimit` is a fixed point (Core, `lem:region-cascade`(i)).
* `CoreLean.WilsonLoop.Cubes.fill_cascadeLimit`,
  `CoreLean.WilsonLoop.Cubes.disjoint_cascadeLimit_enlarge_bad`: the final value equals its
  filling, and none of its cubes touches a cube of `bad` of it (the combinatorial content of
  `lem:region-cascade`(i)).
* `CoreLean.WilsonLoop.Cubes.disjoint_enlarge_cascadeLimit_bad`: no cube containing an end of a
  failing bond of any stage lies in `Λ_{n+1}^∼` (`lem:region-cascade`(v)).

## Ambiguity of the Core

On a torus with fewer than `2 w` cubes per side, a set of cubes in an arc of `w` cubes can lie in
two different shortest arcs, and "the smallest union of cubes of the form of a product of
intervals" is not unique.  `arcStart` chooses the shortest arc with the least starting index;
for `m > 2 w` the shortest arc is unique and the choice is the Core's.
-/

open Finset

namespace CoreLean

namespace WilsonLoop

namespace Cubes

variable {m : ℕ} [NeZero m]

/-! ### Arcs and boxes -/

/-- The arc of the `l` points `a, a + 1, …, a + l - 1` of the circle `ℤ / m ℤ` (all of it if
`l ≥ m`). -/
def arc (a : ZMod m) (l : ℕ) : Finset (ZMod m) := univ.filter fun v => (v - a).val < l

/-- The box (product of intervals) of cubes `c + t`, `0 ≤ t_μ < l_μ`. -/
def box (c : Fin 4 → ZMod m) (l : Fin 4 → ℕ) : Finset (Fin 4 → ZMod m) :=
  univ.filter fun c' => ∀ μ, c' μ ∈ arc (c μ) (l μ)

@[simp]
theorem mem_arc {a v : ZMod m} {l : ℕ} : v ∈ arc a l ↔ (v - a).val < l := by simp [arc]

@[simp]
theorem mem_box {c c' : Fin 4 → ZMod m} {l : Fin 4 → ℕ} :
    c' ∈ box c l ↔ ∀ μ, c' μ ∈ arc (c μ) (l μ) := by simp [box]

theorem arc_full (a : ZMod m) : arc a m = univ := by
  ext v; simp [ZMod.val_lt]

theorem exists_arc (P : Finset (ZMod m)) : ∃ l, ∃ a : ZMod m, P ⊆ arc a l :=
  ⟨m, 0, by rw [arc_full]; exact subset_univ _⟩

open Classical in
/-- The length of the shortest arc which contains `P`. -/
noncomputable def arcLen (P : Finset (ZMod m)) : ℕ := Nat.find (exists_arc P)

theorem exists_start (P : Finset (ZMod m)) : ∃ i, i < m ∧ P ⊆ arc (i : ZMod m) (arcLen P) := by
  classical
  obtain ⟨a, ha⟩ := Nat.find_spec (exists_arc P)
  exact ⟨a.val, ZMod.val_lt a, by rw [ZMod.natCast_zmod_val]; exact ha⟩

open Classical in
/-- The start of the shortest arc which contains `P`, the one with the least index among the
shortest arcs. -/
noncomputable def arcStart (P : Finset (ZMod m)) : ZMod m := (Nat.find (exists_start P) : ℕ)

theorem subset_arc_arcStart (P : Finset (ZMod m)) : P ⊆ arc (arcStart P) (arcLen P) := by
  classical
  exact (Nat.find_spec (exists_start P)).2

/-- `arcLen P` is the least length of an arc containing `P`. -/
theorem arcLen_le {P : Finset (ZMod m)} {a : ZMod m} {l : ℕ} (h : P ⊆ arc a l) :
    arcLen P ≤ l := by
  classical
  exact Nat.find_min' (exists_arc P) ⟨a, h⟩

/-- The projection of a set of cubes on the axis `μ`. -/
def proj (X : Finset (Fin 4 → ZMod m)) (μ : Fin 4) : Finset (ZMod m) := X.image (· μ)

/-- The smallest box which contains a set of cubes: the product of the shortest arcs which
contain its projections. -/
noncomputable def hull (X : Finset (Fin 4 → ZMod m)) : Finset (Fin 4 → ZMod m) :=
  box (fun μ => arcStart (proj X μ)) (fun μ => arcLen (proj X μ))

theorem subset_hull (X : Finset (Fin 4 → ZMod m)) : X ⊆ hull X := fun c hc => by
  rw [hull, mem_box]
  exact fun μ => subset_arc_arcStart _ (mem_image_of_mem (· μ) hc)

/-- The sides of the hull are at most those of every box containing the set. -/
theorem arcLen_proj_le {X : Finset (Fin 4 → ZMod m)} {c : Fin 4 → ZMod m} {l : Fin 4 → ℕ}
    (h : X ⊆ box c l) (μ : Fin 4) : arcLen (proj X μ) ≤ l μ :=
  arcLen_le fun v hv => by
    obtain ⟨c', hc', rfl⟩ := mem_image.1 hv
    exact (mem_box.1 (h hc')) μ

/-- A set of cubes of a grid of side `s` lies in a cube of side `w s`: its projections lie in
arcs of `w` cubes. -/
def IsSmall (w : ℕ) (X : Finset (Fin 4 → ZMod m)) : Prop := ∀ μ, arcLen (proj X μ) ≤ w

/-! ### The filling -/

open Classical in
/-- The filling of a union `Λ` of cubes (Core, `def:step-regions`(vi)): the cubes of the
hull of every connected component of the complement of `Λ` which lies in a cube of side `w`
cubes are removed from `Λ`. -/
noncomputable def fill (w : ℕ) (Λ : Finset (Fin 4 → ZMod m)) : Finset (Fin 4 → ZMod m) :=
  Λ \ ((components Λᶜ).filter (IsSmall w)).biUnion hull

theorem fill_subset (w : ℕ) (Λ : Finset (Fin 4 → ZMod m)) : fill w Λ ⊆ Λ := sdiff_subset

/-! ### The cascade -/

variable (w : ℕ) (bad : Finset (Fin 4 → ZMod m) → Finset (Fin 4 → ZMod m))

/-- One stage of the cascade of `def:step-regions`(vi): keep the cubes of `Λ'` which touch no
cube of `bad Λ'`, and fill. -/
noncomputable def cascadeStep (Λ' : Finset (Fin 4 → ZMod m)) : Finset (Fin 4 → ZMod m) :=
  fill w (Λ' \ enlarge (bad Λ'))

/-- The sets `Λ^{(i)}` of the cascade started at `Λ^{(0)}`. -/
noncomputable def cascade (Λ0 : Finset (Fin 4 → ZMod m)) (i : ℕ) : Finset (Fin 4 → ZMod m) :=
  (cascadeStep w bad)^[i] Λ0

/-- The final value `Λ_{n+1}` of the cascade, reached after at most as many stages as there are
cubes (`CoreLean.WilsonLoop.Cubes.cascadeStep_cascadeLimit`). -/
noncomputable def cascadeLimit (Λ0 : Finset (Fin 4 → ZMod m)) : Finset (Fin 4 → ZMod m) :=
  cascade w bad Λ0 (Fintype.card (Fin 4 → ZMod m))

variable {w bad} {Λ0 : Finset (Fin 4 → ZMod m)}

theorem cascadeStep_subset (Λ' : Finset (Fin 4 → ZMod m)) : cascadeStep w bad Λ' ⊆ Λ' :=
  (fill_subset _ _).trans sdiff_subset

theorem cascade_succ (i : ℕ) :
    cascade w bad Λ0 (i + 1) = cascadeStep w bad (cascade w bad Λ0 i) :=
  Function.iterate_succ_apply' _ _ _

/-- The sets of the cascade decrease. -/
theorem cascade_anti {i i' : ℕ} (h : i ≤ i') : cascade w bad Λ0 i' ⊆ cascade w bad Λ0 i := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => rw [cascade_succ]; exact (cascadeStep_subset _).trans ih

/-- Once two consecutive sets of the cascade coincide, the cascade is constant. -/
theorem cascade_eq_of_fixed {i : ℕ} (h : cascade w bad Λ0 (i + 1) = cascade w bad Λ0 i)
    {i' : ℕ} (hi : i ≤ i') : cascade w bad Λ0 i' = cascade w bad Λ0 i := by
  induction hi with
  | refl => rfl
  | step _ ih => rw [cascade_succ, ih, ← cascade_succ, h]

theorem card_cascade_add_le (N : ℕ)
    (h : ∀ i < N, cascade w bad Λ0 (i + 1) ≠ cascade w bad Λ0 i) :
    (cascade w bad Λ0 N).card + N ≤ Λ0.card := by
  induction N with
  | zero => simp [cascade]
  | succ N ih =>
    have h1 := ih fun i hi => h i (by omega)
    have h2 : (cascade w bad Λ0 (N + 1)).card < (cascade w bad Λ0 N).card :=
      card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨cascade_anti (Nat.le_succ N), h N (by omega)⟩)
    omega

/-- The final value of the cascade is a fixed point of its stages (Core, `lem:region-cascade`(i):
the sets `Λ^{(i)}` decrease and are constant from some `i` on). -/
theorem cascadeStep_cascadeLimit :
    cascadeStep w bad (cascadeLimit w bad Λ0) = cascadeLimit w bad Λ0 := by
  have : ∃ i ≤ Fintype.card (Fin 4 → ZMod m),
      cascade w bad Λ0 (i + 1) = cascade w bad Λ0 i := by
    by_contra! h
    have := card_cascade_add_le (w := w) (bad := bad) (Λ0 := Λ0)
      (Fintype.card (Fin 4 → ZMod m) + 1) fun i hi => h i (by omega)
    have := card_le_univ Λ0
    omega
  obtain ⟨i, hi, hfix⟩ := this
  rw [cascadeLimit, ← cascade_succ, cascade_eq_of_fixed hfix (by omega : i ≤ _ + 1),
    cascade_eq_of_fixed hfix hi]

theorem cascadeLimit_subset_cascade (i : ℕ) :
    cascadeLimit w bad Λ0 ⊆ cascade w bad Λ0 i := by
  rcases le_total i (Fintype.card (Fin 4 → ZMod m)) with h | h
  · exact cascade_anti h
  · have hfix : cascade w bad Λ0 (Fintype.card (Fin 4 → ZMod m) + 1) =
        cascade w bad Λ0 (Fintype.card (Fin 4 → ZMod m)) := by
      rw [cascade_succ]; exact cascadeStep_cascadeLimit
    rw [cascade_eq_of_fixed hfix h]
    exact Subset.rfl

theorem cascadeLimit_subset : cascadeLimit w bad Λ0 ⊆ Λ0 := cascadeLimit_subset_cascade 0

/-- No cube of the final value touches a cube of `bad` of it: no bond of `𝖻^∂(Λ_{n+1})` fails
the test (Core, `lem:region-cascade`(i)). -/
theorem disjoint_cascadeLimit_enlarge_bad :
    Disjoint (cascadeLimit w bad Λ0) (enlarge (bad (cascadeLimit w bad Λ0))) := by
  have h := (cascadeStep_cascadeLimit (w := w) (bad := bad) (Λ0 := Λ0)).symm.subset
  rw [Finset.disjoint_right]
  intro c hc hc'
  exact (mem_sdiff.1 (fill_subset _ _ (h hc'))).2 hc

/-- The final value of the cascade equals its filling (Core, `lem:region-cascade`(i)). -/
theorem fill_cascadeLimit : fill w (cascadeLimit w bad Λ0) = cascadeLimit w bad Λ0 := by
  conv_rhs => rw [← cascadeStep_cascadeLimit (w := w) (bad := bad) (Λ0 := Λ0)]
  rw [cascadeStep, sdiff_eq_self_of_disjoint disjoint_cascadeLimit_enlarge_bad]

/-- **Two cascades agree when their functions agree on the sets of the first.** -/
theorem cascade_congr {bad' : Finset (Fin 4 → ZMod m) → Finset (Fin 4 → ZMod m)}
    (h : ∀ i, bad (cascade w bad Λ0 i) = bad' (cascade w bad Λ0 i)) (i : ℕ) :
    cascade w bad Λ0 i = cascade w bad' Λ0 i := by
  induction i with
  | zero => simp only [cascade, Function.iterate_zero_apply]
  | succ i ih => rw [cascade_succ, cascade_succ, ← ih, cascadeStep, cascadeStep, h i]

/-- **Two cascades have the same final value when their functions agree on the sets of the
first.** -/
theorem cascadeLimit_congr {bad' : Finset (Fin 4 → ZMod m) → Finset (Fin 4 → ZMod m)}
    (h : ∀ i, bad (cascade w bad Λ0 i) = bad' (cascade w bad Λ0 i)) :
    cascadeLimit w bad Λ0 = cascadeLimit w bad' Λ0 :=
  cascade_congr h _

/-- No cube of `bad Λ^{(i)}`, at any stage `i`, lies in `Λ_{n+1}^∼` (Core,
`lem:region-cascade`(v)). -/
theorem disjoint_enlarge_cascadeLimit_bad (i : ℕ) :
    Disjoint (enlarge (cascadeLimit w bad Λ0)) (bad (cascade w bad Λ0 i)) := by
  rw [Finset.disjoint_left]
  intro Q hQ hQbad
  obtain ⟨P, hP, hPQ⟩ := mem_enlarge.1 hQ
  have hP' := cascadeLimit_subset_cascade (i + 1) hP
  rw [cascade_succ] at hP'
  exact (mem_sdiff.1 (fill_subset _ _ hP')).2 (mem_enlarge.2 ⟨Q, hQbad, hPQ.symm⟩)

end Cubes

end WilsonLoop

end CoreLean
