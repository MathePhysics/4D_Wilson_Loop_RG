module

public import CoreLean.WilsonLoop.Core.LayerCubes
public import CoreLean.WilsonLoop.Core.StepLocality
public import CoreLean.WilsonLoop.Core.StepWeights

/-!
# The constant of a step is a sum over the cubes — `lem:step-constant-locality`

A step changes the number `Ẽ` of a term (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:local-density`) by `- E^{(n)}_0(Ω_{n+1}) - a #𝖻^*(Λ_{n+1}) - b #(Λ_{n+1})^{(n+1)}_b`, with
`a = ½ dim 𝔤 log (2π/γ_r)` and `b = 3 dim 𝔤 log L` (`lem:step-constant-locality`).  This file proves
the second statement of the lemma: this number is a sum over the cubes `□` of `𝗌_{n+1}` of numbers
which depend on `Ω_{n+1}` and `Λ_{n+1}` in `□^{∼1}` only.

## Main definitions

* `CoreLean.WilsonLoop.stepConstantChange`: the change of `Ẽ` by a step, for real numbers `a`, `b`.
* `CoreLean.WilsonLoop.stepConstantAt`: the part of the change which belongs to a cube.

## Main statements

* `sum_stepConstantAt`: the change is the sum of its parts.
* `stepConstantAt_congr`: the part of `□` reads the sets in `□^{∼1}` only.

## Implementation notes

* A bond of `T^{(n)}` or `T^{(n+1)}` is counted in the cube of its first end, and a point in its
  cube.  Whether a bond of `T^{(n)}` is central does not depend on the regions, which are unions of
  cells of `T^{(n+1)}` (`Scales.centralBondAt_ne_of_mem_stepStarBonds`), so that whether it lies in
  `𝖻^*(Ω)` is decided at its ends.
* The first statement of the lemma, the formula for the new `Ẽ`, reads the action of a new term,
  which does not have the new constant in the library yet; the numbers `a` and `b` are arbitrary
  here.

## References

* Core, `lem:step-constant-locality`, `eq:step-constant`, `def:local-density`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup Blocks

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] (hG : G.LieInput) {C : CubeSystem}
  {n : ℕ} (hk : n < C.k) (g ε a b : ℝ)

/-- **The change of the number `Ẽ` by a step** (Core, `lem:step-constant-locality`) with the regions
`Ω = Ω_{n+1}` and `Λ = Λ_{n+1}`: `- E^{(n)}_0(Ω) - a #𝖻^*(Λ) - b #Λ^{(n+1)}_b`, where `Λ^{(n+1)}_b`
is the set of the bonds of `T^{(n+1)}` with both ends in `Λ`; in the Core
`a = ½ dim 𝔤 log (2π/γ_r)` and `b = 3 dim 𝔤 log L`. -/
def stepConstantChange (Ω Λ : Finset (Site C.size)) : ℝ :=
  -stepConstant hG C.toScales n hk g ε Ω - a * #(C.stepStarBonds n hk Λ) -
    b * #(C.bondsWithin (n + 1) hk Λ)

/-- **The part of a cube `□` of `𝗌_{n+1}` in the change of `Ẽ` by a step** (Core,
`lem:step-constant-locality`): the bonds with their first end in `□` and the points in `□`. -/
def stepConstantAt (c : (C.s (n + 1) hk).Idx) (Ω Λ : Finset (Site C.size)) : ℝ :=
  -(#((C.stepStarBonds n hk Ω).filter fun e ↦
      C.pointCube n hk.le (C.s (n + 1) hk) e.2 = c) * haarBondConstant hG g -
    (C.L ^ 4 - 1 : ℕ) * #(((C.cells (n + 1) hk).pointsIn Ω).filter fun y ↦
      C.pointCube (n + 1) hk (C.s (n + 1) hk) y = c) *
        Real.log (gaugeNormalisation G g ε)) -
    a * #((C.stepStarBonds n hk Λ).filter fun e ↦
      C.pointCube n hk.le (C.s (n + 1) hk) e.2 = c) -
    b * #((C.bondsWithin (n + 1) hk Λ).filter fun e ↦
      C.pointCube (n + 1) hk (C.s (n + 1) hk) e.2 = c)

/-- **`lem:step-constant-locality`** (Core), the sum: the change of `Ẽ` by a step is the sum of its
parts over the cubes of `𝗌_{n+1}`. -/
theorem sum_stepConstantAt (Ω Λ : Finset (Site C.size)) :
    ∑ c, stepConstantAt hG hk g ε a b c Ω Λ = stepConstantChange hG hk g ε a b Ω Λ := by
  have key : ∀ {β : Type} (S : Finset β) (f : β → (C.s (n + 1) hk).Idx),
      ∑ c, (#(S.filter fun e ↦ f e = c) : ℝ) = #S := fun S f ↦ by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := univ) fun _ _ ↦ mem_coe.2 (mem_univ _)]
    push_cast
    rfl
  simp only [stepConstantAt, stepConstantChange, stepConstant, sum_sub_distrib, sum_neg_distrib,
    ← mul_sum, ← sum_mul, key]

/-- A site within the side of a cell of `T^{(n+1)}` of a point `x` of a lattice `T^{(j)}` lies in
`□^{∼1}` for the cube `□` of `𝗌_{n+1}` of `x`. -/
private theorem mem_nbhd_of_dinf_le {j : ℕ} {hj : j ≤ C.k} {x : (C.cells j hj).Idx}
    {y : Site C.size} (h : dinf y ((C.cells j hj).centre x) ≤ C.L ^ (n + 1)) :
    y ∈ (CubeSystem.HistorySlot.last hk (C.pointCube j hj (C.s (n + 1) hk) x)).nbhd 1 :=
  CubeSystem.HistorySlot.mem_nbhd_one_of_dinf_le (mem_sites_cubeOf _) h

/-- **`lem:step-constant-locality`** (Core), the locality: the part of a cube `□` of `𝗌_{n+1}` in
the change of `Ẽ` by a step depends on the regions `Ω_{n+1}` and `Λ_{n+1}` in `□^{∼1}` only.  The
regions of a step are unions of cubes of `𝗋_{n+1}`; that they are unions of cells of `T^{(n+1)}`
suffices, which holds for the sets of every label. -/
theorem stepConstantAt_congr {c : (C.s (n + 1) hk).Idx} {Ω Ω' Λ Λ' : Finset (Site C.size)}
    (uΩ : (C.cells (n + 1) hk).IsUnion Ω) (uΩ' : (C.cells (n + 1) hk).IsUnion Ω')
    (uΛ : (C.cells (n + 1) hk).IsUnion Λ) (uΛ' : (C.cells (n + 1) hk).IsUnion Λ')
    (hΩ : ∀ x ∈ (CubeSystem.HistorySlot.last hk c).nbhd 1, x ∈ Ω ↔ x ∈ Ω')
    (hΛ : ∀ x ∈ (CubeSystem.HistorySlot.last hk c).nbhd 1, x ∈ Λ ↔ x ∈ Λ') :
    stepConstantAt hG hk g ε a b c Ω Λ = stepConstantAt hG hk g ε a b c Ω' Λ' := by
  have hstar : ∀ {Ω Ω' : Finset (Site C.size)}, (C.cells (n + 1) hk).IsUnion Ω →
      (∀ x ∈ (CubeSystem.HistorySlot.last hk c).nbhd 1, x ∈ Ω → x ∈ Ω') →
      ((C.stepStarBonds n hk Ω).filter fun e ↦
        C.pointCube n hk.le (C.s (n + 1) hk) e.2 = c) ⊆
      (C.stepStarBonds n hk Ω').filter fun e ↦
        C.pointCube n hk.le (C.s (n + 1) hk) e.2 = c := by
    intro Ω Ω' u h e he
    obtain ⟨heΩ, hc⟩ := mem_filter.1 he
    subst hc
    refine mem_filter.2 ⟨Scales.mem_stepStarBonds_of_mem_bondsMeeting u heΩ ?_, rfl⟩
    have hpow : C.L ^ n ≤ C.L ^ (n + 1) := Nat.pow_le_pow_right C.L_pos n.le_succ
    exact Scales.mem_bondsMeeting.2 ((Scales.mem_bondsMeeting.1
      (C.stepStarBonds_subset _ _ _ heΩ)).imp
      (h _ (mem_nbhd_of_dinf_le hk (by simp)))
      (h _ (mem_nbhd_of_dinf_le hk (by
        rw [dinf_comm]
        exact (dinf_centre_add_unit_le _ _ _).trans hpow))))
  have hstar' : ∀ {Ω Ω' : Finset (Site C.size)}, (C.cells (n + 1) hk).IsUnion Ω →
      (C.cells (n + 1) hk).IsUnion Ω' →
      (∀ x ∈ (CubeSystem.HistorySlot.last hk c).nbhd 1, (x ∈ Ω ↔ x ∈ Ω')) → _ :=
    fun u u' h ↦
      Subset.antisymm (hstar u fun x hx ↦ (h x hx).1) (hstar u' fun x hx ↦ (h x hx).2)
  have hpt : ((C.cells (n + 1) hk).pointsIn Ω).filter (fun y ↦
      C.pointCube (n + 1) hk (C.s (n + 1) hk) y = c) =
      ((C.cells (n + 1) hk).pointsIn Ω').filter fun y ↦
      C.pointCube (n + 1) hk (C.s (n + 1) hk) y = c := by
    ext y
    simp only [mem_filter, mem_pointsIn]
    refine and_congr_left fun hc ↦ ?_
    subst hc
    exact hΩ _ (mem_nbhd_of_dinf_le hk (by simp))
  have hb : (C.bondsWithin (n + 1) hk Λ).filter (fun e ↦
      C.pointCube (n + 1) hk (C.s (n + 1) hk) e.2 = c) =
      (C.bondsWithin (n + 1) hk Λ').filter fun e ↦
      C.pointCube (n + 1) hk (C.s (n + 1) hk) e.2 = c := by
    ext e
    simp only [mem_filter, Scales.mem_bondsWithin]
    refine and_congr_left fun hc ↦ ?_
    subst hc
    exact and_congr (hΛ _ (mem_nbhd_of_dinf_le hk (by simp))) (hΛ _ (mem_nbhd_of_dinf_le hk (by
      rw [dinf_comm]
      exact dinf_centre_add_unit_le _ _ _)))
  rw [stepConstantAt, stepConstantAt, hstar' uΩ uΩ' hΩ, hstar' uΛ uΛ' hΛ, hpt, hb]

end WilsonLoop

end CoreLean
