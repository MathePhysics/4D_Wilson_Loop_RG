module

public import Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Peeling one coordinate off an integral over the functions on a finite set

For a family of σ-finite measures `μ i` on spaces `X i` and a finite set `s` of indices, the
integral of `f (updateFinset x s y)` over the functions `y` on `s`, against the product of the
`μ i`, is the Bochner analogue of `MeasureTheory.lmarginal` (`∫⋯∫⁻_s, f ∂μ`). This file proves
its Fubini decompositions, the analogues of `lmarginal_union`, `lmarginal_singleton` and
`lmarginal_insert`:

* `MeasureTheory.integral_updateFinset_union`: the integral over `s ∪ t` (disjoint) is the
  iterated integral over `s`, then over `t`;
* `MeasureTheory.integral_updateFinset_eq_integral_sdiff`: the integral over `t ⊇ s` is the
  iterated integral over `t \ s`, then over `s`;
* `MeasureTheory.integral_updateFinset_singleton`: the integral over `{i}` is the integral
  against `μ i` of `f (update x i xᵢ)`;
* `MeasureTheory.integral_updateFinset_insert`: the integral over `insert i s` is the integral
  against `μ i` of the integral over `s` at `update x i xᵢ`.

Unlike the lower integrals, the decompositions need the integrability of the integrand on the
product.

## Implementation notes

Mathlib candidates, next to `Mathlib/MeasureTheory/Integral/Marginal.lean`.
-/

@[expose] public section

open Function

namespace MeasureTheory

variable {δ : Type*} [DecidableEq δ] {X : δ → Type*} [∀ i, MeasurableSpace (X i)]
  (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Fubini for the integrals over the functions on a disjoint union of finite sets**: the
integral of `f (updateFinset x (s ∪ t) y)` is the iterated integral over the functions on `s`,
then on `t`. The Bochner analogue of `lmarginal_union`. -/
theorem integral_updateFinset_union {s t : Finset δ} (hst : Disjoint s t) (f : (∀ i, X i) → E)
    (x : ∀ i, X i)
    (hf : Integrable (fun y ↦ f (updateFinset x (s ∪ t) y)) (Measure.pi fun i : ↥(s ∪ t) ↦ μ i)) :
    ∫ y, f (updateFinset x (s ∪ t) y) ∂Measure.pi (fun i : ↥(s ∪ t) ↦ μ i) =
      ∫ y, ∫ z, f (updateFinset (updateFinset x s y) t z) ∂Measure.pi (fun i : ↥t ↦ μ i)
        ∂Measure.pi (fun i : ↥s ↦ μ i) := by
  have he := measurePreserving_piFinsetUnion hst μ
  have hf' : Integrable (fun p ↦ f (updateFinset x (s ∪ t) (MeasurableEquiv.piFinsetUnion X hst p)))
      ((Measure.pi fun i : ↥s ↦ μ i).prod (Measure.pi fun i : ↥t ↦ μ i)) :=
    (he.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hf
  rw [← he.integral_comp' (fun y ↦ f (updateFinset x (s ∪ t) y)), integral_prod _ hf']
  simp_rw [updateFinset_updateFinset hst]
  rfl

/-- **Fubini for the integrals over the functions on a finite set `t` and a subset `s`**: the
integral over the functions on `t` is the iterated integral over the functions on `t \ s`, then on
`s`. -/
theorem integral_updateFinset_eq_integral_sdiff {s t : Finset δ} (h : s ⊆ t) (f : (∀ i, X i) → E)
    (x : ∀ i, X i)
    (hf : Integrable (fun y ↦ f (updateFinset x t y)) (Measure.pi fun i : ↥t ↦ μ i)) :
    ∫ y, f (updateFinset x t y) ∂Measure.pi (fun i : ↥t ↦ μ i) =
      ∫ y, ∫ z, f (updateFinset (updateFinset x (t \ s) y) s z) ∂Measure.pi (fun i : ↥s ↦ μ i)
        ∂Measure.pi (fun i : ↥(t \ s) ↦ μ i) := by
  have hu := integral_updateFinset_union μ (Finset.sdiff_disjoint (s := s) (t := t)) f x
  rw [Finset.sdiff_union_of_subset h] at hu
  exact hu hf

omit [∀ i, SigmaFinite (μ i)] in
/-- The integral over the functions on `{i}` is the integral against `μ i` of
`f (update x i xᵢ)`. The Bochner analogue of `lmarginal_singleton`. -/
theorem integral_updateFinset_singleton (f : (∀ i, X i) → E) (x : ∀ i, X i) (i : δ) :
    ∫ y, f (updateFinset x {i} y) ∂Measure.pi (fun j : ↥({i} : Finset δ) ↦ μ j) =
      ∫ xᵢ, f (update x i xᵢ) ∂μ i := by
  rw [← ((measurePreserving_piUnique fun j : ↥({i} : Finset δ) ↦ μ j).symm _).integral_comp'
    (fun y ↦ f (updateFinset x {i} y))]
  simp only [update_eq_updateFinset]
  rfl

/-- **Peeling one coordinate off an integral over the functions on a finite set**: for `i ∉ s`,
the integral over the functions on `insert i s` is the integral against `μ i` of the integral
over the functions on `s` at `update x i xᵢ`. The Bochner analogue of `lmarginal_insert`. -/
theorem integral_updateFinset_insert {s : Finset δ} {i : δ} (hi : i ∉ s) (f : (∀ i, X i) → E)
    (x : ∀ i, X i)
    (hf : Integrable (fun y ↦ f (updateFinset x (insert i s) y))
      (Measure.pi fun j : ↥(insert i s) ↦ μ j)) :
    ∫ y, f (updateFinset x (insert i s) y) ∂Measure.pi (fun j : ↥(insert i s) ↦ μ j) =
      ∫ xᵢ, ∫ y, f (updateFinset (update x i xᵢ) s y) ∂Measure.pi (fun j : ↥s ↦ μ j) ∂μ i := by
  rw [Finset.insert_eq] at hf ⊢
  rw [integral_updateFinset_union μ (Finset.disjoint_singleton_left.2 hi) f x hf,
    integral_updateFinset_singleton μ (fun x' ↦ ∫ y, f (updateFinset x' s y) ∂_) x i]

end MeasureTheory
