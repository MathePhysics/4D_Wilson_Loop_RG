module

public import Mathlib.MeasureTheory.Group.FundamentalDomain

@[expose] public section

/-!
# Translates of periodic functions on a fundamental domain of a subgroup of translations

Let `G` be a countable additive subgroup of a commutative measurable group `E` with an invariant
measure `μ`, acting on `E` by translations, and `s` a fundamental domain of `G`.  For a
`G`-periodic function `f` and any `p : E`, the translate `x ↦ f (x + p)` has the same integral
over `s` as `f`: the set `s - p` is another fundamental domain
(`MeasureTheory.IsAddFundamentalDomain.preimage_add_right`), and Mathlib compares the integrals
of a periodic function over two fundamental domains
(`MeasureTheory.IsAddFundamentalDomain.setIntegral_eq`).

## Main statements

* `MeasureTheory.IsAddFundamentalDomain.setIntegral_comp_add_right`:
  `∫ x in s, f (x + p) ∂μ = ∫ x in s, f x ∂μ`.
* `MeasureTheory.IsAddFundamentalDomain.integrableOn_comp_add_right_iff`: `x ↦ f (x + p)` is
  integrable on `s` iff `f` is.
* `MeasureTheory.IsAddFundamentalDomain.measure_preimage_add_right_inter`,
  `MeasureTheory.IsAddFundamentalDomain.ae_restrict_comp_add_right_iff`: the same for the
  measure of a `G`-invariant measurable set, and for a `G`-invariant property almost everywhere
  on `s`.

A Mathlib candidate, for `Mathlib/MeasureTheory/Group/FundamentalDomain.lean`.

## References

* Balaban supplement, `lem:one-loop-lipschitz`: "by periodicity the integral of `d(q + p)^{-s}`
  over a set on which `d(q + p) < ϱ` is at most the same".
-/

open Set Function
open scoped Pointwise

namespace MeasureTheory.IsAddFundamentalDomain

variable {E : Type*} [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd E] {μ : Measure E}
  [μ.IsAddLeftInvariant] {G : AddSubgroup E} {s : Set E}

omit [MeasurableSpace E] in
/-- `(g + x) + p = g + (x + p)` for the action of a subgroup by translations. -/
private theorem vadd_add (g : G) (x p : E) : (g +ᵥ x) + p = (g : E) + (x + p) :=
  add_assoc _ _ _

/-- The translate `s - p` of a fundamental domain `s` of a subgroup of translations is a
fundamental domain: the preimage form of `MeasureTheory.IsAddFundamentalDomain.vadd_of_comm`. -/
theorem preimage_add_right (hs : IsAddFundamentalDomain G s μ) (p : E) :
    IsAddFundamentalDomain G ((· + p) ⁻¹' s) μ := by
  have h : (· + p) ⁻¹' s = -p +ᵥ s := by
    ext x
    simp [mem_vadd_set_iff_neg_vadd_mem, add_comm]
  rw [h]
  exact hs.vadd_of_comm (-p)

variable [Countable G]

/-- The measure of the part in a fundamental domain `s` of the translate of a `G`-invariant
measurable set `A` is that of `A`. -/
theorem measure_preimage_add_right_inter (hs : IsAddFundamentalDomain G s μ) {A : Set E}
    (hA₀ : MeasurableSet A) (hA : ∀ g ∈ G, ∀ x, g + x ∈ A ↔ x ∈ A) (p : E) :
    μ ((· + p) ⁻¹' A ∩ s) = μ (A ∩ s) := by
  rw [hs.measure_set_eq (hs.preimage_add_right p) (measurable_add_const p hA₀) fun g ↦ by
    ext x
    simp only [mem_preimage, vadd_add]
    exact hA g g.2 _, ← preimage_inter]
  exact (measurePreserving_add_right μ p).measure_preimage_emb (measurableEmbedding_addRight p) _

/-- A `G`-invariant measurable property holds for `x + p` for almost every `x` of a fundamental
domain iff it holds almost everywhere on the fundamental domain. -/
theorem ae_restrict_comp_add_right_iff (hs : IsAddFundamentalDomain G s μ) {P : E → Prop}
    (hP₀ : MeasurableSet {x | P x}) (hP : ∀ g ∈ G, ∀ x, P (g + x) ↔ P x) (p : E) :
    (∀ᵐ x ∂μ.restrict s, P (x + p)) ↔ ∀ᵐ x ∂μ.restrict s, P x := by
  have h := hs.measure_preimage_add_right_inter hP₀.compl
    (fun g hg x ↦ not_congr (hP g hg x)) p
  rw [ae_iff, ae_iff]
  change μ.restrict s ((· + p) ⁻¹' {x | P x}ᶜ) = 0 ↔ μ.restrict s {x | P x}ᶜ = 0
  rw [Measure.restrict_apply hP₀.compl,
    Measure.restrict_apply (measurable_add_const p hP₀.compl), h]

variable {F : Type*} [NormedAddCommGroup F]

/-- The translate `x ↦ f (x + p)` of a `G`-periodic function `f` is integrable on a fundamental
domain iff `f` is. -/
theorem integrableOn_comp_add_right_iff (hs : IsAddFundamentalDomain G s μ) {f : E → F}
    (hf : ∀ g ∈ G, ∀ x, f (g + x) = f x) (p : E) :
    IntegrableOn (fun x ↦ f (x + p)) s μ ↔ IntegrableOn f s μ := by
  rw [hs.integrableOn_iff (hs.preimage_add_right p) (f := fun x ↦ f (x + p)) fun g x ↦ by
    rw [vadd_add]; exact hf g g.2 _]
  exact (measurePreserving_add_right μ p).integrableOn_comp_preimage
    (measurableEmbedding_addRight p)

/-- **The integral over a fundamental domain of a translate of a periodic function**:
`∫ x in s, f (x + p) ∂μ = ∫ x in s, f x ∂μ` for a `G`-periodic function `f`. -/
theorem setIntegral_comp_add_right [NormedSpace ℝ F] (hs : IsAddFundamentalDomain G s μ)
    {f : E → F} (hf : ∀ g ∈ G, ∀ x, f (g + x) = f x) (p : E) :
    ∫ x in s, f (x + p) ∂μ = ∫ x in s, f x ∂μ := by
  rw [hs.setIntegral_eq (hs.preimage_add_right p) (f := fun x ↦ f (x + p)) fun g x ↦ by
    rw [vadd_add]; exact hf g g.2 _]
  exact (measurePreserving_add_right μ p).setIntegral_preimage_emb
    (measurableEmbedding_addRight p) f s

end MeasureTheory.IsAddFundamentalDomain
