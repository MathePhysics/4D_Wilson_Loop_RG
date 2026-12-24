module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# Integration of a series term by term, for an arbitrary index set

`hasSum_integral_of_summable_bound`: if `‖F(x)_i‖ ≤ w(x)b_i` for almost every `x` and all `i`, with `w` integrable
and `(b_i)` summable, the terms measurable and `Σ_iF(x)_i = T(x)` almost everywhere, then
`Σ_i∫F(x)_i dμ = ∫T dμ`. The index set need not be countable: the terms with `b_i = 0` vanish almost everywhere
(uniformly in `i`), and the others form a countable set, on which dominated convergence applies.
-/

open MeasureTheory

namespace CoreLean
namespace SRSum

theorem hasSum_integral_of_summable_bound {α ι F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : α → ι → F} {T : α → F} {b : ι → ℝ} {w : α → ℝ}
    (hb : Summable b) (hw : Integrable w μ)
    (hmeas : ∀ i, AEStronglyMeasurable (fun x => G x i) μ)
    (hbound : ∀ᵐ x ∂μ, ∀ i, ‖G x i‖ ≤ w x * b i)
    (hsum : ∀ᵐ x ∂μ, HasSum (G x) (T x)) :
    HasSum (fun i => ∫ x, G x i ∂μ) (∫ x, T x ∂μ) := by
  set s := Function.support b with hs
  have hsc : s.Countable := hb.countable_support
  have : Countable s := hsc.to_subtype
  -- off the support of `b` the terms vanish
  have hzero : ∀ᵐ x ∂μ, ∀ i, i ∉ s → G x i = 0 := by
    filter_upwards [hbound] with x hx i hi
    have : b i = 0 := by simpa [hs] using hi
    exact norm_le_zero_iff.mp (by simpa [this] using hx i)
  have hsupp : Function.support (fun i => ∫ x, G x i ∂μ) ⊆ s := by
    intro i hi
    by_contra h
    apply hi
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hzero] with x hx
    exact hx i h
  rw [← hasSum_subtype_iff_of_support_subset hsupp]
  refine hasSum_integral_of_dominated_convergence (fun (i : s) x => w x * b i) (fun i => hmeas i)
    (fun i => by filter_upwards [hbound] with x hx; exact hx i) ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun x => (hb.comp_injective Subtype.coe_injective).mul_left (w x)
  · have : (fun x => ∑' (i : s), w x * b i) = fun x => w x * ∑' (i : s), b i := funext fun x => tsum_mul_left
    rw [this]
    exact hw.mul_const _
  · filter_upwards [hsum, hzero] with x hx hz
    have hsx : Function.support (G x) ⊆ s := fun i hi => by
      by_contra h
      exact hi (hz i h)
    exact (hasSum_subtype_iff_of_support_subset hsx).mpr hx

end SRSum
end CoreLean
