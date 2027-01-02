module

public import CoreLean.WilsonLoop.Proof.SummedLoopVersion
import CoreLean.WilsonLoop.Proof.StoppingTermsBasic

/-!
# Choosing the values of a summed loop — Supplement `prop:ensemble-operation`(ii)

## Main statements

* `ae_eq_of_isSummedLoop_of_isSummedLoop` compares two versions of one loop on each term.
* `exists_collected` makes a given version agree everywhere on the nonzero set of the
  integrand with a specified function, and prescribes its values elsewhere.

## Implementation notes

The relation `IsSummedLoop` tests sums against functions of the retained observables.
Only its output has to be bounded and measurable. Uniqueness uses the measure of each key,
then pulls the equality back to each term. Collection itself needs no finiteness assumption.

## References

Supplement `prop:ensemble-operation`(ii), [WL] `eq:flat-value-ratio`. Identifying the explicit
quotient with a version and choosing common values on flat terms are separate steps.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace CoreLean.WilsonLoop.TermExpansion

universe u v w

variable {V : Type v} [MeasurableSpace V] {κ Ω : Type*} [MeasurableSpace Ω]
  {𝔈 : TermExpansion.{u, v, w} V} {k : 𝔈.Index → κ} {obs : ∀ i, (𝔈.term i).Field → Ω}
  {W W' W'' : ∀ i, (𝔈.term i).Field → ℂ}

/-- The sums of Supplement `prop:ensemble-operation`(ii) can be compared in the reverse
direction when the original loop too is bounded and measurable. -/
theorem IsSummedLoop.symm (h : 𝔈.IsSummedLoop k obs W W') (hm : ∀ i, Measurable (W i))
    (hb : ∃ B, ∀ i y, ‖W i y‖ ≤ B) : 𝔈.IsSummedLoop k obs W' W where
  measurable := hm
  exists_norm_le := hb
  integral_eq j f hf hB := (h.integral_eq j f hf hB).symm

/-- Two versions of the same loop in Supplement `prop:ensemble-operation`(ii), each a bounded
measurable function of the observables for each key, agree almost everywhere on every term.
The original loop need not itself be a function of the observables. -/
theorem ae_eq_of_isSummedLoop_of_isSummedLoop [Finite 𝔈.Index]
    (hmass : ∀ i, (𝔈.term i).mass ≠ ∞) (hobs : ∀ i, Measurable (obs i))
    {g g' : κ → Ω → ℂ}
    (h : 𝔈.IsSummedLoop k obs W fun i y ↦ g (k i) (obs i y))
    (h' : 𝔈.IsSummedLoop k obs W fun i y ↦ g' (k i) (obs i y))
    (hg : IsKeyTest g) (hg' : IsKeyTest g') (i : 𝔈.Index) :
    (fun y ↦ g (k i) (obs i y)) =ᵐ[(𝔈.term i).weighted] fun y ↦ g' (k i) (obs i y) := by
  have hgg' : 𝔈.IsSummedLoop k obs (fun i y ↦ g (k i) (obs i y))
      (fun i y ↦ g' (k i) (obs i y)) := by
    refine ⟨h'.measurable, h'.exists_norm_le, fun j f hf hB ↦ ?_⟩
    exact (h'.integral_eq j f hf hB).trans (h.integral_eq j f hf hB).symm
  have he := hgg'.ae_eq_of_factorsThrough hmass hobs hg hg' (k i)
  exact (ae_keyMeasure_iff (𝔈 := 𝔈) (k := k) hobs (k i)
    (measurableSet_eq_fun (hg (k i)).1 (hg' (k i)).1)).1 he ⟨i, rfl⟩

/-- The sums in Supplement `prop:ensemble-operation`(ii) are unchanged by almost everywhere
replacement on each term by a uniformly bounded measurable loop. -/
theorem IsSummedLoop.congr_ae (h : 𝔈.IsSummedLoop k obs W W') (hm : ∀ i, Measurable (W'' i))
    (hb : ∃ B, ∀ i y, ‖W'' i y‖ ≤ B)
    (e : ∀ i, W'' i =ᵐ[(𝔈.term i).weighted] W' i) : 𝔈.IsSummedLoop k obs W W'' where
  measurable := hm
  exists_norm_le := hb
  integral_eq j f hf hB := by
    rw [← h.integral_eq j f hf hB]
    exact finsum_congr fun i ↦ integral_congr_ae <|
      (e i.1).mono fun y hy ↦ congrArg (f (obs i.1 y) * ·) hy

/-- **Collection** for Supplement `prop:ensemble-operation`(ii). Assume that on the nonzero set
of the integrand, `f` is bounded, measurable after extension by zero, and agrees almost
everywhere with a summed loop. Use `f` there and the prescribed bounded measurable loop `r`
elsewhere. The weighted measure gives the zero set of the integrand measure zero. -/
theorem exists_collected
    (h : 𝔈.IsSummedLoop k obs W W') {f r : ∀ i, (𝔈.term i).Field → ℂ}
    (hf : ∀ i, Measurable ({y | (𝔈.term i).integrand y ≠ 0}.indicator (f i)))
    (hr : ∀ i, Measurable (r i)) {B : ℝ}
    (hfB : ∀ i y, (𝔈.term i).integrand y ≠ 0 → ‖f i y‖ ≤ B) (hrB : ∀ i y, ‖r i y‖ ≤ B)
    (e : ∀ i, ∀ᵐ y ∂(𝔈.term i).weighted, (𝔈.term i).integrand y ≠ 0 → f i y = W' i y) :
    ∃ v, 𝔈.IsSummedLoop k obs W v ∧ (∀ i y, (𝔈.term i).integrand y ≠ 0 → v i y = f i y) ∧
      ∀ i y, (𝔈.term i).integrand y = 0 → v i y = r i y := by
  classical
  let v (i : 𝔈.Index) (y : (𝔈.term i).Field) :=
    if (𝔈.term i).integrand y = 0 then r i y else
      ({x | (𝔈.term i).integrand x ≠ 0}.indicator (f i)) y
  have hon : ∀ i y, (𝔈.term i).integrand y ≠ 0 → v i y = f i y := by
    intro i y hy
    exact (ite_eq_right hy).trans (Set.indicator_of_mem hy _)
  have hoff : ∀ i y, (𝔈.term i).integrand y = 0 → v i y = r i y :=
    fun _ _ hy ↦ ite_eq_left hy
  refine ⟨v, h.congr_ae (fun i ↦ ?_) ⟨B, fun i y ↦ ?_⟩ (fun i ↦ ?_), hon, hoff⟩
  · exact Measurable.ite (measurableSet_eq_fun (𝔈.term i).measurable_integrand measurable_const)
      (hr i) (hf i)
  · by_cases hy : (𝔈.term i).integrand y = 0
    · rw [hoff i y hy]
      exact hrB i y
    · rw [hon i y hy]
      exact hfB i y hy
  · have hs : ∀ᵐ y ∂(𝔈.term i).weighted, (𝔈.term i).integrand y ≠ 0 :=
      ExpansionTerm.ae_weighted_of_integrand_ne_zero fun _ h ↦ h
    filter_upwards [e i, hs] with y he hy
    exact (hon i y hy).trans (he hy)

end CoreLean.WilsonLoop.TermExpansion
