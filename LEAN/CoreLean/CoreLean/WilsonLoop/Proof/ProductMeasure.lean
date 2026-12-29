module

public import Mathlib.MeasureTheory.Integral.Prod
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Integral
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.ProductPi

/-!
# Reflection positivity for a product of probability measures

This file contains the measure-theoretic core of the reflection positivity of lattice theories
(Osterwalder and Seiler; [WL] `lem:lattice-reflection-positivity`), for a finite product of
copies of a probability space.

The coordinates are divided into three classes: those "on the reflection plane" (`Z`), those "on
the positive side" (`P`), and the others.  A map `Θ` of the product space which preserves the
product measure, fixes the coordinates of `Z`, and computes the coordinates of `P` of the image
from the coordinates outside `P` and `Z`, is a *reflection*.  For a bounded measurable function
`f` of the coordinates of `P` and `Z`,

`∫ f(V) conj (f(Θ V)) dV = ∫ |∫ f(V_Z, W) dW|² dV ≥ 0`.

## Main definitions

* `MeasureTheory.planeMean ν Z f`: the mean of `f` over the coordinates outside `Z`.

## Main results

* `MeasureTheory.integral_mul_conj_comp_eq`: the identity above.

The proof exchanges coordinates of two independent points
(`MeasureTheory.measurePreserving_prodMk_piecewise_self`).
-/

@[expose] public section

open MeasureTheory Set

open scoped ComplexConjugate

noncomputable section

namespace MeasureTheory

variable {ι α : Type*}

section Reflection

variable [Fintype ι] [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
  (P Z : Set ι) [DecidablePred (· ∈ Z)]

/-- The mean of `f` over the coordinates outside `Z`, as a function of the coordinates
in `Z`. -/
def planeMean (f : (ι → α) → ℂ) (V : ι → α) : ℂ := ∫ W, f (Z.piecewise V W) ∂Measure.pi fun _ ↦ ν

/-- **Reflection positivity** for a product of copies of a probability space.  Let the map `Θ`
preserve the product measure, fix the coordinates in `Z`, and compute the coordinates in `P` of
the image from the coordinates outside `P` and `Z`.  Then, for a bounded measurable function `f`
of the coordinates in `P` and `Z`, the integral of `f · conj (f ∘ Θ)` is the integral of the
squared modulus of the mean of `f` over the coordinates outside `Z`. -/
theorem integral_mul_conj_comp_eq (hPZ : Disjoint P Z) {Θ : (ι → α) → ι → α}
    (hΘ : MeasurePreserving Θ (Measure.pi fun _ ↦ ν) (Measure.pi fun _ ↦ ν))
    (hΘZ : ∀ V, ∀ i ∈ Z, Θ V i = V i)
    (hΘP : ∀ V W, (∀ i ∉ P, i ∉ Z → V i = W i) → ∀ i ∈ P, Θ V i = Θ W i)
    {f : (ι → α) → ℂ} (hf : Measurable f) {C : ℝ} (hC : ∀ V, ‖f V‖ ≤ C)
    (hdep : ∀ V W, (∀ i ∈ P ∪ Z, V i = W i) → f V = f W) :
    ∫ V, f V * conj (f (Θ V)) ∂(Measure.pi fun _ ↦ ν) =
      ((∫ V, ‖planeMean ν Z f V‖ ^ 2 ∂(Measure.pi fun _ ↦ ν) : ℝ) : ℂ) := by
  classical
  replace hPZ : ∀ i ∈ P, i ∉ Z := fun _ hi ↦ Set.disjoint_left.1 hPZ hi
  set π : Measure (ι → α) := Measure.pi fun _ ↦ ν with hπ
  have hC0 : 0 ≤ C := by
    obtain ⟨V₀⟩ := nonempty_of_isProbabilityMeasure π
    exact (norm_nonneg _).trans (hC V₀)
  -- the reflected function and the coordinates on which it depends
  set g : (ι → α) → ℂ := fun V ↦ conj (f (Θ V)) with hg
  have hgm : Measurable g := Complex.continuous_conj.measurable.comp (hf.comp hΘ.measurable)
  have hgC : ∀ V, ‖g V‖ ≤ C := fun V ↦ by simpa [hg] using hC (Θ V)
  have hgdep : ∀ V W, (∀ i ∈ Pᶜ ∪ Z, V i = W i) → g V = g W := by
    intro V W h
    refine congrArg conj (hdep _ _ fun i hi ↦ ?_)
    rcases hi with hi | hi
    · exact hΘP V W (fun j hjP _ ↦ h j (Or.inl hjP)) i hi
    · rw [hΘZ _ _ hi, hΘZ _ _ hi, h i (Or.inr hi)]
  -- the two means
  set G : (ι → α) → ℂ := planeMean ν Z f with hG
  set H : (ι → α) → ℂ := fun V ↦ ∫ W, g (Z.piecewise V W) ∂π with hH
  have hfmix : Measurable fun p : (ι → α) × (ι → α) ↦ f (Z.piecewise p.1 p.2) :=
    hf.comp (measurable_fst.set_piecewise measurable_snd)
  have hgmix : Measurable fun p : (ι → α) × (ι → α) ↦ g (Z.piecewise p.1 p.2) :=
    hgm.comp (measurable_fst.set_piecewise measurable_snd)
  have hHm : StronglyMeasurable H := hgmix.stronglyMeasurable.integral_prod_right
  have hHC : ∀ V, ‖H V‖ ≤ C := fun V ↦ by
    simpa using norm_integral_le_of_norm_le_const (μ := π)
      (Filter.Eventually.of_forall fun W ↦ hgC (Z.piecewise V W))
  have hbdd : ∀ {F : (ι → α) × (ι → α) → ℂ}, Measurable F → (∀ p, ‖F p‖ ≤ C * C) →
      Integrable F (π.prod π) := fun hF hb ↦
    Integrable.of_bound hF.aestronglyMeasurable (C * C) (Filter.Eventually.of_forall hb)
  -- (c) the mean of the reflected function is the conjugate of the mean of the function
  have hHG : ∀ V, H V = conj (G V) := by
    intro V
    have h1 : ∀ W, g (Z.piecewise V W) = conj (f (Z.piecewise V (Θ W))) := by
      intro W
      refine congrArg conj (hdep _ _ fun i hi ↦ ?_)
      rcases hi with hi | hi
      · rw [piecewise_eq_of_notMem Z _ _ (hPZ i hi)]
        exact hΘP _ _ (fun j _ hjZ ↦ piecewise_eq_of_notMem Z _ _ hjZ) i hi
      · rw [hΘZ _ _ hi, piecewise_eq_of_mem Z _ _ hi, piecewise_eq_of_mem Z _ _ hi]
    have h2 : Measurable fun W ↦ conj (f (Z.piecewise V W)) :=
      Complex.continuous_conj.measurable.comp
        (hfmix.comp (measurable_const.prodMk measurable_id))
    simp only [hH, h1]
    rw [hΘ.integral_comp_of_aestronglyMeasurable (g := fun W ↦ conj (f (Z.piecewise V W)))
      h2.aestronglyMeasurable, integral_conj]
    rfl
  -- (a) the coordinates outside `P` and `Z` are replaced by those of an independent point
  have ha : ∫ V, f V * g V ∂π = ∫ V, f V * H V ∂π := by
    have h1 : ∫ V, f V * g V ∂π = ∫ p : (ι → α) × (ι → α), f p.1 * g p.1 ∂π.prod π := by
      simpa using (integral_fun_fst (μ := π) (ν := π) fun V ↦ f V * g V).symm
    have h2 := MeasurePreserving.integral_comp_of_aestronglyMeasurable
      (measurePreserving_prodMk_piecewise_self (P ∪ Z) fun _ ↦ ν)
      (g := fun p : (ι → α) × (ι → α) ↦ f p.1 * g p.1)
      ((hf.comp measurable_fst).mul (hgm.comp measurable_fst)).aestronglyMeasurable
    have h3 : ∀ p : (ι → α) × (ι → α),
        f ((P ∪ Z).piecewise p.1 p.2) * g ((P ∪ Z).piecewise p.1 p.2) =
          f p.1 * g (Z.piecewise p.1 p.2) := by
      intro p
      congr 1
      · exact hdep _ _ fun i hi ↦ piecewise_eq_of_mem (P ∪ Z) _ _ hi
      · refine hgdep _ _ fun i hi ↦ ?_
        by_cases hZ : i ∈ Z
        · rw [piecewise_eq_of_mem (P ∪ Z) _ _ (Or.inr hZ), piecewise_eq_of_mem Z _ _ hZ]
        · have hP : i ∉ P := hi.resolve_right hZ
          rw [piecewise_eq_of_notMem (P ∪ Z) _ _ (not_or.2 ⟨hP, hZ⟩),
            piecewise_eq_of_notMem Z _ _ hZ]
    rw [h1, ← h2]
    simp only [h3]
    have key : Integrable (fun p : (ι → α) × (ι → α) ↦ f p.1 * g (Z.piecewise p.1 p.2))
        (π.prod π) :=
      hbdd (F := fun p ↦ f p.1 * g (Z.piecewise p.1 p.2)) ((hf.comp measurable_fst).mul hgmix)
        fun p ↦ by rw [norm_mul]; exact mul_le_mul (hC _) (hgC _) (norm_nonneg _) hC0
    rw [integral_prod _ key]
    simp only [integral_const_mul, hH]
  -- (b) the coordinates in `P` are replaced by those of an independent point
  have hb : ∫ V, f V * H V ∂π = ∫ V, G V * H V ∂π := by
    have h1 : ∫ V, f V * H V ∂π = ∫ p : (ι → α) × (ι → α), f p.1 * H p.1 ∂π.prod π := by
      simpa using (integral_fun_fst (μ := π) (ν := π) fun V ↦ f V * H V).symm
    have h2 := MeasurePreserving.integral_comp_of_aestronglyMeasurable
      (measurePreserving_prodMk_piecewise_self Pᶜ fun _ ↦ ν)
      (g := fun p : (ι → α) × (ι → α) ↦ f p.1 * H p.1)
      ((hf.comp measurable_fst).aestronglyMeasurable.mul
        (hHm.comp_measurable measurable_fst).aestronglyMeasurable)
    have h3 : ∀ p : (ι → α) × (ι → α),
        f (Pᶜ.piecewise p.1 p.2) * H (Pᶜ.piecewise p.1 p.2) =
          f (Z.piecewise p.1 p.2) * H p.1 := by
      intro p
      congr 1
      · refine hdep _ _ fun i hi ↦ ?_
        rcases hi with hi | hi
        · rw [piecewise_eq_of_notMem Pᶜ _ _ (not_not.2 hi),
            piecewise_eq_of_notMem Z _ _ (hPZ i hi)]
        · rw [piecewise_eq_of_mem Pᶜ _ _ (fun hP ↦ hPZ i hP hi), piecewise_eq_of_mem Z _ _ hi]
      · simp only [hH]
        refine integral_congr_ae (Filter.Eventually.of_forall fun W ↦ congrArg g ?_)
        funext i
        by_cases hZ : i ∈ Z
        · rw [piecewise_eq_of_mem Z _ _ hZ, piecewise_eq_of_mem Z _ _ hZ,
            piecewise_eq_of_mem Pᶜ _ _ (fun hP ↦ hPZ i hP hZ)]
        · rw [piecewise_eq_of_notMem Z _ _ hZ, piecewise_eq_of_notMem Z _ _ hZ]
    rw [h1, ← h2]
    simp only [h3]
    have key : Integrable (fun p : (ι → α) × (ι → α) ↦ f (Z.piecewise p.1 p.2) * H p.1)
        (π.prod π) :=
      hbdd (F := fun p ↦ f (Z.piecewise p.1 p.2) * H p.1)
        (hfmix.mul (hHm.measurable.comp measurable_fst))
        fun p ↦ by rw [norm_mul]; exact mul_le_mul (hC _) (hHC _) (norm_nonneg _) hC0
    rw [integral_prod _ key]
    simp only [integral_mul_const]
    rfl
  -- (d) conclusion
  rw [ha, hb]
  simp only [hHG, Complex.mul_conj', ← Complex.ofReal_pow]
  exact integral_ofReal

end Reflection

end MeasureTheory
