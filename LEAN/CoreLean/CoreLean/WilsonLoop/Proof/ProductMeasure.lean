import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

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

* `MeasureTheory.mix S V W`: the point with the coordinates of `V` in `S` and those of `W`
  elsewhere.

## Main results

* `MeasureTheory.measurePreserving_curry`: currying identifies the product measure over a
  product of index types with the iterated product measure.
* `MeasureTheory.measurePreserving_mix_prod`: exchanging the coordinates outside `S` of two
  independent points preserves the product measure.
* `MeasureTheory.integral_mul_conj_comp_eq`: the identity above.
-/

open MeasureTheory

open scoped ComplexConjugate

noncomputable section

namespace MeasureTheory

variable {ι κ α : Type*}

section Curry

variable [Fintype ι] [Fintype κ] [MeasurableSpace α]

/-- Currying identifies the product measure over `ι × κ` with the iterated product measure. -/
theorem measurePreserving_curry (ν : Measure α) [SigmaFinite ν] :
    MeasurePreserving (MeasurableEquiv.curry ι κ α) (Measure.pi fun _ ↦ ν)
      (Measure.pi fun _ ↦ Measure.pi fun _ ↦ ν) := by
  suffices h : MeasurePreserving (MeasurableEquiv.curry ι κ α).symm
      (Measure.pi fun _ ↦ Measure.pi fun _ ↦ ν) (Measure.pi fun _ ↦ ν) by
    simpa using h.symm
  refine ⟨(MeasurableEquiv.curry ι κ α).symm.measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  have hpre : (MeasurableEquiv.curry ι κ α).symm ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ fun i ↦ Set.pi Set.univ fun k ↦ s (i, k) := by
    ext V
    simp [MeasurableEquiv.curry, Function.uncurry]
  rw [MeasurableEquiv.map_apply, hpre, Measure.pi_pi]
  simp only [Measure.pi_pi]
  exact (Fintype.prod_prod_type' fun i k ↦ ν (s (i, k))).symm

end Curry

section Mix

variable (S : ι → Prop) [DecidablePred S]

/-- The point with the coordinates of `V` in `S` and those of `W` elsewhere. -/
def mix (V W : ι → α) : ι → α := fun i ↦ if S i then V i else W i

variable {S}

@[simp] theorem mix_apply_of_mem {i : ι} (hi : S i) (V W : ι → α) : mix S V W i = V i := by
  simp [mix, hi]

@[simp] theorem mix_apply_of_notMem {i : ι} (hi : ¬ S i) (V W : ι → α) : mix S V W i = W i := by
  simp [mix, hi]

variable (S)

@[simp] theorem mix_self (V : ι → α) : mix S V V = V := by
  funext i; simp [mix]

variable [MeasurableSpace α]

@[fun_prop]
theorem measurable_mix : Measurable fun p : (ι → α) × (ι → α) ↦ mix S p.1 p.2 := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  by_cases hi : S i <;> simp only [mix, hi, ite_true, ite_false] <;> fun_prop

/-- Exchanging the coordinates outside `S` of two independent points preserves the product
measure. -/
theorem measurePreserving_mix_prod [Fintype ι] (ν : Measure α) [SigmaFinite ν] :
    MeasurePreserving (fun p : (ι → α) × (ι → α) ↦ (mix S p.1 p.2, mix S p.2 p.1))
      ((Measure.pi fun _ ↦ ν).prod (Measure.pi fun _ ↦ ν))
      ((Measure.pi fun _ ↦ ν).prod (Measure.pi fun _ ↦ ν)) := by
  have h1 := measurePreserving_arrowProdEquivProdArrow α α ι (fun _ ↦ ν) (fun _ ↦ ν)
  have h2 : MeasurePreserving (fun (a : ι → α × α) i ↦ if S i then a i else (a i).swap)
      (Measure.pi fun _ ↦ ν.prod ν) (Measure.pi fun _ ↦ ν.prod ν) := by
    have := measurePreserving_pi (fun _ : ι ↦ ν.prod ν) (fun _ : ι ↦ ν.prod ν)
      (f := fun i (z : α × α) ↦ if S i then z else z.swap) fun i ↦ by
        by_cases hi : S i
        · simp only [hi, ite_true]
          exact MeasurePreserving.id (ν.prod ν)
        · simp only [hi, ite_false]
          exact Measure.measurePreserving_swap
    exact this
  convert (h1.comp h2).comp h1.symm using 1
  funext p
  refine Prod.ext ?_ ?_ <;> funext i <;> by_cases hi : S i <;>
    simp [mix, hi, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]

end Mix

/-- The change of variables for a measure-preserving map and a measurable integrand. -/
theorem MeasurePreserving.integral_comp_of_aestronglyMeasurable {X Y E : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X} {μ' : Measure Y} {φ : X → Y} (hφ : MeasurePreserving φ μ μ') {g : Y → E}
    (hg : AEStronglyMeasurable g μ') : ∫ x, g (φ x) ∂μ = ∫ y, g y ∂μ' := by
  rw [← hφ.map_eq] at hg ⊢
  exact (integral_map hφ.aemeasurable hg).symm

section Reflection

variable [Fintype ι] [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
  (P Z : ι → Prop) [DecidablePred Z]

/-- The mean of `f` over the coordinates outside `Z`, as a function of the coordinates
in `Z`. -/
def planeMean (f : (ι → α) → ℂ) (V : ι → α) : ℂ := ∫ W, f (mix Z V W) ∂Measure.pi fun _ ↦ ν

/-- **Reflection positivity** for a product of copies of a probability space.  Let the map `Θ`
preserve the product measure, fix the coordinates in `Z`, and compute the coordinates in `P` of
the image from the coordinates outside `P` and `Z`.  Then, for a bounded measurable function `f`
of the coordinates in `P` and `Z`, the integral of `f · conj (f ∘ Θ)` is the integral of the
squared modulus of the mean of `f` over the coordinates outside `Z`. -/
theorem integral_mul_conj_comp_eq (hPZ : ∀ i, P i → ¬ Z i) {Θ : (ι → α) → ι → α}
    (hΘ : MeasurePreserving Θ (Measure.pi fun _ ↦ ν) (Measure.pi fun _ ↦ ν))
    (hΘZ : ∀ V i, Z i → Θ V i = V i)
    (hΘP : ∀ V W, (∀ i, ¬ P i → ¬ Z i → V i = W i) → ∀ i, P i → Θ V i = Θ W i)
    {f : (ι → α) → ℂ} (hf : Measurable f) {C : ℝ} (hC : ∀ V, ‖f V‖ ≤ C)
    (hdep : ∀ V W, (∀ i, P i ∨ Z i → V i = W i) → f V = f W) :
    ∫ V, f V * conj (f (Θ V)) ∂(Measure.pi fun _ ↦ ν) =
      ((∫ V, ‖planeMean ν Z f V‖ ^ 2 ∂(Measure.pi fun _ ↦ ν) : ℝ) : ℂ) := by
  classical
  set π : Measure (ι → α) := Measure.pi fun _ ↦ ν with hπ
  have hC0 : 0 ≤ C := by
    obtain ⟨V₀⟩ := nonempty_of_isProbabilityMeasure π
    exact (norm_nonneg _).trans (hC V₀)
  -- the reflected function and the coordinates on which it depends
  set g : (ι → α) → ℂ := fun V ↦ conj (f (Θ V)) with hg
  have hgm : Measurable g := Complex.continuous_conj.measurable.comp (hf.comp hΘ.measurable)
  have hgC : ∀ V, ‖g V‖ ≤ C := fun V ↦ by simpa [hg] using hC (Θ V)
  have hgdep : ∀ V W, (∀ i, ¬ P i ∨ Z i → V i = W i) → g V = g W := by
    intro V W h
    refine congrArg conj (hdep _ _ fun i hi ↦ ?_)
    rcases hi with hi | hi
    · exact hΘP V W (fun j hjP _ ↦ h j (Or.inl hjP)) i hi
    · rw [hΘZ _ _ hi, hΘZ _ _ hi, h i (Or.inr hi)]
  -- the two means
  set G : (ι → α) → ℂ := planeMean ν Z f with hG
  set H : (ι → α) → ℂ := fun V ↦ ∫ W, g (mix Z V W) ∂π with hH
  have hfmix : Measurable fun p : (ι → α) × (ι → α) ↦ f (mix Z p.1 p.2) :=
    hf.comp (measurable_mix Z)
  have hgmix : Measurable fun p : (ι → α) × (ι → α) ↦ g (mix Z p.1 p.2) :=
    hgm.comp (measurable_mix Z)
  have hHm : StronglyMeasurable H := hgmix.stronglyMeasurable.integral_prod_right
  have hHC : ∀ V, ‖H V‖ ≤ C := fun V ↦ by
    simpa using norm_integral_le_of_norm_le_const (μ := π)
      (Filter.Eventually.of_forall fun W ↦ hgC (mix Z V W))
  have hbdd : ∀ {F : (ι → α) × (ι → α) → ℂ}, Measurable F → (∀ p, ‖F p‖ ≤ C * C) →
      Integrable F (π.prod π) := fun hF hb ↦
    Integrable.of_bound hF.aestronglyMeasurable (C * C) (Filter.Eventually.of_forall hb)
  -- (c) the mean of the reflected function is the conjugate of the mean of the function
  have hHG : ∀ V, H V = conj (G V) := by
    intro V
    have h1 : ∀ W, g (mix Z V W) = conj (f (mix Z V (Θ W))) := by
      intro W
      refine congrArg conj (hdep _ _ fun i hi ↦ ?_)
      rcases hi with hi | hi
      · rw [mix_apply_of_notMem (hPZ i hi)]
        exact hΘP _ _ (fun j _ hjZ ↦ mix_apply_of_notMem hjZ _ _) i hi
      · rw [hΘZ _ _ hi, mix_apply_of_mem hi, mix_apply_of_mem hi]
    have h2 : Measurable fun W ↦ conj (f (mix Z V W)) :=
      Complex.continuous_conj.measurable.comp
        (hfmix.comp (measurable_const.prodMk measurable_id))
    simp only [hH, h1]
    rw [hΘ.integral_comp_of_aestronglyMeasurable (g := fun W ↦ conj (f (mix Z V W)))
      h2.aestronglyMeasurable, integral_conj]
    rfl
  -- (a) the coordinates outside `P` and `Z` are replaced by those of an independent point
  have ha : ∫ V, f V * g V ∂π = ∫ V, f V * H V ∂π := by
    have h1 : ∫ V, f V * g V ∂π = ∫ p : (ι → α) × (ι → α), f p.1 * g p.1 ∂π.prod π := by
      simpa using (integral_fun_fst (μ := π) (ν := π) fun V ↦ f V * g V).symm
    have h2 := (measurePreserving_mix_prod (fun i ↦ P i ∨ Z i)
      ν).integral_comp_of_aestronglyMeasurable (g := fun p : (ι → α) × (ι → α) ↦ f p.1 * g p.1)
      ((hf.comp measurable_fst).mul (hgm.comp measurable_fst)).aestronglyMeasurable
    have h3 : ∀ p : (ι → α) × (ι → α),
        f (mix (fun i ↦ P i ∨ Z i) p.1 p.2) * g (mix (fun i ↦ P i ∨ Z i) p.1 p.2) =
          f p.1 * g (mix Z p.1 p.2) := by
      intro p
      congr 1
      · exact hdep _ _ fun i hi ↦ mix_apply_of_mem (S := fun i ↦ P i ∨ Z i) hi _ _
      · refine hgdep _ _ fun i hi ↦ ?_
        by_cases hZ : Z i
        · rw [mix_apply_of_mem (S := fun i ↦ P i ∨ Z i) (Or.inr hZ), mix_apply_of_mem hZ]
        · have hP : ¬ P i := hi.resolve_right hZ
          rw [mix_apply_of_notMem (S := fun i ↦ P i ∨ Z i) (not_or.2 ⟨hP, hZ⟩),
            mix_apply_of_notMem hZ]
    rw [h1, ← h2]
    simp only [h3]
    have key : Integrable (fun p : (ι → α) × (ι → α) ↦ f p.1 * g (mix Z p.1 p.2)) (π.prod π) :=
      hbdd (F := fun p ↦ f p.1 * g (mix Z p.1 p.2)) ((hf.comp measurable_fst).mul hgmix)
        fun p ↦ by rw [norm_mul]; exact mul_le_mul (hC _) (hgC _) (norm_nonneg _) hC0
    rw [integral_prod _ key]
    simp only [integral_const_mul, hH]
  -- (b) the coordinates in `P` are replaced by those of an independent point
  have hb : ∫ V, f V * H V ∂π = ∫ V, G V * H V ∂π := by
    have h1 : ∫ V, f V * H V ∂π = ∫ p : (ι → α) × (ι → α), f p.1 * H p.1 ∂π.prod π := by
      simpa using (integral_fun_fst (μ := π) (ν := π) fun V ↦ f V * H V).symm
    have h2 := (measurePreserving_mix_prod (fun i ↦ ¬ P i)
      ν).integral_comp_of_aestronglyMeasurable (g := fun p : (ι → α) × (ι → α) ↦ f p.1 * H p.1)
      ((hf.comp measurable_fst).aestronglyMeasurable.mul
        (hHm.comp_measurable measurable_fst).aestronglyMeasurable)
    have h3 : ∀ p : (ι → α) × (ι → α),
        f (mix (fun i ↦ ¬ P i) p.1 p.2) * H (mix (fun i ↦ ¬ P i) p.1 p.2) =
          f (mix Z p.1 p.2) * H p.1 := by
      intro p
      congr 1
      · refine hdep _ _ fun i hi ↦ ?_
        rcases hi with hi | hi
        · rw [mix_apply_of_notMem (S := fun i ↦ ¬ P i) (not_not.2 hi),
            mix_apply_of_notMem (hPZ i hi)]
        · rw [mix_apply_of_mem (S := fun i ↦ ¬ P i) (fun hP ↦ hPZ i hP hi), mix_apply_of_mem hi]
      · simp only [hH]
        refine integral_congr_ae (Filter.Eventually.of_forall fun W ↦ congrArg g ?_)
        funext i
        by_cases hZ : Z i
        · rw [mix_apply_of_mem hZ, mix_apply_of_mem hZ,
            mix_apply_of_mem (S := fun i ↦ ¬ P i) (fun hP ↦ hPZ i hP hZ)]
        · rw [mix_apply_of_notMem hZ, mix_apply_of_notMem hZ]
    rw [h1, ← h2]
    simp only [h3]
    have key : Integrable (fun p : (ι → α) × (ι → α) ↦ f (mix Z p.1 p.2) * H p.1) (π.prod π) :=
      hbdd (F := fun p ↦ f (mix Z p.1 p.2) * H p.1)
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
