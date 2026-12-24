module

public import CoreLean.WilsonLoop.ForMathlib.Algebra.BigOperators.PowersetWeight
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

@[expose] public section

/-!
# Soft partitions of a measure

A finite family of functions `φ_i : α → [0, 1]`, `i ∈ s`, gives the partition of unity
`x ↦ s.powersetWeight (φ · x) P`, `P ⊆ s`, of `α`, whose term `P` is the product of `1 - φ_i`
over `P` and of `φ_i` over `s \ P` (`Finset.powersetWeight`).  Multiplying a measure `ϱ` by its
terms decomposes it as

`ϱ = ∑_{P ⊆ s} ϱ · ∏_{i ∈ P} (1 - φ_i) ∏_{i ∈ s \ P} φ_i`,

and the same holds for integrals and for vector measures with a density.  This is the
decomposition by which the steps of the renormalisation group of the Balaban Core and of [WL]
split the measure according to the tests of the cubes, with `φ_i = χ(f_i / t)` for a soft test
function `χ` (Core, `def:soft-test`; [WL] `eq:soft-decomposition`, `lem:soft-decomposition`); with
indicator functions `φ_i` it is the sharp decomposition `eq:sharp-decomposition`.

## Main results

* `Finset.measurable_powersetWeight`, `Finset.aemeasurable_powersetWeight`: the terms are
  (almost everywhere) measurable when the weights are.
* `MeasureTheory.Measure.sum_withDensity_powersetWeight`: `ϱ = ∑_{P ⊆ s} ϱ · w_P`.
* `MeasureTheory.Measure.withDensity_powersetWeight_le`: `ϱ · w_P ≤ ϱ`.
* `MeasureTheory.ae_withDensity_powersetWeight_ne_zero`: `ϱ · w_P` lives where `w_P ≠ 0`.
* `MeasureTheory.sum_integral_powersetWeight_smul`: `∫ g dϱ = ∑_{P ⊆ s} ∫ w_P g dϱ`.
* `MeasureTheory.sum_withDensityᵥ_powersetWeight_smul`: `g ϱ = ∑_{P ⊆ s} w_P g ϱ`.

## Implementation notes

The densities `w_P` are real numbers in `[0, 1]`; the measure `ϱ · w_P` is
`ϱ.withDensity (ENNReal.ofReal ∘ w_P)`.  The weights need to be almost everywhere measurable,
with values in `[0, 1]`, only for the indices of `s`.

A Mathlib candidate, for `Mathlib/MeasureTheory/Measure/WithDensity.lean` and
`Mathlib/MeasureTheory/VectorMeasure/WithDensity.lean`, after `Finset.powersetWeight`.
-/

open Finset Filter

open scoped ENNReal

variable {α ι : Type*} [DecidableEq ι] [MeasurableSpace α]

namespace Finset

variable {R : Type*} [CommRing R] [MeasurableSpace R] [MeasurableMul₂ R] [MeasurableSub₂ R]
  {φ : ι → α → R} {s : Finset ι}

/-- The term `P` of the partition of unity of a powerset, as a function of the point, is
measurable when the weights are. -/
theorem measurable_powersetWeight (hφ : ∀ i ∈ s, Measurable (φ i)) (P : Finset ι) :
    Measurable fun x ↦ s.powersetWeight (fun i ↦ φ i x) P :=
  Finset.measurable_prod s (f := fun i x ↦ if i ∈ P then 1 - φ i x else φ i x) fun i hi ↦ by
    by_cases h : i ∈ P <;> simp only [h, ↓reduceIte]
    exacts [measurable_const.sub (hφ i hi), hφ i hi]

/-- The term `P` of the partition of unity of a powerset, as a function of the point, is almost
everywhere measurable when the weights are. -/
theorem aemeasurable_powersetWeight {μ : MeasureTheory.Measure α}
    (hφ : ∀ i ∈ s, AEMeasurable (φ i) μ) (P : Finset ι) :
    AEMeasurable (fun x ↦ s.powersetWeight (fun i ↦ φ i x) P) μ :=
  Finset.aemeasurable_fun_prod s (f := fun i x ↦ if i ∈ P then 1 - φ i x else φ i x) fun i hi ↦ by
    by_cases h : i ∈ P <;> simp only [h, ↓reduceIte]
    exacts [aemeasurable_const.sub (hφ i hi), hφ i hi]

end Finset

namespace MeasureTheory

variable {φ : ι → α → ℝ} {s P : Finset ι} {ϱ : Measure α}

namespace Measure

/-- **The soft decomposition of a measure**: for almost everywhere measurable weights `φ_i` with
values in `[0, 1]`, `ϱ = ∑_{P ⊆ s} ϱ · ∏_{i ∈ P} (1 - φ_i) ∏_{i ∈ s \ P} φ_i` (Core,
`def:soft-test`; [WL] `lem:soft-decomposition`(i)). -/
theorem sum_withDensity_powersetWeight (ϱ : Measure α) (hφ : ∀ i ∈ s, AEMeasurable (φ i) ϱ)
    (h01 : ∀ i ∈ s, ∀ x, φ i x ∈ Set.Icc 0 1) :
    ∑ P ∈ s.powerset,
      ϱ.withDensity (fun x ↦ ENNReal.ofReal (s.powersetWeight (fun i ↦ φ i x) P)) = ϱ := by
  ext S hS
  rw [FunLike.coe_sum, Finset.sum_apply]
  simp only [withDensity_apply _ hS]
  rw [← lintegral_finsetSum' _ fun P _ ↦
    (aemeasurable_powersetWeight hφ P).ennreal_ofReal.restrict]
  have h : ∀ x, ∑ P ∈ s.powerset, ENNReal.ofReal (s.powersetWeight (fun i ↦ φ i x) P) = 1 :=
    fun x ↦ by
      rw [← ENNReal.ofReal_sum_of_nonneg fun P _ ↦ powersetWeight_nonneg
        (fun i hi ↦ (h01 i hi x).1) fun i hi ↦ (h01 i hi x).2, sum_powersetWeight,
        ENNReal.ofReal_one]
  simp only [h, setLIntegral_one]

/-- A term of the soft decomposition of a measure is bounded by the measure. -/
theorem withDensity_powersetWeight_le (ϱ : Measure α) (h01 : ∀ i ∈ s, ∀ x, φ i x ∈ Set.Icc 0 1) :
    ϱ.withDensity (fun x ↦ ENNReal.ofReal (s.powersetWeight (fun i ↦ φ i x) P)) ≤ ϱ :=
  (withDensity_mono (Eventually.of_forall fun x ↦
    ENNReal.ofReal_le_one.2 (powersetWeight_le_one (fun i hi ↦ (h01 i hi x).1)
      fun i hi ↦ (h01 i hi x).2))).trans_eq (withDensity_one (μ := ϱ))

end Measure

/-- A term of the soft decomposition of a measure lives on the points at which the term of the
partition of unity does not vanish. -/
theorem ae_withDensity_powersetWeight_ne_zero (ϱ : Measure α) (hφ : ∀ i ∈ s, AEMeasurable (φ i) ϱ)
    (P : Finset ι) :
    ∀ᵐ x ∂ϱ.withDensity (fun x ↦ ENNReal.ofReal (s.powersetWeight (fun i ↦ φ i x) P)),
      s.powersetWeight (fun i ↦ φ i x) P ≠ 0 := by
  rw [ae_withDensity_iff' (aemeasurable_powersetWeight hφ P).ennreal_ofReal]
  refine Eventually.of_forall fun x hx h ↦ hx ?_
  rw [h, ENNReal.ofReal_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : α → E}

/-- The product of an integrable function by a term of the partition of unity of weights in
`[0, 1]` is integrable. -/
theorem Integrable.powersetWeight_smul (hg : Integrable g ϱ) (hφ : ∀ i ∈ s, AEMeasurable (φ i) ϱ)
    (h01 : ∀ i ∈ s, ∀ x, φ i x ∈ Set.Icc 0 1) (P : Finset ι) :
    Integrable (fun x ↦ s.powersetWeight (fun i ↦ φ i x) P • g x) ϱ :=
  hg.bdd_smul 1 (aemeasurable_powersetWeight hφ P).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      have h := powersetWeight_mem_Icc (P := P) fun i hi ↦ h01 i hi x
      rw [Real.norm_of_nonneg h.1]
      exact h.2)

/-- **The soft decomposition of an integral**: for almost everywhere measurable weights with
values in `[0, 1]` and an integrable function `g`, `∫ g dϱ = ∑_{P ⊆ s} ∫ w_P g dϱ`. -/
theorem sum_integral_powersetWeight_smul (hφ : ∀ i ∈ s, AEMeasurable (φ i) ϱ)
    (h01 : ∀ i ∈ s, ∀ x, φ i x ∈ Set.Icc 0 1) (hg : Integrable g ϱ) :
    ∑ P ∈ s.powerset, ∫ x, s.powersetWeight (fun i ↦ φ i x) P • g x ∂ϱ = ∫ x, g x ∂ϱ := by
  rw [← integral_finsetSum _ fun P _ ↦ hg.powersetWeight_smul hφ h01 P]
  simp only [← Finset.sum_smul, sum_powersetWeight, one_smul]

/-- **The soft decomposition of a vector measure with a density**: for almost everywhere
measurable weights with values in `[0, 1]` and an integrable function `g`,
`g ϱ = ∑_{P ⊆ s} w_P g ϱ`. -/
theorem sum_withDensityᵥ_powersetWeight_smul (hφ : ∀ i ∈ s, AEMeasurable (φ i) ϱ)
    (h01 : ∀ i ∈ s, ∀ x, φ i x ∈ Set.Icc 0 1) (hg : Integrable g ϱ) :
    ∑ P ∈ s.powerset, ϱ.withDensityᵥ (fun x ↦ s.powersetWeight (fun i ↦ φ i x) P • g x) =
      ϱ.withDensityᵥ g := by
  refine VectorMeasure.ext fun S hS ↦ ?_
  rw [FunLike.coe_sum, Finset.sum_apply, withDensityᵥ_apply hg hS,
    Finset.sum_congr rfl fun P _ ↦ withDensityᵥ_apply (hg.powersetWeight_smul hφ h01 P) hS]
  exact sum_integral_powersetWeight_smul (fun i hi ↦ (hφ i hi).restrict) h01 hg.restrict

end MeasureTheory
