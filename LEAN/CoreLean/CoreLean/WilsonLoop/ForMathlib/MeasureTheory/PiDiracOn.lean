module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

/-!
# Finite products of a measure with Dirac masses on some coordinates

For a finite index type `ι`, a set `T` of indices, a point `a` of a space `M` and a measure `μ` on
`M`, `Measure.piDiracOn T a μ` is the product measure on `ι → M` with the factor `μ` on the
coordinates off `T` and the Dirac mass at `a` on the coordinates of `T`: the law of a random point
whose coordinates off `T` are independent with law `μ`, and which equals `a` on `T`.  It is the
image of the product of copies of `μ` over the coordinates off `T` under the extension by `a`
(`Measure.piDiracOn_eq_map`).

## Main definitions

* `MeasureTheory.Measure.piDiracOn T a μ`: the product of `μ` off `T` and of the Dirac masses at
  `a` on `T`.

## Main statements

* `MeasureTheory.Measure.pi_dirac`: the product of Dirac masses is the Dirac mass of the product.
* `MeasureTheory.Measure.piDiracOn_eq_map`: `piDiracOn T a μ` is the image of the product of
  copies of `μ` over `Tᶜ` under the extension by `a` (`Function.extend Subtype.val · fun _ ↦ a`).
* `MeasureTheory.Measure.lintegral_piDiracOn`, `MeasureTheory.Measure.integral_piDiracOn`: the
  integrals against it.
* `MeasureTheory.Measure.ae_piDiracOn`: almost every point equals `a` on `T`.
* The instances `IsProbabilityMeasure`, `IsFiniteMeasure` and `SigmaFinite` of `piDiracOn T a μ`,
  from those of `μ`, through the instances of a piecewise family of measures.

## Implementation notes

`piDiracOn` is a named definition, rather than a set of lemmas about
`Measure.pi (T.piecewise ν μ)`, because its statements are about the Dirac factor: the equality
to `a` on `T` and the extension by `a`, which a general family `ν` does not have.  The point `a` is
arbitrary.  The splitting of the coordinates is Mathlib's `MeasurableEquiv.piEquivPiSubtypeProd`
(`measurePreserving_piEquivPiSubtypeProd`), the subtype case of our
`MeasurableEquiv.piSumSplit`, for families of measures.  `piDiracOn` is defined with
`open Classical in` (the piecewise family needs `DecidablePred (· ∈ T)`), so that it takes no
decidability instance; `piDiracOn_eq_pi_of` identifies it with the product of any family which is
`dirac a` on `T` and `μ` off `T`, however that family decides membership in `T`.

In lattice gauge theory it is the Haar measure of the gauge fields on a set of bonds which equal
the identity on a tree, and that of the gauge transformations of a set of points, which equal `1`
off it (Core `def:box-weight`(ii), (iii)).
-/

open Set Function

open scoped ENNReal

namespace MeasureTheory

namespace Measure

/-! ### Products of Dirac masses and piecewise families -/

section Pi

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]

/-- **The product of Dirac masses is the Dirac mass of the product.**  Mathlib has it for the
infinite product (`Measure.infinitePi_dirac`), which `Measure.infinitePi_eq_pi` turns into this
statement; the elementary proof here avoids importing `Probability.ProductMeasure`. -/
theorem pi_dirac (x : ∀ i, α i) : Measure.pi (fun i ↦ dirac (x i)) = dirac x := by
  refine pi_eq fun s hs ↦ ?_
  rw [dirac_apply' _ (MeasurableSet.univ_pi hs)]
  simp_rw [dirac_apply' _ (hs _)]
  by_cases h : x ∈ univ.pi s
  · rw [indicator_of_mem h]
    exact (Finset.prod_eq_one fun i _ ↦ indicator_of_mem (h i (mem_univ i)) _).symm
  · rw [indicator_of_notMem h]
    obtain ⟨i, hi⟩ : ∃ i, x i ∉ s i := by simpa [Set.mem_pi] using h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm

variable (T : Set ι) [DecidablePred (· ∈ T)] (ν μ : ∀ i, Measure (α i))

instance [∀ i, IsProbabilityMeasure (ν i)] [∀ i, IsProbabilityMeasure (μ i)] (i : ι) :
    IsProbabilityMeasure (T.piecewise ν μ i) := by
  by_cases hi : i ∈ T
  · rw [T.piecewise_eq_of_mem _ _ hi]; infer_instance
  · rw [T.piecewise_eq_of_notMem _ _ hi]; infer_instance

instance [∀ i, IsFiniteMeasure (ν i)] [∀ i, IsFiniteMeasure (μ i)] (i : ι) :
    IsFiniteMeasure (T.piecewise ν μ i) := by
  by_cases hi : i ∈ T
  · rw [T.piecewise_eq_of_mem _ _ hi]; infer_instance
  · rw [T.piecewise_eq_of_notMem _ _ hi]; infer_instance

instance [∀ i, SigmaFinite (ν i)] [∀ i, SigmaFinite (μ i)] (i : ι) :
    SigmaFinite (T.piecewise ν μ i) := by
  by_cases hi : i ∈ T
  · rw [T.piecewise_eq_of_mem _ _ hi]; infer_instance
  · rw [T.piecewise_eq_of_notMem _ _ hi]; infer_instance

end Pi

/-! ### The product with Dirac masses on a set of coordinates -/

variable {ι M : Type*} [Fintype ι] [MeasurableSpace M]

open Classical in
/-- **The product of `μ` off `T` and of the Dirac masses at `a` on `T`**: the measure on `ι → M`
of a random point whose coordinates off `T` are independent with law `μ` and which equals `a` on
`T`. -/
noncomputable def piDiracOn (T : Set ι) (a : M) (μ : Measure M) : Measure (ι → M) :=
  Measure.pi (T.piecewise (fun _ ↦ dirac a) fun _ ↦ μ)

variable (T : Set ι) (a : M) (μ : Measure M)

open Classical in
theorem piDiracOn_eq_pi :
    piDiracOn T a μ = Measure.pi (T.piecewise (fun _ ↦ dirac a) fun _ ↦ μ) :=
  rfl

/-- `piDiracOn T a μ` is the product of every family equal to `dirac a` on `T` and to `μ` off
`T`. -/
theorem piDiracOn_eq_pi_of {ν : ι → Measure M} (hT : ∀ i ∈ T, ν i = dirac a)
    (hTc : ∀ i ∉ T, ν i = μ) : piDiracOn T a μ = Measure.pi ν := by
  classical
  rw [piDiracOn_eq_pi]
  congr 1
  funext i
  by_cases hi : i ∈ T
  · rw [T.piecewise_eq_of_mem _ _ hi, hT i hi]
  · rw [T.piecewise_eq_of_notMem _ _ hi, hTc i hi]

instance [IsProbabilityMeasure μ] : IsProbabilityMeasure (piDiracOn T a μ) := by
  rw [piDiracOn_eq_pi]; infer_instance

instance [IsFiniteMeasure μ] : IsFiniteMeasure (piDiracOn T a μ) := by
  rw [piDiracOn_eq_pi]; infer_instance

instance [SigmaFinite μ] : SigmaFinite (piDiracOn T a μ) := by
  rw [piDiracOn_eq_pi]; infer_instance

omit [Fintype ι] in
/-- The extension by `a` of a point on the coordinates off `T` is the inverse of the splitting
`piEquivPiSubtypeProd` at the constant `a` on `T`. -/
theorem extend_val_eq_piEquivPiSubtypeProd_symm [DecidablePred (· ∈ T)]
    (w : {i // i ∉ T} → M) :
    Function.extend Subtype.val w (fun _ ↦ a) =
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ M) (· ∈ T)).symm (fun _ ↦ a, w) := by
  funext i
  by_cases hi : i ∈ T
  · rw [Function.extend_apply' _ _ _ fun ⟨j, hj⟩ ↦ j.2 (hj ▸ hi)]
    simp [MeasurableEquiv.piEquivPiSubtypeProd, hi]
  · rw [show i = ((⟨i, hi⟩ : {i // i ∉ T}) : ι) from rfl,
      Subtype.val_injective.extend_apply]
    simp [MeasurableEquiv.piEquivPiSubtypeProd, hi]

omit [Fintype ι] in
/-- The extension by `a` of the points on the coordinates off `T` is a measurable embedding. -/
theorem measurableEmbedding_extend_val [Countable ι] [MeasurableSingletonClass M] :
    MeasurableEmbedding fun w : {i // i ∉ T} → M ↦ Function.extend Subtype.val w fun _ ↦ a := by
  classical
  simp_rw [extend_val_eq_piEquivPiSubtypeProd_symm]
  exact (MeasurableEquiv.measurableEmbedding _).comp (measurableEmbedding_prodMk_left _)

/-- **`piDiracOn T a μ` is the image of the product of copies of `μ` over the coordinates off
`T` under the extension by `a`.** -/
theorem piDiracOn_eq_map [SigmaFinite μ] [DecidablePred (· ∈ T)] :
    piDiracOn T a μ = (Measure.pi fun _ : {i // i ∉ T} ↦ μ).map
      fun w ↦ Function.extend Subtype.val w fun _ ↦ a := by
  set ν := T.piecewise (fun _ ↦ dirac a) fun _ ↦ μ
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ M) (· ∈ T)
  have h := (measurePreserving_piEquivPiSubtypeProd ν (· ∈ T)).symm e
  have h₁ : (fun i : {i // i ∈ T} ↦ ν i) = fun _ ↦ dirac a :=
    funext fun i ↦ T.piecewise_eq_of_mem _ _ i.2
  have h₂ : (fun i : {i // i ∉ T} ↦ ν i) = fun _ ↦ μ :=
    funext fun i ↦ T.piecewise_eq_of_notMem _ _ i.2
  simp_rw [extend_val_eq_piEquivPiSubtypeProd_symm]
  rw [piDiracOn_eq_pi_of T a μ (ν := ν) (fun i hi ↦ T.piecewise_eq_of_mem _ _ hi)
      (fun i hi ↦ T.piecewise_eq_of_notMem _ _ hi), ← h.map_eq, h₁, h₂,
    pi_dirac (fun _ : {i // i ∈ T} ↦ a), dirac_prod,
    map_map e.symm.measurable measurable_prodMk_left]
  rfl

/-- **The integral of a nonnegative function against `piDiracOn T a μ`** is the integral, against
the product of copies of `μ` over the coordinates off `T`, of its value at the extension by `a`. -/
theorem lintegral_piDiracOn [SigmaFinite μ] [MeasurableSingletonClass M] [DecidablePred (· ∈ T)]
    (f : (ι → M) → ℝ≥0∞) :
    ∫⁻ x, f x ∂piDiracOn T a μ = ∫⁻ w, f (Function.extend Subtype.val w fun _ ↦ a)
      ∂Measure.pi fun _ : {i // i ∉ T} ↦ μ := by
  rw [piDiracOn_eq_map, (measurableEmbedding_extend_val T a).lintegral_map]

/-- **The integral of a function against `piDiracOn T a μ`** is the integral, against the product
of copies of `μ` over the coordinates off `T`, of its value at the extension by `a`. -/
theorem integral_piDiracOn [SigmaFinite μ] [MeasurableSingletonClass M] [DecidablePred (· ∈ T)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : (ι → M) → E) :
    ∫ x, f x ∂piDiracOn T a μ = ∫ w, f (Function.extend Subtype.val w fun _ ↦ a)
      ∂Measure.pi fun _ : {i // i ∉ T} ↦ μ := by
  rw [piDiracOn_eq_map, (measurableEmbedding_extend_val T a).integral_map]

/-- **Almost every point equals `a` on `T`.** -/
theorem ae_piDiracOn [SigmaFinite μ] [MeasurableSingletonClass M] :
    ∀ᵐ x ∂piDiracOn T a μ, ∀ i ∈ T, x i = a := by
  classical
  refine ae_all_iff.2 fun i ↦ ?_
  by_cases hi : i ∈ T
  · have h := (tendsto_eval_ae_ae (μ := T.piecewise (fun _ ↦ dirac a) fun _ ↦ μ)
      (i := i)).eventually (p := fun y ↦ y = a)
      (by rw [T.piecewise_eq_of_mem _ _ hi, ae_dirac_eq]; exact Filter.eventually_pure.2 rfl)
    rw [piDiracOn_eq_pi]
    exact h.mono fun x hx _ ↦ hx
  · exact Filter.Eventually.of_forall fun _ h ↦ (hi h).elim

end Measure

end MeasureTheory
