module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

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

* `measurable_extend_val`, `measurableEmbedding_extend_val`: the extension by a constant of the
  points on the coordinates in a subtype is measurable, and a measurable embedding.
* `MeasureTheory.Measure.pi_dirac`: the product of Dirac masses is the Dirac mass of the product.
* `MeasureTheory.Measure.piDiracOn_eq_map`: `piDiracOn T a μ` is the image of the product of
  copies of `μ` over `Tᶜ`, given by any predicate, under the extension by `a`
  (`Function.extend Subtype.val · fun _ ↦ a`).
* `MeasureTheory.Measure.lintegral_piDiracOn`, `MeasureTheory.Measure.integral_piDiracOn`: the
  integrals against it.
* `MeasureTheory.Measure.ae_piDiracOn`: almost every point equals `a` on `T`, that is, lies in the
  box `T.pi fun _ ↦ {a}`.
* `MeasureTheory.Measure.measurePreserving_piDiracOn`: a map which acts on each coordinate, by a map
  preserving `μ` off `T` and fixing `a` on `T`, preserves `piDiracOn T a μ`.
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

@[expose] public section

open Set Function

open scoped ENNReal

/-! ### The extension by a constant from a subtype -/

section Extend

variable {ι M : Type*} [MeasurableSpace M] (a : M) (p : ι → Prop)

/-- The extension by `a` of a point on the coordinates in a subtype is the inverse of the splitting
`piEquivPiSubtypeProd` at the constant `a` on the other coordinates. -/
theorem extend_val_eq_piEquivPiSubtypeProd_symm [DecidablePred p] (w : {i // p i} → M) :
    Function.extend Subtype.val w (fun _ ↦ a) =
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ M) p).symm (w, fun _ ↦ a) := by
  funext i
  by_cases hi : p i
  · rw [Function.extend_val_apply hi]
    simp [MeasurableEquiv.piEquivPiSubtypeProd, hi]
  · rw [Function.extend_val_apply' hi]
    simp [MeasurableEquiv.piEquivPiSubtypeProd, hi]

variable {p}

/-- The extension by `a` of the points on the coordinates in a subtype is measurable. -/
theorem measurable_extend_val :
    Measurable fun w : {i // p i} → M ↦ Function.extend Subtype.val w fun _ ↦ a := by
  classical
  simp_rw [extend_val_eq_piEquivPiSubtypeProd_symm]
  exact (MeasurableEquiv.measurable _).comp measurable_prodMk_right

/-- The extension by `a` of the points on the coordinates in a subtype is a measurable
embedding. -/
theorem measurableEmbedding_extend_val [Countable ι] [MeasurableSingletonClass M] :
    MeasurableEmbedding fun w : {i // p i} → M ↦ Function.extend Subtype.val w fun _ ↦ a := by
  classical
  simp_rw [extend_val_eq_piEquivPiSubtypeProd_symm]
  exact (MeasurableEquiv.measurableEmbedding _).comp (measurableEmbedding_prod_mk_right _)

end Extend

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

/-- **`piDiracOn T a μ` is the image of the product of copies of `μ` over the coordinates off
`T` under the extension by `a`.**  The coordinates off `T` are given by any predicate `p`, for
instance `(· ∉ T)`, or `(· ∈ S)` for `T = Sᶜ`. -/
theorem piDiracOn_eq_map [SigmaFinite μ] {p : ι → Prop} [Fintype {i // p i}]
    (hp : ∀ i, p i ↔ i ∉ T) :
    piDiracOn T a μ = (Measure.pi fun _ : {i // p i} ↦ μ).map
      fun w ↦ Function.extend Subtype.val w fun _ ↦ a := by
  classical
  set ν := T.piecewise (fun _ ↦ dirac a) fun _ ↦ μ
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ M) p
  have h := (measurePreserving_piEquivPiSubtypeProd ν p).symm e
  have h₁ : (fun i : {i // p i} ↦ ν i) = fun _ ↦ μ :=
    funext fun i ↦ T.piecewise_eq_of_notMem _ _ ((hp i).1 i.2)
  have h₂ : (fun i : {i // ¬p i} ↦ ν i) = fun _ ↦ dirac a :=
    funext fun i ↦ T.piecewise_eq_of_mem _ _ (not_not.1 fun hi ↦ i.2 ((hp i).2 hi))
  simp_rw [extend_val_eq_piEquivPiSubtypeProd_symm]
  rw [piDiracOn_eq_pi, ← h.map_eq, h₁, h₂, pi_dirac (fun _ : {i // ¬p i} ↦ a), prod_dirac,
    map_map e.symm.measurable measurable_prodMk_right]
  congr!

/-- **The integral of a nonnegative function against `piDiracOn T a μ`** is the integral, against
the product of copies of `μ` over the coordinates off `T`, of its value at the extension by `a`. -/
theorem lintegral_piDiracOn [SigmaFinite μ] [MeasurableSingletonClass M] [DecidablePred (· ∈ T)]
    (f : (ι → M) → ℝ≥0∞) :
    ∫⁻ x, f x ∂piDiracOn T a μ = ∫⁻ w, f (Function.extend Subtype.val w fun _ ↦ a)
      ∂Measure.pi fun _ : {i // i ∉ T} ↦ μ := by
  rw [piDiracOn_eq_map T a μ fun _ ↦ Iff.rfl, (measurableEmbedding_extend_val a).lintegral_map]

/-- **The integral of a function against `piDiracOn T a μ`** is the integral, against the product
of copies of `μ` over the coordinates off `T`, of its value at the extension by `a`. -/
theorem integral_piDiracOn [SigmaFinite μ] [MeasurableSingletonClass M] [DecidablePred (· ∈ T)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : (ι → M) → E) :
    ∫ x, f x ∂piDiracOn T a μ = ∫ w, f (Function.extend Subtype.val w fun _ ↦ a)
      ∂Measure.pi fun _ : {i // i ∉ T} ↦ μ := by
  rw [piDiracOn_eq_map T a μ fun _ ↦ Iff.rfl, (measurableEmbedding_extend_val a).integral_map]

/-- **Almost every point equals `a` on `T`**, that is, lies in the box `T.pi fun _ ↦ {a}`. -/
theorem ae_piDiracOn [SigmaFinite μ] [MeasurableSingletonClass M] :
    ∀ᵐ x ∂piDiracOn T a μ, x ∈ T.pi fun _ ↦ {a} := by
  classical
  refine ae_all_iff.2 fun i ↦ ?_
  by_cases hi : i ∈ T
  · have h := (tendsto_eval_ae_ae (μ := T.piecewise (fun _ ↦ dirac a) fun _ ↦ μ)
      (i := i)).eventually (p := fun y ↦ y = a)
      (by rw [T.piecewise_eq_of_mem _ _ hi, ae_dirac_eq]; exact Filter.eventually_pure.2 rfl)
    rw [piDiracOn_eq_pi]
    exact h.mono fun x hx _ ↦ hx
  · exact Filter.Eventually.of_forall fun _ h ↦ (hi h).elim

/-- **A map which acts on each coordinate preserves `piDiracOn T a μ`** if its components preserve
`μ` off `T` and fix `a` on `T`. -/
theorem measurePreserving_piDiracOn [SigmaFinite μ] {f : ι → M → M} (hfm : ∀ i, Measurable (f i))
    (hf : ∀ i ∉ T, μ.map (f i) = μ) (hfa : ∀ i ∈ T, f i a = a) :
    MeasurePreserving (fun x i ↦ f i (x i)) (piDiracOn T a μ) (piDiracOn T a μ) := by
  classical
  rw [piDiracOn_eq_pi]
  refine measurePreserving_pi _ _ (hν := inferInstance) fun i ↦ ⟨hfm i, ?_⟩
  by_cases hi : i ∈ T
  · rw [T.piecewise_eq_of_mem _ _ hi, map_dirac' (hfm i), hfa i hi]
  · rw [T.piecewise_eq_of_notMem _ _ hi, hf i hi]

end Measure

end MeasureTheory
