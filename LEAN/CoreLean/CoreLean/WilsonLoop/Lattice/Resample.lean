module

public import CoreLean.WilsonLoop.ForMathlib.Probability.Kernel.OfFun
public import CoreLean.WilsonLoop.ForMathlib.Probability.Kernel.SmulAverage
public import CoreLean.WilsonLoop.Lattice.Glue

/-!
# Resampling a gauge field on a set of bonds

For a set `B` of positive bonds and a family `κ` of measures on the values on `B`, indexed by the
gauge fields, the *resampling* of a measure `τ` on the gauge fields draws a field `V` from `τ`,
then values `v` on `B` from `κ(V)`, and returns the field glued from `v` and `V`
(`GField.glue`): the measure `κ(·; V) ⊗ τ`, read on the fields.  When `κ(V)` reads `V` only off
`B`, this is the measure `κ(·; V^out) ⊗ τ^out` of the Core, `τ^out` the image of `τ` under the
restriction `GField.restrictCompl B` to the bonds off `B` (`GField.resample_congr_outer`).

This is the shape of the operation `𝐑'_X` of the Core (`def:box-weight`(iv), `eq:r-prime`), which
integrates out the field on the bonds with an end in the box `Λ_X` and distributes it anew with the
law `ν_X`; this file proves its general properties, `lem:r-normalisation`(ii) and (iii), for an
arbitrary kernel `κ`.

## Main definitions

* `CoreLean.WilsonLoop.GField.resampleKernel B κ`: the kernel `V ↦ (κ V).map (glue B · V)`, that
  is `(Kernel.id ×ₖ κ).map (fun (V, v) ↦ glue B v V)`.
* `CoreLean.WilsonLoop.GField.resample B κ τ`: `resampleKernel B κ ∘ₘ τ` for a measurable family
  `κ`, and `0` otherwise.

## Main statements

* `GField.resample_ofFun`: resampling with the kernel `Kernel.ofFun κ` of a family is resampling
  with the family.
* `GField.resample_eq_comp`: `resample B κ τ = resampleKernel B κ ∘ₘ τ` for a kernel `κ`, whence
  the instances (`SFinite`, `IsFiniteMeasure`, `IsProbabilityMeasure`); `GField.sFinite_resample`
  and `GField.isFiniteMeasure_resample` for a family of uniformly bounded mass, measurable or not
  (`GField.resample_eq_zero_or_exists_isFiniteKernel`).
* `GField.resample_eq_map_compProd`: `resample B κ τ = (τ ⊗ₘ κ).map (fun (V, v) ↦ glue B v V)`.
* `GField.resample_map`: the naturality `resample B κ (μ.map f) = (μ ⊗ₘ κ.comap f).map …`, the
  resampling of the image of a measure on another space.
* `GField.resample_map_glue_one`, `GField.resample_congr_outer`: if `κ(V)` reads `V` only off
  `B`, the resampling of `τ` depends only on the law `τ^out = τ.map (restrictCompl B)` of the field
  off `B`; `GField.resample_congr_outer_of_le` for a family of uniformly bounded mass.
* `GField.lintegral_resample`, `GField.resample_apply`: the integrals against the resampled
  measure.
* `GField.map_glue_one_resample`: where `κ` is a probability measure, the resampling does not
  change the law of the field off `B`.
* `GField.integral_resample_of_glue`, `GField.lintegral_resample_of_glue`: hence it does not change
  the integral of a function which does not read the field on `B` (Core `lem:r-normalisation`(ii)).
* `GField.resample_smulAverage`: resampling with the average `κ.smulAverage γ` of `κ` over a
  measure `γ` on the gauge transformations of a set `A` of points, carried by the transformations
  trivial off `A`, is averaging the resampled measure over `γ` (`Measure.smulAverage`), if `B`
  contains the bonds at `A`.
* `GField.integral_resample_smulAverage`: hence, for a probability measure `γ`, it does not change
  the integral of a function invariant under these transformations (Core
  `lem:r-normalisation`(iii)), and `GField.lintegral_resample_smulAverage` the lower integral;
  `GField.apply_smul_eq_of_glue`: a function which does not read the field on `B` is such a
  function.

## Implementation notes

The family `κ` is a bare function in the definition of `resample`, so that a family defined
pointwise (such as the Core's `ν_X`, whose measurability rests on hypotheses) can be resampled
with.  Its junk value is `0`: `resample B κ τ = 0` when `κ` is not measurable
(`resample_of_not_measurable`).  The statements take `κ` as a `ProbabilityTheory.Kernel`, that is,
with a proof of its measurability, and the two agree (`resample_eq_comp`).  Those for a family of
uniformly bounded mass, measurable or not (`sFinite_resample`, `isFiniteMeasure_resample`,
`resample_congr_outer_of_le`), are one case split onto the kernel statements: such a family is a
finite kernel or resamples to `0` (`resample_eq_zero_or_exists_isFiniteKernel`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

open scoped ENNReal

namespace CoreLean

namespace WilsonLoop

namespace GField

variable {N m : ℕ} {G : GaugeGroup N} {B : Finset (Fin 4 × Site m)}

/-! ### The resampling kernel -/

section ResampleKernel

variable (B) in
/-- **The resampling kernel** of the field on the bonds of `B` by the kernel `κ`: from the field
`V`, draw `v` from `κ(V)` and glue `v` and `V`, that is `V ↦ (κ V).map (glue B · V)`
(`resampleKernel_apply`). -/
noncomputable def resampleKernel (κ : Kernel (GField G m) (B → G.carrier)) :
    Kernel (GField G m) (GField G m) :=
  (Kernel.id ×ₖ κ).map fun p ↦ glue B p.2 p.1

variable (κ : Kernel (GField G m) (B → G.carrier))

@[simp]
theorem resampleKernel_apply [IsSFiniteKernel κ] (V : GField G m) :
    resampleKernel B κ V = (κ V).map fun v ↦ glue B v V := by
  rw [resampleKernel, Kernel.map_apply _ measurable_glue_swap, Kernel.prod_apply, Kernel.id_apply,
    Measure.dirac_prod, Measure.map_map measurable_glue_swap measurable_prodMk_left]
  rfl

instance : IsSFiniteKernel (resampleKernel B κ) := by
  unfold resampleKernel; infer_instance

instance [IsFiniteKernel κ] : IsFiniteKernel (resampleKernel B κ) := by
  unfold resampleKernel; infer_instance

instance [IsMarkovKernel κ] : IsMarkovKernel (resampleKernel B κ) :=
  Kernel.IsMarkovKernel.map _ measurable_glue_swap

instance [IsZeroOrMarkovKernel κ] : IsZeroOrMarkovKernel (resampleKernel B κ) := by
  unfold resampleKernel; infer_instance

end ResampleKernel

/-! ### The resampling of a measure -/

variable (B) in
open Classical in
/-- **The resampling of the field on the bonds of `B`** by the family `κ` of measures on the
values on `B` (Core, `def:box-weight`(iv), `eq:r-prime`: `κ(·; V^out) ⊗ τ^out`): draw `V` from
`τ` and `v` from `κ(V)`, and take the field glued from `v` and `V`.  It is
`resampleKernel B κ ∘ₘ τ` when `κ` is measurable (`resample_eq_comp`), and the junk value `0`
otherwise (`resample_of_not_measurable`). -/
noncomputable def resample (κ : GField G m → Measure (B → G.carrier))
    (τ : Measure (GField G m)) : Measure (GField G m) :=
  if hκ : Measurable κ then resampleKernel B ⟨κ, hκ⟩ ∘ₘ τ else 0

section Family

variable {κ : GField G m → Measure (B → G.carrier)} {τ : Measure (GField G m)}

theorem resample_of_measurable (hκ : Measurable κ) :
    resample B κ τ = resampleKernel B ⟨κ, hκ⟩ ∘ₘ τ := by
  simp [resample, hκ]

/-- The junk value: the resampling by a family which is not measurable is `0`. -/
theorem resample_of_not_measurable (hκ : ¬Measurable κ) : resample B κ τ = 0 := by
  simp [resample, hκ]

variable (B) in
/-- **A family of uniformly bounded mass resamples to `0` or is a finite kernel**, according as it
is measurable or not: the statements about a family reduce to those about a kernel. -/
theorem resample_eq_zero_or_exists_isFiniteKernel {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hκ : ∀ V, κ V univ ≤ c) :
    (∀ τ, resample B κ τ = 0) ∨
      ∃ κ' : Kernel (GField G m) (B → G.carrier), IsFiniteKernel κ' ∧ ⇑κ' = κ := by
  by_cases hm : Measurable κ
  · exact .inr ⟨⟨κ, hm⟩, ⟨⟨c, hc.lt_top, hκ⟩⟩, rfl⟩
  · exact .inl fun _ ↦ resample_of_not_measurable hm

end Family

section Kernel

variable (κ : Kernel (GField G m) (B → G.carrier)) (τ : Measure (GField G m))

/-- **The resampling by a kernel is the composition with the resampling kernel.** -/
theorem resample_eq_comp : resample B κ τ = resampleKernel B κ ∘ₘ τ :=
  resample_of_measurable κ.measurable

instance [SFinite τ] : SFinite (resample B κ τ) := by
  rw [resample_eq_comp]; infer_instance

instance [IsFiniteKernel κ] [IsFiniteMeasure τ] : IsFiniteMeasure (resample B κ τ) := by
  rw [resample_eq_comp]; infer_instance

instance [IsMarkovKernel κ] [IsProbabilityMeasure τ] : IsProbabilityMeasure (resample B κ τ) := by
  rw [resample_eq_comp]; infer_instance

variable [IsSFiniteKernel κ]

/-- **The resampled measure as the image of `τ ⊗ₘ κ`**: `κ(·; V) ⊗ τ` under
`(V, v) ↦ glue B v V`. -/
theorem resample_eq_map_compProd [SFinite τ] :
    resample B κ τ = (τ ⊗ₘ κ).map fun p ↦ glue B p.2 p.1 := by
  rw [resample_eq_comp, resampleKernel, ← Measure.map_comp _ _ measurable_glue_swap,
    Measure.compProd_eq_comp_prod]

/-- **The integral against the resampled measure**: `∫⁻ f d(κ ⊗ τ) = ∫⁻ ∫⁻ f(glue v V) dκ(V) dτ`. -/
theorem lintegral_resample {f : GField G m → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ W, f W ∂resample B κ τ = ∫⁻ V, ∫⁻ v, f (glue B v V) ∂κ V ∂τ := by
  rw [resample_eq_comp, Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable]
  exact lintegral_congr fun V ↦ by
    rw [resampleKernel_apply, lintegral_map hf (measurable_glue_left V)]

/-- The resampled measure of a measurable set. -/
theorem resample_apply {s : Set (GField G m)} (hs : MeasurableSet s) :
    resample B κ τ s = ∫⁻ V, κ V {v | glue B v V ∈ s} ∂τ := by
  rw [resample_eq_comp, Measure.bind_apply hs (Kernel.aemeasurable _)]
  exact lintegral_congr fun V ↦ by
    rw [resampleKernel_apply, Measure.map_apply (measurable_glue_left V) hs]
    rfl

/-- **Naturality of the resampling**: the resampling of the image of a measure `μ` under a
measurable map `f` is the image of `μ ⊗ₘ (κ ∘ f)` under `(a, v) ↦ glue B v (f a)`.  This is the
resampling of the field of a measure on a larger space, which carries the field through `f`. -/
theorem resample_map {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    {f : α → GField G m} (hf : Measurable f) :
    resample B κ (μ.map f) = (μ ⊗ₘ κ.comap f hf).map fun p ↦ glue B p.2 (f p.1) := by
  have hg : Measurable fun p : α × (B → G.carrier) ↦ glue B p.2 (f p.1) :=
    measurable_glue_swap.comp (hf.prodMap measurable_id)
  ext s hs
  have hκs : Measurable fun V ↦ κ V {v | glue B v V ∈ s} := by
    convert (resampleKernel B κ).measurable_coe hs using 2 with V
    rw [resampleKernel_apply, Measure.map_apply (measurable_glue_left _) hs]
    rfl
  rw [resample_apply _ _ hs, Measure.map_apply hg hs, Measure.compProd_apply (hg hs),
    lintegral_map hκs hf]
  rfl

/-- **The resampling of `τ` and of its image forgetting the field on `B` agree**, if `κ(V)` reads
`V` only off `B`. -/
theorem resample_map_glue_one (hκ : ∀ v V, κ (glue B v V) = κ V) :
    resample B κ (τ.map (glue B 1)) = resample B κ τ := by
  rw [resample_eq_comp, resample_eq_comp, Measure.bind_map (measurable_glue_right 1).aemeasurable
    (Kernel.aemeasurable _)]
  congr 1
  funext V
  simp [hκ]

/-- **The resampling does not change the law of the field off `B`** where `κ` is a probability
measure: the images under `V ↦ glue B 1 V`, which forgets the field on `B`, agree. -/
theorem map_glue_one_resample (h : ∀ᵐ V ∂τ, κ V univ = 1) :
    (resample B κ τ).map (glue B 1) = τ.map (glue B 1) := by
  ext s hs
  have hs' := measurable_glue_right (B := B) 1 hs
  rw [Measure.map_apply (measurable_glue_right 1) hs,
    Measure.map_apply (measurable_glue_right 1) hs, resample_apply κ τ hs',
    ← lintegral_indicator_one hs']
  refine lintegral_congr_ae (h.mono fun V hV ↦ ?_)
  simp only [mem_preimage, glue_glue]
  by_cases hV' : glue B 1 V ∈ s
  · simp [hV', hV]
  · simp [hV']

/-- **The resampling keeps the total mass** where `κ` is a probability measure (Core,
`lem:r-normalisation`(ii) for `f = 1`). -/
theorem resample_apply_univ (h : ∀ᵐ V ∂τ, κ V univ = 1) : resample B κ τ univ = τ univ := by
  have := congrArg (· univ) (map_glue_one_resample κ τ h)
  simpa [Measure.map_apply (measurable_glue_right (B := B) (G := G) 1) MeasurableSet.univ]
    using this

/-- **The resampling does not change the integral of a nonnegative function which does not read
the field on `B`** (Core, `lem:r-normalisation`(ii)), where `κ` is a probability measure. -/
theorem lintegral_resample_of_glue (h : ∀ᵐ V ∂τ, κ V univ = 1) {f : GField G m → ℝ≥0∞}
    (hf : Measurable f) (hfB : ∀ v V, f (glue B v V) = f V) :
    ∫⁻ W, f W ∂resample B κ τ = ∫⁻ V, f V ∂τ := by
  rw [lintegral_resample κ τ hf]
  refine lintegral_congr_ae (h.mono fun V hV ↦ ?_)
  simp [hfB, hV]

/-- **The resampling does not change the integral of a function which does not read the field
on `B`** (Core, `lem:r-normalisation`(ii)), where `κ` is a probability measure. -/
theorem integral_resample_of_glue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ∀ᵐ V ∂τ, κ V univ = 1) {f : GField G m → E} (hf : StronglyMeasurable f)
    (hfB : ∀ v V, f (glue B v V) = f V) :
    ∫ W, f W ∂resample B κ τ = ∫ V, f V ∂τ := by
  have hg := measurable_glue_right (B := B) (G := G) 1
  have hfg : AEStronglyMeasurable f (τ.map (glue B 1)) := hf.aestronglyMeasurable
  calc ∫ W, f W ∂resample B κ τ = ∫ W, f (glue B 1 W) ∂resample B κ τ := by simp_rw [hfB]
    _ = ∫ V, f (glue B 1 V) ∂τ := by
      rw [← integral_map hg.aemeasurable (map_glue_one_resample κ τ h ▸ hfg),
        map_glue_one_resample κ τ h, integral_map hg.aemeasurable hfg]
    _ = ∫ V, f V ∂τ := by simp_rw [hfB]

/-! ### The average over the gauge transformations of a set of points -/

variable {A : Set (Site m)} (γ : Measure (GaugeTransform G.carrier m)) [SFinite γ]

/-- **A function which does not read the field on `B` is invariant under the gauge
transformations of the points of `A`**, if `B` contains the bonds at `A`: such a transformation
changes the field on `B` only.  This is how a function of the field off the box enters
`lem:r-normalisation`(iii) (Core, the proof of `lem:r-integrals`). -/
theorem apply_smul_eq_of_glue {α : Type*} (hB : ContainsBondsAt B A) {f : GField G m → α}
    (hf : ∀ v V, f (glue B v V) = f V) {u : GaugeTransform G.carrier m}
    (hu : u ∈ GaugeTransform.trivialOff A) (V : GField G m) : f (u • V) = f V := by
  rw [← glue_restrict_of_mem_extensions
    (smul_mem_extensions_of_mem_trivialOff hu hB (self_mem_extensions B V)), hf]

/-- **Averaging the resampled values over gauge transformations of the points of `A`** (Core,
`def:box-weight`(iii), `ν̄_X`): if `γ` is carried by the transformations trivial off `A` and `B`
contains the bonds at `A`, resampling with the average of `κ` over `γ` (`Kernel.smulAverage`) is
averaging the resampled measure over `γ` (`Measure.smulAverage`). -/
theorem resample_smulAverage (hγ : ∀ᵐ u ∂γ, u ∈ GaugeTransform.trivialOff A)
    (hB : ContainsBondsAt B A) :
    resample B (κ.smulAverage γ) τ = (resample B κ τ).smulAverage γ := by
  ext s hs
  rw [resample_apply _ τ hs, Measure.smulAverage_apply _ _ hs,
    lintegral_resample κ τ (f := fun W ↦ γ {u | u • W ∈ s})
      (measurable_measure_prodMk_left (measurable_snd_smul_fst hs))]
  refine lintegral_congr fun V ↦ ?_
  rw [Kernel.smulAverage_apply,
    Measure.smulAverage_apply _ _ (s := {v | glue B v V ∈ s}) (measurable_glue_left V hs)]
  refine lintegral_congr fun v ↦ measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [hγ] with u hu
  simp [glue_smul hu hB]

/-- **Averaging over the gauge transformations of `A` does not change the integral of an
invariant function** (Core, `lem:r-normalisation`(iii)), for a probability measure `γ` carried by
the transformations trivial off `A`, if `B` contains the bonds at `A`. -/
theorem integral_resample_smulAverage [IsProbabilityMeasure γ] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hγ : ∀ᵐ u ∂γ, u ∈ GaugeTransform.trivialOff A)
    (hB : ContainsBondsAt B A) {f : GField G m → E} (hf : StronglyMeasurable f)
    (hfA : ∀ u ∈ GaugeTransform.trivialOff (K := G.carrier) A, ∀ W, f (u • W) = f W) :
    ∫ W, f W ∂resample B (κ.smulAverage γ) τ = ∫ W, f W ∂resample B κ τ := by
  rw [resample_smulAverage (A := A) κ τ γ hγ hB]
  exact Measure.integral_smulAverage _ _ hf (hγ.mono hfA)

/-- **Averaging the resampled values over gauge transformations of the points of `A` does not
change the lower integral of an invariant function** (Core, `lem:r-normalisation`(iii)). -/
theorem lintegral_resample_smulAverage [IsProbabilityMeasure γ]
    (hγ : ∀ᵐ u ∂γ, u ∈ GaugeTransform.trivialOff A) (hB : ContainsBondsAt B A)
    {f : GField G m → ℝ≥0∞} (hf : Measurable f)
    (hfA : ∀ u ∈ GaugeTransform.trivialOff (K := G.carrier) A, ∀ W, f (u • W) = f W) :
    ∫⁻ W, f W ∂resample B (κ.smulAverage γ) τ = ∫⁻ W, f W ∂resample B κ τ := by
  rw [resample_smulAverage (A := A) κ τ γ hγ hB]
  exact Measure.lintegral_smulAverage_of_invariant _ _ hf (hγ.mono hfA)

/-- **The resampling depends only on the law `τ^out` of the field off `B`** (Core, `eq:r-prime`:
`κ(·; V^out) ⊗ τ^out`), if `κ(V)` reads `V` only off `B`: two measures with the same image under
the restriction to the bonds off `B` (`restrictCompl B`) have the same resampling. -/
theorem resample_congr_outer (hκ : ∀ v V, κ (glue B v V) = κ V) {τ' : Measure (GField G m)}
    (h : τ.map (restrictCompl B) = τ'.map (restrictCompl B)) :
    resample B κ τ = resample B κ τ' := by
  have he (ρ : Measure (GField G m)) :
      ρ.map (glue B 1) = (ρ.map (restrictCompl B)).map (extendOne B) := by
    rw [Measure.map_map (measurable_extendOne B) (measurable_restrictCompl B),
      glue_one_eq_extendOne_comp_restrictCompl]
  rw [← resample_map_glue_one κ τ hκ, ← resample_map_glue_one κ τ' hκ, he, he, h]

end Kernel

/-- **Resampling with the kernel of a family is resampling with the family**
(`Kernel.ofFun`): both are the junk value `0` when the family is not measurable. -/
theorem resample_ofFun (κ : GField G m → Measure (B → G.carrier)) (τ : Measure (GField G m)) :
    resample B (Kernel.ofFun κ) τ = resample B κ τ := by
  by_cases hκ : Measurable κ
  · rw [Kernel.coe_ofFun hκ]
  rw [Kernel.ofFun_of_not_measurable hκ, resample_of_not_measurable hκ]
  ext s hs
  rw [resample_apply (0 : Kernel (GField G m) (B → G.carrier)) τ hs]
  simp

section Bounded

/-! ### Families of bounded mass

A family of uniformly bounded mass is a finite kernel or resamples to the junk value `0`
(`resample_eq_zero_or_exists_isFiniteKernel`), so that the statements about kernels hold for it. -/

variable {κ : GField G m → Measure (B → G.carrier)} {τ τ' : Measure (GField G m)} {c : ℝ≥0∞}

/-- **The resampling by a family of uniformly bounded mass is s-finite**, measurable or not. -/
theorem sFinite_resample [SFinite τ] (hc : c ≠ ∞) (hκ : ∀ V, κ V univ ≤ c) :
    SFinite (resample B κ τ) := by
  obtain h | ⟨κ', _, rfl⟩ := resample_eq_zero_or_exists_isFiniteKernel B hc hκ
  · rw [h]; infer_instance
  · infer_instance

/-- **The resampling of a finite measure by a family of uniformly bounded mass is finite**,
measurable or not. -/
theorem isFiniteMeasure_resample [IsFiniteMeasure τ] (hc : c ≠ ∞) (hκ : ∀ V, κ V univ ≤ c) :
    IsFiniteMeasure (resample B κ τ) := by
  obtain h | ⟨κ', _, rfl⟩ := resample_eq_zero_or_exists_isFiniteKernel B hc hκ
  · rw [h]; infer_instance
  · infer_instance

/-- **The resampling by a family of uniformly bounded mass depends only on `τ^out`**, if `κ(V)`
reads `V` only off `B` (`resample_congr_outer`); for a family which is not measurable both sides
are the junk value `0`. -/
theorem resample_congr_outer_of_le (hc : c ≠ ∞) (hκc : ∀ V, κ V univ ≤ c)
    (hκ : ∀ v V, κ (glue B v V) = κ V) (h : τ.map (restrictCompl B) = τ'.map (restrictCompl B)) :
    resample B κ τ = resample B κ τ' := by
  obtain h0 | ⟨κ', _, rfl⟩ := resample_eq_zero_or_exists_isFiniteKernel B hc hκc
  · rw [h0, h0]
  · exact resample_congr_outer κ' τ hκ h

end Bounded

end GField

end WilsonLoop

end CoreLean
