module

public import CoreLean.WilsonLoop.Core.BoxWeightLocality
public import CoreLean.WilsonLoop.Core.TermResample

/-!
# The operation `𝐑_X` of one component on a term

The operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:r-operation`(iii),
`eq:r-component`) acts on a small and old component `X` by
`𝐑_X τ = χ_n(X^{∼-6}) 𝐑̄'_X τ + (1 - χ_n(X^{∼-6})) 𝐑'_X τ`, where `χ_n(X^{∼-6})` is the test
function of `def:soft-test` at scale `n` on the cubes of `𝗌_n` in `X^{∼-6}`, the operation `∼`
being that of `𝗋_n`, as a function of the field `V_n`.  This file defines the test, the operation
on a term as two terms (the parts of `𝐑̄'_X` and of `𝐑'_X`), and proves `lem:r-integrals` for one
component, in complex form.

## Main definitions

* `CoreLean.WilsonLoop.Label.componentCore`: the set `X^{∼-6}` of `𝗋_n`.
* `Label.componentTest`: the test function `χ_n(X^{∼-6})` of the field `V_n` (`regionTest`).
* `Label.componentWeight`: the weights `χ_n(X^{∼-6})` and `1 - χ_n(X^{∼-6})` of the two parts.
* `Label.boxResampleTerm`: `𝐑̄'_X` and `𝐑'_X` on a term, indexed by `Bool` (`true` for `𝐑̄'_X`),
  the resamplings with the kernels `Label.boxKernelAt` of `ν̄^r_X`, `ν^r_X` at the orientation `r`
  of the component.
* `Label.rComponentTerm`: the two parts of `𝐑_X` on a term, `χ 𝐑̄'_X` and `(1 - χ) 𝐑'_X`.
* `Label.rComponent`: `𝐑_X` on a measure (`eq:r-component`).

## Main statements

* `Label.componentTest_mem_Icc`, `Label.measurable_componentTest`, `Label.componentTest_smul`:
  the test takes values in `[0, 1]`, is measurable, and is gauge invariant.
* `Label.sum_toMeasure_rComponentTerm`: the measures of the parts of a term sum to `𝐑_X` of its
  measure.
* `Label.isPositive_rComponentTerm`, `Label.sum_mass_rComponentTerm` (`lem:r-integrals`, the
  positivity and the total mass): `𝐑_X` keeps a positive term positive, and keeps the mass
  `∫ (Re F)⁺ dτ` of every term, which is the total mass of `𝐓[F]` for a positive term.
* `Label.sum_complexIntegral_rComponentTerm` (`lem:r-integrals`, one component, complex form):
  `∫ f d(𝐑_X τ) = ∫ f dτ` for a bounded function `f` which does not read the field on the bonds
  with an end in `Λ_X`.
* `Label.complexIntegral_boxResampleTerm_comm`, `Label.toMeasure_boxResampleTerm_comm` (the remark
  after `def:r-operation`): the resamplings of the boxes of distinct small and old components
  commute on terms.

## Implementation notes

* **The shape of `𝐑_X` on a term.**  `𝐑_X τ` is a sum of two measures with different laws of the
  box field, so on a term it is two terms, indexed by `Bool`: `true`, the part `χ 𝐑̄'_X τ`, in
  which `X` joins the region of small fields (`X ∈ 𝒳₁`, first class); `false`, the part
  `(1 - χ) 𝐑'_X τ` (second class).  Each is the resampled term with the integrand multiplied by
  the weight of the block field (`ExpansionTerm.mulBlock`), so the integrand stays a complex
  function and the statements hold for complex terms.  The product over the components of `𝒳` in
  `def:r-operation`(iv) is then a sum over `𝒳₁ ⊆ 𝒳`, the index of the new terms.
* The test `χ_n(X^{∼-6})` is measurable for every softness `κ_s`
  (`HistoryTests.measurable_regionTest`, from `measurable_softChi`), so the parts of `𝐑_X` on a
  term take no hypothesis on `κ_s`.
* `lem:r-integrals` is stated for a bounded strongly measurable `f` and an integrable integrand `F`:
  the two parts are integrated separately, which needs their integrability.  The Core's `f` is a
  bounded Borel function, and its terms have integrable densities.

## References

* Core, `def:soft-test`, `def:box-weight`, `lem:r-normalisation`, `def:r-operation`,
  `eq:r-component` and the remark after it, `lem:r-integrals`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

universe u

variable {N : ℕ}

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The test function of a component -/

section Test

variable (X : Finset (C.pi n ℓ.ord_le).Idx)

/-- **The set `X^{∼-6}`** (Core, `def:r-operation`(iii)): the union of the cubes of `𝗋_n` in `X`
none of whose neighbours within the index distance `6` leaves `X` (`CubeGrid.shrinkSites`), as for
the relic regions (`Label.relicCores`). -/
def componentCore : Finset (Site C.size) :=
  (C.r n ℓ.ord_le).shrinkSites ((C.pi n ℓ.ord_le).unionSites X) 6

theorem componentCore_subset : ℓ.componentCore X ⊆ (C.pi n ℓ.ord_le).unionSites X :=
  (C.r n ℓ.ord_le).shrinkSites_subset _ 6

variable (H : HistoryTests C G)

/-- **The test function `χ_n(X^{∼-6})`** (Core, `def:r-operation`(iii), `def:soft-test`) of the
field `V_n`: the product over the cubes `□` of `𝗌_n` in `X^{∼-6}` of `χ̄(f_□(V_n) / ε_n)`
(`HistoryTests.regionTest`). -/
def componentTest (V : GField G (C.cellNum n)) : ℝ :=
  H.regionTest n ℓ.ord_le (ℓ.componentCore X) V

theorem componentTest_mem_Icc (V : GField G (C.cellNum n)) :
    ℓ.componentTest X H V ∈ Set.Icc (0 : ℝ) 1 :=
  H.regionTest_mem_Icc ..

theorem measurable_componentTest : Measurable (ℓ.componentTest X H) :=
  H.measurable_regionTest ..

/-- **`χ_n(X^{∼-6})` is gauge invariant** (Core, the proof of `lem:r-integrals`), under every
gauge transformation of `T^{(n)}`. -/
theorem componentTest_smul (u : GaugeTransform G.carrier (C.cellNum n))
    (V : GField G (C.cellNum n)) : ℓ.componentTest X H (u • V) = ℓ.componentTest X H V :=
  H.regionTest_gauge ..

/-- **The weights of the two parts of `𝐑_X`** (Core, `eq:r-component`): `χ_n(X^{∼-6})` for the part
`𝐑̄'_X` (`true`) and `1 - χ_n(X^{∼-6})` for the part `𝐑'_X` (`false`). -/
def componentWeight (b : Bool) (V : GField G (C.cellNum n)) : ℝ :=
  bif b then ℓ.componentTest X H V else 1 - ℓ.componentTest X H V

@[simp]
theorem componentWeight_true (V : GField G (C.cellNum n)) :
    ℓ.componentWeight X H true V = ℓ.componentTest X H V :=
  rfl

@[simp]
theorem componentWeight_false (V : GField G (C.cellNum n)) :
    ℓ.componentWeight X H false V = 1 - ℓ.componentTest X H V :=
  rfl

theorem componentWeight_nonneg (b : Bool) (V : GField G (C.cellNum n)) :
    0 ≤ ℓ.componentWeight X H b V := by
  have := ℓ.componentTest_mem_Icc X H V
  cases b
  · simpa using this.2
  · exact this.1

theorem abs_componentWeight_le_one (b : Bool) (V : GField G (C.cellNum n)) :
    |ℓ.componentWeight X H b V| ≤ 1 := by
  have := ℓ.componentTest_mem_Icc X H V
  rw [abs_of_nonneg (ℓ.componentWeight_nonneg X H b V)]
  cases b
  · simpa using this.1
  · exact this.2

theorem measurable_componentWeight (b : Bool) : Measurable (ℓ.componentWeight X H b) := by
  cases b
  · exact measurable_const.sub (ℓ.measurable_componentTest X H)
  · exact ℓ.measurable_componentTest X H

theorem componentWeight_smul (b : Bool) (u : GaugeTransform G.carrier (C.cellNum n))
    (V : GField G (C.cellNum n)) : ℓ.componentWeight X H b (u • V) = ℓ.componentWeight X H b V := by
  cases b <;> simp [componentTest_smul]

/-- The two weights sum to one. -/
theorem sum_componentWeight (V : GField G (C.cellNum n)) :
    ∑ b, ℓ.componentWeight X H b V = 1 := by
  simp

end Test

/-! ### The parts of `𝐑_X` on a term -/

section Operation

variable (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G)
  (R : SignedPerm (Fin 4)) (s : ℝ)

/-- **`𝐑̄'_X` (`true`) and `𝐑'_X` (`false`) on a term.** -/
def boxResampleTerm (b : Bool) (t : ExpansionTerm.{u} (GField G (C.cellNum n))) :
    ExpansionTerm.{u} (GField G (C.cellNum n)) :=
  t.resample (ℓ.treatedBoxBonds P X) (ℓ.boxKernelAt P X 𝔫 R s b)

@[simp]
theorem boxResampleTerm_true (t : ExpansionTerm.{u} (GField G (C.cellNum n))) :
    ℓ.boxResampleTerm P X 𝔫 R s true t = ℓ.rPrimeGaugeTerm P X 𝔫 R s t :=
  rfl

@[simp]
theorem boxResampleTerm_false (t : ExpansionTerm.{u} (GField G (C.cellNum n))) :
    ℓ.boxResampleTerm P X 𝔫 R s false t = ℓ.rPrimeTerm P X 𝔫 R s t :=
  rfl

/-- **The two parts of `𝐑_X` on a term** (Core, `def:r-operation`(iii), `eq:r-component`): the
term `𝐑̄'_X t` multiplied by `χ_n(X^{∼-6})` (`true`, the component of the first class) and the
term `𝐑'_X t` multiplied by `1 - χ_n(X^{∼-6})` (`false`), the weights being read off the block
field of the resampled term.  The measures of the two parts sum to `𝐑_X` of the term's measure
(`sum_toMeasure_rComponentTerm`). -/
def rComponentTerm (b : Bool) (t : ExpansionTerm.{u} (GField G (C.cellNum n))) :
    ExpansionTerm.{u} (GField G (C.cellNum n)) :=
  (ℓ.boxResampleTerm P X 𝔫 R s b t).mulBlock (ℓ.measurable_componentWeight X 𝔫.toHistoryTests b)

/-- **The operation `𝐑_X` on a measure** (Core, `def:r-operation`(iii), `eq:r-component`):
`𝐑_X τ = χ_n(X^{∼-6}) 𝐑̄'_X τ + (1 - χ_n(X^{∼-6})) 𝐑'_X τ`. -/
def rComponent (τ : Measure (GField G (C.cellNum n))) : Measure (GField G (C.cellNum n)) :=
  (ℓ.rPrimeGaugeAt P X 𝔫 R s τ).withDensity
      (fun V ↦ ENNReal.ofReal (ℓ.componentTest X 𝔫.toHistoryTests V)) +
    (ℓ.rPrimeAt P X 𝔫 R s τ).withDensity
      fun V ↦ ENNReal.ofReal (1 - ℓ.componentTest X 𝔫.toHistoryTests V)

variable {ℓ P X 𝔫 R s} (t : ExpansionTerm.{u} (GField G (C.cellNum n)))

/-- **`𝐑̄'_X` and `𝐑'_X` keep the positivity of a term** (Core, `lem:r-normalisation`(i)). -/
theorem isPositive_boxResampleTerm {t : ExpansionTerm.{u} (GField G (C.cellNum n))}
    (ht : t.IsPositive) (b : Bool) : (ℓ.boxResampleTerm P X 𝔫 R s b t).IsPositive :=
  ht.resample _ _

/-- **`𝐑_X` keeps the positivity of a term** (Core, `lem:r-integrals`, from
`lem:r-normalisation`(i) and `χ_n(X^{∼-6}) ∈ [0, 1]`). -/
theorem isPositive_rComponentTerm {t : ExpansionTerm.{u} (GField G (C.cellNum n))}
    (ht : t.IsPositive) (b : Bool) : (ℓ.rComponentTerm P X 𝔫 R s b t).IsPositive :=
  (isPositive_boxResampleTerm ht b).mulBlock (ℓ.measurable_componentWeight X _ b)
    (ℓ.componentWeight_nonneg X _ b)

/-- **The measures of the parts of `𝐑_X` on a term sum to `𝐑_X` of its measure** (Core,
`eq:r-component`), for every term.  The measure `𝐓[F]` of a term (`ExpansionTerm.toMeasure`) is the
image of `(Re F)⁺ τ`, the term's measure only for a positive term; for a complex term the operation
on the complex measure is `sum_complexIntegral_rComponentTerm_eq`. -/
theorem sum_toMeasure_rComponentTerm :
    ∑ b, (ℓ.rComponentTerm P X 𝔫 R s b t).toMeasure = ℓ.rComponent P X 𝔫 R s t.toMeasure := by
  rw [Fintype.sum_bool, rComponentTerm, rComponentTerm,
    ExpansionTerm.toMeasure_mulBlock _ _ (ℓ.componentWeight_nonneg X _ true),
    ExpansionTerm.toMeasure_mulBlock _ _ (ℓ.componentWeight_nonneg X _ false),
    boxResampleTerm_true, boxResampleTerm_false, toMeasure_rPrimeGaugeTerm, toMeasure_rPrimeTerm]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The integral against the complex measure of `𝐑_X t`**, the sum over its two parts (Core,
`eq:r-component`, complex form): `∫ χ f d(𝐑̄'_X t) + ∫ (1 - χ) f d(𝐑'_X t)`. -/
theorem sum_complexIntegral_rComponentTerm_eq (f : GField G (C.cellNum n) → E) :
    ∑ b, (ℓ.rComponentTerm P X 𝔫 R s b t).complexIntegral f =
      (ℓ.rPrimeGaugeTerm P X 𝔫 R s t).complexIntegral
          (fun V ↦ (ℓ.componentTest X 𝔫.toHistoryTests V : ℂ) • f V) +
        (ℓ.rPrimeTerm P X 𝔫 R s t).complexIntegral
          fun V ↦ ((1 - ℓ.componentTest X 𝔫.toHistoryTests V : ℝ) : ℂ) • f V := by
  simp only [Fintype.sum_bool, rComponentTerm, ExpansionTerm.complexIntegral_mulBlock,
    boxResampleTerm_true, boxResampleTerm_false, componentWeight_true, componentWeight_false]

/-- **`𝐑_X` keeps the integral, against the complex measure of a term, of a bounded function which
does not read the field on the bonds with an end in `Λ_X`** (Core, `lem:r-integrals` for one
component, complex form, at the orientation `r` of `X`), where `𝒩^r_X > 0` for almost every field
of the term at which its integrand does not vanish: `χ f` is invariant under the gauge
transformations of the points in `Λ_X`, so that `𝐑̄'_X` and `𝐑'_X` integrate it alike
(`lem:r-normalisation`(iii)), and `𝐑'_X` keeps the integral of `f` (`lem:r-normalisation`(ii)). -/
theorem sum_complexIntegral_rComponentTerm [NeZero N] (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s)
    (hN : t.AEOnSupport fun V ↦ ℓ.boxNormaliser P X 𝔫 R s V ≠ 0)
    (hF : Integrable t.integrand t.measure) {f : GField G (C.cellNum n) → E}
    (hf : StronglyMeasurable f) {c : ℝ} (hfc : ∀ W, ‖f W‖ ≤ c)
    (hfB : ∀ v V, f (GField.glue (ℓ.treatedBoxBonds P X) v V) = f V) :
    ∑ b, (ℓ.rComponentTerm P X 𝔫 R s b t).complexIntegral f = t.complexIntegral f := by
  have hw (b : Bool) := ℓ.measurable_componentWeight X 𝔫.toHistoryTests b
  have hint (b : Bool) := (ℓ.rPrimeTerm P X 𝔫 R s t).integrable_smul_comp_toBlock
    (f := fun V ↦ (ℓ.componentWeight X 𝔫.toHistoryTests b V : ℂ) • f V)
    (ExpansionTerm.integrable_integrand_resample t _ _ hF)
    ((Complex.measurable_ofReal.comp (hw b)).stronglyMeasurable.smul hf) fun W ↦ by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ℓ.abs_componentWeight_le_one X _ b W)).trans
        (hfc W)
  rw [sum_complexIntegral_rComponentTerm_eq, complexIntegral_rPrimeGaugeTerm t H
    (f := fun V ↦ (ℓ.componentTest X 𝔫.toHistoryTests V : ℂ) • f V)
    ((Complex.measurable_ofReal.comp (hw true)).stronglyMeasurable.smul hf) fun u hu W ↦ by
      simp only [componentTest_smul, GField.apply_smul_eq_of_glue
        containsBondsAt_treatedBoxBonds hfB hu]]
  rw [← ExpansionTerm.complexIntegral_add _
    (f := fun V ↦ (ℓ.componentTest X 𝔫.toHistoryTests V : ℂ) • f V)
    (g := fun V ↦ ((1 - ℓ.componentTest X 𝔫.toHistoryTests V : ℝ) : ℂ) • f V)
    (hint true) (hint false), ← complexIntegral_rPrimeTerm t H hN hf hfB]
  congr 1
  ext V
  simp only [Pi.add_apply, ← add_smul, Complex.ofReal_sub, Complex.ofReal_one, add_sub_cancel,
    one_smul]

/-- **`𝐑̄'_X` and `𝐑'_X` give the same lower integral to a gauge invariant function** (Core,
`lem:r-normalisation`(iii)): to every measurable function invariant under the gauge
transformations of the points of `T^{(n)}` in `Λ_X`. -/
theorem lintegral_rPrimeGaugeAt [NeZero N] (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s)
    {τ : Measure (GField G (C.cellNum n))} {g : GField G (C.cellNum n) → ℝ≥0∞} (hg : Measurable g)
    (hgA : ∀ u ∈ GaugeTransform.trivialOff (K := G.carrier) (n := C.cellNum n)
      (ℓ.treatedBoxPoints P X : Set (Site (C.cellNum n))), ∀ W, g (u • W) = g W) :
    ∫⁻ W, g W ∂ℓ.rPrimeGaugeAt P X 𝔫 R s τ = ∫⁻ W, g W ∂ℓ.rPrimeAt P X 𝔫 R s τ := by
  rw [rPrimeGaugeAt, rPrimeAt, ← coe_boxMeasureGaugeAtKernel H,
    boxMeasureGaugeAtKernel_eq_smulAverage H, ← coe_boxMeasureAtKernel H]
  exact GField.lintegral_resample_smulAverage _ τ (ℓ.boxGaugeHaar P X G)
    ae_boxGaugeHaar_mem_trivialOff containsBondsAt_treatedBoxBonds hg hgA

/-- **`𝐑_X` keeps the mass `∫ (Re F)⁺ dτ` of a term** (`ExpansionTerm.mass`), where `𝒩^r_X > 0` at
the orientation `r`, almost everywhere for the measure `(Re F)⁺ τ` (`t.weighted`; it suffices where
the integrand does not vanish, `ExpansionTerm.ae_weighted_of_ae_integrand_ne_zero`).  For a positive
term this is its total mass (Core, `lem:r-integrals`, `f = 1`); for a complex term the total mass of
`𝐓[F]` is `complexIntegral 1`, the case `f = 1` of `sum_complexIntegral_rComponentTerm`. -/
theorem sum_mass_rComponentTerm [NeZero N] (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s)
    (hN : ∀ᵐ x ∂t.weighted, ℓ.boxNormaliser P X 𝔫 R s (t.toBlock x) ≠ 0) :
    ∑ b, (ℓ.rComponentTerm P X 𝔫 R s b t).mass = t.mass := by
  have hχ := ℓ.measurable_componentTest X 𝔫.toHistoryTests
  simp only [← ExpansionTerm.toMeasure_apply_univ]
  rw [Fintype.sum_bool, ← Pi.add_apply, ← FunLike.coe_add,
    ← Fintype.sum_bool fun b ↦ (ℓ.rComponentTerm P X 𝔫 R s b t).toMeasure,
    sum_toMeasure_rComponentTerm, rComponent,
    FunLike.coe_add, Pi.add_apply, withDensity_apply _ MeasurableSet.univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Measure.restrict_univ,
    lintegral_rPrimeGaugeAt H hχ.ennreal_ofReal fun u _ W ↦ by rw [componentTest_smul],
    ← lintegral_add_left hχ.ennreal_ofReal]
  have h1 (V : GField G (C.cellNum n)) :
      ENNReal.ofReal (ℓ.componentTest X 𝔫.toHistoryTests V) +
        ENNReal.ofReal (1 - ℓ.componentTest X 𝔫.toHistoryTests V) = 1 := by
    have := ℓ.componentTest_mem_Icc X 𝔫.toHistoryTests V
    rw [← ENNReal.ofReal_add this.1 (sub_nonneg.2 this.2), add_sub_cancel, ENNReal.ofReal_one]
  simp only [h1, lintegral_one]
  rw [← toMeasure_rPrimeTerm, ExpansionTerm.toMeasure_apply_univ, mass_rPrimeTerm t H hN,
    ExpansionTerm.toMeasure_apply_univ]

end Operation

/-! ### The resamplings of distinct components commute on terms -/

section Comm

variable {P : ROperationParams} {X Y : Finset (C.pi n ℓ.ord_le).Idx} {𝔫 : StageNumbers C G}
  {R R' : SignedPerm (Fin 4)} {s : ℝ} (hX : ℓ.IsSmallOld P.toOperationParams X)

variable {ℓ} (hY : ℓ.IsSmallOld P.toOperationParams Y) (hXY : X ≠ Y)
  (b b' : Bool) (t : ExpansionTerm.{u} (GField G (C.cellNum n)))
include hX hY hXY

/-- **The resamplings of the boxes of distinct small and old components commute on a term**
(Core, the remark after `def:r-operation`, for complex measures), with either kernel at each. -/
theorem complexIntegral_boxResampleTerm_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : GField G (C.cellNum n) → E} (hf : StronglyMeasurable f) :
    (ℓ.boxResampleTerm P X 𝔫 R s b (ℓ.boxResampleTerm P Y 𝔫 R' s b' t)).complexIntegral f =
      (ℓ.boxResampleTerm P Y 𝔫 R' s b' (ℓ.boxResampleTerm P X 𝔫 R s b t)).complexIntegral f :=
  t.complexIntegral_resample_resample_comm _ _ (hX.disjoint_treatedBoxBonds hY hXY)
    (boxKernelAt_glue_of_disjoint hX (hX.disjoint_treatedBoxBonds_bondsWithin hY hXY) b)
    (boxKernelAt_glue_of_disjoint hY (hY.disjoint_treatedBoxBonds_bondsWithin hX hXY.symm)
      b') hf

/-- **The resamplings of the boxes of distinct small and old components commute on a term**, on
its measure `𝐓[F]`. -/
theorem toMeasure_boxResampleTerm_comm :
    (ℓ.boxResampleTerm P X 𝔫 R s b (ℓ.boxResampleTerm P Y 𝔫 R' s b' t)).toMeasure =
      (ℓ.boxResampleTerm P Y 𝔫 R' s b' (ℓ.boxResampleTerm P X 𝔫 R s b t)).toMeasure :=
  t.toMeasure_resample_resample_comm _ _ (hX.disjoint_treatedBoxBonds hY hXY)
    (boxKernelAt_glue_of_disjoint hX (hX.disjoint_treatedBoxBonds_bondsWithin hY hXY) b)
    (boxKernelAt_glue_of_disjoint hY (hY.disjoint_treatedBoxBonds_bondsWithin hX hXY.symm)
      b')

end Comm

end Label

end WilsonLoop

end CoreLean
