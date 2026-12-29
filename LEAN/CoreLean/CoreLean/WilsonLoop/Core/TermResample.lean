module

public import CoreLean.WilsonLoop.Core.BoxWeight
public import CoreLean.WilsonLoop.Core.TermExpansion
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.WithDensityMap
public import CoreLean.WilsonLoop.ForMathlib.Probability.Kernel.Composition.MeasureCompProd
public import CoreLean.WilsonLoop.Lattice.ResampleComm
public import Mathlib.Probability.Kernel.Composition.WithDensity
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# The operation `𝐑'_X` on the terms of an expansion

The operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:r-operation`)
acts on the terms `𝐓[F] = π_*(F τ)` of an expansion of a density (`ExpansionTerm`), and is
"defined for complex measures, and the lemmata below hold for them": [WL] applies it to the
complex numerator measures (the proof of `thm:stopping-identity`).  Its first part `𝐑'_X`
(`def:box-weight`(iv), `eq:r-prime`) integrates out the field on the bonds with an end in the box
`Λ_X` and distributes it anew with the law `ν_X(·; V^out)`, `ν_X = ν^r_X` at the orientation `r` of
the component (`GField.resample`).

On a term this is again a term: its fields are the pairs `(x, v)` of a field `x` of the term and
values `v` on the bonds of `B`, its measure is `τ ⊗ κ(π ·)`, its map to the block field glues `v`
and `π x`, and its integrand is `F(x)`.  So the operation keeps the integrand `F` (complex or
positive) and the shape of the expansion, and its image measure is the resampling of `𝐓[F]`.

## Main definitions

* `ExpansionTerm.complexIntegral t f`: the integral `∫ F · (f ∘ π) dτ` of `f` against the complex
  measure `𝐓[F]` of a term (`ExpansionTerm.complexIntegral_indicator`).
* `ExpansionTerm.AEOnSupport t p`: the property `p` of the block field holds on the carrier of
  `𝐓[F]`, at almost every field at which the integrand does not vanish; it passes to the weighted
  and resampled terms (`AEOnSupport.mulBlock`, `AEOnSupport.resample`).
* `ExpansionTerm.resample t B κ`: the term resampled on the bonds of `B` with the kernel `κ`.
* `ExpansionTerm.mulBlock t hg`: the term with the integrand multiplied by a real function `g` of
  the block field.
* `CoreLean.WilsonLoop.Label.rPrimeTerm`, `Label.rPrimeGaugeTerm`: `𝐑'_X` and `𝐑̄'_X` on a term at
  the orientation `r`, the resampling with the kernels `boxMeasureAtKernel` and
  `boxMeasureGaugeAtKernel` of `ν^r_X` and `ν̄^r_X`.

## Main statements

* `ExpansionTerm.weighted_resample`, `ExpansionTerm.toMeasure_resample`: the measure `F τ` of
  the resampled term is `F τ ⊗ κ(π ·)`, and its image `𝐓[F]` is `GField.resample B κ 𝐓[F]`; so
  `𝐑'_X 𝐓[F]` is the image of the term `rPrimeTerm` (`Label.toMeasure_rPrimeTerm`).
* `ExpansionTerm.complexIntegral_resample`, `ExpansionTerm.complexMeasure_resample_apply`: the
  complex form, `∫ f d𝐓'[F] = ∫ (∫ f(glue v V) dκ(V)(v)) d𝐓[F](V)`.
* `ExpansionTerm.IsPositive.resample`, `Label.isPositive_rPrimeTerm`: `lem:r-normalisation`(i)
  on terms, the resampling of a positive term is positive.
* `ExpansionTerm.complexIntegral_resample_of_glue`, `Label.complexIntegral_rPrimeTerm`:
  `lem:r-normalisation`(ii) for complex terms: the integral of a function which does not read the
  field on the bonds of `B` is unchanged; `ExpansionTerm.mass_resample`, `Label.mass_rPrimeTerm`:
  the mass.  The kernel needs to be Markov only where the integrand does not vanish
  (`ExpansionTerm.ae_weighted_of_ae_integrand_ne_zero` for the mass).
* `ExpansionTerm.complexIntegral_resample_smulAverage`, `Label.complexIntegral_rPrimeGaugeTerm`:
  `lem:r-normalisation`(iii) for complex terms.
* `ExpansionTerm.complexIntegral_mulBlock`, `ExpansionTerm.toMeasure_mulBlock`: the measure of
  `t.mulBlock hg` is `g · 𝐓[F]`; `ExpansionTerm.complexIntegral_mulIntegrand_const`,
  `ExpansionTerm.toMeasure_mulIntegrand_ofReal`: the case of a constant;
  `ExpansionTerm.resample_mulBlock`: a weight which does not read
  the field on `B` passes the resampling on `B`; `ExpansionTerm.mulIntegrand_mulBlock`,
  `ExpansionTerm.mulIntegrand_resample`: both operations on a term with a further factor in its
  integrand.
* `ExpansionTerm.complexIntegral_resample_resample_comm`,
  `ExpansionTerm.toMeasure_resample_resample_comm` (the remark after `def:r-operation`): the
  resamplings of a term on disjoint sets of bonds commute, if neither kernel reads the other's set.

## Implementation notes

* The Core's `𝐑` acts on complex measures; Mathlib has no integral against a complex measure
  with the change-of-variables and Fubini API this needs.  The complex statements are therefore
  about terms, through `complexIntegral`, the integral against the term's complex density, which
  is `complexMeasure` on indicators (`complexIntegral_indicator`).  They hold for every term, and
  so for the finite sums of the Core's expansions.
* The definitions at the box take no hypothesis: the kernels of `ν^r_X` and `ν̄^r_X` are total, with
  the junk value `0` where these are not measurable in the outer field (`Kernel.ofFun`), so that
  `𝐑'_X` on a term has the measure `𝐑'_X 𝐓[F]` unconditionally.  The hypotheses of the statements at
  the box are those of the measure statements `Label.integral_rPrimeAt` and
  `Label.integral_rPrimeGaugeAt`: `IsBoxWeightMeasurable` at the orientation `r`, and for (ii) that
  `𝒩^r_X ≠ 0` on the carrier of `𝐓[F]` (`AEOnSupport`): for almost every field of the term's measure
  `τ` at which its integrand `F` does not vanish (for the mass, almost everywhere for `F τ`).  The
  Core takes `𝐓[F]` carried by the fields at which the cut-off `χ_{n,Λ}` does not vanish
  (`def:box-weight`(iv)), where `𝒩^r_X > 0` (`prop:box-denominator`); the cut-offs of the terms of
  `def:r-operation` sit in `F`, so the hypothesis cannot be asked for every field of `τ`.
  No integrability is assumed: the integrals are equal as Bochner integrals, both `0` when not
  integrable.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

open scoped ENNReal NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

universe u

namespace ExpansionTerm

/-! ### The integral against the complex measure of a term -/

section ComplexIntegral

variable {V : Type*} [MeasurableSpace V] (t : ExpansionTerm.{u} V)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The integral of `f` against the complex measure `𝐓[F] = π_*(F τ)` of a term** (Core,
`def:density`(iv), `def:r-operation`): `∫ F · (f ∘ π) dτ`.  For an integrable `F` it agrees
with `complexMeasure` on indicators (`complexIntegral_indicator`); for a positive term, it is the
integral against `toMeasure` (`IsPositive.complexIntegral_eq_integral`). -/
def complexIntegral (f : V → E) : E := ∫ x, t.integrand x • f (t.toBlock x) ∂t.measure

/-- **What holds where the integrand of a term does not vanish holds for its measure `F τ`**: the
measure `t.weighted` has the density `(Re F)⁺`. -/
theorem ae_weighted_of_ae_integrand_ne_zero {p : t.Field → Prop}
    (h : ∀ᵐ x ∂t.measure, t.integrand x ≠ 0 → p x) : ∀ᵐ x ∂t.weighted, p x :=
  (ae_withDensity_iff t.measurable_posPart.coe_nnreal_ennreal).2 <| h.mono fun x hx hpos ↦
    hx fun h0 ↦ hpos (by simp [posPart, h0])

/-- **A property of the block field holds on the carrier of `𝐓[F]`**: at the block field of almost
every field of the term at which its integrand `F` does not vanish.  The hypotheses `𝒩^r_X > 0`
of `lem:r-normalisation`(ii) and `lem:r-integrals` (Core) take this form on terms
(`Label.complexIntegral_rPrimeTerm`, `Label.sum_complexIntegral_rComponentTerm`): the cut-offs of
the Core's terms sit in `F`, so they cannot be asked for every field. -/
def AEOnSupport (p : V → Prop) : Prop :=
  ∀ᵐ x ∂t.measure, t.integrand x ≠ 0 → p (t.toBlock x)

variable {t} in
/-- **What holds everywhere on the support of the integrand holds on the carrier of `𝐓[F]`.** -/
theorem AEOnSupport.of_forall {p : V → Prop} (h : ∀ x, t.integrand x ≠ 0 → p (t.toBlock x)) :
    t.AEOnSupport p :=
  Filter.Eventually.of_forall h

variable {t} in
/-- **A property on the carrier of `𝐓[F]` is a property at almost every field of the term whose
integrand does not vanish**: the eliminator of `AEOnSupport`. -/
theorem AEOnSupport.ae {p : V → Prop} (h : t.AEOnSupport p) :
    ∀ᵐ x ∂t.measure, x ∈ (t.integrand ⁻¹' {0})ᶜ → p (t.toBlock x) :=
  h

variable {t} in
/-- **A consequence of a property which holds on the carrier of `𝐓[F]` holds there too.** -/
theorem AEOnSupport.mono {p q : V → Prop} (h : t.AEOnSupport p) (hpq : ∀ W, p W → q W) :
    t.AEOnSupport q :=
  Filter.Eventually.mono h fun _ hx h0 ↦ hpq _ (hx h0)

variable {t} in
/-- Two properties which hold on the carrier of `𝐓[F]` hold there together. -/
theorem AEOnSupport.and {p q : V → Prop} (hp : t.AEOnSupport p) (hq : t.AEOnSupport q) :
    t.AEOnSupport fun W ↦ p W ∧ q W :=
  Filter.Eventually.mp hp (Filter.Eventually.mono hq fun _ hq hp h0 ↦ ⟨hp h0, hq h0⟩)

variable {t} in
@[simp]
theorem aeOnSupport_and {p q : V → Prop} :
    (t.AEOnSupport fun W ↦ p W ∧ q W) ↔ t.AEOnSupport p ∧ t.AEOnSupport q :=
  ⟨fun h ↦ ⟨h.mono fun _ ↦ And.left, h.mono fun _ ↦ And.right⟩, fun h ↦ h.1.and h.2⟩

variable {t} in
/-- What holds on the carrier of `𝐓[F]` holds almost everywhere for the measure `F τ`. -/
theorem AEOnSupport.ae_weighted {p : V → Prop} (h : t.AEOnSupport p) :
    ∀ᵐ x ∂t.weighted, p (t.toBlock x) :=
  t.ae_weighted_of_ae_integrand_ne_zero h

/-- **The integral of an indicator against the complex measure of a term is its value on the
set.** -/
theorem complexIntegral_indicator (hF : Integrable t.integrand t.measure) {s : Set V}
    (hs : MeasurableSet s) :
    t.complexIntegral (s.indicator fun _ ↦ (1 : ℂ)) = t.complexMeasure s := by
  rw [t.complexMeasure_apply hF hs, ← integral_indicator (t.measurable_toBlock hs), complexIntegral]
  congr 1 with x
  by_cases hx : t.toBlock x ∈ s <;> simp [hx, indicator]

/-- **For a positive term, the integral against the complex measure is the integral against the
measure `𝐓[F]`.** -/
theorem IsPositive.complexIntegral_eq_integral {t : ExpansionTerm.{u} V} (h : t.IsPositive)
    {f : V → E} (hf : AEStronglyMeasurable f t.toMeasure) :
    t.complexIntegral f = ∫ v, f v ∂t.toMeasure := by
  rw [t.integral_toMeasure hf, t.integral_weighted, complexIntegral]
  congr 1 with x
  rw [← h.coe_posPart x, Complex.coe_smul]

/-- **The integral of `1` against a positive term is its mass** (Core, `lem:r-integrals`, "with
`f = 1`"); if the mass is infinite both sides are `0`. -/
theorem IsPositive.complexIntegral_one {t : ExpansionTerm.{u} V} (h : t.IsPositive) :
    t.complexIntegral (fun _ ↦ (1 : ℂ)) = (t.mass.toReal : ℂ) := by
  simp [h.complexIntegral_eq_integral aestronglyMeasurable_const, Measure.real]

/-- The measure `F τ` of a term is s-finite. -/
instance : SFinite t.weighted := by
  unfold weighted
  infer_instance

-- TODO: move next to `ExpansionTerm.isFiniteMeasure_weighted` in `Core/TermExpansion.lean` (kept
-- here because that module has many downstream modules).
/-- **A term of finite mass has a finite measure `𝐓[F]`.** -/
theorem isFiniteMeasure_toMeasure (h : t.mass ≠ ∞) : IsFiniteMeasure t.toMeasure :=
  ⟨by rw [toMeasure_apply_univ]; exact h.lt_top⟩

/-- **A bounded function is integrable against the complex measure of a term with an integrable
integrand**: `F · (f ∘ π)` is integrable. -/
theorem integrable_smul_comp_toBlock (hF : Integrable t.integrand t.measure) {f : V → E}
    (hf : StronglyMeasurable f) {c : ℝ} (hfc : ∀ W, ‖f W‖ ≤ c) :
    Integrable (fun x ↦ t.integrand x • f (t.toBlock x)) t.measure :=
  (hF.norm.mul_const c).mono' (t.measurable_integrand.stronglyMeasurable.smul
      (hf.comp_measurable t.measurable_toBlock)).aestronglyMeasurable
    (.of_forall fun x ↦ by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hfc _) (norm_nonneg _))

/-- **The integral against the complex measure of a term is additive** in integrable functions. -/
theorem complexIntegral_add {f g : V → E}
    (hf : Integrable (fun x ↦ t.integrand x • f (t.toBlock x)) t.measure)
    (hg : Integrable (fun x ↦ t.integrand x • g (t.toBlock x)) t.measure) :
    t.complexIntegral (f + g) = t.complexIntegral f + t.complexIntegral g := by
  simp only [complexIntegral, Pi.add_apply, smul_add]
  exact integral_add hf hg

end ComplexIntegral

/-! ### Multiplying a term by a function of the block field -/

section MulBlock

variable {V : Type*} [MeasurableSpace V] (t : ExpansionTerm.{u} V) {g : V → ℝ}
  (hg : Measurable g)

/-- **The term with the integrand multiplied by a real function `g` of the block field**: its
complex measure is `g · 𝐓[F]` (`complexIntegral_mulBlock`), and for `g ≥ 0` its measure is
`𝐓[F]` with the density `g` (`toMeasure_mulBlock`).  The operation `𝐑_X` of the
Core multiplies `𝐑̄'_X τ` and `𝐑'_X τ` by `χ_n(X^{∼-6})` and `1 - χ_n(X^{∼-6})` so
(`eq:r-component`). -/
abbrev mulBlock : ExpansionTerm.{u} V :=
  t.mulIntegrand (fun x ↦ (g (t.toBlock x) : ℂ))
    (Complex.measurable_ofReal.comp (hg.comp t.measurable_toBlock))

/-- The integral against the complex measure of `g · 𝐓[F]` is that of `g f` against `𝐓[F]`. -/
theorem complexIntegral_mulBlock {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : V → E) :
    (t.mulBlock hg).complexIntegral f = t.complexIntegral fun W ↦ (g W : ℂ) • f W := by
  change ∫ x, (t.integrand x * (g (t.toBlock x) : ℂ)) • f (t.toBlock x) ∂t.measure = _
  simp only [complexIntegral, mul_smul]

/-- **A property which holds on the carrier of `𝐓[F]` holds on that of `g · 𝐓[F]`**: the integrand
`F g` vanishes where `F` does. -/
theorem AEOnSupport.mulBlock {p : V → Prop} {t : ExpansionTerm.{u} V} (h : t.AEOnSupport p) :
    (t.mulBlock hg).AEOnSupport p :=
  Filter.Eventually.mono h fun _ hx h0 ↦ hx (left_ne_zero_of_mul h0)

/-- **Multiplying a term by a bounded function of the block field keeps its integrand
integrable.** -/
theorem integrable_integrand_mulBlock (hF : Integrable t.integrand t.measure) {c : ℝ}
    (hgc : ∀ W, |g W| ≤ c) : Integrable (t.mulBlock hg).integrand (t.mulBlock hg).measure :=
  hF.mul_bdd (Complex.measurable_ofReal.comp (hg.comp t.measurable_toBlock)).aestronglyMeasurable
    (.of_forall fun x ↦ by simpa using hgc (t.toBlock x))

open scoped ComplexOrder in
/-- **Multiplying a positive term by a nonnegative function of the block field keeps it
positive.** -/
theorem IsPositive.mulBlock {t : ExpansionTerm.{u} V} (ht : t.IsPositive) (hg0 : ∀ W, 0 ≤ g W) :
    (t.mulBlock hg).IsPositive :=
  isPositive_mulIntegrand ht _ fun _ ↦ Complex.zero_le_real.2 (hg0 _)

/-- Multiplying by a real function of the block field commutes with multiplying the integrand. -/
theorem mulIntegrand_mulBlock {W : t.Field → ℂ} (hW : Measurable W) :
    (t.mulIntegrand W hW).mulBlock hg = (t.mulBlock hg).mulIntegrand W hW :=
  ((t.mulIntegrand_mulIntegrand _ _ hW _).trans (t.withIntegrand_congr _ _
    (funext fun x ↦ congrArg (t.integrand x * ·) (mul_comm _ _)))).trans
    (t.mulIntegrand_mulIntegrand _ _ _ hW).symm

/-- **The measure of a term multiplied by a nonnegative function `g` of the block field is its
measure with the density `g`**, for every term: the positive part of `F g` is `F⁺ g`.  The measure
`𝐓[F]` (`toMeasure`) is the image of `(Re F)⁺ τ`, the measure of the term only for a positive term;
for a complex term, `complexIntegral_mulBlock`. -/
theorem toMeasure_mulBlock (hg0 : ∀ W, 0 ≤ g W) :
    (t.mulBlock hg).toMeasure = t.toMeasure.withDensity fun W ↦ ENNReal.ofReal (g W) := by
  have hA : Measurable fun x ↦ (t.posPart x : ℝ≥0∞) := t.measurable_posPart.coe_nnreal_ennreal
  have hB : Measurable fun x ↦ ENNReal.ofReal (g (t.toBlock x)) :=
    (hg.comp t.measurable_toBlock).ennreal_ofReal
  have hw : (t.mulBlock hg).weighted =
      t.weighted.withDensity fun x ↦ ENNReal.ofReal (g (t.toBlock x)) := by
    change t.measure.withDensity (fun x ↦ ((t.integrand x * (g (t.toBlock x) : ℂ)).re.toNNReal :
      ℝ≥0∞)) = (t.measure.withDensity fun x ↦ (t.posPart x : ℝ≥0∞)).withDensity _
    rw [← withDensity_mul _ hA hB]
    congr 1 with x
    simp only [Complex.re_mul_ofReal, Pi.mul_apply, posPart, ENNReal.ofReal, ← ENNReal.coe_mul]
    rw [mul_comm (t.integrand x).re, Real.toNNReal_mul (hg0 _), mul_comm]
  rw [toMeasure, hw, toMeasure,
    ← Measure.map_withDensity_comp _ t.measurable_toBlock hg.ennreal_ofReal]
  rfl

end MulBlock

/-! ### Multiplying a term by a constant -/

section MulConst

variable {V : Type*} [MeasurableSpace V] (t : ExpansionTerm.{u} V)

/-- **Multiplying the integrand of a term by a constant `c` multiplies its complex integrals by
`c`.** -/
theorem complexIntegral_mulIntegrand_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℂ) (f : V → E) :
    (t.mulIntegrand (fun _ ↦ c) measurable_const).complexIntegral f = c • t.complexIntegral f := by
  change ∫ x, (t.integrand x * c) • f (t.toBlock x) ∂t.measure = _
  rw [complexIntegral, ← integral_smul]
  simp only [mul_comm _ c, mul_smul]

/-- A constant factor comes out of the complex integrals of a term with a further factor `g`. -/
theorem complexIntegral_mulIntegrand_const_mulIntegrand {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (c : ℂ) {g : t.Field → ℂ} (hg : Measurable g) (f : V → E) :
    ((t.mulIntegrand (fun _ ↦ c) measurable_const).mulIntegrand g hg).complexIntegral f =
      c • (t.mulIntegrand g hg).complexIntegral f := by
  rw [← complexIntegral_mulIntegrand_const]
  exact integral_congr_ae (.of_forall fun _ ↦ congrArg (· • _) (mul_right_comm _ _ _))

/-- **Multiplying the integrand by a real constant is multiplying it by the constant function of
the block field** (`mulBlock`). -/
theorem mulIntegrand_ofReal_eq_mulBlock (c : ℝ) :
    t.mulIntegrand (fun _ ↦ (c : ℂ)) measurable_const =
      t.mulBlock (g := fun _ ↦ c) measurable_const :=
  rfl

/-- **Multiplying the integrand of a term by a constant `c ≥ 0` multiplies its measure by `c`**,
for every term (the measure `𝐓[F]` is the image of `(Re F)⁺ τ`). -/
theorem toMeasure_mulIntegrand_ofReal {c : ℝ} (hc : 0 ≤ c) :
    (t.mulIntegrand (fun _ ↦ (c : ℂ)) measurable_const).toMeasure =
      ENNReal.ofReal c • t.toMeasure := by
  rw [mulIntegrand_ofReal_eq_mulBlock, toMeasure_mulBlock _ _ fun _ ↦ hc, withDensity_const]

end MulConst

/-! ### The resampled term -/

section Resample

variable {N m : ℕ} {G : GaugeGroup N} (t : ExpansionTerm.{u} (GField G m))
  (B : Finset (Fin 4 × Site m)) (κ : Kernel (GField G m) (B → G.carrier))

/-- **The term resampled on the bonds of `B` with the kernel `κ`** (Core, `def:box-weight`(iv),
`eq:r-prime`, on a term): its fields are the pairs `(x, v)` of a field of `t` and values on `B`,
its measure is `τ ⊗ κ(π ·)`, its map to the block field glues `v` and `π x`, and its integrand is
`F(x)`.  Its measure `𝐓[F]` is `GField.resample B κ` of that of `t`
(`toMeasure_resample`). -/
def resample : ExpansionTerm.{u} (GField G m) where
  Field := t.Field × (B → G.carrier)
  measure := t.measure ⊗ₘ κ.comap t.toBlock t.measurable_toBlock
  toBlock p := GField.glue B p.2 (t.toBlock p.1)
  measurable_toBlock :=
    GField.measurable_glue_swap.comp (t.measurable_toBlock.prodMap measurable_id)
  integrand p := t.integrand p.1
  measurable_integrand := t.measurable_integrand.comp measurable_fst

@[simp]
theorem measure_resample :
    (t.resample B κ).measure = t.measure ⊗ₘ κ.comap t.toBlock t.measurable_toBlock :=
  rfl

@[simp]
theorem toBlock_resample (p : (t.resample B κ).Field) :
    (t.resample B κ).toBlock p = GField.glue B p.2 (t.toBlock p.1) :=
  rfl

@[simp]
theorem integrand_resample (p : (t.resample B κ).Field) :
    (t.resample B κ).integrand p = t.integrand p.1 :=
  rfl

/-- **The resampling keeps the positivity of a term** (Core, `lem:r-normalisation`(i), on a
term): the integrand is unchanged. -/
theorem IsPositive.resample {t : ExpansionTerm.{u} (GField G m)} (ht : t.IsPositive) :
    (t.resample B κ).IsPositive := fun p ↦
  ht p.1

/-- **The resampling of a term with a factor** is the resampling of the term with the factor at the
first component (`integrand_resample`: the resampling reads the integrand at the old field). -/
theorem mulIntegrand_resample {W : t.Field → ℂ} (hW : Measurable W) :
    (t.mulIntegrand W hW).resample B κ =
      (t.resample B κ).mulIntegrand (fun p ↦ W p.1) (hW.comp measurable_fst) :=
  rfl

/-- **Multiplying by a weight of the block field which does not read the field on `B` commutes
with the resampling on `B`** (Core, `eq:r-component`): the resampled field agrees with the field
off `B`. -/
theorem resample_mulBlock {g : GField G m → ℝ} (hg : Measurable g)
    (hgB : ∀ v V, g (GField.glue B v V) = g V) :
    (t.mulBlock hg).resample B κ = (t.resample B κ).mulBlock hg :=
  (t.mulIntegrand_resample B κ _).trans <| (t.resample B κ).withIntegrand_congr _ _ <|
    funext fun p ↦ congrArg (fun y : ℝ ↦ t.integrand p.1 * (y : ℂ)) (hgB p.2 (t.toBlock p.1)).symm

/-- **A property of the block field which survives a change of the field on `B` and holds on the
carrier of `𝐓[F]` holds on that of the resampled term**: the integrand is that of the term at the
first coordinate, and the block field is glued on `B`. -/
theorem AEOnSupport.resample {t : ExpansionTerm.{u} (GField G m)}
    {p : GField G m → Prop} (h : t.AEOnSupport p) (hpB : ∀ v V, p V → p (GField.glue B v V)) :
    (t.resample B κ).AEOnSupport p :=
  (Measure.quasiMeasurePreserving_fst_compProd.ae h).mono fun _ hx h0 ↦ hpB _ _ (hx h0)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The integral against the complex measure of the resampled term, unfolded. -/
theorem complexIntegral_resample_eq (f : GField G m → E) :
    (t.resample B κ).complexIntegral f =
      ∫ p, t.integrand p.1 • f (GField.glue B p.2 (t.toBlock p.1))
        ∂(t.measure ⊗ₘ κ.comap t.toBlock t.measurable_toBlock) :=
  rfl

variable [IsSFiniteKernel κ]

/-- **The measure `F τ` of the resampled term is `F τ ⊗ κ(π ·)`.** -/
theorem weighted_resample :
    (t.resample B κ).weighted = t.weighted ⊗ₘ κ.comap t.toBlock t.measurable_toBlock :=
  (Measure.withDensity_compProd t.measurable_posPart.coe_nnreal_ennreal).symm

/-- **The measure `𝐓[F]` of the resampled term is the resampling of that of the term** (Core,
`eq:r-prime`): `𝐓'[F] = κ(·; V) ⊗ 𝐓[F]`, for a positive term; for a complex term,
`complexMeasure_resample_apply`. -/
theorem toMeasure_resample : (t.resample B κ).toMeasure = GField.resample B κ t.toMeasure := by
  rw [toMeasure, toMeasure, GField.resample_map κ t.weighted t.measurable_toBlock,
    ← weighted_resample]
  rfl

/-- **The resampling with a kernel which is Markov almost everywhere for the measure `F τ` keeps
the mass** (Core, `lem:r-normalisation`(ii), `f = 1`): the kernel needs to be Markov only where the
positive part of the integrand does not vanish (`ae_weighted_of_ae_integrand_ne_zero`). -/
theorem mass_resample (h : ∀ᵐ x ∂t.weighted, κ (t.toBlock x) univ = 1) :
    (t.resample B κ).mass = t.mass := by
  have h' : ∀ᵐ x ∂t.weighted, κ.comap t.toBlock t.measurable_toBlock x univ = 1 := h
  calc (t.resample B κ).mass = (t.resample B κ).weighted univ := (weighted_apply_univ _).symm
    _ = (t.weighted ⊗ₘ κ.comap t.toBlock t.measurable_toBlock) univ :=
      congrArg (· univ) (weighted_resample t B κ)
    _ = (t.weighted ⊗ₘ κ.comap t.toBlock t.measurable_toBlock).fst univ := Measure.fst_univ.symm
    _ = t.mass := by rw [Measure.fst_compProd_of_ae h', weighted_apply_univ]

omit [IsSFiniteKernel κ] in
/-- **The integrand of the resampled term is integrable** where that of the term is, for a finite
kernel. -/
theorem integrable_integrand_resample [IsFiniteKernel κ] (hF : Integrable t.integrand t.measure) :
    Integrable (t.resample B κ).integrand (t.resample B κ).measure :=
  hF.comp_fst_compProd

/-- **The integral against the complex measure of the resampled term** (Core, `eq:r-prime`,
complex form): `∫ f d𝐓'[F] = ∫ (∫ f(glue v V) dκ(V)(v)) d𝐓[F](V)`, for a finite kernel, an
integrable `F` and a bounded `f`. -/
theorem complexIntegral_resample [IsFiniteKernel κ] (hF : Integrable t.integrand t.measure)
    {f : GField G m → E} (hf : StronglyMeasurable f) {c : ℝ} (hfc : ∀ W, ‖f W‖ ≤ c) :
    (t.resample B κ).complexIntegral f =
      t.complexIntegral fun V ↦ ∫ v, f (GField.glue B v V) ∂κ V := by
  refine (Measure.integral_compProd ((t.resample B κ).integrable_smul_comp_toBlock
    (integrable_integrand_resample t B κ hF) hf hfc)).trans ?_
  rw [complexIntegral]
  congr 1 with x
  rw [Kernel.comap_apply, ← integral_smul]
  rfl

/-- **The complex measure of the resampled term** (Core, `eq:r-prime`, complex form):
`𝐓'[F](s) = ∫ κ(V)({v | glue v V ∈ s}) d𝐓[F](V)`, for a finite kernel and an integrable `F`. -/
theorem complexMeasure_resample_apply [IsFiniteKernel κ] (hF : Integrable t.integrand t.measure)
    {s : Set (GField G m)} (hs : MeasurableSet s) :
    (t.resample B κ).complexMeasure s =
      t.complexIntegral fun V ↦ ((κ V).real {v | GField.glue B v V ∈ s} : ℂ) := by
  rw [← complexIntegral_indicator _ hF.comp_fst_compProd hs,
    complexIntegral_resample t B κ hF ((stronglyMeasurable_const.indicator hs))
      (c := 1) fun W ↦ by by_cases hW : W ∈ s <;> simp [hW]]
  congr 1 with V
  have : (fun v ↦ s.indicator (fun _ ↦ (1 : ℂ)) (GField.glue B v V)) =
      {v | GField.glue B v V ∈ s}.indicator fun _ ↦ 1 := by
    ext v
    by_cases hv : GField.glue B v V ∈ s <;> simp [hv]
  rw [this, integral_indicator_const (1 : ℂ) (s := {v | GField.glue B v V ∈ s})
    (GField.measurable_glue_left V hs), Complex.real_smul,
    mul_one]

/-- **The resampling with a kernel which is Markov where the integrand does not vanish keeps the
integral, against the complex measure, of a function which does not read the field on `B`** (Core,
`lem:r-normalisation`(ii), for complex measures, `def:r-operation`): the kernel needs to be Markov
only for almost every field of the term at which its integrand `F` does not vanish, that is on the
carrier of `𝐓[F]`. -/
theorem complexIntegral_resample_of_glue
    (h : t.AEOnSupport fun V ↦ κ V univ = 1) {f : GField G m → E}
    (hf : StronglyMeasurable f) (hfB : ∀ v V, f (GField.glue B v V) = f V) :
    (t.resample B κ).complexIntegral f = t.complexIntegral f := by
  simp only [complexIntegral_resample_eq, hfB]
  refine Measure.integral_compProd_comp_fst_of_support_subset
    (f := fun x ↦ t.integrand x • f (t.toBlock x))
    (t.measurable_integrand (measurableSet_singleton 0)).compl h.ae
    (t.measurable_integrand.aestronglyMeasurable.smul
      (hf.comp_measurable t.measurable_toBlock).aestronglyMeasurable) fun x hx h0 ↦ hx ?_
  rw [Set.mem_preimage, Set.mem_singleton_iff] at h0
  simp only [h0, zero_smul]

/-- **Averaging the resampled values over gauge transformations of the points of `A` keeps the
integral, against the complex measure, of an invariant function** (Core,
`lem:r-normalisation`(iii), for complex measures), for a probability measure `γ` carried by the
transformations trivial off `A`, if `B` contains the bonds at `A`. -/
theorem complexIntegral_resample_smulAverage {A : Set (Site m)}
    (γ : Measure (GaugeTransform G.carrier m)) [IsProbabilityMeasure γ]
    (hγ : ∀ᵐ u ∂γ, u ∈ GaugeTransform.trivialOff A) (hB : GField.ContainsBondsAt B A)
    {f : GField G m → E} (hf : StronglyMeasurable f)
    (hfA : ∀ u ∈ GaugeTransform.trivialOff (K := G.carrier) A, ∀ W, f (u • W) = f W) :
    (t.resample B (κ.smulAverage γ)).complexIntegral f = (t.resample B κ).complexIntegral f := by
  simp only [complexIntegral_resample_eq, Kernel.comap_smulAverage]
  refine Measure.integral_compProd_smulAverage _ _ γ
    ((t.measurable_integrand.comp measurable_fst).stronglyMeasurable.smul
      (hf.comp_measurable (t.resample B κ).measurable_toBlock))
    (hγ.mono fun u hu x v ↦ ?_)
  dsimp only
  rw [GField.glue_smul hu hB, hfA u hu]

end Resample

/-! ### The resamplings of disjoint sets of bonds commute on a term -/

section ResampleComm

variable {N m : ℕ} {G : GaugeGroup N} (t : ExpansionTerm.{u} (GField G m))
  {B₁ B₂ : Finset (Fin 4 × Site m)} (κ₁ : Kernel (GField G m) (B₁ → G.carrier))
  (κ₂ : Kernel (GField G m) (B₂ → G.carrier)) [IsSFiniteKernel κ₁] [IsSFiniteKernel κ₂]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The integral against the complex measure of a term resampled twice**, on `B₂` with `κ₂` and
then on `B₁` with `κ₁`: the integral of `F(x) f(W)` against `τ ⊗ (ρ₁ ∘ₖ ρ₂)(π ·)`, `ρᵢ` the
resampling kernels (`GField.map_compProd_compProd_glue`). -/
theorem complexIntegral_resample_resample {f : GField G m → E} (hf : StronglyMeasurable f) :
    ((t.resample B₂ κ₂).resample B₁ κ₁).complexIntegral f =
      ∫ p, t.integrand p.1 • f p.2 ∂(t.measure ⊗ₘ
        (GField.resampleKernel B₁ κ₁ ∘ₖ GField.resampleKernel B₂ κ₂).comap t.toBlock
          t.measurable_toBlock) := by
  have hΦ : Measurable fun q : (t.Field × (B₂ → G.carrier)) × (B₁ → G.carrier) ↦
      (q.1.1, GField.glue B₁ q.2 (GField.glue B₂ q.1.2 (t.toBlock q.1.1))) :=
    measurable_fst.fst.prodMk ((t.resample B₂ κ₂).resample B₁ κ₁).measurable_toBlock
  rw [← GField.map_compProd_compProd_glue κ₁ κ₂ t.measure t.measurable_toBlock,
    integral_map (f := fun p : t.Field × GField G m ↦ t.integrand p.1 • f p.2) hΦ.aemeasurable
      ((t.measurable_integrand.comp measurable_fst).stronglyMeasurable.smul
        (hf.comp_measurable measurable_snd)).aestronglyMeasurable]
  rfl

/-- **The resamplings of a term on disjoint sets of bonds commute**, on the complex measure, if
each kernel does not read the field on the other's set (Core, the remark after `def:r-operation`,
for complex measures). -/
theorem complexIntegral_resample_resample_comm (hB : Disjoint B₁ B₂)
    (hκ₁ : ∀ v V, κ₁ (GField.glue B₂ v V) = κ₁ V) (hκ₂ : ∀ v V, κ₂ (GField.glue B₁ v V) = κ₂ V)
    {f : GField G m → E} (hf : StronglyMeasurable f) :
    ((t.resample B₂ κ₂).resample B₁ κ₁).complexIntegral f =
      ((t.resample B₁ κ₁).resample B₂ κ₂).complexIntegral f := by
  rw [complexIntegral_resample_resample _ _ _ hf, complexIntegral_resample_resample _ _ _ hf,
    GField.resampleKernel_comp_comm κ₁ κ₂ hB hκ₁ hκ₂]

/-- **The resamplings of a term on disjoint sets of bonds commute**, on the measure `𝐓[F]`. -/
theorem toMeasure_resample_resample_comm (hB : Disjoint B₁ B₂)
    (hκ₁ : ∀ v V, κ₁ (GField.glue B₂ v V) = κ₁ V) (hκ₂ : ∀ v V, κ₂ (GField.glue B₁ v V) = κ₂ V) :
    ((t.resample B₂ κ₂).resample B₁ κ₁).toMeasure =
      ((t.resample B₁ κ₁).resample B₂ κ₂).toMeasure := by
  simp only [toMeasure_resample, GField.resample_comm κ₁ κ₂ hB hκ₁ hκ₂]

end ResampleComm

end ExpansionTerm

/-! ### `𝐑'_X` and `𝐑̄'_X` on a term -/

namespace Label

variable {N : ℕ} {C : CubeSystem} {n : ℕ} (ℓ : Label C n) {G : GaugeGroup N}
  [CompactSpace G.carrier] (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
  (𝔫 : StageNumbers C G) (R : SignedPerm (Fin 4)) (s : ℝ)

/-- **`𝐑'_X` on a term, at the orientation `r`** (Core, `def:box-weight`(iv), `eq:r-prime`,
`def:r-operation`): the term resampled on the bonds with an end in `Λ_X` with the law `ν^r_X`
(`boxMeasureAtKernel`, the junk value `0` where `ν^r_X` is not measurable in the outer field).  Its
measure is `𝐑'^r_X` of the term's measure (`toMeasure_rPrimeTerm`). -/
def rPrimeTerm (t : ExpansionTerm.{u} (GField G (C.cellNum n))) :
    ExpansionTerm.{u} (GField G (C.cellNum n)) :=
  t.resample (ℓ.treatedBoxBonds P X) (ℓ.boxMeasureAtKernel P X 𝔫 R s)

/-- **`𝐑̄'_X` on a term, at the orientation `r`** (Core, `def:box-weight`(iv), `eq:r-prime`): the
term resampled with the law `ν̄^r_X` (`boxMeasureGaugeAtKernel`).  Its measure is `𝐑̄'^r_X` of the
term's measure (`toMeasure_rPrimeGaugeTerm`). -/
def rPrimeGaugeTerm (t : ExpansionTerm.{u} (GField G (C.cellNum n))) :
    ExpansionTerm.{u} (GField G (C.cellNum n)) :=
  t.resample (ℓ.treatedBoxBonds P X) (ℓ.boxMeasureGaugeAtKernel P X 𝔫 R s)

variable {ℓ P X 𝔫 R s} (t : ExpansionTerm.{u} (GField G (C.cellNum n)))

/-- **The measure of `𝐑'_X` on a term is `𝐑'^r_X` of its measure** (Core, `eq:r-prime`), for a
positive term. -/
theorem toMeasure_rPrimeTerm :
    (ℓ.rPrimeTerm P X 𝔫 R s t).toMeasure = ℓ.rPrimeAt P X 𝔫 R s t.toMeasure := by
  rw [rPrimeTerm, ExpansionTerm.toMeasure_resample, boxMeasureAtKernel, GField.resample_ofFun,
    rPrimeAt]

/-- **The measure of `𝐑̄'_X` on a term is `𝐑̄'^r_X` of its measure** (Core, `eq:r-prime`), for a
positive term. -/
theorem toMeasure_rPrimeGaugeTerm :
    (ℓ.rPrimeGaugeTerm P X 𝔫 R s t).toMeasure = ℓ.rPrimeGaugeAt P X 𝔫 R s t.toMeasure := by
  rw [rPrimeGaugeTerm, ExpansionTerm.toMeasure_resample, boxMeasureGaugeAtKernel,
    GField.resample_ofFun, rPrimeGaugeAt]

/-- **`𝐑'_X` keeps the positivity of a term** (Core, `lem:r-normalisation`(i)). -/
theorem isPositive_rPrimeTerm {t : ExpansionTerm.{u} (GField G (C.cellNum n))}
    (ht : t.IsPositive) : (ℓ.rPrimeTerm P X 𝔫 R s t).IsPositive :=
  ht.resample _ _

variable [NeZero N]

/-- **`𝐑'_X` keeps the mass of a term** (Core, `lem:r-normalisation`(ii), `f = 1`, at the
orientation `r`), where `𝒩^r_X > 0` almost everywhere for the term's measure `F τ` (`t.weighted`;
it suffices where the integrand does not vanish,
`ExpansionTerm.ae_weighted_of_ae_integrand_ne_zero`). -/
theorem mass_rPrimeTerm (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s)
    (hN : ∀ᵐ x ∂t.weighted, ℓ.boxNormaliser P X 𝔫 R s (t.toBlock x) ≠ 0) :
    (ℓ.rPrimeTerm P X 𝔫 R s t).mass = t.mass :=
  t.mass_resample _ _ (ae_boxMeasureAtKernel_apply_univ H hN)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : GField G (C.cellNum n) → E}

/-- **`𝐑'_X` keeps the integral, against the complex measure of a term, of a function which does
not read the field on the bonds with an end in `Λ_X`** (Core, `lem:r-normalisation`(ii), for
complex measures, at the orientation `r`), where `𝒩^r_X > 0` for almost every field of the term at
which its integrand does not vanish (the carrier of `𝐓[F]`); the term form of
`Label.integral_rPrimeAt`. -/
theorem complexIntegral_rPrimeTerm (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s)
    (hN : t.AEOnSupport fun V ↦ ℓ.boxNormaliser P X 𝔫 R s V ≠ 0)
    (hf : StronglyMeasurable f)
    (hfB : ∀ v V, f (GField.glue (ℓ.treatedBoxBonds P X) v V) = f V) :
    (ℓ.rPrimeTerm P X 𝔫 R s t).complexIntegral f = t.complexIntegral f :=
  t.complexIntegral_resample_of_glue _ _
    (hN.mono fun _ ↦ boxMeasureAtKernel_apply_univ H) hf hfB

/-- **`𝐑̄'_X` and `𝐑'_X` give the same integral, against the complex measure of a term, to a gauge
invariant function** (Core, `lem:r-normalisation`(iii), for complex measures, at the orientation
`r`): to every strongly measurable function invariant under the gauge transformations of the
points of `T^{(n)}` in `Λ_X`; the term form of `Label.integral_rPrimeGaugeAt`. -/
theorem complexIntegral_rPrimeGaugeTerm (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s)
    (hf : StronglyMeasurable f)
    (hfA : ∀ u ∈ GaugeTransform.trivialOff (K := G.carrier) (n := C.cellNum n)
      (ℓ.treatedBoxPoints P X : Set (Site (C.cellNum n))), ∀ W, f (u • W) = f W) :
    (ℓ.rPrimeGaugeTerm P X 𝔫 R s t).complexIntegral f =
      (ℓ.rPrimeTerm P X 𝔫 R s t).complexIntegral f := by
  rw [rPrimeGaugeTerm, boxMeasureGaugeAtKernel_eq_smulAverage H]
  exact t.complexIntegral_resample_smulAverage _ _ _ ae_boxGaugeHaar_mem_trivialOff
    containsBondsAt_treatedBoxBonds hf hfA

end Label

end WilsonLoop

end CoreLean
