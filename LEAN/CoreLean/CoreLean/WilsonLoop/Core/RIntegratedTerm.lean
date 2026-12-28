module

public import CoreLean.WilsonLoop.Core.RIntegratedLaw
public import CoreLean.WilsonLoop.Core.RIntegratedMeasure
public import CoreLean.WilsonLoop.Core.RTerm
public import CoreLean.WilsonLoop.Core.TermQuotient
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Integral.Bochner.Bounds

/-!
# The part of `𝐑` on a term, the first class integrated out

The operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:r-operation`) on a
term `τ_t`, for treated components `𝒳` and a first class `𝒳₁ ⊂ 𝒳`, is by `lem:r-term` and
`lem:box-slice` a term of the new label.  Its fields are those of `Core/RIntegratedFields.lean`, and
their measure is that of `Core/RIntegratedMeasure.lean`, which contains the factors
`(1 - χ_n(Y^{∼-6})) w^r_Y(V_n)/𝒩^r_Y` of the components `Y` of the second class.  Its integrand is
`∏_{X ∈ 𝒳₁} χ_n(X^{∼-6}) w^r_X(V_n^{u_V})/𝒩^r_X` at the new field `V_n`, times the integral over the
old fields of the first class (`𝐓'_n(X)` of `thm:r-operation`(v), the data
`DensityTerm.ComponentForm.ROperationData`) of the old integrand with the factors `Π^Θ_X` and
`1 - P_X` of the operation.  This file forms the term.

`CoreTerm.rOperationTerm` forms the same part with the old fields of the first class among its
fields, although the new label has no such fields: it has no component form.  The term here has one
(`rComponentForm`).

## Main definitions

Let `D` be the integrals over the old fields of the components, for a component form `f` of `τ_t`.

* `DensityTerm.ComponentForm.ROperationData.rWeight`: the density which multiplies the old
  integrand.
* `DensityTerm.ComponentForm.ROperationData.rIntegrand F`: the integrand formed from a function `F`
  of the old fields.
* `DensityTerm.ComponentForm.ROperationData.rIntegratedTerm`: the term.
* `DensityTerm.ComponentForm.ROperationData.rComponentForm`: its component form.
* `DensityTerm.ComponentForm.ROperationData.rCarried W`: the carried factor `W` after the operation.

## Main statements

* `isPositive_rIntegratedTerm`: the new term is positive if the old one is.
* `norm_rIntegrand_le`: a bound of `F` times the factors of the operation at the old fields over a
  new field bounds the new integrand there, up to the masses of the integrals.
* `integrand_mul_rCarried`: the new integrand times the carried factor is the new integrand of `F
  W`.
* `norm_rCarried_le`: the carried factor keeps its bound.

## Implementation notes

* **Measurability.**  `w^r_X(V^{u_V})/𝒩^r_X` (`Label.boxDensity`) is a Borel function under
  hypotheses (`Label.measurable_boxDensity`), which hold for the terms of the construction.  The
  term is defined for all numbers, so it takes `Label.rBoxDensity`, which is `0` in the place of a
  density which is not Borel (`Label.rBoxDensity_eq`).
* **The factors of the second class.**  For a component `Y` of the second class the test
  `1 - χ_n(Y^{∼-6})` and the density `w^r_Y/𝒩^r_Y` of its box are factors of the measure of the
  fields of `Y` (`Label.relicDensity`), not of the integrand.  In their place the integrand has the
  factor `relicIndicator`, which is `1` almost everywhere (`ae_relicIndicator_eq_one`), so that it
  vanishes at the fields without a history and not only at almost every one.  The integrals against
  the new term are those of the form of the term with all the factors in the integrand
  (`integral_rIntegrand_smul`, `Core/RIntegratedIntegral.lean`).
* **The densities of the components of `τ_t`.**  The measure of `τ_t` is the product measure of its
  component form with the density `∏_X w_X(V_n, φ_X)` (`def:density`(iv) and the remark after it,
  `ComponentForm.weightAt`).  The integrand of the term here carries all of this density at the old
  field (`lawDensity`, the density of the law of the old fields, `map_oldPoint`,
  `Core/RIntegratedLaw.lean`), and its component form has the densities `1`.  In
  `thm:r-operation`(v) only the densities of the first class are in the integrals `𝐓'_n(X)`; those
  of the components which the new label keeps stay densities of their measures (debt: the
  component form here differs from the Core's there).

## References

* Core, `def:r-operation`, `lem:box-slice`, `lem:r-term`, `eq:r-term`, `thm:r-operation`(i), (v),
  `def:density`(iv).
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace DensityTerm.ComponentForm.ROperationData

-- The unifier must not unfold the new label in the types of the fields.
attribute [local irreducible] Label.rLabel

variable {t : CoreTerm C G n} {f : t.ComponentForm} {P : ROperationParams}
  (D : f.ROperationData P) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ) (ρ : t.label.RChoice)

/-! ### The integrand -/

variable {ρ} in
/-- **The factors of the operation** at a field of the new term and the coordinates of the integrals
over the first class (Core, `lem:r-term`): the tests and the densities of the boxes of the first
class at the new field `V_n`, and the factors `Π^Θ_X`, `1 - P_X` of `τ_{t,𝒳}` at the old fields.
The factors of the second class at `V_n` are in the measure; `relicIndicator`, which is `1` almost
everywhere, changes no integral. -/
def rFactor (y : f.RSpace P hL ρ) (β : D.RCoord ρ) : ℝ :=
  D.relicIndicator hL 𝔫 r s ρ y *
    (∏ X ∈ ρ.first, t.label.componentTest X 𝔫.toHistoryTests (D.rBlock y)) *
      t.label.rBoxDensity P 𝔫 r s ρ.first (D.rBlock y) *
        t.rDecompositionWeight P hL 𝔫 r s ρ.treatable ρ.treated (D.oldPoint y β)

@[fun_prop]
theorem measurable_rFactor :
    Measurable fun p : f.RSpace P hL ρ × D.RCoord ρ ↦ D.rFactor hL 𝔫 r s p.1 p.2 := by
  have hV : Measurable fun p : f.RSpace P hL ρ × D.RCoord ρ ↦ D.rBlock p.1 := by fun_prop
  have h₀ : Measurable fun p : f.RSpace P hL ρ × D.RCoord ρ ↦ D.relicIndicator hL 𝔫 r s ρ p.1 :=
    (D.measurable_relicIndicator hL 𝔫 r s ρ).comp measurable_fst
  have h₁ := Finset.measurable_fun_prod ρ.first fun X _ ↦
    (t.label.measurable_componentTest X 𝔫.toHistoryTests).comp hV
  have h₂ := (t.label.measurable_rBoxDensity P 𝔫 r s ρ.first).comp hV
  have h₃ := (t.measurable_rDecompositionWeight P hL 𝔫 r s ρ.treatable ρ.treated).comp
    (D.measurable_oldPoint hL ρ)
  exact ((h₀.mul h₁).mul h₂).mul h₃

variable {ρ} in
theorem rFactor_nonneg [NeZero N] (y : f.RSpace P hL ρ)
    (β : D.RCoord ρ) : 0 ≤ D.rFactor hL 𝔫 r s y β :=
  mul_nonneg (mul_nonneg (mul_nonneg relicIndicator_mem_Icc.1
    (prod_nonneg fun X _ ↦ (t.label.componentTest_mem_Icc X _ _).1))
      (t.label.rBoxDensity_nonneg ..))
      (t.rDecompositionWeight_nonneg P hL 𝔫 r s ρ.treatable ρ.treated _)

variable {ρ} in
/-- **The density of the operation**: its factors times the density of the law of the old fields,
the Jacobians of the integrals times the density `weightAt` of the measure of `τ_t` at the old field
(`lawDensity`, Core `def:density`(iv)). -/
def rWeight (y : f.RSpace P hL ρ) (β : D.RCoord ρ) : ℝ :=
  D.rFactor hL 𝔫 r s y β * D.lawDensity y β

@[fun_prop]
theorem measurable_rWeight :
    Measurable fun p : f.RSpace P hL ρ × D.RCoord ρ ↦ D.rWeight hL 𝔫 r s p.1 p.2 :=
  (D.measurable_rFactor hL 𝔫 r s ρ).mul (D.measurable_lawDensity hL ρ).coe_nnreal_real

variable {ρ} in
theorem rWeight_nonneg [NeZero N] (y : f.RSpace P hL ρ)
    (β : D.RCoord ρ) : 0 ≤ D.rWeight hL 𝔫 r s y β :=
  mul_nonneg (D.rFactor_nonneg hL 𝔫 r s y β) (NNReal.coe_nonneg _)

variable {ρ} in
/-- **The new integrand** formed from a function `F` of the old fields (Core, `lem:r-term`,
`thm:r-operation`(v)): the integral over the old fields of the first class of `F` times the density
of the operation. -/
def rIntegrand (F : t.Field → ℂ) (y : f.RSpace P hL ρ) : ℂ :=
  ∫ β, F (D.oldPoint y β) * (D.rWeight hL 𝔫 r s y β : ℂ) ∂D.coordMeasure ρ

theorem measurable_rIntegrand {F : t.Field → ℂ} (hF : Measurable F) :
    Measurable (D.rIntegrand hL 𝔫 r s (ρ := ρ) F) :=
  ((hF.comp (D.measurable_oldPoint _ ρ)).mul (Complex.measurable_ofReal.comp
    (D.measurable_rWeight hL 𝔫 r s ρ))).stronglyMeasurable.integral_prod_right'.measurable

/-! ### The term and its component form -/

/-- **The part `(𝒳, 𝒳₁)` of `𝐑` on a term, the first class integrated out** (Core,
`def:r-operation`, `lem:r-term`, `thm:r-operation`(i), (v)). -/
def rIntegratedTerm : DensityTerm C G n where
  Field := f.RSpace P hL ρ
  measure := D.rMeasure hL 𝔫 r s ρ
  toBlock := D.rBlock
  measurable_toBlock := D.measurable_rBlock _ ρ
  integrand := D.rIntegrand hL 𝔫 r s t.integrand
  measurable_integrand := D.measurable_rIntegrand hL 𝔫 r s ρ t.measurable_integrand
  label := t.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)

theorem integrand_rIntegratedTerm :
    (D.rIntegratedTerm hL 𝔫 r s ρ).integrand = D.rIntegrand hL 𝔫 r s t.integrand :=
  rfl

/-- **The new term has a component form** (Core, `def:density`(iv), `thm:r-operation`(v)), by
construction: its fields are the Haar distributed field `V_n` and the fields of the components of
the new label, with the measures `fieldMeasure` and the densities `w_Y = 1`.  The factors of the
measures of the components are in `fieldMeasure`; the densities `w_X` of the components of `τ_t`
are in the integrand (see the implementation notes). -/
def rComponentForm : (D.rIntegratedTerm hL 𝔫 r s ρ).ComponentForm where
  Φ Y := f.RField P ρ Y
  τ Y := D.fieldMeasure 𝔫 r s ρ Y
  weight _ _ _ := 1
  measurable_weight _ := measurable_const
  weight_bounded _ _ := ⟨1, fun _ ↦ le_rfl⟩
  weight_congr _ _ _ _ _ := rfl
  rest := D.rRest hL
  measurable_rest := D.measurable_rRest hL ρ
  split := MeasurableEquiv.refl _
  measurePreserving_split := by
    simp only [Finset.prod_const_one, ENNReal.coe_one]
    exact ⟨measurable_id, Measure.map_id.trans (withDensity_one (μ := D.rMeasure hL 𝔫 r s ρ)).symm⟩
  toBlock_eq _ := rfl
  rest_congr Y _ _ h _ hb := D.rRest_congr _ ρ Y h (mem_sdiff.1 hb).1 (mem_sdiff.1 hb).2

open scoped ComplexOrder in
/-- **The new term is positive if the old one is** (Core, `lem:r-integrals`). -/
theorem isPositive_rIntegratedTerm [NeZero N] (ht : t.IsPositive) :
    (D.rIntegratedTerm hL 𝔫 r s ρ).IsPositive := fun y ↦
  integral_nonneg fun β ↦ mul_nonneg (ht _) (Complex.zero_le_real.2 (D.rWeight_nonneg hL 𝔫 r s y β))

/-! ### Bounds -/

variable {hL 𝔫 r s ρ}

/-- The integral of the density of the integrals over the first class is finite if their masses are
bounded. -/
theorem lintegral_density_le {m : ℝ≥0} (hm : ∀ X : ρ.first, ∀ W, (D.firstIntegral X.2).mass W ≤ m)
    (V : GField G (C.cellNum n)) :
    ∫⁻ β, D.density V β ∂D.coordMeasure ρ ≤ (m ^ #ρ.first : ℝ≥0) := by
  rw [lintegral_density, ENNReal.coe_pow]
  refine (prod_le_prod fun X _ ↦ hm X _).trans_eq ?_
  rw [prod_const, card_univ, Fintype.card_coe]

theorem integrable_density {m : ℝ≥0} (hm : ∀ X : ρ.first, ∀ W, (D.firstIntegral X.2).mass W ≤ m)
    (V : GField G (C.cellNum n)) : Integrable (fun β ↦ (D.density V β : ℝ)) (D.coordMeasure ρ) := by
  refine ⟨(measurable_coe_nnreal_real.comp
    ((D.measurable_density ρ).comp measurable_prodMk_left)).aestronglyMeasurable, ?_⟩
  simp only [hasFiniteIntegral_iff_eNorm, Real.eNorm_eq_ofReal NNReal.zero_le_coe,
    ENNReal.ofReal_coe_nnreal]
  exact (D.lintegral_density_le hm V).trans_lt ENNReal.coe_lt_top

theorem integral_density_le {m : ℝ≥0} (hm : ∀ X : ρ.first, ∀ W, (D.firstIntegral X.2).mass W ≤ m)
    (V : GField G (C.cellNum n)) : ∫ β, (D.density V β : ℝ) ∂D.coordMeasure ρ ≤ m ^ #ρ.first := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ NNReal.zero_le_coe)
    (D.integrable_density hm V).1]
  simp only [ENNReal.ofReal_coe_nnreal]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) ((D.lintegral_density_le hm V).trans_eq
    (by rw [← NNReal.coe_pow, ENNReal.ofReal_coe_nnreal]))

variable {y : f.RSpace P hL ρ} {m : ℝ≥0}

/-- The density of the law of the old fields over a field is integrable if its integral is
bounded. -/
theorem integrable_lawDensity (hm : ∫⁻ β, D.lawDensity y β ∂D.coordMeasure ρ ≤ m) :
    Integrable (fun β ↦ (D.lawDensity y β : ℝ)) (D.coordMeasure ρ) := by
  refine ⟨(measurable_coe_nnreal_real.comp
    ((D.measurable_lawDensity hL ρ).comp measurable_prodMk_left)).aestronglyMeasurable, ?_⟩
  simp only [hasFiniteIntegral_iff_eNorm, Real.eNorm_eq_ofReal NNReal.zero_le_coe,
    ENNReal.ofReal_coe_nnreal]
  exact hm.trans_lt ENNReal.coe_lt_top

theorem integral_lawDensity_le (hm : ∫⁻ β, D.lawDensity y β ∂D.coordMeasure ρ ≤ m) :
    ∫ β, (D.lawDensity y β : ℝ) ∂D.coordMeasure ρ ≤ m := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ NNReal.zero_le_coe)
    (D.integrable_lawDensity hm).1]
  simp only [ENNReal.ofReal_coe_nnreal]
  exact ENNReal.toReal_le_of_le_ofReal m.2 (hm.trans_eq (ENNReal.ofReal_coe_nnreal).symm)

/-- **The integral of the density of the law over a field** is at most `w m^{#𝒳₁}`, for a bound `w`
of the density `weightAt` of the measure of `τ_t` and a bound `m` of the masses of the integrals
over the components of the first class. -/
theorem lintegral_lawDensity_le {w : ℝ≥0} (hw : ∀ x, f.weightAt x ≤ w)
    (hm : ∀ X : ρ.first, ∀ W, (D.firstIntegral X.2).mass W ≤ m) (y : f.RSpace P hL ρ) :
    ∫⁻ β, D.lawDensity y β ∂D.coordMeasure ρ ≤ (w * m ^ #ρ.first : ℝ≥0) := by
  calc ∫⁻ β, D.lawDensity y β ∂D.coordMeasure ρ
      ≤ ∫⁻ β, (w : ℝ≥0∞) * D.density (D.rBlock y) β ∂D.coordMeasure ρ := lintegral_mono fun β ↦ by
        rw [lawDensity, ENNReal.coe_mul, mul_comm]
        exact mul_le_mul' (ENNReal.coe_le_coe.2 (hw _)) le_rfl
    _ ≤ (w * m ^ #ρ.first : ℝ≥0) := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, ENNReal.coe_mul]
        exact mul_le_mul' le_rfl (D.lintegral_density_le hm _)

variable {F : t.Field → ℂ} {B : ℝ}

variable (hm : ∫⁻ β, D.lawDensity y β ∂D.coordMeasure ρ ≤ m)
  (hF : ∀ β, D.lawDensity y β ≠ 0 → ‖F (D.oldPoint y β)‖ * D.rFactor hL 𝔫 r s y β ≤ B)

include hF in
/-- The function under the integral over the first class is at most `B` times the density of the
law, if `F` times the factors of the operation is at most `B` where the density does not vanish. -/
theorem norm_mul_rWeight_le [NeZero N] (β : D.RCoord ρ) :
    ‖F (D.oldPoint y β) * (D.rWeight hL 𝔫 r s y β : ℂ)‖ ≤ B * D.lawDensity y β := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (D.rWeight_nonneg hL 𝔫 r s y β), rWeight,
    ← mul_assoc]
  by_cases h : D.lawDensity y β = 0
  · simp [h]
  · exact mul_le_mul_of_nonneg_right (hF β h) (NNReal.coe_nonneg _)

include hm hF

/-- The integral over the first class converges at a field `y` over which `F` times the factors of
the operation is bounded. -/
theorem integrable_mul_rWeight [NeZero N] (hFm : Measurable F) :
    Integrable (fun β ↦ F (D.oldPoint y β) * (D.rWeight hL 𝔫 r s y β : ℂ)) (D.coordMeasure ρ) :=
  ((D.integrable_lawDensity hm).const_mul B).mono'
    ((hFm.comp ((D.measurable_oldPoint _ ρ).comp measurable_prodMk_left)).mul
      (Complex.measurable_ofReal.comp ((D.measurable_rWeight hL 𝔫 r s ρ).comp
        measurable_prodMk_left))).aestronglyMeasurable
    (.of_forall fun β ↦ D.norm_mul_rWeight_le hF β)

/-- **The pointwise bound of the new integrand** (Core, `thm:r-operation`(v)): a bound `B` of `F`
times the factors of the operation at the old fields over the new field `y` gives the bound `B m` of
the new integrand at `y`, `m` a bound of the integral of the density of the law of the old fields
over `y` (`lintegral_lawDensity_le`). -/
theorem norm_rIntegrand_le [NeZero N] (hB : 0 ≤ B) :
    ‖D.rIntegrand hL 𝔫 r s F y‖ ≤ B * m :=
  (norm_integral_le_of_norm_le ((D.integrable_lawDensity hm).const_mul B)
    (.of_forall fun β ↦ D.norm_mul_rWeight_le hF β)).trans ((integral_const_mul B _).trans_le
      (mul_le_mul_of_nonneg_left (D.integral_lawDensity_le hm) hB))

omit hm hF

/-! ### The carried factor -/

section Carried

open scoped ComplexOrder

/-- The function under the integral over the first class is nonnegative, if `F` is. -/
theorem mul_rWeight_nonneg [NeZero N] (hF : ∀ x, 0 ≤ F x) (y : f.RSpace P hL ρ) (β : D.RCoord ρ) :
    0 ≤ F (D.oldPoint y β) * (D.rWeight hL 𝔫 r s y β : ℂ) :=
  mul_nonneg (hF _) (Complex.zero_le_real.2 (D.rWeight_nonneg hL 𝔫 r s y β))

/-- The new integrand of `F W` as the integral of the function of `F` with the factor `W`. -/
theorem rIntegrand_mul (W : t.Field → ℂ) :
    D.rIntegrand hL 𝔫 r s (fun x ↦ F x * W x) y =
      ∫ β, (F (D.oldPoint y β) * (D.rWeight hL 𝔫 r s y β : ℂ)) • W (D.oldPoint y β)
        ∂D.coordMeasure ρ :=
  integral_congr_ae (.of_forall fun _ ↦ mul_right_comm ..)

/-- Where the integral of a nonnegative function over the first class converges and vanishes, so
does the integral of its product with any factor. -/
theorem rIntegrand_mul_eq_zero [NeZero N] (hF : ∀ x, 0 ≤ F x)
    (hint : Integrable (fun β ↦ F (D.oldPoint y β) * (D.rWeight hL 𝔫 r s y β : ℂ))
      (D.coordMeasure ρ))
    (h : D.rIntegrand hL 𝔫 r s F y = 0) (W : t.Field → ℂ) :
    D.rIntegrand hL 𝔫 r s (fun x ↦ F x * W x) y = 0 :=
  (D.rIntegrand_mul W).trans
    (integral_smul_eq_zero_of_nonneg_ae (.of_forall (D.mul_rWeight_nonneg hF y)) hint h _)

/-- **The new integrand of `F W`, `F ≥ 0` and `‖W‖ ≤ M`**, is at most `M` times that of `F`, where
the integral over the first class converges. -/
theorem norm_rIntegrand_mul_le [NeZero N] (hF : ∀ x, 0 ≤ F x)
    (hint : Integrable (fun β ↦ F (D.oldPoint y β) * (D.rWeight hL 𝔫 r s y β : ℂ))
      (D.coordMeasure ρ))
    {W : t.Field → ℂ} {M : ℝ} (hW : ∀ x, ‖W x‖ ≤ M) :
    ‖D.rIntegrand hL 𝔫 r s (fun x ↦ F x * W x) y‖ ≤ M * ‖D.rIntegrand hL 𝔫 r s F y‖ :=
  (congrArg _ (D.rIntegrand_mul W)).trans_le
    (norm_integral_smul_le_of_nonneg_ae (.of_forall (D.mul_rWeight_nonneg hF y)) hint
      (.of_forall fun _ ↦ hW _))

variable (hL 𝔫 r s) in
/-- **The carried factor `W` after the operation** ([WL], `eq:carried-step` for the operation `𝐑`):
the quotient of the integral over the old fields of the first class with the factor `W` by the
integrand of the new term. -/
def rCarried (W : t.Field → ℂ) : f.RSpace P hL ρ → ℂ :=
  (D.rIntegratedTerm hL 𝔫 r s ρ).divIntegrand
    (D.rIntegrand hL 𝔫 r s fun x ↦ t.integrand x * W x)

theorem measurable_rCarried {W : t.Field → ℂ} (hW : Measurable W) :
    Measurable (D.rCarried hL 𝔫 r s (ρ := ρ) W) :=
  ExpansionTerm.measurable_divIntegrand
    (D.measurable_rIntegrand hL 𝔫 r s ρ (t.measurable_integrand.mul hW))

/-- **The new integrand times the carried factor is the new integrand of `F W`** ([WL],
`eq:carried-step`), for a positive term, where the integral over the first class converges. -/
theorem integrand_mul_rCarried [NeZero N] (ht : t.IsPositive) (W : t.Field → ℂ)
    (hint : Integrable (fun β ↦ t.integrand (D.oldPoint y β) *
      (D.rWeight hL 𝔫 r s y β : ℂ)) (D.coordMeasure ρ)) :
    D.rIntegrand hL 𝔫 r s t.integrand y * D.rCarried hL 𝔫 r s W y =
      D.rIntegrand hL 𝔫 r s (fun x ↦ t.integrand x * W x) y := by
  by_cases h : D.rIntegrand hL 𝔫 r s t.integrand y = 0
  · rw [h, zero_mul, D.rIntegrand_mul_eq_zero ht hint h W]
  · exact ExpansionTerm.integrand_mul_divIntegrand
      (u := (D.rIntegratedTerm hL 𝔫 r s ρ).toExpansionTerm) (x := y) h

/-- **The carried factor keeps its bound** ([WL], `eq:carried-step`), for a positive term: it is a
mean of the values of `W` at the old fields over the new one. -/
theorem norm_rCarried_le [NeZero N] (ht : t.IsPositive) {W : t.Field → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hWM : ∀ x, ‖W x‖ ≤ M) (y : f.RSpace P hL ρ) :
    ‖D.rCarried hL 𝔫 r s W y‖ ≤ M := by
  by_cases hint : Integrable (fun β ↦ t.integrand (D.oldPoint y β) *
      (D.rWeight hL 𝔫 r s y β : ℂ)) (D.coordMeasure ρ)
  · exact ExpansionTerm.norm_divIntegrand_le hM (D.norm_rIntegrand_mul_le ht hint hWM)
  · have h0 : D.rCarried hL 𝔫 r s W y = 0 := ExpansionTerm.divIntegrand_of_integrand_eq_zero
      (u := (D.rIntegratedTerm hL 𝔫 r s ρ).toExpansionTerm) (x := y) (integral_undef hint)
    rwa [h0, norm_zero]

end Carried

end DensityTerm.ComponentForm.ROperationData

end WilsonLoop

end CoreLean
