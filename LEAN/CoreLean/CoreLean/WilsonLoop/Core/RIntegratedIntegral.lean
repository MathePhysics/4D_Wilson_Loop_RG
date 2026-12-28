module

public import CoreLean.WilsonLoop.Core.RIntegratedBound

/-!
# The integrals against a term of `𝐑ϱ`

By `lem:r-term` and `lem:box-slice` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the
part `(𝒳, 𝒳₁)` of the operation `𝐑` on a term `τ_t` has at the new field `V_n` the factors
`∏_{X ∈ 𝒳₁} χ_n(X^{∼-6}) ∏_{Y ∈ 𝒳 ∖ 𝒳₁} (1 - χ_n(Y^{∼-6})) ∏_{X ∈ 𝒳} w^r_X(V_n^{u_V})/𝒩^r_X`.
In the new term (`Core/RIntegratedTerm.lean`) those of a component `Y` of the second class belong to
the measure of the fields of `Y`, which has the density `κ_Y` (`Label.relicDensity`), with the
additional factor `1{χ_{n,Λ} ≠ 0}` and an indicator in the integrand.  This file shows that this
changes no integral: the integrals against the new term are those of the term with all the factors
in the integrand, against the reference measure `rRefMeasure`.

## Main statements

* `DensityTerm.ComponentForm.ROperationData.prod_fieldDensity_mul_rFactor`: the density of the new
  measure times the factors of the new integrand are the factors of `eq:r-term`, on the slice.
* `DensityTerm.ComponentForm.ROperationData.ae_prod_fieldDensity_smul_rIntegrand`: so the new
  integrand, with the density of the new measure, is an integral with the factors of `eq:r-term`.
* `DensityTerm.ComponentForm.ROperationData.integral_rIntegrand_smul`: the equality of the
  integrals, for a term whose integrand vanishes where the tests of a fresh density do
  (`CoreTerm.HasFreshTests.freshTest_ne_zero`).

## References

* Core, `lem:r-term`, `eq:r-term`, `lem:box-slice`, `thm:r-operation`(v), `def:history`(iii)(c).
-/

@[expose] public section

open Finset MeasureTheory

open scoped NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

namespace DensityTerm.ComponentForm.ROperationData

-- The unifier must not unfold the new label in the types of the fields.
attribute [local irreducible] Label.rLabel

variable {t : CoreTerm C G n} {f : t.ComponentForm} {P : ROperationParams}
  {D : f.ROperationData P} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {c : DensityConstants C G} {ρ : t.label.RChoice}

/-- The new label of the operation. -/
local notation "ℓ⁺" => Label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)

/-- **The density of the new measure times the factors of the new integrand** (Core, `lem:r-term`,
`eq:r-term`): at a field `y` of the new term on the slices `V_n = 1` on `G_r` of the components of
the second class, and over it an old field at which the tests of the boxes do not vanish, they are
the tests of the two classes and the densities of all the boxes at the new field `V_n`, times the
factors `Π^Θ_X`, `1 - P_X` at the old field. -/
theorem prod_fieldDensity_mul_rFactor (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (H : ∀ Y ∈ ρ.treated \ ρ.first, t.label.IsBoxWeightMeasurable P Y 𝔫 (r Y) s)
    {y : f.RSpace P hL ρ} {β : D.RCoord ρ}
    (hy : ∀ Y : ℓ⁺.largeComponents, y.2 Y ∈ f.sliceSet P ρ r Y)
    (hχ : ∀ Y ∈ ρ.treated \ ρ.first, t.label.boxTestFactorAt P Y 𝔫 (D.rBlock y) ≠ 0) :
    ((∏ Y : ℓ⁺.largeComponents,
        D.fieldDensity 𝔫 r s ρ Y (y.2 Y) : ℝ≥0) : ℝ) * D.rFactor hL 𝔫 r s y β =
      t.label.componentsWeight ρ.treated ρ.first 𝔫.toHistoryTests (D.rBlock y) *
        t.label.rBoxDensity P 𝔫 r s ρ.treated (D.rBlock y) *
          t.rDecompositionWeight P hL 𝔫 r s ρ.treatable ρ.treated (D.oldPoint y β) := by
  have hκ : ((∏ Y : ℓ⁺.largeComponents,
      D.fieldDensity 𝔫 r s ρ Y (y.2 Y) : ℝ≥0) : ℝ) =
      (∏ Y ∈ ρ.treated \ ρ.first, (1 - t.label.componentTest Y 𝔫.toHistoryTests (D.rBlock y))) *
        t.label.rBoxDensity P 𝔫 r s (ρ.treated \ ρ.first) (D.rBlock y) := by
    rw [D.prod_fieldDensity 𝔫 r s hρ, NNReal.coe_prod, Label.rBoxDensity_eq H, ← prod_mul_distrib]
    refine prod_congr rfl fun Y hY ↦ ?_
    have hYs := hρ Y (mem_sdiff.1 hY).1
    let Y' : ℓ⁺.largeComponents :=
      ⟨Y, Label.mem_largeComponents_rLabel.2
        ⟨ρ.treated_subset (mem_sdiff.1 hY).1, (mem_sdiff.1 hY).2⟩⟩
    exact Label.relicDensity_eq_mul_boxDensity hYs (H Y hY)
      (fun b hb ↦ rBlock_eq_one (Y := Y') hY hYs (hy Y') hb) (hχ Y hY)
  have hI : ((∏ Y : ℓ⁺.largeComponents,
      D.fieldDensity 𝔫 r s ρ Y (y.2 Y) : ℝ≥0) : ℝ) * D.relicIndicator hL 𝔫 r s ρ y =
      (∏ Y : ℓ⁺.largeComponents,
        D.fieldDensity 𝔫 r s ρ Y (y.2 Y) : ℝ≥0) := by
    by_cases h0 : ∀ Y : ℓ⁺.largeComponents,
        D.fieldDensity 𝔫 r s ρ Y (y.2 Y) ≠ 0
    · rw [show D.relicIndicator hL 𝔫 r s ρ y = 1 from
        prod_eq_one fun Y _ ↦
        Set.indicator_of_mem (show y.2 Y ∈ D.relicSet 𝔫 r s ρ Y from ⟨h0 Y, hy Y⟩) _, mul_one]
    · obtain ⟨Y, hY⟩ := not_forall_not.1 h0
      rw [prod_eq_zero (mem_univ Y) hY, NNReal.coe_zero, zero_mul]
  have hbox : t.label.rBoxDensity P 𝔫 r s (ρ.treated \ ρ.first) (D.rBlock y) *
      t.label.rBoxDensity P 𝔫 r s ρ.first (D.rBlock y) =
        t.label.rBoxDensity P 𝔫 r s ρ.treated (D.rBlock y) := prod_sdiff ρ.first_subset
  rw [rFactor, ← mul_assoc, ← mul_assoc, ← mul_assoc, hI, hκ, Label.componentsWeight_eq,
    inter_eq_right.2 ρ.first_subset, ← hbox]
  ring

/-- **At almost every field, the density of the measure times the factors of the operation are the
factors of `eq:r-term`** (Core, `lem:r-term`, `eq:r-term`): the density `κ_Y` of the measure near a
component `Y` of the second class, its factor `1{χ_{n,Λ} ≠ 0}` and the indicator `relicIndicator` of
the integrand give the factors of the second class.  Here `F` is a function of the old fields
which vanishes where the integrand of `τ_t` does, for instance this integrand times a carried
factor; the integrand vanishes where the tests of a fresh density do; and the weights of the boxes
of the second class are Borel functions.  Where the integrand of `τ_t` and the factors `Π^Θ_X` do
not vanish, `χ_{n,Λ}` does not vanish at the new field (`isBoxTested_rBlock`), and almost every new
field is on the slices. -/
theorem ae_forall_prod_fieldDensity_mul (h𝔫 : 𝔫.toHistoryTests = c.historyTests)
    (hρ : ρ.TreatsSmallOld P.toOperationParams) (ht : t.HasStageField P 𝔫)
    (hD : ∀ X : ρ.first, (D.firstIntegral X.2).IsOverSlab)
    (H : ∀ Y ∈ ρ.treated \ ρ.first, t.label.IsBoxWeightMeasurable P Y 𝔫 (r Y) s)
    (htest : ∀ x, t.integrand x ≠ 0 → t.freshTest c P.toOperationParams x ≠ 0)
    {F : t.Field → ℂ} (hF : ∀ x, F x ≠ 0 → t.integrand x ≠ 0) :
    ∀ᵐ y ∂f.rRefMeasure P hL ρ r, ∀ β : D.RCoord ρ,
      (((∏ Y : ℓ⁺.largeComponents, D.fieldDensity 𝔫 r s ρ Y (y.2 Y) : ℝ≥0) : ℝ) : ℂ) *
          (F (D.oldPoint y β) * (D.rWeight hL 𝔫 r s y β : ℂ)) =
        F (D.oldPoint y β) *
          ((t.label.componentsWeight ρ.treated ρ.first 𝔫.toHistoryTests (D.rBlock y) *
            t.label.rBoxDensity P 𝔫 r s ρ.treated (D.rBlock y) *
              t.rDecompositionWeight P hL 𝔫 r s ρ.treatable ρ.treated (D.oldPoint y β) *
                D.lawDensity y β : ℝ) : ℂ) := by
  have hslice (Y : ℓ⁺.largeComponents) :
      ∀ᵐ y ∂f.rRefMeasure P hL ρ r, y.2 Y ∈ f.sliceSet P ρ r Y := by
    have hq : QuasiMeasurePreserving (fun y : f.RSpace P hL ρ ↦ y.2 Y)
        (f.rRefMeasure P hL ρ r) (f.refMeasure P ρ r Y) :=
      (Measure.quasiMeasurePreserving_eval _ Y).comp Measure.quasiMeasurePreserving_snd
    exact hq.ae (ae_mem_sliceSet P ρ r Y)
  refine (ae_all_iff.2 hslice).mono fun y hy β ↦ ?_
  by_cases hF0 : F (D.oldPoint y β) = 0
  · simp [hF0]
  by_cases hβ : D.lawDensity y β = 0
  · simp [rWeight, hβ]
  by_cases hw : t.rDecompositionWeight P hL 𝔫 r s ρ.treatable ρ.treated (D.oldPoint y β) = 0
  · simp [rWeight, rFactor, hw]
  have hΦ := hF _ hF0
  rw [← prod_fieldDensity_mul_rFactor hρ H hy fun Y hY ↦ (isBoxTested_rBlock h𝔫 hρ ht hD
    (D.density_ne_zero_of_lawDensity_ne_zero hβ) hΦ
    (htest _ hΦ) hw (mem_sdiff.1 hY).1).boxTestFactorAt_ne_zero, rWeight]
  push_cast
  ring

/-- **The integrand of the new term, with the density of its measure, is the integral over the
coordinates of the old integrand with all the factors of `eq:r-term`** (Core, `lem:r-term`,
`eq:r-term`, `thm:r-operation`(v)): `ae_forall_prod_fieldDensity_mul`, integrated over the
coordinates. -/
theorem ae_prod_fieldDensity_smul_rIntegrand (h𝔫 : 𝔫.toHistoryTests = c.historyTests)
    (hρ : ρ.TreatsSmallOld P.toOperationParams) (ht : t.HasStageField P 𝔫)
    (hD : ∀ X : ρ.first, (D.firstIntegral X.2).IsOverSlab)
    (H : ∀ Y ∈ ρ.treated \ ρ.first, t.label.IsBoxWeightMeasurable P Y 𝔫 (r Y) s)
    (htest : ∀ x, t.integrand x ≠ 0 → t.freshTest c P.toOperationParams x ≠ 0)
    {F : t.Field → ℂ} (hF : ∀ x, F x ≠ 0 → t.integrand x ≠ 0) :
    ∀ᵐ y ∂f.rRefMeasure P hL ρ r,
      (∏ Y : ℓ⁺.largeComponents, D.fieldDensity 𝔫 r s ρ Y (y.2 Y) : ℝ≥0) •
          D.rIntegrand hL 𝔫 r s F y =
        ∫ β, F (D.oldPoint y β) *
          ((t.label.componentsWeight ρ.treated ρ.first 𝔫.toHistoryTests (D.rBlock y) *
            t.label.rBoxDensity P 𝔫 r s ρ.treated (D.rBlock y) *
              t.rDecompositionWeight P hL 𝔫 r s ρ.treatable ρ.treated (D.oldPoint y β) *
                D.lawDensity y β : ℝ) : ℂ) ∂D.coordMeasure ρ := by
  refine (ae_forall_prod_fieldDensity_mul h𝔫 hρ ht hD H htest hF).mono fun y hy ↦ ?_
  rw [NNReal.smul_def, ← Complex.coe_smul, smul_eq_mul, rIntegrand, ← integral_const_mul]
  exact integral_congr_ae (.of_forall hy)

omit [NeZero N] in
/-- The density of the measure of the new term with respect to `rRefMeasure` is measurable. -/
theorem measurable_prod_fieldDensity : Measurable fun y : f.RSpace P hL ρ ↦
    ∏ Y : ℓ⁺.largeComponents, D.fieldDensity 𝔫 r s ρ Y (y.2 Y) :=
  Finset.measurable_fun_prod _ fun Y _ ↦
    (D.measurable_fieldDensity 𝔫 r s ρ Y).comp ((measurable_pi_apply Y).comp measurable_snd)

/-- **The integrals against the new term are those with all the factors of `eq:r-term` in the
integrand** (Core, `lem:r-term`, `eq:r-term`, `thm:r-operation`(v)):
`ae_prod_fieldDensity_smul_rIntegrand`, integrated. -/
theorem integral_rIntegrand_smul (h𝔫 : 𝔫.toHistoryTests = c.historyTests)
    (hρ : ρ.TreatsSmallOld P.toOperationParams) (ht : t.HasStageField P 𝔫)
    (hD : ∀ X : ρ.first, (D.firstIntegral X.2).IsOverSlab)
    (H : ∀ Y ∈ ρ.treated \ ρ.first, t.label.IsBoxWeightMeasurable P Y 𝔫 (r Y) s)
    (htest : ∀ x, t.integrand x ≠ 0 → t.freshTest c P.toOperationParams x ≠ 0)
    {F : t.Field → ℂ} (hF : ∀ x, F x ≠ 0 → t.integrand x ≠ 0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (g : f.RSpace P hL ρ → E) :
    ∫ y, D.rIntegrand hL 𝔫 r s F y • g y ∂D.rMeasure hL 𝔫 r s ρ =
      ∫ y, (∫ β, F (D.oldPoint y β) *
        ((t.label.componentsWeight ρ.treated ρ.first 𝔫.toHistoryTests (D.rBlock y) *
          t.label.rBoxDensity P 𝔫 r s ρ.treated (D.rBlock y) *
            t.rDecompositionWeight P hL 𝔫 r s ρ.treatable ρ.treated (D.oldPoint y β) *
              D.lawDensity y β : ℝ) : ℂ) ∂D.coordMeasure ρ) • g y
        ∂f.rRefMeasure P hL ρ r := by
  rw [rMeasure_eq_withDensity, integral_withDensity_eq_integral_smul measurable_prod_fieldDensity]
  refine integral_congr_ae
    ((ae_prod_fieldDensity_smul_rIntegrand h𝔫 hρ ht hD H htest hF).mono fun y hy ↦ ?_)
  dsimp only
  rw [← smul_assoc, hy]

end DensityTerm.ComponentForm.ROperationData

end WilsonLoop

end CoreLean
