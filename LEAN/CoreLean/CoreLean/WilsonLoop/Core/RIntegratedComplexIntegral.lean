module

public import CoreLean.WilsonLoop.Core.RIntegratedIntegral
public import CoreLean.WilsonLoop.Core.ROperationDensity

/-!
# The part of `𝐑` with the first class integrated out has the complex measure of the part

The part `(𝒳, 𝒳₁)` of the operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:r-operation`(iv)) on a term `τ_t` is formed in two ways.  `CoreTerm.rOperationTerm` keeps the
fields of `τ_t` and resamples the field `V_n` in the boxes of the treated components with the laws
`ν̄^r_X` and `ν^r_X`.  The new term `rCoreTerm` of `thm:r-operation`(i), (v) has the fields of the
new label: the old fields of the first class are integrated out, and the laws of the boxes are
densities (`lem:box-slice`).  This file shows that the two have the same complex measure on the
field `V_n`, so that `lem:r-integrals` and `lem:r-decomposition`, which are proved for the first,
hold for the second.

## Main statements

* `DensityTerm.ComponentForm.ROperationData.IsConstruction.integral_rIntegrand_smul_comp_rBlock`:
  the integrals of a function of the new field against the new term, for an integrand `F`.
* `DensityTerm.ComponentForm.ROperationData.IsConstruction.sameComplexIntegrals_rCoreTerm`: the two
  terms have the same integrals; `complexMeasure_rCoreTerm`: they have the same complex measure.
  The hypotheses on the term are named by `CoreTerm.IsIntegratedOutSetting`.
* `DensityTerm.ComponentForm.ROperationData.IsConstruction.integrable_rIntegrand`: the new integrand
  is integrable.
* `DensityTerm.ComponentForm.ROperationData.IsConstruction.ae_integrand_mul_rCarried`: at almost
  every new field the integrand times the carried factor is the integral with the factor.

## References

* Core, `def:r-operation`, `lem:box-slice`, `lem:r-term`, `eq:r-term`, `lem:r-integrals`,
  `lem:stage-coordinates`(iii), `eq:stage-jacobian`, `thm:r-operation`(i), (v).
-/

@[expose] public section

open Asymptotics Finset MeasureTheory

open scoped ENNReal NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

-- The unifier must not unfold the new label in the types of the fields.
attribute [local irreducible] Label.rLabel

namespace CoreTerm

open DensityTerm.ComponentForm (bondLaw)

variable {t : CoreTerm C G n} {P : ROperationParams} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {c : DensityConstants C G} {ρ : t.label.RChoice}
  {S : Finset (Finset (C.pi n t.label.ord_le).Idx)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {g : GField G (C.cellNum n) → E}

/-! ### The hypotheses on the term -/

/-- **The hypotheses under which the new term with the first class integrated out has the integrals
of the operation** (Core, `lem:r-term`, `thm:r-operation`(i), (v)), for the stages `𝔫`, the
components `S` on which the operation acts, their orientations `r`, the smallness `s` and the
constants `c`: those of `lem:r-integrals` on the integrability and on the boxes, and that `τ_t` is a
term of a fresh density.  Unlike `lem:r-integrals` it asks nothing of the normalisations `𝒩^r_X`.
That the choice `(𝒳, 𝒳₁)` treats small and old components (`Label.RChoice.TreatsSmallOld`) is about
the choice, not the term, and stays a hypothesis of its own. -/
structure IsIntegratedOutSetting (t : CoreTerm C G n) (P : ROperationParams)
    (S : Finset (Finset (C.pi n t.label.ord_le).Idx)) (𝔫 : StageNumbers C G)
    (r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
    (c : DensityConstants C G) : Prop where
  /-- The tests of the stages are those of the constants.  This is not about the term either; it is
  here since `𝔫` and `c` are the same for all the terms of a density and all the choices. -/
  toHistoryTests_eq : 𝔫.toHistoryTests = c.historyTests
  /-- On the bonds with no end in a box `Λ_X` the field `V_n` is the one the stages form from the
  data (`def:stages`, `lem:stage-coordinates`(iii)). -/
  hasStageField : t.HasStageField P 𝔫
  /-- The integrand vanishes where the tests of a fresh density do (`lem:box-tests`); so it is if
  the term carries these tests (`CoreTerm.HasFreshTests.freshTest_ne_zero`). -/
  freshTest_ne_zero : ∀ x, t.integrand x ≠ 0 → t.freshTest c P.toOperationParams x ≠ 0
  /-- The weights of the boxes, at the orientations `r`, are Borel in the field, which
  `def:box-weight` uses in its integrals without saying so. -/
  isBoxWeightMeasurable :
    ∀ X ∈ S, t.label.IsSmallOld P.toOperationParams X →
      t.label.IsBoxWeightMeasurable P X 𝔫 (r X) s
  /-- The term is a finite measure (`def:density`(iv)). -/
  integrable : Integrable t.integrand t.measure

/-- The hypotheses of `lem:r-integrals` give those on the integrability and on the boxes. -/
theorem IsRIntegralsSetting.isIntegratedOutSetting {B₃ : ℝ}
    (h : t.IsRIntegralsSetting P S hL 𝔫 r s B₃)
    (h𝔫 : 𝔫.toHistoryTests = c.historyTests)
    (ht : t.HasStageField P 𝔫)
    (hO : ∀ x, t.integrand x ≠ 0 → t.freshTest c P.toOperationParams x ≠ 0) :
    t.IsIntegratedOutSetting P S 𝔫 r s c :=
  ⟨h𝔫, ht, hO, h.isBoxWeightMeasurable, h.integrable⟩

/-- The weights of the boxes of the treated components are Borel in the field. -/
theorem IsIntegratedOutSetting.isBoxWeightMeasurable_of_mem
    (hS : t.IsIntegratedOutSetting P S 𝔫 r s c) (hρS : ρ.treated ⊆ S)
    (hρ : ρ.TreatsSmallOld P.toOperationParams) :
    ∀ X ∈ ρ.treated, t.label.IsBoxWeightMeasurable P X 𝔫 (r X) s := fun X hX ↦
  hS.isBoxWeightMeasurable X (hρS hX) (hρ X hX)

/-! ### The integrand over the new values on the boxes -/

variable (t P hL 𝔫 r s ρ g) in
/-- The integrand of `eq:r-term` as a function of the new values `v` on the boxes and of the old
field `x`: the integrand of `τ_t` with the factors `Π^Θ_X`, `1 - P_X` at `x`, times the tests of
the two classes, the densities of the boxes and `g` at the field glued from `v` and the field `V_n`
of `x`. -/
def boxIntegrand (q : (ρ.treatedBoxBonds P → G.carrier) × t.Field) : E :=
  let W := GField.glue (ρ.treatedBoxBonds P) q.1 (t.toBlock q.2)
  (t.integrand q.2 * (t.rDecompositionWeight P hL 𝔫 r s ρ.treatable ρ.treated q.2 : ℂ)) •
    ((t.label.componentsWeight ρ.treated ρ.first 𝔫.toHistoryTests W *
      t.label.rBoxDensity P 𝔫 r s ρ.treated W : ℝ) : ℂ) • g W

/-- The integrand of `eq:r-term` is integrable over the new values on the boxes and the old fields,
for a bounded strongly measurable `g`: the densities of the boxes have integrals which are at most
the masses of the laws of the boxes. -/
theorem IsIntegratedOutSetting.integrable_boxIntegrand
    (hS : t.IsIntegratedOutSetting P S 𝔫 r s c) (hρS : ρ.treated ⊆ S)
    (hρ : ρ.TreatsSmallOld P.toOperationParams) (hg : StronglyMeasurable g)
    (hgk : ∃ k, ∀ W, ‖g W‖ ≤ k) :
    Integrable (t.boxIntegrand P hL 𝔫 r s ρ g)
      ((Measure.pi fun b : ρ.treatedBoxBonds P ↦ bondLaw P ρ r b).prod t.measure) := by
  obtain ⟨k, hgk⟩ := hgk
  have hX : ∀ X ∈ ρ.treated, t.label.IsSmallOld P.toOperationParams X := hρ
  set K := t.label.boxResampleKernelProd P 𝔫 r s ρ.treated ρ.first hX
  set Φ : t.Field → ℂ := fun x ↦
    t.integrand x * (t.rDecompositionWeight P hL 𝔫 r s ρ.treatable ρ.treated x : ℂ)
  have hΦ : Integrable Φ t.measure :=
    (t.integrable_rDecompositionWeight_smul P hL 𝔫 r s ρ.treatable ρ.treated hS.integrable).congr
      (.of_forall fun _ ↦ Complex.real_smul.trans (mul_comm ..))
  have hW : Measurable fun q : (ρ.treatedBoxBonds P → G.carrier) × t.Field ↦
      GField.glue (ρ.treatedBoxBonds P) q.1 (t.toBlock q.2) :=
    (GField.measurable_glue _).comp (measurable_id.prodMap t.measurable_toBlock)
  have hcw := t.label.measurable_componentsWeight ρ.treated ρ.first 𝔫.toHistoryTests
  have hbd := t.label.measurable_rBoxDensity P 𝔫 r s ρ.treated
  have hm : AEStronglyMeasurable (t.boxIntegrand P hL 𝔫 r s ρ g)
      ((Measure.pi fun b : ρ.treatedBoxBonds P ↦ bondLaw P ρ r b).prod t.measure) :=
    hΦ.aestronglyMeasurable.comp_snd.smul ((Complex.measurable_ofReal.comp
      ((hcw.mul hbd).comp hW)).stronglyMeasurable.smul
        (hg.comp_measurable hW)).aestronglyMeasurable
  refine ⟨hm, ?_⟩
  have hle (x : t.Field) (v : ρ.treatedBoxBonds P → G.carrier) :
      ‖t.boxIntegrand P hL 𝔫 r s ρ g (v, x)‖ₑ ≤
        ENNReal.ofReal (t.label.rBoxDensity P 𝔫 r s ρ.treated
          (GField.glue (ρ.treatedBoxBonds P) v (t.toBlock x))) * (‖Φ x‖ₑ * ENNReal.ofReal k) := by
    set W := GField.glue (ρ.treatedBoxBonds P) v (t.toBlock x)
    have hd := t.label.rBoxDensity_nonneg P 𝔫 r s ρ.treated W
    have hk : ‖g W‖ₑ ≤ ENNReal.ofReal k := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hgk W)
    have hc : ‖((t.label.componentsWeight ρ.treated ρ.first 𝔫.toHistoryTests W *
        t.label.rBoxDensity P 𝔫 r s ρ.treated W : ℝ) : ℂ)‖ₑ ≤
          ENNReal.ofReal (t.label.rBoxDensity P 𝔫 r s ρ.treated W) := by
      rw [← ofReal_norm, Complex.norm_real, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hd]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_of_le_one_left hd (t.label.abs_componentsWeight_le_one _ _ _ W))
    change ‖Φ x • _ • g W‖ₑ ≤ _
    rw [eNorm_smul, eNorm_smul, mul_left_comm]
    exact mul_le_mul' hc (mul_le_mul' le_rfl hk)
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hm.eNorm]
  calc ∫⁻ x, ∫⁻ v, ‖t.boxIntegrand P hL 𝔫 r s ρ g (v, x)‖ₑ
        ∂(Measure.pi fun b : ρ.treatedBoxBonds P ↦ bondLaw P ρ r b) ∂t.measure
      ≤ ∫⁻ x, K.bound * (‖Φ x‖ₑ * ENNReal.ofReal k) ∂t.measure := by
        refine lintegral_mono fun x ↦ (lintegral_mono (hle x)).trans ?_
        rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top eNorm_ne_top ENNReal.ofReal_ne_top)]
        refine mul_le_mul' ?_ le_rfl
        exact (Label.lintegral_rBoxDensity_glue (𝒳₁ := ρ.first) hρ
          (hS.isBoxWeightMeasurable_of_mem hρS hρ) (t.toBlock x)).trans_le
          (ProbabilityTheory.Kernel.measure_le_bound K _ _)
    _ < ∞ := by
        rw [lintegral_const_mul' _ _ (ProbabilityTheory.Kernel.bound_ne_top K),
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        exact ENNReal.mul_lt_top (ProbabilityTheory.Kernel.bound_lt_top K)
          (ENNReal.mul_lt_top hΦ.2 ENNReal.ofReal_lt_top)

/-- **The integral over the new values on the boxes is that against the laws of the boxes** (Core,
`lem:box-slice`, `eq:r-term`), at an old field. -/
theorem IsIntegratedOutSetting.integral_boxIntegrand
    (hS : t.IsIntegratedOutSetting P S 𝔫 r s c) (hρS : ρ.treated ⊆ S)
    (hρ : ρ.TreatsSmallOld P.toOperationParams) (hg : StronglyMeasurable g) (x : t.Field) :
    ∫ v, t.boxIntegrand P hL 𝔫 r s ρ g (v, x)
        ∂(Measure.pi fun b : ρ.treatedBoxBonds P ↦ bondLaw P ρ r b) =
      (t.integrand x * (t.rDecompositionWeight P hL 𝔫 r s ρ.treatable ρ.treated x : ℂ)) •
        ∫ W, (t.label.componentsWeight ρ.treated ρ.first 𝔫.toHistoryTests W : ℂ) • g W
          ∂t.label.boxResampleKernelProd P 𝔫 r s ρ.treated ρ.first hρ (t.toBlock x) := by
  have hcw := t.label.measurable_componentsWeight ρ.treated ρ.first 𝔫.toHistoryTests
  have h := Label.integral_boxResampleKernelProd (𝒳₁ := ρ.first) hρ
    (hS.isBoxWeightMeasurable_of_mem hρS hρ) (t.toBlock x)
    ((Complex.measurable_ofReal.comp hcw).stronglyMeasurable.smul hg)
  refine Eq.trans ?_ (congrArg _ h.symm)
  rw [← integral_smul]
  refine integral_congr_ae (.of_forall fun v ↦ ?_)
  refine congrArg (_ • ·) ?_
  rw [mul_comm, Complex.ofReal_mul, mul_smul, Complex.coe_smul]
  rfl

end CoreTerm

namespace DensityTerm.ComponentForm.ROperationData

variable {t : CoreTerm C G n} {f : t.ComponentForm} {P : ROperationParams}
  {D : f.ROperationData P} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {c : DensityConstants C G} {ρ : t.label.RChoice}
  {S : Finset (Finset (C.pi n t.label.ord_le).Idx)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {g : GField G (C.cellNum n) → E}

section Construction

variable (hc : D.IsConstruction S hL 𝔫 s) (hρS : ρ.treated ⊆ S)
  (hρ : ρ.TreatsSmallOld P.toOperationParams)

include hc hρS hρ

/-- **The law of the old fields and of the new values on the boxes, for the integrals of the
construction** (Core, `lem:stage-coordinates`, `thm:r-operation`(v)): over the fields of the new
term and the coordinates, with the density of the law of the old fields (`lawDensity`), it is the
product of the laws of the boxes and of the measure of `τ_t` on a set `A` of old fields, off which
the integrand of `eq:r-term` vanishes. -/
theorem IsConstruction.exists_map_restrict_oldPoint :
    ∃ A : Set t.Field,
      (((f.rRefMeasure P hL ρ r).prod (D.coordMeasure ρ)).withDensity fun p ↦
        (D.lawDensity p.1 p.2 : ℝ≥0∞)).map
          (fun p ↦ (GField.restrict (ρ.treatedBoxBonds P) (D.rBlock p.1), D.oldPoint p.1 p.2)) =
        (Measure.pi fun b : ρ.treatedBoxBonds P ↦ bondLaw P ρ r b).prod (t.measure.restrict A) ∧
      ∀ x ∉ A, t.integrand x *
        (t.rDecompositionWeight P hL 𝔫 r s ρ.treatable ρ.treated x : ℂ) = 0 := by
  choose A hA hA' using fun X : ρ.first ↦ hc.exists_isChangeOfVariables
    ⟨X, ρ.first_subset_largeComponents X.2⟩ (hρS (ρ.first_subset X.2)) (hρ X (ρ.first_subset X.2))
  refine ⟨_, D.map_restrict_oldPoint hρ hA, fun x hx ↦ ?_⟩
  obtain ⟨X, hX⟩ := not_forall.1 hx
  by_contra h
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 h
  exact hX (hA' X x h₁ (r X)
    (t.operationGaugeFactor_ne_zero_of_rDecompositionWeight_ne_zero P hL 𝔫 (ρ.first_subset X.2)
      (Complex.ofReal_ne_zero.1 h₂)))

/-- Over a field of the new term and coordinates at which the density of the integrals does not
vanish, the new field `V_n` is glued from its values on the boxes and the old field `V_n` (Core,
`lem:stage-coordinates`(iii), `eq:preparatory-field`: the operation changes `V_n` in the boxes
only). -/
theorem IsConstruction.glue_restrict_toBlock_oldPoint {y : f.RSpace P hL ρ} {β : D.RCoord ρ}
    (hβ : D.density (D.rBlock y) β ≠ 0) :
    GField.glue (ρ.treatedBoxBonds P) (GField.restrict (ρ.treatedBoxBonds P) (D.rBlock y))
      (t.toBlock (D.oldPoint y β)) = D.rBlock y := by
  refine funext₂ fun μ x ↦ ?_
  by_cases hb : (μ, x) ∈ ρ.treatedBoxBonds P
  · exact GField.glue_of_mem hb
  · exact (GField.glue_of_notMem hb).trans (D.toBlock_oldPoint_eq
      (hc.isOverSlab_first hρS hρ) y β hβ (b := (μ, x)) fun X hX hbX ↦
        hb (Label.RChoice.mem_treatedBoxBonds.2 ⟨X, hX, hbX⟩))

/-- The integrand of `eq:r-term` over a field of the new term and coordinates, in the new field. -/
theorem IsConstruction.lawDensity_smul_boxIntegrand (y : f.RSpace P hL ρ) (β : D.RCoord ρ) :
    D.lawDensity y β • t.boxIntegrand P hL 𝔫 r s ρ g
        (GField.restrict (ρ.treatedBoxBonds P) (D.rBlock y), D.oldPoint y β) =
      (t.integrand (D.oldPoint y β) *
        ((t.label.componentsWeight ρ.treated ρ.first 𝔫.toHistoryTests (D.rBlock y) *
          t.label.rBoxDensity P 𝔫 r s ρ.treated (D.rBlock y) *
            t.rDecompositionWeight P hL 𝔫 r s ρ.treatable ρ.treated (D.oldPoint y β) *
              D.lawDensity y β : ℝ) : ℂ)) • g (D.rBlock y) := by
  by_cases hβ : D.lawDensity y β = 0
  · simp [hβ]
  simp only [CoreTerm.boxIntegrand, hc.glue_restrict_toBlock_oldPoint hρS hρ
    (D.density_ne_zero_of_lawDensity_ne_zero hβ)]
  rw [NNReal.smul_def, ← Complex.coe_smul, smul_smul, smul_smul]
  congr 1
  push_cast
  ring

variable (hS : t.IsIntegratedOutSetting P S 𝔫 r s c)

include hS

/-- The integrand of `eq:r-term` over the fields of the new term and the coordinates, with the
density of the law of the old fields, is integrable. -/
theorem IsConstruction.integrable_lawDensity_smul_boxIntegrand (hg : StronglyMeasurable g)
    (hgk : ∃ k, ∀ W, ‖g W‖ ≤ k) :
    Integrable (fun p : f.RSpace P hL ρ × D.RCoord ρ ↦ D.lawDensity p.1 p.2 •
        t.boxIntegrand P hL 𝔫 r s ρ g
          (GField.restrict (ρ.treatedBoxBonds P) (D.rBlock p.1), D.oldPoint p.1 p.2))
      ((f.rRefMeasure P hL ρ r).prod (D.coordMeasure ρ)) := by
  obtain ⟨A, hA, -⟩ := hc.exists_map_restrict_oldPoint (r := r) hρS hρ
  have hi := hA ▸ (hS.integrable_boxIntegrand (hL := hL) hρS hρ hg hgk).mono_measure
    (Measure.prod_mono le_rfl (Measure.restrict_le_self (s := A)))
  exact (integrable_withDensity_iff_integrable_smul (D.measurable_lawDensity hL ρ)).1
    ((integrable_map_measure hi.1 (D.measurable_restrict_oldPoint hL ρ).aemeasurable).1 hi)

/-- The integral of the integrand of `eq:r-term` over the fields of the new term and the
coordinates, with the density of the law of the old fields, is that over the old fields and the
laws of the boxes. -/
theorem IsConstruction.integral_lawDensity_smul_boxIntegrand (hg : StronglyMeasurable g)
    (hgk : ∃ k, ∀ W, ‖g W‖ ≤ k) :
    ∫ p, D.lawDensity p.1 p.2 • t.boxIntegrand P hL 𝔫 r s ρ g
        (GField.restrict (ρ.treatedBoxBonds P) (D.rBlock p.1), D.oldPoint p.1 p.2)
          ∂(f.rRefMeasure P hL ρ r).prod (D.coordMeasure ρ) =
      ∫ x, (t.integrand x * (t.rDecompositionWeight P hL 𝔫 r s ρ.treatable ρ.treated x : ℂ)) •
        ∫ W, (t.label.componentsWeight ρ.treated ρ.first 𝔫.toHistoryTests W : ℂ) • g W
          ∂t.label.boxResampleKernelProd P 𝔫 r s ρ.treated ρ.first hρ (t.toBlock x)
        ∂t.measure := by
  obtain ⟨A, hA, hA₀⟩ := hc.exists_map_restrict_oldPoint (r := r) hρS hρ
  have hi := (hS.integrable_boxIntegrand (hL := hL) hρS hρ hg hgk).mono_measure
    (Measure.prod_mono le_rfl (Measure.restrict_le_self (s := A)))
  rw [← integral_withDensity_eq_integral_smul (D.measurable_lawDensity hL ρ),
    ← integral_map (D.measurable_restrict_oldPoint hL ρ).aemeasurable (hA ▸ hi).1, hA,
    integral_prod_symm _ hi]
  simp only [hS.integral_boxIntegrand hρS hρ hg]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by rw [hA₀ x hx, zero_smul]

/-- **The new integrand is integrable** (Core, `def:density`(iv), `thm:r-operation`(v)) for the
integrals of the construction, if the old one is. -/
theorem IsConstruction.integrable_rIntegrand :
    Integrable (D.rIntegrand hL 𝔫 r s t.integrand) (D.rMeasure hL 𝔫 r s ρ) := by
  have h := (hc.integrable_lawDensity_smul_boxIntegrand (g := fun _ ↦ (1 : ℂ)) hρS hρ hS
    stronglyMeasurable_const ⟨1, fun _ ↦ norm_one.le⟩).integral_prod_left
  rw [rMeasure_eq_withDensity, integrable_withDensity_iff_integrable_smul
    measurable_prod_fieldDensity]
  refine h.congr ((ae_prod_fieldDensity_smul_rIntegrand hS.toHistoryTests_eq hρ hS.hasStageField
    (hc.isOverSlab_first hρS hρ)
    (fun Y hY ↦ hS.isBoxWeightMeasurable_of_mem hρS hρ Y (mem_sdiff.1 hY).1)
    hS.freshTest_ne_zero fun _ h ↦ h).mono fun y hy ↦ ?_)
  refine Eq.trans (integral_congr_ae (.of_forall fun β ↦ ?_)) hy.symm
  exact (hc.lawDensity_smul_boxIntegrand hρS hρ y β).trans (mul_one _)

/-- **The integrals of a function of the new field `V_n` against the new term** (Core,
`lem:r-term`, `eq:r-term`, `lem:box-slice`, `thm:r-operation`(i), (v)), for the integrals of the
construction: the old fields of the first class being integrated out, and the laws of the boxes
being densities, they are those of the part of the operation, which resamples the field in the
boxes. -/
theorem IsConstruction.integral_rIntegrand_smul_comp_rBlock (hg : StronglyMeasurable g)
    (hgk : ∃ k, ∀ W, ‖g W‖ ≤ k) :
    ∫ y, D.rIntegrand hL 𝔫 r s t.integrand y • g (D.rBlock y) ∂D.rMeasure hL 𝔫 r s ρ =
      ∫ x, (t.integrand x * (t.rDecompositionWeight P hL 𝔫 r s ρ.treatable ρ.treated x : ℂ)) •
        ∫ W, (t.label.componentsWeight ρ.treated ρ.first 𝔫.toHistoryTests W : ℂ) • g W
          ∂t.label.boxResampleKernelProd P 𝔫 r s ρ.treated ρ.first hρ (t.toBlock x)
        ∂t.measure := by
  by_cases hE : CompleteSpace E
  · rw [← hc.integral_lawDensity_smul_boxIntegrand hρS hρ hS hg hgk,
      integral_prod _ (hc.integrable_lawDensity_smul_boxIntegrand hρS hρ hS hg hgk),
      integral_rIntegrand_smul hS.toHistoryTests_eq hρ hS.hasStageField (hc.isOverSlab_first hρS hρ)
        (fun Y hY ↦ hS.isBoxWeightMeasurable_of_mem hρS hρ Y (mem_sdiff.1 hY).1)
        hS.freshTest_ne_zero fun _ h ↦ h]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [← integral_smul_const]
    exact integral_congr_ae (.of_forall fun β ↦ (hc.lawDensity_smul_boxIntegrand hρS hρ y β).symm)
  · simp [integral_of_not_completeSpace hE]

/-- **The part of `𝐑` with the first class integrated out has the integrals of the part** (Core,
`def:r-operation`(iv), `lem:r-term`, `lem:box-slice`, `thm:r-operation`(i), (v)): it has the
integrals of `CoreTerm.rOperationTerm`, for which `lem:r-decomposition` and `lem:r-integrals` are
proved.  The integrals over the old fields are those of the construction, and the term is one of a
fresh density (`CoreTerm.IsIntegratedOutSetting`): it is integrable and carries the tests of
`lem:box-tests`, the stages read the tests of the constants and form its field `V_n` off the
boxes, and the weights of the boxes are Borel.  The condition `𝒩^r_X > 0` of `lem:r-integrals` is
not needed: where `𝒩^r_X = 0`, both terms give the box no mass. -/
theorem IsConstruction.sameComplexIntegrals_rCoreTerm (𝔱 : TransportRule G C.toScales) :
    (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).SameComplexIntegrals E
      (t.rOperationTerm P hL 𝔫 r s ρ).toExpansionTerm := fun _ hg hgk ↦
  (hc.integral_rIntegrand_smul_comp_rBlock hρS hρ hS hg hgk).trans
    (Label.complexIntegral_rComponentsTerm_toList ρ.treated hρ _
      (t.integrable_integrand_rDecompositionTerm P hL 𝔫 r s ρ.treatable ρ.treated hS.integrable)
      hg hgk).symm

/-- **The part of `𝐑` with the first class integrated out has the complex measure of the part**
(Core, `def:r-operation`(iv), `lem:r-term`, `thm:r-operation`(i), (v)), under the hypotheses of
`sameComplexIntegrals_rCoreTerm`. -/
theorem IsConstruction.complexMeasure_rCoreTerm (𝔱 : TransportRule G C.toScales) :
    (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).complexMeasure =
      (t.rOperationTerm P hL 𝔫 r s ρ).complexMeasure :=
  (hc.sameComplexIntegrals_rCoreTerm hρS hρ hS 𝔱).complexMeasure_eq
    (hc.integrable_rIntegrand hρS hρ hS) (Label.integrable_integrand_rComponentsTerm _
      (t.integrable_integrand_rDecompositionTerm P hL 𝔫 r s _ _ hS.integrable))

/-! ### The carried factor -/

/-- **The integral over the old fields of the first class converges at almost every new field**
(Core, `lem:r-term`, `thm:r-operation`(v)), for the integrals of the construction: by Fubini, from
the integral over the new fields and the old ones. -/
theorem IsConstruction.ae_integrable_mul_rWeight :
    ∀ᵐ y ∂D.rMeasure hL 𝔫 r s ρ, Integrable
      (fun β ↦ t.integrand (D.oldPoint y β) * (D.rWeight hL 𝔫 r s y β : ℂ))
        (D.coordMeasure ρ) := by
  have h := (hc.integrable_lawDensity_smul_boxIntegrand (g := fun _ ↦ (1 : ℂ)) hρS hρ hS
    stronglyMeasurable_const ⟨1, fun _ ↦ norm_one.le⟩).prod_right_ae
  rw [rMeasure_eq_withDensity, ae_withDensity_iff measurable_prod_fieldDensity.coe_nnreal_ennreal]
  filter_upwards [h, ae_forall_prod_fieldDensity_mul hS.toHistoryTests_eq hρ hS.hasStageField
    (hc.isOverSlab_first hρS hρ)
    (fun Y hY ↦ hS.isBoxWeightMeasurable_of_mem hρS hρ Y (mem_sdiff.1 hY).1)
    hS.freshTest_ne_zero fun _ h ↦ h] with y h₁ h₂ hκ
  refine (integrable_const_mul_iff (IsUnit.mk0 _ ?_) _).1 (h₁.congr (.of_forall fun β ↦
    ((hc.lawDensity_smul_boxIntegrand hρS hρ y β).trans (mul_one _)).trans (h₂ β).symm))
  exact Complex.ofReal_ne_zero.2 (NNReal.coe_ne_zero.2 (ENNReal.coe_ne_zero.1 hκ))

/-- **At almost every new field the new integrand times the carried factor is the integral over the
old fields with the factor `W`** (Core, `lem:r-term`; Supplement `S-prop:ensemble-operation`(ii);
[WL] `eq:carried-step`), for the integrals of the construction and a positive term: there the
integral over the old fields converges (`integrand_mul_rCarried`). -/
theorem IsConstruction.ae_integrand_mul_rCarried (hpos : t.IsPositive) (W : t.Field → ℂ) :
    ∀ᵐ y ∂D.rMeasure hL 𝔫 r s ρ, D.rIntegrand hL 𝔫 r s t.integrand y * D.rCarried hL 𝔫 r s W y =
      D.rIntegrand hL 𝔫 r s (fun x ↦ t.integrand x * W x) y :=
  (hc.ae_integrable_mul_rWeight hρS hρ hS).mono fun _ ↦ D.integrand_mul_rCarried hpos W

end Construction

end DensityTerm.ComponentForm.ROperationData

end WilsonLoop

end CoreLean
