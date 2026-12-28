module

public import CoreLean.WilsonLoop.Core.InitialDensity
public import CoreLean.WilsonLoop.Core.TermExponent
public import CoreLean.WilsonLoop.Core.TermResample

@[expose] public section

/-!
# The integrand of a term of a density as a function of the block field

The proof of the step of a term of a density of the order `n` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:step-term`, "The integrand as a function of
`V_n`") writes the measure `τ` of the term as the product `τ_{V_n} × ∏_X τ_X` of the Haar measure
of the block field `V_n` on the Haar bonds and of the measures of the components of `Z_n`
(`def:density`(iv), `DensityTerm.ComponentForm`), fixes the fields of the components, and
integrates first over `V_n`: at fixed fields of the components the function under the operation
is `χ_n(Ω_n) Φ(V_n)`, with `Φ = e^{𝒲(U_n) − E}` where `χ_n(Ω_n) ≠ 0` and the data has a history,
and `Φ = 0` elsewhere.  The step identity (`thm:step-identity`) is then applied to `Φ`.  This file
builds the objects of that paragraph and proves the Fubini identity.

## Main definitions

* `DensityTerm.ComponentForm.Fields`, `DensityTerm.ComponentForm.componentMeasure`: the fields of
  the components of `Z_n` and the product `∏_X τ_X` of their measures.
* `DensityTerm.ComponentForm.fibrePoint`: the field of the term at given fields of the components
  and a given field on the Haar bonds.
* `CoreTerm.expExponent`: the function `Φ` of the proof of `lem:step-term` on the fields of the
  term, `e^{𝒲(U_n) − E}` on the fields of the history set at which `χ_n(Ω_n)` does not vanish and
  `0` elsewhere.
* `DensityTerm.ComponentForm.fibreExpExponent`: `Φ` as a function of the block field `V_n`, the
  fields of the components being fixed.
* `DensityTerm.ComponentForm.StateLocal`: the state of the term off the Haar block (the data of
  the label below the layer `n` and the fluctuation fields and pending variables) is a function of
  the fields of the components, and the datum of the layer `n` is the block field.
* `DensityTerm.ComponentForm.fibreData`: the data of the label at given fields of the components.

## Main statements

* `CoreTerm.IsDensityTerm.integrand_eq_testFunction_smul_expExponent`: the integrand of a term is
  `χ_n(Ω_n) Φ`, at every field.
* `CoreTerm.IsDensityTerm.measurable_expExponent`, `measurable_fibreExpExponent`: `Φ` is Borel.
* `CoreTerm.IsDensityTerm.expExponent_ae_eq_indicator_hasHistory`: `Φ` is, up to a `τ`-null set,
  the Core's `Φ`, formed with the fields whose data have a history.
* `CoreTerm.IsDensityTerm.complexIntegral_eq_integral_fibre`: **the Fubini identity** of the
  proof of `lem:step-term`,
  `∫ F d𝐓_n[χ_n(Ω_n) e^{𝒲(U_n) − E}] = ∫ (∫ χ_n(Ω_n) Φ(V_n) F(V_n) dV_n) d∏_X τ_X`.
* `CoreTerm.IsDensityTerm.ae_ae_fibreExpExponent_eq`: at almost every value of the fields of the
  components, `Φ(V_n) = e^{𝒲(U_n) − E}` at almost every `V_n` at which `χ_n(Ω_n) ≠ 0`.
* `DensityTerm.ComponentForm.StateLocal.data_fibrePoint`: under `StateLocal`, the data at a fibre
  point are those of the fibre with the block field on the layer `n`: the form in which the step
  identity (`StepIdentitySetting`) reads the data of the label.
* `Density.stateLocal_initialTerm`: the term of `ϱ₀` satisfies `StateLocal`.

## Implementation notes

* **The history convention of `Φ`.**  `CoreTerm.expExponent` is formed with the Borel history set
  `CoreTerm.history` of the term, not with the set of the fields whose data have a history, which
  is analytic and not known to be Borel (ledger #499; the Core asserts it is Borel).  So `Φ` is
  Borel, as `thm:step-identity` asks, and the integrand is `χ_n(Ω_n) Φ` at **every** field, not
  only almost everywhere.  The two versions of `Φ` agree `τ`-almost everywhere
  (`expExponent_ae_eq_indicator_hasHistory`).  The step later reads `Φ` at the field `V_n(A)` of
  `eq:step-field`; there `Φ(V_n(A)) = e^{𝒲(U_n(A)) − E}` holds only almost everywhere
  (`ae_ae_fibreExpExponent_eq`), to be carried through the change of variables of the step.
  With the Core's convention the same point needs the history of the data at `V_n(A)`, which the
  Core does not argue (ledger, tentative).
* **Measurability of `Φ`.**  The exponent of a term is not known to be measurable (the families
  of terms are arbitrary functions off their domains).  `Φ` is measurable nonetheless, because it
  vanishes where `χ_n(Ω_n)` does and is the integrand divided by `χ_n(Ω_n)` elsewhere
  (`IsDensityTerm.expExponent_eq_ite`); the integrand is measurable.
* **`StateLocal` is an assumption** (ledger, `ours/assumed`): the Core takes it tacitly
  (`lem:step-term`: "the fluctuation fields of the label being fixed"; `def:density`(iv): the
  measure of a term is a product over the fields of the label).  It does not follow from
  `CoreTerm.IsDensityTerm`, which constrains the data only on the bonds with an end in `Ω_n` and
  the fluctuation fields and pending variables not at all; it is a candidate clause of
  `IsDensityTerm`.  It holds for the term of `ϱ₀` (`Density.stateLocal_initialTerm`).

## References

* Core, `lem:step-term` and its proof ("The integrand as a function of `V_n`", "The identity of
  the step"), `def:density`(iv), `def:history`, `thm:step-identity`.
-/

open MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ}

/-! ### The fields of a term over the fields of its components -/

namespace DensityTerm.ComponentForm

variable {t : DensityTerm C G n} (f : t.ComponentForm)

/-- The fields of the label in the components of `Z_n`, the second factor of the splitting of the
fields of a term (`def:density`(iv)). -/
abbrev Fields : Type := (X : t.label.largeComponents) → f.Φ X

/-- The product `∏_X τ_X` of the measures of the components of `Z_n` (`def:density`(iv)). -/
abbrev componentMeasure : Measure f.Fields :=
  Measure.pi fun X : t.label.largeComponents ↦ f.τ X

/-- **The field of a term at the fields `φ` of the components and the field `V_j` on the Haar
bonds** (Core, the proof of `lem:step-term`: "we fix such a value [of the other fields] and
integrate first over `V_n`"): the preimage of `(V_j, φ)` under the splitting. -/
def fibrePoint (φ : f.Fields) (Vj : t.haarBonds → G.carrier) : t.Field :=
  f.split.symm (Vj, φ)

variable {f}

/-- The splitting sends the fibre point of `φ` and `V_j` to `(V_j, φ)`. -/
@[simp]
theorem split_fibrePoint (φ : f.Fields) (Vj : t.haarBonds → G.carrier) :
    f.split (f.fibrePoint φ Vj) = (Vj, φ) :=
  f.split.apply_symm_apply _

/-- A field of the term is the fibre point of the two components of its splitting. -/
@[simp]
theorem fibrePoint_split (x : t.Field) : f.fibrePoint (f.split x).2 (f.split x).1 = x :=
  f.split.symm_apply_apply x

/-- At a fibre point the block field is `V_j` on the Haar bonds and the field `rest φ` of the
components elsewhere. -/
@[simp]
theorem toBlock_fibrePoint (φ : f.Fields) (Vj : t.haarBonds → G.carrier) :
    t.toBlock (f.fibrePoint φ Vj) = GField.glue t.haarBonds Vj (f.rest φ) := by
  rw [f.toBlock_eq, split_fibrePoint]

/-- A field of the term is the fibre point of its fields of the components and of its block field
on the Haar bonds. -/
theorem fibrePoint_restrict_toBlock (x : t.Field) :
    f.fibrePoint (f.split x).2 (GField.restrict t.haarBonds (t.toBlock x)) = x := by
  rw [f.restrict_toBlock, fibrePoint_split]

/-- The fibre point depends only on the restriction of the block field to the Haar bonds. -/
theorem fibrePoint_restrict_glue (φ : f.Fields) (Vj : t.haarBonds → G.carrier)
    (F : GField G (C.cellNum n)) :
    f.fibrePoint φ (GField.restrict t.haarBonds (GField.glue t.haarBonds Vj F)) =
      f.fibrePoint φ Vj := by
  rw [GField.restrict_glue]

variable (f)

/-- The fibre point is jointly measurable in the fields of the components and on the Haar
bonds. -/
@[fun_prop]
theorem measurable_fibrePoint : Measurable fun p : f.Fields × (t.haarBonds → G.carrier) ↦
    f.fibrePoint p.1 p.2 :=
  f.split.symm.measurable.comp (measurable_snd.prodMk measurable_fst)

/-- The fibre point is measurable in the field on the Haar bonds. -/
theorem measurable_fibrePoint_right (φ : f.Fields) : Measurable (f.fibrePoint φ) :=
  f.split.symm.measurable.comp (measurable_id.prodMk measurable_const)

/-- The density of the measure of a term is measurable on the split fields. -/
theorem measurable_splitWeight : Measurable fun p : (t.haarBonds → G.carrier) × f.Fields ↦
    f.totalWeight p.2 (GField.glue t.haarBonds p.1 (f.rest p.2)) :=
  have h : Measurable fun p : (t.haarBonds → G.carrier) × f.Fields ↦ GField.glue t.haarBonds p.1 (f.rest p.2) :=
    (GField.measurable_glue t.haarBonds).comp (g := fun q : (t.haarBonds → G.carrier) × GField G (C.cellNum n) ↦ GField.glue t.haarBonds q.1 q.2)
      (f := fun p : (t.haarBonds → G.carrier) × f.Fields ↦ (p.1, f.rest p.2)) (measurable_fst.prodMk (f.measurable_rest.comp measurable_snd))
  f.measurable_totalWeight.comp (f := fun p : (t.haarBonds → G.carrier) × f.Fields ↦ (p.2, GField.glue t.haarBonds p.1 (f.rest p.2)))
    (measurable_snd.prodMk h)

/-- The splitting carries the measure of the term to the product measure with the density `totalWeight`. -/
theorem measurePreserving_splitWeight : MeasurePreserving f.split t.measure
    (((Measure.pi fun _ ↦ haar G).prod f.componentMeasure).withDensity fun p ↦
      (f.totalWeight p.2 (GField.glue t.haarBonds p.1 (f.rest p.2)) : ℝ≥0∞)) :=
  f.measurePreserving_split

/-- **The integral over the fields of a term is the integral over the fields of the components of
the integral over the Haar bonds** (Fubini's theorem for the product `τ_{V_n} × ∏_X τ_X` of
`def:density`(iv), with the densities `w_X` of the components in the integrand), for an integrable function of the fields. -/
theorem integral_eq_integral_fibrePoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : t.Field → E} (hF : Integrable F t.measure) :
    ∫ x, F x ∂t.measure =
      ∫ φ, ∫ Vj, f.totalWeight φ (GField.glue t.haarBonds Vj (f.rest φ)) • F (f.fibrePoint φ Vj)
        ∂(Measure.pi fun _ ↦ haar G) ∂f.componentMeasure := by
  have hs := f.measurePreserving_splitWeight.symm
  have hm := f.measurable_splitWeight
  rw [← hs.integral_comp' (g := F), integral_withDensity_eq_integral_smul hm]
  refine integral_prod_symm (f := fun p ↦ f.totalWeight p.2 (GField.glue t.haarBonds p.1 (f.rest p.2)) • F (f.split.symm p)) ?_
  exact (integrable_withDensity_iff_integrable_smul hm).1 ((hs.integrable_comp_emb f.split.symm.measurableEmbedding).2 hF)

/-- **What holds at almost every field of a term holds at almost every point of almost every fibre at which the densities of the components do not
vanish.** -/
theorem ae_ae_fibrePoint {p : t.Field → Prop} (h : ∀ᵐ x ∂t.measure, p x) :
    ∀ᵐ φ ∂f.componentMeasure, ∀ᵐ Vj ∂(Measure.pi fun _ : t.haarBonds ↦ haar G),
      f.totalWeight φ (GField.glue t.haarBonds Vj (f.rest φ)) ≠ 0 → p (f.fibrePoint φ Vj) := by
  have h1 := (ae_withDensity_iff f.measurable_splitWeight.coe_nnreal_ennreal).1 (f.measurePreserving_splitWeight.symm.quasiMeasurePreserving.ae h)
  have h2 := (Measure.measurePreserving_swap (μ := f.componentMeasure)
    (ν := Measure.pi fun _ : t.haarBonds ↦ haar G)).quasiMeasurePreserving.ae h1
  exact (Measure.ae_ae_of_ae_prod h2).mono fun φ hφ ↦ hφ.mono fun Vj hVj h0 ↦ hVj (ENNReal.coe_ne_zero.2 h0)

end DensityTerm.ComponentForm

/-! ### The function `Φ` of a term -/

namespace CoreTerm

variable [NeZero N] {t : CoreTerm C G n} {c : DensityConstants C G} {D : DensityCouplings N C}

variable (t c D) in
/-- **The function `Φ` of the proof of `lem:step-term` on the fields of a term** (Core, "The
integrand as a function of `V_n`"): `e^{𝒲(U_n) − E}` (the exponential of `CoreTerm.exponent`) at
the fields of the history set of the term at which `χ_n(Ω_n)` does not vanish, and `0` elsewhere.
The Core forms it with the fields whose data have a history; the history set of the term is a
Borel set of such fields which contains almost every field at which `χ_n(Ω_n) ≠ 0`, so the two
agree almost everywhere (`IsDensityTerm.expExponent_ae_eq_indicator_hasHistory`), and this one is
Borel (`IsDensityTerm.measurable_expExponent`); see the module docstring. -/
def expExponent (x : t.Field) : ℂ :=
  (t.history ∩ {x | t.testFunction c x ≠ 0}).indicator (fun x ↦ Complex.exp (t.exponent c D x)) x

/-- On the fields of the history set at which `χ_n(Ω_n) ≠ 0`, `Φ = e^{𝒲(U_n) − E}`. -/
theorem expExponent_of_mem {x : t.Field} (hx : x ∈ t.history) (hχ : t.testFunction c x ≠ 0) :
    t.expExponent c D x = Complex.exp (t.exponent c D x) := by
  simp [expExponent, hx, hχ]

/-- Off the history set, `Φ = 0`. -/
theorem expExponent_of_notMem {x : t.Field} (hx : x ∉ t.history) : t.expExponent c D x = 0 := by
  simp [expExponent, hx]

/-- Where `χ_n(Ω_n)` vanishes, `Φ = 0`. -/
theorem expExponent_of_testFunction_eq_zero {x : t.Field} (hχ : t.testFunction c x = 0) :
    t.expExponent c D x = 0 := by
  simp [expExponent, hχ]

variable {S : DensitySpaces N C}

/-- **The integrand of a term is `χ_n(Ω_n) Φ`** at every field (Core, `eq:density` and the proof
of `lem:step-term`). -/
theorem IsDensityTerm.integrand_eq_testFunction_smul_expExponent (ht : t.IsDensityTerm c D S)
    (x : t.Field) : t.integrand x = t.testFunction c x • t.expExponent c D x := by
  by_cases hx : x ∈ t.history
  · by_cases hχ : t.testFunction c x = 0
    · rw [ht.integrand_eq_of_mem hx, hχ, coreIntegrand_zero_left, zero_smul]
    · rw [ht.integrand_eq_of_mem hx, expExponent_of_mem hx hχ, coreIntegrand, Complex.real_smul]
  · rw [ht.integrand_eq_zero_of_notMem hx, expExponent_of_notMem hx, smul_zero]

/-- `Φ` is `0` where `χ_n(Ω_n)` vanishes and the integrand divided by `χ_n(Ω_n)` elsewhere. -/
theorem IsDensityTerm.expExponent_eq_ite (ht : t.IsDensityTerm c D S) (x : t.Field) :
    t.expExponent c D x =
      if t.testFunction c x = 0 then 0 else t.integrand x / (t.testFunction c x : ℂ) := by
  split_ifs with hχ
  · exact expExponent_of_testFunction_eq_zero hχ
  · rw [ht.integrand_eq_testFunction_smul_expExponent, Complex.real_smul,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hχ)]

/-- **`Φ` is Borel** (Core, the proof of `lem:step-term`, "The identity of the step"): the exponent
of a term need not be measurable, but `Φ` vanishes where `χ_n(Ω_n)` does and is the measurable
integrand divided by `χ_n(Ω_n)` elsewhere. -/
@[fun_prop]
theorem IsDensityTerm.measurable_expExponent (ht : t.IsDensityTerm c D S) :
    Measurable (t.expExponent c D) := by
  have hχ := t.measurable_testFunction c
  simp_rw [funext ht.expExponent_eq_ite]
  exact Measurable.ite (measurableSet_eq_fun hχ measurable_const) measurable_const
    (t.measurable_integrand.div (Complex.measurable_ofReal.comp hχ))

/-- At almost every field at which `χ_n(Ω_n)` does not vanish, `Φ = e^{𝒲(U_n) − E}`
(`IsDensityTerm.ae_history`). -/
theorem IsDensityTerm.ae_expExponent_eq (ht : t.IsDensityTerm c D S) :
    ∀ᵐ x ∂t.measure, t.testFunction c x ≠ 0 →
      t.expExponent c D x = Complex.exp (t.exponent c D x) := by
  filter_upwards [ht.ae_history] with x hx hχ
  exact expExponent_of_mem (hx hχ) hχ

/-- **`Φ` is the Core's `Φ` up to a `τ`-null set** (Core, the proof of `lem:step-term`: "`Φ :=
e^{𝒲(U_n) − E}` where `χ_n(Ω_n) ≠ 0` and the data has a history, and `Φ := 0` elsewhere").  It
runs parallel to `IsDensityTerm.integrand_ae_eq`, the same statement for the integrand
`χ_n(Ω_n) Φ`. -/
theorem IsDensityTerm.expExponent_ae_eq_indicator_hasHistory (ht : t.IsDensityTerm c D S) :
    t.expExponent c D =ᵐ[t.measure]
      ({x | t.formation.HasHistory c.historyTests (t.data x)} ∩
          {x | t.testFunction c x ≠ 0}).indicator fun x ↦ Complex.exp (t.exponent c D x) := by
  filter_upwards [ht.ae_history] with x hx
  by_cases hχ : t.testFunction c x = 0
  · simp [expExponent_of_testFunction_eq_zero hχ, hχ]
  · have hm := hx hχ
    simp [expExponent_of_mem hm hχ, hχ, ht.hasHistory_of_mem x hm]

end CoreTerm

/-! ### `Φ` as a function of the block field -/

namespace DensityTerm.ComponentForm

variable [NeZero N] {t : CoreTerm C G n} (f : t.ComponentForm) (c : DensityConstants C G)
  (D : DensityCouplings N C)

/-- The factor `Φ` of a term (`CoreTerm.expExponent`) at the field of the term with the fields `φ` of the components and the block field `V` on the Haar
bonds, without the densities of the components. -/
def fibreTermExp (φ : f.Fields) (V : GField G (C.cellNum n)) : ℂ :=
  t.expExponent c D (f.fibrePoint φ (GField.restrict t.haarBonds V))

/-- **The function `Φ` of the proof of `lem:step-term` as a function of `V_n`** (Core, "The
integrand as a function of `V_n`"), at fixed fields `φ` of the components of `Z_n`: the densities `∏_X w_X` of the measures of the components times `Φ`
(`CoreTerm.expExponent`) at the field of the term with the fields `φ` and the block field `V` on
the Haar bonds ("Take their densities relative to the fixed Haar and Lebesgue measures into `Φ` as well").  It reads `V` on the Haar bonds only; at the fields `V` which are `rest φ` off the
Haar bonds, the fields of the fibre, it is `Φ` at the field of the term with the block field `V`
(`fibreExpExponent_glue`). -/
def fibreExpExponent (φ : f.Fields) (V : GField G (C.cellNum n)) : ℂ :=
  f.totalWeight φ (GField.glue t.haarBonds (GField.restrict t.haarBonds V) (f.rest φ)) •
    f.fibreTermExp c D φ V

variable {f c D}

/-- On the field `V_j ∪ F`, `Φ` of the fibre of `φ` is `Φ` at the fibre point of `φ` and `V_j`,
whatever `F`. -/
@[simp]
theorem fibreExpExponent_glue (φ : f.Fields) (Vj : t.haarBonds → G.carrier)
    (F : GField G (C.cellNum n)) :
    f.fibreExpExponent c D φ (GField.glue t.haarBonds Vj F) =
      f.totalWeight φ (GField.glue t.haarBonds Vj (f.rest φ)) • t.expExponent c D (f.fibrePoint φ Vj) := by
  rw [fibreExpExponent, fibreTermExp, fibrePoint_restrict_glue, GField.restrict_glue]

/-- `Φ` of a fibre is bounded if `Φ` is. -/
theorem exists_norm_fibreExpExponent_le (hb : ∃ M, ∀ x, ‖t.expExponent c D x‖ ≤ M) (φ : f.Fields) :
    ∃ M, ∀ V, ‖f.fibreExpExponent c D φ V‖ ≤ M := by
  obtain ⟨M, hM⟩ := hb
  obtain ⟨B, hB⟩ := f.exists_totalWeight_le φ
  refine ⟨B * M, fun V ↦ ?_⟩
  rw [fibreExpExponent, NNReal.smul_def, norm_smul, NNReal.norm_eq]
  exact mul_le_mul (hB _) (hM _) (norm_nonneg _) B.2

end DensityTerm.ComponentForm

/-! ### The Fubini identity -/

namespace CoreTerm

open DensityTerm.ComponentForm

variable [NeZero N] {t : CoreTerm C G n} {c : DensityConstants C G} {D : DensityCouplings N C}
  {S : DensitySpaces N C}

/-- **`Φ` is jointly Borel in the fields of the components and the block field.** -/
theorem IsDensityTerm.measurable_fibreExpExponent
    (ht : t.IsDensityTerm c D S) (f : t.ComponentForm) :
    Measurable fun p : f.Fields × GField G (C.cellNum n) ↦ f.fibreExpExponent c D p.1 p.2 :=
  have h : Measurable fun p : f.Fields × GField G (C.cellNum n) ↦ GField.restrict t.haarBonds p.2 := (GField.measurable_restrict _).comp measurable_snd
  have h1 : Measurable fun p : f.Fields × GField G (C.cellNum n) ↦
      f.totalWeight p.1 (GField.glue t.haarBonds (GField.restrict t.haarBonds p.2) (f.rest p.1)) :=
    f.measurable_splitWeight.comp (f := fun p : f.Fields × GField G (C.cellNum n) ↦ (GField.restrict t.haarBonds p.2, p.1)) (h.prodMk measurable_fst)
  have h2 : Measurable fun p : f.Fields × GField G (C.cellNum n) ↦ f.fibrePoint p.1 (GField.restrict t.haarBonds p.2) :=
    f.measurable_fibrePoint.comp (f := fun p : f.Fields × GField G (C.cellNum n) ↦ (p.1, GField.restrict t.haarBonds p.2)) (measurable_fst.prodMk h)
  have h3 : Measurable fun p : f.Fields × GField G (C.cellNum n) ↦ f.fibreTermExp c D p.1 p.2 :=
    ht.measurable_expExponent.comp h2
  h1.smul h3

/-- **`Φ` is a Borel function of `V_n`** at fixed fields of the components (Core, the proof of
`lem:step-term`, "The identity of the step": `Φ` is Borel). -/
theorem IsDensityTerm.measurable_fibreExpExponent_right
    (ht : t.IsDensityTerm c D S) (f : t.ComponentForm) (φ : f.Fields) :
    Measurable (f.fibreExpExponent c D φ) :=
  (ht.measurable_fibreExpExponent f).comp (f := fun V : GField G (C.cellNum n) ↦ (φ, V)) measurable_prodMk_left

/-- The factor `Φ` of a term on a fibre, without the densities of the components, is a Borel function of `V_n`. -/
theorem IsDensityTerm.measurable_fibreTermExp
    (ht : t.IsDensityTerm c D S) (f : t.ComponentForm) (φ : f.Fields) : Measurable (f.fibreTermExp c D φ) :=
  ht.measurable_expExponent.comp ((f.measurable_fibrePoint_right φ).comp (GField.measurable_restrict _))

/-- **The integrand of a term on a fibre times the densities of the components is `χ_n(Ω_n) Φ(V_n)`** (Core, the proof of
`lem:step-term`: "this function is `χ_n(Ω_n) Φ(V_n)`"), at every field of the fibre. -/
theorem IsDensityTerm.integrand_fibrePoint
    (ht : t.IsDensityTerm c D S) (f : t.ComponentForm) (φ : f.Fields)
    (Vj : t.haarBonds → G.carrier) :
    f.totalWeight φ (GField.glue t.haarBonds Vj (f.rest φ)) • t.integrand (f.fibrePoint φ Vj) =
      c.historyTests.labelTest t.label (GField.glue t.haarBonds Vj (f.rest φ)) •
        f.fibreExpExponent c D φ (GField.glue t.haarBonds Vj (f.rest φ)) := by
  rw [ht.integrand_eq_testFunction_smul_expExponent, fibreExpExponent_glue, CoreTerm.testFunction,
    toBlock_fibrePoint, smul_comm]

/-- **The integral against the complex measure of a term, at fixed fields of the components
first** (Core, the proof of `lem:step-term`, "The integrand as a function of `V_n`"): for a
function `F` of the block field for which `F(V_n)` is integrable against the integrand of the term,

`∫ F d𝐓_n[χ_n(Ω_n) e^{𝒲(U_n) − E}] = ∫ (∫ χ_n(Ω_n) Φ(V_n) F(V_n) dV_n) d∏_X τ_X`,

the left side `ExpansionTerm.complexIntegral`, the inner integral over the Haar bonds against the
product of the Haar measures, at the block field `V_n = V_j ∪ rest φ`, and `Φ` the function
`fibreExpExponent` of the fields `φ` of the components.  The integrability holds for a bounded
Borel `F` when the integrand is integrable (`ExpansionTerm.integrable_smul_comp_toBlock`).  With
`F = f ∘ M` the inner integral is the left side of `eq:step-identity` at the fixed field
`rest φ` (`integral_labelTest_eq_sum_regionChangeTerm`). -/
theorem IsDensityTerm.complexIntegral_eq_integral_fibre (ht : t.IsDensityTerm c D S)
    (f : t.ComponentForm) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : GField G (C.cellNum n) → E}
    (hF : Integrable (fun x ↦ t.integrand x • F (t.toBlock x)) t.measure) :
    t.complexIntegral F =
      ∫ φ, ∫ Vj : t.haarBonds → G.carrier,
        (c.historyTests.labelTest t.label (GField.glue t.haarBonds Vj (f.rest φ)) •
            f.fibreExpExponent c D φ (GField.glue t.haarBonds Vj (f.rest φ))) •
          F (GField.glue t.haarBonds Vj (f.rest φ))
        ∂(Measure.pi fun _ ↦ haar G) ∂f.componentMeasure := by
  rw [ExpansionTerm.complexIntegral, f.integral_eq_integral_fibrePoint hF]
  simp_rw [← smul_assoc, ht.integrand_fibrePoint f, toBlock_fibrePoint]

/-- **At almost every value of the fields of the components, `Φ(V_n) = ∏_X w_X e^{𝒲(U_n) − E}` at almost
every `V_n` at which `χ_n(Ω_n) ≠ 0`** (Core, the proof of `lem:step-term`: "`Φ := e^{𝒲(U_n) − E}`
where `χ_n(Ω_n) ≠ 0` and the data has a history"; `def:density`(iv), last sentence: almost every
field at which `χ_n(Ω_n)` does not vanish has a history): `IsDensityTerm.ae_expExponent_eq` on the
fibres.  The integrand on the fibres is `χ_n(Ω_n) Φ(V_n)` at every field
(`IsDensityTerm.integrand_fibrePoint`). -/
theorem IsDensityTerm.ae_ae_fibreExpExponent_eq (ht : t.IsDensityTerm c D S)
    (f : t.ComponentForm) :
    ∀ᵐ φ : f.Fields ∂f.componentMeasure, ∀ᵐ Vj ∂(Measure.pi fun _ : t.haarBonds ↦ haar G),
      c.historyTests.labelTest t.label (GField.glue t.haarBonds Vj (f.rest φ)) ≠ 0 →
        f.fibreExpExponent c D φ (GField.glue t.haarBonds Vj (f.rest φ)) =
          f.totalWeight φ (GField.glue t.haarBonds Vj (f.rest φ)) • Complex.exp (t.exponent c D (f.fibrePoint φ Vj)) := by
  refine (f.ae_ae_fibrePoint ht.ae_expExponent_eq).mono fun φ hφ ↦ hφ.mono fun Vj hVj hχ ↦ ?_
  rw [fibreExpExponent_glue]
  rcases eq_or_ne (f.totalWeight φ (GField.glue t.haarBonds Vj (f.rest φ))) 0 with h0 | h0
  · rw [h0, zero_smul, zero_smul]
  · rw [hVj h0 (by rwa [CoreTerm.testFunction, toBlock_fibrePoint])]

end CoreTerm

/-! ### The state of a term off the Haar block -/

namespace DensityTerm.ComponentForm

variable {t : CoreTerm C G n} (f : t.ComponentForm)

/-- **The state of a term off the Haar block reads the fields of the components only** (Core,
`lem:step-term`: "the fluctuation fields of the label being fixed"; `def:density`(iv): the
measure of a term is the product of the Haar measure of `V_n` on the Haar bonds and of measures on
the other fields of the label): at two fields of the term with the same fields of the components,

* the data of the label agree on every layer but `n`, and the datum of the layer `n` is the block
  field (so the data on the layers below `n`, which carry the history, are fixed, and `V_n` is the
  field `V_j ∪ rest φ` of the step identity);
* the fluctuation fields and the pending variables agree;

and at two fields with the same fields of one component `Y` of `Z_n` the data below the layer `n` agree at the bonds in `Y` with no end in the next
domain, which contain the bonds of the layers in `Y` (Core, `def:density`(iv), `def:step-operation`: `𝟏_reg` is a product over the components).

The background and the boundary fields are not constrained: they are functions of the data
(`IsDensityTerm.background_isMinimal`, `IsDensityTerm.boundaryField_eq`), read by the step at
other configurations (`CoreTerm.exponentAt`).

The Core states the two facts which make the clauses on the fluctuation fields and the pending
variables natural: "the fluctuation fields of the label lie on bonds in `Ω_j \ Λ_j ⊂ Z_n`" (the
proof of `lem:step-term`, "The identity of the step"), and "the pending variables are among the
fields which the first factor [of `τ_X`] integrates" (the remark after `def:density`).

This is **an assumption** (ledger, `ours/assumed`): the Core takes it tacitly; it does not follow
from `CoreTerm.IsDensityTerm`, which constrains the data only on the bonds with an end in `Ω_n`
(`IsDensityTerm.data_eq_toBlock`) and does not constrain the fluctuation fields and the pending
variables as functions of the fields.  It is a candidate clause of `IsDensityTerm`.  It holds for
the term of `ϱ₀` (`Density.stateLocal_initialTerm`). -/
structure StateLocal : Prop where
  /-- On a fibre, the data of the label agree off the layer `n`, which is the block field. -/
  data_eq : ∀ x y, (f.split x).2 = (f.split y).2 →
    t.data x = Function.update (t.data y) n (t.toBlock x)
  /-- Below the layer `n`, the data at the bonds in a component of `Z_n` with no end in the next domain read the fields of the component only. -/
  data_congr : ∀ (Y : t.label.largeComponents) x y, (f.split x).2 Y = (f.split y).2 Y → ∀ j (hj : j < n), ∀ b : Fin 4 × Site (C.cellNum j),
    (C.cells j (hj.le.trans t.label.ord_le)).centre b.2 ∈ (C.pi n t.label.ord_le).unionSites Y.1 \ t.label.Ω (j + 1) →
      (C.cells j (hj.le.trans t.label.ord_le)).centre (b.2 + unit _ b.1) ∈ (C.pi n t.label.ord_le).unionSites Y.1 \ t.label.Ω (j + 1) →
        t.data x j b.1 b.2 = t.data y j b.1 b.2
  /-- On a fibre, the fluctuation fields agree. -/
  fluct_eq : ∀ x y, (f.split x).2 = (f.split y).2 → t.fluct x = t.fluct y
  /-- On a fibre, the pending variables agree. -/
  pending_eq : ∀ x y, (f.split x).2 = (f.split y).2 → t.pending x = t.pending y

/-- **The data of the label at the fields `φ` of the components** off the layer `n`: the data at
the fibre point of `φ` and the trivial field on the Haar bonds.  Under `StateLocal` the data at
every fibre point of `φ` are these with the block field on the layer `n`
(`StateLocal.data_fibrePoint`). -/
def fibreData (φ : f.Fields) : Data G C.toScales :=
  t.data (f.fibrePoint φ 1)

/-- The data of the fibres are a measurable function of the fields of the components. -/
theorem measurable_fibreData : Measurable f.fibreData :=
  t.measurable_data.comp (f.measurable_fibrePoint.comp (measurable_id.prodMk measurable_const))

namespace StateLocal

variable {f}

/-- The datum of the layer `n` is the block field. -/
theorem data_self (h : f.StateLocal) (x : t.Field) : t.data x n = t.toBlock x := by
  rw [h.data_eq x x rfl, Function.update_self]

/-- **The data at a fibre point** are the data of the fibre with the block field `V_j ∪ rest φ`
on the layer `n`: the data `Function.update V n V_n` with which the step identity
(`StepIdentitySetting`) reads the label, at `V = fibreData φ` and `F = rest φ`. -/
theorem data_fibrePoint (h : f.StateLocal) (φ : f.Fields) (Vj : t.haarBonds → G.carrier) :
    t.data (f.fibrePoint φ Vj) =
      Function.update (f.fibreData φ) n (GField.glue t.haarBonds Vj (f.rest φ)) := by
  rw [h.data_eq _ (f.fibrePoint φ 1) (by simp), toBlock_fibrePoint, fibreData]

/-- **The data at the fibre point of a field of the fibre**: for a field `V` which is `rest φ` off
the Haar bonds, the data at the fibre point of `φ` and of `V` on the Haar bonds are the data of the
fibre with `V` on the layer `n`. -/
theorem data_fibrePoint_restrict (h : f.StateLocal) (φ : f.Fields) {V : GField G (C.cellNum n)}
    (hV : V ∈ GField.extensions t.haarBonds (f.rest φ)) :
    t.data (f.fibrePoint φ (GField.restrict t.haarBonds V)) =
      Function.update (f.fibreData φ) n V := by
  rw [h.data_fibrePoint, GField.glue_restrict_of_mem_extensions hV]

/-- The fluctuation fields are the same at the points of a fibre. -/
theorem fluct_fibrePoint (h : f.StateLocal) (φ : f.Fields) (Vj Vj' : t.haarBonds → G.carrier) :
    t.fluct (f.fibrePoint φ Vj) = t.fluct (f.fibrePoint φ Vj') :=
  h.fluct_eq _ _ (by simp)

/-- The pending variables are the same at the points of a fibre. -/
theorem pending_fibrePoint (h : f.StateLocal) (φ : f.Fields) (Vj Vj' : t.haarBonds → G.carrier) :
    t.pending (f.fibrePoint φ Vj) = t.pending (f.fibrePoint φ Vj') :=
  h.pending_eq _ _ (by simp)

/-- **The exponent `𝒲(U) − E` at a configuration does not depend on the point of the fibre**
(Core, `lem:step-term`: `𝒲` is formed "the fluctuation fields of the label being fixed"): it reads
the fluctuation fields and the pending variables of the field only. -/
theorem exponentAt_congr [NeZero N] (h : f.StateLocal) (c : DensityConstants C G)
    (D : DensityCouplings N C) {x y : t.Field} (hxy : (f.split x).2 = (f.split y).2)
    (U : GField G C.size) : t.exponentAt c D x U = t.exponentAt c D y U := by
  rw [CoreTerm.exponentAt, CoreTerm.exponentAt, h.fluct_eq x y hxy, h.pending_eq x y hxy]

/-- The exponent `𝒲(U) − E` at a configuration is the same at the points of a fibre. -/
theorem exponentAt_fibrePoint [NeZero N] (h : f.StateLocal) (c : DensityConstants C G)
    (D : DensityCouplings N C) (φ : f.Fields) (Vj Vj' : t.haarBonds → G.carrier)
    (U : GField G C.size) :
    t.exponentAt c D (f.fibrePoint φ Vj) U = t.exponentAt c D (f.fibrePoint φ Vj') U :=
  h.exponentAt_congr c D (by simp) U

end StateLocal

end DensityTerm.ComponentForm

/-! ### The term of `ϱ₀` -/

namespace Density

/-- **The term of `ϱ₀` reads its state off the Haar block from the fields of its components**:
its data are `V₀` on the layer `0` and trivial elsewhere, and it has no fluctuation fields and no
pending variables; so `DensityTerm.ComponentForm.StateLocal` is satisfiable. -/
theorem stateLocal_initialTerm (g₀ : ℝ) :
    (DensityTerm.ComponentForm.ofOrdZero (initialTerm (C := C) (G := G) g₀).toDensityTerm
      (MeasurableEquiv.refl _) (MeasurePreserving.id _) fun _ ↦ rfl).StateLocal where
  data_eq x y _ := by
    funext j
    rcases eq_or_ne j 0 with rfl | hj
    · rw [Function.update_self]
      exact Data.ofZero_zero x
    · rw [Function.update_of_ne hj]
      exact (Data.ofZero_of_ne_zero x hj).trans (Data.ofZero_of_ne_zero y hj).symm
  data_congr _ _ _ _ j hj := absurd hj (Nat.not_lt_zero j)
  fluct_eq _ _ _ := rfl
  pending_eq _ _ _ := rfl

end Density

end WilsonLoop

end CoreLean
