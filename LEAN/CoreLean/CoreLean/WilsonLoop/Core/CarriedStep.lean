module

public import CoreLean.WilsonLoop.Core.DensityStepConstruction

/-!
# The step of a density with a further factor on its terms — [WL] `prop:step-identity`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:step-identity`) carries
the observable through the construction as a further factor of the integrand of every term: the
numerator of `eq:numerator-integral` is `N_k = Σ χ_k(Ω_k) 𝐓_k[𝒲_k exp A_k]`, and
`prop:step-identity` (`eq:carried-step`) states that the step of the Core (`lem:step-term`) holds
with this factor under the integral, since "each [operation] is an identity when the integrand is
multiplied by a bounded Borel function of the integration variables", the identity of the step
asking only that the function be invariant under the gauge transformations of the step.

The step on a term reads its integrand with the test function divided out
(`CoreTerm.reducedIntegrand`), so the step of `W ϱ` is the step of the density `ϱ.mulIntegrand W`
with the step data of `ϱ` (`Density.StepData.mulIntegrand`), and `eq:step-term` for it is
`CoreTerm.StepTermHyp.complexIntegral_eq_sum` under the hypotheses which
`CoreTerm.StepTermHyp.mulIntegrand` derives from those of `ϱ` and from `W` bounded, Borel and
invariant.

## Main definitions

* `DensityTerm.ComponentForm.withIntegrand`: the component form of a term is one of the term with
  another integrand (the integrand enters neither the fields nor the measure).
* `DensityTerm.ComponentForm.mulIntegrand`: the same for the term with a further factor.
* `Density.mulIntegrand ϱ W`: the density whose terms are those of `ϱ` with their integrands
  multiplied by `W`.
* `Density.StepData.mulIntegrand`: the step data of `ϱ` as step data of `ϱ.mulIntegrand W`.

## Main statements

* `CoreTerm.StepTermHyp.mulIntegrand`: the hypotheses of `lem:step-term` hold for a term with a
  bounded Borel factor whose product with `Φ` is invariant on the fibres under the gauge
  transformations of the step.
* `CoreTerm.StepTermHyp.complexIntegral_mulIntegrand_eq_sum`: **[WL] `eq:carried-step`**, the step
  of a term with the factor `W` under the integral is the sum of the new terms of the term with
  the factor.
* `Density.StepData.Hyp.mulIntegrand`: the same for every term of a density.

## Implementation notes

* [WL] writes the factor of each new term as the conditional expectation `⟨F⟩` of the carried
  loop in the inner integral, `𝖨⟨F⟩`; here the new term of the term with the factor carries the
  inner integral with the factor, `𝖨⟨F⟩` itself, in the measurable form of `CoreTerm.stepTerm`.
  The quotient of the two new terms is `⟨F⟩` (`Density.stepFactor`, `Core/CarriedFactor.lean`).
* The invariance of the product of `Φ` and the factor is a hypothesis, as the invariance of `Φ`
  itself is (`DensityTerm.ComponentForm.IsStepGaugeInvariant`, ledger #888); [WL] proves it for the
  dressed loop in the proof of `prop:step-identity`, "We show that `𝒲_k(V_k^u) = 𝒲_k(V_k)`".

## References

* [WL] `prop:step-identity`, `eq:carried-loop`, `eq:carried-step`, `eq:numerator-integral`.
* Core, `lem:step-term`, `eq:step-term`, `thm:step-identity`.
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {n : ℕ}

/-! ### The component form of a term with another integrand -/

namespace DensityTerm.ComponentForm

variable [CompactSpace G.carrier] {t : CoreTerm C G n} (f : t.ComponentForm)

/-- **The component form of a term with another integrand** (Core, `def:density`(iv)): the fields of
the components, their measures, their densities and the splitting of `f`; the integrand enters
neither the fields of the term nor their measure, nor the densities of the components. -/
def withIntegrand {F : t.Field → ℂ} (hF : Measurable F) : (t.withIntegrand F hF).ComponentForm where
  Φ := f.Φ
  τ := f.τ
  weight := f.weight
  measurable_weight := f.measurable_weight
  weight_bounded := f.weight_bounded
  weight_congr := f.weight_congr
  split := f.split
  measurePreserving_split := f.measurePreserving_split
  rest := f.rest
  measurable_rest := f.measurable_rest
  toBlock_eq := f.toBlock_eq
  rest_congr := f.rest_congr

@[simp]
theorem fibrePoint_withIntegrand {F : t.Field → ℂ} (hF : Measurable F) (φ : f.Fields)
    (Vj : t.haarBonds → G.carrier) : (f.withIntegrand hF).fibrePoint φ Vj = f.fibrePoint φ Vj :=
  rfl

variable (W : t.Field → ℂ) (hW : Measurable W)

/-- **The component form of a term with a further factor in its integrand** (Core,
`def:density`(iv)): that of the term with the product as integrand (`withIntegrand`). -/
def mulIntegrand : (t.mulIntegrand W hW).ComponentForm :=
  f.withIntegrand (t.measurable_integrand.mul hW)

@[simp]
theorem fibrePoint_mulIntegrand (φ : f.Fields) (Vj : t.haarBonds → G.carrier) :
    (f.mulIntegrand W hW).fibrePoint φ Vj = f.fibrePoint φ Vj :=
  f.fibrePoint_withIntegrand _ φ Vj

@[simp]
theorem rest_mulIntegrand : (f.mulIntegrand W hW).rest = f.rest :=
  rfl

theorem componentMeasure_mulIntegrand :
    (f.mulIntegrand W hW).componentMeasure = f.componentMeasure :=
  rfl

variable {f} in
/-- The state of the term with the factor reads the fields of the components if that of the term
does: the state is the same. -/
theorem StateLocal.mulIntegrand (hf : f.StateLocal) : (f.mulIntegrand W hW).StateLocal :=
  ⟨hf.data_eq, hf.data_congr, hf.fluct_eq, hf.pending_eq⟩

/-- **The reduced integrand of the term with the factor on a fibre** is that of the term times
the factor at the fibre point (`CoreTerm.reducedIntegrand_mulIntegrand`). -/
theorem fibreReducedIntegrand_mulIntegrand [NeZero N] (c : DensityConstants C G) (φ : f.Fields)
    (V : GField G (C.cellNum n)) :
    (f.mulIntegrand W hW).fibreReducedIntegrand c φ V =
      f.fibreReducedIntegrand c φ V * W (f.fibrePoint φ (GField.restrict t.haarBonds V)) := by
  unfold fibreReducedIntegrand
  rw [smul_mul_assoc]
  exact congrArg _ (CoreTerm.reducedIntegrand_mulIntegrand W hW _)

end DensityTerm.ComponentForm

/-! ### `eq:carried-step` for a term -/

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable [CompactSpace G.carrier] [NeZero N] {t : CoreTerm C G n} {c : DensityConstants C G}
  {f : t.ComponentForm}
  {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}
  {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {t' : ℝ≥0∞}
  {W : t.Field → ℂ} (hW : Measurable W)

/-- **The hypotheses of `lem:step-term` for a term with a further factor** ([WL]
`prop:step-identity`: every operation of the step "is an identity when the integrand is multiplied
by a bounded Borel function of the integration variables"): if they hold for a term, they hold
for the term with its integrand multiplied by a bounded Borel `W`, with the same component form
and setting, provided the product of `Φ` and `W` is invariant on the fibres under the gauge
transformations of the step (for the dressed loop, [WL], the proof of `prop:step-identity`). -/
theorem StepTermHyp.mulIntegrand (h : t.StepTermHyp c f T t') (hWb : ∃ B, ∀ x, ‖W x‖ ≤ B)
    (hWu : (f.mulIntegrand W hW).IsStepGaugeInvariant c hk) :
    (t.mulIntegrand W hW).StepTermHyp c (f.mulIntegrand W hW) T t' := by
  obtain ⟨B, hB⟩ := hWb
  obtain ⟨M, hM⟩ := h.bounded
  exact
    { hasHistorySupport := h.hasHistorySupport.mulIntegrand W hW
      stateLocal := h.stateLocal.mulIntegrand W hW
      integrable := (h.integrable.bdd_mul hW.aestronglyMeasurable (ae_of_all _ hB)).congr
        (ae_of_all _ fun x ↦ mul_comm (W x) (t.integrand x))
      bounded := ⟨M * B, fun x ↦ by
        calc ‖(t.mulIntegrand W hW).reducedIntegrand c x‖ = ‖t.reducedIntegrand c x * W x‖ :=
              congrArg _ (reducedIntegrand_mulIntegrand W hW x)
          _ ≤ M * B := by
            rw [norm_mul]
            exact mul_le_mul (hM x) (hB x) (norm_nonneg _) ((norm_nonneg _).trans (hM x))⟩
      gaugeInvariant := hWu
      dataRegular := h.dataRegular
      boundaryChange := h.boundaryChange
      boundaryHull_subset := h.boundaryHull_subset
      ϑ_le := h.ϑ_le
      threshold_le := h.threshold_le }

/-- **[WL] `eq:carried-step`: the step of a term with the factor `W` under the integral is the
sum of the new terms of the term with the factor**: under the hypotheses of `lem:step-term` for
the term, for a bounded Borel `W` whose product with `Φ` is invariant on the fibres, and a
bounded Borel function `F` of the gauge fields of `T^{(n+1)}`,

`∫ F(M(V_n)) W d𝐓_n[χ_n(Ω_n) Φ] = Σ_{(Ω_{n+1}, 𝖱, Λ_{n+1})} ∫ F d T^{(n+1)}[W]`,

the new terms `T^{(n+1)}[W]` being those of the term with the factor, with the inner integral of
the factor (`StepTermHyp.complexIntegral_eq_sum` for `StepTermHyp.mulIntegrand`). -/
theorem StepTermHyp.complexIntegral_mulIntegrand_eq_sum (h : t.StepTermHyp c f T t')
    (hT : T.HasReferenceFamilies) (hWb : ∃ B, ∀ x, ‖W x‖ ≤ B)
    (hWu : (f.mulIntegrand W hW).IsStepGaugeInvariant c hk)
    {F : GField G (C.cellNum (n + 1)) → ℝ} (hF : Measurable F) (hFb : ∃ c, ∀ V', |F V'| ≤ c) :
    (t.mulIntegrand W hW).complexIntegral
        (fun V ↦ (F (stepAverage C.toScales c.hr n hk V) : ℂ)) =
      ∑ q : t.label.StepTermIndex hk,
        ((t.mulIntegrand W hW).newStepTerm c (f.mulIntegrand W hW) T hT q.region
          q.R t' q.newΛ).complexIntegral (fun V ↦ (F V : ℂ)) :=
  StepTermHyp.complexIntegral_eq_sum (t := t.mulIntegrand W hW) hT (h.mulIntegrand hW hWb hWu) hF
    hFb

end CoreTerm

/-! ### The new terms of a term with a factor, on the fields of the new terms of the term -/

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable [CompactSpace G.carrier] [NeZero N] (t : CoreTerm C G n) (c : DensityConstants C G)
  (f : t.ComponentForm) {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}
  (T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk) (hT : T.HasReferenceFamilies)
  (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx) (t' : ℝ≥0∞)
  (Λ : Finset (C.r (n + 1) hk).Idx) (W : t.Field → ℂ) (hW : Measurable W)

/-- **The integrand of the new term of the term with the factor `W`, on the fields of the new term
of the term** ([WL] `eq:carried-step`: the inner integral `𝖨⟨F⟩` with the carried factor): the
function under the operation of the new term at the fibre of `φ` with `Φ W` in place of `Φ`
(`stepTermIntegrand_mulIntegrand`), modified to `0` where it is not Borel as the integrand of
`newStepTerm` is.  The new terms of `t` and of `t.mulIntegrand W` have the same fields
(`stepTermField`), and the quotient of the two integrands is the factor which the step carries. -/
def newStepIntegrandMul (y : t.stepTermField c f T Ω R Λ) : ℂ :=
  open Classical in
  if Measurable (fun y : t.stepTermField c f T Ω R Λ ↦
      (T.componentFibre hT f (stepTermFibre y)).stepTermIntegrand Ω R t' Λ
        (fun V ↦ f.fibreReducedIntegrand c (stepTermFibre y) V *
          W (f.fibrePoint (stepTermFibre y) (GField.restrict t.haarBonds V)))
        (stepTermW y) (stepTermVout y) (stepTermAout y)) then
    (T.componentFibre hT f (stepTermFibre y)).stepTermIntegrand Ω R t' Λ
      (fun V ↦ f.fibreReducedIntegrand c (stepTermFibre y) V *
        W (f.fibrePoint (stepTermFibre y) (GField.restrict t.haarBonds V)))
      (stepTermW y) (stepTermVout y) (stepTermAout y)
  else 0

theorem measurable_newStepIntegrandMul :
    Measurable (t.newStepIntegrandMul c f T hT Ω R t' Λ W) := by
  unfold newStepIntegrandMul
  split_ifs with h
  · exact h
  · exact measurable_const

/-- **The integrand of the new term of the term with the factor is `newStepIntegrandMul`**: the
fibre of the reduced integrand of `t.mulIntegrand W` is that of `t` times `W`
(`fibreReducedIntegrand_mulIntegrand`). -/
theorem integrand_newStepTerm_mulIntegrand (y : t.stepTermField c f T Ω R Λ) :
    ((t.mulIntegrand W hW).newStepTerm c (f.mulIntegrand W hW) T hT Ω R t' Λ).integrand y =
      t.newStepIntegrandMul c f T hT Ω R t' Λ W y := by
  have e : (t.mulIntegrand W hW).stepTermIntegrand c (f.mulIntegrand W hW) T hT Ω R t' Λ =
      fun y : t.stepTermField c f T Ω R Λ ↦
        (T.componentFibre hT f (stepTermFibre y)).stepTermIntegrand Ω R t' Λ
          (fun V ↦ f.fibreReducedIntegrand c (stepTermFibre y) V *
            W (f.fibrePoint (stepTermFibre y) (GField.restrict t.haarBonds V)))
          (stepTermW y) (stepTermVout y) (stepTermAout y) := by
    funext y
    exact congrArg (fun Ψ ↦ (T.componentFibre hT f (stepTermFibre y)).stepTermIntegrand Ω R t' Λ Ψ
      (stepTermW y) (stepTermVout y) (stepTermAout y))
      (funext (f.fibreReducedIntegrand_mulIntegrand W hW c (stepTermFibre y)))
  refine (integrand_newStepTerm (t.mulIntegrand W hW) c (f.mulIntegrand W hW) T hT Ω R t' Λ
    y).trans ?_
  rw [newStepIntegrandMul, e]
  rfl

end CoreTerm

/-! ### A density with a factor on its terms -/

namespace Density

variable (ϱ : Density C G n) (W : ∀ i, (ϱ.term i).Field → ℂ) (hW : ∀ i, Measurable (W i))

/-- **The density with a further factor on its terms** ([WL] `eq:numerator-integral`, the terms
`χ_k(Ω_k) 𝐓_k[𝒲_k exp A_k]` of the numerator; Supplement `S-prop:ensemble-operation`, the terms
`𝖣_t τ_t`): the term `i` with its integrand multiplied by `W i`, with the couplings of `ϱ`. -/
def mulIntegrand : Density C G n where
  Index := ϱ.Index
  term i := (ϱ.term i).mulIntegrand (W i) (hW i)
  couplings := ϱ.couplings

@[simp]
theorem index_mulIntegrand : (ϱ.mulIntegrand W hW).Index = ϱ.Index :=
  rfl

@[simp]
theorem term_mulIntegrand (i : ϱ.Index) :
    (ϱ.mulIntegrand W hW).term i = (ϱ.term i).mulIntegrand (W i) (hW i) :=
  rfl

@[simp]
theorem couplings_mulIntegrand : (ϱ.mulIntegrand W hW).couplings = ϱ.couplings :=
  rfl

variable [CompactSpace G.carrier] [NeZero N] {c : DensityConstants C G} {hk : n < C.k}

variable {ϱ} in
/-- **The step data of a density as step data of the density with a factor**: the numbers, the
settings and the reference families of `σ`, with the component forms of `σ` for the terms with the
factor (`DensityTerm.ComponentForm.mulIntegrand`).  The step of `ϱ.mulIntegrand W` with these data
is the step of the numerator with the data of the density ([WL] `prop:step-identity`). -/
def StepData.mulIntegrand (σ : ϱ.StepData c hk) : (ϱ.mulIntegrand W hW).StepData c hk where
  O := σ.O
  Km := σ.Km
  one_le_Km := σ.one_le_Km
  componentForm i := (σ.componentForm i).mulIntegrand (W i) (hW i)
  setting i := σ.setting i
  hasReferenceFamilies i := σ.hasReferenceFamilies i

variable {ϱ W hW} (σ : ϱ.StepData c hk)

@[simp]
theorem StepData.threshold_mulIntegrand : (σ.mulIntegrand W hW).threshold = σ.threshold :=
  rfl

/-- The step data of the construction stay those of the construction for the density with a
factor: the settings and the couplings are the same, and the component forms are the given ones with
the factor. -/
theorem StepData.IsConstruction.mulIntegrand {δ : ℕ → ℝ} {form : ∀ i, (ϱ.term i).ComponentForm}
    (h : σ.IsConstruction δ form) :
    (σ.mulIntegrand W hW).IsConstruction δ fun i ↦ (form i).mulIntegrand (W i) (hW i) :=
  ⟨h.coupling_eq, h.support_eq, h.ε_eq, fun i ↦
    congrArg (fun f ↦ f.mulIntegrand (W i) (hW i)) (h.componentForm_eq i)⟩

/-- **The hypotheses of `lem:step-term` for every term of the density with a factor**
(`CoreTerm.StepTermHyp.mulIntegrand` at every term), for bounded factors whose products with `Φ`
are invariant on the fibres. -/
theorem StepData.Hyp.mulIntegrand (h : σ.Hyp) (hWb : ∀ i, ∃ B, ∀ x, ‖W i x‖ ≤ B)
    (hWu : ∀ i, ((σ.componentForm i).mulIntegrand (W i) (hW i)).IsStepGaugeInvariant c hk) :
    (σ.mulIntegrand W hW).Hyp := fun i ↦
  (h i).mulIntegrand (hW i) (hWb i) (hWu i)

/-- **The terms of the step of the density with a factor** are the new terms of its terms, with
the data of `ϱ`: the step of the numerator with the data of the density. -/
theorem term_step_mulIntegrand (i : ϱ.Index) (q : (ϱ.term i).label.StepTermIndex hk) :
    ((ϱ.mulIntegrand W hW).step (σ.mulIntegrand W hW)).term ⟨i, q⟩ =
      ((ϱ.term i).mulIntegrand (W i) (hW i)).newStepTerm c
        ((σ.componentForm i).mulIntegrand (W i) (hW i)) (σ.setting i) (σ.hasReferenceFamilies i)
        q.region q.R σ.threshold q.newΛ :=
  rfl

end Density

end WilsonLoop

end CoreLean
