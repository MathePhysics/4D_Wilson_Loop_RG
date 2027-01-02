module

public import CoreLean.WilsonLoop.Core.StepChangeMeasurability
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.BorelLeftInverse
public import CoreLean.WilsonLoop.Proof.StepPreimageWeight

/-!
# The outer variable of a step as a function of the block field — Core `lem:step-term`

The change of variables of a step writes the fluctuation as `A = A^in + Ψ_{n+1}(A'^out)`, and the
new term keeps the outer variable `A'^out` among its fields (Core `def:step-operation`). Since
`Ψ_{n+1}` is injective on `𝒜'` (Core `prop:boundary-change`(ii)) and `V_n` determines
`V^{out}_n`, `W` and `A` on the domain of the coordinates (Core `thm:fluctuation-coordinates`), the
outer variable is a function of `V_n` there. This file shows that it is a Borel function, and reads
one region of the step backwards for tests of `(V^{out}_n, W, A'^out)`.

## Main definitions

* `HistoryTests.StepIdentitySetting.ReadsStepOuter`: a map of the fields `V_n` returns the outer
  variable of the field `eq:step-field`.

## Main statements

* `HistoryTests.BoundaryChangeStep.exists_measurable_outerVariable`: at one step, `A'^out` is a
  Borel function of `A^in + Ψ_{n+1}(A'^out)`.
* `HistoryTests.BoundaryChangeStep.exists_measurable_outerVariable_withData`: one Borel function of
  the data, the field of the step and the fluctuation does this at all data.
* `HistoryTests.StepIdentitySetting.exists_measurable_stepOuterAt_withData`: `A'^out` is a Borel
  function of the data, the fixed field and `V_n`; `exists_measurable_stepOuterAt` at fixed data.
* `integral_stepTermIntegrand_eq_integral_stepPreimageWeight_outer`, in the same namespace: the
  change of variables of one region read backwards, with a test of `(V^{out}_n, W, A'^out)`.

## Implementation notes

* `ReadsStepOuter` asks the fluctuation `A^in + Ψ_{n+1}(A'^out)` to lie in the domain
  `g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n` and the plaquette tests of `Ω^{∼2}_{n+1}` not to vanish at the
  reference field. Off the domain a field `V_n` does not determine its coordinates, as `A^in` may
  be any function; where the plaquette tests vanish, `prop:boundary-change` is not available.
  Nothing is lost: the function under the integral over `A^in` vanishes off the domain, and the
  integrand of the new term vanishes where the plaquette tests do.
* The fields of the components of a term carry a measurable space only, so the statement with data
  takes any measurable space of parameters. The Lusin–Souslin theorem is applied on the standard
  Borel space of the data, the field of the step and the outer variable.

## References

* Core, `def:step-operation`, `prop:boundary-change`(ii), `thm:fluctuation-coordinates`,
  `lem:step-term` ("The change of variables"), `thm:step-identity`.
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The outer variable as a function of the fluctuation -/

section BoundaryChangeStep

variable {H : HistoryTests C G} {eM₁ R₂ : ℕ} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
  {σ : ℓ.StepChoice hk}

namespace HistoryTests.BoundaryChangeStep

/-- The values of a function on `𝖻^*(Ω_{n+1})` at the outer bonds `𝖡^out` (Core
`def:step-operation`). -/
def restrictOuter {hG : G.LieInput} (Λ : Finset (C.r (n + 1) hk).Idx)
    (A : ℓ.stepUnitBonds σ → LieSpace hG) : σ.outerBonds Λ → LieSpace hG :=
  fun u ↦ A (bondInclusion (σ.outerBonds_subset_stepUnitBonds Λ) u)

omit [CompactSpace G.carrier] in
@[fun_prop]
theorem measurable_restrictOuter {hG : G.LieInput} (Λ : Finset (C.r (n + 1) hk).Idx) :
    Measurable (restrictOuter (G := G) (σ := σ) (hG := hG) Λ) :=
  measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _

omit [CompactSpace G.carrier] in
/-- At the outer bonds `A^in + A^out` is `A^out`. -/
@[simp]
theorem restrictOuter_innerOuterFluct {hG : G.LieInput} {Λ : Finset (C.r (n + 1) hk).Idx}
    (Ain : σ.innerBonds Λ → LieSpace hG) (Aout : σ.outerBonds Λ → LieSpace hG) :
    restrictOuter Λ (σ.innerOuterFluct hG Λ Ain Aout) = Aout :=
  funext fun u ↦ Scales.innerOuterFluct_apply_of_mem_out Ain Aout u.2

end HistoryTests.BoundaryChangeStep

/-- **`A'^out ↦ Ψ_{n+1}(A'^out)` is injective on `𝒜'_out`** (Core `prop:boundary-change`(ii)), for
a union `Λ` in the start of the cascade. -/
theorem BoundaryChangeConstants.Holds.injOn_outerField {B : BoundaryChangeConstants}
    {O : OldTestsConstants} (h : B.Holds O H eM₁ R₂) {S : H.BoundaryChangeStep eM₁ R₂ σ}
    (hS : S.Hyp B O) {Λ : Finset (C.r (n + 1) hk).Idx}
    (hΛ : Λ ⊆ C.cascadeStart hk σ.region σ.R) :
    Set.InjOn (S.outerField Λ) (S.outerPreDomain Λ) := by
  intro A₁ h₁ A₂ h₂ he
  have he' := (h.isDiffeomorphOn S hS).injOn h₁ h₂ (by
    rw [S.change_extendFluct_outer hΛ, S.change_extendFluct_outer hΛ, he])
  have hu := congrArg (HistoryTests.BoundaryChangeStep.restrictOuter Λ) he'
  rwa [← Label.StepChoice.innerOuterFluct_zero_left, ← Label.StepChoice.innerOuterFluct_zero_left,
    HistoryTests.BoundaryChangeStep.restrictOuter_innerOuterFluct,
    HistoryTests.BoundaryChangeStep.restrictOuter_innerOuterFluct] at hu

namespace HistoryTests.BoundaryChangeStep

variable (S : H.BoundaryChangeStep eM₁ R₂ σ) (Λ : Finset (C.r (n + 1) hk).Idx)

/-- **A test of the outer variable moves under the integral over the inner variable** (Core
`lem:step-term`, "The change of variables"), for a map `a` which returns the outer variable at the
fluctuations `A^in + Ψ_{n+1}(A'^out)` where the function does not vanish. -/
theorem smul_regionInnerIntegral_eq_of_outer (t : ℝ≥0∞)
    (f : (ℓ.stepUnitBonds σ → LieSpace S.P.hG) → ℂ)
    (a : (ℓ.stepUnitBonds σ → LieSpace S.P.hG) → σ.outerBonds Λ → LieSpace S.P.hG)
    (g : (σ.outerBonds Λ → LieSpace S.P.hG) → ℂ) (Aout : σ.outerBonds Λ → LieSpace S.P.hG)
    (ha : ∀ Ain, f (σ.innerOuterFluct S.P.hG Λ Ain (S.outerField Λ Aout)) ≠ 0 →
      a (σ.innerOuterFluct S.P.hG Λ Ain (S.outerField Λ Aout)) = Aout) :
    g Aout * S.regionInnerIntegral Λ t f Aout =
      S.regionInnerIntegral Λ t (fun A ↦ g (a A) * f A) Aout := by
  rw [regionInnerIntegral, regionInnerIntegral, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun Ain ↦ ?_)
  dsimp only
  by_cases hf : f (σ.innerOuterFluct S.P.hG Λ Ain (S.outerField Λ Aout)) = 0
  · simp only [hf, mul_zero, smul_zero]
  · rw [ha Ain hf, mul_smul_comm]

/-- The outer field `Ψ_{n+1}(A'^out)` of a step is a Borel function of the outer variable (Core
`def:step-operation`). -/
theorem measurable_outerField : Measurable (S.outerField Λ) :=
  (measurable_restrictOuter Λ).comp
    (((Scales.measurable_stepBoundaryChange _ _ _ _).comp (measurable_const.prodMk
      (LinearMap.continuous_of_finiteDimensional
        (extendFluct S.P.hG (σ.outerBonds_subset_stepUnitBonds Λ))).measurable)) :)

variable {Λ}

/-- **The outer variable is a Borel function of the fluctuation** (Core
`prop:boundary-change`(ii)): on `𝒜'_out` one Borel map recovers `A'^out` from
`A^in + Ψ_{n+1}(A'^out)`, for a union `Λ` in the start of the cascade and every inner variable. -/
theorem exists_measurable_outerVariable {B : BoundaryChangeConstants} {O : OldTestsConstants}
    (h : B.Holds O H eM₁ R₂) (hS : S.Hyp B O) (hΛ : Λ ⊆ C.cascadeStart hk σ.region σ.R) :
    ∃ a : (ℓ.stepUnitBonds σ → LieSpace S.P.hG) → σ.outerBonds Λ → LieSpace S.P.hG,
      Measurable a ∧ ∀ Aout ∈ S.outerPreDomain Λ, ∀ Ain,
        a (σ.innerOuterFluct S.P.hG Λ Ain (S.outerField Λ Aout)) = Aout := by
  have hD : IsOpen (S.outerPreDomain Λ) :=
    (h.isDiffeomorphOn S hS).isOpen.preimage (LinearMap.continuous_of_finiteDimensional _)
  obtain ⟨r, hr, hrl⟩ := hD.measurableSet.exists_measurable_leftInvOn (S.measurable_outerField Λ)
    (h.injOn_outerField hS hΛ)
  refine ⟨fun A ↦ r (restrictOuter Λ A), hr.comp (measurable_restrictOuter Λ),
    fun Aout hA Ain ↦ ?_⟩
  dsimp only
  rw [restrictOuter_innerOuterFluct]
  exact hrl hA

section WithData

variable [NeZero N] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ}

omit [NeZero N] in
/-- The data and the fields at which the hypotheses of `prop:boundary-change` (Core) hold form a
Borel set, for a step whose numbers are fixed. -/
theorem measurableSet_hyp_withData (S : H.BoundaryChangeStep eM₁ R₂ σ)
    (B : BoundaryChangeConstants) (O : OldTestsConstants) :
    MeasurableSet {y : Data G C.toScales × GField G (C.cellNum n) |
      (S.withData y.1 y.2).Hyp B O} := by
  rcases Set.eq_empty_or_nonempty {y : Data G C.toScales × GField G (C.cellNum n) |
    (S.withData y.1 y.2).Hyp B O} with h₀ | ⟨y₀, h₀⟩
  · rw [h₀]
    exact .empty
  have hM := measurable_stepAverage (G := G) C.toScales H.cubeTest.hr n hk
  have h₁ : MeasurableSet {y : Data G C.toScales × GField G (C.cellNum n) |
      IsRegularData H.cubeTest.hr (ℓ.step σ S.hLR).toDomainSeq S.W.sites
        (Data.afterStep H.cubeTest.hr n hk y.1 y.2) (H.newDataConstant S.ε)} :=
    measurableSet_isRegularData _ _ _ (fun i ↦ (measurable_pi_apply i).comp
      (Measurable.data_withStep measurable_fst measurable_snd (hM.comp measurable_snd))) _
  have h₂ : MeasurableSet {y : Data G C.toScales × GField G (C.cellNum n) |
      H.plaquetteTestProduct n hk (ℓ.stepTestRegion σ.region) y.2 ≠ 0} :=
    ((H.cubeTest.measurable_testProduct (n + 1) hk _ _).comp (hM.comp measurable_snd))
      (measurableSet_singleton 0).compl
  refine (congrArg MeasurableSet (Set.ext fun y ↦ ?_)).mp (h₁.inter h₂)
  exact ⟨fun hy ↦ { h₀ with
    isRegularData := hy.1
    plaquetteTestProduct_ne_zero := hy.2 },
    fun hy ↦ ⟨hy.isRegularData, hy.plaquetteTestProduct_ne_zero⟩⟩

/-- **The outer variable is a Borel function of the data, the field of the step and the
fluctuation** (Core `prop:boundary-change`(ii)): one Borel map recovers `A'^out` from
`A^in + Ψ_{n+1}(A'^out)` at all data and fields at which the hypotheses of the proposition hold. -/
theorem exists_measurable_outerVariable_withData (hM : H.MinimiserSetting K hr hG eMc)
    (S : H.BoundaryChangeStep K.eM₁ K.R₂ σ) {B : BoundaryChangeConstants} {O : OldTestsConstants}
    (h : B.Holds O H K.eM₁ K.R₂) (hΛ : Λ ⊆ C.cascadeStart hk σ.region σ.R) :
    ∃ a : (Data G C.toScales × GField G (C.cellNum n)) ×
        (ℓ.stepUnitBonds σ → LieSpace S.P.hG) → σ.outerBonds Λ → LieSpace S.P.hG,
      Measurable a ∧ ∀ V Vn, (S.withData V Vn).Hyp B O →
        ∀ Aout ∈ (S.withData V Vn).outerPreDomain Λ, ∀ Ain,
          a ((V, Vn), σ.innerOuterFluct S.P.hG Λ Ain ((S.withData V Vn).outerField Λ Aout)) =
            Aout := by
  let Y := Data G C.toScales × GField G (C.cellNum n)
  have hV : Measurable fun p : Y × (σ.outerBonds Λ → LieSpace S.P.hG) ↦ p.1.1 :=
    measurable_fst.comp measurable_fst
  have hVn : Measurable fun p : Y × (σ.outerBonds Λ → LieSpace S.P.hG) ↦ p.1.2 :=
    measurable_snd.comp measurable_fst
  have hD := ((S.measurableSet_hyp_withData B O).preimage
    (measurable_fst (β := σ.outerBonds Λ → LieSpace S.P.hG))).inter
      (S.measurableSet_outerPreDomain_comp hM hV hVn measurable_snd)
  have hO : Measurable (β := σ.outerBonds Λ → LieSpace S.P.hG)
      fun p : Y × (σ.outerBonds Λ → LieSpace S.P.hG) ↦
        (S.withData p.1.1 p.1.2).outerField Λ p.2 :=
    S.measurable_outerField_comp hM hV hVn measurable_snd
  have hf := (measurable_fst (α := Y) (β := σ.outerBonds Λ → LieSpace S.P.hG)).prodMk hO
  have : StandardBorelSpace Y := StandardBorelSpace.prod
  have : StandardBorelSpace (Y × (σ.outerBonds Λ → LieSpace S.P.hG)) := StandardBorelSpace.prod
  obtain ⟨q, hq, hql⟩ := hD.exists_measurable_leftInvOn hf fun p₁ h₁ p₂ h₂ he ↦ by
    obtain ⟨y, A₁⟩ := p₁
    obtain ⟨y', A₂⟩ := p₂
    obtain ⟨rfl, he⟩ := Prod.mk.injEq .. ▸ he
    exact Prod.ext rfl (h.injOn_outerField h₁.1 hΛ h₁.2 h₂.2 he)
  refine ⟨fun p ↦ (q (p.1, restrictOuter Λ p.2)).2, measurable_snd.comp (hq.comp
    (measurable_fst.prodMk ((measurable_restrictOuter Λ).comp measurable_snd))),
    fun V Vn hS Aout hA Ain ↦ ?_⟩
  dsimp only
  rw [restrictOuter_innerOuterFluct]
  exact congrArg Prod.snd (hql (x := ((V, Vn), Aout)) ⟨hS, hA⟩)

end WithData

end HistoryTests.BoundaryChangeStep

end BoundaryChangeStep

/-! ### The outer variable as a function of the block field -/

namespace HistoryTests.StepIdentitySetting

variable {H : HistoryTests C G} [NeZero N] {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc n : ℕ}
  {ℓ : Label C n} {hk : n < C.k} (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)
  (Ω : ℓ.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx) (Λ : Finset (C.r (n + 1) hk).Idx)

/-- **A map of the fields `V_n` which returns the outer variable** of `(Ω_{n+1}, 𝖱, Λ)` (Core
`lem:step-term`, "The change of variables"): its value at the field `eq:step-field` of `V^{out}_n`,
`W` and `A = A^in + Ψ_{n+1}(A'^out)` is `A'^out`, for `W ∈ 𝒲` at which the plaquette tests of
`Ω^{∼2}_{n+1}` do not vanish at the reference field, `A'^out ∈ 𝒜'_out` and
`g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n`. The other fields do not contribute to the new term, and nothing is
asked there. -/
def ReadsStepOuter (a : GField G (C.cellNum n) →
    (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace H.cubeTest.hG) : Prop :=
  ∀ (Vout : ℓ.stepOutBonds Ω → G.carrier)
    (w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier), w ∈ T.regularSet Ω Vout →
    H.plaquetteTestProduct n hk (ℓ.stepTestRegion Ω) (T.fibreField Ω w (T.outField Ω Vout)) ≠ 0 →
    ∀ Aout ∈ (T.fibreStep (.ofCascade Ω R Λ) w Vout).outerPreDomain Λ, ∀ Ain,
      (Label.StepChoice.ofCascade Ω R Λ).innerOuterFluct H.cubeTest.hG Λ Ain
          ((T.fibreStep (.ofCascade Ω R Λ) w Vout).outerField Λ Aout) ∈
        fluctDomain H.cubeTest.hG T.g (H.stepRadius O n) →
      a (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g
        ((Label.StepChoice.ofCascade Ω R Λ).innerOuterFluct H.cubeTest.hG Λ Ain
          ((T.fibreStep (.ofCascade Ω R Λ) w Vout).outerField Λ Aout))
        w (T.outField Ω Vout)) = Aout

variable {R Λ} in
/-- **The outer variable read through the coordinates of `V_n`** (Core `lem:step-term`, "The change
of variables"): let `a` return the outer variable of a fluctuation at every step of
`prop:boundary-change` with the data of the setting, `V'` give the reference field at the
coordinates of `V_n` and `A` its fluctuation, on the image of the coordinates. Then
`V_n ↦ a(V'(V_n), A(V_n))` returns the outer variable of `V_n`. -/
theorem readsStepOuter_of_eqOn_stepImage {B : BoundaryChangeConstants}
    (hN : H.BoundaryChangeNumbers B O n T.ε) (hΛn : T.ContainsBoundaryHull Ω)
    {a : GField G (C.cellNum n) → (ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG) →
      (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace H.cubeTest.hG}
    (ha : ∀ Vn, (T.toBoundaryChangeStep (.ofCascade Ω R Λ) Vn).Hyp B O →
      ∀ Aout ∈ (T.toBoundaryChangeStep (.ofCascade Ω R Λ) Vn).outerPreDomain Λ, ∀ Ain,
        a Vn ((Label.StepChoice.ofCascade Ω R Λ).innerOuterFluct H.cubeTest.hG Λ Ain
          ((T.toBoundaryChangeStep (.ofCascade Ω R Λ) Vn).outerField Λ Aout)) = Aout)
    {V' : GField G (C.cellNum n) → GField G (C.cellNum n)}
    (hV' : ∀ Vn ∈ T.stepImage Ω, V' Vn = T.fibreField Ω (T.stepCoarseAt Ω Vn)
      (T.outField Ω (GField.restrict _ Vn)))
    {A : GField G (C.cellNum n) → ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG}
    (hA : ∀ Vn ∈ T.stepImage Ω, A Vn = T.stepFluctAt Ω Vn) :
    T.ReadsStepOuter Ω R Λ fun Vn ↦ a (V' Vn) (A Vn) := by
  intro Vout w hw hP Aout hAout Ain hdom
  obtain ⟨h₁, h₂, h₃⟩ := coordinates_stepField hw hdom
  have hI := stepField_mem_stepImage hw hdom
  dsimp only
  rw [hV' _ hI, hA _ hI, h₁, h₂, h₃]
  exact ha _ (T.hyp_toBoundaryChangeStep (.ofCascade Ω R Λ)
    (T.boundaryChangeParams hN _ hΛn) hw hP) Aout hAout Ain

section Measurable

variable {α : Type*} [MeasurableSpace α] {V : α → Data G C.toScales}
  {F Vn : α → GField G (C.cellNum n)}
  (hT : ∀ a (Ω : ℓ.newRegions hk) (Vout : ℓ.stepOutBonds Ω → G.carrier),
    H.IsStepReferenceFamily ℓ T.hLR Ω (T.W Ω).sites (V a) T.ε
      (GField.glue (ℓ.stepOutBonds Ω) Vout (F a)))
  (hV : Measurable V) (hF : Measurable F)
include hV hF

/-- On the image of the coordinates, the reference field at the coordinates of `V_n` agrees with a
Borel function of the data, the fixed field and `V_n` (implicit in Core `lem:step-term`). -/
theorem exists_measurable_fibreField_withData (hVn : Measurable Vn) :
    ∃ V' : α → GField G (C.cellNum n), Measurable V' ∧
      ∀ a, Vn a ∈ (T.withData (V a) (F a) (hT a)).stepImage Ω →
        V' a = (T.withData (V a) (F a) (hT a)).fibreField Ω (T.stepCoarseAt Ω (Vn a))
          (GField.glue (ℓ.stepOutBonds Ω) (GField.restrict (ℓ.stepOutBonds Ω) (Vn a)) (F a)) := by
  obtain ⟨hw, hVo⟩ := T.measurable_stepCoarseAt_outField Ω hF hVn
  have hD := T.measurableSet_mem_stepImage_withData Ω hT hV hF hVn
  set D := {a | Vn a ∈ (T.withData (V a) (F a) (hT a)).stepImage Ω}
  have hval : Measurable fun a : D ↦ a.1 := measurable_subtype_coe
  have hS : Measurable fun a : D ↦ H.stepField ℓ T.hLR Ω (T.W Ω).sites (V a) T.g 0
      (T.stepCoarseAt Ω (Vn a)) (GField.glue (ℓ.stepOutBonds Ω)
        (GField.restrict (ℓ.stepOutBonds Ω) (Vn a)) (F a)) :=
    H.measurable_stepField_comp T.minimiserSetting (T.W Ω) (fun a ↦ hT _ Ω _)
      (fun a ↦ a.2.1) (hV.comp hval) (hw.comp hval) (hVo.comp hval) measurable_const
      T.hyp.mul_stepRadius_le T.hyp.g_pos.le (H.stepRadius_nonneg O n) le_rfl
      fun _ ↦ zero_mem_fluctDomain (H.stepRadius_nonneg O n)
  obtain ⟨V', hV', he⟩ := (MeasurableEmbedding.subtype_coe hD).exists_measurable_extend hS
    fun _ ↦ inferInstance
  exact ⟨V', hV', fun a ha ↦ congrFun he ⟨a, ha⟩⟩

/-- **The outer variable of a new term is a Borel function of the data, the fixed field and `V_n`**
(Core `prop:boundary-change`(ii), `thm:fluctuation-coordinates`): for a Borel family of data and
fixed fields, one Borel map returns it at every member of the family, for a union `Λ` in the start
of the cascade. -/
theorem exists_measurable_stepOuterAt_withData {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hN : H.BoundaryChangeNumbers B O n T.ε)
    (hΛn : T.ContainsBoundaryHull Ω) {R : Finset (C.s (n + 1) hk).Idx}
    (hR : R ⊆ ℓ.regionInnerCubes Ω) (Λ : Finset (C.r (n + 1) hk).Idx) :
    ∃ a : α × GField G (C.cellNum n) →
        (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace H.cubeTest.hG,
      Measurable a ∧ (Λ ⊆ C.cascadeStart hk Ω R → ∀ x,
        (T.withData (V x) (F x) (hT x)).ReadsStepOuter Ω R Λ fun Vn ↦ a (x, Vn)) := by
  by_cases hΛ : Λ ⊆ C.cascadeStart hk Ω R
  swap
  · exact ⟨fun _ ↦ 0, measurable_const, fun h ↦ absurd h hΛ⟩
  have hV₁ : Measurable fun p : α × GField G (C.cellNum n) ↦ V p.1 := hV.comp measurable_fst
  have hF₁ : Measurable fun p : α × GField G (C.cellNum n) ↦ F p.1 := hF.comp measurable_fst
  obtain ⟨A, hA, hAe⟩ := T.exists_measurable_stepFluctAt_withData Ω (fun p ↦ hT p.1) hV₁ hF₁
    measurable_snd
  obtain ⟨V', hV', hVe⟩ := T.exists_measurable_fibreField_withData Ω (fun p ↦ hT p.1) hV₁ hF₁
    measurable_snd
  have hΛ' : Λ ⊆ C.cascadeStart hk (Label.StepChoice.ofCascade (ℓ := ℓ) Ω R Λ).region
      (Label.StepChoice.ofCascade (ℓ := ℓ) Ω R Λ).R := by
    rw [Label.StepChoice.ofCascade_R_of_subset hR]
    exact hΛ
  obtain ⟨a, ha, hae⟩ :=
    (T.toBoundaryChangeStep (.ofCascade Ω R Λ) 1).exists_measurable_outerVariable_withData
      T.minimiserSetting (T.boundaryChangeHolds hB) hΛ'
  refine ⟨fun p ↦ a ((V p.1, V' p), A p), ha.comp ((hV₁.prodMk hV').prodMk hA),
    fun _ x ↦ (T.withData (V x) (F x) (hT x)).readsStepOuter_of_eqOn_stepImage Ω hN hΛn
      (a := fun V' A ↦ a ((V x, V'), A)) (fun Vn ↦ hae (V x) Vn)
      (fun Vn hI ↦ hVe (x, Vn) hI) fun Vn hI ↦ (hAe (x, Vn) hI).symm⟩

end Measurable

/-- **The outer variable of a new term is a Borel function of `V_n`** (Core
`prop:boundary-change`(ii), `thm:fluctuation-coordinates`), at the data of the setting and for a
union `Λ` in the start of the cascade (`exists_measurable_stepOuterAt_withData`). -/
theorem exists_measurable_stepOuterAt {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hN : H.BoundaryChangeNumbers B O n T.ε)
    (hΛn : T.ContainsBoundaryHull Ω) {R : Finset (C.s (n + 1) hk).Idx}
    (hR : R ⊆ ℓ.regionInnerCubes Ω) (Λ : Finset (C.r (n + 1) hk).Idx) :
    ∃ a : GField G (C.cellNum n) →
        (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace H.cubeTest.hG,
      Measurable a ∧ (Λ ⊆ C.cascadeStart hk Ω R → T.ReadsStepOuter Ω R Λ a) := by
  obtain ⟨a, ha, h⟩ := T.exists_measurable_stepOuterAt_withData Ω (α := Unit) (V := fun _ ↦ T.V)
    (F := fun _ ↦ T.F) (fun _ ↦ T.isStepReferenceFamily) measurable_const measurable_const hB hN
    hΛn hR Λ
  exact ⟨fun Vn ↦ a ((), Vn), ha.comp (measurable_const.prodMk measurable_id), fun hΛ ↦ h hΛ ()⟩

/-! ### One region of the step read backwards -/

variable {Ω R Λ}

/-- **A test of `(V^{out}_n, W, A'^out)` is a factor of the function of the old term** (Core
`lem:step-term`, "The change of variables"): at every field of the new term, the test times the
integrand of the new term is the integrand for `Φ` times the test at the coordinates of `V_n`. -/
theorem mul_stepTermIntegrand_eq_of_readsStepOuter {t' : ℝ≥0∞} (Φ : GField G (C.cellNum n) → ℂ)
    {a : GField G (C.cellNum n) →
      (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace H.cubeTest.hG}
    (ha : Λ ⊆ C.cascadeStart hk Ω R → T.ReadsStepOuter Ω R Λ a)
    (g : ((ℓ.stepOutBonds Ω → G.carrier) × ((ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier)) ×
      ((Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace H.cubeTest.hG) → ℂ)
    (Vout : ℓ.stepOutBonds Ω → G.carrier) (w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier)
    (Aout : (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace H.cubeTest.hG) :
    g ((Vout, w), Aout) * T.stepTermIntegrand Ω R t' Λ Φ w Vout Aout =
      T.stepTermIntegrand Ω R t' Λ
        (fun Vn ↦ g ((GField.restrict _ Vn, T.stepCoarseAt Ω Vn), a Vn) * Φ Vn) w Vout Aout := by
  by_cases hΛ : Λ ⊆ C.cascadeStart hk Ω R
  swap
  · have hΛ' := CubeSystem.notMem_cascadeRegions_of_not_subset hΛ
    rw [stepTermIntegrand_eq_zero_of_notMem_cascadeRegions hΛ',
      stepTermIntegrand_eq_zero_of_notMem_cascadeRegions hΛ', mul_zero]
  by_cases hw : w ∈ T.regularSet Ω Vout
  swap
  · rw [stepTermIntegrand_of_notMem_regularSet hw, stepTermIntegrand_of_notMem_regularSet hw,
      mul_zero]
  by_cases hP : H.plaquetteTestProduct n hk (ℓ.stepTestRegion Ω)
      (T.fibreField Ω w (T.outField Ω Vout)) = 0
  · rw [stepTermIntegrand_eq_zero_of_plaquetteTestProduct_eq_zero hP,
      stepTermIntegrand_eq_zero_of_plaquetteTestProduct_eq_zero hP, mul_zero]
  by_cases hA : Aout ∈ (T.fibreStep (.ofCascade Ω R Λ) w Vout).outerPreDomain Λ
  swap
  · rw [stepTermIntegrand_of_notMem_outerPreDomain hA,
      stepTermIntegrand_of_notMem_outerPreDomain hA, mul_zero]
  rw [stepTermIntegrand_of_mem hw hA, stepTermIntegrand_of_mem hw hA, mul_smul_comm]
  congr 1
  refine ((T.fibreStep (.ofCascade Ω R Λ) w Vout).smul_regionInnerIntegral_eq_of_outer Λ (H.ϑ n) _
    (fun A ↦ a (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)))
    (fun A ↦ g ((Vout, w), A)) Aout fun Ain hne ↦
      ha hΛ Vout w hw hP Aout hA Ain (Set.mem_of_indicator_ne_zero hne)).trans ?_
  congr 1
  funext A
  by_cases hd : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)
  · obtain ⟨h₁, h₂, -⟩ := coordinates_stepField hw hd
    rw [Set.indicator_of_mem hd, Set.indicator_of_mem hd]
    simp only [fluctFactor, stepFluctFactor, h₁, h₂, mul_smul_comm]
  · rw [Set.indicator_of_notMem hd, Set.indicator_of_notMem hd, mul_zero]

variable (Ω)

/-- **One region of the step read backwards, with a test of the new outer variable** (Core
`lem:step-term`, "The change of variables"; Supplement `prop:ensemble-operation`(ii)): the
generalisation of `integral_stepTermIntegrand_eq_integral_stepPreimageWeight` to a bounded Borel
test of `(V^{out}_n, W, A'^out)`, for a Borel map `a` which returns `A'^out` at the field
`eq:step-field` if `Λ` lies in the start of the cascade. Such a map exists
(`exists_measurable_stepOuterAt`). -/
theorem integral_stepTermIntegrand_eq_integral_stepPreimageWeight_outer
    {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hN : H.BoundaryChangeNumbers B O n T.ε)
    (hΛn : T.ContainsBoundaryHull Ω) {R : Finset (C.s (n + 1) hk).Idx}
    (hR : R ⊆ ℓ.regionInnerCubes Ω) {t' : ℝ≥0∞} (ht' : t' ≤ H.ϑ n)
    (Λ : Finset (C.r (n + 1) hk).Idx) (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n))
    {Φ : GField G (C.cellNum n) → ℂ} (hΦ : Measurable Φ) (hΦb : ∃ b, ∀ V, ‖Φ V‖ ≤ b)
    {a : GField G (C.cellNum n) →
      (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace H.cubeTest.hG}
    (ham : Measurable a) (ha : Λ ⊆ C.cascadeStart hk Ω R → T.ReadsStepOuter Ω R Λ a)
    {g : ((ℓ.stepOutBonds Ω → G.carrier) × ((ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier)) ×
      ((Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace H.cubeTest.hG) → ℂ}
    (hg : Measurable g) (hgb : ∃ b, ∀ p, ‖g p‖ ≤ b) :
    ∫ Vout, ∫ w, ∫ Aout, g ((Vout, w), Aout) * T.stepTermIntegrand Ω R t' Λ Φ w Vout Aout
        ∂volume ∂(Measure.pi fun _ ↦ haar G) ∂(Measure.pi fun _ ↦ haar G) =
      ∫ Vj : ℓ.haarBonds → G.carrier,
        (T.stepPreimageWeight Ω R t' Λ (GField.glue ℓ.haarBonds Vj T.F) : ℂ) *
          g ((GField.restrict _ (GField.glue ℓ.haarBonds Vj T.F),
            T.stepCoarseAt Ω (GField.glue ℓ.haarBonds Vj T.F)),
            a (GField.glue ℓ.haarBonds Vj T.F)) *
          ((H.labelTest ℓ (GField.glue ℓ.haarBonds Vj T.F) : ℂ) *
            Φ (GField.glue ℓ.haarBonds Vj T.F)) ∂(Measure.pi fun _ ↦ haar G) := by
  obtain ⟨bg, hbg⟩ := hgb
  obtain ⟨bΦ, hbΦ⟩ := hΦb
  have hgm : Measurable fun Vn : GField G (C.cellNum n) ↦
      g ((GField.restrict _ Vn, T.stepCoarseAt Ω Vn), a Vn) :=
    hg.comp (((GField.measurable_restrict _).prodMk
      (T.measurable_stepCoarseAt Ω measurable_id)).prodMk ham)
  have h := T.integral_stepTermIntegrand_eq_integral_stepPreimageWeight Ω hB hN hΛn hR ht' Λ hϑ
    (hgm.mul hΦ) ⟨bg * bΦ, fun Vn ↦ (norm_mul_le _ _).trans
      (mul_le_mul (hbg _) (hbΦ _) (norm_nonneg _) ((norm_nonneg _).trans (hbg ((1, 1), 0))))⟩
    (g := fun _ ↦ 1) measurable_const ⟨1, fun _ ↦ norm_one.le⟩
  simp only [T.mul_stepTermIntegrand_eq_of_readsStepOuter Φ ha g]
  simp only [one_mul, mul_one] at h
  refine h.trans (integral_congr_ae (ae_of_all _ fun Vj ↦ ?_))
  simp only [Pi.mul_apply]
  ring

end HistoryTests.StepIdentitySetting

end WilsonLoop

end CoreLean
