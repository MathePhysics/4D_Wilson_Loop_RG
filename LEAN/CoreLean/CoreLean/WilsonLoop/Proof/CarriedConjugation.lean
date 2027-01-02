module

public import CoreLean.WilsonLoop.Proof.HistoryDensity

/-!
# Conjugation of the factor carried by a history

## Main statements

* `Density.stepOptFactor_conj` and `Density.rCoreMeanFactorOn_conj` treat the step and
  the operation separately.
* `RunData.nextFactor_conj` combines them and `ParameterConstants.TubeSetting.carriedLoop_conj`
  iterates the identity along a history.

## Implementation notes

The step uses a measurability test on the entire new integrand. Conjugation preserves this
test in both directions. All weights are real and the Bochner integral commutes with
conjugation even when it is defined to be zero.

## References

* Supplement `prop:flat-values` (reality), [WL] `eq:carried-step`, `lem:flat-values`.
-/

public section

open MeasureTheory
open scoped ComplexConjugate ENNReal

namespace CoreLean.WilsonLoop

/-- The integrand of a positive term is real (Supplement `prop:flat-values`). -/
theorem ExpansionTerm.IsPositive.conj_integrand {X : Type*} [MeasurableSpace X]
    {t : ExpansionTerm X} (ht : t.IsPositive) (x : t.Field) :
    conj (t.integrand x) = t.integrand x := by
  exact Complex.conj_eq_iff_im.2 (Complex.nonneg_iff.1 (ht x)).2.symm

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
  {n : ℕ}

section Step

open GaugeGroup HistoryTests

variable {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}

/-- Conjugation passes through the real weights and inner integral of one fibre
(Supplement `prop:flat-values`, reality). -/
theorem HistoryTests.StepIdentitySetting.conj_stepTermIntegrand {H : HistoryTests C G}
    {ℓ : Label C n} (T : H.StepIdentitySetting O K hr hG eMc ℓ hk) (Ω : ℓ.newRegions hk)
    (R : Finset (C.s (n + 1) hk).Idx) (t' : ℝ≥0∞) (Λ : Finset (C.r (n + 1) hk).Idx)
    (Φ : GField G (C.cellNum n) → ℂ) (w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier)
    (Vout : ℓ.stepOutBonds Ω → G.carrier)
    (Aout : (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace H.cubeTest.hG) :
    conj (T.stepTermIntegrand Ω R t' Λ Φ w Vout Aout) =
      T.stepTermIntegrand Ω R t' Λ (fun V ↦ conj (Φ V)) w Vout Aout := by
  simp only [stepTermIntegrand]
  split
  · rw [RCLike.conj_smul, BoundaryChangeStep.regionInnerIntegral,
      BoundaryChangeStep.regionInnerIntegral, ← integral_conj]
    congr 1
    refine integral_congr_ae (.of_forall fun A ↦ ?_)
    simp only [RCLike.conj_smul, Set.indicator, fluctFactor, stepFluctFactor]
    split <;> simp only [RCLike.conj_smul, map_zero]
  · exact map_zero _

/-- For a positive term, conjugating a factor conjugates the new integrand, including the
zero branch of its measurability test (Supplement `prop:flat-values`, [WL] `eq:carried-step`). -/
theorem CoreTerm.newStepIntegrandMul_conj {t : CoreTerm C G n} (ht : t.IsPositive)
    (c : DensityConstants C G) (f : t.ComponentForm)
    (T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk) (hT : T.HasReferenceFamilies)
    (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx) (t' : ℝ≥0∞)
    (Λ : Finset (C.r (n + 1) hk).Idx) (W : t.Field → ℂ) (y : t.stepTermField c f T Ω R Λ) :
    t.newStepIntegrandMul c f T hT Ω R t' Λ (fun z ↦ conj (W z)) y =
      conj (t.newStepIntegrandMul c f T hT Ω R t' Λ W y) := by
  classical
  have guard (F : t.stepTermField c f T Ω R Λ → ℂ) :
      conj (if Measurable F then F y else 0) =
        if Measurable (fun z ↦ conj (F z)) then conj (F y) else 0 := by
    have e : Measurable (fun z ↦ conj (F z)) ↔ Measurable F :=
      Complex.conjCLE.toHomeomorph.measurableEmbedding.measurable_comp_iff
    rw [e, apply_ite (conj : ℂ → ℂ), map_zero]
  have hr (φ : f.Fields) (V : GField G (C.cellNum n)) :
      conj (f.fibreReducedIntegrand c φ V) = f.fibreReducedIntegrand c φ V :=
    Complex.conj_eq_iff_im.2
      (Complex.nonneg_iff.1 (f.fibreReducedIntegrand_nonneg ht φ V)).2.symm
  simp only [newStepIntegrandMul, guard, StepIdentitySetting.conj_stepTermIntegrand, map_mul, hr]

end Step

variable {ϱ : Density C G n}

/-- The step carries the conjugate factor to the conjugate quotient for a positive density
(Supplement `prop:flat-values`, [WL] `eq:carried-step`). -/
theorem Density.stepOptFactor_conj {c : DensityConstants C G} {hk : n < C.k}
    (hϱ : ϱ.toDensityExpansion.IsPositive) (W : ∀ i, (ϱ.term i).Field → ℂ)
    (o : Option (ϱ.StepData c hk)) (p : (ϱ.stepOpt o).Index)
    (y : ((ϱ.stepOpt o).term p).Field) :
    stepOptFactor (fun i z ↦ conj (W i z)) o p y = conj (stepOptFactor W o p y) := by
  cases o with
  | none => exact p.elim
  | some σ =>
    simp only [stepOptFactor_some, stepFactor, ExpansionTerm.divIntegrand, map_div₀]
    exact congrArg₂ (· / ·) (CoreTerm.newStepIntegrandMul_conj (hϱ p.1) ..)
      ((isPositive_step σ hϱ p).conj_integrand y).symm

/-- The operation averages with real weights for a positive density, at each orientation
(Supplement `prop:flat-values`, [WL] `eq:carried-step`). -/
theorem Density.rCoreMeanFactorOn_conj {P : ROperationParams} {F : ∀ i, (ϱ.term i).ComponentForm}
    {J : Set ϱ.Index} (D : ∀ i : J, (F i).ROperationData P) (S : ϱ.ComponentSets) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) (s : ℝ) (c : DensityConstants C G) (𝔱 : TransportRule G C.toScales)
    (hϱ : ϱ.toDensityExpansion.IsPositive) (W : ∀ i, (ϱ.term i).Field → ℂ)
    (p : (rCoreMeanOn D S hL 𝔫 s c 𝔱).Index)
    (y : ((rCoreMeanOn D S hL 𝔫 s c 𝔱).term p).Field) :
    rCoreMeanFactorOn D S hL 𝔫 s c 𝔱 (fun i z ↦ conj (W i z)) p y =
      conj (rCoreMeanFactorOn D S hL 𝔫 s c 𝔱 W p y) := by
  have hp := (D p.1).isPositive_rIntegratedTerm hL 𝔫 p.2.1.extend s p.2.2.choice (hϱ p.1.1)
  unfold rCoreMeanFactorOn DensityTerm.ComponentForm.ROperationData.rCarried
    ExpansionTerm.divIntegrand
  rw [map_div₀]
  refine congrArg₂ (· / ·) ?_ (hp.conj_integrand y).symm
  unfold DensityTerm.ComponentForm.ROperationData.rIntegrand
  rw [← integral_conj]
  refine integral_congr_ae (.of_forall fun b ↦ ?_)
  simp only [map_mul, Complex.conj_ofReal]
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) ((hϱ p.1.1).conj_integrand _).symm rfl) rfl

/-- One step followed by the operation carries conjugate factors to conjugate factors
(Supplement `prop:flat-values`, reality). -/
theorem RunData.nextFactor_conj (𝔇 : RunData C G) (hϱ : ϱ.toDensityExpansion.IsPositive)
    (f : ∀ i, (ϱ.term i).ComponentForm) (W : ∀ i, (ϱ.term i).Field → ℂ) (hk : n < C.k)
    (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) (p : (𝔇.next f hk 𝔥 a).Index)
    (y : ((𝔇.next f hk 𝔥 a).term p).Field) :
    𝔇.nextFactor f (fun i z ↦ conj (W i z)) hk 𝔥 a p y =
      conj (𝔇.nextFactor f W hk 𝔥 a p y) := by
  unfold nextFactor
  rw [funext fun i ↦ funext (Density.stepOptFactor_conj hϱ W (𝔇.stepData f hk) i)]
  exact Density.rCoreMeanFactorOn_conj (𝔇.nextData f hk 𝔥 a) _ _ _ _ _ _
    (𝔇.isPositive_fresh hϱ hk a) _ p y

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting)
  (𝔇 : RunData S.cubeSystem G) (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)
  (W : GField G (S.cubeSystem.cellNum 0) → ℂ) (hW : Measurable W)

/-- The carried loop of a conjugate observable, term by term at every order of the history
(Supplement `prop:flat-values`, reality). -/
theorem carriedLoop_conj (n : ℕ) (hn : n ≤ S.k) (i : (S.historyDensity 𝔇 β x n hn).Index)
    (y : ((S.historyDensity 𝔇 β x n hn).term i).Field) :
    S.carriedLoop 𝔇 β x (fun V ↦ conj (W V)) (Complex.continuous_conj.measurable.comp hW) n hn i y =
      conj (S.carriedLoop 𝔇 β x W hW n hn i y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [carriedLoop_succ, carriedLoop_succ,
      funext fun p ↦ funext (ih (Nat.le_of_succ_le hn) p)]
    exact 𝔇.nextFactor_conj (S.isPositive_historyDensity 𝔇 β x n (Nat.le_of_succ_le hn))
      _ _ _ _ _ i y

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
