module

public import CoreLean.WilsonLoop.Core.StepDensityTerms
public import CoreLean.WilsonLoop.Core.StepTermIdentity
public import CoreLean.WilsonLoop.Core.StepNewIntegrand

@[expose] public section

/-!
# The step on one term of a density: the sum over the regions

Core (`BALABAN_CORE.tex`), `lem:step-term` and the proof of `thm:step-density`: the image of the measure of a term is the sum over `(Ω_{n+1}, 𝖱, Λ_{n+1})` of the measures of new terms.

* `StepFrame.termSplits_of_sum`: a finite sum of functionals, each of which vanishes or is that of a term of the class.
* `StepFrame.termSplits_of_setting`: **the splitting of a term** from the step identity, if at each `(Ω_{n+1}, 𝖱, Λ_{n+1})` the summand vanishes or is a term of the class.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks

open DensityTerm.ComponentForm HistoryTests
open scoped ENNReal
variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

namespace StepFrame

variable {Φ : StepFrame C G} {n : ℕ} {hk : n < C.k} {hk₀ : n + 1 ≤ Φ.D₀.toSeqDom.k} {Rf' : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)} {Dc' : DensityCouplings N C} {a : ℝ}
  {t : CoreTerm C G n}

variable (Φ hk hk₀ Rf' Dc' a t) in
/-- **A functional `J` is that of a new term of the class**: the integral against the measure of a term whose label is that of the step `σ`, and which with the factor of `a` is a term of the class with
fresh boundary terms. -/
def IsNewSummandTerm (σ : t.label.StepChoice hk) (J : (GField G (C.cellNum (n + 1)) → ℝ) → ℂ) (u : CoreTerm C G (n + 1)) : Prop :=
  (∃ hLR : 27 < 8 * C.L * C.R (n + 1), u.label = t.label.step σ hLR) ∧
    (∀ F : GField G (C.cellNum (n + 1)) → ℝ, Measurable F → (∃ b, ∀ V, |F V| ≤ b) → J F = u.complexIntegral fun V ↦ (F V : ℂ)) ∧
    Φ.IsStepTerm hk₀ Rf' Dc' (u.mulFactor a) ∧ Φ.HasFreshBoundary hk (u.mulFactor a) ∧ (u.mulFactor a).HasRegularLayers Φ.c Φ.δd (Φ.layNew (n + 1))

variable (Φ hk hk₀ Rf' Dc' a t) in
/-- A functional is that of some new term of the class. -/
def IsNewSummand (σ : t.label.StepChoice hk) (J : (GField G (C.cellNum (n + 1)) → ℝ) → ℂ) : Prop :=
  ∃ u : CoreTerm C G (n + 1), Φ.IsNewSummandTerm hk hk₀ Rf' Dc' a t σ J u

/-- **A finite sum of functionals**, each of which vanishes or is that of a new term of the class which keeps the invariance, is a splitting of the term, if a term without large fields has a new term
without large fields. -/
theorem termSplits_of_sum {ι : Type} [Fintype ι] {J : ι → (GField G (C.cellNum (n + 1)) → ℝ) → ℂ} {σ : ι → t.label.StepChoice hk}
    (hid : ∀ F : GField G (C.cellNum (n + 1)) → ℝ, Measurable F → (∃ b, ∀ V, |F V| ≤ b) →
      t.complexIntegral (fun V ↦ (F (stepAverage C.toScales Φ.c.hr n hk V) : ℂ)) = ∑ i, J i F)
    (hJ : ∀ i, (∀ F : GField G (C.cellNum (n + 1)) → ℝ, Measurable F → (∃ b, ∀ V, |F V| ≤ b) → J i F = 0) ∨ ∃ u, Φ.IsNewSummandTerm hk hk₀ Rf' Dc' a t (σ i) (J i) u ∧ CarriesSymmetry a t u)
    (h0 : t.label.NoLargeFields → ∃ i u, (Φ.IsNewSummandTerm hk hk₀ Rf' Dc' a t (σ i) (J i) u ∧ CarriesSymmetry a t u) ∧ ∀ hLR, (t.label.step (σ i) hLR).NoLargeFields) :
    Φ.TermSplits hk hk₀ Rf' Dc' a t := by
  let P : ι → Prop := fun i => ∃ u, Φ.IsNewSummandTerm hk hk₀ Rf' Dc' a t (σ i) (J i) u ∧ CarriesSymmetry a t u
  choose u hu using fun i : {i // P i} => i.2
  refine ⟨{i // P i}, inferInstance, u, fun i => ⟨σ i, (hu i).1.1⟩, fun F hF hFb => ?_, fun i => (hu i).1.2.2, fun i => (hu i).2, fun h1 => ?_⟩
  swap
  · obtain ⟨i, v, hv, h2⟩ := h0 h1
    obtain ⟨hLR, h3⟩ := (hu ⟨i, v, hv⟩).1.1
    exact ⟨⟨i, v, hv⟩, h3 ▸ h2 hLR⟩
  rw [hid F hF hFb, ← finsum_eq_sum_of_fintype]
  calc ∑ᶠ i, J i F = ∑ᶠ (i) (_ : P i), J i F := finsum_congr fun i => by
        rw [finsum_eq_if]
        split_ifs with h
        · rfl
        · exact (hJ i).elim (fun h0 => h0 F hF hFb) fun h' => absurd h' h
    _ = ∑ᶠ i : {i // P i}, J i F := (finsum_subtype_eq_finsum_cond _).symm
    _ = _ := finsum_congr fun i => (hu i).1.2.1 F hF hFb

/-- **The hypotheses of the step identity on a term** (Core, `lem:step-term`): `Φ_φ` is bounded and gauge invariant, the data are regular where the tests of the step pass, the supports lie in `W⁺`, and the numbers are those of
`prop:boundary-change`. -/
structure IsSplitSetting {r₀ : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r₀ L} {hr : G.IsLogRadius r₀} {hG : G.LieInput} {eMc : ℕ} (c : DensityConstants C G)
    (Dc : DensityCouplings N C) (f : t.ComponentForm) (T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk) (B : BoundaryChangeConstants) (t' : ℝ≥0∞) : Prop where
  bounded : ∃ M, ∀ x, ‖t.expExponent c Dc x‖ ≤ M
  invariant : f.IsStepGaugeInvariant c hk
  reference : T.HasReferenceFamilies
  regular : t.DataRegularAtStep c (fun Ω => (T.W Ω).sites) (c.historyTests.newDataConstant T.ε)
  support : ∀ Ω, (T.W Ω).sites ⊆ t.label.supportPlus
  isBoundaryChange : K.IsBoundaryChangeConstants hr hG eMc O B
  numbers : c.historyTests.BoundaryChangeNumbers B O n T.ε
  outer : ∀ Ω : t.label.newRegions hk, t.label.stepOuter Ω ⊆ (T.W Ω).sites
  threshold : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius O n)
  threshold_le : t' ≤ c.historyTests.ϑ n

namespace IsSplitSetting

variable {r₀ : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r₀ L}
    {hr : G.IsLogRadius r₀}
  {hG : G.LieInput} {eMc : ℕ} {c : DensityConstants C G} {Dc : DensityCouplings N C}
      {f : t.ComponentForm}
  {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk}
      {B : BoundaryChangeConstants} {t' : ℝ≥0∞}
  (hs : IsSplitSetting c Dc f T B t')
include hs

/-- The support of every region contains `Λ_n ∩ Ω₁^∼` (`StepIdentitySetting.ContainsBoundaryHull`).
-/
theorem containsBoundaryHull (Ω : t.label.newRegions hk) : T.ContainsBoundaryHull Ω :=
  (T.containsBoundaryHull_iff_stepOuter_subset Ω).2 (hs.outer Ω)

/-- On a term of a density the reduced integrand is `Φ` (`IsDensityTerm.reducedIntegrand_eq`), which
is bounded. -/
theorem bounded_reducedIntegrand {S : DensitySpaces N C} (ht : t.IsDensityTerm c Dc S) :
    ∃ M, ∀ x, ‖t.reducedIntegrand c x‖ ≤ M := by
  rw [ht.reducedIntegrand_eq]
  exact hs.bounded

/-- **The integrand of each new term is integrable** (`CoreTerm.integrable_stepTermIntegrand`). -/
theorem integrable_stepTermIntegrand {S : DensitySpaces N C} (ht : t.IsDensityTerm c Dc S)
    (hint : MeasureTheory.Integrable t.integrand t.measure) {Ω : t.label.newRegions hk}
    {R : Finset (C.s (n + 1) hk).Idx} (hR : R ⊆ t.label.regionInnerCubes Ω)
    (Λ : Finset (C.r (n + 1) hk).Idx) :
    MeasureTheory.Integrable (t.stepTermIntegrand c f T hs.reference Ω R t' Λ)
      (t.stepTermMeasure c f T Ω R Λ) :=
  CoreTerm.integrable_stepTermIntegrand hint (hs.bounded_reducedIntegrand ht) T hs.reference
    hs.isBoundaryChange hs.numbers (hs.containsBoundaryHull Ω) hs.threshold hs.threshold_le hR Λ

end IsSplitSetting

/-- **The splitting of a term** (Core, `lem:step-term`): if at each `(Ω_{n+1}, 𝖱, Λ_{n+1})` the function under the operation of the step vanishes, or its integral is that of a new term of the class. -/
theorem termSplits_of_setting {r₀ : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r₀ L} {hr : G.IsLogRadius r₀} {hG : G.LieInput} {eMc : ℕ}
    {Dc : DensityCouplings N C} (ht : t.IsDensityTerm Φ.c Dc Φ.Sp) (hint : MeasureTheory.Integrable t.integrand t.measure) {f : t.ComponentForm} (hf : f.StateLocal)
    {T : Φ.c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {B : BoundaryChangeConstants} {t' : ℝ≥0∞} (hs : IsSplitSetting Φ.c Dc f T B t')
    (hnew : ∀ (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx), R ⊆ t.label.regionInnerCubes Ω → ∀ Λ : Finset (C.r (n + 1) hk).Idx,
      (∀ y, t.stepTermIntegrand Φ.c f T hs.reference Ω R t' Λ y = 0) ∨ ∃ u,
          Φ.IsNewSummandTerm hk hk₀ Rf' Dc' a t (.ofCascade Ω R Λ) (fun F =>
        ∫ y, t.stepTermIntegrand Φ.c f T hs.reference Ω R t' Λ y • (F (t.stepTermToBlock Φ.c f T Ω R
            Λ y) : ℂ) ∂t.stepTermMeasure Φ.c f T Ω R Λ) u ∧ CarriesSymmetry a t u)
    (h0 : t.label.NoLargeFields → ∃ (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx) (Λ : Finset (C.r (n + 1) hk).Idx), R ⊆ t.label.regionInnerCubes Ω ∧
      (∃ u, Φ.IsNewSummandTerm hk hk₀ Rf' Dc' a t (.ofCascade Ω R Λ) (fun F =>
        ∫ y, t.stepTermIntegrand Φ.c f T hs.reference Ω R t' Λ y • (F (t.stepTermToBlock Φ.c f T Ω R
            Λ y) : ℂ) ∂t.stepTermMeasure Φ.c f T Ω R Λ) u ∧ CarriesSymmetry a t u) ∧
      ∀ hLR, (t.label.step (.ofCascade Ω R Λ) hLR).NoLargeFields) :
    Φ.TermSplits hk hk₀ Rf' Dc' a t := by
  refine termSplits_of_sum (ι := t.label.newRegions hk × Finset (C.s (n + 1) hk).Idx × Finset (C.r (n + 1) hk).Idx)
    (J := fun i F => if i.2.1 ∈ (t.label.regionInnerCubes i.1).powerset then
      ∫ y, t.stepTermIntegrand Φ.c f T hs.reference i.1 i.2.1 t' i.2.2 y • (F
          (t.stepTermToBlock Φ.c f T i.1 i.2.1 i.2.2 y) : ℂ) ∂t.stepTermMeasure Φ.c f T i.1
          i.2.1 i.2.2 else 0)
    (σ := fun i => .ofCascade i.1 i.2.1 i.2.2) (fun F hF hFb => ?_) (fun i => ?_) fun h1 => ?_
  · refine (ht.hasHistorySupport.complexIntegral_eq_sum_complexIntegral_stepTerm hf hint
      (hs.bounded_reducedIntegrand ht) hs.invariant T
      hs.reference (hs.regular.stepDataRegular hf) hs.isBoundaryChange hs.numbers
          hs.containsBoundaryHull hs.threshold hs.threshold_le hF hFb).trans ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun Ω _ => ?_
    rw [Fintype.sum_prod_type, ← Finset.univ_inter (t.label.regionInnerCubes Ω).powerset, ← Finset.sum_ite_mem]
    refine Finset.sum_congr rfl fun R _ => ?_
    split_ifs with hR
    · rfl
    · exact Finset.sum_const_zero.symm
  · by_cases hR : i.2.1 ∈ (t.label.regionInnerCubes i.1).powerset
    · simp only [hR, ite_true]
      refine (hnew i.1 i.2.1 (Finset.mem_powerset.1 hR) i.2.2).imp_left fun h0 F _ _ => ?_
      simp only [h0, zero_smul, MeasureTheory.integral_zero]
    · exact .inl fun F _ _ => by simp only [hR, ite_false]
  · obtain ⟨Ω, R, Λ, hR, ⟨u, hu⟩, h2⟩ := h0 h1
    refine ⟨(Ω, R, Λ), u, ?_, h2⟩
    simp only [Finset.mem_powerset.2 hR, ite_true]
    exact hu

end StepFrame

end CoreLean.WilsonLoop

end
