module

public import CoreLean.WilsonLoop.Core.NewTermVanishing
public import CoreLean.WilsonLoop.Core.StepNewExponent
public import CoreLean.WilsonLoop.Core.StepNewIntegrand
public import CoreLean.WilsonLoop.Core.HistoryFactor
public import CoreLean.WilsonLoop.Core.StepNewPolymers

@[expose] public section

/-!
# The exponential of a step is that of the new term

Core, the proof of `thm:step-density`: at a field of the new term the exponential of the step, multiplied by `exp(c_{n+1} A(φ_{n+1}, U_{n+1}))`, is the exponential of the
exponent of `eq:density` at the order `n + 1`, for the constant `E_{n+1}` which collects the constants of the step and the values of the new terms at the
trivial pair.

* `CoreTerm.trivialSum`: the values of the new regular terms, of the new `𝐑`-terms, and of the collected boundary terms at the configuration `1`.
* `CoreTerm.stepNewConst`: the constant of the new term.
* `CoreTerm.stepTermConstant_smul_exp_mul_eq`: the identity.
* `CoreTerm.integrand_mulFactor_stepNewTerm`: `eq:density` for the new term multiplied by the factor `exp(c_{n+1} A(φ_{n+1}, U_{n+1}))`.
-/

open Finset MeasureTheory
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests WalkFamilies WalkLocal ActStep RetainedUnit SequenceIndex
open Lattices SeqDom SequenceAverages WalkBridge PartitionUnity MultiscaleAverages RetainedGauge RetainedVariational RetainedSmallField DomainSeq

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G}
  {D : DensityCouplings N C} {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}

section Constant

variable (T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk) (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx)
  (Λ : Finset (C.r (n + 1) hk).Idx) (ρ : CollectionRadii) (Er : RegularFamily N (C.pi (n + 1) hk) (C.cells (n + 1) hk)) (Rn : RTermFamily N (C.pi (n + 1) hk))

open Classical in
/-- **The values of the terms of the new scale at the trivial pair** (Core, the proof of `thm:step-density`): the new regular terms and the new `𝐑`-terms in
`Λ_{n+1}^{∼-1}`, less the collected boundary terms. -/
def trivialSum : ℂ :=
  ∑ z ∈ (C.cells (n + 1) hk).pointsIn ((stepLabel T Ω R Λ).innerΛ (n + 1) hk), Er.sumIn (C.spacing 0) c.hG ((stepLabel T Ω R Λ).Λ (n + 1)) 1 z +
    ∑ X ∈ (domains (C.pi (n + 1) hk).num).filter (fun X => (C.pi (n + 1) hk).unionSites X ⊆ (stepLabel T Ω R Λ).innerΛ (n + 1) hk),
      Rn X (PairOn.ofCurrent (C.spacing 0) c.hG _ 1) -
    ∑ j : Fin n, if h' : (j + 1 : ℕ) + ρ.depth C (j + 1) = n + 1 then
      ∑ X ∈ (domains (C.pi (n + 1) hk).num).filter (fun X => ¬ Disjoint ((C.pi (n + 1) hk).unionSites X) ((stepLabel T Ω R Λ).Ω (n + 1))),
        (t.action.R (j + 1) (t.label.succ_le_k j)).collectedBoundaryInto (stepLabel T Ω R Λ) h' hk X (PairOn.ofCurrent (C.spacing 0) c.hG _ 1) else 0

/-- **The constant of the new term** (Core, the proof of `thm:step-density`): that of the old term, less the constant of the step and the values at the trivial
pair. -/
def stepNewConst (cd : ℝ) : ℝ := t.action.const - (trivialSum T Ω R Λ ρ Er Rn).re - stepExponentConstant T Ω cd

end Constant

variable {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {Ω : t.label.newRegions hk}
  {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx} {hT : T.HasReferenceFamilies}
  (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ) {w : StepWeights (f := f) T (Ω := Ω) (R := R) (Λ := Λ)}
  {I : t.stepTermField c f T Ω R Λ → ℂ} {hI : Measurable I} {S : Set (t.stepTermField c f T Ω R Λ)} {hS : MeasurableSet S}
  (ρ : CollectionRadii) (φ : Site C.size → ℝ) (Rn : (hj : n + 1 ≤ C.k) → RTermFamily N (C.pi (n + 1) hj))
  (B : (hj : n + 1 ≤ C.k) → BoundaryFamily N (C.pi (n + 1) hj) (n + 1) t.Pending) (β βc : ℝ)
  (E Ec : (hj : n + 1 ≤ C.k) → RegularFamily N (C.pi (n + 1) hj) (C.cells (n + 1) hj))

open Classical in
/-- **The exponential of a step is that of the new term** (Core, the proof of `thm:step-density`), for numbers `P(X)` with the sum of the exponent of the step, which
vanish outside `Ω_{n+1}` and are the new regular terms and the new `𝐑`-term in `Λ_{n+1}^{∼-1}`. -/
theorem stepTermConstant_smul_exp_mul_eq {Sp : DensitySpaces N C} (ht : t.IsDensityTerm c D Sp) (hW : (stepLabel T Ω R Λ).supportPlus ⊆ (T.W Ω).sites)
    (hε : c.historyTests.newDataConstant T.ε ≤ c.cubeTest.a₁v)
    (hcol : t.action.IsCollection t.label ρ) (hw : ∀ j : Fin n, (t.action.R (j + 1) (t.label.succ_le_k j)).width ≤ 3) {y : t.stepTermField c f T Ω R Λ}
    (hy : stepTermW y ∈ (T.componentFibre hT f (stepTermFibre y)).regularSet Ω (stepTermVout y))
    -- the exponential of the step
    {𝒵 : ℂ} {Pt : Finset (C.pi (n + 1) hk).Idx → ℂ} {cd : ℝ}
    (h𝒵 : 𝒵 = Complex.exp (t.exponentAt c D (t.stepTermBase c f T Ω R Λ y) (fieldStep hT y).background + ∑ X ∈ domains (C.pi (n + 1) hk).num, Pt X +
      (stepExponentConstant T Ω cd : ℝ)))
    -- the families
    (Eg : RegularFamily N (C.pi (n + 1) hk) (C.cells (n + 1) hk))
    (hEc : ∀ V, V = (fieldStep hT y).background.toConfig ∨ V = 1 → ∀ X ∈ domains (C.pi (n + 1) hk).num,
      (C.pi (n + 1) hk).unionSites X ⊆ (stepLabel T Ω R Λ).Λ (n + 1) → ∀ z,
      Ec hk X (PairOn.ofCurrent (C.spacing 0) c.hG _ V) z = Eg X (PairOn.ofCurrent (C.spacing 0) c.hG _ V) z +
        ∑ j : Fin n, if h' : (j + 1 : ℕ) + ρ.depth C (j + 1) = n + 1 then
          (t.action.R (j + 1) (t.label.succ_le_k j)).collectedInto h' hk X (PairOn.ofCurrent (C.spacing 0) c.hG _ V) z else 0)
    (hB : ∀ X ∈ (stepLabel T Ω R Λ).boundaryDomains (Fin.last n), (B hk X (PairOn.ofCurrent (C.spacing 0) c.hG _ (fieldStep hT y).background.toConfig)
        (t.stepFluct c f T Ω R Λ y) (t.pending (t.stepTermBase c f T Ω R Λ y)) 1
        fun i ↦ (t.formation.step hk (.ofCascade Ω R Λ) T.hLR).boundaryFields c.boundaryParams (fieldStep hT y).background (i + 1)) =
      newBoundaryTerm Pt (E hk + Eg) (Rn hk) (C.spacing 0) c.hG ((stepLabel T Ω R Λ).Λ (n + 1))
          ((stepLabel T Ω R Λ).innerΛ (n + 1) hk)
          (fieldStep hT y).background.toConfig X +
        ∑ j : Fin n, if h' : (j + 1 : ℕ) + ρ.depth C (j + 1) = n + 1 then
          (t.action.R (j + 1) (t.label.succ_le_k j)).collectedBoundaryInto (stepLabel T Ω R Λ) h' hk X
            (PairOn.ofCurrent (C.spacing 0) c.hG _ (fieldStep hT y).background.toConfig) else 0)
    -- the polymers away from the boundary
    (hout : ∀ X, IsConn X → Disjoint ((C.pi (n + 1) hk).unionSites X) ((C.r (n + 1) hk).unionSites (Ω : Finset _)) → Pt X = 0)
    (hin : ∀ X, IsConn X → (C.pi (n + 1) hk).unionSites X ⊆ (C.r (n + 1) hk).unionSites (shrink 1 Λ) →
      Pt X = ∑ z ∈ (C.cells (n + 1) hk).pointsIn ((C.pi (n + 1) hk).unionSites X),
        (E hk + Eg) X (PairOn.ofCurrent (C.spacing 0) c.hG _
            (fieldStep hT y).background.toConfig) z +
          Rn hk X (PairOn.ofCurrent (C.spacing 0) c.hG _ (fieldStep hT y).background.toConfig))
    -- the values at the trivial pair are real
    (hreal : (trivialSum T Ω R Λ ρ (E hk + Eg) (Rn hk)).im = 0) :
    𝒵 * Complex.exp ((((D.coupling n ^ 2)⁻¹ - (D.coupling (n + 1) ^ 2)⁻¹ - β - βc : ℝ) : ℂ) * weightedAction φ (fieldStep hT y).background.toConfig) =
      Complex.exp ((stepNewTerm hΛ w I hI (t.action.extend (stepLabel T Ω R Λ) ρ φ Rn B
          (stepNewConst T Ω R Λ ρ (E hk + Eg) (Rn hk) cd)) S hS).exponent c
        (D.extend n β βc E Ec) y) := by
  have h1 := exponent_stepNewTerm_eq hΛ ρ φ Rn B (stepNewConst T Ω R Λ ρ (E hk + Eg)
      (Rn hk) cd) β βc E Ec (w := w) (I := I) (hI := hI) (S := S) (hS := hS) ht hW hε hcol hw
    hy Eg hEc Pt hB fun X hX hXb => newBoundaryTerm_eq_zero (.ofCascade Ω R Λ) T.hLR hΛ hout hin hX hXb
  have h2 : ((stepNewConst T Ω R Λ ρ (E hk + Eg) (Rn hk) cd : ℝ) : ℂ) =
      t.action.const - trivialSum T Ω R Λ ρ (E hk + Eg) (Rn hk) -
          (stepExponentConstant T Ω cd : ℝ) := by
    unfold stepNewConst
    rw [Complex.ofReal_sub, Complex.ofReal_sub, Complex.conj_eq_iff_re.1 (Complex.conj_eq_iff_im.2 hreal)]
  rw [h𝒵, ← Complex.exp_add]
  refine congrArg Complex.exp ?_
  unfold trivialSum at h2
  linear_combination h1 + h2

omit [CompactSpace G.carrier] [NeZero N] in
/-- The factor of a history of the new term is `exp(c A(φ_{n+1}, U_{n+1}))`. -/
theorem historyFactor_eq {t' : CoreTerm C G n} {φ : Site C.size → ℝ} {U : Config N C.size} {x : t'.Field} (hφ : t'.action.cutoff n = φ)
    (hU : t'.backgroundConfig x = U) (a : ℝ) : t'.historyFactor a x = Complex.exp (a * weightedAction φ U) := by
  rw [historyFactor, hφ, hU]

/-- **`eq:density` for the new term with its factor** (Core, `thm:step-density`): the function under the operation is `χ_{n+1}(Ω_{n+1})` times the exponential of the
exponent of the new term on the history set, and zero elsewhere. -/
theorem integrand_mulFactor_stepNewTerm {t' : ℝ≥0∞} {Q : Set (t.stepTermField c f T Ω R Λ)}
    (hm : Measurable (t.stepTermIntegrand c f T hT Ω R t' Λ))
    {𝒜 : TermAction N C t.Pending} {D' : DensityCouplings N C} {A : t.stepTermField c f T Ω R Λ → ℂ} {a : ℝ}
    (hA : ∀ y ∈ Q, t.stepTermIntegrand c f T hT Ω R t' Λ y =
      (c.historyTests.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) (t.stepTermToBlock c f T Ω R Λ y) * ((w.total hΛ y : ℝ≥0) : ℝ)) • Complex.exp (A y))
    (hW : (stepLabel T Ω R Λ).supportPlus ⊆ (T.W Ω).sites) (hε : c.historyTests.newDataConstant T.ε ≤ c.cubeTest.a₁v)
    (hreg : ∀ y ∈ stepNewHistory hT t' Q, stepTermW y ∈ (T.componentFibre hT f
        (stepTermFibre y)).regularSet Ω (stepTermVout y))
    (hexp : ∀ y ∈ stepNewHistory hT t' Q, Complex.exp (A y) * Complex.exp (a * weightedAction
        (𝒜.cutoff (n + 1)) (fieldStep hT y).background.toConfig) =
      Complex.exp ((stepNewTerm hΛ w (stepNewIntegrand hΛ w hT t' Q) (measurable_stepNewIntegrand hΛ
          w hm) 𝒜 (stepNewHistory hT t' Q)
        (measurableSet_stepNewHistory hm)).exponent c D' y)) (y : t.stepTermField c f T Ω R Λ) :
    ((stepNewTerm hΛ w (stepNewIntegrand hΛ w hT t' Q) (measurable_stepNewIntegrand hΛ w hm) 𝒜
        (stepNewHistory hT t' Q)
        (measurableSet_stepNewHistory hm)).mulFactor a).integrand y =
      (stepNewHistory hT t' Q).indicator (fun y => coreIntegrand
        (c.historyTests.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) (t.stepTermToBlock c f T Ω R Λ y))
        ((stepNewTerm hΛ w (stepNewIntegrand hΛ w hT t' Q) (measurable_stepNewIntegrand hΛ w hm) 𝒜
            (stepNewHistory hT t' Q)
          (measurableSet_stepNewHistory hm)).exponent c D' y)) y := by
  have h1 : ((stepNewTerm hΛ w (stepNewIntegrand hΛ w hT t' Q) (measurable_stepNewIntegrand hΛ w hm)
      𝒜 (stepNewHistory hT t' Q)
        (measurableSet_stepNewHistory hm)).mulFactor a).integrand y =
            stepNewIntegrand hΛ w hT t' Q y *
      (stepNewTerm hΛ w (stepNewIntegrand hΛ w hT t' Q) (measurable_stepNewIntegrand hΛ w hm) 𝒜
          (stepNewHistory hT t' Q)
        (measurableSet_stepNewHistory hm)).historyFactor a y := rfl
  rw [h1, stepNewIntegrand_eq hΛ w hA y]
  by_cases hy : y ∈ stepNewHistory hT t' Q
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, coreIntegrand, coreIntegrand, ← hexp y hy, mul_assoc]
    refine congrArg _ (congrArg _ (historyFactor_eq rfl ?_ a))
    exact congrArg (fun U : GField G C.size => U.toConfig) (backgroundField_stepTermData (hT := hT) hW hε (hreg y hy))
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul]

end CoreTerm

end WilsonLoop

end CoreLean

end
