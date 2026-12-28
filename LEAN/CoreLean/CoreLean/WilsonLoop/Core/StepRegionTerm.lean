module

public import CoreLean.WilsonLoop.Core.StepSummand
public import CoreLean.WilsonLoop.Core.StepNewAction

@[expose] public section

/-!
# The new term of a region from the numbers `P(X)` and the new families

Core, `lem:step-term` and the proof of `thm:step-density`. At a region `(Ω_{n+1}, 𝖱, Λ_{n+1})` the function under the operation of the step is `χ_{n+1}(Ω_{n+1})` times the weights times the exponential of
the old exponent and of the numbers `P(X)`. If these numbers vanish outside `Ω_{n+1}`, are the new regular terms and the new `𝐑`-term well inside `Λ_{n+1}`, and form the new boundary terms elsewhere,
the functional of the region is that of a new term of the class of densities.

* `StepFrame.isNewSummand_of_polymers`.
-/

open Set Filter MeasureTheory

open scoped Classical Matrix Matrix.Norms.L2Operator Topology ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages

open Cubes CubeGrid Blocks

open DensityTerm.ComponentForm HistoryTests CoreTerm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

namespace StepFrame

variable {Φ : StepFrame C G} {n : ℕ} {t : CoreTerm C G n} {D : DensityCouplings N C} {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k} {T : Φ.c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {Ω : t.label.newRegions hk}
  {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx} {hT : T.HasReferenceFamilies} (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ)
  {w : StepWeights (f := f) T (Ω := Ω) (R := R) (Λ := Λ)} {t' : ℝ≥0∞} {Q : Set (t.stepTermField Φ.c f T Ω R Λ)} (hm : Measurable (t.stepTermIntegrand Φ.c D f T hT Ω R t' Λ)) (φ : Site C.size → ℝ)
  {Rf Rf' : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)} (Bn : (hj : n + 1 ≤ C.k) → BoundaryFamily N (C.pi (n + 1) hj) (n + 1) t.Pending)
  (E Ec : (hj : n + 1 ≤ C.k) → RegularFamily N (C.pi (n + 1) hj) (C.cells (n + 1) hj)) (Eg : RegularFamily N (C.pi (n + 1) hk) (C.cells (n + 1) hk)) (β βc : ℝ)

/-- **The functional of a region is that of a new term of the class** (Core, `lem:step-term`), for the numbers `P(X)` of the exponential of the step and the new families. -/
theorem isNewSummand_of_polymers {hn₀ : n ≤ Φ.D₀.toSeqDom.k} (ht : Φ.IsStepTerm hn₀ Rf D t) (hf : f.StateLocal) {hk₀ : n + 1 ≤ Φ.D₀.toSeqDom.k} {B' : BoundaryChangeConstants}
    (hs : IsSplitSetting Φ.c D f T B' t') (hSp : Φ.Sp.HasLargerSpaces) (hR11 : ∀ i ≤ n + 1, 11 ≤ C.R i) (hRf : ∀ j (hj : j ≤ C.k), j ≤ n → Rf' j hj = Rf j hj)
    (hR : R ⊆ t.label.regionInnerCubes Ω) (hW : (stepLabel T Ω R Λ).supportPlus ⊆ (T.W Ω).sites) (hε : Φ.c.historyTests.newDataConstant T.ε ≤ Φ.c.cubeTest.a₁v)
    -- the exponential of the step
    (hQ : ∀ᵐ y ∂t.stepTermMeasure Φ.c f T Ω R Λ, y ∈ Q) {cd a : ℝ} (ha : a = (D.coupling n ^ 2)⁻¹ - (D.coupling (n + 1) ^ 2)⁻¹ - β - βc)
    (Pt : t.stepTermField Φ.c f T Ω R Λ → Finset (C.pi (n + 1) hk).Idx → ℂ)
    (hA : ∀ y ∈ Q, t.stepTermIntegrand Φ.c D f T hT Ω R t' Λ y =
      (Φ.c.historyTests.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) (t.stepTermToBlock Φ.c f T Ω R Λ y) * ((w.total hΛ y : ℝ≥0) : ℝ)) •
        Complex.exp (t.exponentAt Φ.c D (t.stepTermBase Φ.c f T Ω R Λ y) (fieldStep hT y).background + ∑ X ∈ domains (C.pi (n + 1) hk).num, Pt y X + (stepExponentConstant T Ω cd : ℝ)))
    -- the numbers `P(X)` and the new families
    (hEc : ∀ y ∈ stepNewHistory D hT t' Q, ∀ V, V = (fieldStep hT y).background.toConfig ∨ V = 1 → ∀ X ∈ domains (C.pi (n + 1) hk).num,
      (C.pi (n + 1) hk).unionSites X ⊆ (stepLabel T Ω R Λ).Λ (n + 1) → ∀ z,
      Ec hk X (PairOn.ofCurrent (C.spacing 0) Φ.c.hG _ V) z = Eg X (PairOn.ofCurrent (C.spacing 0) Φ.c.hG _ V) z +
        ∑ j : Fin n, if h' : (j + 1 : ℕ) + Φ.c.collection.depth C (j + 1) = n + 1 then
          (t.action.R (j + 1) (t.label.succ_le_k j)).collectedInto h' hk X (PairOn.ofCurrent (C.spacing 0) Φ.c.hG _ V) z else 0)
    (hB : ∀ y ∈ stepNewHistory D hT t' Q, ∀ X ∈ (stepLabel T Ω R Λ).boundaryDomains (Fin.last n), (Bn hk X (PairOn.ofCurrent (C.spacing 0) Φ.c.hG _ (fieldStep hT y).background.toConfig)
        (t.stepFluct Φ.c f T Ω R Λ y) (t.pending (t.stepTermBase Φ.c f T Ω R Λ y)) 1
        fun i ↦ (t.formation.step hk (.ofCascade Ω R Λ) T.hLR).boundaryFields Φ.c.boundaryParams (fieldStep hT y).background (i + 1)) =
      newBoundaryTerm (Pt y) ((E hk).add Eg) (Rf' (n + 1) hk) (C.spacing 0) Φ.c.hG ((stepLabel T Ω R Λ).Λ (n + 1)) ((stepLabel T Ω R Λ).innerΛ (n + 1) hk)
          (fieldStep hT y).background.toConfig X +
        ∑ j : Fin n, if h' : (j + 1 : ℕ) + Φ.c.collection.depth C (j + 1) = n + 1 then
          (t.action.R (j + 1) (t.label.succ_le_k j)).collectedBoundaryInto (stepLabel T Ω R Λ) h' hk X
            (PairOn.ofCurrent (C.spacing 0) Φ.c.hG _ (fieldStep hT y).background.toConfig) else 0)
    (hout : ∀ y ∈ stepNewHistory D hT t' Q, ∀ X, IsConn X → Disjoint ((C.pi (n + 1) hk).unionSites X) ((C.r (n + 1) hk).unionSites (Ω : Finset _)) → Pt y X = 0)
    (hin : ∀ y ∈ stepNewHistory D hT t' Q, ∀ X, IsConn X → (C.pi (n + 1) hk).unionSites X ⊆ (C.r (n + 1) hk).unionSites (shrink 1 Λ) →
      Pt y X = ∑ z ∈ (C.cells (n + 1) hk).pointsIn ((C.pi (n + 1) hk).unionSites X),
        ((E hk).add Eg) X (PairOn.ofCurrent (C.spacing 0) Φ.c.hG _ (fieldStep hT y).background.toConfig) z +
          Rf' (n + 1) hk X (PairOn.ofCurrent (C.spacing 0) Φ.c.hG _ (fieldStep hT y).background.toConfig))
    (hreal : (trivialSum T Ω R Λ Φ.c.collection ((E hk).add Eg) (Rf' (n + 1) hk)).im = 0)
    -- the clauses of the class at the last scale
    (hlast : (newTerm hΛ hm φ (Rf' (n + 1)) Bn (stepNewConst T Ω R Λ Φ.c.collection ((E hk).add Eg) (Rf' (n + 1) hk) cd) a w Q).LastClauses Φ.c Φ.Sp)
    (hbg : ∀ y ∈ stepNewHistory D hT t' Q, (t.action.extend (stepLabel T Ω R Λ) Φ.c.collection φ (Rf' (n + 1)) Bn (stepNewConst T Ω R Λ Φ.c.collection ((E hk).add Eg) (Rf' (n + 1) hk) cd)).BackgroundIn
      (stepLabel T Ω R Λ) (C.spacing 0) Φ.c.hG (Φ.Sp.regularPairs Φ.c) Φ.Sp.derived (fieldStep hT y).background.toConfig (t.stepFluct Φ.c f T Ω R Λ y) (t.pending (t.stepTermBase Φ.c f T Ω R Λ y))
        ((t.formation.step hk (.ofCascade Ω R Λ) T.hLR).boundaryFields Φ.c.boundaryParams (fieldStep hT y).background))
    (hlie : ∀ y ∈ stepNewHistory D hT t' Q, ∀ i μ x, (t.formation.step hk (.ofCascade Ω R Λ) T.hLR).boundaryFields Φ.c.boundaryParams (fieldStep hT y).background i μ x ∈ G.lie)
    (hlay : (newTerm hΛ hm φ (Rf' (n + 1)) Bn (stepNewConst T Ω R Λ Φ.c.collection ((E hk).add Eg) (Rf' (n + 1) hk) cd) a w Q).HasRegularLayers Φ.c Φ.δd (Φ.layNew (n + 1)))
    (hle : ∀ l ≤ n + 1, Φ.layNew (n + 1) l ≤ Φ.lay (n + 1) l)
    (hfl : ∀ y ∈ stepNewHistory D hT t' Q, t.stepFluct Φ.c f T Ω R Λ y ∈ (t.formation.step hk (.ofCascade Ω R Λ) T.hLR).fluctClass G Φ.s Φ.K₁ Φ.K₂)
    (hRdef : ∃ r, ((Rf' (n + 1) hk).castGrid Φ.D₀.size_eq_N0 (stepGrid Φ.D₀.toSeqDom hk₀) rfl).IsDefinedOnJoined (hj := hk₀) r Φ.Q₀ Φ.ρ Φ.roots)
    (hBdef : ∀ X ∈ (stepLabel T Ω R Λ).boundaryDomains (Fin.last n), ∃ lam : ℝ, (lam = 7 / 8 ∨ lam = 1) ∧
      (t.newFamilyData (.ofCascade Ω R Λ) T.hLR (Bn hk) X).IsDefined Φ.D₀ Φ.c Φ.Q₀ Φ.ρ Φ.roots Φ.Da Φ.θmv Φ.τr (Φ.fluct (t.formation.step hk (.ofCascade Ω R Λ) T.hLR)) (stepLabel T Ω R Λ).Ω (n + 1) lam)
    (hfresh : Φ.HasFreshBoundary hk (newTerm hΛ hm φ (Rf' (n + 1)) Bn (stepNewConst T Ω R Λ Φ.c.collection ((E hk).add Eg) (Rf' (n + 1) hk) cd) a w Q)) :
    Φ.IsNewSummand hk hk₀ Rf' (D.extend n β βc E Ec) a t (.ofCascade Ω R Λ) fun F =>
      ∫ y, t.stepTermIntegrand Φ.c D f T hT Ω R t' Λ y • (F (t.stepTermToBlock Φ.c f T Ω R Λ y) : ℂ) ∂t.stepTermMeasure Φ.c f T Ω R Λ := by
  have hreg : ∀ y ∈ stepNewHistory D hT t' Q, stepTermW y ∈ (T.componentFibre hT f (stepTermFibre y)).regularSet Ω (stepTermVout y) := fun y hy =>
    (exists_old_field hs.isBoundaryChange hs.numbers (hs.outer Ω) hR hs.threshold (mem_of_mem_stepNewHistory hy).1).1
  have hw0 : ∀ y ∈ Q, w.total hΛ y = 0 → t.stepTermIntegrand Φ.c D f T hT Ω R t' Λ y = 0 := fun y hy h0 => by
    rw [hA y hy, h0, NNReal.coe_zero, mul_zero, zero_smul]
  have hbgF : ∀ y ∈ stepNewHistory D hT t' Q, (stepLabel T Ω R Λ).backgroundField Φ.c.cubeTest Φ.c.historyTests.𝔱 (t.stepTermData Φ.c f T Ω R Λ y) = (fieldStep hT y).background := fun y hy =>
    backgroundField_stepTermData hW hε (hreg y hy)
  have hwidth : ∀ j : Fin n, (t.action.R (j + 1) (t.label.succ_le_k j)).width ≤ 3 := fun j =>
    (ht.isTerm.rTerm j).width_eq.elim (fun e => e.le.trans (Nat.zero_le _)) fun e => e.le
  subst ha
  refine isNewSummand_newTerm hΛ hm φ Bn _ _ ht hf hR11 hRf
    (ht.isTerm.integrable_stepTermIntegrand hf ht.integrable hs.bounded hs.invariant T hT hs.regular hs.isBoundaryChange hs.numbers hs.outer hs.threshold hs.threshold_le Ω
      (Finset.mem_powerset.2 hR) Λ) hQ hw0
    (isDensityTerm_newTerm hΛ hm φ _ Bn _ _ ht.isTerm hf hSp hs.isBoundaryChange hs.numbers (hs.outer Ω) hR hs.threshold hW hε (fun y => ?_) ?_ hlast (fun y hy _ => ?_) fun y hy => ?_) hlay hle hfl hRdef hBdef hfresh
  · refine (integrand_mulFactor_stepNewTerm hΛ hm (D' := D.extend n β βc E Ec) hA hW hε hreg (fun y hy => ?_) y).trans ?_
    · rw [TermAction.extend_cutoff_self]
      exact stepTermConstant_smul_exp_mul_eq hΛ Φ.c.collection φ (Rf' (n + 1)) Bn β βc E Ec ht.isTerm hW hε ht.isTerm.collection hwidth (hreg y hy) rfl Eg (hEc y hy) (hB y hy) (hout y hy) (hin y hy) hreal
    · refine congrArg (fun F => (stepNewHistory D hT t' Q).indicator F y) (funext fun y => ?_)
      exact congrArg (fun χ => coreIntegrand χ _) (testFunction_stepNewTerm hΛ w y).symm
  · filter_upwards [ae_mem_stepNewHistory hΛ w hQ hA] with y h1 h2
    exact h1 fun h3 => h2 ((testFunction_stepNewTerm hΛ w y).trans h3)
  · have h1 := hbg y hy
    rw [← hbgF y hy] at h1
    exact h1
  · have h1 := hlie y hy
    rw [← hbgF y hy] at h1
    exact h1

end StepFrame

end CoreLean.WilsonLoop

end
