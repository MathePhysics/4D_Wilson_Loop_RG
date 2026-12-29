module

public import CoreLean.WilsonLoop.Core.StepTermClauses
public import CoreLean.WilsonLoop.Core.StepDensitySplit
public import CoreLean.WilsonLoop.Core.NestedLabels

@[expose] public section

/-!
# The new term of a step belongs to the class of densities

Core, `lem:step-term` and the proof of `thm:step-density`. The new term with the factor of the coupling is a term of a density (`isDensityTerm_newTerm`). Here the other conditions of the class on one
term (`StepFrame.IsStepTerm`) are carried over by a step, and the functional of a region `(Ω_{n+1}, 𝖱, Λ_{n+1})` is that of the new term.

* `CoreTerm.exists_norm_historyFactor_le`: the factor of the coupling is bounded.
* `CoreTerm.integrable_newTerm`: the integrand of the new term is integrable.
* `StepFrame.isStepTerm_newTerm`: the conditions of the class for the new term.
* `StepFrame.isNewSummand_newTerm`: the functional of a region is that of a new term of the class.
-/

open Set Filter MeasureTheory

open scoped Classical Matrix Matrix.Norms.L2Operator Topology ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages

open Cubes CubeGrid Blocks

open DensityTerm.ComponentForm HistoryTests CoreTerm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

/-- **The factor of the coupling is bounded**: it is a continuous function of a gauge field with values in the compact group. -/
theorem CoreTerm.exists_norm_historyFactor_le {m : ℕ} (u : CoreTerm C G m) (a : ℝ) : ∃ B, ∀ x, ‖u.historyFactor a x‖ ≤ B := by
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin 4 => Set.pi Set.univ fun _ : Site C.size => (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_iff_compactSpace.2 inferInstance
  have hc : Continuous fun U : Config N C.size => Complex.exp (a * weightedAction (u.action.cutoff m) U) :=
    Complex.continuous_exp.comp (continuous_const.mul (continuous_weightedAction _))
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨B, fun x => hB _ fun μ _ y _ => u.isGField_backgroundConfig x μ y⟩

section Term

variable {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G} {D D' : DensityCouplings N C} {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k} {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {Ω : t.label.newRegions hk}
  {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx} {hT : T.HasReferenceFamilies} (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ)
  {w : StepWeights (f := f) T (Ω := Ω) (R := R) (Λ :=
      Λ)} {t' : ℝ≥0∞} {Q : Set (t.stepTermField c f T Ω R Λ)} (hm : Measurable
      (t.stepTermIntegrand c f T hT Ω R t' Λ)) (φ : Site C.size → ℝ)
  (Rn : (hj : n + 1 ≤ C.k) → RTermFamily N (C.pi (n + 1) hj)) (Bn : (hj : n + 1 ≤ C.k) → BoundaryFamily N (C.pi (n + 1) hj) (n + 1) t.Pending) (e a : ℝ)

/-- **The integrand of the new term is integrable**, if the function under the operation of the step is. -/
theorem CoreTerm.integrable_newTerm (hI : Integrable (t.stepTermIntegrand c f T hT Ω R t' Λ)
    (t.stepTermMeasure c f T Ω R Λ)) (hQ : ∀ᵐ y ∂t.stepTermMeasure c f T Ω R Λ, y ∈ Q)
    (hw : ∀ y ∈ Q, w.total hΛ y = 0 → t.stepTermIntegrand c f T hT Ω R t' Λ y = 0) : Integrable
        (newTerm hΛ hm φ Rn Bn e a w Q).integrand (newTerm hΛ hm φ Rn Bn e a w Q).measure := by
  have h0 : Integrable (stepNewIntegrand hΛ w hT t' Q) ((t.stepTermMeasure c f T Ω R Λ).withDensity
      fun y => (w.total hΛ y : ℝ≥0∞)) := by
    refine (integrable_withDensity_iff_integrable_smul (w.measurable_total hΛ)).2 (hI.congr ?_)
    filter_upwards [ae_mem_stepNewHistory_of_ne_zero (hT := hT) (t' := t') hQ, hQ] with y h1 h2
    unfold stepNewIntegrand
    by_cases h0 : t.stepTermIntegrand c f T hT Ω R t' Λ y = 0
    · rw [Set.indicator_of_notMem (fun h : y ∈ stepNewHistory hT t' Q => h.1 h0), h0, smul_zero]
    · have h3 : ((w.total hΛ y : ℝ≥0) : ℂ) ≠ 0 := fun h => h0 (hw y h2 (NNReal.coe_eq_zero.1 (Complex.ofReal_eq_zero.1 h)))
      rw [Set.indicator_of_mem (h1 h0), NNReal.smul_def, Complex.real_smul]
      exact (mul_div_cancel₀ _ h3).symm
  let u : CoreTerm C G (n + 1) := stepNewTerm hΛ w (stepNewIntegrand hΛ w hT t' Q)
      (measurable_stepNewIntegrand hΛ w hm) (t.action.extend
      (stepLabel T Ω R Λ) c.collection φ Rn Bn e)
    (stepNewHistory hT t' Q) (measurableSet_stepNewHistory hm)
  obtain ⟨B, hB⟩ := u.exists_norm_historyFactor_le a
  have h1 : AEStronglyMeasurable (u.historyFactor a) u.measure := (u.measurable_historyFactor a).aestronglyMeasurable
  have h2 : Integrable u.integrand u.measure := h0
  exact h2.mul_bdd h1 (ae_of_all _ hB)

end Term

namespace StepFrame

variable {Φ : StepFrame C G} {n : ℕ} {t : CoreTerm C G n} {D D' : DensityCouplings N C} {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k} {T : Φ.c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {Ω : t.label.newRegions hk}
  {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx} {hT : T.HasReferenceFamilies} (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ)
  {w : StepWeights (f := f) T (Ω := Ω) (R := R) (Λ :=
      Λ)} {t' : ℝ≥0∞} {Q : Set (t.stepTermField Φ.c f T Ω R Λ)} (hm : Measurable
      (t.stepTermIntegrand Φ.c f T hT Ω R t' Λ)) (φ : Site C.size → ℝ)
  {Rf Rf' : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)} (Bn : (hj : n + 1 ≤ C.k) → BoundaryFamily N (C.pi (n + 1) hj) (n + 1) t.Pending) (e a : ℝ)

/-- **The new term of a step belongs to the class** (Core, the proof of `thm:step-density`), if it is a term of a density and the new families are defined at the pairs of the constructions. -/
theorem isStepTerm_newTerm {hn₀ : n ≤ Φ.D₀.toSeqDom.k} (ht : Φ.IsStepTerm hn₀ Rf D t) (hf : f.StateLocal) {hk₀ : n + 1 ≤ Φ.D₀.toSeqDom.k} (hR11 : ∀ i ≤ n + 1, 11 ≤ C.R i)
    (hRf : ∀ j (hj : j ≤ C.k), j ≤ n → Rf' j hj = Rf j hj)
    (hI : Integrable (t.stepTermIntegrand Φ.c f T hT Ω R t' Λ) (t.stepTermMeasure Φ.c f T Ω R Λ))
        (hQ : ∀ᵐ y ∂t.stepTermMeasure Φ.c f T Ω R Λ, y ∈ Q)
    (hw : ∀ y ∈ Q, w.total hΛ y = 0 → t.stepTermIntegrand Φ.c f T hT Ω R t' Λ y = 0)
    (hterm : (newTerm hΛ hm φ (Rf' (n + 1)) Bn e a w Q).IsDensityTerm Φ.c D' Φ.Sp)
    (hlay : (newTerm hΛ hm φ (Rf' (n + 1)) Bn e a w Q).HasRegularLayers Φ.c Φ.δd (Φ.layNew (n + 1))) (hle : ∀ l ≤ n + 1, Φ.layNew (n + 1) l ≤ Φ.lay (n + 1) l)
    (hfl : ∀ y ∈ stepNewHistory hT t' Q, t.stepFluct Φ.c f T Ω R Λ y ∈ (t.formation.step hk
        (.ofCascade Ω R Λ) T.hLR).fluctClass G Φ.s Φ.K₁ Φ.K₂)
    (hRdef : ∃ r, ((Rf' (n + 1) hk).castGrid Φ.D₀.size_eq_N0 (stepGrid Φ.D₀.toSeqDom hk₀) rfl).IsDefinedOnJoined (hj := hk₀) r Φ.Q₀ Φ.ρ Φ.roots)
    (hBdef : ∀ X ∈ (stepLabel T Ω R Λ).boundaryDomains (Fin.last n), ∃ lam : ℝ, (lam = 7 / 8 ∨ lam = 1) ∧
      (t.newFamilyData (.ofCascade Ω R Λ) T.hLR (Bn hk) X).IsDefined Φ.D₀ Φ.c Φ.Q₀ Φ.ρ Φ.roots Φ.Da Φ.θmv Φ.τr (Φ.fluct (t.formation.step hk (.ofCascade Ω R Λ) T.hLR)) (stepLabel T Ω R Λ).Ω (n + 1) lam) :
    Φ.IsStepTerm hk₀ Rf' D' (newTerm hΛ hm φ (Rf' (n + 1)) Bn e a w Q) where
  isTerm := hterm
  rTerms_eq j hj h1 hjn := by
    rcases eq_or_ne j (n + 1) with rfl | h
    · exact TermAction.extend_R_self _ _ _ _ _ _ _ hj
    · exact (TermAction.extend_R_of_ne _ _ _ _ _ _ _ h hj).trans ((ht.rTerms_eq j hj h1 (by omega)).trans (hRf j hj (by omega)).symm)
  stateLocal := ⟨_, (stateLocal_stepNewTerm hΛ hf).mulFactor a⟩
  integrable := integrable_newTerm hΛ hm φ _ Bn e a hI hQ hw
  weight_one := rfl
  countable := hasCountableBoundaryTerms_stepNewTerm hΛ Φ.c.collection φ _ Bn e ht.isTerm hR11 ht.countable
  confined := Label.step_confinedRelics _ T.hLR ht.confined
  nested := Label.step_isNested _ T.hLR ht.nested
  axial := fun _ _ => rfl
  regularLayers := hlay.mono (fun _ _ => le_rfl) hle
  fluct_mem := hfl
  rTerms_defined i h1 := by
    obtain ⟨⟨i, hi⟩, X⟩ := i
    rcases eq_or_ne i (n + 1) with rfl | h
    · have e1 : (t.action.extend (stepLabel T Ω R Λ) Φ.c.collection φ (Rf' (n + 1)) Bn e).R (n + 1) hk = Rf' (n + 1) hk := TermAction.extend_R_self _ _ _ _ _ _ _ hk
      exact (congrArg (fun R' : RTermFamily N (C.pi (n + 1) hk) => ∃ r, (R'.castGrid Φ.D₀.size_eq_N0 (stepGrid Φ.D₀.toSeqDom hk₀) rfl).IsDefinedOnJoined (hj := hk₀) r Φ.Q₀ Φ.ρ Φ.roots) e1).mpr hRdef
    · have hlt : i < n + 1 := by omega
      have hi₀ : i ≤ Φ.D₀.toSeqDom.k := (Nat.lt_succ_iff.1 hi).trans hk₀
      have hiC : i ≤ C.k := (Nat.lt_succ_iff.1 hi).trans hk
      have e1 : (t.action.extend (stepLabel T Ω R Λ) Φ.c.collection φ (Rf' (n + 1)) Bn e).R i hiC = t.action.R i hiC := TermAction.extend_R_of_ne _ _ _ _ _ _ _ h hiC
      exact (congrArg (fun R' : RTermFamily N (C.pi i hiC) => ∃ r, (R'.castGrid Φ.D₀.size_eq_N0 (stepGrid Φ.D₀.toSeqDom hi₀) rfl).IsDefinedOnJoined (hj := hi₀) r Φ.Q₀ Φ.ρ Φ.roots) e1).mpr
        (ht.rTerms_defined ⟨⟨i, hlt⟩, X⟩ h1)
  defined := isDefinedOnMoves_stepNewTerm hΛ Φ.c.collection φ _ Bn e (fun _ h => h.1) ht.defined hBdef
  evalFamilies {R₀} _ D₁ hn₁ hΩ := by
    intro lam Ωb r fl p ψ hψ
    have hr : r.1 ∈ t.label.relics := r.2
    have hn : 1 ≤ n := (t.label.relic_scale r.1 hr).1.trans (t.label.relic_scale r.1 hr).2
    have hn₂ : n ≤ D₁.toSeqDom.k := (Nat.le_succ n).trans hn₁
    have h1 := ht.evalFamilies D₁ hn₂ fun l hl => (hΩ l (hl.trans (Nat.le_succ n))).trans (Label.step_Ω_of_ne (.ofCascade Ω R Λ) T.hLR (by omega))
    have key : ∀ W : Finset (Site C.size), W = t.label.support →
        ∀ ψ : PolydiscFamily (PairOn N ((((t.action.cut W).bdFam t.label D₁ hn₂ (.inr ⟨r.1, hr⟩)).onRotations G Ωb ⟨Φ.c.rotationRadius, lam, Φ.c.boundaryFieldRadius⟩).support (t.action.bdIdx t.label D₁ hn₂ (.inr ⟨r.1, hr⟩)).2) ×
            (Site (SequenceAverages.N0 D₁.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ) × (Fin r.1.1 → Form1 N (SequenceAverages.N0 D₁.toSeqDom))),
          EvalFamilyIn Φ.Q₀ Φ.ρ Φ.roots r.1.1 D₁.toSeqDom.Ω (C.toScales.toTorus (t.oldSupport D₁ hn₂ (.inr ⟨r.1, hr⟩) ∩ W))
              (((t.action.cut W).bdFam t.label D₁ hn₂ (.inr ⟨r.1, hr⟩)).onRotations G Ωb ⟨Φ.c.rotationRadius, lam, Φ.c.boundaryFieldRadius⟩ |>.support (t.action.bdIdx t.label D₁ hn₂ (.inr ⟨r.1, hr⟩)).2)
              (((t.action.cut W).bdFam t.label D₁ hn₂ (.inr ⟨r.1, hr⟩)).onRotations G Ωb ⟨Φ.c.rotationRadius, lam, Φ.c.boundaryFieldRadius⟩ |>.domain (t.action.bdIdx t.label D₁ hn₂ (.inr ⟨r.1, hr⟩)).2 fl p) ψ →
            (ψ.map (pullArgs D₁.size_eq_N0 fun x hx => (((t.relicTerm r.1 hr).term.cut W).castGrid_support D₁.size_eq_N0
              (FinerIdx.grid (S := D₁.toSeqDom) hn₂ (t.action.relicIdx t.label D₁ hn₂ ⟨r.1, hr⟩).1) rfl (TermAction.sameCubes_grid D₁ hn₂ (t.action.relicIdx t.label D₁ hn₂ ⟨r.1, hr⟩)) x).2 hx)).map
                (BdArgs.cut (X := (t.relicTerm r.1 hr).term.support {(t.relicTerm r.1 hr).cube})) ∈
              Φ.Sp.relicFamiliesIn r.1.1 W ((t.relicTerm r.1 hr).term.support {(t.relicTerm r.1 hr).cube}) := by
      rintro _ rfl
      exact h1 lam Ωb ⟨r.1, hr⟩ fl p
    exact key _ (Label.step_support _ T.hLR hn) ψ hψ

/-- **The functional of a region is that of a new term of the class** (Core, `lem:step-term`). -/
theorem isNewSummand_newTerm {hn₀ : n ≤ Φ.D₀.toSeqDom.k} (ht : Φ.IsStepTerm hn₀ Rf D t) (hf : f.StateLocal) {hk₀ : n + 1 ≤ Φ.D₀.toSeqDom.k} (hR11 : ∀ i ≤ n + 1, 11 ≤ C.R i)
    (hRf : ∀ j (hj : j ≤ C.k), j ≤ n → Rf' j hj = Rf j hj)
    (hI : Integrable (t.stepTermIntegrand Φ.c f T hT Ω R t' Λ) (t.stepTermMeasure Φ.c f T Ω R Λ))
        (hQ : ∀ᵐ y ∂t.stepTermMeasure Φ.c f T Ω R Λ, y ∈ Q)
    (hw : ∀ y ∈ Q, w.total hΛ y = 0 → t.stepTermIntegrand Φ.c f T hT Ω R t' Λ y = 0)
    (hterm : (newTerm hΛ hm φ (Rf' (n + 1)) Bn e a w Q).IsDensityTerm Φ.c D' Φ.Sp)
    (hlay : (newTerm hΛ hm φ (Rf' (n + 1)) Bn e a w Q).HasRegularLayers Φ.c Φ.δd (Φ.layNew (n + 1))) (hle : ∀ l ≤ n + 1, Φ.layNew (n + 1) l ≤ Φ.lay (n + 1) l)
    (hfl : ∀ y ∈ stepNewHistory hT t' Q, t.stepFluct Φ.c f T Ω R Λ y ∈ (t.formation.step hk
        (.ofCascade Ω R Λ) T.hLR).fluctClass G Φ.s Φ.K₁ Φ.K₂)
    (hRdef : ∃ r, ((Rf' (n + 1) hk).castGrid Φ.D₀.size_eq_N0 (stepGrid Φ.D₀.toSeqDom hk₀) rfl).IsDefinedOnJoined (hj := hk₀) r Φ.Q₀ Φ.ρ Φ.roots)
    (hBdef : ∀ X ∈ (stepLabel T Ω R Λ).boundaryDomains (Fin.last n), ∃ lam : ℝ, (lam = 7 / 8 ∨ lam = 1) ∧
      (t.newFamilyData (.ofCascade Ω R Λ) T.hLR (Bn hk) X).IsDefined Φ.D₀ Φ.c Φ.Q₀ Φ.ρ Φ.roots Φ.Da Φ.θmv Φ.τr (Φ.fluct (t.formation.step hk (.ofCascade Ω R Λ) T.hLR)) (stepLabel T Ω R Λ).Ω (n + 1) lam)
    (hfresh : Φ.HasFreshBoundary hk (newTerm hΛ hm φ (Rf' (n + 1)) Bn e a w Q)) :
    Φ.IsNewSummand hk hk₀ Rf' D' a t (.ofCascade Ω R Λ) fun F =>
      ∫ y, t.stepTermIntegrand Φ.c f T hT Ω R t' Λ y • (F (t.stepTermToBlock Φ.c f T Ω R Λ y) : ℂ)
          ∂t.stepTermMeasure Φ.c f T Ω R Λ :=
  ⟨stepNewTerm hΛ w (stepNewIntegrand hΛ w hT t' Q) (measurable_stepNewIntegrand hΛ w hm)
      (t.action.extend (stepLabel T Ω R Λ) Φ.c.collection φ (Rf' (n + 1)) Bn e)
      (stepNewHistory hT t' Q) (measurableSet_stepNewHistory hm), ⟨T.hLR, rfl⟩, fun F _ _ =>
          (complexIntegral_stepNewTerm hΛ w hm hQ hw fun V => (F V : ℂ)).symm,
    isStepTerm_newTerm hΛ hm φ Bn e a ht hf hR11 hRf hI hQ hw hterm hlay hle hfl hRdef hBdef, hfresh, hlay⟩

end StepFrame

end CoreLean.WilsonLoop

end
