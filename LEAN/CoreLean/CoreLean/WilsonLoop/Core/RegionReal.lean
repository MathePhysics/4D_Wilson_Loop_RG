module

public import CoreLean.WilsonLoop.Core.RegionFields
public import CoreLean.WilsonLoop.Core.StepBoundaryFamily
public import CoreLean.WilsonLoop.Core.StepTermPositive

@[expose] public section

/-!
# The exponent of the old term at the background of the step is real

Core, the proof of `thm:step-density`: at a good field the background of the step lies in the domains of all terms of the old action, and these are real at the real arguments of their domains.

* `IsRegionStep.backgroundIn_old`: the background of the step lies in the domains of the terms of the old action.
* `IsRegionStep.im_exponentAt`: **the exponent of the old term at the background of the step is real.**
-/

open Set Filter MeasureTheory

open scoped Classical Matrix Matrix.Norms.L2Operator Topology ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge
  RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump

open Cubes CubeGrid Blocks

open DensityTerm.ComponentForm HistoryTests CoreTerm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {Φ : StepFrame C G} {𝒲 : StepWorld Φ} {n : ℕ} {hk : n < C.k} {Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)}
  {D : DensityCouplings N C} {t : CoreTerm C G n} {f : t.ComponentForm} {T : Φ.c.historyTests.StepIdentitySetting 𝒲.O Φ.c.minimiser Φ.c.hr Φ.c.hG Φ.c.eMc t.label hk} {t' : ℝ≥0∞} {Ω : t.label.newRegions hk}
  {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx}

namespace IsRegionStep

variable {hn₀ : n ≤ Φ.D₀.toSeqDom.k} (h : IsRegionStep 𝒲 D f T t' Ω R Λ) {Q : Set (t.stepTermField Φ.c f T Ω R Λ)}
  (hQ : ∀ y ∈ Q, ∀ᵐ Ain, (y, Ain) ∉ badInner f h.split.reference Ω R Λ) (y : goodFields f h.split.reference Ω R Λ t' Q)

include hQ in
/-- The boundary fields of the old term at the background of the step have values in `𝔤` and the bounds of the class. -/
theorem boundaryFields_old_lt (ht : Φ.IsStepTerm hn₀ Rf D t) (i : ℕ) (μ : Fin 4) (x : Site C.size) :
    t.formation.boundaryFields Φ.c.boundaryParams (fieldStep h.split.reference y.1).background i μ x ∈ G.lie ∧
      (1 ≤ i → i ≤ C.k → ‖t.formation.boundaryFields Φ.c.boundaryParams (fieldStep h.split.reference y.1).background i μ x‖ < Φ.c.boundaryFieldRadius i / 2) := by
  by_cases hi : i = n + 1
  · have h1 : t.formation.boundaryFields Φ.c.boundaryParams (fieldStep h.split.reference y.1).background i μ x = 0 :=
      Label.Formation.boundaryFields_eq_zero_of_notMem _ _ (by rw [Label.Formation.boundaryBonds_of_lt _ (by omega)]; exact Set.notMem_empty _)
    rw [h1, norm_zero]
    exact ⟨G.zero_mem_lie, fun h1 h2 => half_pos (𝒲.pn.field_mem i h1 h2).1⟩
  · have h1 := h.boundaryFields_lt hQ y ht i μ x
    rwa [Label.Formation.boundaryFields_step_of_ne _ _ _ _ _ hi] at h1

include hQ in
/-- **The background of the step lies in the domains of the terms of the old action.** -/
theorem backgroundIn_old (ht : Φ.IsStepTerm hn₀ Rf D t) :
    t.action.BackgroundIn t.label (C.spacing 0) Φ.c.hG (Φ.Sp.regularPairs Φ.c) Φ.Sp.derived (fieldStep h.split.reference y.1).background.toConfig (t.fluct (t.stepTermBase Φ.c f T Ω R Λ y.1))
      (t.pending (t.stepTermBase Φ.c f T Ω R Λ y.1)) (t.formation.boundaryFields Φ.c.boundaryParams (fieldStep h.split.reference y.1).background) := by
  have hyo := h.hasOldField hQ y
  have hj : ∀ j : Fin n, (j : ℕ) + 1 ≠ n + 1 := fun j => by have := j.isLt; omega
  have eΛ : ∀ j : Fin n, (stepLabel T Ω R Λ).Λ (j + 1) = t.label.Λ (j + 1) := fun j => Label.step_Λ_of_ne _ _ (hj j)
  have eΛi : ∀ j : Fin n, (stepLabel T Ω R Λ).innerΛ (j + 1) (t.label.succ_le_k j) = t.label.innerΛ (j + 1) (t.label.succ_le_k j) := fun j => Label.step_innerΛ_of_ne _ _ _ (hj j)
  -- the fluctuation field of the base point
  obtain ⟨x, hx, hx'⟩ := exists_fluct_stepTermBase h.stateLocal h.split.isBoundaryChange h.split.numbers (h.split.outer Ω) h.R_sub h.split.threshold hyo
  have hF : (fun l => Form1.cast Φ.D₀.size_eq_N0 (t.fluct (t.stepTermBase Φ.c f T Ω R Λ y.1) l)) ∈ Φ.fluct t.formation := by
    have hcast : ∀ {m : ℕ} (e : C.size = m) (e' : m = C.size) (A : Form1 N C.size), Form1.cast e' (Form1.cast e A) = A := by rintro _ rfl _ A; rfl
    exact show (fun l => Form1.cast Φ.D₀.size_eq_N0.symm (Form1.cast Φ.D₀.size_eq_N0 (t.fluct (t.stepTermBase Φ.c f T Ω R Λ y.1) l))) ∈ t.formation.fluctClass G Φ.s Φ.K₁ Φ.K₂ from
      Set.mem_of_eq_of_mem (funext fun l => hcast _ _ _) (hx' ▸ ht.fluct_mem x hx)
  have hFl : ∀ l μ z, t.fluct (t.stepTermBase Φ.c f T Ω R Λ y.1) l μ z ∈ G.lie := hx' ▸ ht.isTerm.fluct_mem x hx
  -- the boundary terms and the relic terms, which occur only for `1 ≤ n`
  have hB := fun h1 : 1 ≤ n => ht.defined.background_mem (U := (fieldStep h.split.reference y.1).background.toConfig) (F := t.fluct (t.stepTermBase Φ.c f T Ω R Λ y.1))
    (h := t.formation.boundaryFields Φ.c.boundaryParams (fieldStep h.split.reference y.1).background) (Ω := (stepLabel T Ω R Λ).toDomainSeq.toSeqDom.Ω) (fun j => ht.isTerm.boundary_readsOn j) ht.isTerm.relic_readsOn
    𝒲.pn.θmv_nonneg (fun m => (Φ.c.collection.ρ₂_pos m).le) (fun m h1 hm => (𝒲.pn.rotation_mem m h1 (hm.trans hk.le)).1.le) hF hFl (t.pending (t.stepTermBase Φ.c f T Ω R Λ y.1))
    (fun l hl => congrArg C.toScales.toTorus (Label.step_Ω_of_ne (.ofCascade Ω R Λ) T.hLR (by omega)))
    (fun l h1 hl μ z => ⟨(h.boundaryFields_old_lt hQ y ht l μ z).1, (h.boundaryFields_old_lt hQ y ht l μ z).2 h1 (hl.trans hk.le)⟩)
    (fun j hj A => by
      have h2 := (strict_fieldStep_below (Λ := Λ) h.split ht h.stateLocal h.R_sub h.support h.le_a₁v h.le_cb h.le_zero hyo (hj.trans n.le_succ) A).1
      rw [Label.step_support _ _ h1] at h2
      exact ⟨_, h2⟩)
    (fun j hj A Zs => by
      have h2 := (strict_fieldStep_below (Λ := Λ) h.split ht h.stateLocal h.R_sub h.support h.le_a₁v h.le_cb h.le_zero hyo (hj.trans n.le_succ) A).2 n Zs
      rwa [Label.step_support _ _ h1] at h2)
    (by
      have h2 := (isRegularIn_fieldStep (Λ := Λ) h.split ht h.stateLocal h.R_sub h.support h.le_a₁v h.le_cb h.le_zero hyo).mono n.le_succ (fun _ _ => subset_rfl) subset_rfl
      rwa [Label.step_supportPlus _ _ h1] at h2)
  rw [show ((C.spacing 0 : ℝ) : ℂ) = aC Φ.D₀.toSeqDom from (congrArg _ Φ.D₀.a0_toSeqDom).symm]
  refine ⟨fun j X _ hXΛ V hV => mem_regular_derived_fieldStep h.split ht h.stateLocal h.R_sub h.support h.le_a₁v h.le_cb h.le_zero hyo (Nat.succ_pos _) (Nat.succ_le_succ j.2.le) _ X (hXΛ.trans (eΛ j).superset) hV,
    fun j X hX V hV => ?_, fun j => (hB (Nat.one_le_of_lt j.2)).1 j, fun r hr => (hB ((t.label.relic_scale r hr).1.trans (t.label.relic_scale r hr).2)).2 r hr⟩
  obtain ⟨hXd, hXΛ, -⟩ := Finset.mem_filter.1 hX
  obtain rfl | rfl := hV
  · obtain ⟨r, hr⟩ := ht.rTerms_defined ⟨j.succ, ∅⟩ (Nat.succ_pos _)
    exact mem_rTerm_fieldStep (Ro := t.rFamily j) h.split ht h.stateLocal h.R_sub h.support h.le_a₁v h.le_cb h.le_zero hyo (Nat.succ_pos _) (Nat.succ_le_succ j.2.le) (RTermFamily.IsDefinedOnJoined.deep Φ.D₀ (t.label.succ_le_k j) hr)
      (by rcases (ht.isTerm.rTerm j).width_eq with h | h <;> omega) (Cubes.mem_domains.1 hXd) (hXΛ.trans (eΛi j).superset)
  · rw [PairOn.ofCurrent_one]
    exact (ht.isTerm.rTerm j).trivial_mem X hXd

include hQ in
/-- **The exponent of the old term at the background of the step is real.** -/
theorem im_exponentAt (ht : Φ.IsStepTerm hn₀ Rf D t) (hD : D.IsRealOnReal G (Φ.Sp.regularPairs Φ.c) Φ.Sp.derived n) :
    (t.exponentAt Φ.c D (f.fibrePoint (stepTermFibre y.1) 1) (fieldStep h.split.reference y.1).background).im = 0 := by
  have hb := h.backgroundIn_old hQ y ht
  have ha : ((C.spacing 0 : ℝ) : ℂ).im = 0 := Complex.ofReal_im _
  have hU : LatticeKappa.IsGField G (fieldStep h.split.reference y.1).background.toConfig := GField.isGField_toConfig _
  obtain ⟨x, hx, hx'⟩ := exists_fluct_stepTermBase h.stateLocal h.split.isBoundaryChange h.split.numbers (h.split.outer Ω) h.R_sub h.split.threshold (h.hasOldField hQ y)
  have hFl : ∀ l μ z, t.fluct (t.stepTermBase Φ.c f T Ω R Λ y.1) l μ z ∈ G.lie := hx' ▸ ht.isTerm.fluct_mem x hx
  have hh := fun i μ z => (h.boundaryFields_old_lt hQ y ht i μ z).1
  exact (Complex.add_im _ _).trans ((congrArg₂ (· + ·) (TermAction.im_eval_eq_zero hD ht.isTerm.real ha hU hFl hh hb) (TermAction.im_relicPart_eq_zero ht.isTerm.real ha hU hFl hh hb.relic)).trans (add_zero _))

end IsRegionStep

end CoreLean.WilsonLoop

end
