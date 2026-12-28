module

public import CoreLean.WilsonLoop.Core.RegionObjs
public import CoreLean.WilsonLoop.Core.StepBackgroundIn
public import CoreLean.WilsonLoop.Core.StepBackgroundPair
public import CoreLean.WilsonLoop.Core.StepFluctBound
public import CoreLean.WilsonLoop.Core.OuterFieldLink

@[expose] public section

/-!
# The good fields of a step in a region

Core, the proof of `lem:step-term` (`BALABAN_CORE.tex`): at the fields of the new term at which the weights do not vanish, the old term has a field in its history, the fluctuation fields lie in the class
`𝔉` of the new formation, and the outer variable and the boundary field have the bounds of the tests.

* `IsRegionStep`: the hypotheses on the step in a region.
* `IsRegionStep.hasOldField`, `fluct_mem`, `outer_le`, `boundaryFields_lt`, `covariant_mem`, `boundaryField_lt`: these facts.
-/

open Set Filter MeasureTheory

open scoped Classical Matrix Matrix.Norms.L2Operator Topology ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks
open DensityTerm.ComponentForm HistoryTests CoreTerm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

section Notation

set_option quotPrecheck false in
set_option hygiene false in
local notation "S₀" => refStep T Ω R Λ
set_option quotPrecheck false in
set_option hygiene false in
local notation "ℓn" => stepLabel T Ω R Λ
set_option quotPrecheck false in
set_option hygiene false in
local notation "eN" => (stepLabel T Ω R Λ).toDomainSeq.size_eq_N0
set_option quotPrecheck false in
set_option hygiene false in
local notation "kR" => C.R (n + 1) / 8 + 1
set_option quotPrecheck false in
set_option hygiene false in
local notation "Sbn" => (t.formation.step hk (.ofCascade Ω R Λ) T.hLR).boundaryBonds


variable {Φ : StepFrame C G} {𝒲 : StepWorld Φ} {n : ℕ} {hk : n < C.k} {Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)} {D : DensityCouplings N C} {t : CoreTerm C G n} {f : t.ComponentForm}
  {T : Φ.c.historyTests.StepIdentitySetting 𝒲.O Φ.c.minimiser Φ.c.hr Φ.c.hG Φ.c.eMc t.label hk}
  {t' : ℝ≥0∞} {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx}

set_option quotPrecheck false in
set_option hygiene false in
local notation "𝒮" => fun y : goodFields f hT Ω R Λ t' Q => fieldStep hT y.1

/-- **The hypotheses on the step of a density term in a region**: those of the splitting of the term (`exists_splitSetting`), at the regions `Ω`, `R`, `Λ`. -/
structure IsRegionStep (𝒲 : StepWorld Φ) (D : DensityCouplings N C) {t : CoreTerm C G n} (f : t.ComponentForm) (T : Φ.c.historyTests.StepIdentitySetting 𝒲.O Φ.c.minimiser Φ.c.hr Φ.c.hG Φ.c.eMc t.label hk)
    (t' : ℝ≥0∞) (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx) (Λ : Finset (C.r (n + 1) hk).Idx) : Prop where
  stateLocal : f.StateLocal
  split : StepFrame.IsSplitSetting Φ.c D f T 𝒲.B t'
  support : (stepLabel T Ω R Λ).supportPlus ⊆ (T.W Ω).sites
  le_a₁v : Φ.c.historyTests.newDataConstant T.ε ≤ Φ.c.cubeTest.a₁v
  le_cb : Φ.c.historyTests.newDataConstant T.ε ≤ 𝒲.cb
  le_cs : Φ.c.historyTests.newDataConstant T.ε ≤ 𝒲.cs
  le_zero : n = 0 → Φ.c.historyTests.newDataConstant T.ε ≤ Φ.δd 0
  R_sub : R ⊆ t.label.regionInnerCubes Ω
  g_eq : T.g = Φ.s.g n
  threshold : t' ≤ ENNReal.ofReal (Φ.K₁ * Φ.s.ϑ n)
  domain : T.ΩD Ω = (stepLabel T Ω R Λ).toDomainSeq.toSeqDom.collarDomain
  newΛ_eq : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ
  Λ_sub : Λ ⊆ C.cascadeStart hk Ω R

namespace IsRegionStep

variable {hn₀ : n ≤ Φ.D₀.toSeqDom.k} (h : IsRegionStep 𝒲 D f T t' Ω R Λ)

include h in
theorem Λ_sub_shrink : Λ ⊆ shrink 1 (Ω : Finset (C.r (n + 1) hk).Idx) :=
  (h.Λ_sub.trans CubeSystem.cascadeStart_subset_shrink_two).trans (shrink_anti_left (by omega) _)

include h in
/-- The region lies in the start of the cascade of the choice of the step. -/
theorem Λ_sub_choice : Λ ⊆ C.cascadeStart hk (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).region (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).R :=
  (Label.StepChoice.ofCascade_R_of_subset (Λ := Λ) h.R_sub).symm ▸ h.Λ_sub

variable {Q : Set (t.stepTermField Φ.c f T Ω R Λ)} (hQ : ∀ y ∈ Q, ∀ᵐ Ain, (y, Ain) ∉ badInner f h.split.reference Ω R Λ) (y : goodFields f h.split.reference Ω R Λ t' Q)

include hQ in
/-- **A good field has a field of the old term.** -/
theorem hasOldField : HasOldField h.split.reference y.1 :=
  hasOldField_of_ae h.split.isBoundaryChange h.split.numbers (h.split.outer Ω) h.R_sub h.split.threshold (ENNReal.toReal_pos_iff.1 (𝒲.thr_small n hk).1).1 h.split.threshold_le h.Λ_sub
    y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1 y.2.2.2.2.2.2 (hQ y.1 y.2.1)

include hQ in
/-- **The background on the support of a good field is critical** on the support of the new label. -/
theorem isLayerCritical_supportBackground (ht : Φ.IsStepTerm hn₀ Rf D t) :
    IsLayerCritical Φ.c.hG (stepLabel T Ω R Λ).toDomainSeq.toSeqDom Φ.αr (n + 1)
      (Site.cast (stepLabel T Ω R Λ).toDomainSeq.size_eq_N0 '' ((stepLabel T Ω R Λ).supportPlus : Set (Site C.size)))
      ((fieldStep h.split.reference y.1).supportBackground.toConfig.cast (stepLabel T Ω R Λ).toDomainSeq.size_eq_N0) :=
  CoreLean.WilsonLoop.isLayerCritical_supportBackground (Λ := Λ) h.split ht h.stateLocal h.R_sub h.support h.le_a₁v h.le_cb h.le_zero (h.hasOldField hQ y)

include hQ in
/-- The fluctuation fields have their values in `𝔤`. -/
theorem fluct_mem_lie (ht : Φ.IsStepTerm hn₀ Rf D t) (i : ℕ) (μ : Fin 4) (x : Site C.size) : t.stepFluct Φ.c f T Ω R Λ y.1 i μ x ∈ G.lie := by
  obtain ⟨x, hx, hx'⟩ := exists_fluct_stepTermBase h.stateLocal h.split.isBoundaryChange h.split.numbers (h.split.outer Ω) h.R_sub h.split.threshold (h.hasOldField hQ y)
  exact stepFluct_mem_lie y.1 (hx' ▸ ht.isTerm.fluct_mem x hx) i μ _

include hQ in
/-- **The fluctuation fields lie in the class** `𝔉` of the new formation. -/
theorem fluct_mem_class (ht : Φ.IsStepTerm hn₀ Rf D t) : t.stepFluct Φ.c f T Ω R Λ y.1 ∈ (t.formation.step hk (.ofCascade Ω R Λ) T.hLR).fluctClass G Φ.s Φ.K₁ Φ.K₂ :=
  stepFluct_mem_fluctClass h.stateLocal h.newΛ_eq h.split.isBoundaryChange h.split.numbers (h.split.outer Ω) h.R_sub h.split.threshold ht.fluct_mem h.g_eq (𝒲.split n hk).hyp.g_pos
    (𝒲.split n hk).region_nonneg h.threshold (𝒲.split n hk).outer_le (h.hasOldField hQ y) y.2.2.1 y.2.2.2.2.2.1

include hQ in
/-- The same on the lattice of the step. -/
theorem fluct_mem (ht : Φ.IsStepTerm hn₀ Rf D t) : (fun l => Form1.cast eN (t.stepFluct Φ.c f T Ω R Λ y.1 l)) ∈ Φ.fluct (t.formation.step hk (.ofCascade Ω R Λ) T.hLR) :=
  have hcast : ∀ {m : ℕ} (e : C.size = m) (e' : m = C.size) (A : Form1 N C.size), Form1.cast e' (Form1.cast e A) = A := by rintro _ rfl _ A; rfl
  show (fun l => Form1.cast Φ.D₀.size_eq_N0.symm (Form1.cast eN (t.stepFluct Φ.c f T Ω R Λ y.1 l))) ∈ (t.formation.step hk (.ofCascade Ω R Λ) T.hLR).fluctClass G Φ.s Φ.K₁ Φ.K₂ from
    Set.mem_of_eq_of_mem (funext fun l => hcast eN Φ.D₀.size_eq_N0.symm (t.stepFluct Φ.c f T Ω R Λ y.1 l)) (h.fluct_mem_class hQ y ht)

/-- **The bounds of the outer variable.** -/
theorem outer_le (u : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ) :
    Φ.s.g n * ‖GaugeGroup.LieSpace.val (stepTermAout y.1 u)‖ < 1 / 64 ∧ ‖GaugeGroup.LieSpace.val (stepTermAout y.1 u)‖ ≤ Φ.K₂ * (Φ.s.ϑ n / Φ.s.g n) := by
  have hg0 := (𝒲.split n hk).hyp.g_pos
  have k := (T.componentFibre h.split.reference f (stepTermFibre y.1)).outer_bounds h.split.isBoundaryChange h.split.numbers (h.split.outer Ω) (h.g_eq.symm ▸ hg0) y.2.2.1.1 y.2.2.1.2.1 y.2.2.1.2.2 y.2.2.2.2.2.1 u
  have e : (T.componentFibre h.split.reference f (stepTermFibre y.1)).g = Φ.s.g n := h.g_eq
  rw [e] at k
  refine ⟨k.1, ?_⟩
  rw [← mul_div_assoc, le_div_iff₀ hg0, mul_comm]
  exact k.2.1.trans (𝒲.split n hk).outer_le

include hQ in
/-- **The boundary fields of the new label** at the background of a good field have their values in `𝔤`, and they are smaller than half the radius of the class. -/
theorem boundaryFields_lt (ht : Φ.IsStepTerm hn₀ Rf D t) (i : ℕ) (μ : Fin 4) (x : Site C.size) :
    (t.formation.step hk (.ofCascade Ω R Λ) T.hLR).boundaryFields Φ.c.boundaryParams (fieldStep h.split.reference y.1).background i μ x ∈ G.lie ∧
      (1 ≤ i → i ≤ C.k → ‖(t.formation.step hk (.ofCascade Ω R Λ) T.hLR).boundaryFields Φ.c.boundaryParams (fieldStep h.split.reference y.1).background i μ x‖ < Φ.c.boundaryFieldRadius i / 2) := by
  have h1 := boundaryFields_fieldStep (hT := h.split.reference) 𝒲.isBoundaryField ht.isTerm h.stateLocal h.split.isBoundaryChange h.split.numbers (h.split.outer Ω) h.R_sub h.split.threshold h.le_cb
    (𝒲.oldTests₀ ((Nat.zero_le n).trans_lt hk)) 𝒲.ε₀_le 𝒲.R50 (h.hasOldField hQ y) i μ x
  by_cases hx : (μ, x) ∈ Sbn i
  · exact ⟨(h1 hx).1, fun hi hi' => (h1 hx).2.1.trans_lt (𝒲.field_lt i hi hi')⟩
  · rw [Label.Formation.boundaryFields_eq_zero_of_notMem _ _ hx, norm_zero]
    exact ⟨G.zero_mem_lie, fun hi hi' => half_pos (𝒲.pn.field_mem i hi hi').1⟩

include hQ in
/-- **The averages of the background of the step** are close to the localised fields of the old label, at the bonds of its boundary fields. -/
theorem localFields_close (ht : Φ.IsStepTerm hn₀ Rf D t) {m : ℕ} (hm : m < n) {μ : Fin 4} {x : Site C.size} (hx : (μ, x) ∈ t.formation.boundaryBonds (m + 1)) :
    ‖(((fieldAverage C.toScales Φ.c.boundaryParams.hr m (hm.le.trans hk.le) (fieldStep h.split.reference y.1).background μ ((C.cells m (hm.le.trans hk.le)).cubeOf x) *
      (t.formation.localFields Φ.c.boundaryParams (fieldStep h.split.reference y.1).background (m + 1) μ x)⁻¹ : G.carrier) :
        (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1 := by
  have h1 := boundaryFields_fieldStep (hT := h.split.reference) 𝒲.isBoundaryField ht.isTerm h.stateLocal h.split.isBoundaryChange h.split.numbers (h.split.outer Ω) h.R_sub h.split.threshold h.le_cb
    (𝒲.oldTests₀ ((Nat.zero_le n).trans_lt hk)) 𝒲.ε₀_le 𝒲.R50 (h.hasOldField hQ y) (m + 1) μ x
  have hne : m + 1 ≠ n + 1 := fun e => hm.ne (Nat.succ_injective e)
  have e1 : (t.formation.step hk (.ofCascade Ω R Λ) T.hLR).localFields Φ.c.boundaryParams (fieldStep h.split.reference y.1).background (m + 1) =
      t.formation.localFields Φ.c.boundaryParams (fieldStep h.split.reference y.1).background (m + 1) := Function.update_of_ne hne ..
  have h2 := (h1 (by rw [Label.Formation.boundaryBonds_step_of_ne _ hk _ T.hLR hne]; exact hx)).2.2 m (Nat.succ_le_of_lt (hm.trans hk)) rfl
  rw [e1] at h2
  exact h2

include hQ in
/-- The boundary field of the step has its values in `𝔤`. -/
theorem covariant_mem (ht : Φ.IsStepTerm hn₀ Rf D t) (b : Fin 4 × Site (C.cellNum n)) (hb : b ∈ (fieldStep h.split.reference y.1).boundaryBonds) :
    (stepLabel T Ω R Λ).toDomainSeq.covariantBoundaryField (fieldStep h.split.reference y.1).P.toBoundaryNumbers ((stepLabel T Ω R Λ).boundaryRegion n) n hk (fieldStep h.split.reference y.1).background b ∈ G.lie := by
  have h1 := (h.boundaryFields_lt hQ y ht (n + 1) b.1 ((C.cells n hk.le).centre b.2)).1
  rw [Label.Formation.boundaryFields_step_self] at h1
  exact Set.mem_of_eq_of_mem (Label.stepBoundaryField_fineBond (P := (fieldStep h.split.reference y.1).P) (F := (fieldStep h.split.reference y.1).background) hb).symm h1

include hQ in
/-- **The boundary field of the step** is smaller than half the radius of the class. -/
theorem boundaryField_lt (ht : Φ.IsStepTerm hn₀ Rf D t) (b : Fin 4 × Site (C.cellNum n)) : ‖GaugeGroup.LieSpace.val ((fieldStep h.split.reference y.1).boundaryField b)‖ < Φ.c.boundaryFieldRadius (n + 1) / 2 := by
  have h1 := (h.boundaryFields_lt hQ y ht (n + 1) b.1 ((C.cells n hk.le).centre b.2)).2 (Nat.succ_pos n) hk
  rw [Label.Formation.boundaryFields_step_self] at h1
  exact (congrArg norm ((fieldStep h.split.reference y.1).stepBoundaryField_eq_val (h.covariant_mem hQ y ht) b)).symm.trans_lt h1

end IsRegionStep

end Notation

end CoreLean.WilsonLoop

end
