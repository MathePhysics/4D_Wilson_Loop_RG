module

public import CoreLean.WilsonLoop.Core.BoundaryClauseStep
public import CoreLean.WilsonLoop.Core.StepNewAction
public import CoreLean.WilsonLoop.Core.DensityAxialBackground

@[expose] public section

/-!
# The clauses of the new term of a step

Core (`BALABAN_CORE.tex`), the proof of `thm:step-density`: the new term is a term of a density of the order `n + 1`. The clauses at the scales `j ≤ n`, on the relic terms, the state, and the history are
carried over from the old term; those on the terms of the scale `n + 1` are the hypotheses `LastClauses`.

* `HasLargerSpaces`: the spaces of the pairs of several scales of a label lie in those of its step.
* `LastClauses`: the clauses on the families of the scale `n + 1`.
* `isDensityTerm_stepNewTerm`: **the new term, with the factor of the coupling, is a term of a density.**
-/

open Finset MeasureTheory
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace
open DensityTerm.ComponentForm HistoryTests

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G}
  {D D' : DensityCouplings N C} {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k} {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {Ω : t.label.newRegions hk}
  {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx}

/-- **The spaces of the pairs of several scales of a label lie in those of its step** (`layerPairSpace_subset_of_eq`). -/
def DensitySpaces.HasLargerSpaces (Sp : DensitySpaces N C) : Prop :=
  ∀ (j : ℕ) (Ω Ω' : ℕ → Finset (Site C.size)), (∀ l ≤ j, Ω l = Ω' l) → Ω (j + 1) ⊆ Ω' (j + 1) → ∀ Y a₀ a₁, Sp.layerPairs j Ω Y a₀ a₁ ⊆ Sp.layerPairs j Ω' Y a₀ a₁

namespace CoreTerm

/-- **The clauses on the families of the last scale** of a term of the order `n + 1`. -/
structure LastClauses (c : DensityConstants C G) (Sp : DensitySpaces N C) (u : CoreTerm C G (n + 1)) : Prop where
  cutoff : u.label.IsCutoff (n + 1) u.label.ord_le (u.action.cutoff (n + 1))
  rTerm : (u.rFamily (Fin.last n)).IsBounded G (fun X ↦ Sp.pairs (n + 1) ((u.rFamily (Fin.last n)).sites X) (c.fR * c.α₀ (n + 1)) (c.fR * c.α₁ (n + 1)))
    (C.r (n + 1) u.label.ord_le) (c.ϱ (n + 1)) c.κ
  rTerm_open : (u.rFamily (Fin.last n)).HasOpenDomains G
  boundary : ∃ ρ : BoundaryRadii, (u.bFamily (Fin.last n)).IsBounded G (u.label.boundaryDomains (Fin.last n))
      (fun X ↦ Sp.layerPairsIn (n + 1) u.label.Ω (fun i ↦ c.fR * c.α₀ i) (fun i ↦ c.fR * c.α₁ i) u.label.support ((u.bFamily (Fin.last n)).support X))
      (u.label.rotationLayers (n + 1) u.label.ord_le) ρ (u.label.boundaryGeometry (n + 1) u.label.ord_le) u.formation.boundaryBonds (u.boundaryRotations c ρ (Fin.last n)) c.B₀ c.κ ∧
    (∀ X ∈ u.label.boundaryDomains (Fin.last n), ∀ F p, ∀ s ∈ (u.bFamily (Fin.last n)).domain X F p, s.2.1 ∈ u.boundaryRotations c ρ (Fin.last n) X) ∧
    (u.bFamily (Fin.last n)).HasOpenDomains G (u.label.boundaryDomains (Fin.last n)) (u.label.rotationLayers (n + 1) u.label.ord_le) ρ (u.label.boundaryGeometry (n + 1) u.label.ord_le)
      u.formation.boundaryBonds (u.boundaryRotations c ρ (Fin.last n)) ∧ ρ.rotation = c.rotationRadius ∧ ρ.field = c.boundaryFieldRadius
  boundary_pending : ∀ X ∈ u.label.boundaryDomains (Fin.last n), ¬ (u.bFamily (Fin.last n)).PendingFree X →
    (u.label.nearRelics (n + 1) ((C.pi (n + 1) u.label.ord_le).unionSites (Cubes.enlargeIter (u.bFamily (Fin.last n)).width X))).Nonempty
  boundary_readsOn : (u.bFamily (Fin.last n)).ReadsOn (u.label.boundaryDomains (Fin.last n)) u.label.support
  boundary_rotated : (u.bFamily (Fin.last n)).ReadsRotatedFields G (u.label.boundaryDomains (Fin.last n))
    fun X ↦ (u.label.nearRelics (n + 1) ((C.pi (n + 1) u.label.ord_le).unionSites (Cubes.enlargeIter (u.bFamily (Fin.last n)).width X))).biUnion C.relicAnchors
  boundary_collected : ∀ (j : Fin (n + 1)) (h : c.collection.collectScale C ((j : ℕ) + 1) = n + 1), ∀ X ∈ Cubes.domains (C.pi (j + 1) (u.label.succ_le_k j)).num,
    (C.pi (j + 1) (u.label.succ_le_k j)).unionSites X ⊆ u.label.innerΛ (j + 1) (u.label.succ_le_k j) →
      ∀ Xh ∈ u.label.boundaryDomains (Fin.last n), (C.pi (n + 1) u.label.ord_le).unionSites Xh = u.label.collectSites c.collection h.le X →
        ¬ (C.pi (n + 1) u.label.ord_le).unionSites Xh ⊆ u.label.innerΛ (n + 1) u.label.ord_le → ∀ F p, ∀ s ∈ (u.bFamily (Fin.last n)).domain Xh F p,
          ∃ hX : (u.rFamily j).sites X ⊆ (u.bFamily (Fin.last n)).support Xh, s.1.restrict hX ∈ (u.rFamily j).domain X
  rTerm_real : (u.rFamily (Fin.last n)).IsRealOnReal G
  boundary_real : (u.bFamily (Fin.last n)).IsRealOnReal G

variable {hT : T.HasReferenceFamilies} (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ) {w : StepWeights (f := f) T (Ω := Ω) (R := R) (Λ := Λ)}
  {t' : ℝ≥0∞} {Q : Set (t.stepTermField c f T Ω R Λ)} (hm : Measurable (t.stepTermIntegrand c f T hT
      Ω R t' Λ)) (φ : Site C.size → ℝ)
  (Rn : (hj : n + 1 ≤ C.k) → RTermFamily N (C.pi (n + 1) hj)) (Bn : (hj : n + 1 ≤ C.k) → BoundaryFamily N (C.pi (n + 1) hj) (n + 1) t.Pending) (e a : ℝ)

/-- **The new term of a step with the factor of the coupling** (Core, the proof of `thm:step-density`). -/
abbrev newTerm (w : StepWeights (f := f) T (Ω := Ω) (R := R) (Λ := Λ)) (Q : Set (t.stepTermField c f T Ω R Λ)) : CoreTerm C G (n + 1) :=
  (stepNewTerm hΛ w (stepNewIntegrand hΛ w hT t' Q) (measurable_stepNewIntegrand hΛ w hm)
      (t.action.extend (stepLabel T Ω R Λ) c.collection φ Rn Bn e)
    (stepNewHistory hT t' Q) (measurableSet_stepNewHistory hm)).mulFactor a

/-- The component form of a term is one of the term multiplied by a factor. -/
def _root_.CoreLean.WilsonLoop.DensityTerm.ComponentForm.mulFactor {m : ℕ} {u : CoreTerm C G m} (f : u.ComponentForm) (a : ℝ) : (u.mulFactor a).ComponentForm := { f with }

theorem _root_.CoreLean.WilsonLoop.DensityTerm.ComponentForm.StateLocal.mulFactor {m : ℕ} {u : CoreTerm C G m} {f : u.ComponentForm} (hf : f.StateLocal) (a : ℝ) : (f.mulFactor a).StateLocal :=
  ⟨hf.data_eq, hf.data_congr, hf.fluct_eq, hf.pending_eq⟩

/-- The fluctuation fields of the old term at a field over which there is a field of the old term are those of a field of the history of the old term. -/
theorem exists_fluct_stepTermBase (hf : f.StateLocal) {B : BoundaryChangeConstants} (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hN : c.historyTests.BoundaryChangeNumbers B O n T.ε)
    (hΛn : t.label.stepOuter Ω ⊆ (T.W Ω).sites) (hR : R ⊆ t.label.regionInnerCubes Ω) (hϑ : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius O n))
    {y : t.stepTermField c f T Ω R Λ} (hy : HasOldField hT y) : ∃ x ∈ t.history, t.fluct x = t.fluct (t.stepTermBase c f T Ω R Λ y) := by
  obtain ⟨-, -, A, -, V, -, -, -, hx, -⟩ := hy
  exact ⟨_, hx, hf.fluct_eq _ _ ((congrArg Prod.snd (f.split_fibrePoint _ _)).trans (congrArg Prod.snd (f.split_fibrePoint (stepTermFibre y) 1)).symm)⟩

/-- **The background of the new term is a minimal configuration** on `W⁺` of the new label. -/
theorem isMinimal_background_stepTermData (hW : (stepLabel T Ω R Λ).supportPlus ⊆ (T.W Ω).sites) (hε : c.historyTests.newDataConstant T.ε ≤ c.cubeTest.a₁v)
    {y : t.stepTermField c f T Ω R Λ} (hy : stepTermW y ∈ (T.componentFibre hT f (stepTermFibre y)).regularSet Ω (stepTermVout y)) :
    IsMinimal c.cubeTest.hr (stepLabel T Ω R Λ).toDomainSeq (stepLabel T Ω R Λ).supportPlus c.cubeTest.hG c.cubeTest.a₀v (t.stepTermData c f T Ω R Λ y)
      ((stepLabel T Ω R Λ).background c.cubeTest c.historyTests.𝔱 (t.stepTermData c f T Ω R Λ y)) := by
  have hs := T.minimiserSetting
  have h5 : (stepLabel T Ω R Λ).toDomainSeq = t.label.stepSeq T.hLR Ω := Label.toDomainSeq_step (hLR := T.hLR) (.ofCascade Ω R Λ)
  have hb : K.R₂ * C.L ^ K.eM₁ ≤ C.L ^ eMc := (congrArg (fun l => K.R₂ * l ^ K.eM₁) hs.L_eq).trans_le hs.R₂_mul_M₁_le
  have hM : C.L ^ eMc * C.L ^ 2 ≤ C.M := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right C.L_pos hs.eMc_add_two_le
  have hL2 : 2 ≤ C.L := hs.L_eq ▸ K.one_lt_L
  have hM4 : 4 ≤ C.M := le_trans (Nat.pow_le_pow_left hL2 2) ((Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)).trans hM)
  obtain ⟨h6, h2, h3, h4⟩ := hs.minimalOrbit_cubeTest ((stepLabel T Ω R Λ).supportPlusSupport (R₂ := K.R₂) hs.eM₁_le
    ((K.eM₁_le_of_mul_le (hs.L_eq ▸ hs.R₂_mul_M₁_le)).trans ((Nat.le_add_right _ 2).trans hs.eMc_add_two_le))
    (hb.trans ((Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)).trans hM)))
  have hnear : ∀ x z, z ∈ (stepLabel T Ω R Λ).toDomainSeq.Ω 1 → Blocks.dinf x z ≤ 8 * C.L → x ∈ (stepLabel T Ω R Λ).supportPlus := fun x z hz h =>
    (stepLabel T Ω R Λ).mem_supportPlus_of_dinf_le hz (h.trans (by
      calc 8 * C.L = 2 * (4 * C.L) := by ring
        _ ≤ 2 * (C.M * C.L) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hM4)))
  have hWL : (stepLabel T Ω R Λ).toDomainSeq.ContainsLayerBlocks (stepLabel T Ω R Λ).supportPlus :=
    DomainSeq.containsLayerBlocks_of_mem_of_dinf_le C.two_mul_L_le_mul_pow_eM fun x z hz h => hnear x z hz (h.trans (Nat.mul_le_mul_right _ (by norm_num)))
  have h7 : ∀ D : DomainSeq C.toScales C.eM C.eM_le_mT 27, t.label.stepSeq T.hLR Ω = D → IsRegularData c.cubeTest.hr D (T.W Ω).sites (t.stepTermData c f T Ω R Λ y) c.cubeTest.a₁v := by
    rintro _ rfl
    exact IsRegularData.mono hy hε
  rw [Label.background_eq_axialMinimiser (P := c.cubeTest) (𝔱 := c.historyTests.𝔱) n.succ_ne_zero hWL h6 h2 h3 h4]
  exact isMinimal_axialMinimiser C.two_mul_L_le_mul_pow_eM hWL (stepLabel T Ω R Λ).containsΩOneBonds_supportPlus h6 h2 ((h7 _ h5.symm).mono_set hW)

/-- **The new term is a term of a density** (Core, the proof of `thm:step-density`). -/
theorem isDensityTerm_newTerm {Sp : DensitySpaces N C} (ht : t.IsDensityTerm c D Sp) (hf : f.StateLocal) (hSp : Sp.HasLargerSpaces)
    -- the numbers of the step
    {B : BoundaryChangeConstants} (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hN : c.historyTests.BoundaryChangeNumbers B O n T.ε)
    (hΛn : t.label.stepOuter Ω ⊆ (T.W Ω).sites) (hR : R ⊆ t.label.regionInnerCubes Ω) (hϑ : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius O n))
    (hW : (stepLabel T Ω R Λ).supportPlus ⊆ (T.W Ω).sites) (hε : c.historyTests.newDataConstant T.ε ≤ c.cubeTest.a₁v)
    -- the integrand and the history
    (hint : ∀ y, (newTerm hΛ hm φ Rn Bn e a w Q).integrand y = (stepNewHistory hT t' Q).indicator
      (fun y => coreIntegrand ((newTerm hΛ hm φ Rn Bn e a w Q).testFunction c y) ((newTerm hΛ hm φ Rn Bn e a w Q).exponent c D' y)) y)
    (hhist : ∀ᵐ y ∂(newTerm hΛ hm φ Rn Bn e a w Q).measure, (newTerm hΛ hm φ Rn Bn e a w
        Q).testFunction c y ≠ 0 → y ∈ stepNewHistory hT t' Q)
    -- the families of the last scale
    (hlast : (newTerm hΛ hm φ Rn Bn e a w Q).LastClauses c Sp)
    (hbg : ∀ y ∈ stepNewHistory hT t' Q, (newTerm hΛ hm φ Rn Bn e a w Q).testFunction c y ≠ 0 →
      (newTerm hΛ hm φ Rn Bn e a w Q).action.BackgroundIn (stepLabel T Ω R Λ) (C.spacing 0) c.hG (Sp.regularPairs c) Sp.derived ((newTerm hΛ hm φ Rn Bn e a w Q).backgroundConfig y)
        ((newTerm hΛ hm φ Rn Bn e a w Q).fluct y) ((newTerm hΛ hm φ Rn Bn e a w Q).pending y) ((newTerm hΛ hm φ Rn Bn e a w Q).boundaryField y))
    (hlie : ∀ y ∈ stepNewHistory hT t' Q, ∀ i μ x,
        (newTerm hΛ hm φ Rn Bn e a w Q).boundaryField y i μ x ∈ G.lie) :
    (newTerm hΛ hm φ Rn Bn e a w Q).IsDensityTerm c D' Sp := by
  -- the families of the scales `j ≤ n`
  have hne : ∀ j : Fin n, (j : ℕ) + 1 ≠ n + 1 := fun j => by have := j.isLt; omega
  have eR : ∀ j : Fin n, (t.action.extend (stepLabel T Ω R Λ) c.collection φ Rn Bn e).R (j + 1) (t.label.succ_le_k j) = t.rFamily j := fun j =>
    TermAction.extend_R_of_ne _ _ _ _ _ _ _ (hne j) _
  have eB : ∀ j : Fin n, (t.action.extend (stepLabel T Ω R Λ) c.collection φ Rn Bn e).B (j + 1) (t.label.succ_le_k j) = t.bFamily j := fun j =>
    TermAction.extend_B_of_ne _ _ _ _ _ _ _ (hne j) _
  -- the pieces of the label
  have eD : ∀ j : Fin n, (stepLabel T Ω R Λ).boundaryDomains j.castSucc = t.label.boundaryDomains j := boundaryDomains_stepLabel
  have eG : ∀ {j : ℕ}, j ≤ n → ∀ hj : j ≤ C.k, (stepLabel T Ω R Λ).boundaryGeometry j hj = t.label.boundaryGeometry j hj := fun h hj => Label.step_boundaryGeometry _ _ h hj
  have eL : ∀ {j : ℕ}, j ≤ n → ∀ hj : j ≤ C.k, (stepLabel T Ω R Λ).rotationLayers j hj = t.label.rotationLayers j hj := fun h hj => Label.step_rotationLayers _ _ h hj
  have eS : 1 ≤ n → (stepLabel T Ω R Λ).support = t.label.support := Label.step_support _ _
  have eBd : ∀ {j : ℕ}, j ≤ n → ∀ i : Fin j, (t.formation.step hk (.ofCascade Ω R Λ) T.hLR).boundaryBonds (i + 1) = t.formation.boundaryBonds (i + 1) := fun h i =>
    Label.Formation.boundaryBonds_step_of_ne t.formation hk _ T.hLR (by have := i.isLt; omega)
  have eU : ∀ {j : ℕ}, j ≤ n → ∀ (W Y : Finset (Site C.size)) (a₀ a₁ : ℕ → ℝ), Sp.layerPairsIn j t.label.Ω a₀ a₁ W Y ⊆ Sp.layerPairsIn j (stepLabel T Ω R Λ).Ω a₀ a₁ W Y := fun {j} h W Y a₀ a₁ =>
    Set.preimage_mono (hSp j _ _ (fun l hl => (Label.step_Ω_of_ne _ _ (by omega)).symm) (by
      rcases Nat.lt_or_ge j n with h' | h'
      · exact (Label.step_Ω_of_ne (.ofCascade Ω R Λ) T.hLR (by omega)).symm.subset
      · rw [t.label.Ω_of_lt (j + 1) (by omega)]; exact Finset.empty_subset _) _ _ _)
  -- the clauses on the boundary terms of the scales `j ≤ n`
  have key : ∀ j : Fin n, ∀ B' : BoundaryFamily N (C.pi (j + 1) (t.label.succ_le_k j)) (j + 1) t.Pending, B' = t.bFamily j → ∀ 𝒟' : Finset (Finset (C.pi (j + 1) (t.label.succ_le_k j)).Idx),
      𝒟' = t.label.boundaryDomains j → ∀ geo', geo' = t.label.boundaryGeometry (j + 1) (t.label.succ_le_k j) → ∀ rot', rot' = t.label.rotationLayers (j + 1) (t.label.succ_le_k j) →
      ∀ W', W' = t.label.support →
      (∃ ρ : BoundaryRadii, B'.IsBounded G 𝒟' (fun X ↦ Sp.layerPairsIn (j + 1) (stepLabel T Ω R Λ).Ω (fun i ↦ c.fR * c.α₀ i) (fun i ↦ c.fR * c.α₁ i) W' (B'.support X)) rot' ρ geo'
          (t.formation.step hk (.ofCascade Ω R Λ) T.hLR).boundaryBonds
          (fun X => {r | ∀ i ∈ t.label.nearRelics (j + 1) ((C.pi (j + 1) (t.label.succ_le_k j)).unionSites (Cubes.enlargeIter B'.width X)),
            ∀ y ∈ C.relicAnchors i, AnchorBound (r y) (ρ.margin * (C.anchorConst * c.collection.ρ₂ i.1) * 2⁻¹ ^ ((j : ℕ) + 1 - i.1))}) c.B₀ c.κ ∧
        (∀ X ∈ 𝒟', ∀ F p, ∀ s ∈ B'.domain X F p, s.2.1 ∈ {r | ∀ i ∈ t.label.nearRelics (j + 1) ((C.pi (j + 1) (t.label.succ_le_k j)).unionSites (Cubes.enlargeIter B'.width X)),
            ∀ y ∈ C.relicAnchors i, AnchorBound (r y) (ρ.margin * (C.anchorConst * c.collection.ρ₂ i.1) * 2⁻¹ ^ ((j : ℕ) + 1 - i.1))}) ∧
        B'.HasOpenDomains G 𝒟' rot' ρ geo' (t.formation.step hk (.ofCascade Ω R Λ) T.hLR).boundaryBonds
          (fun X => {r | ∀ i ∈ t.label.nearRelics (j + 1) ((C.pi (j + 1) (t.label.succ_le_k j)).unionSites (Cubes.enlargeIter B'.width X)),
            ∀ y ∈ C.relicAnchors i, AnchorBound (r y) (ρ.margin * (C.anchorConst * c.collection.ρ₂ i.1) * 2⁻¹ ^ ((j : ℕ) + 1 - i.1))}) ∧
        ρ.rotation = c.rotationRadius ∧ ρ.field = c.boundaryFieldRadius) ∧
      (∀ X ∈ 𝒟', ¬ B'.PendingFree X → (t.label.nearRelics (j + 1) ((C.pi (j + 1) (t.label.succ_le_k j)).unionSites (Cubes.enlargeIter B'.width X))).Nonempty) ∧
      B'.ReadsOn 𝒟' W' ∧ B'.ReadsRotatedFields G 𝒟' fun X ↦ (t.label.nearRelics (j + 1) ((C.pi (j + 1) (t.label.succ_le_k j)).unionSites (Cubes.enlargeIter B'.width X))).biUnion C.relicAnchors := by
    rintro j _ rfl _ rfl _ rfl _ rfl _ rfl
    obtain ⟨ρ, h1, h2, h3, h4, h5⟩ := ht.boundary j
    exact ⟨⟨ρ, h1.congr_step (eBd j.2) fun X _ => eU j.2 _ _ _ _, h2, h3.congr_step (eBd j.2), h4, h5⟩, ht.boundary_pending j, ht.boundary_readsOn j, ht.boundary_rotated j⟩
  have kc : ∀ (j m : Fin n) (h : c.collection.collectScale C ((j : ℕ) + 1) = (m : ℕ) + 1) (R' : RTermFamily N (C.pi (j + 1) (t.label.succ_le_k j))), R' = t.rFamily j →
      ∀ B' : BoundaryFamily N (C.pi (m + 1) (t.label.succ_le_k m)) (m + 1) t.Pending, B' = t.bFamily m → ∀ X ∈ Cubes.domains (C.pi (j + 1) (t.label.succ_le_k j)).num,
      (C.pi (j + 1) (t.label.succ_le_k j)).unionSites X ⊆ t.label.innerΛ (j + 1) (t.label.succ_le_k j) → ∀ Xh ∈ t.label.boundaryDomains m, (C.pi (m + 1) (t.label.succ_le_k m)).unionSites Xh =
        t.label.collectSites c.collection (h.le.trans m.isLt) X → ¬ (C.pi (m + 1) (t.label.succ_le_k m)).unionSites Xh ⊆ t.label.innerΛ (m + 1) (t.label.succ_le_k m) →
      ∀ F p, ∀ s ∈ B'.domain Xh F p, ∃ hX : R'.sites X ⊆ B'.support Xh, s.1.restrict hX ∈ R'.domain X := by
    rintro j m h _ rfl _ rfl X hX hXin Xh hXh hs hnot F p s hsd
    exact ht.boundary_collected j m h X hX hXin Xh hXh hs hnot F p s hsd
  have old := fun j : Fin n => key j _ (eB j) _ (eD j) _ (eG j.2 _) _ (eL j.2 _) _ (eS (Nat.one_le_of_lt j.2))
  have hr1 : ∀ r ∈ t.label.relics, 1 ≤ n := fun r hr => (t.label.relic_scale r hr).1.trans (t.label.relic_scale r hr).2
  exact {
    integrand_eq := fun y ↦ by
      rw [hint y]
      congr 2
      funext y
      change _ = coreIntegrand (((1 : ℝ≥0) : ℝ) * _) _
      rw [NNReal.coe_one, one_mul]
    bddAbove_weight := ⟨1, by rintro _ ⟨y, rfl⟩; exact le_rfl⟩
    cutoff := fun j hj h1 hjn => by
      rcases eq_or_ne j (n + 1) with rfl | h
      · exact hlast.cutoff
      · have h2 := ht.cutoff j hj h1 (by omega)
        have e1 : (stepLabel T Ω R Λ).Λ j = t.label.Λ j := Label.step_Λ_of_ne _ _ h
        have e2 : (stepLabel T Ω R Λ).innerΛ j hj = t.label.innerΛ j hj := Label.step_innerΛ_of_ne _ _ hj h
        change (stepLabel T Ω R Λ).IsCutoff j hj ((t.action.extend (stepLabel T Ω R Λ) c.collection φ Rn Bn e).cutoff j)
        rw [TermAction.extend_cutoff_of_ne _ _ _ _ _ _ _ h]
        exact ⟨h2.nonneg, h2.le_one, fun x hx => h2.eq_zero x (e1 ▸ hx), fun x hx => h2.eq_one x (e2 ▸ hx)⟩
    background_isMinimal := fun _ y hy _ => isMinimal_background_stepTermData hW hε
        (exists_old_field ht hB hN hΛn hR hϑ (mem_of_mem_stepNewHistory hy).1).1
    background_eq_data := fun h => absurd h (Nat.succ_ne_zero n)
    data_eq_toBlock := fun y b _ => congrFun (congrFun (Data.withStep_succ (V := f.fibreData (stepTermFibre y)) (Vn := stepTermOutField y)) b.1) b.2
    componentForm := ⟨(stepNewForm hΛ).mulFactor a⟩
    hasHistories := fun y hy => hasHistory_of_mem_stepNewHistory ht hf hB hN hΛn hR hϑ hy
    boundaryField_eq := fun _ => rfl
    ae_history := hhist.mono fun _ h _ ↦ h
    collection := fun _ _ _ _ => rfl
    rTerm := fun j => by
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
      · have h := ht.rTerm j
        rw [← eR j] at h
        exact h
      · exact hlast.rTerm
    rTerm_open := fun j => by
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
      · have h := ht.rTerm_open j
        rw [← eR j] at h
        exact h
      · exact hlast.rTerm_open
    boundary := fun j => by
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
      · exact (old j).1
      · exact hlast.boundary
    boundary_pending := fun j => by
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
      · exact (old j).2.1
      · exact hlast.boundary_pending
    relic := fun r hr => by
      have hr' : r ∈ t.label.relics := hr
      have hn := (t.label.relic_scale r hr').2
      obtain ⟨ρ, h1, h2, h3, h4⟩ := ht.relic r hr'
      have h5 := h1.congr_step (𝔘' := fun X ↦ Sp.layerPairsIn r.1 (stepLabel T Ω R Λ).Ω (fun i ↦ c.fR * c.α₀ i) (fun i ↦ c.fR * c.α₁ i) t.label.support ((t.relicTerm r hr').term.support X)) (eBd hn)
        (eU hn _ _ _ _)
      have h6 := h2.congr_step (eBd hn)
      rw [← eG hn, ← eL hn, ← eS (hr1 r hr')] at h5
      rw [← eG hn, ← eL hn] at h6
      exact ⟨ρ, h5, h6, h3, h4⟩
    relic_cube := ht.relic_cube
    boundary_readsOn := fun j => by
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
      · exact (old j).2.2.1
      · exact hlast.boundary_readsOn
    relic_readsOn := fun r hr => by
      have h := ht.relic_readsOn r hr
      rw [← eS (hr1 r hr)] at h
      exact h
    boundary_rotated := fun j => by
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
      · exact (old j).2.2.2
      · exact hlast.boundary_rotated
    relic_rotated := ht.relic_rotated
    fluct_eq_zero := fun y hy => by
      obtain ⟨x, hx, e⟩ := exists_fluct_stepTermBase hf hB hN hΛn hR hϑ (exists_old_field ht hB hN
          hΛn hR hϑ (mem_of_mem_stepNewHistory hy).1)
      exact stepFluct_eq_zero hΛ y fun i h1 h2 μ z h3 h4 => by rw [← e]; exact ht.fluct_eq_zero x hx i h1 h2 μ z h3 h4
    backgroundIn := hbg
    boundary_collected := fun j m h X hX hXin Xh hXh hs hnot F p s hsd => by
      rcases Fin.eq_castSucc_or_eq_last m with ⟨m, rfl⟩ | rfl
      · have hj := c.collection.le_collectScale (C := C) ((j : ℕ) + 1)
        have hjm : (j : ℕ) < n := by
          have h1 : c.collection.collectScale C ((j : ℕ) + 1) = (m : ℕ) + 1 := h
          have := m.isLt
          omega
        obtain ⟨j, rfl⟩ : ∃ j' : Fin n, j = j'.castSucc := ⟨⟨j, hjm⟩, rfl⟩
        have e1 : (stepLabel T Ω R Λ).innerΛ (j + 1) (t.label.succ_le_k j) = t.label.innerΛ (j + 1) (t.label.succ_le_k j) := Label.step_innerΛ_of_ne _ _ _ (hne j)
        have e2 : (stepLabel T Ω R Λ).innerΛ (m + 1) (t.label.succ_le_k m) = t.label.innerΛ (m + 1) (t.label.succ_le_k m) := Label.step_innerΛ_of_ne _ _ _ (hne m)
        have hXh' : Xh ∈ (stepLabel T Ω R Λ).boundaryDomains m.castSucc := hXh
        rw [eD m] at hXh'
        exact kc j m h _ (eR j) _ (eB m) X hX (hXin.trans e1.subset) Xh hXh' hs (fun h' => hnot (h'.trans e2.symm.subset)) F p s hsd
      · exact hlast.boundary_collected j h X hX hXin Xh hXh hs hnot F p s hsd
    real := {
      rTerm := fun j hj h1 hjn => by
        rcases eq_or_ne j (n + 1) with rfl | h
        · exact hlast.rTerm_real
        · have h2 := ht.real.rTerm j hj h1 (by omega)
          rw [← TermAction.extend_R_of_ne t.action (stepLabel T Ω R Λ) c.collection φ Rn Bn e h hj] at h2
          exact h2
      boundary := fun j hj h1 hjn => by
        rcases eq_or_ne j (n + 1) with rfl | h
        · exact hlast.boundary_real
        · have h2 := ht.real.boundary j hj h1 (by omega)
          rw [← TermAction.extend_B_of_ne t.action (stepLabel T Ω R Λ) c.collection φ Rn Bn e h hj] at h2
          exact h2
      relic := ht.real.relic }
    fluct_mem := fun y hy => by
      obtain ⟨x, hx, e⟩ := exists_fluct_stepTermBase hf hB hN hΛn hR hϑ (exists_old_field ht hB hN
          hΛn hR hϑ (mem_of_mem_stepNewHistory hy).1)
      exact stepFluct_mem_lie y fun i μ z => by rw [← e]; exact ht.fluct_mem x hx i μ z
    boundaryField_mem := hlie }

end CoreTerm

end CoreLean.WilsonLoop

end
