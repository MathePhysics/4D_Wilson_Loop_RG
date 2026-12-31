module

public import CoreLean.WilsonLoop.Core.RegionPolymers
public import CoreLean.WilsonLoop.Core.StepLayerBackground

@[expose] public section

/-!
# The background of a step as a pair of the constructions

Core, `prop:membership-background`: at a field of the history of the new term the background of the step is critical on the support `W⁺` of the new label, with small plaquettes in every layer. It is
therefore a gauge field of the class of the roots, it is regular in the layers, and with its own current it is a pair of the constructions with the strict radii.

* `isLayerCritical_fieldStep`: the background is critical on `W⁺` with the bounds of the roots.
* `isLayerCritical_supportBackground`: so is the background on the support, which is trivial outside `W`.
* `selfRoot_of_isLayerCritical`, …: the statements below for every configuration which is critical on `W⁺`.
* `selfRoot_fieldStep`: it is a root on every set whose sites lie in `W⁺`.
* `isRegularIn_fieldStep`: it is regular in the layers on `W⁺`.
* `strict_fieldStep`: **the pair of the background and its current** is joined to real pairs with the radii `θρ`.
-/

open Set Filter MeasureTheory

open scoped Classical Matrix Matrix.Norms.L2Operator Topology ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks
open DensityTerm.ComponentForm HistoryTests CoreTerm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {Φ : StepFrame C G} {𝒲 : StepWorld Φ} {n : ℕ} {hk : n < C.k}
  {Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)} {D : DensityCouplings N C} {t : CoreTerm C G n} {f : t.ComponentForm}
  {T : Φ.c.historyTests.StepIdentitySetting 𝒲.O Φ.c.minimiser Φ.c.hr Φ.c.hG Φ.c.eMc t.label hk}
  {t' : ℝ≥0∞} {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx}

/-- **The background of the step is critical on the support of the new label**, with the bounds of the roots in every layer. -/
theorem isLayerCritical_fieldStep (hs : StepFrame.IsSplitSetting Φ.c D f T 𝒲.B t') {hn₀ : n ≤ Φ.D₀.toSeqDom.k} (ht : Φ.IsStepTerm hn₀ Rf D t)
    (hf : f.StateLocal) (hR : R ⊆ t.label.regionInnerCubes Ω) (hW : (stepLabel T Ω R Λ).supportPlus ⊆ (T.W Ω).sites)
    (hε : Φ.c.historyTests.newDataConstant T.ε ≤ Φ.c.cubeTest.a₁v) (hεb : Φ.c.historyTests.newDataConstant T.ε ≤ 𝒲.cb) (h0 : n = 0 → Φ.c.historyTests.newDataConstant T.ε ≤ Φ.δd 0)
    {y : t.stepTermField Φ.c f T Ω R Λ} (hy : HasOldField hs.reference y) :
    IsLayerCritical Φ.c.hG (stepLabel T Ω R Λ).toDomainSeq.toSeqDom Φ.αr (n + 1)
      (Site.cast (stepLabel T Ω R Λ).toDomainSeq.size_eq_N0 '' ((stepLabel T Ω R Λ).supportPlus : Set (Site C.size)))
      ((fieldStep hs.reference y).background.toConfig.cast (stepLabel T Ω R Λ).toDomainSeq.size_eq_N0) := by
  have hwr := hy.1
  have hst := T.minimiserSetting
  have hε0 := Φ.c.historyTests.newDataConstant_nonneg (by linarith only [T.hyp.numbers.κs_pos]) ((T.oldTestsParams (.ofCascade Ω R Λ)).pos T.hyp.numbers).le
  -- the plaquettes
  have h1 := lowestPlaq_fieldStep (Λ := Λ) (hT := hs.reference) 𝒲.isLayerPlaq ht.isTerm hf hs.isBoundaryChange hs.numbers (hs.outer Ω) hR hs.threshold hW
    hε0 hε (hεb.trans 𝒲.cb_le) ht.regularLayers (fun j hj => 𝒲.data_le j (hj.trans hk.le)) (𝒲.dev_le n hk)
    (𝒲.lay_step n hk) (fun h => (mul_le_mul_of_nonneg_left (h0 h) Φ.c.minimiser.B₃_nonneg).trans (by subst h; exact 𝒲.lay_zero hk)) (𝒲.lay_top n hk) hy
  have hplaq := h1.layerPlaq ((stepLabel T Ω R Λ).Ω_of_lt (n + 1 + 1) (Nat.lt_succ_self _)) (𝒲.lay_root (n + 1) hk)
  -- the support
  have hb : Φ.c.minimiser.R₂ * C.L ^ Φ.c.minimiser.eM₁ ≤ C.L ^ Φ.c.eMc := (congrArg (fun l => Φ.c.minimiser.R₂ * l ^ Φ.c.minimiser.eM₁) hst.L_eq).trans_le hst.R₂_mul_M₁_le
  have hM : C.L ^ Φ.c.eMc * C.L ^ 2 ≤ C.M := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right C.L_pos hst.eMc_add_two_le
  obtain ⟨h6, h2, -, -⟩ := hst.minimalOrbit_cubeTest ((stepLabel T Ω R Λ).supportPlusSupport (R₂ := Φ.c.minimiser.R₂) hst.eM₁_le
    ((Φ.c.minimiser.eM₁_le_of_mul_le hst.R₂_mul_M₁_le).trans ((Nat.le_add_right _ 2).trans hst.eMc_add_two_le))
    (hb.trans ((Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)).trans hM)))
  -- the background is critical
  have h5 : (stepLabel T Ω R Λ).toDomainSeq = t.label.stepSeq T.hLR Ω := Label.toDomainSeq_step (hLR := T.hLR) (.ofCascade Ω R Λ)
  have h7 : ∀ D : DomainSeq C.toScales C.eM C.eM_le_mT 27, t.label.stepSeq T.hLR Ω = D → IsRegularData Φ.c.cubeTest.hr D (T.W Ω).sites (t.stepTermData Φ.c f T Ω R Λ y) Φ.c.cubeTest.a₁v := by
    rintro _ rfl
    exact IsRegularData.mono hwr hε
  have hcrit : SupportedCriticalField (stepLabel T Ω R Λ).toDomainSeq.toSeqDom Φ.c.hG
      (Site.cast (stepLabel T Ω R Λ).toDomainSeq.size_eq_N0 '' ((stepLabel T Ω R Λ).supportPlus : Set (Site C.size)))
      (((stepLabel T Ω R Λ).background Φ.c.cubeTest Φ.c.historyTests.𝔱 (t.stepTermData Φ.c f T Ω R Λ y)).toSupported (stepLabel T Ω R Λ).toDomainSeq.toSeqDom (stepLabel T Ω R Λ).toDomainSeq.size_eq_N0) :=
    (h6.isCritical_of_isMinimal h2 le_rfl ((h7 _ h5.symm).mono_set hW) (isMinimal_background_stepTermData hW hε hwr)).2
  have hext : ((stepLabel T Ω R Λ).background Φ.c.cubeTest Φ.c.historyTests.𝔱 (t.stepTermData Φ.c f T Ω R Λ y)) = SupportField.restrict _ (fieldStep hs.reference y).background := by
    rw [← backgroundField_stepTermData hW hε hwr]
    exact (SupportField.restrict_extend _ _).symm
  rw [hext, SupportField.toSupported_restrict] at hcrit
  have hM1 : 1 ≤ C.M := Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne'
  refine ⟨hk, DomainSeq.supportCollar_iff.2 fun x z hz h => (stepLabel T Ω R Λ).mem_supportPlus_of_dinf_le hz (h.trans (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ hM1))), fun μ x => ?_,
    fun l hl => hplaq.cast hl, hcrit⟩
  rw [← Site.cast_cast_symm (stepLabel T Ω R Λ).toDomainSeq.size_eq_N0 x, Config.cast_apply_cast]
  exact GField.isGField_toConfig _ _ _

section General

variable {U : Config N (SequenceAverages.N0 Φ.D₀.toSeqDom)}

/-- **A critical configuration on the support is a critical field of the step** at the scale `n + 1`, on every set whose sites lie in `W⁺`. -/
theorem criticalField_of_isLayerCritical (𝒲 : StepWorld Φ) (hc : IsLayerCritical Φ.c.hG (stepLabel T Ω R Λ).toDomainSeq.toSeqDom Φ.αr (n + 1)
      (Site.cast (stepLabel T Ω R Λ).toDomainSeq.size_eq_N0 '' ((stepLabel T Ω R Λ).supportPlus : Set (Site C.size))) U) {X : Set (Tor (ellT Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.mT))}
    (hX : ∀ x : Site (SequenceAverages.N0 Φ.D₀.toSeqDom), Φ.D₀.toSeqDom.ef x ∈ X → x ∈ Site.cast (stepLabel T Ω R Λ).toDomainSeq.size_eq_N0 '' ((stepLabel T Ω R Λ).supportPlus : Set (Site C.size))) :
    selfRoot Φ.c.hG Φ.D₀.toSeqDom (n + 1) (stepLabel T Ω R Λ).toDomainSeq.toSeqDom.Ω X U ∈ Φ.criticalFields := by
  have hRM : 4 * C.L ≤ 27 * C.L ^ C.eM := by
    have h2 := 𝒲.block_le
    have h3 : 1 ≤ C.L ^ 𝒲.ν.mc := Nat.one_le_pow _ _ C.L_pos
    have h4 := Nat.mul_le_mul_left (2 * (27 + C.L)) h3
    omega
  exact ⟨n + 1, _, X, _, rfl, (stepLabel T Ω R Λ).toDomainSeq.toSeqDom.Ω_zero, fun i _ => (stepLabel T Ω R Λ).toDomainSeq.toSeqDom.Ω_succ i,
    Or.inr ⟨27, (stepLabel T Ω R Λ).toDomainSeq.toSeqDom.one_le_R, (stepLabel T Ω R Λ).toDomainSeq.toSeqDom.Ω, (stepLabel T Ω R Λ).toDomainSeq.toSeqDom.Ω_zero,
      (stepLabel T Ω R Λ).toDomainSeq.toSeqDom.Ω_succ, (stepLabel T Ω R Λ).toDomainSeq.toSeqDom.Ω_top, (stepLabel T Ω R Λ).toDomainSeq.toSeqDom.cubes,
      (stepLabel T Ω R Λ).toDomainSeq.toSeqDom.sep, hRM, fun _ _ => subset_rfl, _, ⟨rfl, (stepLabel T Ω R Λ).toDomainSeq, _, rfl, rfl, (stepLabel T Ω R Λ).isWideSupport_supportPlus⟩, hc, hX⟩⟩

/-- A critical configuration on the support is a root at the scale `n + 1`, on every set whose sites lie in `W⁺`. -/
theorem selfRoot_of_isLayerCritical (𝒲 : StepWorld Φ) (hc : IsLayerCritical Φ.c.hG (stepLabel T Ω R Λ).toDomainSeq.toSeqDom Φ.αr (n + 1)
      (Site.cast (stepLabel T Ω R Λ).toDomainSeq.size_eq_N0 '' ((stepLabel T Ω R Λ).supportPlus : Set (Site C.size))) U) {X : Set (Tor (ellT Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.mT))}
    (hX : ∀ x : Site (SequenceAverages.N0 Φ.D₀.toSeqDom), Φ.D₀.toSeqDom.ef x ∈ X → x ∈ Site.cast (stepLabel T Ω R Λ).toDomainSeq.size_eq_N0 '' ((stepLabel T Ω R Λ).supportPlus : Set (Site C.size))) :
    selfRoot Φ.c.hG Φ.D₀.toSeqDom (n + 1) (stepLabel T Ω R Λ).toDomainSeq.toSeqDom.Ω X U ∈ Φ.roots :=
  Φ.criticalFields_subset_roots (criticalField_of_isLayerCritical 𝒲 hc hX)

/-- **A critical configuration on the support is regular in the layers** on the support `W⁺` of the new label. -/
theorem isRegularIn_of_isLayerCritical (𝒲 : StepWorld Φ) (hc : IsLayerCritical Φ.c.hG (stepLabel T Ω R Λ).toDomainSeq.toSeqDom Φ.αr (n + 1)
      (Site.cast (stepLabel T Ω R Λ).toDomainSeq.size_eq_N0 '' ((stepLabel T Ω R Λ).supportPlus : Set (Site C.size))) U) :
    IsRegularIn Φ.c.hG Φ.D₀.toSeqDom Φ.τr (n + 1) (stepLabel T Ω R Λ).toDomainSeq.toSeqDom.Ω
      (latSupport Φ.D₀.toSeqDom (Site.cast Φ.D₀.size_eq_N0 '' ((stepLabel T Ω R Λ).supportPlus : Set (Site C.size)))) U :=
  (𝒲.pn.roots_regular _ (selfRoot_of_isLayerCritical 𝒲 hc fun _ hx => ef_mem_latSupport.1 hx)).regularIn (τ := Φ.τr) (fun l _ => 𝒲.classes.valid.reg_nonneg l) fun l _ => 𝒲.pn.Kreg_le l

/-- **The pair of a critical configuration on the support and its current** (`prop:membership-background`) on the support of the new label is joined to real pairs of the constructions with the strict radii. -/
theorem strict_of_isLayerCritical (𝒲 : StepWorld Φ) (hc : IsLayerCritical Φ.c.hG (stepLabel T Ω R Λ).toDomainSeq.toSeqDom Φ.αr (n + 1)
      (Site.cast (stepLabel T Ω R Λ).toDomainSeq.size_eq_N0 '' ((stepLabel T Ω R Λ).supportPlus : Set (Site C.size))) U) :
    ∃ (P : PairData Φ.D₀.toSeqDom N) (F' : BaseForms N Φ.D₀.toSeqDom), JoinedToReal G (formedSet Φ.Q₀ Φ.ρ Φ.roots .strict) (P, F') ∧ P.j = n + 1 ∧
      (∀ l ≤ n + 1, P.Ω l = (stepLabel T Ω R Λ).toDomainSeq.toSeqDom.Ω l) ∧ C.toScales.toTorus (stepLabel T Ω R Λ).support ⊆ P.X ∧
      P.Ub = U ∧
      P.J = _root_.CoreLean.current (aC Φ.D₀.toSeqDom) Φ.c.hG U ∧
      P.U = U ∧ ∀ μ x, F'.A μ x = 0 := by
  have hX : ∀ x : Site (SequenceAverages.N0 Φ.D₀.toSeqDom), Φ.D₀.toSeqDom.ef x ∈ C.toScales.toTorus (stepLabel T Ω R Λ).support →
      x ∈ Site.cast (stepLabel T Ω R Λ).toDomainSeq.size_eq_N0 '' ((stepLabel T Ω R Λ).supportPlus : Set (Site C.size)) := fun x hx => by
    have h1 : x ∈ Φ.D₀.toSeqDom.ef ⁻¹' C.toScales.toTorus (stepLabel T Ω R Λ).support := hx
    rw [Φ.D₀.ef_preimage_toTorus] at h1
    exact Set.image_mono (Finset.coe_subset.2 (stepLabel T Ω R Λ).support_subset_supportPlus) h1
  have hr := selfRoot_of_isLayerCritical 𝒲 hc hX
  have hUl := 𝒲.pn.criticalFields_regular _ (criticalField_of_isLayerCritical 𝒲 hc hX)
  have hreg := 𝒲.pn.roots_regular _ hr
  have hg := 𝒲.pn.gauges (stepLabel T Ω R Λ) (j := n + 1) le_rfl hk (stepLabel T Ω R Λ).support (fun _ _ => rfl) hreg.real
    ((isRegularIn_of_isLayerCritical 𝒲 hc).mono le_rfl (fun _ _ => subset_rfl) inter_subset_right)
  rw [Finset.inter_self] at hg
  exact ⟨_, _, strict_selfRoot 𝒲.classes.complex 𝒲.classes.valid hr (stepLabel T Ω R Λ).toDomainSeq.toSeqDom.Ω_zero (fun i _ => (stepLabel T Ω R Λ).toDomainSeq.toSeqDom.Ω_succ i) hreg.real hUl
    (hreg.regularIn (τ := Φ.τr) (fun l _ => 𝒲.classes.valid.reg_nonneg l) fun l _ => 𝒲.pn.Kreg_le l)
    (fun l hl => 𝒲.pn.τr_le l (hl.trans hk)) hg, rfl, fun _ _ => rfl, subset_rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

/-- **The pair of a critical configuration on the support at a lower scale** (`prop:membership-background`): at a scale `j ≤ n + 1`, on the part of a set of sites in the support of the new label, the configuration with its own
current is joined to real pairs of the constructions with the strict radii, and it has the room near the anchors of the relic regions. -/
theorem strict_below_of_isLayerCritical (𝒲 : StepWorld Φ) (hc : IsLayerCritical Φ.c.hG (stepLabel T Ω R Λ).toDomainSeq.toSeqDom Φ.αr (n + 1)
      (Site.cast (stepLabel T Ω R Λ).toDomainSeq.size_eq_N0 '' ((stepLabel T Ω R Λ).supportPlus : Set (Site C.size))) U) {j : ℕ} (hj : j ≤ n + 1) (A : Finset (Site C.size)) :
    JoinedToReal G (formedSet Φ.Q₀ Φ.ρ Φ.roots .strict)
      (⟨j, (stepLabel T Ω R Λ).toDomainSeq.toSeqDom.Ω, C.toScales.toTorus (A ∩ (stepLabel T Ω R Λ).support), U,
        _root_.CoreLean.current (aC Φ.D₀.toSeqDom) Φ.c.hG U, U⟩,
        ⟨0, 0, 0, _root_.CoreLean.current (aC Φ.D₀.toSeqDom) Φ.c.hG U, 0⟩) ∧
      ∀ (n' : ℕ) (Zs : Set (Tor (ellT Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.mT))), PairData.HasRoom Φ.Q₀ Φ.ρ n' (Φ.ρ.θ * Φ.ρ.β / 8) Zs
        (⟨j, (stepLabel T Ω R Λ).toDomainSeq.toSeqDom.Ω, C.toScales.toTorus (A ∩ (stepLabel T Ω R Λ).support), U,
          _root_.CoreLean.current (aC Φ.D₀.toSeqDom) Φ.c.hG U, U⟩ :
          PairData Φ.D₀.toSeqDom N) := by
  have hX : ∀ x : Site (SequenceAverages.N0 Φ.D₀.toSeqDom), Φ.D₀.toSeqDom.ef x ∈ C.toScales.toTorus (A ∩ (stepLabel T Ω R Λ).support) →
      x ∈ Site.cast (stepLabel T Ω R Λ).toDomainSeq.size_eq_N0 '' ((stepLabel T Ω R Λ).supportPlus : Set (Site C.size)) := fun x hx => by
    have h1 : x ∈ Φ.D₀.toSeqDom.ef ⁻¹' C.toScales.toTorus (A ∩ (stepLabel T Ω R Λ).support) := hx
    rw [Φ.D₀.ef_preimage_toTorus] at h1
    exact Set.image_mono (Finset.coe_subset.2 (Finset.inter_subset_right.trans (stepLabel T Ω R Λ).support_subset_supportPlus)) h1
  have hr := selfRoot_of_isLayerCritical 𝒲 hc hX
  have hUl := 𝒲.pn.criticalFields_regular _ (criticalField_of_isLayerCritical 𝒲 hc hX)
  have hreg := 𝒲.pn.roots_regular _ hr
  have hjk : j ≤ C.k := hj.trans hk
  have hg := 𝒲.pn.gauges (stepLabel T Ω R Λ) hj hjk A (fun _ _ => rfl) hreg.real
    ((isRegularIn_of_isLayerCritical 𝒲 hc).mono hj (fun _ _ => subset_rfl) inter_subset_right)
  have hτ : ∀ l ≤ j, 16 * Φ.ρ.CJ * Φ.τr l ≤ Φ.ρ.ρ₀ l := fun l hl => 𝒲.pn.τr_le l (hl.trans hjk)
  have hregj := (hreg.regularIn (τ := Φ.τr) (fun l _ => 𝒲.classes.valid.reg_nonneg l) fun l _ => 𝒲.pn.Kreg_le l).mono (j' := j) hj (fun _ _ => subset_rfl) subset_rfl
  exact ⟨strict_selfRoot_below 𝒲.classes.complex 𝒲.classes.valid hr
      ⟨hj, (stepLabel T Ω R Λ).toDomainSeq.toSeqDom.Ω_zero, fun i _ => (stepLabel T Ω R Λ).toDomainSeq.toSeqDom.Ω_succ i, fun _ _ => subset_rfl, subset_rfl⟩ hreg.real hUl hregj hτ hg,
    fun n' Zs => hasRoom_self 𝒲.classes.complex 𝒲.classes.valid hreg.real hregj hτ n' Zs⟩

end General

/-- A configuration which agrees with a critical one on the bonds of the support is critical there. -/
theorem IsLayerCritical.congr {hG : G.LieInput} {S : SeqDom} {α : ℕ → ℝ} {m : ℕ} {W : Set (Site (SequenceAverages.N0 S))} {U U' : Config N (SequenceAverages.N0 S)} (h : IsLayerCritical hG S α m W U)
    (hU' : ∀ μ x, U' μ x ∈ G.carrier) (hag : ∀ μ, ∀ x ∈ SequenceOperators.bondsOf W μ, U μ x = U' μ x) : IsLayerCritical hG S α m W U' :=
  ⟨h.le, h.collar, hU', fun l hl μ ν x hP => (congrArg (fun V : (Matrix (Fin N) (Fin N) ℂ)ˣ => hs ((V : Matrix (Fin N) (Fin N) ℂ) - 1))
      (plaq_congr_of_plaqIn hag ⟨hP.1.1, hP.2.1.1, hP.2.2.1.1, hP.2.2.2.1⟩)).symm.trans_le (h.plaq l hl μ ν x hP),
    (restrictSupport_congr hag) ▸ h.crit⟩

/-- **The background on the support of the step is critical on the support of the new label**: there it agrees with the background. -/
theorem isLayerCritical_supportBackground (hs : StepFrame.IsSplitSetting Φ.c D f T 𝒲.B t') {hn₀ : n ≤ Φ.D₀.toSeqDom.k} (ht : Φ.IsStepTerm hn₀ Rf D t)
    (hf : f.StateLocal) (hR : R ⊆ t.label.regionInnerCubes Ω) (hW : (stepLabel T Ω R Λ).supportPlus ⊆ (T.W Ω).sites)
    (hε : Φ.c.historyTests.newDataConstant T.ε ≤ Φ.c.cubeTest.a₁v) (hεb : Φ.c.historyTests.newDataConstant T.ε ≤ 𝒲.cb) (h0 : n = 0 → Φ.c.historyTests.newDataConstant T.ε ≤ Φ.δd 0)
    {y : t.stepTermField Φ.c f T Ω R Λ} (hy : HasOldField hs.reference y) :
    IsLayerCritical Φ.c.hG (stepLabel T Ω R Λ).toDomainSeq.toSeqDom Φ.αr (n + 1)
      (Site.cast (stepLabel T Ω R Λ).toDomainSeq.size_eq_N0 '' ((stepLabel T Ω R Λ).supportPlus : Set (Site C.size)))
      ((fieldStep hs.reference y).supportBackground.toConfig.cast (stepLabel T Ω R Λ).toDomainSeq.size_eq_N0) :=
  (isLayerCritical_fieldStep (Λ := Λ) hs ht hf hR hW hε hεb h0 hy).congr (fun μ x => by
      rw [← Site.cast_cast_symm (stepLabel T Ω R Λ).toDomainSeq.size_eq_N0 x, Config.cast_apply_cast]
      exact GField.isGField_toConfig _ _ _)
    fun μ x hx => ((fieldStep hs.reference y).supportBackground_cast_apply (Set.image_mono (Finset.coe_subset.2 hW) hx.1) (Set.image_mono (Finset.coe_subset.2 hW) hx.2)).symm

/-- **The background of the step is a root** at the scale `n + 1`, on every set whose sites lie in `W⁺`. -/
theorem selfRoot_fieldStep (hs : StepFrame.IsSplitSetting Φ.c D f T 𝒲.B t') {hn₀ : n ≤ Φ.D₀.toSeqDom.k} (ht : Φ.IsStepTerm hn₀ Rf D t)
    (hf : f.StateLocal) (hR : R ⊆ t.label.regionInnerCubes Ω) (hW : (stepLabel T Ω R Λ).supportPlus ⊆ (T.W Ω).sites)
    (hε : Φ.c.historyTests.newDataConstant T.ε ≤ Φ.c.cubeTest.a₁v) (hεb : Φ.c.historyTests.newDataConstant T.ε ≤ 𝒲.cb) (h0 : n = 0 → Φ.c.historyTests.newDataConstant T.ε ≤ Φ.δd 0)
    {y : t.stepTermField Φ.c f T Ω R Λ} (hy : HasOldField hs.reference y) {X : Set (Tor (ellT Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.mT))}
    (hX : ∀ x : Site (SequenceAverages.N0 Φ.D₀.toSeqDom), Φ.D₀.toSeqDom.ef x ∈ X → x ∈ Site.cast (stepLabel T Ω R Λ).toDomainSeq.size_eq_N0 '' ((stepLabel T Ω R Λ).supportPlus : Set (Site C.size))) :
    selfRoot Φ.c.hG Φ.D₀.toSeqDom (n + 1) (stepLabel T Ω R Λ).toDomainSeq.toSeqDom.Ω X ((fieldStep hs.reference y).background.toConfig.cast Φ.D₀.size_eq_N0) ∈ Φ.roots :=
  selfRoot_of_isLayerCritical 𝒲 (isLayerCritical_fieldStep (Λ := Λ) hs ht hf hR hW hε hεb h0 hy) hX

/-- **The background of the step is regular in the layers with room** for the smallest factor. -/
theorem isLayerRegular_fieldStep (hs : StepFrame.IsSplitSetting Φ.c D f T 𝒲.B t') {hn₀ : n ≤ Φ.D₀.toSeqDom.k} (ht : Φ.IsStepTerm hn₀ Rf D t)
    (hf : f.StateLocal) (hR : R ⊆ t.label.regionInnerCubes Ω) (hW : (stepLabel T Ω R Λ).supportPlus ⊆ (T.W Ω).sites)
    (hε : Φ.c.historyTests.newDataConstant T.ε ≤ Φ.c.cubeTest.a₁v) (hεb : Φ.c.historyTests.newDataConstant T.ε ≤ 𝒲.cb) (h0 : n = 0 → Φ.c.historyTests.newDataConstant T.ε ≤ Φ.δd 0)
    {y : t.stepTermField Φ.c f T Ω R Λ} (hy : HasOldField hs.reference y) {X : Set (Tor (ellT Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.mT))}
    (hX : ∀ x : Site (SequenceAverages.N0 Φ.D₀.toSeqDom), Φ.D₀.toSeqDom.ef x ∈ X → x ∈ Site.cast (stepLabel T Ω R Λ).toDomainSeq.size_eq_N0 '' ((stepLabel T Ω R Λ).supportPlus : Set (Site C.size))) :
    IsLayerRegular Φ.c.hG Φ.D₀.toSeqDom Φ.ρ.Kreg (fun l => 1 / 16 * Φ.ρ.reg l)
      (selfRoot Φ.c.hG Φ.D₀.toSeqDom (n + 1) (stepLabel T Ω R Λ).toDomainSeq.toSeqDom.Ω X ((fieldStep hs.reference y).background.toConfig.cast Φ.D₀.size_eq_N0)).P :=
  𝒲.pn.criticalFields_regular _ (criticalField_of_isLayerCritical 𝒲 (isLayerCritical_fieldStep (Λ := Λ) hs ht hf hR hW hε hεb h0 hy) hX)

/-- **The background of the step is regular in the layers** on the support `W⁺` of the new label. -/
theorem isRegularIn_fieldStep (hs : StepFrame.IsSplitSetting Φ.c D f T 𝒲.B t') {hn₀ : n ≤ Φ.D₀.toSeqDom.k} (ht : Φ.IsStepTerm hn₀ Rf D t)
    (hf : f.StateLocal) (hR : R ⊆ t.label.regionInnerCubes Ω) (hW : (stepLabel T Ω R Λ).supportPlus ⊆ (T.W Ω).sites)
    (hε : Φ.c.historyTests.newDataConstant T.ε ≤ Φ.c.cubeTest.a₁v) (hεb : Φ.c.historyTests.newDataConstant T.ε ≤ 𝒲.cb) (h0 : n = 0 → Φ.c.historyTests.newDataConstant T.ε ≤ Φ.δd 0)
    {y : t.stepTermField Φ.c f T Ω R Λ} (hy : HasOldField hs.reference y) :
    IsRegularIn Φ.c.hG Φ.D₀.toSeqDom Φ.τr (n + 1) (stepLabel T Ω R Λ).toDomainSeq.toSeqDom.Ω
      (latSupport Φ.D₀.toSeqDom (Site.cast Φ.D₀.size_eq_N0 '' ((stepLabel T Ω R Λ).supportPlus : Set (Site C.size)))) ((fieldStep hs.reference y).background.toConfig.cast Φ.D₀.size_eq_N0) :=
  isRegularIn_of_isLayerCritical 𝒲 (isLayerCritical_fieldStep (Λ := Λ) hs ht hf hR hW hε hεb h0 hy)

/-- **The pair of the background of the step and its current** (`prop:membership-background`) on the support of the new label is joined to real pairs of the constructions with the strict radii. -/
theorem strict_fieldStep (hs : StepFrame.IsSplitSetting Φ.c D f T 𝒲.B t') {hn₀ : n ≤ Φ.D₀.toSeqDom.k} (ht : Φ.IsStepTerm hn₀ Rf D t)
    (hf : f.StateLocal) (hR : R ⊆ t.label.regionInnerCubes Ω) (hW : (stepLabel T Ω R Λ).supportPlus ⊆ (T.W Ω).sites)
    (hε : Φ.c.historyTests.newDataConstant T.ε ≤ Φ.c.cubeTest.a₁v) (hεb : Φ.c.historyTests.newDataConstant T.ε ≤ 𝒲.cb) (h0 : n = 0 → Φ.c.historyTests.newDataConstant T.ε ≤ Φ.δd 0)
    {y : t.stepTermField Φ.c f T Ω R Λ} (hy : HasOldField hs.reference y) :
    ∃ (P : PairData Φ.D₀.toSeqDom N) (F' : BaseForms N Φ.D₀.toSeqDom), JoinedToReal G (formedSet Φ.Q₀ Φ.ρ Φ.roots .strict) (P, F') ∧ P.j = n + 1 ∧
      (∀ l ≤ n + 1, P.Ω l = (stepLabel T Ω R Λ).toDomainSeq.toSeqDom.Ω l) ∧ C.toScales.toTorus (stepLabel T Ω R Λ).support ⊆ P.X ∧
      P.Ub = (fieldStep hs.reference y).background.toConfig.cast Φ.D₀.size_eq_N0 ∧
      P.J = _root_.CoreLean.current (aC Φ.D₀.toSeqDom) Φ.c.hG ((fieldStep hs.reference y).background.toConfig.cast Φ.D₀.size_eq_N0) ∧
      P.U = (fieldStep hs.reference y).background.toConfig.cast Φ.D₀.size_eq_N0 ∧ ∀ μ x, F'.A μ x = 0 :=
  strict_of_isLayerCritical 𝒲 (isLayerCritical_fieldStep (Λ := Λ) hs ht hf hR hW hε hεb h0 hy)

/-- **The pair of the background of the step at a lower scale** (`prop:membership-background`): at a scale `j ≤ n + 1`, on the part of a set of sites in the support of the new label, the background with its own
current is joined to real pairs of the constructions with the strict radii, and it has the room near the anchors of the relic regions. -/
theorem strict_fieldStep_below (hs : StepFrame.IsSplitSetting Φ.c D f T 𝒲.B t') {hn₀ : n ≤ Φ.D₀.toSeqDom.k} (ht : Φ.IsStepTerm hn₀ Rf D t)
    (hf : f.StateLocal) (hR : R ⊆ t.label.regionInnerCubes Ω) (hW : (stepLabel T Ω R Λ).supportPlus ⊆ (T.W Ω).sites)
    (hε : Φ.c.historyTests.newDataConstant T.ε ≤ Φ.c.cubeTest.a₁v) (hεb : Φ.c.historyTests.newDataConstant T.ε ≤ 𝒲.cb) (h0 : n = 0 → Φ.c.historyTests.newDataConstant T.ε ≤ Φ.δd 0)
    {y : t.stepTermField Φ.c f T Ω R Λ} (hy : HasOldField hs.reference y) {j : ℕ} (hj : j ≤ n + 1) (A : Finset (Site C.size)) :
    JoinedToReal G (formedSet Φ.Q₀ Φ.ρ Φ.roots .strict)
      (⟨j, (stepLabel T Ω R Λ).toDomainSeq.toSeqDom.Ω, C.toScales.toTorus (A ∩ (stepLabel T Ω R Λ).support), (fieldStep hs.reference y).background.toConfig.cast Φ.D₀.size_eq_N0,
        _root_.CoreLean.current (aC Φ.D₀.toSeqDom) Φ.c.hG ((fieldStep hs.reference y).background.toConfig.cast Φ.D₀.size_eq_N0), (fieldStep hs.reference y).background.toConfig.cast Φ.D₀.size_eq_N0⟩,
        ⟨0, 0, 0, _root_.CoreLean.current (aC Φ.D₀.toSeqDom) Φ.c.hG ((fieldStep hs.reference y).background.toConfig.cast Φ.D₀.size_eq_N0), 0⟩) ∧
      ∀ (n' : ℕ) (Zs : Set (Tor (ellT Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.mT))), PairData.HasRoom Φ.Q₀ Φ.ρ n' (Φ.ρ.θ * Φ.ρ.β / 8) Zs
        (⟨j, (stepLabel T Ω R Λ).toDomainSeq.toSeqDom.Ω, C.toScales.toTorus (A ∩ (stepLabel T Ω R Λ).support), (fieldStep hs.reference y).background.toConfig.cast Φ.D₀.size_eq_N0,
          _root_.CoreLean.current (aC Φ.D₀.toSeqDom) Φ.c.hG ((fieldStep hs.reference y).background.toConfig.cast Φ.D₀.size_eq_N0), (fieldStep hs.reference y).background.toConfig.cast Φ.D₀.size_eq_N0⟩ :
          PairData Φ.D₀.toSeqDom N) :=
  strict_below_of_isLayerCritical 𝒲 (isLayerCritical_fieldStep (Λ := Λ) hs ht hf hR hW hε hεb h0 hy) hj A

end CoreLean.WilsonLoop

end
