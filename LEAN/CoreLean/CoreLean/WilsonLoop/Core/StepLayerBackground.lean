module

public import CoreLean.WilsonLoop.Core.BackgroundLayers
public import CoreLean.WilsonLoop.Core.DensityMargin
public import CoreLean.WilsonLoop.Core.DensityTermZones
public import CoreLean.WilsonLoop.Core.StepLayerData

/-!
# The background of the new term is regular in every layer

Core (`BALABAN_CORE.tex`), `prop:history-regular`(ii), `lem:step-plaquettes`, the step: the background of the new label is compared with that of the old one. Its averages on the layers of the old label
are the old data, except on the bonds with an end in `Ω_{n+1}`, where the tests bound the deviation. So the plaquettes with the lowest layer `l ≤ n` change by `C ε_n L^{-16 max(n-l-1,0)}`, and those in
`Ω_{n+1}` are at most `2B₃ε_{n+1}`.

## Main statements

* `HistoryTests.StepIdentitySetting.background_bounds`: the two bounds of `lem:old-tests`(ii) at the background of a fibre.
* `CoreTerm.lowestPlaq_fieldStep`: the bounds of the background in the layers.
-/

@[expose] public section

open Finset
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The plaquettes on the support do not depend on the representative of the minimal orbit.** -/
theorem MinimalOrbit.plaqDev_eq {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {r : ℝ} {hr : G.IsLogRadius r} {W : Finset (Site S.size)} {hG : G.LieInput} {a₀v a₁v B₃ : ℝ}
    (H : MinimalOrbit hr D W hG a₀v a₁v B₃) (ha : 0 ≤ a₁v) {V : Data G S} (hV : IsRegularData hr D W V a₁v) {U U' : SupportField G W} (hU : IsMinimal hr D W hG a₀v V U)
    (hU' : IsMinimal hr D W hG a₀v V U') (B B' : GField G S.size) {p : Site S.size × Fin 4 × Fin 4} (hp : plaqCorners p.1 p.2.1 p.2.2 ⊆ W) :
    plaqDev (U'.extend B') p = plaqDev (U.extend B) p := by
  obtain ⟨u, hu⟩ := H.isMinimal_orbit V a₁v ha le_rfl hV U U' hU hU'
  have e1 : U' = (u : GaugeTransform G.carrier S.size) • U := hu.symm
  rw [e1, plaqDev_congr ((SupportField.eqOnBondsIn_extend B' ((u : GaugeTransform G.carrier S.size) • B) _).mono hp), SupportField.extend_smul]
  exact plaqDev_gauge _ _ p

variable [NeZero N] {r : ℝ} {L : ℕ}

/-- **The comparison of the plaquettes at the tests of a cube system.** -/
theorem MinimiserConstants.IsLayerPlaqConstants.at_cubeTest {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {c Cp : ℝ} (h : K.IsLayerPlaqConstants hr hG eMc c Cp)
    {C : CubeSystem} (hCL : C.L = L) (heMc : eMc ≤ C.mT) (heM : eMc ≤ C.eM) {P : CubeTestParams C G} (hP : P = K.cubeTestParams hr hG C eMc heMc) {𝔱 : TransportRule G C.toScales}
    (ht : 𝔱 = TransportRule.mean C.toScales P.hr P.hG) {D D' : DomainSeq C.toScales C.eM C.eM_le_mT 27} (hΩ : ∀ i, D'.Ω i ⊆ D.Ω i) {heM₁ : K.eM₁ ≤ C.mT + C.k}
    (W : D.Support K.eM₁ heM₁ K.R₂) (W' : D'.Support K.eM₁ heM₁ K.R₂) (hW : W'.sites ⊆ W.sites) {V V' : Data G C.toScales} (hV : IsRegularData P.hr D W.sites V c)
    (hV' : IsRegularData P.hr D' W'.sites V' c) {F F' : GField G C.size} (hF : stepBackgroundField P.hr D W.sites P.hG 𝔱 P.a₀v P.a₁v V = F)
    (hF' : stepBackgroundField P.hr D' W'.sites P.hG 𝔱 P.a₀v P.a₁v V' = F') {β : ℝ} (hβ : 0 ≤ β) (hβc : β ≤ c) {n : ℕ} (hn : n ≤ C.k) (hJ : D'.Ω (n + 1) = ∅)
    (hd : ∀ i (hi : i ≤ C.k), ∀ b ∈ D'.layerBonds i hi, (C.cells i hi).centre b.2 ∈ W'.sites → (C.cells i hi).centre (b.2 + unit _ b.1) ∈ W'.sites →
      ‖((fieldAverage C.toScales P.hr i hi F b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - (V' i b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ)‖ ≤ β ∧
      (fieldAverage C.toScales P.hr i hi F b.1 b.2 ≠ V' i b.1 b.2 → (C.cells i hi).centre b.2 ∈ D'.Ω n))
    {μ ν : Fin 4} {x : Site C.size} {l : ℕ} (hl : l ≤ n) (hx : plaqCorners x μ ν ⊆ W'.sites ∩ D'.Ω l) (hx' : ¬ plaqCorners x μ ν ⊆ D'.Ω (l + 1)) :
    |(plaqDev F' (x, μ, ν) : ℝ) - plaqDev F (x, μ, ν)| ≤ Cp * ((((C.L : ℝ) ^ 16) ^ (n - l - 1))⁻¹ * β) * (C.spacing 0 / C.spacing l) ^ 2 := by
  subst hP
  subst ht
  obtain ⟨hc, -, H⟩ := h
  exact H hCL D D' heM le_rfl hΩ W W' hW hc.le le_rfl hV hV' F F' hF.symm hF'.symm hβ hβc hn hJ hd μ ν x l hl hx hx'

variable {C : CubeSystem} {n : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}

namespace HistoryTests.StepIdentitySetting

variable {H : HistoryTests C G} {ℓ : Label C n} {T : H.StepIdentitySetting O K hr hG eMc ℓ hk} {σ : ℓ.StepChoice hk} {Vout : ℓ.stepOutBonds σ.region → G.carrier}
  {w : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier}

/-- **The background of a fibre of the step** (Core, `lem:old-tests`(ii)), at a field `V_n` at which the tests of the step pass: its average of the order `n` differs from `V_n` by at most `C₁₂ε_n` on the
bonds with an end in `Ω_{n+1}`, and its plaquettes in `Ω_{n+1}` are at most `2B₃ε_{n+1}(a₀/a_{n+1})²`. -/
theorem background_bounds (hw : w ∈ T.regularSet σ.region Vout) {A : ℓ.regionUnitBonds σ.region → LieSpace H.cubeTest.hG} (hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n))
    (hT : H.StepTestsPass ℓ σ (H.stepField ℓ T.hLR σ.region (T.W σ.region).sites T.V T.g A w (T.outField σ.region Vout))) :
    (∀ b ∈ C.stepBonds hk σ.region, bondDeviation (H.stepField ℓ T.hLR σ.region (T.W σ.region).sites T.V T.g A w (T.outField σ.region Vout))
      (fieldAverage C.toScales H.cubeTest.hr n hk.le (T.fibreStep σ w Vout).background) b ≤ ENNReal.ofReal O.C₁₂ * H.ε n) ∧
    (ℓ.stepSeq T.hLR σ.region).HasSmallPlaquettes (n + 1) (T.fibreStep σ w Vout).background (2 * K.B₃ * (H.ε (n + 1)).toReal) := by
  have hp := T.isStepCoordinatePoint_stepRadius hw
  have hAn := T.norm_lieForm_stepScaledFluct_le σ.region hA
  have hM := H.stepAverage_stepField hp hAn
  have hev := H.stepEvaluationField_stepField σ (T.W σ.region) K.R₂_pos hp hAn
  have hnew : H.OldTestsNewRegular O ℓ σ T.hLR (H.stepField ℓ T.hLR σ.region (T.W σ.region).sites T.V T.g A w (T.outField σ.region Vout)) T.V (T.support σ) T.ε :=
    { T.oldTestsParams σ with
      isRegularData := by
        rw [support_sites, Label.toDomainSeq_step]
        exact H.isRegularData_afterStep_stepField hp hAn }
  have hM₁ : H.cubeTest.M₁ ≤ C.L ^ H.cubeTest.eMc := by
    rw [T.minimiserSetting.cubeTest_eq]
    exact (Nat.le_mul_of_pos_left _ K.R₂_pos).trans T.minimiserSetting.R₂_mul_M₁_le
  have hmin := T.minimiserSetting.minimiserHyp T.minimiserSetting.eMc_le_eM _ (T.support σ)
  have hold := T.holds.oldTestsRegular_of_new T.hyp.numbers hT hnew hM₁ hmin.a₀v_nonneg hmin.a₀v_le
  have hbg : H.stepMinimiser ℓ σ T.hLR (T.W σ.region).sites T.V (H.stepField ℓ T.hLR σ.region (T.W σ.region).sites T.V T.g A w (T.outField σ.region Vout)) = (T.fibreStep σ w Vout).background := by
    rw [H.stepMinimiser_eq_stepMinimiserAt, hM, stepNewField, GField.restrict_glue, T.background_fibreStep hw]
    exact H.stepMinimiserAt_congr (T.W σ.region) K.R₂_pos (stepField_mem_extensions T.g A)
  constructor
  · have h1 := T.holds.bondDeviation_le n hk ℓ σ T.hLR _ T.V T.minimiserSetting.eM₁_le (T.support σ) T.ε T.hyp.numbers hT hold
    rw [support_sites, H.stepEvaluationField_eq, hbg] at h1
    exact h1
  · have h1 := T.holds.hasSmallPlaquettes n hk ℓ σ T.hLR _ T.V T.minimiserSetting.eM₁_le (T.support σ) T.ε T.hyp.numbers hT hold
    rw [support_sites, hbg, Label.toDomainSeq_step] at h1
    exact h1

end HistoryTests.StepIdentitySetting

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable {t : CoreTerm C G n} {c : DensityConstants C G} {D : DensityCouplings N C} {f : t.ComponentForm} {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk}
  {hT : T.HasReferenceFamilies} {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx} {t' : ℝ≥0∞}

/-- **The plaquettes of the background of the step by their lowest layer** (Core, `prop:history-regular`(ii), a step), where there is a field of the old term: for `n ≥ 1`
those of a layer `l ≤ n` are at most the number of the old background plus `C C₁₂ ε_n L^{-16 max(n-l-1,0)}`, those of `Ω_{n+1}` are at most `2B₃ε_{n+1}`, and for `n = 0` those of the layer `0` are
bounded by the regularity of the new data. -/
theorem lowestPlaq_fieldStep {cp Cp : ℝ} (hP : K.IsLayerPlaqConstants hr hG eMc cp Cp) {S : DensitySpaces N C} (ht : t.IsDensityTerm c D S) (hf : f.StateLocal) {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hN : c.historyTests.BoundaryChangeNumbers B O n T.ε) (hΛn : t.label.stepOuter Ω ⊆ (T.W Ω).sites) (hR : R ⊆ t.label.regionInnerCubes Ω)
    (hϑ : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius O n)) (hW : (stepLabel T Ω R Λ).supportPlus ⊆ (T.W Ω).sites)
    (hε₀ : 0 ≤ c.historyTests.newDataConstant T.ε) (hεa : c.historyTests.newDataConstant T.ε ≤ c.cubeTest.a₁v) (hε : c.historyTests.newDataConstant T.ε ≤ cp) {δ α α' : ℕ → ℝ}
    (hreg : t.HasRegularLayers c δ α) (hδ : ∀ j ≤ n, δ j ≤ cp ∧ δ j ≤ c.cubeTest.a₁v) (hβ : O.C₁₂ * (c.historyTests.ε n).toReal ≤ cp)
    (hlay : 1 ≤ n → ∀ l ≤ n, α l + Cp * ((((C.L : ℝ) ^ 16) ^ (n - l - 1))⁻¹ * (O.C₁₂ * (c.historyTests.ε n).toReal)) ≤ α' l)
    (h0 : n = 0 → K.B₃ * c.historyTests.newDataConstant T.ε ≤ α' 0) (htop : 2 * K.B₃ * (c.historyTests.ε (n + 1)).toReal ≤ α' (n + 1))
    {y : t.stepTermField c f T Ω R Λ} (hy : HasOldField hT y) :
    (stepLabel T Ω R Λ).toDomainSeq.LowestPlaq (stepLabel T Ω R Λ).supportPlus (n + 1) α' (fieldStep hT y).background := by
  intro l hl μ ν x hx hx'
  obtain ⟨hw, -, A, hA, V, hV, hext, hTP, hxh, hχ⟩ := hy
  have hdx := hf.data_fibrePoint_restrict (stepTermFibre y) hext
  set x₀ := f.fibrePoint (stepTermFibre y) (GField.restrict t.haarBonds V) with hx₀
  have hs := T.minimiserSetting
  have h5 : (stepLabel T Ω R Λ).toDomainSeq = t.label.stepSeq T.hLR Ω := Label.toDomainSeq_step (hLR := T.hLR) (.ofCascade Ω R Λ)
  rw [h5] at hx hx'
  have hxW : plaqCorners x μ ν ⊆ (stepLabel T Ω R Λ).supportPlus := hx.trans inter_subset_left
  have hxΩ : plaqCorners x μ ν ⊆ (t.label.stepSeq T.hLR Ω).Ω l := hx.trans inter_subset_right
  subst hV
  obtain ⟨b1, b2⟩ := (T.componentFibre hT f (stepTermFibre y)).background_bounds (σ := .ofCascade Ω R Λ) hw hA hTP
  have hF : stepBackgroundField c.cubeTest.hr (t.label.stepSeq T.hLR Ω) (T.W Ω).sites c.cubeTest.hG c.historyTests.𝔱 c.cubeTest.a₀v c.cubeTest.a₁v (t.stepTermData c f T Ω R Λ y) =
      (fieldStep hT y).background := ((T.componentFibre hT f (stepTermFibre y)).background_fibreStep (σ := .ofCascade Ω R Λ) hw).symm
  set F := (fieldStep hT y).background with hFdef
  have hmin := hs.minimiserHyp hs.eMc_le_eM (t.label.stepSeq T.hLR Ω) (T.W Ω)
  have hwr : IsRegularData c.cubeTest.hr (t.label.stepSeq T.hLR Ω) (T.W Ω).sites (t.stepTermData c f T Ω R Λ y) (c.historyTests.newDataConstant T.ε) := hw
  show (plaqDev F (x, μ, ν) : ℝ) ≤ α' l * (C.spacing 0 / C.spacing l) ^ 2
  have hq : 0 ≤ (C.spacing 0 / C.spacing l) ^ 2 := sq_nonneg _
  rcases hl.eq_or_lt with rfl | hl'
  · exact (b2 x μ ν hxΩ).trans (mul_le_mul_of_nonneg_right htop hq)
  have hln : l ≤ n := Nat.lt_succ_iff.1 hl'
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · -- the order zero
    have hl0 : l = 0 := by omega
    subst hl0
    have hU := axialMinimiser_mem_regularFields (𝔱 := c.historyTests.𝔱) hmin.two_mul_L_le hmin.containsLayerBlocks hmin.containsΩOneBonds hmin.minimalOrbit hε₀ hεa hwr
    rw [← hF]
    exact (plaqDev_extend_le_of_mem_regularFields _ c.cubeTest.hG (mul_nonneg K.B₃_pos.le hε₀) hU _ (Nat.zero_le _) (subset_inter (hxW.trans hW) hxΩ)).trans
      (mul_le_mul_of_nonneg_right (h0 hn0) hq)
  -- the old label
  have hWp : (stepLabel T Ω R Λ).supportPlus = t.label.supportPlus := Label.step_supportPlus (.ofCascade Ω R Λ) T.hLR hn
  have hΩe : ∀ i, i ≠ n + 1 → (t.label.stepSeq T.hLR Ω).Ω i = t.label.toDomainSeq.Ω i := fun i hi => Label.stepSeq_Ω_of_ne Ω hi
  have hΩ0 : t.label.toDomainSeq.Ω (n + 1) = ∅ := t.label.Ω_of_lt (n + 1) (Nat.lt_succ_self n)
  have hxo : plaqCorners x μ ν ⊆ t.label.supportPlus ∩ t.label.toDomainSeq.Ω l := subset_inter (hWp ▸ hxW) (hΩe l (by omega) ▸ hxΩ)
  have hxo' : ¬ plaqCorners x μ ν ⊆ t.label.toDomainSeq.Ω (l + 1) := fun h => by
    rcases hln.eq_or_lt with rfl | h1
    · rw [hΩ0] at h
      exact notMem_empty _ (h (plaqCorners_subset_iff.1 subset_rfl).1)
    · exact hx' (hΩe (l + 1) (by omega) ▸ h)
  have hb : K.R₂ * C.L ^ K.eM₁ ≤ C.L ^ eMc := (congrArg (fun l => K.R₂ * l ^ K.eM₁) hs.L_eq).trans_le hs.R₂_mul_M₁_le
  have hM : C.L ^ eMc * C.L ^ 2 ≤ C.M := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right C.L_pos hs.eMc_add_two_le
  let W' := t.label.supportPlusSupport (R₂ := K.R₂) hs.eM₁_le ((K.eM₁_le_of_mul_le (hs.L_eq ▸ hs.R₂_mul_M₁_le)).trans ((Nat.le_add_right _ 2).trans hs.eMc_add_two_le))
    (hb.trans ((Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)).trans hM))
  have hmin' := hs.minimiserHyp hs.eMc_le_eM t.label.toDomainSeq W'
  have hro : ∀ ε, (∀ j ≤ n, δ j ≤ ε) → IsRegularData c.cubeTest.hr t.label.toDomainSeq W'.sites (t.data x₀) ε := fun ε h => (hreg.dataRegular hn h) x₀ hxh hχ
  -- the old background is a representative of the minimal orbit
  have hold : (plaqDev (stepBackgroundField c.cubeTest.hr t.label.toDomainSeq W'.sites c.cubeTest.hG c.historyTests.𝔱 c.cubeTest.a₀v c.cubeTest.a₁v (t.data x₀)) (x, μ, ν) : ℝ) ≤
      α l * (C.spacing 0 / C.spacing l) ^ 2 := by
    have h1 := axialMinimiser_isMinimal_isAxialGaugeOn (𝔱 := c.historyTests.𝔱) hmin'.two_mul_L_le hmin'.containsLayerBlocks hmin'.containsΩOneBonds hmin'.minimalOrbit hmin'.a₁v_nonneg
      (hro _ fun j hj => (hδ j hj).2)
    have h2 := hmin'.minimalOrbit.plaqDev_eq hmin'.a₁v_nonneg (hro _ fun j hj => (hδ j hj).2) (ht.background_isMinimal hn x₀ hxh hχ) h1.1 (t.data x₀).background (t.data x₀).background
      (p := (x, μ, ν)) (hxo.trans inter_subset_left)
    exact (congrArg ((↑) : ℝ≥0 → ℝ) h2).trans_le ((hreg hn x₀ hxh hχ).2 l hln μ ν x hxo hxo')
  -- the averages of the new background on the layers of the old label
  have hdata : ∀ i (hi : i ≤ C.k), ∀ b ∈ (t.label.stepSeq T.hLR Ω).layerBonds i hi, (C.cells i hi).centre b.2 ∈ (T.W Ω).sites → (C.cells i hi).centre (b.2 + unit _ b.1) ∈ (T.W Ω).sites →
      fieldAverage C.toScales c.cubeTest.hr i hi F b.1 b.2 = t.stepTermData c f T Ω R Λ y i b.1 b.2 := by
    rw [← hF]
    exact (axialMinimiser_isMinimal_isAxialGaugeOn (𝔱 := c.historyTests.𝔱) hmin.two_mul_L_le hmin.containsLayerBlocks hmin.containsΩOneBonds hmin.minimalOrbit hmin.a₁v_nonneg
      (hwr.mono hεa)).1.1.2
  have hβ0 : 0 ≤ O.C₁₂ * (c.historyTests.ε n).toReal := mul_nonneg O.C₁₂_nonneg ENNReal.toReal_nonneg
  -- the bonds of the old layers
  have hbonds : ∀ i (hi : i ≤ C.k), ∀ b ∈ t.label.toDomainSeq.layerBonds i hi, (C.cells i hi).centre b.2 ∈ W'.sites → (C.cells i hi).centre (b.2 + unit _ b.1) ∈ W'.sites →
      ‖((fieldAverage C.toScales c.cubeTest.hr i hi F b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - (t.data x₀ i b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ)‖ ≤
        O.C₁₂ * (c.historyTests.ε n).toReal ∧
      (fieldAverage C.toScales c.cubeTest.hr i hi F b.1 b.2 ≠ t.data x₀ i b.1 b.2 → (C.cells i hi).centre b.2 ∈ t.label.toDomainSeq.Ω n) := by
    intro i hi b hbl hb1 hb2
    have hb1' : (C.cells i hi).centre b.2 ∈ (T.W Ω).sites := hW (hWp.symm ▸ hb1)
    have hb2' : (C.cells i hi).centre (b.2 + unit _ b.1) ∈ (T.W Ω).sites := hW (hWp.symm ▸ hb2)
    obtain ⟨g1, g2, g3⟩ := DomainSeq.mem_layerBonds _ |>.1 hbl
    have hzero : fieldAverage C.toScales c.cubeTest.hr i hi F b.1 b.2 = t.data x₀ i b.1 b.2 →
        ‖((fieldAverage C.toScales c.cubeTest.hr i hi F b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - (t.data x₀ i b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ)‖ ≤
          O.C₁₂ * (c.historyTests.ε n).toReal ∧ (fieldAverage C.toScales c.cubeTest.hr i hi F b.1 b.2 ≠ t.data x₀ i b.1 b.2 → (C.cells i hi).centre b.2 ∈ t.label.toDomainSeq.Ω n) := fun h => by
      refine ⟨?_, fun h1 => absurd h h1⟩
      rw [h, sub_self, norm_zero]
      exact hβ0
    rcases lt_trichotomy i n with hin | rfl | hin
    · refine hzero ((hdata i hi b ((DomainSeq.mem_layerBonds _).2 ⟨?_, ?_, ?_⟩) hb1' hb2').trans ?_)
      · rw [hΩe i (by omega)]; exact g1
      · rw [hΩe (i + 1) (by omega)]; exact g2
      · rw [hΩe (i + 1) (by omega)]; exact g3
      · rw [hdx, stepTermData_of_lt y hin, Function.update_of_ne hin.ne]
    · by_cases hbS : b ∈ C.stepBonds hk Ω
      · have h1 := b1 b hbS
        have h2 : ‖(((t.data x₀ i b.1 b.2 * (fieldAverage C.toScales c.cubeTest.hr i hi F b.1 b.2)⁻¹ : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
            O.C₁₂ * (c.historyTests.ε i).toReal := by
          rw [hdx, Function.update_self]
          have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top T.hyp.numbers.ε_ne_top) h1
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal O.C₁₂_nonneg] at h3
          exact h3
        constructor
        · set a := fieldAverage C.toScales c.cubeTest.hr i hi F b.1 b.2
          set v := t.data x₀ i b.1 b.2
          have e1 : ((a : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - ((v : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) =
              -((((v * a⁻¹ : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) * ((a : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) := by
            have e2 : (((v * a⁻¹ : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) * ((a : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) =
                ((v : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) := by
              rw [← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel_right]
            rw [neg_mul, sub_mul, e2, one_mul, neg_sub]
          refine (congrArg norm e1).trans_le ?_
          refine (norm_mul_le _ _).trans ?_
          rw [norm_neg]
          exact (mul_le_of_le_one_right (norm_nonneg _) (RetainedSmallField.norm_unit_le_one (G.unitary _ a.2))).trans h2
        · intro _
          have hΩn : (stepLabel T Ω R Λ).Ω i = t.label.Ω i := t.label.step_Ω_of_ne (.ofCascade Ω R Λ) T.hLR (by omega)
          have hΩs := Label.step_Ω_succ (.ofCascade Ω R Λ) T.hLR
          show (C.cells i hi).centre b.2 ∈ t.label.Ω i
          rw [← hΩn]
          have hpM : C.L ^ i ≤ 27 * C.M * C.L ^ i := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) (pow_pos C.L_pos _))
          rcases C.mem_stepBonds.1 hbS with h3 | h3
          · exact (stepLabel T Ω R Λ).mem_Ω_of_dinf_le le_rfl (hΩs.symm.subset h3) (by rw [dinf_self]; exact Nat.zero_le _)
          · exact (stepLabel T Ω R Λ).mem_Ω_of_dinf_le le_rfl (hΩs.symm.subset h3) ((CubeGrid.dinf_centre_add_unit_le (C.cells i hi) b.2 b.1).trans hpM)
      · have hn1 : ∀ z, z ∈ (t.label.stepSeq T.hLR Ω).Ω (i + 1) → z ∈ (C.r (i + 1) hk).unionSites Ω := fun z hz => Label.stepSeq_Ω_succ (hLR := T.hLR) Ω ▸ hz
        refine hzero ((hdata i hi b ((DomainSeq.mem_layerBonds _).2 ⟨?_, fun h => hbS (C.mem_stepBonds.2 (Or.inl (hn1 _ h))), fun h => hbS (C.mem_stepBonds.2 (Or.inr (hn1 _ h)))⟩) hb1' hb2').trans ?_)
        · rw [hΩe i (by omega)]; exact g1
        · rw [hdx, stepTermData_self, Function.update_self]
          exact (c.historyTests.stepField_apply_of_notMem hbS).symm
    · exact absurd hbl (by rw [t.label.layerBonds_of_lt hi hin]; exact notMem_empty _)
  have key : |(plaqDev (stepBackgroundField c.cubeTest.hr t.label.toDomainSeq W'.sites c.cubeTest.hG c.historyTests.𝔱 c.cubeTest.a₀v c.cubeTest.a₁v (t.data x₀)) (x, μ, ν) : ℝ) -
      plaqDev F (x, μ, ν)| ≤ Cp * ((((C.L : ℝ) ^ 16) ^ (n - l - 1))⁻¹ * (O.C₁₂ * (c.historyTests.ε n).toReal)) * (C.spacing 0 / C.spacing l) ^ 2 := by
    refine hP.at_cubeTest hs.L_eq hs.eMc_le_mT ((Nat.le_add_right _ 2).trans hs.eMc_add_two_le) hs.cubeTest_eq (T.oldTestsParams (.ofCascade Ω R Λ)).usesMeanTransports
      (D := t.label.stepSeq T.hLR Ω) (D' := t.label.toDomainSeq) (fun i => by
        by_cases hi : i = n + 1
        · subst hi; rw [hΩ0]; exact empty_subset _
        · rw [hΩe i hi]) (T.W Ω) W' (show t.label.supportPlus ⊆ _ from hWp ▸ hW) (hwr.mono hε) (hro _ fun j hj => (hδ j hj).1) hF rfl hβ0 hβ hk.le hΩ0 hbonds hln hxo hxo'
  have h1 := (abs_le.1 key).1
  have h2 := mul_le_mul_of_nonneg_right (hlay hn l hln) hq
  rw [add_mul] at h2
  linarith only [h1, h2, hold]

end CoreTerm

end WilsonLoop

end CoreLean

end
