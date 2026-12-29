module

public import CoreLean.WilsonLoop.Core.StepSummand
public import CoreLean.WilsonLoop.Core.TorusWeightSymm
public import CoreLean.WilsonLoop.Core.TrivialFactorSymmetry

@[expose] public section

/-!
# The new term without large fields keeps the invariance

Core (`BALABAN_CORE.tex`), proof of `lem:collected-terms`(iii). A new term without large fields belongs to `Ω_{n+1} = Λ_{n+1} = 𝕋`, `𝖱 = ∅` and to an old term without large fields
(`Label.NoLargeFields.of_step`). It is the image of the old one under the average, with the weight `torusWeight`, which is invariant under the symmetries of the grid where the plaquettes of `V_n` are
small; `lem:old-tests`(i) gives this smallness (`HistoryTests.plaqDev_le_of_tests`). So the invariance of the measure passes to the new term (`StepFrame.IsNewSummandTerm.carriesSymmetry`).
-/

open Finset MeasureTheory
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid Blocks

open DensityTerm.ComponentForm HistoryTests CoreTerm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {hk : n < C.k}

namespace Label

variable {ℓ : Label C n}

/-- **The choice of a step to a label without large fields.** -/
theorem NoLargeFields.of_step {σ : ℓ.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)} (h : (ℓ.step σ hLR).NoLargeFields) :
    ℓ.NoLargeFields ∧ σ.newΛ = univ ∧ σ.region.1 = univ := by
  have h1 : (C.r (n + 1) hk).unionSites σ.newΛ = univ := (ℓ.step_Λ_succ σ hLR).symm.trans h
  have h2 : σ.newΛ = univ := (C.r (n + 1) hk).unionSites_injective (h1.trans (C.r (n + 1) hk).unionSites_univ.symm)
  have h3 : σ.region.1 = univ := univ_subset_iff.1 (h2 ▸ σ.newΛ_subset_region)
  refine ⟨univ_subset_iff.1 ?_, h2, h3⟩
  have h4 := ℓ.unionSites_subset_Λ_of_mem_newRegions σ.region.2
  rwa [h3, unionSites_univ] at h4

/-- **The full region is a region of a step** from a label without large fields. -/
theorem NoLargeFields.univ_mem_newRegions (h : ℓ.NoLargeFields) : (univ : Finset (C.r (n + 1) hk).Idx) ∈ ℓ.newRegions hk := by
  refine mem_newRegions.2 ⟨∅, empty_subset _, ∅, empty_subset _, ?_⟩
  have h1 : ℓ.largeCubes n hk.le = ∅ := eq_empty_of_forall_notMem fun c hc => by
    have h2 := mem_inner.1 hc ((C.pi n hk.le).centre_mem_sites c)
    rw [h.Z_eq_empty le_rfl] at h2
    exact notMem_empty _ h2
  rw [newΩ, D₂, Zp, h1, meet_empty, meet_empty, enlarge_empty, enlargeIter_empty, enlargeIter_empty, union_empty, compl_compl, enlargeIter_empty, union_empty, compl_empty]

/-- The region `Λ_{n+1}` of the choice `(𝕋, ∅, 𝕋)` is `𝕋`. -/
theorem newΛ_ofCascade_univ {Ω : ℓ.newRegions hk} (hΩ : Ω.1 = univ) : (StepChoice.ofCascade (ℓ := ℓ) Ω ∅ univ).newΛ = univ :=
  StepChoice.newΛ_ofCascade (CubeSystem.mem_cascadeRegions.2 ⟨∅, by rw [empty_inter, hΩ]; exact C.cascadeRegion_univ ∅⟩)

/-- The choice `(𝕋, ∅, 𝕋)` gives a label without large fields. -/
theorem noLargeFields_step_univ {Ω : ℓ.newRegions hk} (hΩ : Ω.1 = univ) {hLR : 27 < 8 * C.L * C.R (n + 1)} : (ℓ.step (.ofCascade Ω ∅ univ) hLR).NoLargeFields := by
  exact (ℓ.step_Λ_succ _ hLR).trans (by rw [newΛ_ofCascade_univ hΩ, unionSites_univ])

end Label

/-- **The plaquettes of `V_n` are small where the tests of the full region do not vanish** (Core, `lem:old-tests`(i)). -/
theorem HistoryTests.plaqDev_le_of_tests {H : HistoryTests C G} {O : OldTestsConstants} {eM₁ R₂ : ℕ} {B₃ : ℝ} (hO : O.Holds H eM₁ R₂ B₃) (hnum : H.OldTestsNumbers O n) {ℓ : Label C n}
    {Ω : ℓ.newRegions hk} (hΩ : Ω.1 = univ) (hM₁ : H.cubeTest.M₁ ≤ C.L ^ H.cubeTest.eMc) (ha₀ : 0 ≤ H.cubeTest.a₀v) (hc : H.cubeTest.a₀v ≤ regAvgSmallConst G H.cubeTest.r C.L)
    {V : GField G (C.cellNum n)} (h1 : H.regionTest (n + 1) hk univ (stepAverage C.toScales H.cubeTest.hr n hk V) ≠ 0) (h2 : H.deviationTestProduct n hk univ V ≠ 0)
    {q : Site (C.cellNum n) × Fin 4 × Fin 4} (hq : q.2.1 < q.2.2) : (plaqDev V q : ℝ) ≤ 2 * (H.ε n).toReal := by
  let σ : ℓ.StepChoice hk := .ofCascade Ω ∅ univ
  have e1 : ℓ.stepTestRegion σ.region = univ := by
    rw [Label.stepTestRegion, show σ.region.1 = univ from hΩ, univ_subset_iff.1 (subset_enlargeIter 2 univ), unionSites_univ]
  have hT : H.StepTestsPass ℓ σ V := by
    rw [StepTestsPass, e1]
    exact ⟨by rwa [H.regionTest_of_ne_zero n.succ_ne_zero] at h1, h2⟩
  have hR : 50 ≤ C.R n := hnum.fifty_le_R.trans (Nat.pow_le_pow_right C.L_pos (C.eR_succ_le n hk))
  let x := (C.cells n hk.le).centre q.1
  have hx : x ∈ DomainSeq.plaqCornerSites n hk.le q := DomainSeq.centre_mem_plaqCornerSites_of_mem _ (by simp [plaqCorners])
  have hin : (C.s n hk.le).cubeOf x ∈ (C.s n hk.le).inner ((C.r (n + 1) hk).unionSites (enlarge ↑σ.region)) := by
    rw [show σ.region.1 = univ from hΩ, univ_subset_iff.1 (subset_enlarge univ), unionSites_univ, inner_univ]
    exact mem_univ _
  exact CubeTestParams.plaqDev_le_of_plaquetteTest_le hnum.eMc_le_eM₂ hM₁ ((by norm_num : 20 ≤ 50).trans hR) ENNReal.toReal_nonneg ha₀ hc
    ((hO.plaquetteTest_le n hk ℓ σ V hnum hT _ hin).trans_eq (ENNReal.ofReal_toReal hnum.ε_ne_top).symm)
    (plaqCornerSites_subset_cubeSupport ((by norm_num : 0 < 50).trans_le hR) hq.ne hx)

/-- **The extended couplings are real** if the couplings and the new families are. -/
theorem DensityCouplings.IsRealOnReal.extend {D : DensityCouplings N C} {𝔘 𝔓 : (j : ℕ) → (hj : j ≤ C.k) → PairSets N (C.pi j hj)} (h : D.IsRealOnReal G 𝔘 𝔓 n) {β βc : ℝ}
    {E Ec : (hj : n + 1 ≤ C.k) → RegularFamily N (C.pi (n + 1) hj) (C.cells (n + 1) hj)} (hE : ∀ hj, (E hj).IsRealOnReal G (𝔘 (n + 1) hj)) (hEc : ∀ hj, (Ec hj).IsRealOnReal G (𝔓 (n + 1) hj)) :
    (D.extend n β βc E Ec).IsRealOnReal G 𝔘 𝔓 (n + 1) where
  regular j hj h1 hjn := by
    rcases eq_or_ne j (n + 1) with rfl | hne
    · rw [DensityCouplings.extend_E_self]; exact hE hj
    · rw [DensityCouplings.extend_E_of_ne _ _ _ _ _ hne]; exact h.regular j hj h1 (by omega)
  regularC j hj h1 hjn := by
    rcases eq_or_ne j (n + 1) with rfl | hne
    · rw [DensityCouplings.extend_Ec_self]; exact hEc hj
    · rw [DensityCouplings.extend_Ec_of_ne _ _ _ _ _ hne]; exact h.regularC j hj h1 (by omega)

namespace StepFrame

variable {Φ : StepFrame C G} {t : CoreTerm C G n} {D Dc' : DensityCouplings N C} {f : t.ComponentForm} {O : OldTestsConstants} {B : BoundaryChangeConstants}
  {T : Φ.c.historyTests.StepIdentitySetting O Φ.c.minimiser Φ.c.hr Φ.c.hG Φ.c.eMc t.label hk} {t' : ℝ≥0∞} {hn₀ : n ≤ Φ.D₀.toSeqDom.k} {hk₀ : n + 1 ≤ Φ.D₀.toSeqDom.k}
  {Rf Rf' : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)} {a : ℝ} {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx} {u : CoreTerm C G (n + 1)}

/-- **A new term of a step keeps the invariance** (Core, the proof of `lem:collected-terms`(iii)). -/
theorem IsNewSummandTerm.carriesSymmetry (ht : Φ.IsStepTerm hn₀ Rf D t) (hf : f.StateLocal) (hs : IsSplitSetting Φ.c D f T B t') (hR : R ⊆ t.label.regionInnerCubes Ω)
    (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ) (hΛc : Λ ⊆ C.cascadeStart hk Ω R) (hmean : Φ.c.historyTests.UsesMeanTransports) (hpos : D.IsRealOnReal G (Φ.Sp.regularPairs Φ.c) Φ.Sp.derived n)
    (hpos' : Dc'.IsRealOnReal G (Φ.Sp.regularPairs Φ.c) Φ.Sp.derived (n + 1))
    (hε : (C.L : ℝ) ^ 2 * (Φ.c.historyTests.ε n).toReal ≤ regAvgSmallConst G Φ.c.r C.L)
    (hu : Φ.IsNewSummandTerm hk hk₀ Rf' Dc' a t (.ofCascade Ω R Λ) (fun F =>
      ∫ y, t.stepTermIntegrand Φ.c D f T hs.reference Ω R t' Λ y • (F (t.stepTermToBlock Φ.c f T Ω R Λ y) : ℂ) ∂t.stepTermMeasure Φ.c f T Ω R Λ) u) :
    CarriesSymmetry a t u := by
  intro h0
  obtain ⟨⟨hLR, hlab⟩, hint, hterm, -, -⟩ := hu
  have h0' := h0
  rw [hlab] at h0'
  obtain ⟨h1, h2, h3⟩ := Label.NoLargeFields.of_step h0'
  refine ⟨h1, fun hts => ?_⟩
  -- the regions are the trivial ones
  replace h3 : Ω.1 = univ := h3
  obtain rfl : Λ = univ := hΛ.symm.trans h2
  obtain rfl : R = ∅ := by
    by_contra h4
    obtain ⟨c, hc⟩ := meet_nonempty (g := C.s (n + 1) hk) (G := C.r (n + 1) hk) (nonempty_iff_ne_empty.2 h4)
    exact (mem_sdiff.1 (hΛc (mem_univ c))).2 (subset_enlarge _ hc)
  -- the two terms are positive and integrable
  have hup : u.IsPositive := by
    have h4 := isPositive_mulFactor (hterm.isTerm.isPositive hpos') (-a)
    rwa [mulFactor_mulFactor, add_neg_cancel, mulFactor_zero] at h4
  have hui : Integrable u.integrand u.measure := by
    obtain ⟨b, hb⟩ := (u.mulFactor a).exists_norm_historyFactor_le (-a)
    have h4 := hterm.integrable.mul_bdd (g := (u.mulFactor a).historyFactor (-a)) ((u.mulFactor a).measurable_historyFactor (-a)).aestronglyMeasurable (Filter.Eventually.of_forall hb)
    refine h4.congr (Filter.Eventually.of_forall fun x => ?_)
    have h5 : u.historyFactor a x * u.historyFactor (-a) x = 1 := (congrFun (u.historyFactor_add a (-a)) x).symm.trans (by rw [add_neg_cancel, historyFactor_zero]; rfl)
    exact (mul_assoc _ _ _).trans ((congrArg (u.integrand x * ·) h5).trans (mul_one _))
  have hS := T.minimiserSetting
  have hO := T.isOldTestsConstants C Φ.c.historyTests hS.L_eq hS.eMc_le_mT hS.cubeTest_eq
  have hm := t.measurable_stepTermIntegrand Φ.c D f T hs.reference Ω ∅ t' univ ht.isTerm hs.isBoundaryChange hs.numbers (hs.outer Ω)
  have hI := ht.isTerm.integrable_stepTermIntegrand hf ht.integrable hs.bounded hs.invariant T hs.reference hs.regular hs.isBoundaryChange hs.numbers hs.outer hs.threshold hs.threshold_le Ω
    (Finset.mem_powerset.2 hR) univ
  have hL0 : (0 : ℝ) < (C.L : ℝ) ^ 2 := pow_pos (by exact_mod_cast C.L_pos) 2
  have hL2 : 2 ≤ C.L := C.three_le_L.trans' (by norm_num)
  have ha₀ : Φ.c.historyTests.cubeTest.a₀v ≤ regAvgSmallConst G Φ.c.historyTests.cubeTest.r C.L := by
    have h4 : Φ.c.minimiser.a₀v ≤ regAvgSmallConst G Φ.c.r C.L := Φ.c.minimiser.a₀v_le_regAvgSmallConst
    exact h4
  have hα : Real.sqrt N * (6 * (((C.L - 1) / 2 : ℕ) : ℝ) ^ 2 * (2 * (Φ.c.historyTests.ε n).toReal)) ≤ min (GaugeGroup.meanRadiusOf Φ.c.r) (1 / 4096) := by
    have e : (Φ.c.historyTests.ε n).toReal = (C.L : ℝ) ^ 2 * (Φ.c.historyTests.ε n).toReal / (C.L : ℝ) ^ 2 := (mul_div_cancel_left₀ _ hL0.ne').symm
    rw [e]
    exact le_min (sqrt_mul_le_meanRadiusOf_of_le_regAvgSmallConst Φ.c.hr.pos.le hL2 hε)
      (DomainSeq.sqrt_mul_le_inv_4096_of_le_regAvgSmallConst (S := C.toScales) (mul_nonneg hL0.le ENNReal.toReal_nonneg) hε)
  -- the term `u` is invariant
  have hus : u.IsSymmetric := by
    refine isSymmetric_of_image hts (ht.isTerm.isPositive hpos) hup hui (hk := hk) Φ.c.historyTests.cubeTest.hr (W := Φ.c.historyTests.torusWeight t.label hk T.g) ?_ (fun h hh V => ?_)
      fun F hF hFb => (hint F hF hFb).symm.trans (ht.isTerm.complexIntegral_stepTerm_univ h1 ht.integrable hf hs h3 hm hI hF hFb)
    · exact ((Φ.c.historyTests.measurable_groupedWeight t.label hk T.minimiserSetting T.g univ).comp
        (measurable_id.prodMk (measurable_stepAverage C.toScales Φ.c.historyTests.cubeTest.hr n hk))).mul (Φ.c.historyTests.measurable_torusPass T.minimiserSetting (heM₁ := T.minimiserSetting.eM₁_le))
    · exact Φ.c.historyTests.torusWeight_pullback hS.cubeTest_eq hmean hS.isMinimalOrbit ⟨hS.L_eq, hS.R₂_mul_M₁_le, hS.eMc_le_eM₂⟩ (mul_nonneg two_pos.le ENNReal.toReal_nonneg) hα
        (fun V h4 h5 q hq => plaqDev_le_of_tests hO T.hyp.numbers h3 Φ.c.M₁_le Φ.c.minimiser.a₀v_pos.le ha₀ h4 h5 hq) t.label T.g hh V
  -- the factor of the history
  have hb : Φ.c.minimiser.R₂ * C.L ^ Φ.c.minimiser.eM₁ ≤ C.L ^ Φ.c.eMc := (congrArg (fun l => Φ.c.minimiser.R₂ * l ^ Φ.c.minimiser.eM₁) hS.L_eq).trans_le hS.R₂_mul_M₁_le
  have hM : C.L ^ Φ.c.eMc * C.L ^ 2 ≤ C.M := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right C.L_pos hS.eMc_add_two_le
  have hM4 : 4 ≤ C.M := le_trans (Nat.pow_le_pow_left hL2 2) ((Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)).trans hM)
  obtain ⟨h6, h7, h8, h9⟩ := hS.minimalOrbit_cubeTest (u.label.supportPlusSupport (R₂ := Φ.c.minimiser.R₂) hS.eM₁_le
    ((Φ.c.minimiser.eM₁_le_of_mul_le hS.R₂_mul_M₁_le).trans ((Nat.le_add_right _ 2).trans hS.eMc_add_two_le))
    (hb.trans ((Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)).trans hM)))
  have hWL : u.label.toDomainSeq.ContainsLayerBlocks u.label.supportPlus :=
    DomainSeq.containsLayerBlocks_of_mem_of_dinf_le C.two_mul_L_le_mul_pow_eM fun x z hz h => u.label.mem_supportPlus_of_dinf_le hz ((h.trans (Nat.mul_le_mul_right _ (by norm_num : _ ≤ 8))).trans (by
      calc 8 * C.L = 2 * (4 * C.L) := by ring
        _ ≤ 2 * (C.M * C.L) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hM4)))
  exact hus.mulFactor h0 n.succ_ne_zero (hterm.isTerm.cutoff (n + 1) hk (Nat.succ_le_succ (Nat.zero_le _)) le_rfl) hterm.isTerm.data_eq_toBlock hterm.axial hWL h6 h7 h8 h9 a

end StepFrame

end CoreLean.WilsonLoop

end
