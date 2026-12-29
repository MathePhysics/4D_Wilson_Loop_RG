module

public import CoreLean.WilsonLoop.Core.FailedDeviationTest

/-!
# The action of a component at a failed test of the plaquettes

Every configuration of the set `𝒦_X` of a component has at a failed test of the plaquettes an action
of nearly `¼ (ε_{n+1}/B₃)²`, at every value of the fields outside the component (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:component-configurations`(iii), and the proof of
`lem:step-component-factor`).

The error of `lem:plaquette-test-action` is of the fourth order in the bound of the plaquettes of the
configuration, and the bound of the set `𝒦_X` is a fixed number, so that the error would not be small
against `ε²_{n+1}`.  We therefore apply the lemma to the background of the extension of `V_n` from the
neighbourhood of the test to the torus, whose plaquettes are bounded by those of `V_n`, and compare
the actions of the two configurations near the test, where the difference is exponentially small.

## Main statements

* `CoreLean.WilsonLoop.Label.quarter_sq_sub_sub_le_regionAction`: the bound.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid HistoryTests

namespace Label

variable {N : ℕ} [NeZero N] {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ}
  {hk : n < C.k} {κ : DensityConstants C G} {ℓ : Label C (n + 1)} {a₀ : ℝ}
  {heM₁ : κ.minimiser.eM₁ ≤ C.mT + C.k} {V : Data G C.toScales} {X : Finset (C.pi (n + 1) hk).Idx}

/-- **The action at a failed test of the plaquettes** (Core, `lem:component-configurations`(iii) for
`□' ∈ 𝖯`): let the plaquette test of `□'` exceed `ε` at a field `V'` which is the average of `V_n` near
`□'`, and let the plaquettes of `V_n` in the two layers of cubes of `𝗋_{n+1}` about `□'` be at most
`η`, with `30 LMR_{n+1} √N η ≤ a`.  Then every configuration of `𝒦_X` has within `¾ M R_{n+1} a_{n+1}` of
`□'` an action of at least
`¼ (ε/B₃)² - ½ C_A (2 L² B₃ a)⁴ - C_𝒦 (LMR_{n+1})⁴ a₁² e^{-δLMR_{n+1}}`, `C_A = 81 (2²⁷ N)²`, where `a₁` bounds the
data of `𝒦_X` and `2a`.  No condition is made on the fields away from `□'`. -/
theorem quarter_sq_sub_sub_le_regionAction [ConnectedSpace G.carrier] {c₀ Cα δ : ℝ}
    (hcmp : κ.minimiser.IsLayerComparisonConstants κ.hr κ.hG κ.eMc c₀ Cα δ)
    (hS : κ.historyTests.MinimiserSetting κ.minimiser κ.hr κ.hG κ.eMc)
    (h𝔱 : κ.𝔱 = TransportRule.mean C.toScales κ.hr κ.hG) {c : (C.s (n + 1) hk).Idx}
    (hR : 50 ≤ C.R (n + 1)) (hLR : 96 ≤ C.L * C.R (n + 1)) {η a a₁ : ℝ} (hη : 0 ≤ η)
    (hsmall : C.PlaqSmallOn n hk.le (failedTestBox hk c) η (V n))
    (ha : 30 * (C.L * C.M * C.R (n + 1) : ℕ) * (Real.sqrt N * η) ≤ a) (ha₀ : 0 ≤ a₀)
    (ha₀a : a₀ ≤ a₁) (haa : 2 * a ≤ a₁) (hac : a₁ ≤ c₀)
    (hα : (C.L : ℝ) ^ 2 * (κ.minimiser.B₃ * (2 * a)) ≤ regAvgSmallConst G κ.r C.L / 2)
    (hHX : deviationHull hk c ⊆ (C.pi (n + 1) hk).unionSites X)
    (hHn : deviationHull hk c ⊆ ℓ.Ω n) (hHn' : Disjoint (deviationHull hk c) (ℓ.Ω (n + 1)))
    {U : GField G C.size} (hU : U ∈ ℓ.componentConfigs X κ heM₁ a₀ V) {ε : ℝ} (hε : 0 ≤ ε)
    (hε₁ : ε / κ.minimiser.B₃ ≤ κ.a₁v) {V' : GField G (C.cellNum (n + 1))}
    (hV' : EqOnBondsIn ((C.cells (n + 1) hk).pointsIn (cubeSupport C (n + 1) hk c 4)) V'
      (stepAverage C.toScales κ.hr n hk (V n)))
    (h : ENNReal.ofReal ε < κ.cubeTest.test (n + 1) hk c V') :
    (ε / κ.minimiser.B₃) ^ 2 / 4 -
          81 * (2 ^ 27 * N) ^ 2 * ((C.L : ℝ) ^ 2 * (κ.minimiser.B₃ * (2 * a))) ^ 4 / 2 -
        2592 * Cα * (κ.minimiser.B₃ + Cα) * ((C.L * C.M * C.R (n + 1) : ℕ) : ℝ) ^ 4 * a₁ ^ 2 *
          Real.exp (-δ * (C.L * C.M * C.R (n + 1) : ℕ)) ≤
      regionAction (fun _ ↦ 1) (plaquettesBasedIn (failedTestNbhd hk c)) U.toConfig := by
  classical
  have hca := hcmp.2.1
  have hB0 := κ.minimiser.B₃_nonneg
  set w := C.L * C.M * C.R (n + 1) with hw
  have hw50 : 50 ≤ w := hR.trans
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos C.L_pos (Nat.pow_pos C.L_pos)))
  have hball := pointsIn_failedTestBox hk c
  have hNη : 0 ≤ Real.sqrt N * η := mul_nonneg (Real.sqrt_nonneg _) hη
  have ha' : 0 ≤ 2 * a := mul_nonneg zero_le_two (le_trans (by positivity) ha)
  -- the extension of the field to the torus
  obtain ⟨W, hW, -, hWp⟩ := exists_eqOnBondsIn_siteBox_plaqDev_le (m := C.cellNum n)
    (c := (C.cells n hk.le).cubeOf ((C.r (n + 1) hk).centre
      (parent (C.s (n + 1) hk) (C.r (n + 1) hk) c))) (ρ := (5 * w - 1) / 2) (by omega) (V n) hη
    fun p hp ↦ hsmall p (hball.symm ▸ hp)
  have hWT : EqOnBondsIn ((C.cells n hk.le).pointsIn (failedTestBox hk c)) W (V n) :=
    fun b hb ↦ hW b (hball ▸ hb)
  have hHT := deviationHull_subset_failedTestBox hk c
  set D := DomainSeq.torus C.toScales C.eM C.eM_le_mT 27 n hk.le with hD
  have hreg : IsRegularData κ.hr D univ (Data.ofLayer n W) (2 * a) := by
    refine (DomainSeq.torus_isRegularData_univ_iff κ.hr).2 fun q hq ↦ ?_
    rw [Data.ofLayer_same]
    refine (hWp q hq).trans ?_
    have h1 : (((5 * w - 1) / 2 : ℕ) : ℝ) ≤ 5 / 2 * w := by
      have h2 : 2 * ((5 * w - 1) / 2) ≤ 5 * w := by omega
      have h3 : (2 : ℝ) * (((5 * w - 1) / 2 : ℕ) : ℝ) ≤ 5 * w := by exact_mod_cast h2
      linarith only [h3]
    have h2 := mul_le_mul_of_nonneg_right h1 hNη
    linarith only [h2, ha]
  -- its background
  have h0 : κ.minimiser.R₂ * C.L ^ κ.minimiser.eM₁ ≤ C.L ^ κ.eMc := hS.R₂_mul_M₁_le
  have hR2 := κ.minimiser.twentyOne_mul_le_R₂
  have hL3 := C.three_le_L
  have hp := Nat.pow_pos (n := κ.minimiser.eM₁) C.L_pos
  have hM2 := C.eM₂_add_two_le
  have hMc := hS.eMc_le_eM₂
  have hmT := C.eM_le_mT
  have h10 : 10 * C.L ^ κ.minimiser.eM₁ < C.L ^ κ.eMc :=
    (Nat.mul_lt_mul_of_pos_right (by omega : 10 < κ.minimiser.R₂) hp).trans_le h0
  have h1e : κ.minimiser.eM₁ ≤ κ.eMc := (Nat.pow_le_pow_iff_right (by omega : 1 < C.L)).1 (by omega)
  have hpe : C.L ^ κ.eMc ≤ C.L ^ C.eM := Nat.pow_le_pow_right C.L_pos (by omega)
  have hfit : κ.minimiser.Fits D := ⟨rfl, by omega,
    (h0.trans hpe).trans (Nat.le_mul_of_pos_left _ (by norm_num)),
    h10.trans_le (hpe.trans (Nat.pow_le_pow_right C.L_pos C.eM_le_mT))⟩
  have horb := hS.isMinimalOrbit D hfit (by omega) (DomainSeq.Support.univ ..)
  obtain ⟨hmin, hax⟩ := axialMinimiser_isMinimal_isAxialGaugeOn (𝔱 := κ.𝔱)
    (Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (by omega) _) : 2 * C.L ≤ 27 * C.L ^ C.eM)
    DomainSeq.containsLayerBlocks_univ DomainSeq.containsΩOneBonds_univ horb
    κ.minimiser.a₁v_pos.le (hreg.mono ((haa.trans hac).trans hca))
  set U₁ := axialMinimiser κ.hr D univ κ.hG κ.𝔱 κ.minimiser.a₀v κ.minimiser.a₁v (Data.ofLayer n W)
  have hUreg : U₁ ∈ regularFields D univ κ.hG (κ.minimiser.B₃ * (2 * a)) :=
    horb.mem_regularFields_of_isMinimal ha' ((haa.trans hac).trans hca) hreg hmin
  -- the action of the background at the failed test
  set T := cubeSupport C (n + 1) hk c 4 with hT
  have hTu : (C.cells (n + 1) hk).IsUnion T := isUnion_cubeSupport C (n + 1) hk c 4
  have hTf : T ⊆ failedTestNbhd hk c := cubeSupport_subset_failedTestNbhd c hR
  have hTB : T ⊆ failedTestBox hk c :=
    (hTf.trans (failedTestNbhd_subset_deviationHull hk c)).trans hHT
  have hav : EqOnBondsIn ((C.cells (n + 1) hk).pointsIn T)
      (fieldAverage C.toScales κ.hr (n + 1) hk (U₁.extend (Data.ofLayer n W).background)) V' :=
    fun b hb ↦ by
    rw [hV' b hb, fieldAverage_succ_eq_stepAverage]
    obtain ⟨hb1, hb2⟩ := mem_bondsIn.1 hb
    refine stepAverage_apply_congr κ.hr hk hTu le_rfl (mem_pointsIn.1 hb1) (mem_pointsIn.1 hb2)
      (eqOnBondsIn_toConfig_iff.2 fun d hd ↦ ?_)
    refine (hmin.1.2 n hk.le d (D.mem_layerBonds.2 ⟨Or.inl ?_, ?_, ?_⟩) (mem_univ _)
      (mem_univ _)).trans ?_
    · rw [hD, DomainSeq.torus_Ω_of_le le_rfl]
      exact mem_univ _
    · rw [hD, DomainSeq.torus_Ω_of_lt n.lt_succ_self]
      exact notMem_empty _
    · rw [hD, DomainSeq.torus_Ω_of_lt n.lt_succ_self]
      exact notMem_empty _
    · rw [Data.ofLayer_same]
      exact hWT d (bondsIn_mono (fun y hy ↦ mem_pointsIn.2 (hTB (mem_pointsIn.1 hy))) hd)
  obtain ⟨p', hp', -, hact⟩ := hS.plaquetteTestAction hε hε₁ (by omega : 7 ≤ C.R (n + 1)) hα h
  have hact' := hact T hTu (Scales.plaqCorners_subset_pointsIn_iff.1 (mem_plaquettesIn.1 hp').2)
    (U₁.extend (Data.ofLayer n W).background) (fun x ν ρ _ ↦ by
      refine (plaqDev_extend_le_of_mem_regularFields D κ.hG (mul_nonneg hB0 ha') hUreg
        (Data.ofLayer n W).background hk.le fun z _ ↦ mem_inter.2 ⟨mem_univ z, by
          rw [hD, DomainSeq.torus_Ω_of_le le_rfl]; exact mem_univ z⟩).trans_eq ?_
      have hL0 : (C.L : ℝ) ≠ 0 := by exact_mod_cast C.L_pos.ne'
      rw [Scales.spacing_div_spacing, Scales.spacing_div_spacing, Nat.cast_zero, zero_sub, zero_sub,
        zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      field_simp
      ring)
    (plaqDev_congr (eqOnBondsIn_toConfig_iff.2 (hav.mono (mem_plaquettesIn.1 hp').2)))
  have hsub : plaquettesIn T ⊆ plaquettesBasedIn T := fun p hp ↦ by
    obtain ⟨h1, h2⟩ := mem_plaquettesIn.1 hp
    exact mem_filter.2 ⟨mem_plaquettesIn.2 ⟨h1, subset_univ _⟩,
      h2 (mem_plaqCorners_self p.1 p.2.1 p.2.2)⟩
  have hbase := hact'.trans (regionAction_le_of_subset hsub (fun _ _ ↦ zero_le_one)
    (U₁.extend (Data.ofLayer n W).background).isGaugeField_toConfig)
  -- the comparison
  have hmain := sub_le_regionAction_add_of_mem_componentConfigs hcmp hS.isMinimalOrbit h𝔱 ha₀ ha₀a hac
    hfit (by rw [hD, DomainSeq.torus_Ω_of_le le_rfl]; exact subset_univ _)
    (by rw [hD, DomainSeq.torus_Ω_of_lt n.lt_succ_self]; exact disjoint_empty_right _)
    (hreg.mono haa) (fun b hb ↦ by
      obtain ⟨h2, h3⟩ := Scales.mem_bondsWithin.1 hb
      rw [Data.ofLayer_same]
      exact hWT b (mem_bondsIn.2 ⟨mem_pointsIn.2 (hHT h2), mem_pointsIn.2 (hHT h3)⟩))
    hmin hax hHX hHn hHn' hU hLR hTf (g := 0) (hbase.trans_eq (add_zero _).symm)
  rwa [add_zero] at hmain

end Label

end CoreLean.WilsonLoop

end

end
