module

public import CoreLean.WilsonLoop.Core.ComponentConfigurations
public import CoreLean.WilsonLoop.Core.DeviationTestAction

/-!
# The action of the configurations of a component at the failed tests

A failed test of the plaquettes or of the deviation at a cube `□'` of `𝗌_{n+1}` in a component `𝒳` of
the new region of large fields costs a multiple of `ϑ_n²`: every configuration of the set `𝒦_𝒳`
of `def:component-factor` has this action near `□'`, up to the summands of the gauge fixing near
`□'` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:component-configurations`(iii) and the
part "the failed tests of the plaquettes and of the deviation" of the proof of
`lem:step-component-factor`).

## Main statements

* `CoreLean.WilsonLoop.Label.quarter_sq_sub_le_regionAction_of_mem_componentConfigs`: a failed test
  of the plaquettes.
* `CoreLean.WilsonLoop.Label.sub_le_regionAction_add_of_mem_componentConfigs`: a failed test
  of the deviation.

## Implementation notes

* The Core compares the configurations of `𝒦_𝒳` with the background for both tests.  For the
  plaquettes the comparison is not needed: `lem:plaquette-test-action` holds for every regular field
  with the averages `V_{n+1}`, so for every configuration of `𝒦_𝒳`.

## References

* Core, `lem:component-configurations`, `lem:plaquette-test-action`, `lem:deviation-test-action`,
  `lem:step-component-factor`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid HistoryTests

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {n : ℕ}

/-- The radius `⌊¾ M R_{n+1} a_{n+1}⌋` about a cube of `𝗌_{n+1}` within which the action at a failed
test is counted. -/
def failedTestRadius (C : CubeSystem) (n : ℕ) : ℕ :=
  3 * (C.M * C.R (n + 1) * C.L ^ (n + 1)) / 4

/-- The points within `¾ M R_{n+1} a_{n+1}` of a cube of `𝗌_{n+1}`. -/
def failedTestNbhd (hk : n < C.k) (c : (C.s (n + 1) hk).Idx) : Finset (Site C.size) :=
  siteNbhd ((C.s (n + 1) hk).unionSites {c}) (failedTestRadius C n)

theorem four_mul_failedTestRadius_le :
    4 * failedTestRadius C n ≤ 3 * (C.M * C.R (n + 1) * C.L ^ (n + 1)) :=
  Nat.mul_div_le _ _

theorem failedTestNbhd_subset_deviationHull (hk : n < C.k) (c : (C.s (n + 1) hk).Idx) :
    failedTestNbhd hk c ⊆ deviationHull hk c := by
  refine siteNbhd_mono subset_rfl ?_
  have h1 := four_mul_failedTestRadius_le (C := C) (n := n)
  have e : 2 * C.M * C.R (n + 1) * C.L ^ (n + 1) = 2 * (C.M * C.R (n + 1) * C.L ^ (n + 1)) := by ring
  rw [e]
  omega

/-- The points within `4 M₂ R_{n+1} a_{n+1} + M a_{n+1}` of `□'` have a distance of
`¼ M R_{n+1} a_{n+1}` from the points outside the neighbourhood of `□'`. -/
theorem mem_failedTestNbhd_of_dinf_le {hk : n < C.k} {c : (C.s (n + 1) hk).Idx} (hR : 50 ≤ C.R (n + 1))
    {x y z : Site C.size} (hz : z ∈ (C.s (n + 1) hk).sites c)
    (hyz : dinf y z ≤ 4 * (C.m (n + 1) hk).side + (C.pi (n + 1) hk).side)
    (hxy : 4 * dinf x y ≤ C.M * C.R (n + 1) * C.L ^ (n + 1)) : x ∈ failedTestNbhd hk c := by
  refine mem_siteNbhd.2 ⟨z, by rwa [unionSites_singleton], ?_⟩
  have h1 := dinf_triangle x y z
  have hM : 9 * C.M₂ ≤ C.M := by
    have h2 : C.L ^ (C.eM₂ + 2) ≤ C.L ^ C.eM := Nat.pow_le_pow_right C.L_pos C.eM₂_add_two_le
    have h3 : 3 ^ 2 ≤ C.L ^ 2 := Nat.pow_le_pow_left C.three_le_L 2
    calc 9 * C.M₂ ≤ C.L ^ 2 * C.L ^ C.eM₂ := Nat.mul_le_mul_right _ h3
      _ = C.L ^ (C.eM₂ + 2) := by ring
      _ ≤ _ := h2
  have h4 : 9 * (C.m (n + 1) hk).side ≤ C.M * C.R (n + 1) * C.L ^ (n + 1) := by
    rw [CubeSystem.m_side]
    calc 9 * (C.M₂ * C.R (n + 1) * C.L ^ (n + 1)) = 9 * C.M₂ * (C.R (n + 1) * C.L ^ (n + 1)) := by ring
      _ ≤ C.M * (C.R (n + 1) * C.L ^ (n + 1)) := Nat.mul_le_mul_right _ hM
      _ = _ := by ring
  have h5 : 50 * (C.pi (n + 1) hk).side ≤ C.M * C.R (n + 1) * C.L ^ (n + 1) := by
    rw [C.pi_side]
    calc 50 * (C.M * C.L ^ (n + 1)) ≤ C.R (n + 1) * (C.M * C.L ^ (n + 1)) := Nat.mul_le_mul_right _ hR
      _ = _ := by ring
  unfold failedTestRadius
  omega

/-- `□'^{∼4}` lies in the neighbourhood of `□'`. -/
theorem cubeSupport_subset_failedTestNbhd {hk : n < C.k} (c : (C.s (n + 1) hk).Idx)
    (hR : 50 ≤ C.R (n + 1)) : cubeSupport C (n + 1) hk c 4 ⊆ failedTestNbhd hk c := by
  intro x hx
  have hd : x ∈ deviationDomain hk c := subset_unionSites_meeting _ hx
  obtain ⟨z, hz, hxz⟩ := exists_dinf_le_of_mem_deviationDomain hk c hd
  exact mem_failedTestNbhd_of_dinf_le hR hz hxz (by rw [dinf_self]; exact Nat.zero_le _)

/-- **The neighbourhood `N` of `lem:deviation-test-action` lies in that of `□'`** for a radius
`r_𝖰 + 3 ≤ ¼ L M R_{n+1}`. -/
theorem deviationNbhd_subset_failedTestNbhd {hk : n < C.k} (c : (C.s (n + 1) hk).Idx)
    (hR : 50 ≤ C.R (n + 1)) {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R]
    (D : DomainSeq C.toScales e he R) {ρ : ℝ}
    (hρ : 4 * (ρ + 3) ≤ (C.L * C.M * C.R (n + 1) : ℕ)) :
    D.deviationNbhd n hk.le (C.bondsMeeting n hk.le (deviationDomain hk c)) ρ ⊆
      failedTestNbhd hk c := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := D.exists_d1_le_of_mem_deviationNbhd hx
  obtain ⟨z, hz, hyz⟩ := exists_dinf_le_of_mem_deviationDomain hk c hy
  refine mem_failedTestNbhd_of_dinf_le hR hz hyz ?_
  have h1 : (dinf x y : ℝ) ≤ d1 x y := by exact_mod_cast dinf_le_d1 x y
  have h2 : (0 : ℝ) ≤ (C.L : ℝ) ^ n := by positivity
  have h3 := mul_le_mul_of_nonneg_right hρ h2
  have h4 : (4 * dinf x y : ℝ) ≤ (C.L * C.M * C.R (n + 1) : ℕ) * (C.L : ℝ) ^ n := by
    linarith only [h1, hxy, h3]
  have h5 : 4 * dinf x y ≤ C.L * C.M * C.R (n + 1) * C.L ^ n := by exact_mod_cast h4
  exact h5.trans_eq (by ring)

namespace Label

variable [NeZero N] [CompactSpace G.carrier] {κ : DensityConstants C G} {hk : n < C.k}
  {ℓ : Label C (n + 1)} {c : (C.s (n + 1) hk).Idx} {a : ℝ} {heM₁ : κ.minimiser.eM₁ ≤ C.mT + C.k}
  {V : Data G C.toScales} {X : Finset (C.pi (n + 1) hk).Idx}

/-- **The action at a failed test of the plaquettes** (Core, `lem:component-configurations`(iii) for
`□' ∈ 𝖯`): if the plaquette test of `□'` exceeds `ε` at a field `V'` which is the average of `V_n`
near `□'`, then every configuration of `𝒦_X` has an action of at least
`¼ (ε/B₃)² - ½ C_A (L² B₃ a)⁴`, `C_A = 81 (2²⁷ N)²`, on the plaquettes in `□'^{∼4}`. -/
theorem quarter_sq_sub_le_regionAction_of_mem_componentConfigs [ConnectedSpace G.carrier]
    (hS : κ.historyTests.MinimiserSetting κ.minimiser κ.hr κ.hG κ.eMc) (ha : 0 ≤ a)
    (ha' : a ≤ κ.minimiser.a₁v)
    (hα : (C.L : ℝ) ^ 2 * (κ.minimiser.B₃ * a) ≤ regAvgSmallConst G κ.r C.L / 2)
    (hR : 50 ≤ C.R (n + 1)) (hHX : deviationHull hk c ⊆ (C.pi (n + 1) hk).unionSites X)
    (hHn : deviationHull hk c ⊆ ℓ.Ω n) (hHn' : Disjoint (deviationHull hk c) (ℓ.Ω (n + 1)))
    {U : GField G C.size} (hU : U ∈ ℓ.componentConfigs X κ heM₁ a V) {ε : ℝ} (hε : 0 ≤ ε)
    (hε₁ : ε / κ.minimiser.B₃ ≤ κ.a₁v) {V' : GField G (C.cellNum (n + 1))}
    (hV' : EqOnBondsIn ((C.cells (n + 1) hk).pointsIn (cubeSupport C (n + 1) hk c 4)) V'
      (stepAverage C.toScales κ.hr n hk (V n)))
    (h : ENNReal.ofReal ε < κ.cubeTest.test (n + 1) hk c V') :
    (ε / κ.minimiser.B₃) ^ 2 / 4 -
        81 * (2 ^ 27 * N) ^ 2 * ((C.L : ℝ) ^ 2 * (κ.minimiser.B₃ * a)) ^ 4 / 2 ≤
      regionAction (fun _ ↦ 1) (plaquettesIn (cubeSupport C (n + 1) hk c 4)) U.toConfig := by
  obtain ⟨e, he, D, W, V₂, U', hMc, hXW, hagree, hreg, hdata, hmin, -, rfl⟩ := hU
  have hB0 := κ.minimiser.B₃_nonneg
  set T := cubeSupport C (n + 1) hk c 4 with hT
  have hTu : (C.cells (n + 1) hk).IsUnion T := isUnion_cubeSupport C (n + 1) hk c 4
  have hTH : T ⊆ deviationHull hk c :=
    (cubeSupport_subset_failedTestNbhd c hR).trans (failedTestNbhd_subset_deviationHull hk c)
  have hTX : T ⊆ ℓ.componentNbhd X 1 :=
    (hTH.trans hHX).trans (ℓ.unionSites_subset_componentNbhd X)
  have hiff : ∀ j, ∀ z ∈ T, z ∈ D.Ω j ↔ z ∈ ℓ.Ω j := fun j z hz ↦ by
    have h := Finset.ext_iff.1 (hagree j) z
    rw [mem_inter, mem_inter, and_iff_left (hTX hz), and_iff_left (hTX hz)] at h
    exact h
  have hTn : ∀ z ∈ T, z ∈ ℓ.Ω n ∧ z ∉ ℓ.Ω (n + 1) := fun z hz ↦
    ⟨hHn (hTH hz), disjoint_left.1 hHn' (hTH hz)⟩
  -- the regularity of the configuration
  have h0 : κ.minimiser.R₂ * C.L ^ κ.minimiser.eM₁ ≤ C.L ^ κ.eMc := hS.R₂_mul_M₁_le
  have hR2 := κ.minimiser.twentyOne_mul_le_R₂
  have hL3 := C.three_le_L
  have hp := Nat.pow_pos (n := κ.minimiser.eM₁) C.L_pos
  have h10 : 10 * C.L ^ κ.minimiser.eM₁ < C.L ^ κ.eMc :=
    (Nat.mul_lt_mul_of_pos_right (by omega : 10 < κ.minimiser.R₂) hp).trans_le h0
  have h1e : κ.minimiser.eM₁ ≤ κ.eMc := (Nat.pow_le_pow_iff_right (by omega : 1 < C.L)).1 (by omega)
  have hpe : C.L ^ κ.eMc ≤ C.L ^ e := Nat.pow_le_pow_right C.L_pos hMc
  have hfit : κ.minimiser.Fits D := ⟨rfl, h1e.trans hMc,
    (h0.trans hpe).trans (Nat.le_mul_of_pos_left _ (by norm_num)),
    h10.trans_le (Nat.pow_le_pow_right C.L_pos κ.heMc)⟩
  have hUreg : U' ∈ regularFields D W.sites κ.hG (κ.minimiser.B₃ * a) :=
    (hS.isMinimalOrbit D hfit heM₁ W).mem_regularFields_of_isMinimal ha ha' hreg hmin
  -- the average of the configuration
  have hav : EqOnBondsIn ((C.cells (n + 1) hk).pointsIn T)
      (fieldAverage C.toScales κ.hr (n + 1) hk (U'.extend V₂.background)) V' := fun b hb ↦ by
    rw [hV' b hb, fieldAverage_succ]
    obtain ⟨hb1, hb2⟩ := mem_bondsIn.1 hb
    refine stepAverage_apply_congr κ.hr hk hTu le_rfl (mem_pointsIn.1 hb1) (mem_pointsIn.1 hb2)
      (eqOnBondsIn_toConfig_iff.2 fun d hd ↦ ?_)
    obtain ⟨hd1, hd2⟩ := mem_bondsIn.1 hd
    have h1 := hTn _ (mem_pointsIn.1 hd1)
    have h2 := hTn _ (mem_pointsIn.1 hd2)
    have h3 := hdata.1 n n.lt_succ_self d (mem_inter.2 ⟨ℓ.toDomainSeq.mem_layerBonds.2
      ⟨Or.inl h1.1, h1.2, h2.2⟩,
      Scales.mem_bondsMeeting.2 (Or.inl (hHX (hTH (mem_pointsIn.1 hd1))))⟩)
    refine (hmin.1.2 n hk.le d (D.mem_layerBonds.2 ⟨Or.inl ((hiff n _ (mem_pointsIn.1 hd1)).2 h1.1),
      mt (hiff (n + 1) _ (mem_pointsIn.1 hd1)).1 h1.2,
      mt (hiff (n + 1) _ (mem_pointsIn.1 hd2)).1 h2.2⟩) (hXW (hTX (mem_pointsIn.1 hd1)))
      (hXW (hTX (mem_pointsIn.1 hd2)))).trans h3
  obtain ⟨p', hp', -, hact⟩ := hS.plaquetteTestAction hε hε₁ (by omega : 7 ≤ C.R (n + 1)) hα h
  have hpT := Scales.plaqCorners_subset_pointsIn_iff.1 (mem_plaquettesIn.1 hp').2
  refine hact T hTu hpT _ (fun x ν ρ hx ↦ ?_) (plaqDev_congr (eqOnBondsIn_toConfig_iff.2
    (hav.mono (mem_plaquettesIn.1 hp').2)))
  refine (plaqDev_extend_le_of_mem_regularFields D κ.hG (mul_nonneg hB0 ha) hUreg V₂.background hk.le
    fun w hw ↦ mem_inter.2 ⟨hXW (hTX (hx hw)), (hiff n _ (hx hw)).2 (hTn _ (hx hw)).1⟩).trans_eq ?_
  have hL0 : (C.L : ℝ) ≠ 0 := by exact_mod_cast C.L_pos.ne'
  rw [Scales.spacing_div_spacing, Scales.spacing_div_spacing, Nat.cast_zero, zero_sub, zero_sub,
    zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  field_simp
  ring

/-- **The action at a failed test of the deviation** (Core, `lem:component-configurations`(iii) for
`□' ∈ 𝖰`): let `U₁` be the background, on the torus, of data `V₁` which are regular with the constant
`a₁` and equal `V_n` near `□'`.  If `U₁` satisfies the lower bound `m` of
`lem:deviation-test-action` with the plaquettes and the points of the gauge fixing in a set `T`
which lies within `¾ M R_{n+1} a_{n+1}` of `□'`, then every configuration of `𝒦_X` satisfies it there
with the loss of `abs_regionAction_sub_le_of_mem_componentConfigs`. -/
theorem sub_le_regionAction_add_of_mem_componentConfigs {c₀ Cα δ a₁ : ℝ}
    (H : κ.minimiser.IsLayerComparisonConstants κ.hr κ.hG κ.eMc c₀ Cα δ)
    (hK : κ.minimiser.IsMinimalOrbit κ.hr κ.hG) (h𝔱 : κ.𝔱 = TransportRule.mean C.toScales κ.hr κ.hG)
    (ha : 0 ≤ a) (haa : a ≤ a₁) (hac : a₁ ≤ c₀)
    {D₁ : DomainSeq C.toScales C.eM C.eM_le_mT 27} (hfit : κ.minimiser.Fits D₁)
    (hD₁ : deviationHull hk c ⊆ D₁.Ω n) (hD₁' : Disjoint (deviationHull hk c) (D₁.Ω (n + 1)))
    {V₁ : Data G C.toScales} (hV₁ : IsRegularData κ.hr D₁ univ V₁ a₁)
    (hVV₁ : ∀ b ∈ C.bondsWithin n hk.le (deviationHull hk c), V₁ n b.1 b.2 = V n b.1 b.2)
    {U₁ : SupportField G (univ : Finset (Site C.size))}
    (hU₁ : IsMinimal κ.hr D₁ univ κ.hG κ.a₀v V₁ U₁) (hax₁ : D₁.IsAxialGaugeOn univ κ.𝔱 κ.hr V₁ U₁)
    (hHX : deviationHull hk c ⊆ (C.pi (n + 1) hk).unionSites X)
    (hHn : deviationHull hk c ⊆ ℓ.Ω n) (hHn' : Disjoint (deviationHull hk c) (ℓ.Ω (n + 1)))
    {U : GField G C.size} (hU : U ∈ ℓ.componentConfigs X κ heM₁ a V)
    (hLR : 96 ≤ C.L * C.R (n + 1)) {T : Finset (Site C.size)} (hT : T ⊆ failedTestNbhd hk c)
    {m g : ℝ} (hm : m ≤ regionAction 1 (plaquettesBasedIn T) (U₁.extend V₁.background).toConfig + g) :
    m - 2592 * Cα * (κ.minimiser.B₃ + Cα) * ((C.L * C.M * C.R (n + 1) : ℕ) : ℝ) ^ 4 * a₁ ^ 2 *
        Real.exp (-δ * (C.L * C.M * C.R (n + 1) : ℕ)) ≤
      regionAction (fun _ ↦ 1) (plaquettesBasedIn (failedTestNbhd hk c)) U.toConfig + g := by
  have hsub : plaquettesBasedIn T ⊆ plaquettesBasedIn (failedTestNbhd hk c) := fun p hp ↦
    mem_filter.2 ⟨(mem_filter.1 hp).1, hT (mem_filter.1 hp).2⟩
  have h1 := (abs_le.1 (abs_regionAction_sub_le_of_mem_componentConfigs H hK h𝔱 ha haa hac hfit hD₁ hD₁'
    hV₁ hVV₁ hU₁ hax₁ hHX hHn hHn' hU hLR four_mul_failedTestRadius_le hsub)).1
  have h2 : regionAction (fun _ ↦ 1) (plaquettesBasedIn T) U.toConfig ≤
      regionAction (fun _ ↦ 1) (plaquettesBasedIn (failedTestNbhd hk c)) U.toConfig :=
    regionAction_le_of_subset hsub (fun _ _ ↦ zero_le_one) U.isGaugeField_toConfig
  have h3 : regionAction 1 (plaquettesBasedIn T) (U₁.extend V₁.background).toConfig =
      regionAction (fun _ ↦ 1) (plaquettesBasedIn T) (U₁.extend V₁.background).toConfig := rfl
  linarith only [h1, h2, hm, h3]

end Label

end CoreLean.WilsonLoop

end

end
