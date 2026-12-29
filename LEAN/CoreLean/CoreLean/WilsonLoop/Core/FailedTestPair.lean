module

public import CoreLean.WilsonLoop.Core.FailedPlaquetteTest
public import CoreLean.WilsonLoop.Core.FailedTestSum
public import CoreLean.WilsonLoop.Core.ZetaFailedTests

/-!
# The action of a component near a cube of a contributing pair

At a pair `(𝖯, 𝖰)` whose factor in `ζ(Ω^c_{n+1})` does not vanish, every configuration of the set `𝒦_𝒳` of
the new component has in the two layers of cubes about each cube of `𝖯 ∪ 𝖰`, with the summands of the
gauge fixing near the cube, an action of at least
`min {ε²_{n+1}/(8B₃²), γ₀ϑ_n²/(16N)}` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`lem:component-configurations`(iii)).

At the order `n ≥ 1` the plaquettes of `V_n` in these cubes are bounded by the regularity of the data of
the step.  At the order `0` this holds only on the support of the new label.  If a plaquette there
exceeds the bound, its own action suffices, since the configurations equal `V_0` near the cube.

## Main definitions

* `CoreLean.WilsonLoop.FailedTestNumbers`: the conditions on the numbers.

## Main statements

* `CoreLean.WilsonLoop.Label.eq_background_of_mem_componentConfigs`: the configurations of a component on the
  bonds of the layer `0`.
* `CoreLean.WilsonLoop.Label.failedTestAction_le`: the bound.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid HistoryTests

variable {N : ℕ} [NeZero N] {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ}

/-- **The action at a failed test** (Core, `lem:component-configurations`(iii)): the number
`λ_f = min {ε²_{n+1}/(8B₃²), γ₀ϑ_n²/(16N)}`. -/
def failedTestAction (κ : DensityConstants C G) (γ₀ : ℝ) (n : ℕ) : ℝ :=
  min ((κ.ε (n + 1)).toReal ^ 2 / (8 * κ.minimiser.B₃ ^ 2)) (γ₀ * (κ.ϑ n).toReal ^ 2 / (16 * N))

/-- **The loss of the comparison of two configurations of a component** (Core, `lem:component-configurations`(ii)),
for data regular with the constant `a`: `δ_𝒦 = C_𝒦 (LMR_{n+1})⁴ a² e^{-δLMR_{n+1}}`. -/
def configLoss (κ : DensityConstants C G) (Cα δ a : ℝ) (n : ℕ) : ℝ :=
  2592 * Cα * (κ.minimiser.B₃ + Cα) * ((C.L * C.M * C.R (n + 1) : ℕ) : ℝ) ^ 4 * a ^ 2 *
    Real.exp (-δ * (C.L * C.M * C.R (n + 1) : ℕ))

/-- **The conditions on the numbers at the failed tests of a step** (Core, `lem:component-configurations`(iii): "`a_⋆ ≤ a_𝖰`
and `γ` is small"): `2a` is the constant of the data of the configurations and `η` bounds the plaquettes of `V_n`. -/
structure FailedTestNumbers (κ : DensityConstants C G) (Q : LocalisedBackgroundConstants) (c₀ Cα δ γ₀ C₄ a η : ℝ) (n : ℕ) : Prop where
  comparison : κ.minimiser.IsLayerComparisonConstants κ.hr κ.hG κ.eMc c₀ Cα δ
  deviationAction : κ.minimiser.IsDeviationActionBound κ.hr κ.hG Q γ₀ C₄ a C.eM
  setting : κ.historyTests.MinimiserSetting κ.minimiser κ.hr κ.hG κ.eMc
  localised : κ.minimiser.IsLocalisedBackgroundConstants κ.hr κ.hG κ.eMc Q
  mean : κ.𝔱 = TransportRule.mean C.toScales κ.hr κ.hG
  κs_pos : 0 < κ.κs
  fifty_le_R : 50 ≤ C.R (n + 1)
  LR_le : 96 ≤ C.L * C.R (n + 1)
  summation : summationR1 C.L (1 / 2) Q.δ₂ ≤ 27 * (C.M : ℝ)
  ε_pos : 0 < (κ.ε n).toReal
  ε_succ_pos : 0 < (κ.ε (n + 1)).toReal
  ϑ_pos : 0 < (κ.ϑ n).toReal
  η_nonneg : 0 ≤ η
  η_le : 30 * (C.L * C.M * C.R (n + 1) : ℕ) * (Real.sqrt N * η) ≤ a
  a_le : 2 * a ≤ c₀
  ε_le : 4 * (κ.ε n).toReal ≤ 100 * (C.L : ℝ) ^ 2 * κ.minimiser.B₃ * deviationEps C.L κ.minimiser.B₃ a
  cube_le : Q.K₃ * Q.ρ (κ.minimiser.B₃ * deviationEps C.L κ.minimiser.B₃ a) ((C.M₂ * C.R (n + 1) : ℕ) : ℝ) ≤ (κ.ϑ n).toReal
  radius_le : 4 * (κ.minimiser.testRadius Q γ₀ C₄ a κ.historyTests n + 3) ≤ (C.L * C.M * C.R (n + 1) : ℕ)
  average_le : (C.L : ℝ) ^ 2 * (κ.minimiser.B₃ * (2 * (30 * (C.L * C.M * C.R (n + 1) : ℕ) * (Real.sqrt N * η)))) ≤ regAvgSmallConst G κ.r C.L / 2
  ε_succ_le : (κ.ε (n + 1)).toReal / κ.minimiser.B₃ ≤ κ.a₁v
  /-- The loss at a failed test of the plaquettes. -/
  loss_plaquette : 81 * (2 ^ 27 * N) ^ 2 * ((C.L : ℝ) ^ 2 * (κ.minimiser.B₃ * (2 * (30 * (C.L * C.M * C.R (n + 1) : ℕ) * (Real.sqrt N * η))))) ^ 4 / 2 +
    configLoss κ Cα δ (2 * a) n ≤ (κ.ε (n + 1)).toReal ^ 2 / (8 * κ.minimiser.B₃ ^ 2)
  /-- The loss at a failed test of the deviation. -/
  loss_deviation : configLoss κ Cα δ (2 * a) n ≤ γ₀ * (κ.ϑ n).toReal ^ 2 / (16 * N)
  /-- The action of a plaquette which exceeds `η`. -/
  action_le : failedTestAction κ γ₀ n ≤ η ^ 2 / 2

namespace Label

variable {hk : n < C.k} {κ : DensityConstants C G} {a₀ : ℝ} {heM₁ : κ.minimiser.eM₁ ≤ C.mT + C.k} {V : Data G C.toScales}

/-- **The configurations of a component on the bonds of the layer `0`** (Core, `lem:component-configurations`(ii), the case `n = 0`): they equal the
datum `V₀` on the bonds in the component with no end in `Ω₁`. -/
theorem eq_background_of_mem_componentConfigs {j : ℕ} {ℓ : Label C j} (hj : 0 < j) {X : Finset (C.pi j ℓ.ord_le).Idx} {U : GField G C.size}
    (hU : U ∈ ℓ.componentConfigs X κ heM₁ a₀ V) {μ : Fin 4} {x : Site C.size} (h1 : x ∈ (C.pi j ℓ.ord_le).unionSites X \ ℓ.Ω 1)
    (h2 : x + unit _ μ ∈ (C.pi j ℓ.ord_le).unionSites X \ ℓ.Ω 1) : U μ x = V.background μ x := by
  obtain ⟨e, he, D, W, V', U', -, -, hagree, -, hdata, hmin, -, rfl⟩ := hU
  have hiff : ∀ z ∈ (C.pi j ℓ.ord_le).unionSites X \ ℓ.Ω 1, z ∉ D.Ω 1 := fun z hz h ↦ by
    have hz' : z ∈ ℓ.componentNbhd X 1 := ℓ.unionSites_subset_componentNbhd X (mem_sdiff.1 hz).1
    exact (mem_sdiff.1 hz).2 (mem_inter.1 ((hagree 1).subset (mem_inter.2 ⟨h, hz'⟩))).1
  rw [DomainSeq.extend_eq_background hmin.1.2 (hiff x h1) (hiff _ h2), Data.background_apply, Data.background_apply]
  exact hdata 0 hj.le (μ, x.cast C.cellNum_zero.symm) (mem_inter.2
    ⟨DomainSeq.mem_layerBonds_zero_cast_iff.2 ⟨(mem_sdiff.1 h1).2, (mem_sdiff.1 h2).2⟩,
      Scales.mem_bondsMeeting.2 (Or.inl ((congrArg (· ∈ (C.pi j ℓ.ord_le).unionSites X) (C.toScales.centre_cells_zero_cast x)).mpr (mem_sdiff.1 h1).1))⟩)

/-- Half the square of the deviation of a plaquette is at most the action of a set which contains it. -/
theorem half_sq_le_regionAction {m : ℕ} [NeZero m] {S : Finset (Site m × Fin 4 × Fin 4)} (hS : ∀ p ∈ S, p.2.1 < p.2.2) (U : GField G m)
    {p : Site m × Fin 4 × Fin 4} (hp : p ∈ S) : (plaqDev U p : ℝ) ^ 2 / 2 ≤ regionAction (fun _ ↦ 1) S U.toConfig := by
  rw [regionAction_eq_sum _ hS]
  refine le_trans (one_mul _).ge (single_le_sum (f := fun q ↦ (1 : ℝ) * ((plaqDev U q : ℝ) ^ 2 / 2)) (fun q _ ↦ by positivity) hp)

/-- A plaquette of the lattice `T^{(0)}` as a plaquette of the fine lattice. -/
theorem cast_mem_plaquettesIn {m m' : ℕ} [NeZero m] [NeZero m'] (e : m = m') {Z : Finset (Site m')} {p : Site m × Fin 4 × Fin 4}
    (hp : p ∈ plaquettesIn (univ.filter fun y : Site m ↦ y.cast e ∈ Z)) : (p.1.cast e, p.2) ∈ plaquettesIn Z := by
  subst e
  have h : ∀ y : Site m, y.cast rfl = y := fun y ↦ by simp
  refine mem_plaquettesIn.2 ⟨(mem_plaquettesIn.1 hp).1, fun w hw ↦ ?_⟩
  rw [h] at hw
  have h1 := (mem_filter.1 ((mem_plaquettesIn.1 hp).2 hw)).2
  rwa [h] at h1

/-- The plaquettes based near a failed test lie in the two layers of cubes about it. -/
theorem plaquettesBasedIn_failedTestNbhd_subset (c : (C.s (n + 1) hk).Idx) :
    plaquettesBasedIn (failedTestNbhd hk c) ⊆ plaquettesIn (failedTestBox hk c) := fun p hp ↦ by
  obtain ⟨h1, h2⟩ := mem_filter.1 hp
  refine mem_plaquettesIn.2 ⟨(mem_plaquettesIn.1 h1).1, fun w hw ↦ deviationHull_subset_failedTestBox hk c ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 h2
  refine mem_siteNbhd.2 ⟨y, hy, ?_⟩
  have h5 := dinf_le_two_of_mem_plaqCorners hw
  have h6 := dinf_triangle w p.1 y
  have h7 := four_mul_failedTestRadius_le (C := C) (n := n)
  have h8 : 9 ≤ C.R (n + 1) * (C.M * C.L ^ (n + 1)) := by
    have h11 : 3 ^ 2 ≤ C.M := (Nat.pow_le_pow_left C.three_le_L 2).trans
      (Nat.pow_le_pow_right C.L_pos (by have := C.eM₂_add_two_le; omega))
    have h12 : 1 ≤ C.R (n + 1) * C.L ^ (n + 1) := Nat.mul_pos (Nat.pow_pos C.L_pos) (Nat.pow_pos C.L_pos)
    calc 9 = 3 ^ 2 * 1 := by norm_num
      _ ≤ C.M * (C.R (n + 1) * C.L ^ (n + 1)) := Nat.mul_le_mul h11 h12
      _ = _ := by ring
  have e1 : 2 * C.M * C.R (n + 1) * C.L ^ (n + 1) = 2 * (C.R (n + 1) * (C.M * C.L ^ (n + 1))) := by ring
  have e2 : C.M * C.R (n + 1) * C.L ^ (n + 1) = C.R (n + 1) * (C.M * C.L ^ (n + 1)) := by ring
  rw [e2] at h7
  rw [e1]
  omega

variable {ℓ : Label C n} {σ : ℓ.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)} {X : Finset (C.pi (n + 1) hk).Idx}
  {P P' : Finset (C.s (n + 1) hk).Idx} {Q : LocalisedBackgroundConstants} {c₀ Cα δ γ₀ C₄ a η g : ℝ}

/-- **The action near a cube of a contributing pair** (Core, `lem:component-configurations`(iii)): let the factor of the pair `(𝖯, 𝖰)` of `𝒳` in
`ζ(Ω^c_{n+1})` not vanish at the values `f` and `f'` of the tests, which near the cubes of the pair are those of a field `V'` which is the average of
`V_n` there and of `V_n`. Then every configuration of `𝒦_𝒳` has the action `λ_f` in the two layers of cubes about each cube of the pair, with the
summands of the gauge fixing near the cube. -/
theorem failedTestAction_le [ConnectedSpace G.carrier] (num : FailedTestNumbers κ Q c₀ Cα δ γ₀ C₄ a η n)
    (hX : X ∈ (ℓ.step σ hLR).largeComponents) (hpair : (P, P') ∈ ℓ.zetaPairs hk σ.region (compCubes σ hLR X))
    {f f' : (C.s (n + 1) hk).Idx → ℝ≥0∞} {V' : GField G (C.cellNum (n + 1))}
    (hz : ℓ.zetaPart hk σ.region κ.κs (κ.ε (n + 1)) (2 * κ.ϑ n) f f' (κ.historyTests.gaugeFactor hk g (V n)) (compCubes σ hLR X) P P' ≠ 0)
    {c : (C.s (n + 1) hk).Idx} (hc : c ∈ P ∪ P') (hf : f c = κ.cubeTest.test (n + 1) hk c V') (hf' : f' c = κ.historyTests.deviation n hk c (V n))
    (hV' : EqOnBondsIn ((C.cells (n + 1) hk).pointsIn (cubeSupport C (n + 1) hk c 4)) V' (stepAverage C.toScales κ.hr n hk (V n)))
    (hreg : 1 ≤ n → C.PlaqSmallOn n hk.le (failedTestBox hk c) η (V n))
    {U : GField G C.size} (hU : U ∈ (ℓ.step σ hLR).componentConfigs X κ heM₁ (2 * a) V) :
    failedTestAction κ γ₀ n ≤ regionAction (fun _ ↦ 1) (plaquettesIn (failedTestBox hk c)) U.toConfig +
      κ.𝔱.gaugeFixingFunction n hk (gaugePointsIn ℓ hk P P' (failedTestNbhd hk c)) (V n) := by
  have hBX : failedTestBox hk c ⊆ (C.pi (n + 1) hk).unionSites X :=
    (failedTestBox_subset_of_mem_zetaPairs hpair hc).trans (unionSites_compCubes hX).le
  have hBΩ : Disjoint (failedTestBox hk c) ((ℓ.step σ hLR).Ω (n + 1)) := by
    rw [step_Ω_succ]
    exact disjoint_failedTestBox_of_mem_zetaPairs hpair hc
  have hD₁ : sCube hk c ∈ ℓ.D₁ hk := (mem_union.1 hc).elim (fun h ↦ ((mem_zetaPairs.1 hpair).1 c h).2)
    fun h ↦ ℓ.D₂_subset_D₁ hk (ℓ.D₃_subset_D₂ hk ((mem_zetaPairs.1 hpair).2.1 c h).2)
  have hHB := deviationHull_subset_failedTestBox hk c
  have hHn : deviationHull hk c ⊆ (ℓ.step σ hLR).Ω n := by
    rw [step_Ω_of_ne σ hLR n.succ_ne_self.symm]
    exact (hHB.trans (failedTestBox_subset_Λ hD₁)).trans (ℓ.Λ_subset_Ω n)
  have hG := κ.𝔱.gaugeFixingFunction_nonneg n hk (gaugePointsIn ℓ hk P P' (failedTestNbhd hk c)) (V n)
  have hpos : ∀ p ∈ plaquettesIn (failedTestBox hk c), p.2.1 < p.2.2 := fun p hp ↦ (mem_plaquettesIn.1 hp).1
  by_cases hs : C.PlaqSmallOn n hk.le (failedTestBox hk c) η (V n)
  swap
  · -- a large plaquette of the layer `0`
    obtain rfl : n = 0 := by
      by_contra h
      exact hs (hreg (Nat.one_le_iff_ne_zero.2 h))
    simp only [Scales.PlaqSmallOn, not_forall, not_le] at hs
    obtain ⟨p, hp, hlt⟩ := hs
    have hp' : p ∈ plaquettesIn (univ.filter fun y : Site (C.cellNum 0) ↦ y.cast C.cellNum_zero ∈ failedTestBox hk c) := by
      refine plaquettesIn_mono (fun y hy ↦ mem_filter.2 ⟨mem_univ y, ?_⟩) hp
      have h := mem_pointsIn.1 hy
      have e := C.toScales.centre_cells_zero_cast (y.cast C.cellNum_zero)
      have e' : (y.cast C.cellNum_zero).cast C.toScales.cellNum_zero.symm = y := Site.cast_symm_cast C.cellNum_zero y
      exact (congrArg (· ∈ failedTestBox hk c) (e.symm.trans (congrArg (C.cells 0 _).centre e'))).mpr h
    have hpB := cast_mem_plaquettesIn C.cellNum_zero hp'
    have hdev : plaqDev U (p.1.cast C.cellNum_zero, p.2) = plaqDev (V 0) p := by
      refine Eq.trans (plaqDev_congr (V' := V.background) (eqOnBondsIn_toConfig_iff.2 fun b hb ↦ ?_)) (plaqDev_cast_apply_cast _ (V 0) p.1 p.2.1 p.2.2)
      obtain ⟨h1, h2⟩ := mem_bondsIn.1 hb
      have hcor := (mem_plaquettesIn.1 hpB).2
      exact eq_background_of_mem_componentConfigs zero_lt_one hU (mem_sdiff.2 ⟨hBX (hcor h1), disjoint_left.1 hBΩ (hcor h1)⟩)
        (mem_sdiff.2 ⟨hBX (hcor h2), disjoint_left.1 hBΩ (hcor h2)⟩)
    have h1 := half_sq_le_regionAction hpos U hpB
    rw [hdev] at h1
    have h2 := pow_le_pow_left₀ num.η_nonneg hlt.le 2
    linarith only [num.action_le, h1, h2, hG]
  have ha : 0 ≤ a := le_trans (by have := num.η_nonneg; positivity) num.η_le
  have hbox : regionAction (fun _ ↦ 1) (plaquettesBasedIn (failedTestNbhd hk c)) U.toConfig ≤
      regionAction (fun _ ↦ 1) (plaquettesIn (failedTestBox hk c)) U.toConfig :=
    regionAction_le_of_subset (plaquettesBasedIn_failedTestNbhd_subset c) (fun _ _ ↦ zero_le_one) U.isGaugeField_toConfig
  have ht₀ : κ.ε (n + 1) ≠ 0 := fun h ↦ num.ε_succ_pos.ne' (by rw [h, ENNReal.toReal_zero])
  have ht : κ.ε (n + 1) ≠ ∞ := fun h ↦ num.ε_succ_pos.ne' (by rw [h, ENNReal.toReal_top])
  rcases mem_union.1 hc with h | h
  · have hlt := lt_of_zetaPart_ne_zero num.κs_pos ht₀ ht hpair hz h
    have h1 := quarter_sq_sub_sub_le_regionAction num.comparison num.setting num.mean num.fifty_le_R num.LR_le num.η_nonneg hs le_rfl
      (mul_nonneg zero_le_two ha) le_rfl (mul_le_mul_of_nonneg_left num.η_le zero_le_two) num.a_le num.average_le (hHB.trans hBX) hHn
      (hBΩ.mono_left hHB) hU ENNReal.toReal_nonneg num.ε_succ_le hV' (by rw [ENNReal.ofReal_toReal ht, ← hf]; exact hlt)
    have h2 := num.loss_plaquette
    have h3 : (κ.ε (n + 1)).toReal ^ 2 / (8 * κ.minimiser.B₃ ^ 2) = ((κ.ε (n + 1)).toReal / κ.minimiser.B₃) ^ 2 / 8 := by
      have := κ.minimiser.B₃_pos.ne'
      field_simp
    refine (min_le_left _ _).trans ?_
    unfold configLoss at h2
    rw [h3] at h2 ⊢
    linarith only [h1, h2, hbox, hG]
  · have hϑ : κ.ϑ n ≠ 0 := fun h ↦ num.ϑ_pos.ne' (by rw [h, ENNReal.toReal_zero])
    have hϑ' : κ.ϑ n ≠ ∞ := fun h ↦ num.ϑ_pos.ne' (by rw [h, ENNReal.toReal_top])
    obtain ⟨hdev, htop⟩ := deviation_of_zetaPart_ne_zero num.κs_pos ht₀ ht (mul_ne_zero two_ne_zero hϑ)
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hϑ') hpair hz h
    have hregion := (mem_zetaPairs.1 hpair).2.2.2.2
    have h1 := mul_sq_sub_le_regionAction_add_gaugeFixingFunction num.comparison num.deviationAction num.setting num.localised num.mean
      (fun d hd ↦ mem_refine.2 ((mem_zetaPairs.1 hpair).2.1 d hd).2) h (hf' ▸ hdev)
      (by rw [← CubeTestParams.test_congr _ hV', ← hf]; exact htop) num.ε_pos (fun y hy hyB ↦ by
        have hyX := mem_unionSites.1 (failedTestBox_subset_of_mem_zetaPairs hpair hc hyB)
        have hy' : y ∈ ℓ.gaugePointsOff hk P σ.region := by
          obtain ⟨h3, h4⟩ := mem_filter.1 hy
          exact mem_filter.2 ⟨h3, fun h6 ↦ h4 (mem_unionSites.2 ((hregion _ hyX).2 (mem_unionSites.1 h6)))⟩
        exact (mul_ne_zero_iff.1 (mul_ne_zero_iff.1 (gauge_of_zetaPart_ne_zero hz hy' hyX)).1).2)
      num.fifty_le_R num.LR_le num.summation num.η_nonneg hs num.η_le (mul_nonneg zero_le_two ha) le_rfl num.a_le num.ε_le num.cube_le num.radius_le
      (hHB.trans hBX) hHn (hBΩ.mono_left hHB) hU
    have h2 := num.loss_deviation
    have h3 : γ₀ / (8 * N) * (κ.ϑ n).toReal ^ 2 = 2 * (γ₀ * (κ.ϑ n).toReal ^ 2 / (16 * N)) := by
      have : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
      field_simp
      ring
    refine (min_le_right _ _).trans ?_
    unfold configLoss at h2
    rw [h3] at h1
    linarith only [h1, h2, hbox]

end Label

end CoreLean.WilsonLoop

end

end
