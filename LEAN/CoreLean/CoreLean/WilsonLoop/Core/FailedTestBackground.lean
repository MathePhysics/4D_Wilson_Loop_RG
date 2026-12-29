module

public import CoreLean.WilsonLoop.Core.BoxTorusExtension
public import CoreLean.WilsonLoop.Core.CellCentreDistance
public import CoreLean.WilsonLoop.Core.CollectedFamily
public import CoreLean.WilsonLoop.Core.FailedTestAction
public import CoreLean.WilsonLoop.Core.GridSymmetry
public import CoreLean.WilsonLoop.Core.MinimiserLatticeSymm
public import CoreLean.WilsonLoop.Core.StepDeviationFactors

/-!
# A background at a failed test which reads the fields near the test only

`lem:deviation-test-action` bounds from below the action of the background of the term at a failed
test of the deviation, and needs regular data on the torus.  The factor of a component is a
supremum over the fields outside the component, which need not be regular.  We therefore use the
background of another field: the extension of `V_n` from the two layers of cubes of `𝗋_{n+1}` about
the test to the torus (`exists_eqOnBondsIn_siteBox_plaqDev_le`), as data of the torus sequence of the
order `n`.

## Main statements

* `CoreLean.WilsonLoop.exists_deviationTestSetting`: at a failed test of the deviation there is such a
  field, and with it the setting of `lem:deviation-test-action`.

## Implementation notes

* The Core takes the background of the term at every field outside the component, where its data need
  not be regular (`continuum_limit/FINDINGS.md`, F649).
* The constant of the data is `60 LMR_{n+1} √N η` for plaquettes of `V_n` of at most `η` near the test.

## References

* Core, `lem:step-component-factor`, `lem:component-configurations`, `lem:deviation-test-action`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid HistoryTests

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {n : ℕ}

/-- The two layers of cubes of `𝗋_{n+1}` about the cube of `□'`. -/
def failedTestBox (hk : n < C.k) (c : (C.s (n + 1) hk).Idx) : Finset (Site C.size) :=
  (C.r (n + 1) hk).unionSites (enlargeIter 2 {parent (C.s (n + 1) hk) (C.r (n + 1) hk) c})

/-- The points of `T^{(n)}` in the two layers of cubes about `□'` form a ball of the radius
`(5LMR_{n+1} - 1)/2`. -/
theorem pointsIn_failedTestBox (hk : n < C.k) (c : (C.s (n + 1) hk).Idx) :
    (C.cells n hk.le).pointsIn (failedTestBox hk c) =
      siteBox (n := C.cellNum n) ((C.cells n hk.le).cubeOf ((C.r (n + 1) hk).centre
        (parent (C.s (n + 1) hk) (C.r (n + 1) hk) c))) ((5 * (C.L * C.M * C.R (n + 1)) - 1) / 2) := by
  have hd : (C.cells n hk.le).side ∣ (C.r (n + 1) hk).side :=
    (Scales.cells_side_dvd_cells _ hk n.le_succ).trans (C.cells_side_dvd_r hk)
  have hodd : Odd (C.L * C.M * C.R (n + 1)) := by
    have hL := C.odd_L
    exact (hL.mul (hL.pow)).mul (hL.pow)
  obtain ⟨w, hw⟩ := hodd
  have hs : (C.r (n + 1) hk).side = C.L ^ n * (C.L * C.M * C.R (n + 1)) := by
    rw [C.r_side, pow_succ]; ring
  have hLn : 0 < C.L ^ n := Nat.pow_pos C.L_pos
  have key : ∀ d, C.L ^ n * d ≤ (C.L ^ n * (2 * w + 1) - 1) / 2 + 2 * (C.L ^ n * (2 * w + 1)) ↔
      d ≤ (5 * (2 * w + 1) - 1) / 2 := fun d ↦ by
    have e1 : C.L ^ n * (2 * d) = 2 * (C.L ^ n * d) := by ring
    constructor
    · intro h
      have e2 : C.L ^ n * (5 * (2 * w + 1)) = 5 * (C.L ^ n * (2 * w + 1)) := by ring
      have h2 : 0 < C.L ^ n * (2 * w + 1) := Nat.mul_pos hLn (by omega)
      have h3 := Nat.lt_of_mul_lt_mul_left (a := C.L ^ n) (b := 2 * d) (c := 5 * (2 * w + 1))
        (by rw [e1, e2]; omega)
      omega
    · intro h
      have h1 : C.L ^ n * (2 * d) ≤ C.L ^ n * (5 * (2 * w + 1) - 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have e2 : C.L ^ n * (5 * (2 * w + 1) - 1) = 5 * (C.L ^ n * (2 * w + 1)) - C.L ^ n := by
        rw [Nat.mul_sub, mul_one]; congr 1; ring
      rw [e1, e2] at h1
      have h2 : C.L ^ n ≤ C.L ^ n * (2 * w + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
  ext y
  refine Iff.trans ?_ mem_siteBox.symm
  rw [mem_pointsIn, failedTestBox, unionSites_enlargeIter, singleton_biUnion, mem_siteBox,
    ← centre_cubeOf_centre hd]
  refine (iff_of_eq (congrArg (· ≤ _) (Scales.dinf_centre_cells (S := C.toScales) hk.le y _))).trans ?_
  rw [hs, hw]
  rw [cubeOf_centre]
  exact key _

theorem deviationHull_subset_failedTestBox (hk : n < C.k) (c : (C.s (n + 1) hk).Idx) :
    deviationHull hk c ⊆ failedTestBox hk c :=
  Label.deviationHull_subset_enlargeIter c

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

/-- **The setting of `lem:deviation-test-action` at a failed test, from the fields near the test**:
let the test of the deviation of `□' ∈ 𝖰` fail at `V_n`, let the plaquettes of `V_n` in the two layers
of cubes of `𝗋_{n+1}` about `□'` be at most `η`, and let the cutoff of the axial gauge not vanish at
the points of the gauge fixing there.  Then there is a field `V̂` of `T^{(n)}` which equals `V_n` in
these cubes, such that the background of `V̂` for the torus sequence of the order `n` satisfies the
hypotheses of the lemma, with data regular with the constant `2a`, for every small `a ≥ 30 LMR_{n+1} √N η`. -/
theorem exists_deviationTestSetting [ConnectedSpace G.carrier] {H : HistoryTests C G}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
    {Q : LocalisedBackgroundConstants} {ℓ : Label C n} {hk : n < C.k}
    {P Q' : Finset (C.s (n + 1) hk).Idx} {c : (C.s (n + 1) hk).Idx} {Vn : GField G (C.cellNum n)}
    (hS : H.MinimiserSetting K hr hG eMc) (hQ : K.IsLocalisedBackgroundConstants hr hG eMc Q)
    (h𝔱 : H.𝔱 = TransportRule.mean C.toScales hr hG)
    (hD₃ : Q' ⊆ refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₃ hk P)) (hc : c ∈ Q')
    (hdev : 2 * H.ϑ n < H.deviation n hk c Vn)
    (htop : H.cubeTest.test (n + 1) hk c (stepAverage C.toScales H.cubeTest.hr n hk Vn) ≠ ⊤)
    (hε : 0 < (H.ε n).toReal)
    (hax : ∀ y ∈ ℓ.gaugePointsOff hk P (ℓ.newΩ hk P Q'),
      (C.cells (n + 1) hk).centre y ∈ failedTestBox hk c → H.𝔱.axialCutoff n hk (H.ε n).toReal {y} Vn ≠ 0)
    (hR : 50 ≤ C.R (n + 1)) (hsum : summationR1 C.L (1 / 2) Q.δ₂ ≤ 27 * (C.M : ℝ)) {η a : ℝ}
    (hη : 0 ≤ η) (hsmall : C.PlaqSmallOn n hk.le (failedTestBox hk c) η Vn)
    (ha : 30 * (C.L * C.M * C.R (n + 1) : ℕ) * (Real.sqrt N * η) ≤ a) (ha' : 2 * a ≤ K.a₁v)
    (hεa : 4 * (H.ε n).toReal ≤ 100 * (L : ℝ) ^ 2 * K.B₃ * deviationEps L K.B₃ a)
    (hcube : Q.K₃ * Q.ρ (K.B₃ * deviationEps L K.B₃ a) ((C.M₂ * C.R (n + 1) : ℕ) : ℝ) ≤
      (H.ϑ n).toReal) :
    ∃ V : GField G (C.cellNum n),
      EqOnBondsIn ((C.cells n hk.le).pointsIn (failedTestBox hk c)) V Vn ∧
      H.DeviationTestSetting ℓ K hr hG eMc Q a P Q' c V
        (.torus C.toScales C.eM C.eM_le_mT 27 n hk.le) (Data.ofLayer n V)
        (axialMinimiser hr (.torus C.toScales C.eM C.eM_le_mT 27 n hk.le) univ hG H.𝔱 K.a₀v K.a₁v
          (Data.ofLayer n V)) := by
  classical
  obtain rfl := hS.L_eq
  set w := C.L * C.M * C.R (n + 1) with hw
  have hw50 : 50 ≤ w := hR.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos C.L_pos (Nat.pow_pos C.L_pos)))
  set T := failedTestBox hk c with hT
  have hball := pointsIn_failedTestBox hk c
  have hTu : (C.r (n + 1) hk).IsUnion T := isUnion_unionSites _
  have hNη : 0 ≤ Real.sqrt N * η := mul_nonneg (Real.sqrt_nonneg _) hη
  have ha0 : 0 ≤ a := le_trans (by positivity) ha
  obtain ⟨V, hV, hV1, hVp⟩ := exists_eqOnBondsIn_siteBox_plaqDev_le (m := C.cellNum n)
    (c := (C.cells n hk.le).cubeOf ((C.r (n + 1) hk).centre
      (parent (C.s (n + 1) hk) (C.r (n + 1) hk) c))) (ρ := (5 * w - 1) / 2) (by omega) Vn hη
    fun p hp ↦ hsmall p (hball.symm ▸ hp)
  have hVT : EqOnBondsIn ((C.cells n hk.le).pointsIn T) V Vn := fun b hb ↦ hV b (hball ▸ hb)
  have hHT := deviationHull_subset_failedTestBox hk c
  have h4T : cubeSupport C (n + 1) hk c 4 ⊆ T :=
    ((cubeSupport_subset_failedTestNbhd c hR).trans (failedTestNbhd_subset_deviationHull hk c)).trans hHT
  have hV4 : EqOnBondsIn (n := C.cellNum n)
      ((C.cells n hk.le).pointsIn (cubeSupport C (n + 1) hk c 4)) V Vn :=
    hVT.mono fun y hy ↦ mem_pointsIn.2 (h4T (mem_pointsIn.1 hy))
  -- the data are regular
  have hreg : IsRegularData hr (.torus C.toScales C.eM C.eM_le_mT 27 n hk.le) univ (Data.ofLayer n V)
      (2 * a) := by
    refine (DomainSeq.torus_isRegularData_univ_iff hr).2 fun q hq ↦ ?_
    rw [Data.ofLayer_same]
    refine (hVp q hq).trans ?_
    have h1 : (((5 * w - 1) / 2 : ℕ) : ℝ) ≤ 5 / 2 * w := by
      have h2 : 2 * ((5 * w - 1) / 2) ≤ 5 * w := by omega
      have h3 : (2 : ℝ) * (((5 * w - 1) / 2 : ℕ) : ℝ) ≤ 5 * w := by exact_mod_cast h2
      linarith only [h3]
    have h2 := mul_le_mul_of_nonneg_right h1 hNη
    linarith only [h2, ha]
  -- the numbers of the minimiser fit
  have h0 : K.R₂ * C.L ^ K.eM₁ ≤ C.L ^ eMc := hS.R₂_mul_M₁_le
  have hR2 := K.twentyOne_mul_le_R₂
  have hL3 := C.three_le_L
  have hp := Nat.pow_pos (n := K.eM₁) C.L_pos
  have hM2 := C.eM₂_add_two_le
  have hMc := hS.eMc_le_eM₂
  have h10 : 10 * C.L ^ K.eM₁ < C.L ^ eMc :=
    (Nat.mul_lt_mul_of_pos_right (by omega : 10 < K.R₂) hp).trans_le h0
  have h1e : K.eM₁ ≤ eMc := (Nat.pow_le_pow_iff_right (by omega : 1 < C.L)).1 (by omega)
  have hpe : C.L ^ eMc ≤ C.L ^ C.eM := Nat.pow_le_pow_right C.L_pos (by omega)
  have hfit : K.Fits (.torus C.toScales C.eM C.eM_le_mT 27 n hk.le) := ⟨rfl, by omega,
    (h0.trans hpe).trans (Nat.le_mul_of_pos_left _ (by norm_num)),
    h10.trans_le (hpe.trans (Nat.pow_le_pow_right C.L_pos C.eM_le_mT))⟩
  have hRM : 2 * C.L ≤ 27 * C.L ^ C.eM :=
    Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (by omega) _)
  have hmT := C.eM_le_mT
  have hmin := axialMinimiser_isMinimal_isAxialGaugeOn (𝔱 := H.𝔱) hRM
    DomainSeq.containsLayerBlocks_univ DomainSeq.containsΩOneBonds_univ
    (hS.isMinimalOrbit _ hfit (by omega) (DomainSeq.Support.univ ..)) K.a₁v_pos.le (hreg.mono ha')
  -- the cutoff of the axial gauge
  have hcut : H.𝔱.axialCutoff n hk (H.ε n).toReal (ℓ.gaugePointsOff hk P (ℓ.newΩ hk P Q')) V ≠ 0 := by
    rw [TransportRule.axialCutoff_eq_prod]
    refine prod_ne_zero_iff.2 fun y hy ↦ ?_
    have hbl : ∀ z : Site (C.cellNum n), parent (C.cells n hk.le) (C.cells (n + 1) hk) z = y →
        ((C.cells n hk.le).centre z ∈ T ↔ (C.cells (n + 1) hk).centre y ∈ T) := fun z hz ↦ by
      rw [hT, failedTestBox, mem_unionSites, mem_unionSites, ← parent_cubeOf (C.cells_side_dvd_r hk),
        cubeOf_centre_eq_parent (Scales.cells_side_dvd_cells _ hk n.le_succ) z, hz,
        cubeOf_centre_eq_parent (C.cells_side_dvd_r hk)]
    by_cases hyT : (C.cells (n + 1) hk).centre y ∈ T
    · rw [H.𝔱.axialCutoff_congr (V' := Vn) _ _ fun z hz ↦ ?_]
      · exact hax y hy hyT
      · refine H.𝔱.transport_congr n hk V Vn z fun b hb ↦ hVT b ?_
        obtain ⟨h2, h3⟩ := mem_bondsIn.1 hb
        have hy' := mem_singleton.1 (Scales.mem_offCentrePoints.1 hz).1
        exact mem_bondsIn.2 ⟨mem_pointsIn.2 ((hbl _ ((mem_children.1 h2).trans hy')).2 hyT),
          mem_pointsIn.2 ((hbl _ ((mem_children.1 h3).trans hy')).2 hyT)⟩
    · refine prod_ne_zero_iff.2 fun z hz ↦ ?_
      have h1 : H.𝔱.transport n hk V z = 1 := by
        rw [H.𝔱.transport_congr n hk V 1 z fun b hb ↦ ?_, h𝔱]
        · exact TransportRule.mean_transportsOne hr hG n hk z
        · obtain ⟨h2, h3⟩ := mem_bondsIn.1 hb
          have hy' := mem_singleton.1 (Scales.mem_offCentrePoints.1 hz).1
          exact hV1 b.1 b.2
            (fun h ↦ hyT ((hbl _ ((mem_children.1 h2).trans hy')).1 (mem_pointsIn.1 (hball ▸ h))))
            fun h ↦ hyT ((hbl _ ((mem_children.1 h3).trans hy')).1 (mem_pointsIn.1 (hball ▸ h)))
      rw [h1, Set.indicator_of_mem]
      · exact one_ne_zero
      · refine lt_of_eq_of_lt ?_ hε
        exact (congrArg norm (sub_self _)).trans norm_zero
  refine ⟨V, hVT, ?_⟩
  exact {
    minimiserSetting := hS
    isLocalisedBackgroundConstants := hQ
    𝔱_eq := h𝔱
    subset_D₃ := hD₃
    mem := hc
    deviation_gt := by
      rw [HistoryTests.deviation, H.cubeTest.deviationTest_congr H.𝔱 hV4]
      exact hdev
    test_ne_top := by
      rw [CubeTestParams.test_congr (V' := stepAverage C.toScales H.cubeTest.hr n hk Vn)]
      · exact htop
      · intro b hb
        obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
        exact stepAverage_apply_congr _ hk (isUnion_cubeSupport C (n + 1) hk c 4) le_rfl
          (mem_pointsIn.1 h₁) (mem_pointsIn.1 h₂) (eqOnBondsIn_toConfig_iff.2 hV4)
    axialCutoff_ne_zero := hcut
    fits := hfit
    isRegularData := hreg
    isMinimal := hmin.1
    isAxialGaugeOn := hmin.2
    hull_subset := fun j hj ↦ by
      rw [DomainSeq.torus_Ω_of_le hj]
      exact subset_univ _
    disjoint_hull := fun j hj ↦ by
      rw [DomainSeq.torus_Ω_of_lt hj]
      exact disjoint_empty_right _
    data_eq := fun b _ ↦ by rw [Data.ofLayer_same]
    fifty_le_R := hR
    summationR1_le := hsum
    cube_le := hcube
    four_mul_ε_le := hεa }

end CoreLean.WilsonLoop

end

end
