module

public import CoreLean.WilsonLoop.Core.LabelGaugeGroup
public import CoreLean.WilsonLoop.Core.StageCovariance
public import CoreLean.WilsonLoop.Core.StepFieldLocality
public import CoreLean.WilsonLoop.Core.StepIdentity
public import CoreLean.WilsonLoop.Core.OldTestsCubes
public import CoreLean.WilsonLoop.Core.StepTermComponentForm

/-!
# The tests and gauge fixings of a step — `lem:stage-invariance`(ii)

At the points read by the deviation tests the transformation of the old lattice agrees
with the lift of the transformation of the new lattice. The reference field of a cube
transforms by that lift.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open CubeGrid Cubes

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {n : ℕ} {hk : n < C.k}
  {ℓ : Label C n} {σ : ℓ.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)}
  {w : Site C.size → G.carrier}

namespace Label

theorem unionSites_D₂_subset_gaugeRegion (ℓ : Label C n) (hk : n < C.k)
    (P : Finset (C.s (n + 1) hk).Idx) :
    (C.r (n + 1) hk).unionSites (ℓ.D₂ hk P) ⊆ ℓ.gaugeRegion n hk :=
  unionSites_mono (compl_subset_compl.2 subset_union_right)

theorem cubeSupport_subset_gaugeRegion {P : Finset (C.s (n + 1) hk).Idx}
    {d : (C.s (n + 1) hk).Idx}
    (hd : d ∈ refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₃ hk P)) :
    cubeSupport C (n + 1) hk d 4 ⊆ ℓ.gaugeRegion n hk := by
  rw [← inner_unionSites_of_dvd (C.s_side_dvd_r hk)] at hd
  refine (cubeSupport_four_subset_unionSites_enlarge hd).trans
    ((unionSites_mono ?_).trans (ℓ.unionSites_D₂_subset_gaugeRegion hk P))
  rw [← enlargeIter_one, enlargeIter_subset_iff]
  exact subset_rfl

theorem gaugeGroup_blockCentre (hw : w ∈ (ℓ.step σ hLR).gaugeGroup G)
    {P : Finset (C.cells (n + 1) hk).Idx} (hP : P ⊆ ℓ.gaugePoints hk ∅)
    (z : Site (C.cellNum n)) (hz : z ∈ C.offCentrePoints n hk P) :
    w ((C.cells n hk.le).centre (C.blockCentre n hk z)) = w ((C.cells n hk.le).centre z) := by
  have hx := ℓ.centre_mem_unionSites_D₂_of_mem_offCentrePoints
    (Scales.offCentrePoints_mono hP hz)
  have h := ((mem_gaugeGroup_step_iff σ hLR).1 hw).2 _
    (ℓ.unionSites_D₂_subset_gaugeRegion hk ∅ hx)
  rw [← C.centre_blockCentre_cubeOf hk, (C.cells n hk.le).cubeOf_centre z] at h
  exact h

end Label

namespace HistoryTests

variable [CompactSpace G.carrier] [NeZero N] {H : HistoryTests C G} {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  (hS : H.MinimiserSetting K hr hG eMc)
include hS

/-- On a cube with finite plaquette test the reference field transforms by the lift
of the transformation at the coarse sites (`def:step-regions`(iii)). -/
theorem cubeReferenceField_gauge {d : (C.s (n + 1) hk).Idx}
    {V : GField G (C.cellNum (n + 1))} (hV : H.cubeTest.test (n + 1) hk d V ≠ ⊤)
    (v : Site (C.cellNum (n + 1)) → G.carrier) :
    H.cubeTest.cubeReferenceField H.𝔱 n hk d (V.gauge v) =
      (H.cubeTest.cubeReferenceField H.𝔱 n hk d V).gauge fun z ↦
        (C.cells (n + 1) hk).blockConst v ((C.cells n hk.le).centre z) := by
  have hu := hS.minimiserHyp_cubeSeq d
  have hv := (isRegularCubeData_of_cubeTest_ne_top hV).1
  let D := cubeSeq C H.cubeTest.eMc H.cubeTest.M₁ H.cubeTest.heMc (n + 1) hk d
  have hsc (x) : D.toDomSeq.sc x ≤ n + 1 := by
    by_contra! hx
    have h : x ∈ D.Ω (n + 1 + 1) := (D.toDomSeq.mem_iff x _).2 hx
    rw [show D.Ω (n + 1 + 1) = ∅ from cubeSeq_Ω_succ ..] at h
    exact notMem_empty _ h
  have e (x : Site C.size) (i : ℕ) (hi : i ≤ C.k) (hin : i ≤ n + 1) :
      (C.cells (n + 1) hk).blockConst v ((C.cells i hi).centre ((C.cells i hi).cubeOf x)) =
        (C.cells (n + 1) hk).blockConst v x := by
    have hdiv := C.cells_side_dvd_cells hi hk hin
    exact ((C.cells i hi).blockConst_centre_of_dvd hdiv v _).trans
      (congrArg v (parent_cubeOf hdiv x))
  unfold CubeTestParams.cubeReferenceField evaluationField
  rw [cubeData_gauge, DomainSeq.stepBackgroundField_gauge hu.two_mul_L_le hu.containsLayerBlocks
    hu.containsΩOneBonds hu.minimalOrbit hu.a₁v_nonneg hv _ ?_, fieldAverage_gauge]
  exact fun _ h ↦ h.gauge fun x i hi ↦ (e x _ _ (hi.trans_le (hsc x))).trans
    (e x _ _ (hi.le.trans (hsc x))).symm

/-- The test of a deviation is invariant on the cubes where the gauge is fixed. -/
theorem deviation_gauge (hw : w ∈ (ℓ.step σ hLR).gaugeGroup G)
    {P : Finset (C.s (n + 1) hk).Idx} {d : (C.s (n + 1) hk).Idx}
    (hd : d ∈ refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₃ hk P))
    (V : GField G (C.cellNum n)) :
    H.deviation n hk d (V.gauge fun z ↦ w ((C.cells n hk.le).centre z)) =
      H.deviation n hk d V := by
  unfold deviation CubeTestParams.deviationTest
  rw [stepAverage_gauge, CubeTestParams.test_gauge]
  split_ifs with hv
  · rfl
  rw [cubeReferenceField_gauge hS hv, cubeDeviation, cubeDeviation]
  refine Eq.trans ?_ (bondsDeviation_gauge _ _ _ (fun z ↦ w ((C.cells n hk.le).centre z)))
  refine bondsDeviation_congr (fun _ _ ↦ rfl) fun b hb ↦ ?_
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 (deviationBonds_subset_bondsWithin d hb)
  have h := ((Label.mem_gaugeGroup_step_iff σ hLR).1 hw).2
  have he := Label.cubeSupport_subset_gaugeRegion hd
  exact congrArg₂ (fun p q : G.carrier ↦ p *
    H.cubeTest.cubeReferenceField H.𝔱 n hk d (stepAverage C.toScales H.cubeTest.hr n hk V)
      b.1 b.2 * q⁻¹) (h _ (he h₁)) (h _ (he h₂))


/-- All deviation tests in the new test region use the same transformation on the two
fields that they compare. -/
theorem deviationTestProduct_gauge (hw : w ∈ (ℓ.step σ hLR).gaugeGroup G)
    (V : GField G (C.cellNum n)) :
    H.deviationTestProduct n hk σ.newS (V.gauge fun z ↦ w ((C.cells n hk.le).centre z)) =
      H.deviationTestProduct n hk σ.newS V := by
  obtain ⟨P, -, Q, -, he⟩ := Label.mem_newRegions.1 σ.region.2
  have hsub : σ.region.1 ⊆ ℓ.D₃ hk P := he ▸ ℓ.newΩ_subset_D₃ hk (Q := Q)
  refine prod_congr rfl fun d hd ↦ ?_
  have h := inner_mono (σ.newS_subset_region.trans (unionSites_mono hsub)) hd
  rw [inner_unionSites_of_dvd (C.s_side_dvd_r hk)] at h
  dsimp only
  rw [deviation_gauge hS hw h]

/-- Gauge invariance of the sum over the pairs of sets of failed tests in
`def:step-weights`(i). -/
theorem stepZeta_gauge (hw : w ∈ (ℓ.step σ hLR).gaugeGroup G) (g : ℝ)
    (V : GField G (C.cellNum n)) (W : GField G (C.cellNum (n + 1))) :
    H.stepZeta ℓ hk g σ.region (V.gauge fun z ↦ w ((C.cells n hk.le).centre z))
      (W.gauge fun z ↦ w ((C.cells (n + 1) hk).centre z)) =
    H.stepZeta ℓ hk g σ.region V W := by
  refine sum_congr rfl fun P _ ↦ sum_congr rfl fun Q hQ ↦ ?_
  have hQ' := mem_powerset.1 (mem_filter.1 hQ).1
  have hP : ℓ.gaugePointsOff hk P σ.region ⊆ ℓ.gaugePoints hk ∅ :=
    (filter_subset _ _).trans (ℓ.gaugePoints_subset_gaugePoints_empty P)
  rw [zetaTerm_eq, zetaTerm_eq,
    H.𝔱.gaugeFixingWeight_gauge_of_blockCentre _ _ _ _ (Label.gaugeGroup_blockCentre hw hP)]
  simp only [CubeTestParams.test_gauge]
  refine congrArg (· * _) (congrArg (_ * ·) (softTerm_congr fun d hd ↦ ?_))
  refine deviation_gauge hS hw (P := P) ?_ V
  exact (mem_union.1 hd).elim (fun h ↦ (mem_sdiff.1 h).1) fun h ↦ hQ' (mem_sdiff.1 h).1

/-- The inner field weight of `thm:step-identity`, including both gauge fixings. -/
theorem stepFieldWeight_gauge (hw : w ∈ (ℓ.step σ hLR).gaugeGroup G) (g : ℝ)
    (V : GField G (C.cellNum n)) (W : GField G (C.cellNum (n + 1))) :
    H.stepFieldWeight ℓ σ.region g (V.gauge fun z ↦ w ((C.cells n hk.le).centre z))
      (W.gauge fun z ↦ w ((C.cells (n + 1) hk).centre z)) =
    H.stepFieldWeight ℓ σ.region g V W := by
  obtain ⟨P, -, Q, -, he⟩ := Label.mem_newRegions.1 σ.region.2
  have hsub : σ.region.1 ⊆ ℓ.D₂ hk P := he ▸ ℓ.newΩ_subset_D₂ hk (Q := Q)
  have hP : (C.cells (n + 1) hk).pointsIn ((C.r (n + 1) hk).unionSites σ.region) ⊆
      ℓ.gaugePoints hk ∅ :=
    (pointsIn_mono (unionSites_mono hsub)).trans (ℓ.gaugePoints_subset_gaugePoints_empty P)
  rw [stepFieldWeight, stepFieldWeight, stepZeta_gauge hS hw, regionTest_gauge,
    H.𝔱.gaugeFixingFunction_gauge_of_blockCentre _ _ (Label.gaugeGroup_blockCentre hw hP)]

end HistoryTests

end CoreLean.WilsonLoop
