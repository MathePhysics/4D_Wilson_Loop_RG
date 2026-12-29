module

public import CoreLean.WilsonLoop.Core.OldTestsReference
public import CoreLean.WilsonLoop.Core.StageBoundaryData
public import CoreLean.WilsonLoop.Core.StepInnerOuter

/-!
# The deviation test at the bonds which meet `Ω_{j+1}` — `prop:preparatory-tests`(v)

Let `Û = U^{(m+1)}_{n,X}` be the new background of the stage `m`, `j = h + m`, with the properties
`Label.IsSmallOld.StageNewBackground` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of
`prop:preparatory-tests`).  By `lem:two-averages` on `𝖸_X = W_j^{∼10} \ (Z_j ∩ X)` the average
`M^j(U_{𝖸_X})` is near `V^{(j)}_X = M^j(Û)` at the bonds of `(□^{∼2})^*`, for the cubes `□` of
`𝗌_{j+1}` in `W_j^{∼9} \ W_j^{∼6}`.  With the test of the outer variable `A'_j`, which bounds
`e^{i g_j A'_j}` at these bonds where they meet `Ω_{j+1}`, and `eq:preparatory-eta1` this gives
`eq:preparatory-deviation`.

## Main statements

Under `Label.IsSmallOld.StageNewBackground`:

* `exists_isTwoMinimisersSetting_stageBoundary`: `Û` and `U_{𝖸_X}` are in the setting of
  `lem:two-minimisers`(ii) on `𝖸_X`.
* `bondDeviation_localisedField_le`: the average `M^j(U_{𝖸_X})` against `V^{(j)}_X`.
* `cubeDeviation_stageStepField_le`: **`prop:preparatory-tests`(v)**.

The outer variable: `Label.IsSmallOld.ofReal_mul_norm_lt_of_stageOuterTest_ne_zero`, the bound of
`A'_j` at the bonds of `(□^{∼2})^*` which meet `Ω_{j+1}`.

## References

* Core, `prop:preparatory-tests`(v), `eq:preparatory-deviation`, `eq:preparatory-eta1`,
  `lem:two-averages`, `lem:two-minimisers`, `def:preparatory-tests`(iv).
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator ENNReal

namespace CoreLean.WilsonLoop

open GaugeGroup Cubes

variable {N : ℕ} {G : GaugeGroup N}

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

namespace IsSmallOld

/-! ### The cubes and `𝖸_X` -/

section Geometry

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) {j : ℕ}

/-- `W_j^{∼10} \ W_j^{∼5} ⊂ 𝖸_X`, as `Z_j ∩ X ⊂ W_j`. -/
theorem oldNbhd_sdiff_subset_stageBoundaryRegion (hjn : j < n) :
    ℓ.oldNbhd X j 10 \ ℓ.oldNbhd X j 5 ⊆ ℓ.stageBoundaryRegion X j :=
  sdiff_subset_sdiff Subset.rfl (inter_Z_subset_oldNbhd hjn 5)

/-- **The cubes of the test (v) are far from the complement of `𝖸_X`** (Core, the proof of
`prop:preparatory-tests`(v)): for a cube `□` of `𝗌_{j+1}` in `W_j^{∼9} \ W_j^{∼6}` the set `□^{∼10}`
lies in `𝖸_X`, so that the ends of the bonds of `(□^{∼2})^*` are at the distance
`(M₂ R_{j+1} + 20 M_c + 2) a_{j+1}` from the complement of `𝖸_X`, for `R_{j+1} ≥ 8` and
`M_c ≤ M₂`. -/
theorem distGE_compl_stageBoundaryRegion_of_mem_deviationBonds (hL : 28 ≤ C.L) {eMc : ℕ}
    (hM₂ : eMc ≤ C.eM₂) (hjn : j < n) (hR : 8 ≤ C.R (j + 1))
    {c : (C.s (j + 1) (hjn.trans_le ℓ.ord_le)).Idx}
    (hc : c ∈ (C.s (j + 1) (hjn.trans_le ℓ.ord_le)).inner (ℓ.oldNbhd X j 9 \ ℓ.oldNbhd X j 6))
    {b : Fin 4 × Site (C.cellNum j)} (hb : b ∈ deviationBonds j (hjn.trans_le ℓ.ord_le) c)
    {z : Site (C.cellNum j)} (hz : z ∈ bondEnds b) :
    DistGE (C.M₂ * C.R (j + 1) * C.L ^ (j + 1) + 20 * C.L ^ eMc * C.L ^ (j + 1) +
      2 * C.L ^ (j + 1)) (ℓ.stageBoundaryRegion X j)ᶜ
      {(C.cells j (hjn.trans_le ℓ.ord_le).le).centre z} := by
  have hk := hjn.trans_le ℓ.ord_le
  have hsub : cubeSupport C (j + 1) hk c 10 ⊆ ℓ.stageBoundaryRegion X j :=
    (cubeSupport_subset_oldNbhd_sdiff hjn hc (by nlinarith)).trans
      (oldNbhd_sdiff_subset_stageBoundaryRegion hjn)
  have h₀ : DistGE (8 * (C.m (j + 1) hk).side) (cubeSupport C (j + 1) hk c 2)
      (cubeSupport C (j + 1) hk c 10)ᶜ :=
    (C.m (j + 1) hk).distGE_unionSites_enlargeIter _ 2 8
  have hside : C.M₂ * C.R (j + 1) * C.L ^ (j + 1) + 20 * C.L ^ eMc * C.L ^ (j + 1) +
      2 * C.L ^ (j + 1) + C.L ^ j ≤ 8 * (C.m (j + 1) hk).side := by
    have hn : C.L ^ j ≤ C.L ^ (j + 1) := Nat.pow_le_pow_right C.L_pos j.le_succ
    have h := CubeSystem.four_mul_pow_add_two_le hR hM₂
    have h := Nat.mul_le_mul_right (C.L ^ (j + 1)) (show 20 * C.L ^ eMc + 3 ≤
      7 * (C.M₂ * C.R (j + 1)) by omega)
    have hm : (C.m (j + 1) hk).side = C.M₂ * C.R (j + 1) * C.L ^ (j + 1) := C.m_side hk
    rw [hm]
    nlinarith
  exact ((h₀.mono hside Subset.rfl Subset.rfl).siteNbhd.mono le_rfl
    (singleton_subset_iff.2 (centre_mem_siteNbhd_of_mem_deviationBonds hb hz))
    (compl_subset_compl.2 hsub)).symm

include hX in
/-- **`W_j^{∼9} \ W_j^{∼8} ⊂ X ∩ (Ω_{j+1} \ Ω_{j+1}^{∼-1})`** (Core, `eq:old-component`), with the
operation of `𝗋_{j+1}`: the cubes of the shell touch cubes of `W_j^{∼8} = X \ Ω_{j+1}`. -/
theorem oldNbhd_sdiff_subset_inter_sdiff_shrinkSites (hj : P.oldOrder n ≤ j) (hjn : j < n) :
    ℓ.oldNbhd X j 9 \ ℓ.oldNbhd X j 8 ⊆ (C.pi n ℓ.ord_le).unionSites X ∩
      (ℓ.Ω (j + 1) \ (C.r (j + 1) (hjn.trans_le ℓ.ord_le)).shrinkSites (ℓ.Ω (j + 1)) 1) := by
  intro x hx
  obtain ⟨hx₉, hx₈⟩ := mem_sdiff.1 hx
  have hxX := hX.oldNbhd_subset_unionSites hj hjn (by norm_num) hx₉
  refine mem_inter.2 ⟨hxX, mem_sdiff.2 ⟨by_contra fun h ↦ hx₈ ?_, fun h ↦ ?_⟩⟩
  · rw [← hX.sdiff_Ω j hj hjn]
    exact mem_sdiff.2 ⟨hxX, h⟩
  · rw [oldNbhd_of_lt hjn, CubeGrid.mem_unionSites, enlargeIter_succ, mem_enlarge] at hx₉
    obtain ⟨q, hq, hqx⟩ := hx₉
    have hqΩ := CubeGrid.mem_inner.1 (mem_shrink.1 (CubeGrid.mem_unionSites.1 h) q hqx.symm)
      (CubeGrid.centre_mem_sites q)
    have hq₈ : (C.r (j + 1) (hjn.trans_le ℓ.ord_le)).centre q ∈ ℓ.oldNbhd X j 8 := by
      rwa [oldNbhd_of_lt hjn, CubeGrid.mem_unionSites, CubeGrid.cubeOf_centre]
    rw [← hX.sdiff_Ω j hj hjn] at hq₈
    exact (mem_sdiff.1 hq₈).2 hqΩ

include hX in
/-- **The outer variable at the bonds which meet `Ω_{j+1}`** (Core, the proof of
`prop:preparatory-tests`(v), `def:preparatory-tests`(iv)): where the test `χ^{(j)}_cpl` does not
vanish, `g_j ‖A'_j(b)‖ < ϑ_j` at the bonds `b` of `(□^{∼2})^*` with an end in `Ω_{j+1}`, for the
cubes `□` of `𝗌_{j+1}` in `W_j^{∼9} \ W_j^{∼6}`.

If `□` lies outside `W_j^{∼8}`, it is a cube of the test.  Otherwise the end of `b` in `Ω_{j+1}`
lies in `W_j^{∼9}`, near `□`, and outside `W_j^{∼8} = X \ Ω_{j+1}`, hence in a cube `□''` of the
test, and `b` is a bond of `(□''^{∼2})^*` as it is not central. -/
theorem ofReal_mul_norm_lt_of_stageOuterTest_ne_zero [CompactSpace G.carrier] (hL : 28 ≤ C.L)
    {𝔫 : StageNumbers C G} (hj : P.oldOrder n ≤ j) (hjn : j < n) {A : Form1 N (C.cellNum j)}
    (hA : ℓ.stageOuterTest X 𝔫 j hjn A ≠ 0) {c : (C.s (j + 1) (hjn.trans_le ℓ.ord_le)).Idx}
    (hc : c ∈ (C.s (j + 1) (hjn.trans_le ℓ.ord_le)).inner (ℓ.oldNbhd X j 9 \ ℓ.oldNbhd X j 6))
    {b : Fin 4 × Site (C.cellNum j)} (hb : b ∈ deviationBonds j (hjn.trans_le ℓ.ord_le) c)
    (hbΩ : b ∈ C.bondsMeeting j (hjn.trans_le ℓ.ord_le).le (ℓ.Ω (j + 1))) :
    ENNReal.ofReal (𝔫.g j * ‖A b.1 b.2‖) < 𝔫.ϑ j := by
  classical
  have hk := hjn.trans_le ℓ.ord_le
  -- the cubes of the test
  have htest {c' : (C.s (j + 1) hk).Idx} (hc' : (C.s (j + 1) hk).sites c' ⊆
      ℓ.oldNbhd X j 9 \ ℓ.oldNbhd X j 8) (hb' : b ∈ deviationBonds j hk c') :
      ENNReal.ofReal (𝔫.g j * ‖A b.1 b.2‖) < 𝔫.ϑ j := by
    have h := Finset.prod_ne_zero_iff.1 hA c' (CubeGrid.mem_inner.2 (hc'.trans ?_))
    · by_contra hlt
      exact h (ite_eq_right fun h' ↦ hlt (h' b (mem_inter.2 ⟨hb', hbΩ⟩)))
    · exact hX.oldNbhd_sdiff_subset_inter_sdiff_shrinkSites hj hjn
  have hunion (k : ℕ) : (C.s (j + 1) hk).IsUnion (ℓ.oldNbhd X j k) :=
    (isUnion_oldNbhd hjn k).of_dvd (C.s_side_dvd_r hk)
  rcases (hunion 8).sites_subset_or_disjoint c with hc₈ | hc₈
  swap
  · exact htest (subset_sdiff.2 ⟨(CubeGrid.mem_inner.1 hc).trans sdiff_subset, hc₈⟩) hb
  -- the end `z` of `b` in `Ω_{j+1}`, and its cube
  obtain ⟨z, hz, hzΩ⟩ : ∃ z ∈ bondEnds b, (C.cells j hk.le).centre z ∈ ℓ.Ω (j + 1) := by
    rcases Scales.mem_bondsMeeting.1 hbΩ with h | h
    exacts [⟨_, Sym2.mem_mk_left _ _, h⟩, ⟨_, Sym2.mem_mk_right _ _, h⟩]
  have hz₉ : (C.cells j hk.le).centre z ∈ ℓ.oldNbhd X j 9 := by
    have hz₄ : (C.cells j hk.le).centre z ∈ cubeSupport C (j + 1) hk c 4 := by
      obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 (deviationBonds_subset_bondsWithin c hb)
      rcases Sym2.mem_iff.1 hz with rfl | rfl
      exacts [h₁, h₂]
    have h := CubeSystem.cubeSupport_subset_unionSites_enlarge_cubeOf le_rfl hk c
      (l := 4) (by nlinarith) hz₄
    rw [oldNbhd_of_lt hjn, enlargeIter_succ]
    refine CubeGrid.unionSites_mono (enlarge_mono (singleton_subset_iff.2 ?_)) h
    have h' := hc₈ (CubeGrid.centre_mem_sites c)
    rwa [oldNbhd_of_lt hjn, CubeGrid.mem_unionSites] at h'
  have hz₈ : (C.cells j hk.le).centre z ∉ ℓ.oldNbhd X j 8 := fun h ↦ by
    rw [← hX.sdiff_Ω j hj hjn] at h
    exact (mem_sdiff.1 h).2 hzΩ
  refine htest (c' := (C.s (j + 1) hk).cubeOf ((C.cells j hk.le).centre z))
    (((hunion 9).sdiff (hunion 8)) _ (mem_sdiff.2 ⟨hz₉, hz₈⟩))
    (mem_deviationBonds_of_mem_stepStarBonds (isUnion_cubeSupport C (j + 1) hk c 2) hb ?_)
  rw [Scales.mem_bondsMeeting]
  rcases Sym2.mem_iff.1 hz with rfl | rfl
  exacts [.inl (CubeGrid.mem_sites_cubeOf _), .inr (CubeGrid.mem_sites_cubeOf _)]

include hX in
/-- **The bonds of `(□^{∼2})^*` are deep in `𝖸_X`** (Core, the proof of
`prop:preparatory-tests`(v)): for a cube `□` of `𝗌_{j+1}` in `W_j^{∼9} \ W_j^{∼6}`, `R_{j+1} ≥ 8`
and `M_c ≤ M₂`, the ends of these bonds are points of `𝖸_X ∩ Ω_j` at the weighted distance
`M₂ R_{j+1}` from the bonds of the layers of the sequence of `𝖸_X` with an end within
`20 M_c a_{j+1}` of its complement (`DomainSeq.IsDeep`). -/
theorem isDeep_stageBoundarySeq_of_mem_deviationBonds {G : GaugeGroup N} (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) (hM₂ : 𝔫.cubeTest.eMc ≤ C.eM₂) (hj : P.oldOrder n ≤ j) (hjn : j < n)
    (hR : 8 ≤ C.R (j + 1)) {c : (C.s (j + 1) (hjn.trans_le ℓ.ord_le)).Idx}
    (hc : c ∈ (C.s (j + 1) (hjn.trans_le ℓ.ord_le)).inner (ℓ.oldNbhd X j 9 \ ℓ.oldNbhd X j 6))
    {b : Fin 4 × Site (C.cellNum j)} (hb : b ∈ deviationBonds j (hjn.trans_le ℓ.ord_le) c)
    {z : Site (C.cellNum j)} (hz : z ∈ bondEnds b) :
    (ℓ.stageBoundarySeq X 𝔫 j hjn).IsDeep (ℓ.stageBoundaryRegion X j)
      (20 * C.L ^ 𝔫.cubeTest.eMc * C.L ^ (j + 1)) j ((C.M₂ * C.R (j + 1) : ℕ) : ℝ)
      ((C.cells j (hjn.trans_le ℓ.ord_le).le).centre z) := by
  have hdist := distGE_compl_stageBoundaryRegion_of_mem_deviationBonds hL hM₂ hjn hR hc hb hz
  have hpos := pow_pos C.L_pos (j + 1)
  have hmem : (C.cells j (hjn.trans_le ℓ.ord_le).le).centre z ∈ ℓ.stageBoundaryRegion X j := by
    by_contra hzY
    exact disjoint_left.1 (hdist.disjoint (by omega)) (mem_compl.2 hzY) (mem_singleton_self _)
  exact DomainSeq.IsDeep.of_distGE (DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self _)) hmem
    ((mem_stageBoundarySeq_Ω 𝔫 (hj := hjn) (Nat.le_succ _)).2
      ⟨hX.stageBoundaryRegion_subset_Ω hj hjn hmem,
      𝔫.mem_minimalDomain_of_distGE (l := j + 1) (Nat.le_succ _)
        (hjn.trans_le ℓ.ord_le) (hdist.mono (by omega) Subset.rfl Subset.rfl)⟩) hdist

end Geometry

/-! ### The average of `U_{𝖸_X}` -/

variable [CompactSpace G.carrier] {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} {m : ℕ} {α ν : ℝ} {hm : P.oldOrder n + m < n} {W : Data G C.toScales}
  [NeZero N] {r : ℝ} {L eMc : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {Kd : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants}
  {cA Cs cs : ℝ}

/-- **`U_{𝖸_X}` is critical for its data and in the axial gauge** (Core,
`prop:preparatory-tests`(v), `thm:minimiser`(ii)), where these are regular with the constant
`a^v_1`. -/
theorem isCritical_localisedMinimiser_stageBoundary (hS : 𝔫.MinimiserSetting K hr hG eMc) {j : ℕ}
    (hj : j < n) (hreg : IsRegularData 𝔫.cubeTest.hr (ℓ.stageBoundarySeq X 𝔫 j hj)
      (ℓ.stageBoundaryRegion X j) (ℓ.stageBoundaryData 𝔫 j hj W) 𝔫.cubeTest.a₁v) :
    IsCritical 𝔫.cubeTest.hr (ℓ.stageBoundarySeq X 𝔫 j hj) (ℓ.stageBoundaryRegion X j)
        𝔫.cubeTest.hG 𝔫.cubeTest.a₀v (ℓ.stageBoundaryData 𝔫 j hj W)
        (ℓ.toDomainSeq.localisedMinimiser 𝔫.toBoundaryNumbers (ℓ.stageBoundaryRegion X j) j
          (hj.trans_le ℓ.ord_le) (W (j + 1)) (W j)) ∧
      (ℓ.stageBoundarySeq X 𝔫 j hj).IsAxialGaugeOn (ℓ.stageBoundaryRegion X j) 𝔫.𝔱
        𝔫.cubeTest.hr (ℓ.stageBoundaryData 𝔫 j hj W)
        (ℓ.toDomainSeq.localisedMinimiser 𝔫.toBoundaryNumbers (ℓ.stageBoundaryRegion X j) j
          (hj.trans_le ℓ.ord_le) (W (j + 1)) (W j)) := by
  have H := hS.minimiserHyp_stageBoundarySeq ℓ X hj
  rw [H.toMinimiserUniquenessHyp.localisedMinimiser_eq_axialMinimiser]
  exact ⟨H.minimalOrbit.isCritical_of_isMinimal H.a₁v_nonneg le_rfl hreg
    (H.isMinimal_axialMinimiser 𝔫.𝔱 hreg), H.isAxialGaugeOn_axialMinimiser 𝔫.𝔱 hreg⟩

/-- **`Û` and `U_{𝖸_X}` are a pair of `lem:two-minimisers`(ii)** on `𝖸_X` (Core, the proof of
`prop:preparatory-tests`(v)), for the averages of `Û` and the data of `U_{𝖸_X}`: these are `e^{iB}`
times the averages, where `‖B‖ ≤ 2 ν` off the set `S₂` of the bonds with an end within
`20 M_c a_{j+1}` of the complement of `𝖸_X` (`DomainSeq.collarBonds`), and `‖B‖ ≤ 2 (C_s α + ν)`
on `S₂`. -/
theorem StageNewBackground.exists_isTwoMinimisersSetting_stageBoundary
    (hU : hX.StageNewBackground hL 𝔫 α ν m hm W) (hS : 𝔫.MinimiserSetting K hr hG eMc)
    (h𝔱 : 𝔫.UsesMeanTransports) (hs : IsAxialStraightConstants hr hG Cs cs)
    (hsm : K.IsCubeComparisonSmall Kd eMc Q Cs cs α ν)
    (hreg : IsRegularData 𝔫.cubeTest.hr (ℓ.stageBoundarySeq X 𝔫 (P.oldOrder n + m) hm)
      (ℓ.stageBoundaryRegion X (P.oldOrder n + m))
      (ℓ.stageBoundaryData 𝔫 (P.oldOrder n + m) hm W) 𝔫.cubeTest.a₁v) :
    ∃ B, K.IsTwoMinimisersSetting hr hG eMc Kd (hS.stageBoundarySupport ℓ X hm)
      (Data.averages hr (hX.stageNewField hL 𝔫 m hm W))
      (ℓ.stageBoundaryData 𝔫 (P.oldOrder n + m) hm W)
      (SupportField.restrict _ (hX.stageNewField hL 𝔫 m hm W))
      (ℓ.toDomainSeq.localisedMinimiser 𝔫.toBoundaryNumbers
        (ℓ.stageBoundaryRegion X (P.oldOrder n + m)) (P.oldOrder n + m) (hm.trans_le ℓ.ord_le)
        (W (P.oldOrder n + m + 1)) (W (P.oldOrder n + m))) B
      (fun i ↦ {c | ∃ hi, c ∈ (ℓ.stageBoundarySeq X 𝔫 (P.oldOrder n + m) hm).collarBonds
        (ℓ.stageBoundaryRegion X (P.oldOrder n + m))
        (20 * C.L ^ 𝔫.cubeTest.eMc * C.L ^ (P.oldOrder n + m + 1)) i hi})
      (2 * ν) (2 * (Cs * α + ν)) := by
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  have hα₀ := hsm.α_nonneg
  have hν := hsm.ν_nonneg
  have hCs := zero_le_one.trans hs.one_le
  have hsα : 0 ≤ Cs * α := mul_nonneg hCs hα₀
  have hδ : 0 ≤ Cs * α + ν := by linarith
  have hπ := Real.pi_le_four
  obtain ⟨hcrit, -⟩ := isCritical_localisedMinimiser_stageBoundary hS hm hreg
  have hcritÛ := hU.isCritical_restrict_stageBoundaryRegion hS
  rw [hS.a₀v_eq] at hcrit hcritÛ
  obtain ⟨B, hEq, hB, hB', hB₀⟩ := (hU.deviationOnLayersLe_stageBoundaryData hS h𝔱 hs hα₀ hsm.le_cs
    hν).exists_eqOnLayers_expMul_bondDeviation hr hG hδ (by linarith [hsm.le_r])
  exact ⟨B,
    { fits := hS.fits hS.eMc_eq.ge (by norm_num) _
      eMc_le := hS.eMc_eq.ge
      twentySeven_le := le_rfl
      isCritical_left := hcritÛ
      isCritical_right := hcrit
      isRegularData := (hU.isRegularData_averages_stageBoundaryRegion hS hα₀
        hsm.le_regAvgSmallConst).mono hsm.le_εStar
      b₁_nonneg := by positivity
      b₂_nonneg := by positivity
      eqOnLayers := hEq
      norm_le_of_notMem := fun i hi c hc hcS ↦ by
        by_cases hcY : (C.cells i hi).centre c.2 ∈ ℓ.stageBoundaryRegion X (P.oldOrder n + m) ∧
            (C.cells i hi).centre (c.2 + unit _ c.1) ∈ ℓ.stageBoundaryRegion X (P.oldOrder n + m)
        · have h := hU.bondDeviation_stageBoundaryData_le_of_mem_layerBonds hcY.1 hcY.2
            (hX.mem_layerBonds_stageLocalSeq_of_notMem_collarBonds hL 𝔫 hm hc hcY.1 hcY.2
              fun h ↦ hcS ⟨hi, h⟩)
          have h := (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
            (ENNReal.toReal_ofReal hν)
          refine (hB' i c).trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans ?_)
          nlinarith
        · rw [hB₀ i hi c hcY, map_zero, norm_zero]
          positivity
      norm_le_of_mem := fun i hi c _ _ ↦ (hB i c).trans (by nlinarith) }⟩

/-- **The average `M^j(U_{𝖸_X})` against `V^{(j)}_X = M^j(Û)`** (Core, the proof of
`prop:preparatory-tests`(v), "the bonds which meet `Ω_{j+1}`"): for a cube `□` of `𝗌_{j+1}` in
`W_j^{∼9} \ W_j^{∼6}` and `R_{j+1} ≥ 8`, at the bonds `b` of `(□^{∼2})^*`

`‖M^j(U_{𝖸_X})(b) V^{(j)}_X(b)⁻¹ - 1‖ ≤ 4 K₃ C_c (ν + e^{-½ δ₂ M₂ R_{j+1}} (C_s α + ν))`,

by `lem:two-averages` on `𝖸_X`, as `b` is far from the complement of `𝖸_X`. -/
theorem StageNewBackground.bondDeviation_localisedField_le
    (hU : hX.StageNewBackground hL 𝔫 α ν m hm W) (hS : 𝔫.MinimiserSetting K hr hG eMc)
    (h𝔱 : 𝔫.UsesMeanTransports) (h : K.TwoAveragesComparison hr hG eMc Kd Q cA)
    (hs : IsAxialStraightConstants hr hG Cs cs) (hsm : K.IsCubeComparisonSmall Kd eMc Q Cs cs α ν)
    (hsm' : K.IsTwoAveragesSmall Q cA α (2 * ν) (2 * (Cs * α + ν)))
    (hR : 8 ≤ C.R (P.oldOrder n + m + 1))
    (hreg : IsRegularData 𝔫.cubeTest.hr (ℓ.stageBoundarySeq X 𝔫 (P.oldOrder n + m) hm)
      (ℓ.stageBoundaryRegion X (P.oldOrder n + m))
      (ℓ.stageBoundaryData 𝔫 (P.oldOrder n + m) hm W) 𝔫.cubeTest.a₁v)
    {c : (C.s (P.oldOrder n + m + 1) (hm.trans_le ℓ.ord_le)).Idx}
    (hc : c ∈ (C.s (P.oldOrder n + m + 1) (hm.trans_le ℓ.ord_le)).inner
      (ℓ.oldNbhd X (P.oldOrder n + m) 9 \ ℓ.oldNbhd X (P.oldOrder n + m) 6))
    {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))}
    (hb : b ∈ deviationBonds (P.oldOrder n + m) (hm.trans_le ℓ.ord_le) c) :
    bondDeviation (ℓ.toDomainSeq.localisedField 𝔫.toBoundaryNumbers
        (ℓ.stageBoundaryRegion X (P.oldOrder n + m)) (P.oldOrder n + m) (hm.trans_le ℓ.ord_le)
        (W (P.oldOrder n + m + 1)) (W (P.oldOrder n + m))) (hX.stageReferenceField hL 𝔫 m hm W) b ≤
      ENNReal.ofReal (4 * Q.K₃ * Q.Cc * (ν +
        Real.exp (-(Q.δ₂ / 2 * (C.M₂ * C.R (P.oldOrder n + m + 1)))) * (Cs * α + ν))) := by
  obtain ⟨B, hset⟩ := hU.exists_isTwoMinimisersSetting_stageBoundary hS h𝔱 hs hsm hreg
  have hk := hm.trans_le ℓ.ord_le
  have hj := Nat.le_add_right (P.oldOrder n) m
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  have ht : 𝔫.𝔱 = TransportRule.mean C.toScales hr hG := h𝔱
  have hax := (isCritical_localisedMinimiser_stageBoundary hS hm hreg).2
  have haxÛ := hU.isAxialGaugeOn_stageBoundaryRegion hS
    (Data.averages 𝔫.cubeTest.hr (hX.stageNewField hL 𝔫 m hm W))
  rw [ht] at hax haxÛ
  have hM₂ := hS.eMc_eq.le.trans hS.eMc_le_eM₂
  have hdeep {z : Site (C.cellNum (P.oldOrder n + m))} (hz : z ∈ bondEnds b) :=
    hX.isDeep_stageBoundarySeq_of_mem_deviationBonds hL 𝔫 hM₂ hj hm hR hc hb hz
  have hcells : C.bondCells hk.le b ⊆ cubeSupport C _ hk c 4 :=
    C.bondCells_subset hk.le ((isUnion_cubeSupport C _ hk c 4).of_dvd
      (Scales.cells_side_dvd_cells hk.le hk (Nat.le_succ _)))
      (Scales.mem_bondsWithin.1 (deviationBonds_subset_bondsWithin c hb)).1
      (Scales.mem_bondsWithin.1 (deviationBonds_subset_bondsWithin c hb)).2
  have hcube := cubeSupport_subset_oldNbhd_sdiff hm hc (l := 4) (by nlinarith)
  have key := h _ hset haxÛ hax _ hk.le b α (C.M₂ * C.R (P.oldOrder n + m + 1) : ℕ) hsm'
    (hcells.trans (hcube.trans (oldNbhd_sdiff_subset_stageBoundaryRegion hm)))
    (fun p hp ↦ ?_) (fun z hz ↦ (hdeep hz).le_sc) fun z hz i hi c' hc' ⟨_, hc'S⟩ y hy ↦
      (hdeep hz).collarDistGE i hi c' hc'S y hy
  · rw [Data.background_averages, SupportField.extend_restrict] at key
    refine key.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    push_cast
    ring
  · obtain ⟨x, μ, ρ⟩ := p
    rw [Data.background_averages, SupportField.extend_restrict]
    exact (hU.plaqDev_le _ hk x μ ρ (((mem_plaquettesIn.1 hp).2.trans hcells).trans (subset_inter
      ((hcube.trans (oldNbhd_sdiff_subset_stageBoundaryRegion hm)).trans
        (hX.stageBoundaryRegion_subset_componentSupport hj hm))
      (hX.cubeSupport_subset_stageLocalSeq_Ω hL 𝔫 hM₂ hm hR hc)))).trans
        (mul_le_mul_of_nonneg_left (C.toScales.antitone_spacing_div_sq (Nat.le_succ _))
          hsm.α_nonneg)

/-- **`prop:preparatory-tests`(v), `eq:preparatory-deviation`** (Core): let `Û = U^{(m+1)}_{n,X}`
have the properties `StageNewBackground` with bounds `α` and `ν` which are small as in
`lem:cube-comparison` and `lem:two-averages`, let the data of `U_{𝖸_X}` be regular with the constant
`a^v_1`, let the test `χ^{(j)}_cpl` of the outer variable not vanish, `j = h + m`, `R_{j+1} ≥ 8`,
and let

`(1 + 8 K₃ C_c) ν ≤ ½ ϑ_j`, `32 K₃ C_c C_s α e^{-½ δ₂ M₂ R_{j+1}} ≤ ϑ_{j+1}`, `ϑ_{j+1} ≤ 2 ϑ_j`.

Then `‖𝖵_j(b) V^{(j)}_□(b)⁻¹ - 1‖ ≤ 2 ϑ_j` for every cube `□` of `𝗌_{j+1}` in
`W_j^{∼9} \ W_j^{∼6}` and every bond `b` of `(□^{∼2})^*`.  The conditions on the numbers are
`eq:preparatory-conditions` for `ν` a multiple of `δ'_j` and `α` one of `a_⋆`. -/
theorem StageNewBackground.cubeDeviation_stageStepField_le
    (hU : hX.StageNewBackground hL 𝔫 α ν m hm W) (hS : 𝔫.MinimiserSetting K hr hG eMc)
    (h𝔱 : 𝔫.UsesMeanTransports) (h : K.TwoMinimisersComparison hr hG eMc Kd Q)
    (h' : K.TwoAveragesComparison hr hG eMc Kd Q cA) (hs : IsAxialStraightConstants hr hG Cs cs)
    (hsm : K.IsCubeComparisonSmall Kd eMc Q Cs cs α ν)
    (hsm' : K.IsTwoAveragesSmall Q cA α (2 * ν) (2 * (Cs * α + ν)))
    (hR : 8 ≤ C.R (P.oldOrder n + m + 1))
    (hreg : IsRegularData 𝔫.cubeTest.hr (ℓ.stageBoundarySeq X 𝔫 (P.oldOrder n + m) hm)
      (ℓ.stageBoundaryRegion X (P.oldOrder n + m))
      (ℓ.stageBoundaryData 𝔫 (P.oldOrder n + m) hm W) 𝔫.cubeTest.a₁v)
    (hνϑ : ENNReal.ofReal (2 * ((1 + 8 * Q.K₃ * Q.Cc) * ν)) ≤ 𝔫.ϑ (P.oldOrder n + m))
    (hαϑ : ENNReal.ofReal (32 * Q.K₃ * Q.Cc * (Cs * α) *
      Real.exp (-(Q.δ₂ / 2 * (C.M₂ * C.R (P.oldOrder n + m + 1))))) ≤ 𝔫.ϑ (P.oldOrder n + m + 1))
    (hϑ : 𝔫.ϑ (P.oldOrder n + m + 1) ≤ 2 * 𝔫.ϑ (P.oldOrder n + m))
    (hg : 0 ≤ 𝔫.g (P.oldOrder n + m))
    {A : Fin 4 × Site (C.cellNum (P.oldOrder n + m)) → LieSpace 𝔫.cubeTest.hG}
    (hA : ℓ.stageOuterTest X 𝔫 (P.oldOrder n + m) hm (fun μ y ↦ LieSpace.val (A (μ, y))) ≠ 0)
    {c : (C.s (P.oldOrder n + m + 1) (hm.trans_le ℓ.ord_le)).Idx}
    (hc : c ∈ (C.s (P.oldOrder n + m + 1) (hm.trans_le ℓ.ord_le)).inner
      (ℓ.oldNbhd X (P.oldOrder n + m) 9 \ ℓ.oldNbhd X (P.oldOrder n + m) 6)) :
    cubeDeviation (P.oldOrder n + m) (hm.trans_le ℓ.ord_le) c
        (ℓ.stageStepField X 𝔫 (P.oldOrder n + m) hm A W)
        (𝔫.cubeTest.cubeReferenceField 𝔫.𝔱 (P.oldOrder n + m) (hm.trans_le ℓ.ord_le) c
          (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W
            (P.oldOrder n + m + 1))) ≤ 2 * 𝔫.ϑ (P.oldOrder n + m) := by
  have hα₀ := hsm.α_nonneg
  have hν := hsm.ν_nonneg
  have hsα : 0 ≤ Cs * α := mul_nonneg (zero_le_one.trans hs.one_le) hα₀
  have hKC : 0 ≤ Q.K₃ * Q.Cc := mul_nonneg Q.K₃_nonneg Q.Cc_nonneg
  have hsm₀ := hsm.mono_right le_rfl hν
  have hαA : 4 * Q.Cc * (Cs * α) < cA := by
    have := hsm'.mul_add_lt
    have := mul_nonneg Q.Cc_nonneg hν
    linarith
  have he : 0 ≤ Real.exp (-(Q.δ₂ / 2 * (C.M₂ * C.R (P.oldOrder n + m + 1)))) := (Real.exp_pos _).le
  have he₁ : Real.exp (-(Q.δ₂ / 2 * (C.M₂ * C.R (P.oldOrder n + m + 1)))) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (half_pos Q.δ₂_pos).le (by positivity)))
  rw [cubeDeviation, bondsDeviation_le_iff]
  intro b hb
  by_cases hbΩ : b ∈ C.bondsMeeting (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le
      (ℓ.Ω (P.oldOrder n + m + 1))
  swap
  · refine hU.bondDeviation_stageStepField_le_of_notMem hS h𝔱 h h' hs hsm₀ hsm'.α_le hαA hR
      ((ENNReal.ofReal_le_ofReal ?_).trans hνϑ) ((ENNReal.ofReal_le_ofReal ?_).trans hαϑ) hϑ A hc hb
      hbΩ
    · nlinarith [mul_nonneg hKC hν]
    · nlinarith [mul_nonneg (mul_nonneg hKC hsα) he]
  set e := Real.exp (-(Q.δ₂ / 2 * (C.M₂ * C.R (P.oldOrder n + m + 1))))
  -- the three deviations
  have h₁ := bondDeviation_fluctuatedField_le (𝔫.g (P.oldOrder n + m)) A
    (ℓ.toDomainSeq.localisedField 𝔫.toBoundaryNumbers (ℓ.stageBoundaryRegion X (P.oldOrder n + m))
      (P.oldOrder n + m) (hm.trans_le ℓ.ord_le) (W (P.oldOrder n + m + 1)) (W (P.oldOrder n + m))) b
  rw [abs_of_nonneg hg] at h₁
  have h₁ := h₁.trans (hX.ofReal_mul_norm_lt_of_stageOuterTest_ne_zero hL (Nat.le_add_right _ _) hm
    hA hc hb hbΩ).le
  have h₂ := hU.bondDeviation_localisedField_le hS h𝔱 h' hs hsm hsm' hR hreg hc hb
  have h₃ := hU.bondDeviation_cubeReferenceField_le hS h𝔱 h h' hs hsm₀ hsm'.α_le hαA hR hc hb
  rw [bondDeviation_comm] at h₃
  rw [bondDeviation_congr (ite_eq_left hbΩ) rfl, two_mul]
  refine (bondDeviation_le_add _ _ _ b).trans (add_le_add h₁
    ((bondDeviation_le_add _ (hX.stageReferenceField hL 𝔫 m hm W) _ b).trans
      ((add_le_add h₂ h₃).trans ?_)))
  -- their sum, twice, is at most `2 ϑ_j`
  have hKCν : 0 ≤ Q.K₃ * Q.Cc * ν := mul_nonneg hKC hν
  have hKCα : 0 ≤ Q.K₃ * Q.Cc * (Cs * α) * e := mul_nonneg (mul_nonneg hKC hsα) he
  have h₄ : ENNReal.ofReal (16 * (Q.K₃ * Q.Cc * (Cs * α) * e)) ≤ 𝔫.ϑ (P.oldOrder n + m) := by
    refine (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1
      (le_trans (le_of_eq ?_) (hαϑ.trans hϑ))
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  refine (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 ?_
  rw [← ENNReal.ofReal_add (mul_nonneg (by linarith) (by positivity)) (by nlinarith),
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat 2]
  refine le_trans ?_ ((add_le_add hνϑ h₄).trans_eq (two_mul _).symm)
  rw [← ENNReal.ofReal_add (by nlinarith) (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [mul_le_mul_of_nonneg_left he₁ hKCν]

end IsSmallOld

end Label

end CoreLean.WilsonLoop
