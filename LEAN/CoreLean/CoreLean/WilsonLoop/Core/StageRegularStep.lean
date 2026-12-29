module

public import CoreLean.WilsonLoop.Core.LabelDataRegular
public import CoreLean.WilsonLoop.Core.LabelDataStep
public import CoreLean.WilsonLoop.Core.StageCubeTests
public import CoreLean.WilsonLoop.Core.StageCoercive
public import CoreLean.WilsonLoop.Core.StageLayer
public import CoreLean.WilsonLoop.Core.BondComparison
public import CoreLean.WilsonLoop.Core.AveragePlaquettes
public import CoreLean.WilsonLoop.Core.BoxTestSmall
public import CoreLean.WilsonLoop.Core.PreparatoryNumbers

/-!
# The regularity of the data from one stage to the next

The data of the stage `m + 1` are averages of the configuration `U^{(m)}` of the stage `m` on all the layers of its sequence. Its plaquettes are therefore plaquettes of the data of the stage `m`, or plaquettes of the average of the order
`j + 1`, `j = h + m`, of `U^{(m)}` with a corner in `D_j` and none in `Ω_{j+1}`. The latter are small where the cascade function of the stage `m` does not vanish (the text before `lem:stage-coercive` of the Core).

* `DomainSeq.IsGrowthAt.isRegularData`: the regularity for a sequence which grows at one index.
* `Label.IsSmallOld.isRegularData_stageLocalData_stageNext`: the regularity of the data of the stage `m + 1`.
* `MinimiserConstants.exists_isRegularData_stageData`: the regularity with `4L²δ̄_n` for all the stages which are reached.
-/

@[expose] public section

open Finset
open scoped Topology ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid

variable {N : ℕ} {G : GaugeGroup N}

/-- **The data of a sequence which grows at the index `j + 1`** (Core, the text before `lem:stage-coercive`): let the data `V` of the sequence `D` and `V'` of the grown sequence `D'` be the averages of one field `U` on their layers in `W`, let `V` be regular
with `ε`, and let the plaquettes of `M^{j+1}(U)` with a corner in `Ω'_{j+1}` and none in `Ω_{j+1}` be at most `ε`. Then `V'` is regular with `ε`. -/
theorem DomainSeq.IsGrowthAt.isRegularData [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'} {j : ℕ} (h : D.IsGrowthAt D' j)
    (hRM : 2 * S.L ≤ R * S.L ^ e) (hRM' : 2 * S.L ≤ R' * S.L ^ e') {W : Finset (Site S.size)} (hW : D.ContainsPlaquetteBlocks W) (hW' : D'.ContainsPlaquetteBlocks W) {V V' : Data G S} {U : GField G S.size}
    (hV : V.EqOnLayers D W (Data.averages hr U)) (hV' : V'.EqOnLayers D' W (Data.averages hr U)) {ε : ℝ} (hreg : IsRegularData hr D W V ε)
    (hnew : ∀ hj : j + 1 ≤ S.k, ∀ p ∈ D'.layerPlaquettes (j + 1) hj, plaqCornerSites (j + 1) hj p ⊆ W → (∀ x ∈ plaqCornerSites (j + 1) hj p, x ∉ D.Ω (j + 1)) → (plaqDev (fieldAverage S hr (j + 1) hj U) p : ℝ) ≤ ε) :
    IsRegularData hr D' W V' ε := by
  rw [hV'.isRegularData_iff_of_containsPlaquetteBlocks hRM' hW']
  rw [hV.isRegularData_iff_of_containsPlaquetteBlocks hRM hW] at hreg
  intro i hi p hp hpW
  obtain ⟨hlt, ⟨x, hx, hxΩ⟩, hno⟩ := (DomainSeq.mem_layerPlaquettes _).1 hp
  rw [dataPlaqField_averages]
  have hsub : D.Ω (i + 1) ⊆ D'.Ω (i + 1) := by
    rcases eq_or_ne i j with rfl | hij
    · exact h.Ω_subset
    · exact (h.Ω_eq_of_ne _ (by omega)).ge
  by_cases hD : ∃ x ∈ plaqCornerSites i hi p, x ∈ D.Ω i
  · have h1 := hreg i hi p ((DomainSeq.mem_layerPlaquettes _).2 ⟨hlt, hD, fun y hy hyΩ => hno y hy (hsub hyΩ)⟩) hpW
    rwa [dataPlaqField_averages] at h1
  · push Not at hD
    obtain rfl : i = j + 1 := by
      by_contra hij
      exact hD x hx (h.Ω_eq_of_ne i hij ▸ hxΩ)
    exact hnew hi p hp hpW hD

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-- **The points within `2 a_{j+1}` of `D_j` do not lie in `Z''_j`**, for `j = h` not in `W_h^{∼1}` (Core, `lem:reduced-regions`(i)). -/
theorem notMem_cascadeInner_of_dinf_le_succ {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) {j : ℕ} (hj : P.oldOrder n ≤ j) (hjn : j < n) {x w : Site C.size}
    (hw : w ∈ ℓ.stageDomain P.toOperationParams X j) (hxw : dinf x w ≤ 2 * C.L ^ (j + 1)) : x ∉ ℓ.cascadeInner P X j := fun hx ↦ by
  obtain ⟨hwX, hwΩ⟩ := mem_inter.1 hw
  have hwΩ := (mem_sdiff.1 hwΩ).1
  rcases hj.eq_or_lt with rfl | hj
  · rw [cascadeInner_oldOrder] at hx
    have h := hX.two_mul_pow_lt_dinf_of_notMem_reducedRegion hL (Nat.lt_succ_self _) hjn hx ((mem_reducedΩ_iff_of_mem_unionSites (Nat.lt_succ_self _) hwX).1 hwΩ)
    exact absurd hxw (not_le.2 h)
  · rw [cascadeInner_of_oldOrder_lt hj] at hx
    have hxX := hX.reducedRegion_subset_unionSites j hx
    refine (hX.distGE_reducedΩ hL (by omega) (hjn.trans_le ℓ.ord_le)).notMem_of_dinf_le hwΩ
      (fun h ↦ mem_compl.1 h (hX.reducedΩ_succ_subset _ hwΩ)) (hxw.trans ?_)
      (mem_compl.2 fun h ↦ (mem_reducedΩ_iff_of_mem_unionSites hj hxX).1 h hx)
    have hM : C.L ≤ C.L ^ C.eM := Nat.le_self_pow (by have := C.eM₂_add_two_le; omega) _
    calc 2 * C.L ^ (j + 1) = 2 * C.L * C.L ^ j := by ring
      _ ≤ 27 * C.L ^ C.eM * C.L ^ j := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := Nat.le_succ _

variable [NeZero N] [CompactSpace G.carrier]

omit [NeZero N] in
/-- **A field with the data of a stage has the data of the next stage** (Core, the proof of `lem:stage-action`, "The averages"), on a set `Y` which contains the blocks of the bonds of the layers. -/
theorem fieldsWithData_subset_stageNext {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) {m : ℕ} (hm : P.oldOrder n + m < n) (W : Data G C.toScales)
    {Y : Finset (Site C.size)} (hY : (hX.stageLocalSeq hL 𝔫 m).ContainsLayerBlocks Y) (hY' : (hX.stageLocalSeq hL 𝔫 (m + 1)).ContainsLayerBlocks Y) :
    fieldsWithData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) Y (hX.stageLocalData hL 𝔫 m W) ⊆
      fieldsWithData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 (m + 1)) Y (hX.stageLocalData hL 𝔫 (m + 1) (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W)) :=
  (hX.isGrowthAt_stageLocalSeqOn hL 𝔫 _ m).fieldsWithData_subset 𝔫.two_mul_L_le_mul_pow_eMc (hm.trans_le ℓ.ord_le) hY hY'
    (fun i hi b hb hb' _ _ => hX.stageLocalData_stageNext_apply hL 𝔫 hm W hi hb fun hij h ↦ by
      subst hij
      rw [DomainSeq.layerBonds_eq_sdiff, mem_sdiff] at hb'
      exact absurd (Scales.bondsMeeting_mono ((hX.stageLocalSeq_succ_Ω_sdiff hL 𝔫 hm).symm.subset.trans sdiff_subset) h) hb'.2)
    (fun b hb hb' _ _ => (hX.stepAverage_stageLocalData_stageNext hL 𝔫 _ hm W (hX.mem_stageCoarseBonds_of_mem_layerBonds hL 𝔫 hm subset_rfl hb hb')).symm)

/-- **The regularity of the data of the next stage** (Core, the text before `lem:stage-coercive`): let the data of the stage `m` be regular with `ε`, and let the plaquettes of `U^{(m)}` at the points with a number of the scale `j = h + m` in the cascade be at
most `t (a₀/a_j)²`, with `2L²t ≤ ε`. Then the data of the stage `m + 1` are regular with `ε`. -/
theorem isRegularData_stageLocalData_stageNext {L : ℕ} {𝔫 : StageNumbers C G} {r : ℝ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} (hS : 𝔫.MinimiserSetting K hr hG eMc) {P : ROperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) {m : ℕ} (hm : P.oldOrder n + m < n) {W : Data G C.toScales} {ε t : ℝ} (hε : 0 ≤ ε) (hεa : ε ≤ K.a₁v) (ht : 0 ≤ t)
    (htc : (C.L : ℝ) ^ 2 * t ≤ regAvgSmallConst G 𝔫.cubeTest.r C.L) (htε : 2 * ((C.L : ℝ) ^ 2 * t) ≤ ε)
    (hreg : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) (ℓ.componentSupport X) (hX.stageLocalData hL 𝔫 m W) ε)
    (hpl : ∀ x (μ ν : Fin 4), plaqCorners x μ ν ⊆ ℓ.cascadeLayer P X (P.oldOrder n + m) → (plaqDev ((hX.stageMinimiser hL 𝔫 m W).extend 1) (x, μ, ν) : ℝ) ≤ t * (C.spacing 0 / C.spacing (P.oldOrder n + m)) ^ 2) :
    IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 (m + 1)) (ℓ.componentSupport X)
      (hX.stageLocalData hL 𝔫 (m + 1) (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W)) ε := by
  have hj := hm.trans_le ℓ.ord_le
  have hgr : (hX.stageLocalSeq hL 𝔫 m).IsGrowthAt (hX.stageLocalSeq hL 𝔫 (m + 1)) (P.oldOrder n + m) := hX.isGrowthAt_stageLocalSeqOn hL 𝔫 _ m
  have hU : hX.stageMinimiser hL 𝔫 m W ∈ fieldsWithData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) (ℓ.componentSupport X) (hX.stageLocalData hL 𝔫 m W) :=
    (localMinimiser_mem_regularFields_inter_fieldsWithData hS hX hL hε hεa hreg).2
  -- `U^{(m)}` has the data of the stage `m + 1`
  have hU' : hX.stageMinimiser hL 𝔫 m W ∈ fieldsWithData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 (m + 1)) (ℓ.componentSupport X)
      (hX.stageLocalData hL 𝔫 (m + 1) (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W)) :=
    hX.fieldsWithData_subset_stageNext hL 𝔫 hm W (hX.containsLayerBlocks_componentSupport hL 𝔫 m) (hX.containsLayerBlocks_componentSupport hL 𝔫 (m + 1)) hU
  have hav : ∀ {m' : ℕ} {V : Data G C.toScales}, hX.stageMinimiser hL 𝔫 m W ∈ fieldsWithData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m') (ℓ.componentSupport X) V →
      V.EqOnLayers (hX.stageLocalSeq hL 𝔫 m') (ℓ.componentSupport X) (Data.averages 𝔫.cubeTest.hr ((hX.stageMinimiser hL 𝔫 m W).extend 1)) := fun {m' V} h =>
    Data.EqOnLayers.trans ⟨fun i hi b hb hc₁ hc₂ ↦ by
      rw [Data.averages_apply_of_le _ _ hi]
      exact (h i hi b hb hc₁ hc₂).symm⟩ ((hX.containsLayerBlocks_componentSupport hL 𝔫 m').averages_extend_eqOnLayers _ subset_rfl _ V.background 1)
  refine hgr.isRegularData 𝔫.two_mul_L_le_mul_pow_eMc 𝔫.two_mul_L_le_mul_pow_eMc (hX.containsPlaquetteBlocks_componentSupport hL 𝔫 m) (hX.containsPlaquetteBlocks_componentSupport hL 𝔫 (m + 1)) (hav hU) (hav hU') hreg
    fun hj' p hp hpW hno => ?_
  obtain ⟨hlt, ⟨w, hw, hwΩ⟩, -⟩ := (DomainSeq.mem_layerPlaquettes _).1 hp
  -- the corner in the new domain lies in `D_j`
  have hwD : w ∈ ℓ.stageDomain P.toOperationParams X (P.oldOrder n + m) := by
    rw [← hX.stageLocalSeq_succ_Ω_sdiff hL 𝔫 hm]
    exact mem_sdiff.2 ⟨hwΩ, hno w hw⟩
  have hcell : C.plaqCells hj' p ⊆ ℓ.cascadeLayer P X (P.oldOrder n + m) := fun x hx => by
    have hd : dinf x w ≤ 2 * C.L ^ (P.oldOrder n + m + 1) := Scales.dinf_le_two_mul_of_mem_plaqCells hlt.ne hx (C.plaqCornerSites_subset_plaqCells _ p hw)
    have hxΩ : x ∉ ℓ.Ω (P.oldOrder n + m + 1) := fun hxΩ => by
      have hc := Scales.centre_cubeOf_mem_plaqCornerSites hx
      refine hno _ hc ?_
      simp only [stageLocalSeq, DomainSeq.localisedSeq_Ω, stageSeq_Ω, minimalΩ_of_le hm]
      rw [stageΩ_of_gt (Nat.lt_succ_self _)]
      exact mem_inter.2 ⟨((ℓ.toDomainSeq.isUnion_cells hj').mem_iff_centre x).1 hxΩ, hX.mem_minimalDomain_succ_of_dinf_stageDomain_le hL 𝔫 (Nat.le_add_right _ _) hm hwD
        (Scales.dinf_le_two_mul_of_mem_plaqCells hlt.ne (C.plaqCornerSites_subset_plaqCells _ p hc) (C.plaqCornerSites_subset_plaqCells _ p hw))⟩
    refine mem_sdiff.2 ⟨mem_sdiff.2 ⟨?_, hxΩ⟩, hX.notMem_cascadeInner_of_dinf_le_succ hL (Nat.le_add_right _ _) hm hwD hd⟩
    by_contra hxX
    obtain ⟨hwX, hwΩ⟩ := mem_inter.1 hwD
    refine (mem_sdiff.1 hwΩ).2 (ℓ.toDomainSeq.Ω_anti hm (hX.mem_Ω_of_dinf_le hwX hxX ?_))
    rw [dinf_comm]
    have h₁ : C.L ^ (P.oldOrder n + m + 1) ≤ C.L ^ n := Nat.pow_le_pow_right C.L_pos hm
    have hM : C.L ≤ C.M := Nat.le_self_pow (by have := C.eM₂_add_two_le; omega) _
    have h₂ : 3 ≤ C.M * C.R n := (by omega : 3 ≤ C.M).trans (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _))
    have h₃ := Nat.mul_le_mul_right (C.L ^ n) h₂
    have h₄ := pow_pos C.L_pos n
    omega
  have hs : (C.spacing 0 / C.spacing (P.oldOrder n + m)) ^ 2 = (C.L : ℝ) ^ 2 * (C.spacing 0 / C.spacing (P.oldOrder n + m + 1)) ^ 2 := by
    have h1 : C.spacing (P.oldOrder n + m) ≠ 0 := (C.spacing_pos _).ne'
    have h2 : (C.L : ℝ) ≠ 0 := by exact_mod_cast C.L_pos.ne'
    rw [Scales.spacing_succ]
    field_simp
  refine (plaqDev_fieldAverage_le_two_mul_of_cells C.toScales 𝔫.cubeTest.hr hj' (C.isUnion_plaqCells hj' p) le_rfl (by positivity) htc (fun x μ ν hx => ?_) p (C.plaqCornerSites_subset_plaqCells _ p)).trans htε
  refine (hpl x μ ν (hx.trans hcell)).trans_eq ?_
  rw [hs]; ring

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The thresholds `T_m` at the points with a number of the scale `j = h + m < n`** (Core, `def:cascade`): they are at most `4^{N₀} ε_j (a₀/a_j)²`. -/
theorem cascadeThreshold_le_of_subset_cascadeLayer {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) {ε : ℕ → ℝ≥0∞} {m : ℕ} (hm : P.oldOrder n + m < n) {p : Site C.size × Fin 4 × Fin 4}
    (hp : plaqCorners p.1 p.2.1 p.2.2 ⊆ ℓ.cascadeLayer P X (P.oldOrder n + m)) : ℓ.cascadeThreshold P X ε m p ≤ C.cascadeNumber ε (4 ^ P.startDepth C n) (P.oldOrder n + m) := by
  refine cascadeThreshold_le fun x hx ↦ ?_
  have hβ := P.β_pos
  have hβ' := P.β_le
  obtain ⟨hxs, hxc⟩ := mem_sdiff.1 (hp hx)
  obtain ⟨hxX, hxΩ⟩ := mem_sdiff.1 hxs
  have hbase : P.baseOrder C n = n - P.startDepth C n := rfl
  have h1 : (1 : ℝ) ≤ 4 ^ P.startDepth C n := one_le_pow₀ (by norm_num)
  rcases le_or_gt (P.oldOrder n + m) (P.baseOrder C n) with hj | hj
  · exact ⟨_, hX.cascadeMarks_of_le_baseOrder hj hxX hxΩ hxc, CubeSystem.cascadeNumber_le_cascadeNumber (by linarith only [hβ, h1])⟩
  · obtain ⟨l, hl₀, hlj, hxl, hxl'⟩ := exists_mem_cascadeDomain hj.le hxX hxΩ
    refine ⟨_, hX.cascadeMarks_of_baseOrder_lt hj hl₀ hlj hxX hxl hxl' hxc, CubeSystem.cascadeNumber_le_cascadeNumber ?_⟩
    rw [ite_eq_right (by omega), one_mul, pow_mul]
    norm_num only
    exact (mul_le_of_le_one_left (by positivity) (by linarith only [hβ])).trans (pow_le_pow_right₀ (by norm_num) (by omega))

end Label.IsSmallOld

open Label.IsSmallOld in
/-- **The data of all the stages reached are regular with `4L²δ̄_n`** (Core, the text before `lem:stage-coercive`): for small couplings, if the data of the stage `0` are regular with `4L²δ̄_n` and the cascade functions `χ^{(l)}_X`, `l < k`, do not
vanish, then the data of the stages up to `k` are regular with `4L²δ̄_n`. -/
theorem MinimiserConstants.exists_isRegularData_stageData [NeZero N] [CompactSpace G.carrier] {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput) (eMc : ℕ) (hL28 : 28 ≤ L) (a : AdmissibleConstants) (M : ℕ)
    (hp₀ : 0 ≤ a.p₀) (hp₁ : 0 ≤ a.p₁) (hq₁ : 0 ≤ a.q₁) :
    ∃ γ₀ > (0 : ℝ), ∀ (S : ParameterSystem) (ĝ : ℕ → ℝ), S.IsAdmissible a ĝ → S.L = L → S.M = M → ĝ S.k ≤ γ₀ → ∀ (hL : 28 ≤ S.L) (𝔫 : StageNumbers S.toCubeSystem G), 𝔫.MinimiserSetting K hr hG eMc →
      ∀ (n : ℕ) (ℓ : Label S.toCubeSystem n) (P : ROperationParams) (X : Finset (S.pi n ℓ.ord_le).Idx) (hX : ℓ.IsSmallOld P.toOperationParams X), 𝔫.HasSystemNumbers n → P.depth = S.depth a ĝ n → P.δ' n = a.opThreshold ĝ n →
      ∀ (V : Data G S.toScales) (k : ℕ), P.oldOrder n + k ≤ n → (∀ l < k, hX.cascadeFunction hL 𝔫 l (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V l) ≠ 0) →
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 0) (ℓ.componentSupport X) (hX.stageLocalData hL 𝔫 0 V) (4 * (S.L : ℝ) ^ 2 * a.cascadeThreshold S.L ĝ n) →
      ∀ m ≤ k, IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) (ℓ.componentSupport X) (hX.stageLocalData hL 𝔫 m (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m)) (4 * (S.L : ℝ) ^ 2 * a.cascadeThreshold S.L ĝ n) := by
  obtain ⟨γ₁, hγ₁, G₁⟩ := a.exists_isCascadeRegime hp₀ (L := L) (by omega)
  obtain ⟨γ₂, hγ₂, G₂⟩ := a.exists_boxTestNumbers hp₀ hp₁ hq₁ (L := L) (by omega) M 1 one_pos (lt_min K.a₁v_pos (regAvgSmallConst_pos G hr.pos (by omega : 0 < L)))
  obtain ⟨γ₃, hγ₃, G₃, G₄⟩ := (eventually_mem_nhdsWithin.and ((a.eventually_forall_log_ref (Filter.eventually_ge_atTop 1)).and
    (a.eventually_forall_ref (Filter.eventually_mem_set.2 (Ioo_mem_nhdsGT (lt_min one_pos (Real.exp_pos (-(a.p₀ + a.cascadeExponent L))))))))).exists
  refine ⟨min γ₁ (min γ₂ γ₃), lt_min hγ₁ (lt_min hγ₂ hγ₃), ?_⟩
  rintro S ĝ hadm rfl rfl hγ hL 𝔫 h𝔫 n ℓ P X hX hnum hN hδ' V k hk hχ hreg₀ m hmk
  obtain ⟨hg₁, hg₂, hg₃⟩ := by simpa only [le_min_iff] using hγ
  have hn := ℓ.ord_le
  have hreg' := G₁ hadm rfl hg₁ n hn P.toOperationParams hN hX.isActive
  obtain ⟨Y, hY1, hYm, -, -, -, -, y₅, -⟩ := G₂ hadm rfl rfl hg₂ P n hn hX.oldOrder_lt hN hδ'
  rw [pow_one, mul_comm] at hYm
  obtain ⟨hεa, hεr⟩ := le_min_iff.1 (y₅.trans hYm)
  obtain ⟨-, hgn⟩ := G₄ hadm hg₃ n hn
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  obtain rfl := h𝔫.r_eq
  induction m with
  | zero => exact hreg₀
  | succ m ih =>
    have hm : P.oldOrder n + m < n := by omega
    have hjn : P.oldOrder n + m ≤ n := hm.le
    rw [Label.stageData_succ hm]
    have hεj := S.ε_pos (P.oldOrder n + m) (hjn.trans hn)
    -- `2L²e^{κ_s}4^{N₀}ε_j ≤ δ̄_j ≤ δ̄_n`
    have h1 := hreg'.mul_ε_le _ hjn
    have h2 := a.cascadeThreshold_le_cascadeThreshold S.L_pos (hadm.ref_pos (hjn.trans hn)) (hadm.ref_mono hjn hn) (hgn.trans_le (min_le_left _ _)) (hgn.le.trans (min_le_right _ _))
    have h3 : 0 ≤ Real.exp S.κs * 4 ^ P.startDepth S.toCubeSystem n * S.ε (P.oldOrder n + m) := by positivity
    have h4 : 2 * ((S.L : ℝ) ^ 2 * (Real.exp S.κs * 4 ^ P.startDepth S.toCubeSystem n * S.ε (P.oldOrder n + m))) ≤ a.cascadeThreshold S.L ĝ n := by
      linarith only [h1, h2]
    have h5 : 0 ≤ a.cascadeThreshold S.L ĝ n := le_trans (by positivity) h4
    have h6 : a.cascadeThreshold S.L ĝ n ≤ 4 * (S.L : ℝ) ^ 2 * a.cascadeThreshold S.L ĝ n := le_mul_of_one_le_left h5 (by linarith only [one_le_pow₀ (n := 2) hL1])
    refine hX.isRegularData_stageLocalData_stageNext h𝔫 hL hm (h5.trans h6) hεa h3 ?_ (h4.trans h6) (ih (by omega)) fun x μ ν hx => ?_
    · have h7 : 0 ≤ (S.L : ℝ) ^ 2 * (Real.exp S.κs * 4 ^ P.startDepth S.toCubeSystem n * S.ε (P.oldOrder n + m)) := by positivity
      exact (by linarith only [h4, h6, h7] : _ ≤ 4 * (S.L : ℝ) ^ 2 * a.cascadeThreshold S.L ĝ n).trans hεr
    · refine plaqDev_le_of_forall_mem_plaquettesIn (D := plaqCorners x μ ν) (by positivity) (fun p hp => ?_) subset_rfl
      have hp' := (mem_plaquettesIn.1 hp).2.trans hx
      have hint : p ∈ plaquettesIn (ℓ.componentInterior X) :=
        mem_plaquettesIn.2 ⟨(mem_plaquettesIn.1 hp).1, fun y hy => hX.unionSites_sdiff_Ω_subset_componentInterior hm (mem_sdiff.1 (hp' hy)).1⟩
      have g₁ := plaqDev_le_exp_mul_cascadeThreshold (hnum.κs_eq ▸ S.κs_pos) hjn (hχ m (by omega)) hint
      have g₂ := g₁.trans (mul_le_mul_right (hX.cascadeThreshold_le_of_subset_cascadeLayer hm hp') _)
      rw [CubeSystem.cascadeNumber, hnum.ε_eq _ hjn, hnum.κs_eq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at g₂
      refine g₂.trans_eq ?_
      ring

end CoreLean.WilsonLoop
