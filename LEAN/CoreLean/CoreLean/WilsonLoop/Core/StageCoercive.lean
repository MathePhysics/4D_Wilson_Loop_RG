module

public import CoreLean.WilsonLoop.Core.DataActionSupport
public import CoreLean.WilsonLoop.Core.GrowthCoercive
public import CoreLean.WilsonLoop.Core.LabelDataBackground
public import CoreLean.WilsonLoop.Core.MinimiserRegime
public import CoreLean.WilsonLoop.Core.StageAction
public import CoreLean.WilsonLoop.Core.StageChangeOfVariables

/-!
# The coercive bound along a stage

Core (`BALABAN_CORE.tex`), `lem:stage-coercive`: for a small and old component `X`, a stage `m` with `j = h + m < n`, and data `W = V^{(m)}` at which the data of `U^{(m)}_{n,X}` and `U^{(m+1)}_{n,X}` are regular and the transports of `V^{(m)}_j` in `D_j` are near `id`,
`A(U^{(m)}) − A(U^{(m+1)}) + 𝐆_j ≥ c_s sup_{𝖻(D_j)} ‖V^{(m)}_j V^{(j)}_X⁻¹ − id‖²`.

* `Label.IsSmallOld.isGrowthData_stage`: the two localised sequences and their data satisfy `MinimiserConstants.IsGrowthData`.
* `MinimiserConstants.IsStageCoerciveConstant`: the bound, for numbers `c_s`, `c`, `ϱ`.
* `exists_eventually_isStageCoerciveConstant`: the bound holds with a number `c_s` which depends on `L` and `G` only, for numbers `K` beyond thresholds.
* `Label.IsSmallOld.exists_le_norm_of_failed`: if `χ'_j < 1` or `χ'^{(j)} = 0`, then `‖V^{(m)}_j V^{(j)}_X⁻¹ − id‖ ≥ δ'_j/2` at a bond of `D*_j` (the last statement of the lemma).
* `MinimiserConstants.IsStageCoerciveConstant.le_of_failed`: the bound by `(δ'_j)²` at a failed test, in the form in which `lem:stage-test-action` uses it.

The Core states the bound for the logarithm `B'` of `V^{(m)}_j V^{(j)}_X⁻¹`.  Here it is stated for the distance from `id`, which is at least `‖B'‖/2` for `‖B'‖ ≤ 1`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator ENNReal Filter

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid GaugeGroup LatticeKappa

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Label.IsSmallOld

section Geometry

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The new part of the domain of the index `j + 1` is `D_j`** (Core, `def:successive-sequences`(ii)), for the sequences localised to `X`. -/
theorem stageLocalSeq_succ_Ω_sdiff {m : ℕ} (hm : P.oldOrder n + m < n) :
    (hX.stageLocalSeq hL 𝔫 (m + 1)).Ω (P.oldOrder n + m + 1) \ (hX.stageLocalSeq hL 𝔫 m).Ω (P.oldOrder n + m + 1) = ℓ.stageDomain P X (P.oldOrder n + m) := by
  have hD := hX.stageDomain_subset_minimalDomain hL 𝔫.M₁_le 𝔫.eMc_add_two_le (Nat.le_add_right _ m) hm
  have hdisj : ∀ x ∈ ℓ.stageDomain P X (P.oldOrder n + m), x ∉ ℓ.Ω (P.oldOrder n + m + 1) := fun x hx ↦ (mem_sdiff.1 (mem_inter.1 hx).2).2
  rw [stageLocalSeq, stageLocalSeq, DomainSeq.localisedSeq_Ω_of_le hm, DomainSeq.localisedSeq_Ω_of_le hm, hX.stageSeq_succ_Ω_eq_union hL m, stageSeq_Ω, stageΩ_of_gt (Nat.lt_succ_self _)]
  ext x
  simp only [mem_sdiff, mem_inter, mem_union]
  exact ⟨fun h ↦ h.1.1.resolve_left fun h' ↦ h.2 ⟨h', h.1.2⟩, fun h ↦ ⟨⟨.inr h, hD h⟩, fun h' ↦ hdisj x h h'.1⟩⟩

omit [NeZero N] [CompactSpace G.carrier] in
/-- The bonds of `𝖻(D_j)` are bonds of the layer `j` of the `m`-th sequence localised to `X` which meet the domain of the index `j + 1` of the `(m+1)`-th. -/
theorem mem_layerBonds_of_mem_stageFineBonds {m : ℕ} (hm : P.oldOrder n + m < n) {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))} (hb : b ∈ ℓ.stageFineBonds P X (P.oldOrder n + m) hm) :
    b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds _ (hm.trans_le ℓ.ord_le).le ∧ b ∈ C.bondsMeeting _ (hm.trans_le ℓ.ord_le).le ((hX.stageLocalSeq hL 𝔫 (m + 1)).Ω (P.oldOrder n + m + 1)) := by
  obtain ⟨hb₁, hb₂⟩ := mem_stageFineBonds.1 hb
  have h₁ := Scales.bondsMeeting_mono ((hX.stageLocalSeq_succ_Ω_sdiff hL 𝔫 hm).symm.subset.trans sdiff_subset) hb₁
  refine ⟨?_, h₁⟩
  have hg : (hX.stageLocalSeq hL 𝔫 m).IsGrowthAt (hX.stageLocalSeq hL 𝔫 (m + 1)) (P.oldOrder n + m) := hX.isGrowthAt_stageLocalSeqOn hL 𝔫 _ m
  rw [DomainSeq.layerBonds_eq_sdiff, mem_sdiff, ← hg.Ω_eq_of_ne _ (by omega)]
  refine ⟨Scales.bondsMeeting_mono (DomainSeq.Ω_anti _ (Nat.le_succ _)) h₁, fun h ↦ hb₂ (Scales.bondsMeeting_mono (fun x hx ↦ ?_) h)⟩
  rw [stageLocalSeq, DomainSeq.localisedSeq_Ω, stageSeq_Ω, stageΩ_of_gt (Nat.lt_succ_self _)] at hx
  exact (mem_inter.1 hx).1

/-- On the bonds of `𝖻(D_j)` the data of `U^{(m)}_{n,X}` are those of `V^{(m)}` (Core, `def:successive-sequences`(iii)). -/
theorem stageLocalData_of_mem_stageFineBonds {m : ℕ} (hm : P.oldOrder n + m < n) (W : Data G C.toScales) {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))} (hb : b ∈ ℓ.stageFineBonds P X (P.oldOrder n + m) hm) :
    hX.stageLocalData hL 𝔫 m W (P.oldOrder n + m) b.1 b.2 = W (P.oldOrder n + m) b.1 b.2 := by
  obtain ⟨hb₁, hb₂⟩ := mem_stageFineBonds.1 hb
  refine hX.stageLocalData_of_mem hL 𝔫 (hm.trans_le ℓ.ord_le).le ?_
  rw [DomainSeq.layerBonds_eq_sdiff, mem_sdiff, ← (hX.isGrowthAt_stageSeq hL m).Ω_eq_of_ne _ (by omega), congrFun (hX.stageSeq_Ω hL m) (P.oldOrder n + m + 1), stageΩ_of_gt (Nat.lt_succ_self _)]
  refine ⟨Scales.bondsMeeting_mono (Subset.trans ?_ (DomainSeq.Ω_anti _ (Nat.le_succ _))) hb₁, hb₂⟩
  rw [hX.stageSeq_succ_Ω_eq_union hL m]
  exact subset_union_right

include hX in
/-- The bonds in a block of `D_j` are bonds of `𝖻(D_j)`. -/
theorem mem_stageFineBonds_of_mem_block {j : ℕ} (hj : j < n) {z : Site (C.cellNum j)} (hz : (C.cells j (hj.trans_le ℓ.ord_le).le).centre z ∈ ℓ.stageDomain P X j) {b : Fin 4 × Site (C.cellNum j)}
    (hb₁ : parent (C.cells j (hj.trans_le ℓ.ord_le).le) (C.cells (j + 1) (hj.trans_le ℓ.ord_le)) b.2 = parent (C.cells j (hj.trans_le ℓ.ord_le).le) (C.cells (j + 1) (hj.trans_le ℓ.ord_le)) z)
    (hb₂ : parent (C.cells j (hj.trans_le ℓ.ord_le).le) (C.cells (j + 1) (hj.trans_le ℓ.ord_le)) (b.2 + unit _ b.1) = parent (C.cells j (hj.trans_le ℓ.ord_le).le) (C.cells (j + 1) (hj.trans_le ℓ.ord_le)) z) :
    b ∈ ℓ.stageFineBonds P X j hj := by
  have hU := (hX.isUnion_stageDomain hj).of_dvd (C.cells_side_dvd_pi (hj.trans_le ℓ.ord_le))
  have hdvd := C.toScales.cells_side_dvd_cells (hj.trans_le ℓ.ord_le).le (hj.trans_le ℓ.ord_le) j.le_succ
  have hin : ∀ w : Site (C.cellNum j), parent (C.cells j (hj.trans_le ℓ.ord_le).le) (C.cells (j + 1) (hj.trans_le ℓ.ord_le)) w = parent (C.cells j (hj.trans_le ℓ.ord_le).le) (C.cells (j + 1) (hj.trans_le ℓ.ord_le)) z →
      (C.cells j (hj.trans_le ℓ.ord_le).le).centre w ∈ ℓ.stageDomain P X j := fun w hw ↦
    (hU.centre_mem_iff_centre_parent_mem hdvd w).2 (hw ▸ (hU.centre_mem_iff_centre_parent_mem hdvd z).1 hz)
  have hnot : ∀ x ∈ ℓ.stageDomain P X j, x ∉ ℓ.Ω (j + 1) := fun x hx ↦ (mem_sdiff.1 (mem_inter.1 hx).2).2
  exact mem_stageFineBonds.2 ⟨Scales.mem_bondsMeeting.2 (.inl (hin _ hb₁)), fun h ↦ (Scales.mem_bondsMeeting.1 h).elim (hnot _ (hin _ hb₁)) (hnot _ (hin _ hb₂))⟩

/-- In `D_j` the transports of the data of `U^{(m)}_{n,X}` are those of `V^{(m)}_j`. -/
theorem transport_stageLocalData {m : ℕ} (hm : P.oldOrder n + m < n) (W : Data G C.toScales) (𝔱 : TransportRule G C.toScales) {z : Site (C.cellNum (P.oldOrder n + m))}
    (hz : (C.cells _ (hm.trans_le ℓ.ord_le).le).centre z ∈ ℓ.stageDomain P X (P.oldOrder n + m)) :
    𝔱.transport _ (hm.trans_le ℓ.ord_le) (hX.stageLocalData hL 𝔫 m W (P.oldOrder n + m)) z = 𝔱.transport _ (hm.trans_le ℓ.ord_le) (W (P.oldOrder n + m)) z := by
  refine 𝔱.transport_congr _ _ _ _ z fun b hb ↦ ?_
  obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
  exact hX.stageLocalData_of_mem_stageFineBonds hL 𝔫 hm W (hX.mem_stageFineBonds_of_mem_block hm hz (mem_children.1 hb₁) (mem_children.1 hb₂))

/-- The gauge fixing of the points of `D_j` at the data of `U^{(m)}_{n,X}` is that at `V^{(m)}_j`. -/
theorem gaugeFixingFunction_stageLocalData {m : ℕ} (hm : P.oldOrder n + m < n) (W : Data G C.toScales) (𝔱 : TransportRule G C.toScales) :
    𝔱.gaugeFixingFunction _ (hm.trans_le ℓ.ord_le) ((C.cells _ (hm.trans_le ℓ.ord_le)).pointsIn (ℓ.stageDomain P X (P.oldOrder n + m))) (hX.stageLocalData hL 𝔫 m W (P.oldOrder n + m)) =
      𝔱.gaugeFixingFunction _ (hm.trans_le ℓ.ord_le) ((C.cells _ (hm.trans_le ℓ.ord_le)).pointsIn (ℓ.stageDomain P X (P.oldOrder n + m))) (W (P.oldOrder n + m)) := by
  refine 𝔱.gaugeFixingFunction_congr _ fun z hz ↦ hX.transport_stageLocalData hL 𝔫 hm W 𝔱 ?_
  have hU := (hX.isUnion_stageDomain hm).of_dvd (C.cells_side_dvd_pi (hm.trans_le ℓ.ord_le))
  exact (hU.centre_mem_iff_centre_parent_mem (C.toScales.cells_side_dvd_cells (hm.trans_le ℓ.ord_le).le (hm.trans_le ℓ.ord_le) (Nat.le_succ _)) z).2 (CubeGrid.mem_pointsIn.1 (Scales.mem_offCentrePoints.1 hz).1)

end Geometry

/-- **The two sequences of a stage and their data** (Core, `lem:stage-coercive`, step (1) of the proof): the `m`-th and the `(m+1)`-th sequence localised to `X`, with the data of `V^{(m)} = W` and `V^{(m+1)}`, satisfy the hypotheses of the bound for two sequences. -/
theorem isGrowthData_stage {L : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G} {K : MinimiserConstants G 𝔫.cubeTest.r L} {hr : G.IsLogRadius 𝔫.cubeTest.r} {hG : G.LieInput}
    (hS : 𝔫.MinimiserSetting K hr hG 𝔫.cubeTest.eMc) {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) {m : ℕ} (hm : P.oldOrder n + m < n)
    {W : Data G C.toScales} {ε η' : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η') (hV : IsRegularData hr (hX.stageLocalSeq hL 𝔫 m) (ℓ.componentSupport X) (hX.stageLocalData hL 𝔫 m W) ε)
    (hV' : IsRegularData hr (hX.stageLocalSeq hL 𝔫 (m + 1)) (ℓ.componentSupport X) (hX.stageLocalData hL 𝔫 (m + 1) (ℓ.stageNext P.toOperationParams X hr (P.oldOrder n + m) hm W)) ε)
    (ht : ∀ z : Site (C.cellNum (P.oldOrder n + m)), (C.cells _ (hm.trans_le ℓ.ord_le).le).centre z ∈ ℓ.stageDomain P.toOperationParams X (P.oldOrder n + m) →
      ‖((((TransportRule.mean C.toScales hr hG).transport _ (hm.trans_le ℓ.ord_le) (hX.stageLocalData hL 𝔫 m W (P.oldOrder n + m)) z : G.carrier) : GLN) : Mat) - 1‖ ≤ η') :
    K.IsGrowthData hr hG (hX.stageLocalSeq hL 𝔫 m) (hX.stageLocalSeq hL 𝔫 (m + 1)) (j := P.oldOrder n + m) (hm.trans_le ℓ.ord_le) n (ℓ.componentSupport X) (hX.stageLocalData hL 𝔫 m W)
      (hX.stageLocalData hL 𝔫 (m + 1) (ℓ.stageNext P.toOperationParams X hr (P.oldOrder n + m) hm W)) ε η' where
  fits := hS.fits le_rfl (by norm_num) _
  fits' := hS.fits le_rfl (by norm_num) _
  support := ⟨hS.eM₁_le, hS.stageSupport hX hL m, rfl⟩
  one_le := hX.isActive.one_le_oldOrder.trans (Nat.le_add_right _ _)
  growth := hX.isGrowthAt_stageLocalSeqOn hL 𝔫 _ m
  le_top := hm
  Ω_eq_empty := DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self n)
  ε_nonneg := hε
  η_nonneg := hη
  regular := hV
  regular' := hV'
  eq_data i hi b hb hb' _ _ := hX.stageLocalData_stageNext_apply hL 𝔫 hm W hi hb fun hij h ↦ by
    subst hij
    rw [DomainSeq.layerBonds_eq_sdiff, mem_sdiff] at hb'
    exact absurd (Scales.bondsMeeting_mono ((hX.stageLocalSeq_succ_Ω_sdiff hL 𝔫 hm).symm.subset.trans sdiff_subset) h) hb'.2
  eq_average b hb hb' _ _ := (hX.stepAverage_stageLocalData_stageNext hL 𝔫 hr hm W (hX.mem_stageCoarseBonds_of_mem_layerBonds hL 𝔫 hm subset_rfl hb hb')).symm
  transport_near z hz := ht z (hX.stageLocalSeq_succ_Ω_sdiff hL 𝔫 hm ▸ hz)

end Label.IsSmallOld

/-! ### The bound -/

/-- **The numbers `c_s`, `c`, `ϱ` serve for the coercive bound along the stages** (Core, `lem:stage-coercive`) at the numbers `K` of `thm:minimiser`: for `M_c = L^{eMc} ≥ ϱ/27`, a small and old component `X`, a stage `m` with `j = h + m < n`, and data `W = V^{(m)}` for which the data of `U^{(m)}_{n,X}` and `U^{(m+1)}_{n,X}` are regular with `ε`, `L^{3(n − j)} ε ≤ c`, and the transports of `V^{(m)}_j` in the blocks of `D_j` are within `η' ≤ c` of `id`,
`c_s ‖V^{(m)}_j(b) V^{(j)}_X(b)⁻¹ − id‖² ≤ A(U^{(m)}) − A(U^{(m+1)}) + 𝐆_j` at every `b ∈ 𝖻(D_j)`. -/
def MinimiserConstants.IsStageCoerciveConstant {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput) (cs c ϱ : ℝ) : Prop :=
  ∀ {eMc : ℕ} {C : CubeSystem} (𝔫 : StageNumbers C G), 𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports → ϱ ≤ ((27 * C.L ^ eMc : ℕ) : ℝ) →
    ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) {m : ℕ} (hm : P.oldOrder n + m < n) (W : Data G C.toScales) {ε η' : ℝ},
      0 ≤ ε → 0 ≤ η' → ((C.L : ℝ) ^ 3) ^ (n - (P.oldOrder n + m)) * ε ≤ c → η' ≤ c →
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) (ℓ.componentSupport X) (hX.stageLocalData hL 𝔫 m W) ε →
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 (m + 1)) (ℓ.componentSupport X) (hX.stageLocalData hL 𝔫 (m + 1) (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W)) ε →
      (∀ z : Site (C.cellNum (P.oldOrder n + m)), (C.cells _ (hm.trans_le ℓ.ord_le).le).centre z ∈ ℓ.stageDomain P.toOperationParams X (P.oldOrder n + m) →
        ‖(((𝔫.𝔱.transport _ (hm.trans_le ℓ.ord_le) (W (P.oldOrder n + m)) z : G.carrier) : GLN) : Mat) - 1‖ ≤ η') →
      ∀ b ∈ ℓ.stageFineBonds P.toOperationParams X (P.oldOrder n + m) hm,
        cs * ‖(((W (P.oldOrder n + m) b.1 b.2 * (hX.stageReferenceField hL 𝔫 m hm W b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ^ 2 ≤
          (hX.stageMinimiser hL 𝔫 m W).action - (hX.stageMinimiser hL 𝔫 (m + 1) (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W)).action +
            𝔫.𝔱.gaugeFixingFunction _ (hm.trans_le ℓ.ord_le) ((C.cells _ (hm.trans_le ℓ.ord_le)).pointsIn (ℓ.stageDomain P.toOperationParams X (P.oldOrder n + m))) (W (P.oldOrder n + m))

/-- **The coercive bound along a stage** (Core, `lem:stage-coercive`): there is `c_s > 0`, depending on `L` and `G` only, which serves for all numbers `K` beyond thresholds, with `c` and `ϱ` depending on `K`. -/
theorem exists_eventually_isStageCoerciveConstant [ConnectedSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 28 ≤ L) (hLo : Odd L) :
    ∃ cs > 0, ∀ᶠ K in MinimiserConstants.orbitRegime L hr hG, ∃ c > 0, ∃ ϱ, K.IsStageCoerciveConstant hr hG cs c ϱ := by
  obtain ⟨mMin, e₀, R₀, cs, hcs, H⟩ := MinimiserConstants.exists_growth_coercive (N := N) hr hG hL hLo
  obtain ⟨s, hs⟩ := RetainedVariational.exists_supportNumbers hG (L := L) (by omega) mMin
  refine ⟨cs, hcs, ?_⟩
  filter_upwards [MinimiserConstants.eventually_isMinimalOrbit, MinimiserConstants.eventually_holds s.thresholds,
    MinimiserConstants.eventually_holds { e₀ := e₀, R₀ := max R₀ (L * s.R₂ + 1), ā₀ := 1, ā₀_pos := fun _ _ ↦ one_pos }] with K hK hKs hKT
  obtain ⟨c, ϱ, hc, H⟩ := H s hs K hK hKT.e₀_le ((le_max_left _ _).trans hKT.R₀_le) hKs
  refine ⟨c, hc, ϱ, fun {eMc C} 𝔫 hS h𝔱 hϱ {n ℓ P X} hX hL₀ {m} hm W {ε η'} hε hη hεc hηc hV hV' ht b hb ↦ ?_⟩
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  obtain rfl := hS.eMc_eq
  have hR : C.L * s.R₂ < K.R₂ := (le_max_right _ _).trans hKT.R₀_le
  have hRs : s.R₂ < K.R₂ := (Nat.le_mul_of_pos_left _ C.L_pos).trans_lt hR
  have h𝔱' := hS.𝔱_eq h𝔱
  have hG' := hX.isGrowthData_stage hS hL₀ hm hε hη hV hV' fun z hz ↦ by
    rw [hX.transport_stageLocalData hL₀ 𝔫 hm W _ hz, ← h𝔱']
    exact ht z hz
  -- the collar of the support for the numbers `s`
  obtain ⟨Y, hY⟩ : ∃ Y : ((hX.stageLocalSeq hL₀ 𝔫 m).truncate (P.oldOrder n + m)).Support K.eM₁ hS.eM₁_le K.R₂, Y.sites = ℓ.componentSupport X :=
    ⟨(hS.stageSupport hX hL₀ m).ofΩOneSubset (DomainSeq.truncate_Ω_subset _ _), rfl⟩
  have hm₁ : s.m₁ ≤ K.eM₁ := hKs.e₀_le
  have hcol : s.IsCollared ((hX.stageLocalSeq hL₀ 𝔫 m).truncate (P.oldOrder n + m)) (ℓ.componentSupport X) := by
    refine ⟨rfl, hm₁.trans (K.eM₁_le_of_mul_le hS.R₂_mul_M₁_le), ?_, le_rfl, ?_, ?_, ?_⟩
    · exact (Nat.mul_le_mul hR.le (Nat.pow_le_pow_right C.L_pos hm₁)).trans hS.R₂_mul_M₁_le
    · calc
        _ < C.L ^ 2 * C.L ^ 𝔫.cubeTest.eMc := Nat.mul_lt_mul_of_pos_right (by nlinarith only [hL₀]) (pow_pos C.L_pos _)
        _ = C.L ^ (𝔫.cubeTest.eMc + 2) := by ring
        _ ≤ _ := Nat.pow_le_pow_right C.L_pos (hS.eMc_add_two_le.trans C.eM_le_mT)
    · exact hY ▸ Y.isUnion.of_dvd (Scales.grid_side_dvd _ _ (by have := s.two_le_m₁; omega))
    · intro x hx y hy
      refine lt_of_le_of_lt ?_ (Y.retainedSupportWideCollar hRs x (hY ▸ hx) y hy)
      have hpow : (C.L : ℝ) ^ s.m₁ ≤ (C.L : ℝ) ^ K.eM₁ := pow_le_pow_right₀ (by exact_mod_cast C.L_pos) hm₁
      have hsp : 0 ≤ Lattices.sp C.L C.k 1 := by
        rw [Lattices.sp_eq_natCast_mul_eta]
        exact mul_nonneg (Nat.cast_nonneg _) (Lattices.eta_pos C.L_pos).le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)) hsp
  obtain ⟨hb₁, hb₂⟩ := hX.mem_layerBonds_of_mem_stageFineBonds hL₀ 𝔫 hm hb
  have key := H hG' hεc hηc hϱ hcol b hb₁ hb₂
  rw [hX.stageLocalSeq_succ_Ω_sdiff hL₀ 𝔫 hm, hX.gaugeFixingFunction_stageLocalData hL₀ 𝔫 hm W, hX.stageLocalData_of_mem_stageFineBonds hL₀ 𝔫 hm W hb, ← h𝔱'] at key
  have hmin : ∀ (m' : ℕ) (W' : Data G C.toScales), hX.stageMinimiser hL₀ 𝔫 m' W' = K.minimiser hr hG (hX.stageLocalSeq hL₀ 𝔫 m') (ℓ.componentSupport X) (hX.stageLocalData hL₀ 𝔫 m' W') := fun m' W' ↦ by
    rw [hX.stageMinimiser_eq hL₀ 𝔫 (hS.minimiserHyp_stageLocalSeq hX hL₀ m').toMinimiserUniquenessHyp, hS.a₀v_eq, hS.a₁v_eq, h𝔱']
  rw [Subgroup.coe_mul, Subgroup.coe_inv, norm_mul_inv_sub_one'' (G.unitary _ (Subtype.prop _)), Label.IsSmallOld.stageReferenceField, hmin, hmin]
  exact key

/-! ### A failed test -/

/-- **At a failed test of a stage the deviation is at least `δ'_j/2`** (Core, `lem:stage-coercive`, the last statement): where `U^{(m+1)}_{n,X}` is defined, if `χ'_j < 1` or `χ'^{(j)} = 0`, then `‖V^{(m)}_j(b) V^{(j)}_X(b)⁻¹ − id‖ ≥ δ'_j/2` at a bond `b ∈ D*_j`. -/
theorem Label.IsSmallOld.exists_le_norm_of_failed {C : CubeSystem} {𝔫 : StageNumbers C G} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) {m : ℕ}
    (hm : P.oldOrder n + m < n) {W : Data G C.toScales} (hκ : 0 < 𝔫.κs) (hδ : P.δ' (P.oldOrder n + m) ≤ 1)
    (hV : hX.IsStageRegular hL 𝔫 (m + 1) (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W)) (h : hX.stageDeviationTest hL 𝔫 m hm W < 1 ∨ hX.stageCoordinateTest hL 𝔫 m hm W = 0) :
    ∃ b ∈ ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + m) hm,
      P.δ' (P.oldOrder n + m) / 2 ≤ ‖(((W (P.oldOrder n + m) b.1 b.2 * (hX.stageReferenceField hL 𝔫 m hm W b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ := by
  have hδ₀ := P.δ'_pos (P.oldOrder n + m)
  by_contra! hsmall
  have hdev : ∀ b ∈ ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + m) hm, bondDeviation (W (P.oldOrder n + m)) (hX.stageReferenceField hL 𝔫 m hm W) b ≤ ENNReal.ofReal (P.δ' (P.oldOrder n + m) / 2) := fun b hb ↦
    (bondDeviation_le_ofReal_iff (by positivity)).2 (hsmall b hb).le
  have hone : hX.stageDeviationTest hL 𝔫 m hm W = 1 := by
    rw [Label.IsSmallOld.stageDeviationTest, ite_eq_left hV, softChi_eq_one_iff hκ]
    refine ENNReal.div_le_of_le_mul (bondsDeviation_le_iff.2 fun b hb ↦ (hdev b hb).trans ?_)
    rw [one_mul]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hcoord : hX.stageCoordinateTest hL 𝔫 m hm W = 1 := by
    rw [Label.IsSmallOld.stageCoordinateTest, ite_eq_left]
    refine ⟨by rw [hone]; exact one_ne_zero, fun b hb ↦ ?_⟩
    obtain ⟨t, ht⟩ : ∃ t, t = ‖(((W (P.oldOrder n + m) b.1 b.2 * (hX.stageReferenceField hL 𝔫 m hm W b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ := ⟨_, rfl⟩
    have ht₀ : 0 ≤ t := ht ▸ norm_nonneg _
    have ht₁ : t < P.δ' (P.oldOrder n + m) / 2 := ht ▸ hsmall b hb
    refine (norm_bondLog_le_div_of_bondDeviation_le ht₀ (by linarith) ((bondDeviation_le_ofReal_iff ht₀).2 ht.ge)).trans_lt ?_
    rw [div_lt_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left (by linarith : t ≤ 1 / 2) hδ₀.le
    linarith
  rcases h with h | h
  · exact h.ne hone
  · exact one_ne_zero (hcoord.symm.trans h)

/-- **The coercive bound at a failed test of a stage** (Core, `lem:stage-coercive` with its last statement, as `lem:stage-test-action` applies it): `(c_s/4) (δ'_j)² ≤ A(U^{(m)}) − A(U^{(m+1)}) + 𝐆_j`. -/
theorem MinimiserConstants.IsStageCoerciveConstant.le_of_failed {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {cs c ϱ : ℝ} (H : K.IsStageCoerciveConstant hr hG cs c ϱ) (hcs : 0 ≤ cs) {eMc : ℕ} {C : CubeSystem}
    {𝔫 : StageNumbers C G} (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesMeanTransports) (hϱ : ϱ ≤ ((27 * C.L ^ eMc : ℕ) : ℝ)) {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) {m : ℕ} (hm : P.oldOrder n + m < n) {W : Data G C.toScales} {ε η' : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η') (hεc : ((C.L : ℝ) ^ 3) ^ (n - (P.oldOrder n + m)) * ε ≤ c) (hηc : η' ≤ c)
    (hεa : ε ≤ K.a₁v) (hV : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) (ℓ.componentSupport X) (hX.stageLocalData hL 𝔫 m W) ε)
    (hV' : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 (m + 1)) (ℓ.componentSupport X) (hX.stageLocalData hL 𝔫 (m + 1) (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W)) ε)
    (ht : ∀ z : Site (C.cellNum (P.oldOrder n + m)), (C.cells _ (hm.trans_le ℓ.ord_le).le).centre z ∈ ℓ.stageDomain P.toOperationParams X (P.oldOrder n + m) →
      ‖(((𝔫.𝔱.transport _ (hm.trans_le ℓ.ord_le) (W (P.oldOrder n + m)) z : G.carrier) : GLN) : Mat) - 1‖ ≤ η')
    (hκ : 0 < 𝔫.κs) (hδ : P.δ' (P.oldOrder n + m) ≤ 1) (h : hX.stageDeviationTest hL 𝔫 m hm W < 1 ∨ hX.stageCoordinateTest hL 𝔫 m hm W = 0) :
    cs / 4 * P.δ' (P.oldOrder n + m) ^ 2 ≤ (hX.stageMinimiser hL 𝔫 m W).action - (hX.stageMinimiser hL 𝔫 (m + 1) (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W)).action +
      𝔫.𝔱.gaugeFixingFunction _ (hm.trans_le ℓ.ord_le) ((C.cells _ (hm.trans_le ℓ.ord_le)).pointsIn (ℓ.stageDomain P.toOperationParams X (P.oldOrder n + m))) (W (P.oldOrder n + m)) := by
  obtain ⟨b, hb, hle⟩ := hX.exists_le_norm_of_failed hL hm hκ hδ (hV'.mono (hεa.trans hS.a₁v_eq.ge)) h
  refine le_trans ?_ (H 𝔫 hS h𝔱 hϱ hX hL hm W hε hη hεc hηc hV hV' ht b (Label.stageStarBonds_subset _ _ hb))
  have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by have := P.δ'_pos (P.oldOrder n + m); positivity) hle 2) hcs
  linarith

end CoreLean.WilsonLoop

end
