module

public import CoreLean.WilsonLoop.Core.BoxTests
public import CoreLean.WilsonLoop.Core.LabelDataOrders
public import CoreLean.WilsonLoop.Core.LabelDataZeroCoordinates
public import CoreLean.WilsonLoop.Core.ComplexComparisonExistence
public import CoreLean.WilsonLoop.Core.BoxShellCount
public import CoreLean.WilsonLoop.Core.ChainOldData
public import CoreLean.WilsonLoop.Core.StageCascadeStep

/-!
# The complex part next to the old region, at zero fields — `prop:wilson-local-complex`, Step 1

In Step 1 of the proof of `prop:wilson-local-complex` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`) the data of a small and old component `X` at the
averages `e^{i𝔠}V` are compared with those at `V`.  At the stage coordinates `B_j = 0` the
configurations of all the stages are the minimiser `c^{(N)}_X` of the last stage, whose data move by
rows `B̂_N`, of the size `ϑ_c a_i/a_n` in the layer `i` on the bonds with an end in the box `Λ_X`,
and of the size `ϑ_c` further out.  `eq:comparison` at complex rows bounds the move of `c^{(N)}_X`,
and `prop:relative-average-order`(vi) that of its averages, which are the data of the stages.

## Main statements

* `CoreLean.WilsonLoop.linearisedMove_zero`: the step `eq:label-data` at `B = 0` gives the reference
  field.
* `CoreLean.WilsonLoop.Label.IsSmallOld.pathsMeet_of_notMem_treatedBox`: the paths from the
  neighbourhood of `Z''_n` to the sites outside `Λ_X` meet the layer `n`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.rowGrowthLE_layerRows`: so the rows, seen from a site near
  `Z''_n`, have the growth which `eq:comparison` allows, with the factor `a_j` of the layer of the
  site.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_complexAverage_pairMinimiser_eq`: the
  averages of `c^{(N)}_X` on the bonds `𝖻(D_j)`.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_pairLabelData_zero_eq`: the data of every
  stage at zero coordinates.

## Implementation notes

The Core estimates the supremum of `e^{-½δ₂d(x,c')}‖B̂_N(c')‖` layer by layer.  The sequence `𝒮^X_N`
has next to `∂X` a shell of every layer below `n`, on which the rows are of the size `ρ_c` without
the factor `a_i/a_n`.  A path to such a bond from the neighbourhood of the old region meets the
layer `n`, by which these bonds count as bonds of the layer `n`.

## References

* Core, `prop:wilson-local-complex` (Step 1 of the proof), `def:label-data`, `def:reduced-regions`,
  `prop:comparison`(ii), `lem:distance`(ii), `prop:relative-average-order`(vi).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks RetainedVariational _root_.CoreLean.GaugeGroup

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The step at zero coordinates -/

/-- `D̃(0) = 0` (Core, `lem:unit-average-bond`(iii)): `0` is a solution of the equation of the fixed
point at `B = 0`, and `unitD` is `0` where there is more than one. -/
@[simp]
theorem unitD_zero {L m : ℕ} [NeZero (L * m)] {r : ℝ} {V : Config N (L * m)} :
    unitD r L V 0 = 0 := by
  funext μ y
  rw [unitD]
  split_ifs with h
  · refine h.unique h.exists.choose_spec ⟨?_, ?_⟩
    · rw [Pi.zero_apply, Pi.zero_apply, norm_zero, unitFixedRadius]
      positivity
    · simp [unitFixedMap]
  · rfl

/-- **The linearised move at `B = 0` is the reference field** (Core, `eq:label-data`). -/
@[simp]
theorem linearisedMove_zero {L m : ℕ} [NeZero (L * m)] {r : ℝ} {V : Config N (L * m)}
    {cs : Finset (Fin 4 × Site m)} : linearisedMove r L cs V 0 = V := by
  funext μ y
  simp [linearisedMove, unitLinearising_apply, moveC]

/-! ### The geometry -/

namespace Label.IsSmallOld

variable {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
  (𝔫 : StageNumbers C G)

include hX in
/-- A site within `M a_n` of `Z''_n` lies in `Λ_X`. -/
theorem mem_treatedBox_of_dinf_le {x y : Site C.size}
    (hy : y ∈ ℓ.reducedRegion P.toOperationParams X n) (hxy : dinf x y ≤ C.M * C.L ^ n) :
    x ∈ ℓ.treatedBox P.toOperationParams X := by
  have h2 := hX.isActive.baseOrder_add_one_lt
  have key := distGE_oldNbhd (ℓ := ℓ) (X := X) (j := P.baseOrder C n) (by omega) 3 1
  rw [hX.M_mul_R_mul_pow_baseOrder_succ_eq, one_mul, ← hX.reducedRegion_self] at key
  exact key.symm.mem_of_dinf_le (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)) hy hxy

/-- **Every path from the neighbourhood of `Z''_n` to a site outside `Λ_X` meets the layer `n`** of
the last sequence (Core, `prop:wilson-local-complex`, Step 1): the sites of `Λ_X` outside `Z''_n`
lie in it. -/
theorem pathsMeet_of_notMem_treatedBox {y z : Site C.size}
    (hy : y ∈ siteNbhd (ℓ.reducedRegion P.toOperationParams X n) (2 * C.L ^ n))
    (hz : z ∉ ℓ.treatedBox P.toOperationParams X) :
    (hX.stageLocalSeq hL 𝔫 P.depth).PathsMeet n y z := by
  have hM : 5 ≤ C.M := (by omega : 5 ≤ C.L).trans C.L_le_M
  have hMn : 5 * C.L ^ n ≤ C.M * C.L ^ n := Nat.mul_le_mul_right _ hM
  have hpos : 0 < C.L ^ n := pow_pos C.L_pos _
  refine .of_neighbours (A := siteNbhd (ℓ.reducedRegion P.toOperationParams X n) (3 * C.L ^ n))
    (fun u hu v hv huv ↦ ?_) (siteNbhd_mono subset_rfl (by omega) hy) fun h ↦ ?_
  · obtain ⟨w, hw, huw⟩ := mem_siteNbhd.1 hu
    have hvΛ := hX.mem_treatedBox_of_dinf_le hw (x := v) (by
      have := dinf_triangle v u w
      rw [dinf_comm v u] at this
      omega)
    refine (mem_stageLocalSeq_depth_iff hX hL 𝔫 (oldNbhd_mono (Nat.zero_le _)
      (hX.treatedBox_subset_oldNbhd hvΛ)) _).2 ?_
    have h1 := hX.oldOrder_lt
    exact (mem_reducedΩ_iff_of_mem_unionSites h1 (hX.treatedBox_subset_unionSites hvΛ)).2
      fun h ↦ hv (subset_siteNbhd _ _ h)
  · obtain ⟨w, hw, hzw⟩ := mem_siteNbhd.1 h
    exact hz (hX.mem_treatedBox_of_dinf_le hw (by omega))

/-- The centre of the block of a site near `Z''_n`, for the last sequence. -/
theorem bc_mem_siteNbhd_reducedRegion {x : Site C.size}
    (hx : x ∈ siteNbhd (ℓ.reducedRegion P.toOperationParams X n) (C.L ^ n)) :
    SmallFieldBlocks.bc (hX.stageLocalSeq hL 𝔫 P.depth).toDomSeq x ∈
      siteNbhd (ℓ.reducedRegion P.toOperationParams X n) (2 * C.L ^ n) := by
  obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 hx
  refine mem_siteNbhd.2 ⟨w, hw, ?_⟩
  have h₁ := SmallFieldBlocks.dinf_bc_lt (S := (hX.stageLocalSeq hL 𝔫 P.depth).toDomSeq) x
  have h₂ := dinf_triangle (SmallFieldBlocks.bc (hX.stageLocalSeq hL 𝔫 P.depth).toDomSeq x) x w
  have h₃ : C.L ^ (hX.stageLocalSeq hL 𝔫 P.depth).toDomSeq.sc x ≤ C.L ^ n :=
    Nat.pow_le_pow_right C.L_pos (hX.sc_le hL 𝔫 x)
  rw [dinf_comm] at h₁
  change dinf _ _ < C.L ^ _ at h₁
  omega

/-- **The rows of data near those of a centre, seen from the neighbourhood of `Z''_n`** (Core,
`prop:wilson-local-complex`, Step 1, by `lem:distance`(ii)): let the data `W` of the last stage be
`e^{iB̂}V` on the bonds of the layers of `𝒮^X_N`, with `‖B̂‖ ≤ β a_i` at the bonds of the layer `i`
with an end in `Λ_X`, and `‖B̂‖ ≤ β a_n` at all bonds.  Then, seen from the centre of the block of a
site of the layer `j` within `a_n` of `Z''_n`, the rows of `W` against `V` have the growth `δ` with
the number `L² β a_j`, for `log L ≤ δ RM`: the paths to the bonds outside `Λ_X` meet the layer
`n`. -/
theorem rowGrowthLE_layerRows (hRM : 2 * C.L ≤ 27 * C.L ^ 𝔫.cubeTest.eMc) {δ : ℝ} (hδ : 0 ≤ δ)
    (hlog : Real.log C.L ≤ δ * ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ))
    {V W : ComplexData N C.toScales} {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β * C.spacing n < Real.log 2)
    (hW : ∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi)
      (V i) (β * C.spacing n) (W i))
    (hWΛ : ∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi ∩
        C.bondsMeeting i hi (ℓ.treatedBox P.toOperationParams X)) (V i) (β * C.spacing i) (W i))
    {x : Site C.size}
    (hx : x ∈ siteNbhd (ℓ.reducedRegion P.toOperationParams X n) (C.L ^ n)) :
    (hX.stageLocalSeq hL 𝔫 P.depth).RowGrowthLE (layerRows (W.toLayer _) (V.toLayer _)) δ
      (C.L ^ 2 * β * C.spacing ((hX.stageLocalSeq hL 𝔫 P.depth).toDomSeq.sc x))
      (SmallFieldBlocks.bc (hX.stageLocalSeq hL 𝔫 P.depth).toDomSeq x) := by
  set D := hX.stageLocalSeq hL 𝔫 P.depth with hD
  have hsc := C.spacing_monotone
  have h := DomainSeq.rowGrowthLE_of_pathsMeet (D := D) hδ hlog hβ le_rfl x
    (b := layerRows (W.toLayer D) (V.toLayer D)) fun c ↦ ?_
  · simpa only [add_zero] using h
  have hrow {B : Mat} (hB : ‖B‖ ≤ β * C.spacing n) (e : W.toLayer D c =
      expU (Complex.I • B) * V.toLayer D c) : ‖layerRows (W.toLayer D) (V.toLayer D) c‖ = ‖B‖ :=
    congrArg norm (layerRows_eq_of_eq_expU_mul (hB.trans_lt hβ2) e)
  by_cases hc : (c.1.2.2, D.lbondSite c) ∈
      C.bondsMeeting c.scale c.2.1 (ℓ.treatedBox P.toOperationParams X)
  · refine ⟨c.scale - 1, D.pathsMeet_lbondSite hRM _ c, ?_⟩
    obtain ⟨B, -, hBn, hBe⟩ := hWΛ _ c.2.1 _ (mem_inter.2 ⟨D.mem_layerBonds_lbondSite c, hc⟩)
    have hsucc : c.scale ≤ c.scale - 1 + 1 := by omega
    have hcn := D.scale_le_of_Ω_succ (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) c
    refine ((hrow (hBn.trans (mul_le_mul_of_nonneg_left (hsc hcn) hβ)) hBe).trans_le
      (hBn.trans (mul_le_mul_of_nonneg_left (hsc hsucc) hβ))).trans (add_zero _).ge
  · refine ⟨n, hX.pathsMeet_of_notMem_treatedBox hL 𝔫 (hX.bc_mem_siteNbhd_reducedRegion hL 𝔫 hx)
      fun h ↦ hc (Scales.mem_bondsMeeting.2 (.inl h)), ?_⟩
    obtain ⟨B, -, hBn, hBe⟩ := hW _ c.2.1 _ (D.mem_layerBonds_lbondSite c)
    exact ((hrow hBn hBe).trans_le (hBn.trans (mul_le_mul_of_nonneg_left (hsc n.le_succ) hβ))).trans
      (add_zero _).ge

include hX in
/-- **The blocks of a bond of `𝖻(D_j)`, `h ≤ j < n₀`, lie in `Z''_{j+2}`** (Core,
`def:reduced-regions`): the ends of the bond lie in `X \ Ω_{j+1} = W_j^{∼8}`, and
`W_j^{∼9} ⊂ W_{j+1} ⊂ Z''_{j+2}`. -/
theorem bondCells_subset_reducedRegion_of_mem_stageFineBonds {j : ℕ} (hhj : P.oldOrder n ≤ j)
    (hj : j < n) (hj' : j < P.baseOrder C n) {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ ℓ.stageFineBonds P.toOperationParams X j hj) :
    C.bondCells (hj.trans_le ℓ.ord_le).le b ⊆ ℓ.reducedRegion P.toOperationParams X (j + 2) := by
  have h2 := hX.isActive.baseOrder_add_one_lt
  have hbX := Scales.mem_bondsWithin.1 (hX.stageFineBonds_subset_bondsWithin j hj hb)
  have hbΩ := not_or.1 (mt Scales.mem_bondsMeeting.2 (mem_stageFineBonds.1 hb).2)
  have key := (distGE_oldNbhd (ℓ := ℓ) (X := X) hj 8 1).symm
  rw [one_mul, ← hX.sdiff_Ω j hhj hj] at key
  have hside : C.L ^ j ≤ C.M * C.R (j + 1) * C.L ^ (j + 1) := by
    have h₁ : 0 < C.M * C.R (j + 1) := Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
    exact (Nat.pow_le_pow_right C.L_pos j.le_succ).trans (Nat.le_mul_of_pos_left _ h₁)
  have hend {w : Site C.size} (hw : w ∈ (C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω (j + 1))
      {x : Site C.size} (hxw : dinf x w ≤ C.L ^ j) :
      x ∈ ℓ.reducedRegion P.toOperationParams X (j + 2) :=
    hX.oldNbhd_one_subset_reducedRegion_succ (j := j + 1) (by omega) hj'
      (oldNbhd_mono (Nat.zero_le 1) (hX.oldNbhd_subset_oldNbhd_succ (k := 9) hhj (by omega)
        (by norm_num) (key.mem_of_dinf_le (Nat.lt_of_lt_of_le (pow_pos C.L_pos _) hside) hw
          (hxw.trans hside))))
  have hdist (x : Site C.size) : dinf x ((C.cells j (hj.trans_le ℓ.ord_le).le).centre
      ((C.cells j (hj.trans_le ℓ.ord_le).le).cubeOf x)) ≤ C.L ^ j := by
    refine (mem_siteBox.1 (CubeGrid.sites_subset_siteBox _ (CubeGrid.mem_sites_cubeOf x))).trans ?_
    rw [C.cells_side]
    omega
  intro x hx
  rcases Scales.mem_bondCells.1 hx with h | h
  · exact hend (mem_sdiff.2 ⟨hbX.1, hbΩ.1⟩) (h ▸ hdist x)
  · exact hend (mem_sdiff.2 ⟨hbX.2, hbΩ.2⟩) (h ▸ hdist x)

end Label.IsSmallOld

/-! ### The configuration of the last stage -/

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {Kd : BackgroundFieldNumbers} {eMc : ℕ}

/-- **The centre of a stage is a regular centre of its sequence** (Core, `def:label-data`(ii),
`def:chain-pair`(ii)), for the mean transports. -/
theorem HasSupportMovedMinimiser.isRegularCentre_stageCentre
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) {C : CubeSystem}
    {𝔫 : StageNumbers C G} (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesMeanTransports)
    {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    {hX : ℓ.IsSmallOld P X} {hL : 28 ≤ C.L} {a : ℝ} (ha : 0 ≤ a) (haK : Kd.Cd' * a ≤ K.a₁v)
    {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG} (hZ : hX.IsRegularCentre hL 𝔫 Kd a Z) {m : ℕ}
    (hm : P.oldOrder n + m ≤ n) :
    (hX.stageLocalSeq hL 𝔫 m).IsRegularCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG
      (ℓ.componentSupport X) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v
      (hX.stageCentre hL 𝔫 Z m) where
  isRegularData := (hZ.isRegularData m hm).mono (by
    rw [h𝔫.a₁v_eq]
    nlinarith [Kd.one_le_Cd, Kd.one_add_four_mul_Cd_le])
  restrict_field := by
    have H := h𝔫.minimiserHyp_stageLocalSeq hX hL m
    refine (hZ.restrict_field m hm).trans ?_
    rw [Label.IsSmallOld.realLabelConfig, Label.IsSmallOld.localMinimiser,
      H.toMinimiserUniquenessHyp.measurableAxialMinimiser_eq, h𝔱.transport_eq]
    rfl
  isBase := (hS.isBackgroundCentre hMc h𝔫 ha haK hZ).isBase m hm

/-- **The bonds of `𝖻(D_j)` for the sequence of the last stage** (Core, `lem:layer-bonds`(i),
`def:support`): they meet the domain `Ω_j` of `𝒮^X_N`, and their blocks lie in the support
`X ∩ W⁺`. -/
theorem HistoryTests.MinimiserSetting.bondCells_subset_of_mem_stageFineBonds {C : CubeSystem}
    {𝔫 : StageNumbers C G} (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc) {n : ℕ} {ℓ : Label C n}
    {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
    (hL : 28 ≤ C.L) {m : ℕ} (hm : P.oldOrder n + m < n)
    {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))}
    (hb : b ∈ ℓ.stageFineBonds P X (P.oldOrder n + m) hm) :
    b ∈ C.bondsMeeting _ (hm.trans_le ℓ.ord_le).le
        ((hX.stageLocalSeq hL 𝔫 P.depth).Ω (P.oldOrder n + m)) ∧
      C.bondCells (hm.trans_le ℓ.ord_le).le b ⊆ ℓ.componentSupport X := by
  have hdepth : P.oldOrder n + P.depth = n := Nat.sub_add_cancel hX.isActive.depth_lt.le
  have hb' : (b.1, b.2.cast (ℓ.cellNum_eq_of_lt hm)) ∈
      (ℓ.stageCoordinateSets P X (P.oldOrder n + m) hm).fine := by
    rw [hX.fine_stageCoordinateSets]
    exact mem_map_of_mem _ hb
  have H := h𝔫.minimiserHyp_stageLocalSeq hX hL (m + 1)
  have h := (hX.isPartOfStep_stageLocalSeq hL 𝔫 hm).bondCells_subset_of_mem_fine
    H.two_mul_L_le H.hasCollar hb'
  simp only [Site.cast_cast_symm] at h
  refine ⟨Scales.bondsMeeting_mono ?_ h.1, h.2⟩
  have (l) (hl : m + 1 ≤ l) : (hX.stageLocalSeq hL 𝔫 (m + 1)).Ω (P.oldOrder n + m) ⊆
      (hX.stageLocalSeq hL 𝔫 l).Ω (P.oldOrder n + m) := by
    induction l, hl using Nat.le_induction with
    | base => exact subset_rfl
    | succ l _ ih => exact ih.trans (hX.stageLocalSeq_Ω_subset_succ hL 𝔫 l _)
  exact this _ (by omega)

/-- **The averages of the configuration of the last stage near the old region** (Core,
`prop:wilson-local-complex`, Step 1, by `eq:comparison` and `lem:distance`(ii)): there are
`C₁ ≥ 1`, `ϱ` and `c₀ > 0`, depending on the numbers `K` and `Kd` only, with the following
property.  Let `M_c ≥ ϱ`, let the data at the real centre `Z` be regular with the constant `a ≤ c₀`,
and let the data `W` of the last stage be `e^{iB̂}` times those of the centre on the bonds of
the layers of `𝒮^X_N`, with `B̂` in `𝔤^c`, `‖B̂‖ ≤ β a_i` at the bonds of the layer `i` with an
end in `Λ_X`, and `‖B̂‖ ≤ β a_n` at all bonds, `9 β a_n ≤ a`.  Then at the bonds of `𝖻(D_j)`,
`h ≤ j < n`, the average `M^j(c^{(N)}_X)` is `e^{iY}` times that of the centre with `Y` in `𝔤^c` and
`‖Y‖ ≤ C₁ β a_j` for `j < n₀`, `‖Y‖ ≤ C₁ β a_n` for all `j`. -/
theorem HasSupportMovedMinimiser.exists_complexAverage_pairMinimiser_eq [ConnectedSpace G.carrier]
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ C₁ ϱ c₀ : ℝ, 1 ≤ C₁ ∧ 0 < c₀ ∧ ∀ {eMc : ℕ}, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ϱ ≤ (L : ℝ) ^ eMc → ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P.toOperationParams X}
        {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG} {a : ℝ}, 0 ≤ a → a ≤ c₀ →
      hX.IsRegularCentre hL 𝔫 Kd a Z → ∀ {W : ComplexData N C.toScales} {β : ℝ}, 0 ≤ β →
      9 * (β * C.spacing n) ≤ a →
      (∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi)
        (Z.data.toComplex i) (β * C.spacing n) (W i)) →
      (∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi ∩
          C.bondsMeeting i hi (ℓ.treatedBox P.toOperationParams X))
        (Z.data.toComplex i) (β * C.spacing i) (W i)) →
      ∀ {j : ℕ} (hj : j < n), P.oldOrder n ≤ j → ∀ b ∈ ℓ.stageFineBonds P.toOperationParams X j hj,
        ∃ Y ∈ G.lieC, ‖Y‖ ≤ C₁ * (β * C.spacing (if j < P.baseOrder C n then j else n)) ∧
        C.complexAverage j (hj.trans_le ℓ.ord_le).le (hX.pairMinimiser hL 𝔫 Z P.depth W) b.1 b.2 =
          expU (Complex.I • Y) * C.complexAverage j (hj.trans_le ℓ.ord_le).le
            (Z.field P.depth).toConfig b.1 b.2 := by
  obtain ⟨δ, C₀, C₃, ϱ, c₁, hδ, hC₀, hC₃, hc₁, hcomp⟩ := hK.exists_isComplexComparisonMove Kd
  obtain ⟨C₂, hC₂e⟩ : ∃ C₂, C₂ = 8 * C₀ * summationC1 L (1 / 2) (δ / 2) := ⟨_, rfl⟩
  have hC₂ : 0 ≤ C₂ := hC₂e ▸ mul_nonneg (by positivity) (summationC1_nonneg _ _ _)
  obtain ⟨c₂, A, hc₂, hA, havg⟩ := DomainSeq.exists_complexAverage_gauge_moveC_eq (N := N) hG L
  have hB₃ : 0 < K.B₃ := K.B₃_pos
  have ha₁v := K.a₁v_pos
  have hCd' : 0 < Kd.Cd' := by linarith [Kd.one_add_four_mul_Cd_le, Kd.one_le_Cd]
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = C₂ * L ^ 2 + C₃ * (C₂ * L ^ 3) := ⟨_, rfl⟩
  have hq₀ : 0 ≤ q := by rw [hq]; positivity
  refine ⟨A * q + 1, max ϱ (max (Real.log L * (2 / δ)) (summationR1 L (1 / 2) (δ / 2))),
    min (min c₁ (K.a₁v / Kd.Cd')) (min (c₂ / K.B₃) (min (c₂ / (q + 1)) 1)),
    le_add_of_nonneg_left (by positivity), by positivity, ?_⟩
  intro eMc hMc hϱ C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX Z a ha hac hZ W β hβ hβa hW hWΛ j hj hhj b hb
  simp only [le_min_iff] at hac
  obtain ⟨⟨hac₁, hac₂⟩, hac₃, hac₄, hac₅⟩ := hac
  rw [le_div_iff₀' hCd'] at hac₂
  rw [le_div_iff₀' hB₃] at hac₃
  rw [le_div_iff₀' (by positivity)] at hac₄
  simp only [max_le_iff] at hϱ
  obtain ⟨hϱ₁, hϱ₂, hr1⟩ := hϱ
  have hL₁ : (1 : ℝ) ≤ L := by
    rw [← h𝔫.L_eq]
    exact_mod_cast C.L_pos
  have hdepth : P.oldOrder n + P.depth = n := Nat.sub_add_cancel hX.isActive.depth_lt.le
  have H := h𝔫.minimiserHyp_stageLocalSeq hX hL P.depth
  have hsn := C.spacing_pos n
  have hsj := C.spacing_pos j
  have hreg := hZ.isRegularData P.depth hdepth.le
  have hcen := hS.isRegularCentre_stageCentre hMc h𝔫 h𝔱 ha hac₂ hZ (m := P.depth) hdepth.le
  have hreal : hX.realLabelData hL 𝔫 Z.data Z.coord P.depth = Z.data :=
    hX.realLabelData_of_not_lt hL 𝔫 (by omega)
  have hregU : SupportField.restrict (ℓ.componentSupport X) (Z.field P.depth) ∈
      regularFields (hX.stageLocalSeq hL 𝔫 P.depth) _ hG (K.B₃ * a) := by
    rw [hZ.restrict_field P.depth hdepth.le]
    exact h𝔫.realLabelConfig_mem_regularFields ha (by
      nlinarith [Kd.one_le_Cd, Kd.one_add_four_mul_Cd_le]) hreg
  -- the rows of the data
  set D := hX.stageLocalSeq hL 𝔫 P.depth with hD
  have hs₀ : 0 ≤ β * C.spacing n := by positivity
  have hlog2 : β * C.spacing n < Real.log 2 := by
    linarith [Real.log_two_gt_d9, hac₅]
  have hmem := ComplexData.layerRows_toLayer_mem_rowPolydiscC (D := D) hs₀ hlog2 hW
  have hdata : retainedBackgroundMovedData
      ((hX.realLabelData hL 𝔫 Z.data Z.coord P.depth).toLayer D)
      (layerRows (W.toLayer D) (Z.data.toComplex.toLayer D)) = W.toLayer D := funext fun c ↦ by
    rw [hreal]
    exact expU_I_smul_layerRows_mul (((hW _ c.2.1).norm_mul_inv_sub_one_le (by linarith)
      (D.mem_layerBonds_lbondSite c)).trans_lt (by linarith))
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  have hRM : (C.L : ℝ) ^ eMc ≤ ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) := by
    rw [h𝔫.eMc_eq]
    push_cast
    linarith [show (0 : ℝ) ≤ (C.L : ℝ) ^ eMc by positivity]
  set c₀ := hX.stageCentre hL 𝔫 Z P.depth with hc₀
  rw [h𝔫.a₀v_eq, h𝔫.a₁v_eq] at hcen
  obtain ⟨F, w, hF⟩ := hcomp (D := D)
    (h𝔫.fits h𝔫.eMc_eq.ge (by norm_num) _) (hϱ₁.trans hRM) (h𝔫.stageSupport hX hL P.depth) hac₁
    le_rfl le_rfl hs₀ (by linarith) hcen hreg hZ.radius_eq hZ.bound_eq hreg
    (fun c ↦ (congrArg (fun u : GLN ↦ ‖(u : Mat) - 1‖) (mul_inv_cancel _)).trans_le (by simp)) _
    hmem
  rw [hdata] at hF
  -- the minimiser at the data of the centre is the field of the centre on `X ∩ W⁺`
  obtain ⟨U₁, hU₁⟩ : ∃ U₁, U₁ = SupportField.extend 1 (axialMinimiser hr D
      (h𝔫.stageSupport hX hL P.depth).sites hG (TransportRule.mean C.toScales hr hG) K.a₀v K.a₁v
      (hX.realLabelData hL 𝔫 Z.data Z.coord P.depth)) := ⟨_, rfl⟩
  rw [← hU₁] at hF
  have hU₁r : SupportField.restrict (ℓ.componentSupport X) U₁ =
      SupportField.restrict (ℓ.componentSupport X) (Z.field P.depth) := by
    rw [hU₁]
    exact (SupportField.restrict_extend _ _).trans hcen.restrict_field.symm
  -- the rows seen from the neighbourhood of `Z''_n`
  have hlogδ : Real.log C.L ≤ δ / 2 * ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ two_pos]
    rw [mul_div, div_le_iff₀ hδ] at hϱ₂
    nlinarith
  have hgrow (x : Site C.size) (hx : x ∈ ℓ.reducedRegion P.toOperationParams X n) :=
    hX.rowGrowthLE_layerRows hL 𝔫 H.two_mul_L_le (by positivity : 0 ≤ δ / 2) hlogδ hβ hlog2 hW hWΛ
      (subset_siteNbhd _ (C.L ^ n) hx)
  -- the bounds of the move at rows of growth `δ/2`
  have hRM₁ : C.L ≤ 27 * C.L ^ 𝔫.cubeTest.eMc := by have := H.two_mul_L_le; omega
  have hsize {x : Site C.size} {β' : ℝ} (hβ' : 0 ≤ β') (h : D.RowGrowthLE _ (δ / 2) β' _) :=
    hC₂e ▸ hF.size_le_of_rowGrowthLE (x := x) hδ hC₀ hRM₁ (hr1.trans hRM) hβ' h
  have hgauge {x : Site C.size} {β' : ℝ} (hβ' : 0 ≤ β') (h : D.RowGrowthLE _ (δ / 2) β' _) :=
    hC₂e ▸ hF.norm_gauge_sub_one_le_of_rowGrowthLE (x := x) hδ hC₀ hC₃ hRM₁ (hr1.trans hRM) hβ' h
  -- the blocks of `b` lie in `X ∩ W⁺`, and `b` meets `Ω_j`
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hhj
  obtain ⟨hbΩ, hbX⟩ := h𝔫.bondCells_subset_of_mem_stageFineBonds hX hL hj hb
  -- the bounds on the blocks of `b`
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = β * C.spacing (if P.oldOrder n + m < P.baseOrder C n then
    P.oldOrder n + m else n) := ⟨_, rfl⟩
  rw [← hτ]
  have hτ₀ : 0 ≤ τ := hτ ▸ mul_nonneg hβ (C.spacing_pos _).le
  have hτn : τ ≤ β * C.spacing n := hτ ▸ mul_le_mul_of_nonneg_left
    (C.spacing_monotone (by split_ifs <;> omega)) hβ
  have hbounds : C.NormLeOnBlocks (hj.trans_le ℓ.ord_le).le b (((C.spacing 0 : ℝ) : ℂ) • F)
      (C₂ * C.L ^ 2 * τ) ∧ ∀ x ∈ C.bondCells (hj.trans_le ℓ.ord_le).le b,
        ‖((w x : GLN) : Mat) - 1‖ ≤ C₃ * (C₂ * C.L ^ 3) * τ := by
    by_cases hj' : P.oldOrder n + m < P.baseOrder C n
    · -- below `n₀` the blocks lie in `Z''_{j+2}`
      rw [ite_eq_left hj'] at hτ
      subst hτ
      have hcell := hX.bondCells_subset_reducedRegion_of_mem_stageFineBonds hhj hj hj' hb
      have hn₀ := hX.isActive.baseOrder_add_one_lt
      have hcell' := hcell.trans (hX.reducedRegion_mono (hhj.trans (by omega))
        (by omega : P.oldOrder n + m + 2 ≤ n))
      have hβx (x) : 0 ≤ (C.L : ℝ) ^ 2 * β * C.spacing (D.toDomSeq.sc x) := by
        have := C.spacing_pos (D.toDomSeq.sc x)
        positivity
      refine ⟨Scales.normLeOnBlocks_spacing_smul_iff.2 fun μ x hx _ ↦ ?_, fun x hx ↦ ?_⟩
      · have hs := C.spacing_pos (D.toDomSeq.sc x)
        have hFn : ‖F μ x‖ ≤ C₂ * C.L ^ 2 * β :=
          le_of_mul_le_mul_left ((mul_norm_le_comparisonFieldSize _ _ hs.le x μ).trans
            ((hsize (hβx x) (hgrow x (hcell' hx))).trans_eq (by ring))) hs
        have := mul_le_mul_of_nonneg_left hFn hsj.le
        linarith
      · have hsc : D.toDomSeq.sc x ≤ P.oldOrder n + m + 1 := D.sc_le_of_notMem fun h ↦ by
          have hxX := hX.reducedRegion_subset_unionSites _ (hcell hx)
          have hxΩ := (hX.stageLocalSeq_depth_Ω hL 𝔫 (by omega)).subset h
          exact (Label.mem_reducedΩ_iff_of_mem_unionSites (by omega) hxX).1 (mem_inter.1 hxΩ).1
            (hcell hx)
        have hsp : C.spacing (D.toDomSeq.sc x) ≤ C.L * C.spacing (P.oldOrder n + m) :=
          (C.spacing_monotone hsc).trans_eq (C.spacing_succ _)
        refine (hgauge (hβx x) (hgrow x (hcell' hx))).trans ?_
        calc C₃ * (C₂ * (C.L ^ 2 * β * C.spacing (D.toDomSeq.sc x)))
            ≤ C₃ * (C₂ * (C.L ^ 2 * β * (C.L * C.spacing (P.oldOrder n + m)))) := by gcongr
          _ = _ := by ring
    · -- everywhere the rows are at most `β a_n`
      rw [ite_eq_right hj'] at hτ
      subst hτ
      have hg (x) := D.rowGrowthLE_of_le_spacing H.two_mul_L_le (half_pos hδ).le hlogδ le_rfl hs₀
        (fun c ↦ ((norm_le_pi_norm _ c).trans hmem.2).trans (by rw [zero_mul, zero_add])) x
      simp only [mul_zero, zero_mul, zero_add] at hg
      have hL₂ := one_le_pow₀ (n := 2) hL₁
      have hL₃ := one_le_pow₀ (n := 3) hL₁
      refine ⟨Scales.normLeOnBlocks_spacing_smul_iff.2 fun μ x hx hx' ↦
        (Scales.normLeOnBlocks_spacing_smul_iff.1 (D.normLeOnBlocks_of_mem_bondsMeeting
          H.two_mul_L_le (H := F) (fun μ x ↦ (mul_norm_le_comparisonFieldSize _ _
            (C.spacing_pos _).le x μ).trans (hsize hs₀ (hg x))) _ hbΩ) μ x hx hx').trans ?_,
        fun x _ ↦ (hgauge hs₀ (hg x)).trans ?_⟩
      · calc (C.L : ℝ) * (C₂ * (β * C.spacing n)) = C₂ * (β * C.spacing n) * C.L := by ring
          _ ≤ C₂ * (β * C.spacing n) * C.L ^ 2 := by gcongr; nlinarith
          _ = _ := by ring
      · calc C₃ * (C₂ * (β * C.spacing n)) ≤ C₃ * (C₂ * (β * C.spacing n)) * C.L ^ 3 :=
              le_mul_of_one_le_right (by positivity) hL₃
          _ = _ := by ring
  have hts : C₂ * C.L ^ 2 * τ + C₃ * (C₂ * C.L ^ 3) * τ = q * τ := by rw [hq]; ring
  obtain ⟨-, Y, hY, hYn, hYe⟩ := havg (S := C.toScales) rfl
    (by have := C.eM₂_add_two_le; have := C.eM_le_mT; omega) D H.two_mul_L_le
    (mul_nonneg hB₃.le ha) hac₃ (U₀ := U₁)
    (hU₁r ▸ hregU) (by positivity) (by positivity) (by rw [hts]; nlinarith) hF.mem_lieC
    hF.gauge_mem_complexified (hj.trans_le ℓ.ord_le).le hbΩ hbX hbounds.1 hbounds.2
  rw [hts] at hYn
  refine ⟨Y, hY, hYn.trans ?_, ?_⟩
  · linarith
  · rw [← Scales.complexAverage_congr (U := U₁.toConfig) (U' := (Z.field P.depth).toConfig)
      fun c hc ↦ congrArg Subtype.val (congrFun hU₁r ⟨c, bondsIn_mono hbX hc⟩)]
    refine Eq.trans (Scales.complexAverage_congr fun c hc ↦ ?_) hYe
    rw [Label.IsSmallOld.pairMinimiser, Label.IsSmallOld.complexLocalMinimiser]
    exact hF.eq_gauge_moveC c (bondsIn_mono hbX hc)

/-- **The data of the stages near the old region at zero coordinates** (Core,
`prop:wilson-local-complex`, Step 1): there are `C₁ ≥ 1` and `ϱ`, depending on the numbers `K` and
`Kd` only, and for `M_c ≥ ϱ` numbers `K_⋄ ≥ 1`, `c₀ > 0` and for every `a > 0` with `2a ≤ c₀` a
number `c_⋄ > 0`, chosen before the lattice, the label and the fields, with the following property.
Let the data at the real centre `Z` be regular with the constant `2a` at every stage, and let `W` be
data of the last stage as in `HasSupportMovedMinimiser.exists_complexAverage_pairMinimiser_eq`, with
`K_⋄^N β a_n ≤ c_⋄`; let the coordinates of the centre be at most `β a_n`.  Then at the coordinates
`0` the data `𝖵^{(m)}_X` of every stage are on the bonds of the layers `e^{iY}` times those which
the recursion gives at the data of the centre, with `Y` in `𝔤^c`, `‖Y‖ ≤ C₁ β a_i` at a bond of the
layer `i < n₀` with an end in `Λ_X`, and `‖Y‖ ≤ C₁ β a_n` at all bonds. -/
theorem HasSupportMovedMinimiser.exists_pairLabelData_zero_eq [ConnectedSpace G.carrier]
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ C₁ ϱ : ℝ, 1 ≤ C₁ ∧ ∀ {eMc : ℕ}, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc →
      ∃ Kc c₀ : ℝ, 1 ≤ Kc ∧ 0 < c₀ ∧ ∀ a : ℝ, 0 < a → 2 * a ≤ c₀ → ∃ c : ℝ, 0 < c ∧
      ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P.toOperationParams X}
        {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG},
      hX.IsRegularCentre hL 𝔫 Kd (2 * a) Z → ∀ {W : ComplexData N C.toScales} {β : ℝ}, 0 < β →
      Kc ^ P.depth * (β * C.spacing n) ≤ c →
      (∀ m hm, ‖Z.coord.toForms m hm‖ ≤ β * C.spacing n) →
      (∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi)
        (Z.data.toComplex i) (β * C.spacing n) (W i)) →
      (∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi ∩
          C.bondsMeeting i hi (ℓ.treatedBox P.toOperationParams X))
        (Z.data.toComplex i) (β * C.spacing i) (W i)) →
      ∀ m ≤ P.depth, ∀ i (hi : i ≤ C.k), ∀ b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi,
        ∃ Y ∈ G.lieC, ‖Y‖ ≤ C₁ * (β * C.spacing n) ∧
          (i < P.baseOrder C n → b ∈ C.bondsMeeting i hi (ℓ.treatedBox P.toOperationParams X) →
            ‖Y‖ ≤ C₁ * (β * C.spacing i)) ∧
          hX.pairLabelData hL 𝔫 Z W (fun _ _ ↦ 0) m i b.1 b.2 = expU (Complex.I • Y) *
            hX.pairLabelData hL 𝔫 Z Z.data.toComplex (fun _ _ ↦ 0) m i b.1 b.2 := by
  obtain ⟨C₁, ϱ, c₁, hC₁, hc₁, havg⟩ := hS.exists_complexAverage_pairMinimiser_eq hK
  refine ⟨C₁, ϱ, hC₁, fun {eMc} hMc hϱ ↦ ?_⟩
  obtain ⟨Kc, c₂, hKc, hc₂, hzero⟩ := hS.exists_pairLabelConfig_zero_eq
  replace hzero := @hzero eMc hMc
  have hCd' : 0 < Kd.Cd' := by linarith [Kd.one_add_four_mul_Cd_le, Kd.one_le_Cd]
  have ha₁v := K.a₁v_pos
  refine ⟨Kc, min c₂ (min c₁ (K.a₁v / Kd.Cd')), hKc, by positivity, fun a ha hac ↦ ?_⟩
  simp only [le_min_iff] at hac
  obtain ⟨hac₂, hac₁, hacK⟩ := hac
  rw [le_div_iff₀' hCd'] at hacK
  obtain ⟨c, hc, hzero⟩ := hzero a ha hac₂
  refine ⟨min c (2 * a / 9), by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX Z hZ W β hβ hβc hZc hW hWΛ m hm
  obtain ⟨hβc, hβa⟩ := le_min_iff.1 hβc
  have hy : 0 < β * C.spacing n := mul_pos hβ (C.spacing_pos n)
  have hyy : β * C.spacing n ≤ Kc ^ P.depth * (β * C.spacing n) :=
    le_mul_of_one_le_left hy.le (one_le_pow₀ hKc)
  have hdepth : P.oldOrder n + P.depth = n := Nat.sub_add_cancel hX.isActive.depth_lt.le
  have hbg := hS.isBackgroundCentre hMc h𝔫 (by positivity : 0 ≤ 2 * a) hacK hZ
  have hself : hX.pairMinimiser hL 𝔫 Z P.depth Z.data.toComplex =
      (Z.field P.depth).toConfig := by
    have h := hbg.pairMinimiser_toComplex (m := P.depth) hdepth.le
    rwa [hX.realLabelData_of_not_lt hL 𝔫 (by omega)] at h
  have hZW i (hi : i ≤ C.k) : G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi)
      (Z.data.toComplex i) (β * C.spacing n) (Z.data.toComplex i) := fun b _ ↦
    ⟨0, (G.lieCSubmodule hG).zero_mem, by rw [norm_zero]; exact hy.le, by simp⟩
  have hdat {U : ComplexData N C.toScales} (hU : ∀ i (hi : i ≤ C.k), G.IsMoveOn
      ((hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi) (Z.data.toComplex i) (β * C.spacing n)
      (U i)) {m : ℕ} (hm : P.oldOrder n + m < n)
      {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))}
      (hb : b ∈ ℓ.stageFineBonds P.toOperationParams X (P.oldOrder n + m) hm) :
      hX.pairLabelData hL 𝔫 Z U (fun _ _ ↦ 0) m (P.oldOrder n + m) b.1 b.2 =
        C.complexAverage (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le
          (hX.pairMinimiser hL 𝔫 Z P.depth U) b.1 b.2 := by
    have : NeZero (C.L * C.cellNum (P.oldOrder n + m + 1)) := ⟨by
      have := C.three_le_cellNum_succ (hm.trans_le ℓ.ord_le); have := C.L_pos; positivity⟩
    rw [hX.pairLabelData_apply_of_mem hL 𝔫 Z hm hb, linearisedMove_zero, Config.cast_apply_cast]
    refine Scales.complexAverage_congr fun c hc ↦
      hzero h𝔫 h𝔱 hZ hy hβc hZc hU (m + 1) (by omega) c (bondsIn_mono
        ((h𝔫.bondCells_subset_of_mem_stageFineBonds hX hL hm hb).2.trans
          (ℓ.componentSupport_subset X)) hc)
  have hsc := C.spacing_monotone
  induction hm using Nat.decreasingInduction with
  | self =>
    intro i hi b hb
    rw [hX.pairLabelData_of_not_lt hL 𝔫 Z (by omega), hX.pairLabelData_of_not_lt hL 𝔫 Z (by omega)]
    have hle {x : ℝ} (hx : 0 ≤ x) : x ≤ C₁ * x := le_mul_of_one_le_left hx hC₁
    have hin := DomainSeq.le_of_mem_layerBonds (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hb
    have hin' := mul_le_mul_of_nonneg_left (hsc hin) hβ.le
    have hi₀ := mul_pos hβ (C.spacing_pos i)
    by_cases hbΛ : b ∈ C.bondsMeeting i hi (ℓ.treatedBox P.toOperationParams X)
    · obtain ⟨Y, hY, hYn, hYe⟩ := hWΛ i hi b (mem_inter.2 ⟨hb, hbΛ⟩)
      exact ⟨Y, hY, (hYn.trans hin').trans (hle hy.le), fun _ _ ↦ hYn.trans (hle hi₀.le), hYe⟩
    · obtain ⟨Y, hY, hYn, hYe⟩ := hW i hi b hb
      exact ⟨Y, hY, hYn.trans (hle hy.le), fun _ h ↦ absurd h hbΛ, hYe⟩
  | of_succ m hm ih =>
    intro i hi b hb
    have hm' : P.oldOrder n + m < n := by omega
    by_cases h' : ∃ e : i = P.oldOrder n + m, (b.1, b.2.cast (congrArg C.cellNum e)) ∈
        ℓ.stageFineBonds P.toOperationParams X (P.oldOrder n + m) hm'
    · obtain ⟨rfl, hbf⟩ := h'
      replace hbf : b ∈ ℓ.stageFineBonds P.toOperationParams X (P.oldOrder n + m) hm' := hbf
      obtain ⟨Y, hY, hYn, hYe⟩ := havg hMc hϱ h𝔫 h𝔱 (by positivity) hac₁ hZ hβ.le (by linarith) hW
        hWΛ hm' (Nat.le_add_right _ _) b hbf
      refine ⟨Y, hY, hYn.trans ?_, fun h₀ _ ↦ by rwa [ite_eq_left h₀] at hYn,
        by rw [hdat hW hm' hbf, hdat hZW hm' hbf, hself, hYe]⟩
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hsc (by split_ifs <;> omega))
        hβ.le) (by linarith)
    · rw [not_exists] at h'
      obtain ⟨hb', e⟩ := hX.pairLabelData_apply_of_notMem hL Z W (fun _ _ ↦ 0) hm' hb h'
      obtain ⟨Y, hY, hYn, hYΛ, hYe⟩ := ih i hi b hb'
      exact ⟨Y, hY, hYn, hYΛ, by rw [e, hYe,
        (hX.pairLabelData_apply_of_notMem hL Z Z.data.toComplex _ hm' hb h').2]⟩

end CoreLean.WilsonLoop
