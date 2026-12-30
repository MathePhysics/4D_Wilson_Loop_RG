module

public import CoreLean.WilsonLoop.Core.SecondPairExists
public import CoreLean.WilsonLoop.Core.SurfaceAverages
public import CoreLean.WilsonLoop.Core.ThirdOuterDomains
public import CoreLean.WilsonLoop.Core.ThirdSurfaceConfig

/-!
# The averages of the second and the third configuration next to `𝒲₂`

Core, the proof of `prop:third-configuration`, "The other bonds" and case (2) next to `𝒲₂`.  Within `9M_c a_h` of `𝒲₂` both configurations are transforms of small moves of the trivial configuration: `c₁ = (e^{ia₀T₁})^{κ₁}` by `prop:third-inside`, and
`c₂ = (e^{ia₀𝔞''})^{k₂ṽ⁻¹}` by `lem:second-pair-frame`, where the field `U'` of the frame is trivial.  So the averages of `c₁` on a bond of a layer `i ≤ h` are those of `c₂`, transformed by `κ₁ṽk₂⁻¹`, times `e^{iY}` with `Y` of the size `a_i/a_h` times
the sizes of `T₁` and `𝔞''`.

* `Label.AreSmallOld.exists_averages_thirdConfig_surface`: **the averages next to the surface**.
* `Label.AreSmallOld.bc_outerSeqOn_of_mem_layerBonds`: the points of the determining set next to the surface.
* `Label.AreSmallOld.exists_surfaceGauge_eq_expU`: **the transformation `κ₁ṽk₂⁻¹` is close to `1`**.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid LatticeKappa SmallFieldBlocks

namespace Label.AreSmallOld

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The averages next to `𝒲₂`** (Core, the proof of `prop:third-configuration`, "The other bonds"): there are `c > 0` and `K ≥ 0`, depending on `G` and `L` only, with the following property.  Let `c₂ = (e^{ia₀𝔶₂}W₀)^{k₂}` be the second configuration, with the frame `ṽ`, `𝔞''` of
`lem:second-pair-frame`, whose number at the surface is `K_f(s_h + ςa_h/a_n) ≤ m`, and let the third configuration be `c₁ = (e^{ia₀T₁})^{κ₁}` on the bonds in `T`, with `T₁` and `κ₁ - 1` of the size `s ≤ m`, for `m ≤ c`.  If the blocks of a bond `b` of a layer `i ≤ h` lie in `T`, in
`Y₂ ∖ 𝒲₂` and within `9M_c a_h` of `𝒲₂`, then the average of `c₁` on `b` is `e^{iY}` times that of `c₂` transformed by `κ₁ṽk₂⁻¹`, with `Y` in `𝔤^c` and `‖Y‖ ≤ K (a_i/a_h) m`. -/
theorem exists_averages_thirdConfig_surface (hG : G.LieInput) (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {ν : FlowNumbers}
      {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {Y₁ Wp T : Finset (Site C.size)} {Z : ℓ.ChainCentre G} {A : ℓ.ChainArguments N} {J : LinkArgument N C.toScales} {B : FlowBase N C.toScales} {Cfl Cl e β β' Kf t τ₀ ς s₂ sh s m : ℝ} {𝔄 A₀ y₂ T₁ : Form1 N C.size}
      {θ : Site C.size → ℝ} {v k₂ κ₁ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      h𝒳.IsSecondConfig hL 𝔫 ν Y Y₂ Z Wp Cfl Cl e 𝔄 A J y₂ k₂ → J.config = B.config → h𝒳.IsSecondPairFrame hL 𝔫 Y₂ Z.base v A₀ θ y₂ B β Kf t τ₀ ς s₂ sh →
      IsSmallMoveOfOne G (P.oldOrder n) β' s T (h𝒳.thirdConfig 𝔫.toBoundaryParams hL Wp Y₁ ((C.pi n ℓ.ord_le).unionSites Y₂) ((C.pi n ℓ.ord_le).unionSites Y) Z A) T₁ κ₁ →
      s ≤ m → Kf * (sh + ς * (C.spacing (P.oldOrder n) / C.spacing n)) ≤ m → 0 ≤ m → m ≤ c →
      ∀ {i : ℕ} (hi : i ≤ C.k), i ≤ P.oldOrder n → ∀ b : Fin 4 × Site (C.cellNum i), C.bondCells hi b ⊆ T → C.bondCells hi b ⊆ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y →
      C.bondCells hi b ⊆ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) (9 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n) →
      ∃ X ∈ G.lieC, ‖X‖ ≤ K * (C.spacing i / C.spacing (P.oldOrder n) * m) ∧
        C.complexAverages (h𝒳.thirdConfig 𝔫.toBoundaryParams hL Wp Y₁ ((C.pi n ℓ.ord_le).unionSites Y₂) ((C.pi n ℓ.ord_le).unionSites Y) Z A) i b.1 b.2 = expU (Complex.I • X) *
          (C.complexAverages (h𝒳.secondConfig 𝔫.toBoundaryParams hL Wp ((C.pi n ℓ.ord_le).unionSites Y₂) ((C.pi n ℓ.ord_le).unionSites Y) Z A) i).gauge
            (fun y ↦ κ₁ ((C.cells i hi).centre y) * (k₂ ((C.cells i hi).centre y) * (ℓ.secondFrameGauge P 𝒳 Y₂ v ((C.cells i hi).centre y))⁻¹)⁻¹) b.1 b.2 := by
  obtain ⟨c, K, hc, hK, H⟩ := Scales.exists_complexAverage_eq_of_gauge_expMul_one hG G.isClosed_mats (h := max 1 ((L - 1) / 2)) (le_max_left _ _)
  refine ⟨min c (1 / 4), K, by positivity, hK, ?_⟩
  intro C hCL n ℓ P 𝒳 h𝒳 hL 𝔫 ν Y Y₂ Y₁ Wp T Z A J B Cfl Cl e β β' Kf t τ₀ ς s₂ sh s m 𝔄 A₀ y₂ T₁ θ v k₂ κ₁ hsec hJ hfr hsurf hsm hfm hm hmc i hi hih b hbT hbY hbn
  obtain ⟨hmc₁, hmc₂⟩ := le_min_iff.1 hmc
  have ha := C.spacing_pos (P.oldOrder n)
  have hai := C.spacing_pos i
  have hq : C.spacing i / C.spacing (P.oldOrder n) ≤ 1 := (div_le_one ha).2 (C.toScales.spacing_monotone hih)
  have hrad : C.blockRadius = max 1 ((L - 1) / 2) := by
    subst hCL
    have h : 1 ≤ (C.L - 1) / 2 := by omega
    exact (max_eq_right h).symm
  have hκ := hsurf.norm_sub_one_le _ (hbT (C.centre_mem_bondCells_left hi b))
  -- a bound in the unit `a_h` is one in the unit `a_i`
  have hunit {M : Matrix (Fin N) (Fin N) ℂ} (h : C.spacing (P.oldOrder n) * ‖M‖ ≤ m) : C.spacing i * ‖M‖ ≤ C.spacing i / C.spacing (P.oldOrder n) * m := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    linarith only [mul_le_mul_of_nonneg_left h hai.le]
  rw [Scales.complexAverages_of_le _ hi, Scales.complexAverages_of_le _ hi]
  refine H (S := C.toScales) hrad C.two_le_mT (F₁ := T₁) (u₁ := κ₁) (F₂ := ℓ.secondFrameForm P 𝒳 Y₂ θ v y₂ B.form A₀) (u₂ := fun x ↦ k₂ x * (ℓ.secondFrameGauge P 𝒳 Y₂ v x)⁻¹) ((mul_le_of_le_one_left hm hq).trans hmc₁)
    (fun d hd ↦ hsurf.eqOn d (bondsIn_mono hbT hd)) (fun d hd ↦ ?_) (fun d hd ↦ ⟨hsurf.form_mem _ (bondsIn_mono hbT hd), hunit ?_⟩)
    (fun d hd ↦ ⟨hfr.form_mem _ (bondsIn_mono hbY hd), hunit ?_⟩) (by positivity) (hsurf.gauge_mem _ (hbT (C.centre_mem_bondCells_left hi b))) fun X ↦ ?_
  · -- the second configuration in the frame
    have hdY := bondsIn_mono hbY hd
    have h₁ := hsec.eq_gauge d hdY
    have h₂ := hfr.gauge_eq d hdY
    rw [hJ] at h₁
    simp only [expMul, hfr.field_eq_one d hdY (hbn (mem_bondsIn.1 hd).1), mul_one] at h₂
    refine h₁.trans ?_
    simp only [Config.gauge, expMul, Pi.one_apply, mul_one] at h₂ ⊢
    rw [← h₂]
    group
  · exact ((mul_norm_le_unitNorm (U := 1) ha.le d.1).trans (hsurf.unitNorm_le _ (hbT (mem_bondsIn.1 hd).1))).trans hsm
  · have hx := (mem_bondsIn.1 hd).1
    exact ((mul_norm_le_unitNorm ha.le d.1).trans ((hfr.isUnitBoundAt _ (hbY hx) (hbn hx)).unitNorm_le _ (by simp [Transports.d1_self]))).trans hfm
  · have h := (norm_Ad_mul_le_two (G := G) (w := κ₁ ((C.cells i hi).centre b.2)) (g := 1) ((hκ.trans hsm).trans hmc₂) G.carrier.one_mem X).1
    rw [mul_one] at h
    linarith only [h, norm_nonneg X]

/-- **The points of the determining set of the third link next to `𝒲₂` belong to that of the second** (Core, the proof of `prop:third-configuration`): let `z` be the centre of an end of a bond of a layer of the refinement on `Y₁ ∖ 𝒲₂`, next to the surface of a component `X ⊆ Y₁` and
outside `𝒲₂`.  Then `z` is its own block centre for the refinement on `Y₂ ∖ 𝒲₂`. -/
theorem bc_outerSeqOn_of_mem_layerBonds {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳)
    {Y₁ Y₂ : Finset (Site C.size)} (hXY : (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁) {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi) {y : Site (C.cellNum i)} (hy : y = b.2 ∨ y = b.2 + unit _ b.1)
    (hz : (C.cells i hi).centre y ∈ ℓ.thirdSurfaceSites P.toOperationParams X 2) (hzO : (C.cells i hi).centre y ∈ ℓ.chainOuterRegion P.toOperationParams 𝒳) :
    bc (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).toDomSeq ((C.cells i hi).centre y) = (C.cells i hi).centre y := by
  obtain ⟨z, hzz⟩ : ∃ z, z = (C.cells i hi).centre y := ⟨_, rfl⟩
  rw [← hzz] at hz hzO ⊢
  have hnot : z ∉ (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).Ω (i + 1) := by
    obtain ⟨-, h₁, h₂⟩ := (DomainSeq.mem_layerBonds _).1 hb
    rcases hy with rfl | rfl
    exacts [hzz ▸ h₁, hzz ▸ h₂]
  refine bc_eq_self_of_inLat _ (inLat_of_le (DomainSeq.sc_le_of_notMem fun h ↦ hnot ?_) (hzz ▸ CubeGrid.inLat_centre (C.cells_side i hi) y))
  -- the layers of the old sequence and of the label at `z`
  obtain ⟨h₃, h₁⟩ := mem_sdiff.1 (mem_filter.1 hz).1
  have hcut := DomainSeq.localisedSeq_Ω_subset _ h
  have hold : z ∈ ℓ.chainOldΩ P.toOperationParams 𝒳 (i + 1) := cutΩ_subset _ hcut
  have hi₁ : i + 1 ≤ P.oldOrder n := by
    by_contra h'
    refine disjoint_left.1 h𝒳.disjoint_chainCollar_chainOldΩ (mem_chainCollar.2 ⟨mem_chainNbhd.2 ⟨X, hX, h₃⟩, fun h ↦ mem_compl.1 hzO (chainNbhd_mono (by norm_num) h)⟩) ?_
    exact DomainSeq.Ω_anti (h𝒳.chainOldSeq hL) (by omega) hold
  have hin := mem_sdiff.1 (thirdSurfaceSites_two_subset hz)
  have hlab := DomainSeq.Ω_anti _ hi₁ (((h𝒳 X hX).hasOldLayers_labelSeqOn hL 𝔫 hXY).mem z hin.1 hin.2)
  refine mem_inter.2 ⟨?_, (mem_inter.1 hlab).2⟩
  have hcut' : z ∈ cutΩ C.toScales _ _ (ℓ.chainOldΩ P.toOperationParams 𝒳) _ _ _ (i + 1) := hcut
  change z ∈ cutΩ C.toScales _ _ ℓ.Ω _ _ _ (i + 1)
  rw [cutΩ_of_le hi₁] at hcut' ⊢
  exact mem_inter.2 ⟨(mem_inter.1 hlab).1, (mem_inter.1 hcut').2⟩

/-- **The transformation next to `𝒲₂` is close to `1`** (Core, the proof of `prop:third-configuration`, "The second configuration on `Y₁^∼`" and (iii)): there are `c > 0` and `K ≥ 0`, depending on `G` and `c_g` only, with the following property.  Let `z ∈ Y₂ ∖ 𝒲₂` be a point of the
determining set of the second link in `W_h^{∼3}`, for a component `X ⊆ Y₂`, let the sources of the second link on the block of `z` be at most `q` and `‖κ₁(z) - 1‖ ≤ s`, for `s + q ≤ c`.  Then `κ₁ṽk₂⁻¹ = e^{iλ}` at `z` with `λ` in `𝔤^c` and `‖λ‖ ≤ K(s + q)`. -/
theorem exists_surfaceGauge_eq_expU (G : GaugeGroup N) [CompactSpace G.carrier] (cg : ℝ) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {ν : FlowNumbers} {X Y₂ : Finset (C.pi n ℓ.ord_le).Idx},
      X ∈ 𝒳 → X ⊆ Y₂ → Cubes.IsUnionOfComponents 𝒳 Y₂ → ∀ {Z : ℓ.ChainCentre G} {Zr₂ : MinimiserCentre G C.toScales} {χ₂ : Site C.size → ℝ} {J : LinkArgument N C.toScales} {𝒜 y₂ : Form1 N C.size} {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}
      {Cfl Cl ϑcol ϑf ϑ t τ₀ s q : ℝ} {Cβ : ℝ → ℝ} {υ g₂ h k₂ v κ₁ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).IsChainLink n ((C.pi n ℓ.ord_le).unionSites Y₂) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl (SupportField.restrict _ Z.base) Zr₂ χ₂ τ₀ ϑ J 𝒜 E υ →
      (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).IsCollarFlow 𝔫.cubeTest.hG ν Cfl cg Cβ (SupportField.restrict _ Z.base) Zr₂ t τ₀ ⟨J.toFlowBase, 𝒜, E⟩ y₂ g₂ → (∀ x, v x ∈ G.carrier) →
      ∀ {z : Site C.size}, z ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y → z ∈ ℓ.oldNbhd X (P.oldOrder n) 3 → bc (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D'.toDomSeq z = z →
      h z = v z → k₂ z = h z * υ z * (g₂ z)⁻¹ → κ₁ z ∈ G.complexified ⊔ G.carrier → ‖(κ₁ z : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ s → 0 ≤ q → s + q ≤ c →
      (∀ x ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y, bc (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D'.toDomSeq x = z →
        (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).weightedUnitNorm ν.rate ((SupportField.restrict (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).X Z.base).extend 1).toConfig 𝒜 x +
          (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).dataNorm ν.rate E x ≤ q) →
      ∃ l ∈ G.lieC, ‖l‖ ≤ K * (s + q) ∧ κ₁ z * (k₂ z * (ℓ.secondFrameGauge P 𝒳 Y₂ v z)⁻¹)⁻¹ = expU (Complex.I • l) := by
  obtain ⟨r₀, hr₀, hr₀', H⟩ := G.exists_isMoveOn_of_mem_sup
  refine ⟨r₀ / (2 * (|cg| + 1)), 4 * (|cg| + 1), by positivity, by positivity, ?_⟩
  intro C n ℓ P 𝒳 h𝒳 hL 𝔫 ν X Y₂ hX hXY hY Z Zr₂ χ₂ J 𝒜 y₂ E Cfl Cl ϑcol ϑf ϑ t τ₀ s q Cβ υ g₂ h k₂ v κ₁ hlink hflow hv z hzY hz hbc hh hk hκ hκn hq hsq hsrc
  have hs : 0 ≤ s := (norm_nonneg _).trans hκn
  have hbox := (h𝒳 X hX).oldNbhd_oldOrder_three_subset_treatedBox hz
  -- `υ = 1`: no boundary bond ends at `z`
  have hυ : υ z = 1 := by
    have h₁ := hlink.factor_eq_one z hzY
    rw [hbc] at h₁
    have hend {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).boundaryBonds n ((C.pi n ℓ.ord_le).unionSites Y₂) i hi) {y : Site (C.cellNum i)}
        (hy : y = b.2 ∨ y = b.2 + unit _ b.1) : (C.cells i hi).centre y ≠ z := fun e ↦ by
      have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds (DomainSeq.localisedSeq_Ω_of_lt (heMc_le := le_rfl) (hR := le_rfl) n.lt_succ_self) (mem_sdiff.1 (mem_inter.1 hb).1).1
      have hle := Nat.pow_le_pow_right C.L_pos hin
      have hyb : (C.cells i hi).centre y ∈ C.bondCells hi b := by
        rcases hy with rfl | rfl
        exacts [C.centre_mem_bondCells_left hi b, C.centre_mem_bondCells_right hi b]
      have hd {y'} (hy' : y' = b.2 ∨ y' = b.2 + unit _ b.1) : dinf z ((C.cells i hi).centre y') ≤ 2 * C.L ^ n := by
        rw [← e]
        exact ((C.dinf_centre_le_of_mem_bondCells hyb hy').trans (by omega : _ ≤ 2 * C.L ^ i)).trans (by omega)
      have hfar {y'} (hy' : y' = b.2 ∨ y' = b.2 + unit _ b.1) := notMem_boundarySites_of_dinf_le (h𝒳 := h𝒳) (𝔟 := 𝔫.toBoundaryParams) (hL := hL) hY (mem_treatedBoxRegion.2 ⟨X, hX, hbox⟩)
        (unionSites_mono hXY ((h𝒳 X hX).treatedBox_subset_unionSites hbox)) (hd hy')
      exact (Scales.mem_bondsMeeting.1 (mem_inter.1 hb).2).elim (hfar (.inl rfl)) (hfar (.inr rfl))
    exact h₁ fun i hi b hb ↦ ⟨hend hb (.inl rfl), hend hb (.inr rfl)⟩
  -- the transformation of the flow
  have hg : ‖(g₂ z : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ |cg| * q := by
    have h₁ := hflow.norm_gauge_sub_one_le z hzY q fun x hx e ↦ hsrc x hx (e.trans hbc)
    have h₂ : J.gauge z = 1 := hbc ▸ hlink.isFlowArgument.isFlowBase.gauge_bc z hzY
    rw [show FlowBase.gauge (FlowArgument.toFlowBase ⟨J.toFlowBase, 𝒜, E⟩) z = 1 from h₂, inv_one, mul_one, hbc] at h₁
    have h₃ := (div_le_one (C.spacing_pos _)).2 ((h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).spacingAt_le z)
    refine h₁.trans (mul_le_mul_of_nonneg_right ?_ hq)
    exact (mul_le_mul_of_nonneg_right (le_abs_self cg) (div_nonneg (C.spacing_pos _).le (C.spacing_pos _).le)).trans (mul_le_of_le_one_right (abs_nonneg cg) h₃)
  have e : κ₁ z * (k₂ z * (ℓ.secondFrameGauge P 𝒳 Y₂ v z)⁻¹)⁻¹ = κ₁ z * (v z * g₂ z * (v z)⁻¹) := by
    rw [hk, hh, hυ, secondFrameGauge_of_mem hX hXY hbox]
    group
  have hw : ‖((v z * g₂ z * (v z)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ |cg| * q := (LatticePaths.norm_conj_sub_one' (G.unitary _ (hv z))).trans_le hg
  have hsum : (|cg| + 1) * (s + q) ≤ r₀ / 2 := by
    have := (le_div_iff₀ (by positivity)).1 hsq
    linarith
  have hcq : |cg| * q ≤ 1 := by
    have h₁ : |cg| * q ≤ (|cg| + 1) * (s + q) := mul_le_mul (by linarith) (by linarith) hq (by positivity)
    linarith
  have hprod : ‖((κ₁ z * (v z * g₂ z * (v z)⁻¹) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 2 * ((|cg| + 1) * (s + q)) := by
    obtain ⟨w, hw'⟩ : ∃ w, w = v z * g₂ z * (v z)⁻¹ := ⟨_, rfl⟩
    rw [← hw'] at hw ⊢
    have h₁ : ((κ₁ z * w : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1 = ((κ₁ z : Matrix (Fin N) (Fin N) ℂ) - 1) * ((w : Matrix (Fin N) (Fin N) ℂ) - 1) + ((κ₁ z : Matrix (Fin N) (Fin N) ℂ) - 1) + ((w : Matrix (Fin N) (Fin N) ℂ) - 1) := by
      rw [Units.val_mul]
      noncomm_ring
    have h₂ := mul_le_mul hκn (hw.trans hcq) (norm_nonneg _) hs
    have h₃ := norm_mul_le ((κ₁ z : Matrix (Fin N) (Fin N) ℂ) - 1) ((w : Matrix (Fin N) (Fin N) ℂ) - 1)
    have h₄ := norm_add₃_le (a := ((κ₁ z : Matrix (Fin N) (Fin N) ℂ) - 1) * ((w : Matrix (Fin N) (Fin N) ℂ) - 1)) (b := (κ₁ z : Matrix (Fin N) (Fin N) ℂ) - 1) (c := (w : Matrix (Fin N) (Fin N) ℂ) - 1)
    have h₅ := mul_nonneg (abs_nonneg cg) hs
    have h₆ := mul_nonneg (abs_nonneg cg) hq
    rw [h₁]
    linarith only [h₂, h₃, h₄, h₅, h₆, hw, hκn, hq]
  have hmem : κ₁ z * (v z * g₂ z * (v z)⁻¹) ∈ G.complexified ⊔ G.carrier := by
    have hv' := (le_sup_right : G.carrier ≤ G.complexified ⊔ G.carrier) (hv z)
    exact mul_mem hκ (mul_mem (mul_mem hv' ((le_sup_left : G.complexified ≤ _) (hflow.gauge_mem z hzY))) (inv_mem hv'))
  obtain ⟨l, hl, hln, e'⟩ := H (m := 1) (T := {(0, 0)}) (V := 1) (W := fun _ _ ↦ κ₁ z * (v z * g₂ z * (v z)⁻¹)) (ϑ := 2 * ((|cg| + 1) * (s + q))) (by positivity) (by linarith) (fun b _ ↦ by simpa using hmem) (fun b _ ↦ by simpa using hprod) (0, 0)
    (mem_singleton_self _)
  refine ⟨l, hl, hln.trans (le_of_eq (by ring)), ?_⟩
  rw [e]
  simpa using e'

end Label.AreSmallOld

end CoreLean.WilsonLoop

end
