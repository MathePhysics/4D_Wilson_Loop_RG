module

public import CoreLean.WilsonLoop.Core.StageOuterRows

/-!
# Two small moves next to `𝒲₂`

Core, the proof of `prop:third-configuration`, "The second configuration on `Y₁^∼`" and "The other bonds": let a configuration be a small move of the trivial one next to the surface of `𝒲₂` in a component `X`, `(e^{ia₀T₁})^{κ₁}`, as the third configuration and that of the last stage of `X` are.  The second configuration has this
form too, by `lem:second-pair-frame`.  So their averages differ there by the sizes of the two moves after the transformation `κ₁ṽk₂⁻¹`, which is close to `1` at the points of the determining set.

* `Label.IsSmallOld.siteNbhd_subset_thirdSurfaceSites`: the sites next to `𝒲₂` lie in the region of `prop:third-inside`.
* `Label.AreSmallOld.exists_near_secondConfig`: **the transformation and the averages next to `𝒲₂`**.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator CoreLean.WilsonLoop.Label

noncomputable section

namespace CoreLean.WilsonLoop.Label

open Blocks CubeGrid LatticeKappa SmallFieldBlocks

/-- **The sites next to `𝒲₂`** (Core, `prop:third-inside`, the set `K₂`): the sites within `15a_h` of a site outside `W_h^{∼2}` and within `9M_c a_h` of it lie in the region next to the surface. -/
theorem IsSmallOld.siteNbhd_subset_thirdSurfaceSites {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) {eMc : ℕ} (heMc : eMc + 2 ≤ C.eM) {x : Site C.size} (hx : x ∉ ℓ.oldNbhd X (P.oldOrder n) 2)
    (hx' : x ∈ siteNbhd (ℓ.oldNbhd X (P.oldOrder n) 2) (9 * C.L ^ eMc * C.L ^ P.oldOrder n)) : siteNbhd {x} (15 * C.L ^ P.oldOrder n) ⊆ ℓ.thirdSurfaceSites P X 2 := by
  intro x₁ hx₁
  obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 hx'
  obtain ⟨x₂, hx₂, hd⟩ := mem_siteNbhd.1 hx₁
  rw [mem_singleton.1 hx₂] at hd
  obtain ⟨p, hp⟩ : ∃ p, p = C.L ^ eMc * C.L ^ P.oldOrder n := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) := ⟨_, rfl⟩
  have hp₁ : C.L ^ P.oldOrder n ≤ p := hp ▸ Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)
  have hp₀ : 0 < C.L ^ P.oldOrder n := pow_pos C.L_pos _
  have hσp : 48 * p + 1 ≤ σ := by
    have h₁ : C.L ^ 3 * p ≤ σ := by
      calc C.L ^ 3 * p = C.L ^ (eMc + 2) * 1 * C.L ^ (P.oldOrder n + 1) := by rw [hp]; ring
        _ ≤ σ := by
          rw [hσ]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right C.L_pos heMc) (pow_pos C.L_pos _))
    have h₂ : 49 ≤ C.L ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left hL 3)
    have h₃ := Nat.mul_le_mul_right p h₂
    omega
  rw [mul_assoc, ← hp] at hxw
  -- the distance to the complement of the region
  have key {y : Site C.size} (hy : y ∉ ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1) : σ ≤ 2 * dinf x₁ y ∧ y ≠ x₁ := by
    have h : σ ≤ dinf x₁ y + 24 * p := by
      by_cases hy₃ : y ∈ ℓ.oldNbhd X (P.oldOrder n) 3
      · have hy₁ : y ∈ ℓ.oldNbhd X (P.oldOrder n) 1 := by_contra fun h ↦ hy (mem_sdiff.2 ⟨hy₃, h⟩)
        have h₁ := distGE_oldNbhd hX.oldOrder_lt 1 1 y hy₁ x (mem_compl.2 hx)
        rw [one_mul, ← hσ, dinf_comm] at h₁
        have h₂ := dinf_triangle x x₁ y
        rw [dinf_comm x x₁] at h₂
        omega
      · have h₁ := distGE_oldNbhd hX.oldOrder_lt 2 1 w hw y (mem_compl.2 hy₃)
        rw [one_mul, ← hσ] at h₁
        have h₂ := dinf_triangle w x y
        have h₃ := dinf_triangle x x₁ y
        rw [dinf_comm w x] at h₂
        rw [dinf_comm x x₁] at h₃
        omega
    refine ⟨by omega, fun e ↦ ?_⟩
    rw [e, dinf_self] at h
    omega
  refine mem_filter.2 ⟨by_contra fun h ↦ (key h).2 rfl, fun y hy ↦ hσ ▸ (key hy).1⟩

/-- **A site of a component next to `𝒲₂` is next to the old region of this component** (Core, `eq:chain-regions`). -/
theorem AreSmallOld.mem_siteNbhd_oldNbhd {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) {eMc : ℕ} (heMc : eMc + 2 ≤ C.eM) {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) {x : Site C.size}
    (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X) (hx' : x ∈ siteNbhd (ℓ.chainNbhd P 𝒳 2) (9 * C.L ^ eMc * C.L ^ P.oldOrder n)) : x ∈ siteNbhd (ℓ.oldNbhd X (P.oldOrder n) 2) (9 * C.L ^ eMc * C.L ^ P.oldOrder n) := by
  obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 hx'
  refine mem_siteNbhd.2 ⟨w, ?_, hxw⟩
  -- `x` lies in the treated box of `X`, and so does `w`
  have hx₃ : x ∈ ℓ.oldNbhd X (P.oldOrder n) 3 := (h𝒳.mem_chainNbhd_iff_of_mem_unionSites hX (by norm_num) hx).1 (h𝒳.siteNbhd_chainNbhd_subset_chainNbhd hL heMc (mem_siteNbhd.2 ⟨w, hw, by rwa [← mul_assoc]⟩))
  have hwX : w ∈ (C.pi n ℓ.ord_le).unionSites X := by
    by_contra h
    have h₁ := (h𝒳 X hX).distGE_treatedBox_compl x ((h𝒳 X hX).oldNbhd_oldOrder_three_subset_treatedBox hx₃) w (mem_compl.2 h)
    have h₂ : 9 * C.L ^ eMc * C.L ^ P.oldOrder n ≤ 9 * (C.M * C.R n * C.L ^ n) := by
      rw [mul_assoc]
      refine Nat.mul_le_mul_left _ (Nat.mul_le_mul ((Nat.pow_le_pow_right C.L_pos (by omega)).trans (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _))) (Nat.pow_le_pow_right C.L_pos (P.oldOrder_le n)))
    have h₃ : 0 < C.M * C.R n * C.L ^ n := Nat.mul_pos (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)) (pow_pos C.L_pos _)
    omega
  exact (h𝒳.mem_chainNbhd_iff_of_mem_unionSites hX (by norm_num) hwX).1 hw

namespace AreSmallOld

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The transformation and the averages next to `𝒲₂`** (Core, the proof of `prop:third-configuration`, "The second configuration on `Y₁^∼`" and "The other bonds"): there are `c > 0` and `K ≥ 0`, depending on `G`, `L` and `c_g` only, with the following property.  Let `U₁ = (e^{ia₀T₁})^{κ₁}` be a small move of `1` of the
size `s ≤ m` on the sites of the component `X` outside `𝒲₂` and within `9M_c a_h` of it, let `c₂ = (e^{ia₀𝔶₂}W₀)^{k₂}` be the second configuration with the outputs of its link and its frame, whose number at the surface is at most `m`, and let the sources of the link be at most `q` next to `𝒲₂`, with `m ≤ c` and `s + q ≤ c`.  Then
`g_s = κ₁ṽk₂⁻¹` is `e^{iλ}` with `λ` in `𝔤^c`, `‖λ‖ ≤ K(s + q)`, at the points of the determining set in `X ∖ 𝒲₂` within `5M_c a_h` of `𝒲₂`, and on the bonds of the scales `i < h` with both ends there the average of `U₁` is `e^{iY}` times that of `c₂` transformed by `g_s`, with `‖Y‖ ≤ K(a_i/a_h)m`. -/
theorem exists_near_secondConfig (hG : G.LieInput) (L : ℕ) (cg : ℝ) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {ν : FlowNumbers}
      {X Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx}, X ∈ 𝒳 → X ⊆ Y₂ → Cubes.IsUnionOfComponents 𝒳 Y₂ → ∀ {Wp : Finset (Site C.size)} {U₁ : Config N C.size} {Z : ℓ.ChainCentre G} {Zr₂ : MinimiserCentre G C.toScales} {χ₂ θ : Site C.size → ℝ} {A : ℓ.ChainArguments N} {J : LinkArgument N C.toScales} {B : FlowBase N C.toScales}
      {𝔄 A₀ 𝒜 y₂ T₁ : Form1 N C.size} {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales} {Cfl Cl e ϑcol ϑf ϑ β β' Kf t τ₀ ς s₂ sh s q m : ℝ} {Cβ : ℝ → ℝ} {υ g₂ h k₂ v κ₁ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      -- the second configuration, its link and its frame
      h𝒳.IsSecondConfig hL 𝔫 ν Y Y₂ Z Wp Cfl Cl e 𝔄 A J y₂ k₂ → J.config = B.config → h𝒳.IsSecondPairFrame hL 𝔫 Y₂ Z.base v A₀ θ y₂ B β Kf t τ₀ ς s₂ sh →
      (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).IsChainLink n ((C.pi n ℓ.ord_le).unionSites Y₂) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl (SupportField.restrict _ Z.base) Zr₂ χ₂ τ₀ ϑ J 𝒜 E υ →
      (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).IsCollarFlow 𝔫.cubeTest.hG ν Cfl cg Cβ (SupportField.restrict _ Z.base) Zr₂ t τ₀ ⟨J.toFlowBase, 𝒜, E⟩ y₂ g₂ → (∀ x, v x ∈ G.carrier) →
      (∀ x ∈ ℓ.chainReducedRegion P.toOperationParams 𝒳, h x = v x) → (∀ x, k₂ x = h (bc (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D'.toDomSeq x) * υ (bc (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D'.toDomSeq x) * (g₂ x)⁻¹) →
      -- the small move of `1`
      IsSmallMoveOfOne G (P.oldOrder n) β' s (((C.pi n ℓ.ord_le).unionSites X ∩ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) (9 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n)) \ ℓ.chainNbhd P.toOperationParams 𝒳 2) U₁ T₁ κ₁ →
      s ≤ m → Kf * (sh + ς * (C.spacing (P.oldOrder n) / C.spacing n)) ≤ m → 0 ≤ m → m ≤ c → 0 ≤ q → s + q ≤ c →
      (∀ x ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y, bc (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D'.toDomSeq x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) (5 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n)) →
        (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).weightedUnitNorm ν.rate ((SupportField.restrict (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).X Z.base).extend 1).toConfig 𝒜 x +
          (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).dataNorm ν.rate E x ≤ q) →
      (∀ z ∈ (C.pi n ℓ.ord_le).unionSites X \ ℓ.chainNbhd P.toOperationParams 𝒳 2, z ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) (5 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n)) →
        bc (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).toDomSeq z = z → ∃ l ∈ G.lieC, ‖l‖ ≤ K * (s + q) ∧ κ₁ z * (k₂ z * (ℓ.secondFrameGauge P 𝒳 Y₂ v z)⁻¹)⁻¹ = expU (Complex.I • l)) ∧
      ∀ i (hi : i ≤ C.k), i < P.oldOrder n → ∀ b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X \ ℓ.chainNbhd P.toOperationParams 𝒳 2), b ∈ C.bondsWithin i hi (siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) (5 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n))) →
        ∃ l ∈ G.lieC, ‖l‖ ≤ K * (C.spacing i / C.spacing (P.oldOrder n) * m) ∧ C.complexAverages U₁ i b.1 b.2 = expU (Complex.I • l) *
          (C.complexAverages (h𝒳.secondConfig 𝔫.toBoundaryParams hL Wp ((C.pi n ℓ.ord_le).unionSites Y₂) ((C.pi n ℓ.ord_le).unionSites Y) Z A) i).gauge (fun y ↦ κ₁ ((C.cells i hi).centre y) * (k₂ ((C.cells i hi).centre y) * (ℓ.secondFrameGauge P 𝒳 Y₂ v ((C.cells i hi).centre y))⁻¹)⁻¹) b.1 b.2 := by
  obtain ⟨c₁, K₁, hc₁, hK₁, H₁⟩ := exists_averages_surface (G := G) hG L
  obtain ⟨c₂, K₂, hc₂, hK₂, H₂⟩ := exists_surfaceGauge_eq_expU G cg
  refine ⟨min c₁ c₂, max K₁ K₂, lt_min hc₁ hc₂, hK₁.trans (le_max_left _ _), ?_⟩
  intro C hCL n ℓ P 𝒳 h𝒳 hL 𝔫 ν X Y Y₂ hX hXY hY Wp U₁ Z Zr₂ χ₂ θ A J B 𝔄 A₀ 𝒜 y₂ T₁ E Cfl Cl e ϑcol ϑf ϑ β β' Kf t τ₀ ς s₂ sh s q m Cβ υ g₂ h k₂ v κ₁ hsec hJ hfr hlink hflow hv hh hk hsurf hsm hfm hm hmc hq hsq hsrc
  have hXs := unionSites_mono hXY
  have h59 : 5 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n) ≤ 9 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_right _ (by norm_num)
  refine ⟨fun z hz hzn hbc ↦ ?_, fun i hi hih b hb hbn ↦ ?_⟩
  · obtain ⟨hzX, hzO⟩ := mem_sdiff.1 hz
    have hT := mem_sdiff.2 ⟨mem_inter.2 ⟨hzX, siteNbhd_mono subset_rfl h59 hzn⟩, hzO⟩
    have hz₃ : z ∈ ℓ.oldNbhd X (P.oldOrder n) 3 := (h𝒳.mem_chainNbhd_iff_of_mem_unionSites hX (by norm_num) hzX).1 (h𝒳.siteNbhd_chainNbhd_subset_chainNbhd hL 𝔫.eMc_add_two_le (siteNbhd_mono subset_rfl (Nat.mul_le_mul_right _ (by norm_num : 5 ≤ 9)) hzn))
    have hzR : z ∈ ℓ.chainReducedRegion P.toOperationParams 𝒳 := h𝒳.chainNbhd_three_subset_chainReducedRegion (mem_chainNbhd.2 ⟨X, hX, hz₃⟩)
    have hbc' : bc (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D'.toDomSeq z = z := hbc
    obtain ⟨l, hl, hln, e⟩ := H₂ hX hXY hY hlink hflow hv (h := h) (k₂ := k₂) (κ₁ := κ₁) (mem_inter.2 ⟨mem_sdiff.2 ⟨hXs hzX, hzO⟩, h𝒳.bodyDomain_sdiff_chainNbhd_subset hX (k := 0) (by norm_num) (mem_sdiff.2 ⟨unionSites_subset_bodyDomain (hzX), hzO⟩)⟩) hz₃ hbc' (hh z hzR) (by rw [hk, hbc']) (hsurf.gauge_mem _ hT) (hsurf.norm_sub_one_le _ hT) hq (hsq.trans (min_le_right _ _))
      fun x hx e ↦ hsrc x hx (e ▸ hzn)
    have hs : 0 ≤ s := (norm_nonneg _).trans (hsurf.norm_sub_one_le _ hT)
    exact ⟨l, hl, hln.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg hs hq)), e⟩
  · obtain ⟨hb₁, hb₂⟩ := Scales.mem_bondsWithin.1 hb
    obtain ⟨hn₁, hn₂⟩ := Scales.mem_bondsWithin.1 hbn
    have hin : i ≤ n := hih.le.trans (P.oldOrder_le n)
    -- the blocks of the bond
    have hcX : C.bondCells hi b ⊆ (C.pi n ℓ.ord_le).unionSites X := C.bondCells_subset hi ((isUnion_unionSites X).of_dvd ((Scales.cells_side_dvd_cells hi ℓ.ord_le hin).trans (C.cells_side_dvd_pi ℓ.ord_le))) (mem_sdiff.1 hb₁).1 (mem_sdiff.1 hb₂).1
    have hcO : C.bondCells hi b ⊆ (ℓ.chainNbhd P.toOperationParams 𝒳 2)ᶜ := by
      have hun : (C.cells i hi).IsUnion (ℓ.chainNbhd P.toOperationParams 𝒳 2) := IsUnion.biUnion fun X' hX' ↦ (isUnion_oldNbhd (h𝒳 X' hX').oldOrder_lt 2).of_dvd (by
        rw [C.cells_side i hi, CubeSystem.r_side]
        exact (pow_dvd_pow C.L (by omega : i ≤ P.oldOrder n + 1)).trans (dvd_mul_left _ _))
      exact C.bondCells_subset hi hun.compl (mem_compl.2 (mem_sdiff.1 hb₁).2) (mem_compl.2 (mem_sdiff.1 hb₂).2)
    have hcn : C.bondCells hi b ⊆ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) (9 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n) := fun x hx ↦ by
      obtain ⟨w, hw, hd⟩ := mem_siteNbhd.1 hn₁
      have h₁ := C.dinf_centre_le_of_mem_bondCells hx (.inl rfl)
      have h₂ := dinf_triangle x ((C.cells i hi).centre b.2) w
      have h₃ : C.L ^ i ≤ C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n := (Nat.pow_le_pow_right C.L_pos hih.le).trans (Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _))
      refine mem_siteNbhd.2 ⟨w, hw, ?_⟩
      rw [mul_assoc]
      omega
    obtain ⟨l, hl, hln, e⟩ := H₁ hCL hsec hJ hfr hsurf hsm hfm hm (hmc.trans (min_le_left _ _)) hi hih.le b (fun x hx ↦ mem_sdiff.2 ⟨mem_inter.2 ⟨hcX hx, hcn hx⟩, mem_compl.1 (hcO hx)⟩) (fun x hx ↦ mem_inter.2 ⟨mem_sdiff.2 ⟨hXs (hcX hx), mem_compl.1 (hcO hx)⟩, h𝒳.bodyDomain_sdiff_chainNbhd_subset hX (k := 0) (by norm_num) (mem_sdiff.2 ⟨unionSites_subset_bodyDomain (hcX hx), mem_compl.1 (hcO hx)⟩)⟩) hcn
    exact ⟨l, hl, hln.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (div_nonneg (C.spacing_pos _).le (C.spacing_pos _).le) hm)), e⟩

end AreSmallOld

end CoreLean.WilsonLoop.Label

end
