module

public import CoreLean.WilsonLoop.Core.CutSourceRegion
public import CoreLean.WilsonLoop.Core.FlowStateBase
public import CoreLean.WilsonLoop.Core.PointFamily
public import CoreLean.WilsonLoop.Core.SecondTransform

/-!
# The transformation of the second link on its whole domain

Core, `eq:second-pair-frame`, `prop:second-configuration`, `eq:link-bounds`: the transformation `k₂ = hυg₂⁻¹` of the second link conjugates with a factor of at most `16` on the whole domain `(Y₂ ∖ 𝒲₂) ∩ W'` of the link, and next to `𝒲₂` it is the gauge `ṽ` of the boxes.

## Main statements

* `Label.AreSmallOld.IsSecondOutput.norm_boundaryFactor_sub_one_le`: the bound of the boundary factor `υ`.
* `Label.AreSmallOld.IsSecondOutput.norm_Ad_gauge_le`: the factor `16`.
* `Label.AreSmallOld.IsSecondOutput.gauge_eq_secondFrameGauge`: `k₂ = ṽ` next to `𝒲₂`.

## References

* Core, `eq:second-pair-frame`, `lem:second-pair-frame`, `prop:second-configuration`, `lem:chain-link`, `lem:reduced-regions`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Blocks Label SequenceIndex SmallFieldBlocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}

variable {ν : FlowNumbers} {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {Zr₂ : MinimiserCentre G C.toScales} {Z : ℓ.ChainCentre G} {Wp : Finset (Site C.size)} {Cfl Cl er C₂₈ ϑcol ϑf ϑ cg t τ₀ ς : ℝ} {Cβ : ℝ → ℝ} {B : FlowBase N C.toScales} {𝔄 A₀ y₃ y₂ 𝒜 : Form1 N C.size}
  {A : ℓ.ChainArguments N} {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)} {v u₀ k₃ h υ g₂ k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {θ χ₂ : Site C.size → ℝ} {J : LinkArgument N C.toScales} {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The third neighbourhood of the old region of a component in `Y₂` is far from the complement of `Y₂`** (Core, `lem:reduced-regions`): five layers of cubes of `𝗋_n` lie between them. -/
theorem seven_mul_lt_dinf_of_mem_oldNbhd (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L) {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hXY : X ⊆ Y₂) {x w : Site C.size} (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) 3) (hw : w ∉ (C.pi n ℓ.ord_le).unionSites Y₂) :
    7 * (C.L ^ 𝔟.eMc * C.L ^ n) + 3 * C.L ^ n < dinf x w := by
  have hLp : 0 < C.L := C.L_pos
  have h₁ : 5 * (C.M * C.R n * C.L ^ n) ≤ dinf x w - 1 := hX.distGE_oldNbhd_three_compl x hx w (mem_compl.2 fun hw' ↦ hw (CubeGrid.unionSites_mono hXY (componentInterior_subset X hw')))
  have h₂ : C.L ^ (𝔟.eMc + 2) ≤ C.M := Nat.pow_le_pow_right hLp 𝔟.eMc_add_two_le
  have h₃ : 1 ≤ C.R n := Nat.pow_pos hLp
  have h₄ : 28 * 28 * C.L ^ 𝔟.eMc ≤ C.L ^ (𝔟.eMc + 2) := by
    rw [pow_add, pow_two, Nat.mul_comm (C.L ^ 𝔟.eMc)]
    exact Nat.mul_le_mul_right (C.L ^ 𝔟.eMc) (Nat.mul_le_mul hL hL)
  have h₅ : 1 ≤ C.L ^ 𝔟.eMc := Nat.pow_pos hLp
  have h₆ : 28 * 28 * C.L ^ 𝔟.eMc * C.L ^ n ≤ C.M * C.R n * C.L ^ n := Nat.mul_le_mul_right (C.L ^ n) ((h₄.trans h₂).trans (Nat.le_mul_of_pos_right C.M h₃))
  have h₇ : C.L ^ n ≤ C.L ^ 𝔟.eMc * C.L ^ n := Nat.le_mul_of_pos_left (C.L ^ n) h₅
  have h₈ : 0 < C.L ^ n := Nat.pow_pos hLp
  rw [Nat.mul_assoc (28 * 28)] at h₆
  omega

/-- **The boundary factor `υ` of the second link** (Core, `eq:link-bounds`, `lem:chain-link`): it is `1` far from the complement of `Y₂`, and near it `‖υ - 1‖ ≤ C_l(m + C₂₈ς + τ₀)`, if the boundary field `𝐇'₂` is at most `m` in the units of the layers within `7M_cL^n` of the complement of `Y₂`. -/
theorem IsSecondOutput.norm_boundaryFactor_sub_one_le (H : h𝒳.IsSecondOutput hL 𝔫 ν Y Y₂ Zr₂ Z Wp Cfl Cl er C₂₈ ϑcol ϑf ϑ cg Cβ t τ₀ ς B 𝔄 A h₀ v A₀ θ u₀ y₃ k₃ χ₂ J h 𝒜 E υ y₂ g₂ k₂) (hCl : 0 ≤ Cl) (hC₂₈ : 0 ≤ C₂₈ * ς) (hτ₀ : 0 ≤ τ₀) (hrate : 0 ≤ ν.rate) (hfl : J.fluctuation = y₃) (heMc : 1 ≤ 𝔫.toBoundaryParams.eMc) (hY : ∀ X ∈ 𝒳, (X ∩ Y₂).Nonempty → X ⊆ Y₂)
    (hYY : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆ (C.pi n ℓ.ord_le).unionSites Y) {m : ℝ} (hm : 0 ≤ m)
    (hout : ∀ z ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).plusSites, z ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₂)ᶜ (7 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n)) → unitNorm ((SupportField.restrict (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).X Z.base).extend 1).toConfig J.outer ((h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D.spacingAt z) z ≤ m) {x : Site C.size} (hx : x ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y) :
    ‖(υ (bc (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D'.toDomSeq x) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ Cl * (m + C₂₈ * ς + τ₀) := by
  have hsum : 0 ≤ m + C₂₈ * ς + τ₀ := add_nonneg (add_nonneg hm hC₂₈) hτ₀
  have hLp : 0 < C.L := C.L_pos
  by_cases hfar : ∀ w ∉ (C.pi n ℓ.ord_le).unionSites Y₂, 6 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n) + 3 * C.L ^ n < dinf x w
  · rw [boundaryFactor_eq_one H.chainLink hx hfar, Units.val_one, sub_self, norm_zero]
    exact mul_nonneg hCl hsum
  obtain ⟨w, hw, hxw⟩ : ∃ w ∉ (C.pi n ℓ.ord_le).unionSites Y₂, dinf x w ≤ 6 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n) + 3 * C.L ^ n := by
    push Not at hfar
    exact hfar
  refine H.chainLink.norm_factor_sub_one_le x hx (m + C₂₈ * ς + τ₀) fun z hzX hz ↦ ?_
  obtain ⟨D, hD⟩ : ∃ D : DomainSeq C.toScales C.eM C.eM_le_mT 27, D = (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D' : DomainSeq C.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.heMc 27, D' = (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D' := ⟨_, rfl⟩
  have hxT : x ∈ ((C.pi n ℓ.ord_le).unionSites Y₂ \ ℓ.chainNbhd P.toOperationParams 𝒳 2) ∩ ℓ.linkSupport := hx
  have hxY : x ∈ (C.pi n ℓ.ord_le).unionSites Y₂ := (mem_sdiff.1 (mem_inter.1 hxT).1).1
  have hxW : x ∈ ℓ.linkSupport := (mem_inter.1 hxT).2
  have hDΩ : D = h𝒳.chainOldSeq hL := hD
  have hsD : ∀ u : Site C.size, D.toDomSeq.sc u ≤ n := fun u ↦ DomainSeq.sc_le_of_notMem fun h ↦ by
    rw [hDΩ, h𝒳.chainOldSeq_Ω hL, chainOldΩ_of_gt n.lt_succ_self] at h
    exact notMem_empty u h
  have hsD' : ∀ u : Site C.size, D'.toDomSeq.sc u ≤ n := fun u ↦ hD' ▸ sc_secondSetting_le ((C.pi n ℓ.ord_le).unionSites Y₂) u
  have hle : ∀ u : Site C.size, D'.toDomSeq.sc u ≤ D.toDomSeq.sc u := fun u ↦ (D.toDomSeq.mem_iff u (D'.toDomSeq.sc u)).1 (D.mem_toDomSeq_Ω.2 (hD ▸ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Ω_subset (D'.toDomSeq.sc u) (hD' ▸ D'.mem_toDomSeq_Ω.1 (D'.toDomSeq.mem_sc u))))
  have hcell : (C.cells n ℓ.ord_le).IsUnion ((C.pi n ℓ.ord_le).unionSites Y₂) := isUnion_cells_unionSites ℓ Y₂
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Site C.size, y₀ = bc D'.toDomSeq x := ⟨_, rfl⟩
  have hzy : bc D.toDomSeq z = bc D.toDomSeq y₀ := by rw [hy₀, hD, hD']; exact hz
  have hy₀Y : y₀ ∈ (C.pi n ℓ.ord_le).unionSites Y₂ := hy₀ ▸ (DomainSeq.bc_toDomSeq_mem_iff ℓ.ord_le hcell (hsD' x)).2 hxY
  have hzY : z ∈ (C.pi n ℓ.ord_le).unionSites Y₂ := (DomainSeq.bc_toDomSeq_mem_iff ℓ.ord_le hcell (hsD z)).1 (hzy ▸ (DomainSeq.bc_toDomSeq_mem_iff ℓ.ord_le hcell (hsD y₀)).2 hy₀Y)
  -- the distances
  have hpow : ∀ {i : ℕ}, i ≤ n → C.L ^ i ≤ C.L ^ n := fun hi ↦ Nat.pow_le_pow_right hLp hi
  have h₁ : dinf x y₀ < C.L ^ n := hy₀ ▸ (dinf_bc_lt D'.toDomSeq x).trans_le (hpow (hsD' x))
  have h₂ : dinf y₀ (bc D.toDomSeq z) < C.L ^ n := hzy ▸ (dinf_bc_lt D.toDomSeq y₀).trans_le (hpow (hsD y₀))
  have h₃ : dinf z (bc D.toDomSeq z) < C.L ^ n := (dinf_bc_lt D.toDomSeq z).trans_le (hpow (hsD z))
  have hzw : dinf z w ≤ 6 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n) + 6 * C.L ^ n := by
    have t₁ : dinf z w ≤ dinf z (bc D.toDomSeq z) + dinf (bc D.toDomSeq z) w := dinf_triangle z (bc D.toDomSeq z) w
    have t₂ : dinf (bc D.toDomSeq z) w ≤ dinf (bc D.toDomSeq z) y₀ + dinf y₀ w := dinf_triangle (bc D.toDomSeq z) y₀ w
    have t₃ : dinf y₀ w ≤ dinf y₀ x + dinf x w := dinf_triangle y₀ x w
    have t₄ : dinf (bc D.toDomSeq z) y₀ = dinf y₀ (bc D.toDomSeq z) := dinf_comm (bc D.toDomSeq z) y₀
    have t₅ : dinf y₀ x = dinf x y₀ := dinf_comm y₀ x
    omega
  have hMc : 28 * C.L ^ n ≤ C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n := Nat.mul_le_mul_right (C.L ^ n) (hL.trans (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 heMc) C.L))
  have hz7 : dinf z w ≤ 7 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n) := by omega
  -- the site lies in the domain of the link
  have hzn : z ∉ ℓ.chainNbhd P.toOperationParams 𝒳 2 := fun hzn ↦ by
    obtain ⟨X, hX, hzX⟩ : ∃ X ∈ 𝒳, z ∈ ℓ.oldNbhd X (P.oldOrder n) 2 := mem_chainNbhd.1 hzn
    have hzX' : z ∈ (C.pi n ℓ.ord_le).unionSites X := (h𝒳 X hX).oldNbhd_subset_unionSites le_rfl (h𝒳 X hX).oldOrder_lt (by norm_num) hzX
    have hXY : X ⊆ Y₂ := hY X hX ⟨(C.pi n ℓ.ord_le).cubeOf z, mem_inter.2 ⟨CubeGrid.mem_unionSites.1 hzX', CubeGrid.mem_unionSites.1 hzY⟩⟩
    have h₄ : 7 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n) + 3 * C.L ^ n < dinf z w := seven_mul_lt_dinf_of_mem_oldNbhd 𝔫.toBoundaryParams hL (h𝒳 X hX) hXY (oldNbhd_mono (by norm_num) hzX) hw
    omega
  have hzW : z ∈ ℓ.linkSupport := by
    rcases Nat.eq_zero_or_pos (D.toDomSeq.sc z) with h₀ | h₀
    · have hsz : D.toDomSeq.sc y₀ = 0 := by rw [← sc_bc D.toDomSeq y₀, ← hzy, sc_bc, h₀]
      have hbcz : ∀ {E : DomSeq C.size} {u : Site C.size}, E.sc u = 0 → bc E u = u := fun {E u} hu ↦ bc_eq_self_of_inLat (S := E) (y := u) (by rw [hu]; exact fun σ ↦ ⟨(u σ).val, by simp⟩)
      have hsx : D'.toDomSeq.sc x = 0 := by
        rw [← sc_bc D'.toDomSeq x, ← hy₀]
        exact Nat.le_zero.1 (hsz ▸ hle y₀)
      have e₁ : y₀ = x := hy₀.trans (hbcz hsx)
      have e₂ : z = y₀ := (hbcz h₀).symm.trans (hzy.trans (hbcz hsz))
      rw [e₂, e₁]
      exact hxW
    · have h₄ : z ∈ D.Ω 1 := D.mem_toDomSeq_Ω.1 ((D.toDomSeq.mem_iff z 1).2 h₀)
      rw [hDΩ, h𝒳.chainOldSeq_Ω hL, h𝒳.chainOldΩ_one] at h₄
      exact ℓ.Ω_one_subset_linkSupport (h₀.trans_le (hsD z)) h₄
  have hzT : z ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y := mem_inter.2 ⟨mem_sdiff.2 ⟨hzY, hzn⟩, hzW⟩
  have b₁ : unitNorm ((SupportField.restrict (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).X Z.base).extend 1).toConfig J.outer ((h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D.spacingAt z) z ≤ m := hout z ((h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y_subset_plusSites hzT) (mem_siteNbhd.2 ⟨w, mem_compl.2 hw, hz7⟩)
  have b₂ : unitNorm ((SupportField.restrict (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).X Z.base).extend 1).toConfig J.fluctuation ((h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D.spacingAt z) z ≤ C₂₈ * ς := by
    rw [hfl]
    exact (LocalisedSetting.unitNorm_le_weightedUnitNorm (δ := ν.rate) hzT).trans (H.firstFrame.weightedUnitNorm_le hYY hrate hC₂₈ z)
  have b₃ : unitNorm ((SupportField.restrict (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).X Z.base).extend 1).toConfig J.form ((h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D.spacingAt z) z ≤ τ₀ := H.linkArgument.isFlowBase.isBaseRep.unitNorm_le z hzT
  exact add_le_add (add_le_add b₁ b₂) b₃

/-- **The transformation `k₂` is bounded on the domain of the second link** (Core, `eq:second-pair-frame`, `eq:link-bounds`, `eq:flow-closeness`): where the boundary factor `υ` is within `1/4` of `1`, `‖Ad_{k₂}^{±1}‖ ≤ 16`, with the factor `4` of the flow, `2` of `υ`, and `2` of the transformation `h` of the data. -/
theorem IsSecondOutput.norm_Ad_gauge_le (H : h𝒳.IsSecondOutput hL 𝔫 ν Y Y₂ Zr₂ Z Wp Cfl Cl er C₂₈ ϑcol ϑf ϑ cg Cβ t τ₀ ς B 𝔄 A h₀ v A₀ θ u₀ y₃ k₃ χ₂ J h 𝒜 E υ y₂ g₂ k₂) (hk₂ : ∀ x, k₂ x = h (bc (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D'.toDomSeq x) * υ (bc (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D'.toDomSeq x) * (g₂ x)⁻¹) (hCς : C₂₈ * ς ≤ 1 / 4) {x : Site C.size} (hx : x ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y) (hυ : ‖(υ (bc (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D'.toDomSeq x) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 1 / 4) (Q : Matrix (Fin N) (Fin N) ℂ) : ‖Ad (k₂ x) Q‖ ≤ 16 * ‖Q‖ ∧ ‖Ad (k₂ x)⁻¹ Q‖ ≤ 16 * ‖Q‖ := by
  obtain ⟨p, hp⟩ : ∃ p : Site C.size, p = bc (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D'.toDomSeq x := ⟨_, rfl⟩
  have hk : k₂ x = h p * υ p * (g₂ x)⁻¹ := hp ▸ hk₂ x
  have hυp : ‖(υ p : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 1 / 4 := hp ▸ hυ
  obtain ⟨w, -, hwn, hwe⟩ : ∃ w ∈ G.complexified, ‖(w : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ C₂₈ * ς ∧ h p = w * h𝒳.secondReference 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y) h₀ v p := hp ▸ H.source.transform (bc (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D'.toDomSeq x) (bc_secondSetting_mem hx)
  have hg (Z : Matrix (Fin N) (Fin N) ℂ) : ‖Ad (g₂ x) Z‖ ≤ 4 * ‖Z‖ ∧ ‖Ad (g₂ x)⁻¹ Z‖ ≤ 4 * ‖Z‖ := H.collarFlow.norm_Ad_le x hx Z
  have hu (Z : Matrix (Fin N) (Fin N) ℂ) : ‖Ad (υ p) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (υ p)⁻¹ Z‖ ≤ 2 * ‖Z‖ := norm_Ad_le_two_of_near hυp Z
  have hh (Z : Matrix (Fin N) (Fin N) ℂ) : ‖Ad (h p) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (h p)⁻¹ Z‖ ≤ 2 * ‖Z‖ := hwe ▸ norm_Ad_mul_le_two (hwn.trans hCς) (H.source.reference_mem p) Z
  constructor
  · rw [hk, Ad_mul, Ad_mul]
    linarith only [(hh (Ad (υ p) (Ad (g₂ x)⁻¹ Q))).1, (hu (Ad (g₂ x)⁻¹ Q)).1, (hg Q).2]
  · rw [hk, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, Ad_mul, Ad_mul]
    linarith only [(hg (Ad (υ p)⁻¹ (Ad (h p)⁻¹ Q))).1, (hu (Ad (h p)⁻¹ Q)).2, (hh Q).2]

/-- **Next to `𝒲₂` the transformation `k₂` is the gauge `ṽ` of the boxes** (Core, `eq:second-pair-frame`, `lem:second-pair-frame`): there the sites lie outside the first domain of the localised sequence and far from the complement of `Y₂`, so that `g₂ = υ = 1`, and `h` is the gauge `v`. -/
theorem IsSecondOutput.gauge_eq_secondFrameGauge (H : h𝒳.IsSecondOutput hL 𝔫 ν Y Y₂ Zr₂ Z Wp Cfl Cl er C₂₈ ϑcol ϑf ϑ cg Cβ t τ₀ ς B 𝔄 A h₀ v A₀ θ u₀ y₃ k₃ χ₂ J h 𝒜 E υ y₂ g₂ k₂) (hk₂ : ∀ x, k₂ x = h (bc (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D'.toDomSeq x) * υ (bc (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D'.toDomSeq x) * (g₂ x)⁻¹) (hM₁ : 0 < 𝔫.toBoundaryParams.M₁) (hY : ∀ X ∈ 𝒳, (X ∩ Y₂).Nonempty → X ⊆ Y₂) (hv : ∀ x ∈ ℓ.chainReducedRegion P.toOperationParams 𝒳, h x = v x) {x : Site C.size} (hx : x ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y)
    (hxW : x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) 1) : k₂ x = ℓ.secondFrameGauge P 𝒳 Y₂ v x := by
  have hxT : x ∈ ((C.pi n ℓ.ord_le).unionSites Y₂ \ ℓ.chainNbhd P.toOperationParams 𝒳 2) ∩ ℓ.linkSupport := hx
  have hxY : x ∈ (C.pi n ℓ.ord_le).unionSites Y₂ := (mem_sdiff.1 (mem_inter.1 hxT).1).1
  have hxn : x ∉ ℓ.chainNbhd P.toOperationParams 𝒳 2 := (mem_sdiff.1 (mem_inter.1 hxT).1).2
  obtain ⟨z, hz, hxz⟩ : ∃ z ∈ ℓ.chainNbhd P.toOperationParams 𝒳 2, dinf x z ≤ 1 := mem_siteNbhd.1 hxW
  obtain ⟨X, hX, hzX⟩ : ∃ X ∈ 𝒳, z ∈ ℓ.oldNbhd X (P.oldOrder n) 2 := mem_chainNbhd.1 hz
  have hXs : ℓ.IsSmallOld P.toOperationParams X := h𝒳 X hX
  have hLp : 0 < C.L := C.L_pos
  have hsep : ∀ j : ℕ, 0 < C.M * C.R j * C.L ^ j := fun j ↦ Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hLp) (Nat.pow_pos hLp)) (Nat.pow_pos hLp)
  -- the site lies in the third neighbourhood of the old region of its component
  have hx₃ : x ∈ ℓ.oldNbhd X (P.oldOrder n) 3 := by
    by_contra hx₃
    have h₁ : 1 * (C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1)) ≤ dinf z x - 1 := distGE_oldNbhd (ℓ := ℓ) (X := X) hXs.oldOrder_lt 2 1 z hzX x (mem_compl.2 hx₃)
    have h₂ : dinf z x ≤ 1 := (dinf_comm z x).trans_le hxz
    have h₃ : 0 < C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) := hsep (P.oldOrder n + 1)
    omega
  have hxX : x ∈ (C.pi n ℓ.ord_le).unionSites X := hXs.oldNbhd_subset_unionSites le_rfl hXs.oldOrder_lt (by norm_num) hx₃
  have hXY : X ⊆ Y₂ := hY X hX ⟨(C.pi n ℓ.ord_le).cubeOf x, mem_inter.2 ⟨CubeGrid.mem_unionSites.1 hxX, CubeGrid.mem_unionSites.1 hxY⟩⟩
  -- it is far from the complement of `Y₂`
  have hfar : ∀ w ∉ (C.pi n ℓ.ord_le).unionSites Y₂, 6 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n) + 3 * C.L ^ n < dinf x w := fun w hw ↦ by
    have h₁ : 5 * (C.M * C.R n * C.L ^ n) ≤ dinf x w - 1 := hXs.distGE_oldNbhd_three_compl x hx₃ w (mem_compl.2 fun hw' ↦ hw (CubeGrid.unionSites_mono hXY (componentInterior_subset X hw')))
    have h₂ : C.L ^ (𝔫.toBoundaryParams.eMc + 2) ≤ C.M := Nat.pow_le_pow_right hLp 𝔫.toBoundaryParams.eMc_add_two_le
    have h₃ : 1 ≤ C.R n := Nat.pow_pos hLp
    have h₄ : 28 * 28 * C.L ^ 𝔫.toBoundaryParams.eMc ≤ C.L ^ (𝔫.toBoundaryParams.eMc + 2) := by
      rw [pow_add, pow_two, Nat.mul_comm (C.L ^ 𝔫.toBoundaryParams.eMc)]
      exact Nat.mul_le_mul_right (C.L ^ 𝔫.toBoundaryParams.eMc) (Nat.mul_le_mul hL hL)
    have h₅ : 1 ≤ C.L ^ 𝔫.toBoundaryParams.eMc := Nat.pow_pos hLp
    have h₆ : 28 * 28 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n ≤ C.M * C.R n * C.L ^ n := Nat.mul_le_mul_right (C.L ^ n) ((h₄.trans h₂).trans (Nat.le_mul_of_pos_right C.M h₃))
    have h₇ : C.L ^ n ≤ C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n := Nat.le_mul_of_pos_left (C.L ^ n) h₅
    have h₈ : 0 < C.L ^ n := Nat.pow_pos hLp
    rw [Nat.mul_assoc (28 * 28)] at h₆
    omega
  -- it is not in the first domain
  have hΩ : x ∉ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D'.Ω 1 := fun hxΩ ↦ by
    have h₁ : x ∈ (h𝒳.chainOuterSeq hL 𝔫.toBoundaryParams.M₁ 𝔫.toBoundaryParams.M₁_le 𝔫.toBoundaryParams.eMc_add_two_le).Ω 1 := (mem_inter.1 hxΩ).1
    rw [h𝒳.chainOuterSeq_Ω hL 𝔫.toBoundaryParams.M₁_le 𝔫.toBoundaryParams.eMc_add_two_le le_rfl] at h₁
    have h₂ : 𝔫.toBoundaryParams.eMc + 1 ≤ C.eM := (Nat.le_succ (𝔫.toBoundaryParams.eMc + 1)).trans 𝔫.toBoundaryParams.eMc_add_two_le
    exact h𝒳.notMem_chainCutΩ_one_of_dinf_le hM₁ h₂ (iff_of_false hxn (not_not.2 hz)) (hxz.trans (Nat.pow_pos hLp)) (mem_inter.1 h₁).1
  have hsc : (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D'.toDomSeq.sc x = 0 := by
    by_contra hsc
    exact hΩ ((h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D'.mem_toDomSeq_Ω.1 (((h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D'.toDomSeq.mem_iff x 1).2 (Nat.one_le_iff_ne_zero.2 hsc)))
  have hbc : bc (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D'.toDomSeq x = x := by
    refine bc_eq_self_of_inLat (S := (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D'.toDomSeq) (y := x) ?_
    rw [hsc]
    exact fun ν ↦ ⟨(x ν).val, by simp⟩
  have hυ : υ (bc (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D'.toDomSeq x) = 1 := boundaryFactor_eq_one H.chainLink hx hfar
  have hg : g₂ x = 1 := H.collarFlow.gauge_eq_one x hx hΩ
  have hbox : ∃ X ∈ 𝒳, X ⊆ Y₂ ∧ x ∈ ℓ.treatedBox P.toOperationParams X := by
    obtain ⟨X', hX', hxX'⟩ : ∃ X' ∈ 𝒳, x ∈ ℓ.treatedBox P.toOperationParams X' := mem_treatedBoxRegion.1 (h𝒳.chainReducedRegion_subset_treatedBoxRegion (h𝒳.chainNbhd_three_subset_chainReducedRegion (mem_chainNbhd.2 ⟨X, hX, hx₃⟩)))
    have hxs : x ∈ (C.pi n ℓ.ord_le).unionSites X' := (h𝒳 X' hX').treatedBox_subset_unionSites hxX'
    exact ⟨X', hX', hY X' hX' ⟨(C.pi n ℓ.ord_le).cubeOf x, mem_inter.2 ⟨CubeGrid.mem_unionSites.1 hxs, CubeGrid.mem_unionSites.1 hxY⟩⟩, hxX'⟩
  rw [hk₂ x, hυ, hg, hbc, hv x (h𝒳.chainNbhd_three_subset_chainReducedRegion (mem_chainNbhd.2 ⟨X, hX, hx₃⟩)), mul_one, inv_one, mul_one]
  exact (ite_eq_left hbox).symm

end CoreLean.WilsonLoop.Label.AreSmallOld

end
