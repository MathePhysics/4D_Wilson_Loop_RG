module

public import CoreLean.WilsonLoop.Core.BoxFieldsOverField
public import CoreLean.WilsonLoop.Core.OperationArgumentFamily
public import CoreLean.WilsonLoop.Core.ChainCentreOverField
public import CoreLean.WilsonLoop.Core.LocalReference
public import CoreLean.WilsonLoop.Core.OperationBoxNumbers
public import CoreLean.WilsonLoop.Core.OperationPieceGeometry
public import CoreLean.WilsonLoop.Core.OperationUntreatedCosts
public import CoreLean.WilsonLoop.Core.OuterOperationMargins

/-!
# The chain of an operation over a gauge field

The chain of an operation is formed over the gauge field of its argument. Here this chain is supplied for every regular gauge field in the axial gauge, and for all fields of the treated components which pass the tests of the operation: the gauge field need not be the new background of a term.

## Main definitions

* `OperationSetting.withCentre`: the setting with another centre of the chain.
* `OperationSetting.IsComponentInput`: the fields of a treated component which the tests of the operation admit, over a gauge field with given averages.

## Main statements

* `forSmall_argumentChain`: for small couplings there is a centre with the given gauge field as its base, for which `OperationSetting.IsArgumentChain` holds.

## References

* Core, `prop:membership-operation`, `def:chain-pair`, `lem:third-exists`, `lem:label-data-real`, `def:box-pair`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Blocks Cubes Label Label.TermPieceChain

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

/-- **The domains of a stage of the chain are domains of the chain** (Core, `def:term-pieces`(ii), (iii), `def:chain-pair`): the first domain `Y₁` is a union of cubes of the finer grid within one layer of its cubes of the base of the reading set, and the other domains are separated by layers of cubes of `π_n`. -/
theorem Label.TermPieceChain.IsPieceGeometry.isChainDomains {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {A : TermPieceChain ℓ G P 𝒳} (hg : A.IsPieceGeometry)
    (hY₁ : A.Y₁ = (C.grid (C.eM - 1 + n) (C.eM_sub_one_add_le ℓ.ord_le)).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites (pieceBase (fun X : 𝒳 ↦ X.val) A.D))) {D : ℓ.ChainDomains} (hD : A.IsPieceStage D) :
    ℓ.IsChainDomains A.𝔫.toBoundaryParams 𝒳 D.Y₁ ((C.pi n ℓ.ord_le).unionSites D.Y₂) ((C.pi n ℓ.ord_le).unionSites D.Y₃) ((C.pi n ℓ.ord_le).unionSites D.Y) := by
  obtain ⟨hD₁, -, h₂₃, h₃₄, -, -, -⟩ := hg.outerStageDomains hD
  have hL : 28 ≤ C.L := A.hL
  obtain ⟨S₀, hS₀⟩ : ∃ S₀ : Finset (Site C.size), S₀ = (C.pi n ℓ.ord_le).unionSites (pieceBase (fun X : 𝒳 ↦ X.val) A.D) := ⟨_, rfl⟩
  obtain ⟨g, hgr⟩ : ∃ g : CubeGrid C.size, g = C.grid (C.eM - 1 + n) (C.eM_sub_one_add_le ℓ.ord_le) := ⟨_, rfl⟩
  have hside : g.side = C.L ^ (C.eM - 1) * C.L ^ n := by rw [hgr, Scales.grid_side, pow_add]
  have hside' : (C.pi n ℓ.ord_le).side = C.M * C.L ^ n := CubeSystem.pi_side _
  -- one layer of cubes of `π_n` about the base lies in the second domain
  have hbase : (C.pi n ℓ.ord_le).enlargeSites 1 S₀ ⊆ (C.pi n ℓ.ord_le).unionSites D.Y₂ := by
    obtain ⟨σ, k, rfl⟩ : ∃ σ k, D = A.pieceStages σ k := hD
    rw [hS₀, CubeGrid.enlargeSites_unionSites, enlargeIter_one]
    refine CubeGrid.unionSites_mono ?_
    change enlarge (pieceBase (fun X : 𝒳 ↦ X.val) A.D) ⊆ if 1 ≤ k then pieceDomain (fun X : 𝒳 ↦ X.val) A.D σ 1 else univ
    split_ifs
    · exact enlarge_pieceDomain_subset (X := fun X : 𝒳 ↦ X.val) (D := A.D) (σ := σ) 0
    · exact subset_univ _
  have hY : D.Y₁ = g.enlargeSites 1 S₀ := by rw [hD₁, hY₁, hgr, hS₀]
  have hcollar : DistGE ((7 * C.L ^ A.𝔫.toBoundaryParams.eMc + 3) * C.L ^ n) (g.enlargeSites 1 D.Y₁) ((C.pi n ℓ.ord_le).unionSites D.Y₂)ᶜ := by
    intro y hy z hz
    rw [hY, CubeGrid.enlargeSites_enlargeSites] at hy
    obtain ⟨x, hx, hyx⟩ : ∃ x ∈ S₀, dinf y x ≤ (1 + 1 + 1) * g.side := CubeGrid.exists_dinf_le_of_mem_enlargeSites hy
    have h₁ : 1 * (C.pi n ℓ.ord_le).side ≤ dinf x z - 1 := (C.pi n ℓ.ord_le).distGE_enlargeSites_compl 1 S₀ x hx z (mem_compl.2 fun h ↦ mem_compl.1 hz (hbase h))
    have h₂ : dinf x z ≤ dinf x y + dinf y z := dinf_triangle x y z
    rw [dinf_comm x y] at h₂
    rw [hside', one_mul] at h₁
    rw [hside] at hyx
    -- the sizes of the cubes
    obtain ⟨m, hm⟩ : ∃ m : ℕ, m = C.L ^ A.𝔫.toBoundaryParams.eMc := ⟨_, rfl⟩
    have hm₁ : 1 ≤ m := hm ▸ Nat.one_le_pow _ _ C.L_pos
    have he : A.𝔫.toBoundaryParams.eMc + 2 ≤ C.eM := A.𝔫.toBoundaryParams.eMc_add_two_le
    have hM : C.M = C.L * C.L ^ (C.eM - 1) := by
      rw [CubeSystem.M, ← pow_succ']
      exact congrArg (C.L ^ ·) (by omega)
    have hMm : m * C.L ≤ C.L ^ (C.eM - 1) := by
      rw [hm, ← pow_succ]
      exact Nat.pow_le_pow_right C.L_pos (by omega)
    obtain ⟨q, hq⟩ : ∃ q : ℕ, q = C.L ^ (C.eM - 1) := ⟨_, rfl⟩
    obtain ⟨p, hp⟩ : ∃ p : ℕ, p = C.L ^ n := ⟨_, rfl⟩
    rw [hM, ← hq, ← hp] at h₁
    rw [← hq, ← hp] at hyx
    rw [← hq] at hMm
    rw [← hm, ← hp]
    have hp₁ : 1 ≤ p := hp ▸ Nat.one_le_pow _ _ C.L_pos
    have e₁ : 28 * (q * p) ≤ C.L * q * p := by
      calc 28 * (q * p) = 28 * q * p := (Nat.mul_assoc _ _ _).symm
        _ ≤ C.L * q * p := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hL)
    have e₂ : 28 * (m * p) ≤ q * p := by
      calc 28 * (m * p) = m * 28 * p := by ring
        _ ≤ q * p := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left m hL).trans hMm)
    have e₃ : p ≤ m * p := Nat.le_mul_of_pos_left _ hm₁
    have e₄ : (7 * m + 3) * p = 7 * (m * p) + 3 * p := by ring
    have e₅ : (1 + 1 + 1) * (q * p) = 3 * (q * p) := by ring
    rw [e₄]
    rw [e₅] at hyx
    omega
  refine {
    first := .inr ⟨?_, ?_, ?_⟩
    second := h₂₃
    third := h₃₄
    isUnion₂ := CubeGrid.isUnion_unionSites D.Y₂
    isUnion₃ := CubeGrid.isUnion_unionSites D.Y₃
    unionSites_subset := fun X hX hne ↦ ?_ }
  · rw [← hgr, hY]
    exact g.isUnion_enlargeSites 1 S₀
  · rw [← hgr]
    intro y hy
    by_contra hyY
    have h : (7 * C.L ^ A.𝔫.toBoundaryParams.eMc + 3) * C.L ^ n ≤ dinf y y - 1 := hcollar y hy y (mem_compl.2 hyY)
    have hpos : 0 < (7 * C.L ^ A.𝔫.toBoundaryParams.eMc + 3) * C.L ^ n := Nat.mul_pos (Nat.succ_pos _) (pow_pos C.L_pos _)
    rw [dinf_self] at h
    omega
  · rw [← hgr]
    exact hcollar
  · rw [hD₁] at hne ⊢
    exact hg.outerPieceSaturated X hX hne

/-- **A centre of the chain over a regular gauge field** (Core, the last sentence of `def:chain-pair`, `lem:third-exists`, `thm:background-field`, `thm:support`). There is `c > 0`, which depends on `G`, `r_G`, and `L` only, with the following property. Let `D` be the domains of a stage, let the gauge field of `Z₀` be regular with the constant `α` on
`Y ∩ (W⁺ ∪ 𝒵)`, let the fields of the boxes be near each other with `δ` and have plaquettes of at most `η`, and let the data of the label in the components of `Y₁` be regular with `ε`, equal to the field of the label near the old region and to the averages of the gauge field outside `X^{∼-2}`. If the constants which the three links
produce from `α`, `η`, and `δ` are at most `ε`, there is a centre of the chain with these fields, in the sense of `Label.TermPieceChain.IsRealCentre`. -/
theorem Label.TermPieceChain.exists_isRealCentre {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} (hL₀ : 0 < L) :
    ∃ c > (0 : ℝ), ∀ {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers} {eMc : ℕ}, K.IsMinimalOrbit hr hG → HasSupportMovedMinimiser K hr hG Kd → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ∀ {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (A : TermPieceChain ℓ G P 𝒳), A.𝔫.MinimiserSetting K hr hG eMc → A.IsPieceGeometry →
      A.Y₁ = (C.grid (C.eM - 1 + n) (C.eM_sub_one_add_le ℓ.ord_le)).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites (pieceBase (fun X : 𝒳 ↦ X.val) A.D)) → A.D.Nonempty →
      ∀ {D : ℓ.ChainDomains}, A.IsPieceStage D → ∀ (Z₀ : ℓ.ChainCentre G) {α η δ ε : ℝ}, 0 ≤ α → (L : ℝ) ^ 2 * α ≤ c → α ≤ c → 0 ≤ δ →
      SupportField.restrict ((C.pi n ℓ.ord_le).unionSites D.Y ∩ (ℓ.supportPlus ∪ ℓ.treatedRegion 𝒳)) Z₀.base ∈ regularFields (A.h𝒳.chainNewSeq A.hL) ((C.pi n ℓ.ord_le).unionSites D.Y ∩ (ℓ.supportPlus ∪ ℓ.treatedRegion 𝒳)) hG α →
      (∀ X ∈ 𝒳, X ⊆ D.Y₃ → C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) η (ℓ.chainBoxData P.toOperationParams 𝒳 (Data.averages A.𝔫.cubeTest.hr Z₀.base) Z₀.boxField n)) →
      ℓ.IsNearBoxFields P.toOperationParams 𝒳 Z₀.cutReference Z₀.boxField δ →
      (∀ X ∈ ℓ.componentsIn 𝒳 D.Y₁, IsRegularData A.𝔫.cubeTest.hr (ℓ.labelSeqOn A.𝔫.toBoundaryParams ((C.pi n ℓ.ord_le).unionSites X)) (ℓ.componentSupport X) (Z₀.labelData X) ε) →
      (∀ X ∈ ℓ.componentsIn 𝒳 D.Y₁, ∀ i hi, ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi, b ∈ C.bondsWithin i hi (ℓ.componentInterior X) → b ∈ C.bondsMeeting i hi (ℓ.chainNbhd P.toOperationParams (ℓ.componentsIn 𝒳 D.Y₁) 1) → Z₀.oldField i b.1 b.2 = Z₀.labelData X i b.1 b.2) →
      (∀ X ∈ ℓ.componentsIn 𝒳 D.Y₁, ∀ i hi, ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi, b ∈ C.bondsWithin i hi (ℓ.componentInterior X) → b ∉ C.bondsMeeting i hi (ℓ.componentInterior X 2) → Z₀.labelData X i b.1 b.2 = Data.averages A.𝔫.cubeTest.hr Z₀.base i b.1 b.2) →
      2 * ((L : ℝ) ^ 2 * (K.B₃ * max (2 * ((L : ℝ) ^ 2 * (K.B₃ * max (2 * ((L : ℝ) ^ 2 * α)) η))) (η + 4 * δ))) ≤ ε → K.B₃ * ε ≤ c → Kd.Cd' * ε ≤ K.a₁v →
      ∃ Z : ℓ.ChainCentre G, (Z.base = Z₀.base ∧ Z.boxField = Z₀.boxField ∧ Z.cutReference = Z₀.cutReference ∧ Z.oldField = Z₀.oldField ∧ Z.labelData = Z₀.labelData) ∧ A.IsRealCentre Kd ε D Z := by
  obtain ⟨c₁, hc₁, H⟩ := AreSmallOld.exists_isChainCentre_of_isCentreAt (G := G) hr L
  refine ⟨min c₁ (regAvgSmallConst G r L), lt_min hc₁ (regAvgSmallConst_pos (G := G) hr.pos hL₀), ?_⟩
  intro K Kd eMc hK hS hMc C n ℓ P 𝒳 A h𝔫 hg hY₁ hne D hD Z₀ α η δ ε hα hαc hα₁ hδ hU hΛ hnear hlabel hold hshell hε hεc hεa
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : A.𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  have hdom : ℓ.IsChainDomains A.𝔫.toBoundaryParams 𝒳 D.Y₁ ((C.pi n ℓ.ord_le).unionSites D.Y₂) ((C.pi n ℓ.ord_le).unionSites D.Y₃) ((C.pi n ℓ.ord_le).unionSites D.Y) := hg.isChainDomains hY₁ hD
  obtain ⟨-, h₁₂, h₂₃, -, hu₂, hu₃, -⟩ := hg.outerStageDomains hD
  -- the domains of the second and the third link are not empty
  have hne₂ : D.Y₂.Nonempty := by
    obtain ⟨q, hq⟩ := hne
    obtain ⟨x, hx⟩ : ((C.pi n ℓ.ord_le).unionSites (pieceBase (fun X : 𝒳 ↦ X.val) A.D)).Nonempty := CubeGrid.unionSites_nonempty.2 ⟨q, subset_pieceBase hq⟩
    have hxY : x ∈ A.Y₁ := by
      rw [hY₁]
      exact (C.grid (C.eM - 1 + n) (C.eM_sub_one_add_le ℓ.ord_le)).subset_enlargeSites 1 _ hx
    exact CubeGrid.unionSites_nonempty.1 ⟨x, h₁₂ hxY⟩
  have hsub₂₃ : (C.pi n ℓ.ord_le).unionSites D.Y₂ ⊆ (C.pi n ℓ.ord_le).unionSites D.Y₃ := hdom.toHasChainCollars.subset₂₃
  have hne₃ : D.Y₃.Nonempty := hne₂.mono (CubeGrid.unionSites_subset_unionSites.1 hsub₂₃)
  have hsub₃ : (C.pi n ℓ.ord_le).unionSites D.Y₃ ⊆ (C.pi n ℓ.ord_le).unionSites D.Y := (CubeGrid.subset_enlargeSites _ 1 _).trans hdom.toHasChainCollars.third
  -- the gauge field is regular on the support of the first link
  have hU₃ : SupportField.restrict ((C.pi n ℓ.ord_le).unionSites D.Y₃ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) Z₀.base ∈ regularFields (A.h𝒳.newSeqOn A.𝔫.toBoundaryParams A.hL ((C.pi n ℓ.ord_le).unionSites D.Y₃)) ((C.pi n ℓ.ord_le).unionSites D.Y₃ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) hG α :=
    restrict_mem_regularFields_of_inter_subset (inter_subset_inter hsub₃ (union_subset_union_left ℓ.linkSupport_subset_supportPlus)) (fun j ↦ inter_subset_left.trans (DomainSeq.localisedSeq_Ω_subset j)) hU
  have hM₁ : 0 < A.𝔫.toBoundaryParams.M₁ := h𝔟.M₁_eq.symm ▸ K.M₁_pos
  obtain ⟨Wl, hWl⟩ := h𝔟.exists_support_toDomainSeq_eq_linkSupport ℓ
  obtain ⟨W₃, hW₃⟩ : ∃ W : (A.h𝒳.newSeqOn A.𝔫.toBoundaryParams A.hL ((C.pi n ℓ.ord_le).unionSites D.Y₃)).Support K.eM₁ h𝔟.eM₁_le K.R₂, W.sites = (C.pi n ℓ.ord_le).unionSites D.Y₃ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳) :=
    ⟨(A.h𝒳.chainNewUnionSupport A.hL h𝔟.eM₁_le_eM (h𝔟.R₂_mul_M₁_le.trans (Nat.pow_le_pow_right C.L_pos A.𝔫.toBoundaryParams.eMc_le_eM)) Wl).localisedInter (A.𝔫.toBoundaryParams.isUnion_grid_of_isUnion_pi hdom.isUnion₃) (h𝔟.eM₁_le_eMc.trans (Nat.le_succ _)) hM₁ h𝔟.R₂_mul_M₁_le,
      congrArg (fun S ↦ (C.pi n ℓ.ord_le).unionSites D.Y₃ ∩ (S ∪ ℓ.treatedRegion 𝒳)) hWl⟩
  have H₃ : (A.h𝒳.newSeqOn A.𝔫.toBoundaryParams A.hL ((C.pi n ℓ.ord_le).unionSites D.Y₃)).MinimiserHyp A.𝔫.toBoundaryParams.hr W₃.sites A.𝔫.toBoundaryParams.hG A.𝔫.toBoundaryParams.a₀v A.𝔫.toBoundaryParams.a₁v K.B₃ := h𝔟.minimiserHyp hK le_rfl _ W₃
  rw [hW₃] at H₃
  have hav : IsRegularData A.𝔫.toBoundaryParams.hr (A.h𝒳.newSeqOn A.𝔫.toBoundaryParams A.hL ((C.pi n ℓ.ord_le).unionSites D.Y₃)) ((C.pi n ℓ.ord_le).unionSites D.Y₃ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) (Data.averages A.𝔫.toBoundaryParams.hr Z₀.base) (2 * ((C.L : ℝ) ^ 2 * α)) :=
    (DomainSeq.HasSmallPlaquettesOn.of_restrict_mem_regularFields hα hU₃).isRegularData_averages A.𝔫.toBoundaryParams.hr H₃.two_mul_L_le (fun _ ↦ Subset.rfl) Subset.rfl H₃.hasCollar hα (hαc.trans (min_le_right _ _))
  have hεp : 0 ≤ ε := by
    refine le_trans ?_ hε
    have t₁ : 0 ≤ 2 * ((C.L : ℝ) ^ 2 * (K.B₃ * max (2 * ((C.L : ℝ) ^ 2 * α)) η)) :=
      mul_nonneg zero_le_two (mul_nonneg (sq_nonneg _) (mul_nonneg K.B₃_nonneg (le_max_of_le_left (mul_nonneg zero_le_two (mul_nonneg (sq_nonneg _) hα)))))
    exact mul_nonneg zero_le_two (mul_nonneg (sq_nonneg _) (mul_nonneg K.B₃_nonneg (le_max_of_le_left t₁)))
  have hεv : Kd.Cd' * ε ≤ A.𝔫.toBoundaryParams.a₁v := hεa.trans_eq h𝔟.a₁v_eq.symm
  obtain ⟨Z, hZ, ⟨hd₃, hZ₃⟩, ⟨hd₂, hZ₂⟩, hd₁, hZ₁⟩ := A.h𝒳.exists_regularCentres_of_averages h𝔟 hK Kd A.hL hdom ⟨hne₂, hu₂⟩ ⟨hne₃, hu₃⟩ Z₀ (mul_nonneg zero_le_two (mul_nonneg (sq_nonneg _) hα)) hδ hav hΛ hnear hlabel hold hshell hε (Kd.le_of_Cd'_mul_le hεp hεv)
  have hU₃' := hU₃
  rw [← hZ.1] at hU₃'
  exact ⟨Z, hZ, {
    isChainCentre := H rfl rfl h𝔟 hK hS A.h𝒳 A.hL hdom hα (hα₁.trans (min_le_left _ _)) hεp (hεc.trans (min_le_left _ _)) hεv hU₃' hd₃ hZ₃ hd₂ hZ₂ hd₁ hZ₁
    regular₃ := hd₃
    centre₃ := hZ₃
    regular₂ := hd₂
    centre₂ := hZ₂
    regular₁ := hd₁
    centre₁ := hZ₁ }⟩

/-- **The centre of the label data of a component** (Core, `lem:label-data-real`(i), `lem:label-data-complex`). Let the fields of a component be real fields over a field `V` of `T^{(n)}` with plaquettes of at most `ε` in the component. For small sizes of the data there is a real centre with the data of the last stage at `V` and the given coordinates,
whose data are regular with the constant `e` in every stage, and so are the data of the stage `0` for the sequence of the label localised to the component. -/
theorem HasSupportMovedMinimiser.exists_labelCentre {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} (hK : K.IsMinimalOrbit hr hG) {Kd Kd' : BackgroundFieldNumbers} (hS : HasSupportMovedMinimiser K hr hG Kd) {eMc : ℕ} (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    {Q : LocalisedBackgroundConstants} {c₉ B₈ c₁₀ C₁₄ : ℝ} (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈) (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) (hQ : K.TwoMinimisersComparison hr hG eMc Kd' Q) {e : ℝ} (he : 0 < e) (heK : Kd.Cd' * e ≤ K.a₁v) :
    ∃ a₀ δ : ℝ, 0 < a₀ ∧ 0 < δ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → ∃ d : ℝ, 0 < d ∧ ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G), 𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) (hX : ℓ.IsSmallOld P.toOperationParams X), P.aStar = a → ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ d → (C.M : ℝ) ^ 5 * C.R n * ε ≤ d → labelDataSize C P n δ ε ≤ d →
      ∀ (R : SignedPerm (Fin 4)) (V : GField G (C.cellNum n)) (F : Data G C.toScales) (B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ) (Bs : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG), hX.IsRealFields hL 𝔫 ε V F B' Bs →
      ∃ Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG, Z.data.toComplex = hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V V.toConfig B' F.toComplex ∧ Z.coord = Bs ∧ hX.IsRegularCentre hL 𝔫 Kd e Z ∧ hX.IsBackgroundCentre hL 𝔫 Z ∧
        IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams ((C.pi n ℓ.ord_le).unionSites X)) (ℓ.componentSupport X) (hX.realLabelData hL 𝔫 Z.data Z.coord 0) e := by
  obtain ⟨a₀, δ, ha₀, hδ, H⟩ := hS.exists_isRegularData_realLabelData hK hMc hc hb hQ
  refine ⟨min a₀ (e / 2), δ, lt_min ha₀ (half_pos he), hδ, fun a ha haa ↦ ?_⟩
  obtain ⟨c₁, cX, hc₁, -, hcX, H⟩ := H a ha (haa.trans (min_le_left _ _))
  refine ⟨min (5 * c₁) cX, lt_min (by linarith only [hc₁]) hcX, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε h16 h5 hs R V F B' Bs hF
  obtain ⟨W, hW, hreg⟩ := H C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε (h16.trans (min_le_left _ _)) (h5.trans (min_le_left _ _)) (hs.trans (min_le_right _ _)) R V F B' Bs hF
  have h2a : 2 * P.aStar ≤ e := by
    have h : a ≤ e / 2 := haa.trans (min_le_right _ _)
    rw [hPa]
    linarith only [h]
  have hreg' : ∀ m, P.oldOrder n + m ≤ n → IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) (ℓ.componentSupport X) (hX.realLabelData hL 𝔫 W Bs m) e := fun m hm ↦ (hreg m hm).mono h2a
  obtain ⟨Z, rfl, rfl, hZ⟩ := Label.IsSmallOld.exists_isRegularCentre (hX := hX) (hL := hL) (𝔫 := 𝔫) Kd hreg'
  exact ⟨Z, hW, rfl, hZ, hS.isBackgroundCentre hMc h𝔫 he.le heK hZ, hX.stageLocalSeq_zero hL 𝔫 ▸ hreg' 0 (P.oldOrder_le n)⟩

/-- **The fields of the boxes of more components** (Core, the proof of `prop:chain-regular`): if the fields of the boxes are near each other for the components in `𝒴`, and are `1` at the boxes of the other components, they are near each other for all components. -/
theorem Label.AreSmallOld.isNearBoxFields_of_subset {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 𝒴 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) {W₀ : Data G C.toScales} {VΛ : GField G (C.cellNum n)} {δ : ℝ} (hδ : 0 ≤ δ) (h : ℓ.IsNearBoxFields P 𝒴 W₀ VΛ δ)
    (hone : ∀ X ∈ 𝒳, X ∉ 𝒴 → ∀ b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBox P X), VΛ b.1 b.2 = 1 ∧ W₀ n b.1 b.2 = 1) : ℓ.IsNearBoxFields P 𝒳 W₀ VΛ δ where
  norm_background_sub_one_le b hb := by
    obtain ⟨X, hX, hbX⟩ := h𝒳.exists_mem_bondsWithin_treatedBox le_rfl hb
    by_cases hXY : X ∈ 𝒴
    · exact h.norm_background_sub_one_le b (Scales.bondsWithin_mono (fun x hx ↦ mem_treatedBoxRegion.2 ⟨X, hXY, hx⟩) hbX)
    · rw [(hone X hX hXY b (Scales.bondsWithin_subset_bondsMeeting _ hbX)).1, Subgroup.coe_one, Units.val_one, sub_self, norm_zero]
      exact hδ
  bondDeviation_reference_le b hb := by
    have hb' := hb
    rw [treatedBoxRegion, Scales.bondsMeeting_biUnion, mem_biUnion] at hb'
    obtain ⟨X, hX, hbX⟩ := hb'
    by_cases hXY : X ∈ 𝒴
    · exact h.bondDeviation_reference_le b (Scales.bondsMeeting_mono (fun x hx ↦ mem_treatedBoxRegion.2 ⟨X, hXY, hx⟩) hbX)
    · obtain ⟨h₁, h₂⟩ := hone X hX hXY b hbX
      have h₀ : bondDeviation (W₀ n) VΛ b = 0 := by rw [bondDeviation, h₁, h₂, inv_one, one_mul, Subgroup.coe_one, Units.val_one, sub_self, nnnorm_zero, ENNReal.coe_zero]
      rw [h₀]
      exact bot_le

/-- **The setting with another centre of the chain** (Core, the last sentence of `def:chain-pair`). The centre depends on the gauge field of the argument, and the other data of the setting do not. -/
def OperationSetting.withCentre (S : OperationSetting G K T f c ϖ a C n) (𝒵 : S.t.1.label.BodyCentre (S.op n).toOperationParams G S.A.𝔫.cubeTest.hG) : OperationSetting G K T f c ϖ a C n :=
  { S with A := { S.A with centre := 𝒵 } }

/-- **The fields of a treated component which the tests of the operation admit** (Core, `def:box-fluctuation`, `lem:label-data-real`, `prop:membership-operation`), over a gauge field with the averages `V₁` and plaquettes of at most `ε` in the component: the fields are real and small, the old fields are the data of a field of the term at which its test
function does not vanish, in a gauge, and the old field of the layer `h` is close to `1` on the bonds of the box. -/
structure OperationSetting.IsComponentInput (S : OperationSetting G K T f c ϖ a C n) {X : Finset (C.pi n S.t.1.label.ord_le).Idx} (hX : X ∈ S.ξ.treated) (φ : ComponentFields C n (S.op n).toOperationParams G) (ε : ℝ) (V₁ : GField G (C.cellNum n)) : Prop where
  /-- The fields are real and small, with coordinates of the stages in the Lie algebra. -/
  real : ∃ Bs : S.t.1.label.StageCoordinates (S.op n).toOperationParams X S.A.𝔫.cubeTest.hG, (S.A.h𝒳 X hX).IsRealFields S.A.hL S.A.𝔫 ε V₁ φ.old φ.box Bs ∧ φ.starForms S.t.1.label X = Bs.toForms
  /-- The old fields are the data of a field of the term at which its test function does not vanish, in a gauge. -/
  old_eq : ∃ (x : S.t.1.Field) (w : Site C.size → G.carrier), x ∈ S.t.1.history ∧ S.t.1.testFunction S.Φ.c x ≠ 0 ∧ φ.old = (S.t.1.data x).gauge w
  /-- The old field of the layer `h` is close to `1` on the bonds of the box. -/
  old_le : ∀ (hh : (S.op n).oldOrder n ≤ C.k), ∀ b ∈ (S.A.h𝒳 X hX).boxBonds S.A.hL ((S.op n).oldOrder n) hh, ‖((φ.old ((S.op n).oldOrder n) b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
    2 * (K.Cς * S.Φ.ρ.ρ₀ n * (C.spacing ((S.op n).oldOrder n) / C.spacing n) + K.Cς * a.ε n)

/-- **The chain of an operation exists over every regular gauge field** (Core, `prop:membership-operation`, `def:chain-pair`, `lem:third-exists`). Let `D` be the domains of a piece, and let `U` be a gauge field which is regular on `Y ∩ (W⁺ ∪ 𝒵)` with the constant `½C_bρ_{1,n}`, so that the plaquettes of its averages are at most `C_bρ_{1,n}`, and in the axial gauge on the domain of the first link. Let the fields of the
components `X ⊆ Y₂` be admitted by the tests over `U`, and let the half boxes be regular at the old fields. For small couplings there is a centre of the chain with the base `U` such that the setting with this centre satisfies the clauses of the chain of an argument, for the domains `D` and the given fields. -/
theorem forSmall_argumentChain [ConnectedSpace G.carrier] (B : OperationBase G) :
    ∃ (m₀ : ℕ) (ε₀ : ℝ), 0 < ε₀ ∧ ∀ K : OperationConstants G B, m₀ ≤ K.eMc → K.nb.ε ≤ ε₀ → ∀ Cb : ℝ, 0 < Cb →
      ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ aₛ : ℝ, 0 < aₛ → aₛ ≤ a₀ → ∀ (T : ThresholdData) (f c ϖ : ℝ), 1 ≤ f → 1 / 2 < T.p₀ → T.p₀ + 2 < T.q₀ → T.q₁ = T.q₀ →
        ForSmall T fun a C ↦ ∀ (n : ℕ) (S : OperationSetting G K T f c ϖ a C n), S.aStar = aₛ → S.A.E.IsPairFunction → S.A.E.label.ReadsCurrent → 10 * C.L ^ C.eM < C.L ^ C.mT → S.A.D.Nonempty →
          ∀ D : S.t.1.label.ChainDomains, S.A.IsPieceStage D → ∀ U : GField G C.size,
          SupportField.restrict ((C.pi n S.t.1.label.ord_le).unionSites D.Y ∩ (S.t.1.label.supportPlus ∪ S.t.1.label.treatedRegion S.ξ.treated)) U ∈
            regularFields (S.A.h𝒳.chainNewSeq S.A.hL) ((C.pi n S.t.1.label.ord_le).unionSites D.Y ∩ (S.t.1.label.supportPlus ∪ S.t.1.label.treatedRegion S.ξ.treated)) B.hG (Cb / 2 * S.Φ.ρ.ρ₁ n) →
          (∀ x ∈ (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).X, ∀ m < (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x,
            (TransportRule.mean C.toScales S.A.𝔫.cubeTest.hr S.A.𝔫.cubeTest.hG).chainStep S.A.𝔫.cubeTest.hr ((SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).X U).extend 1) m x = 1) →
          ∀ fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G,
          (∀ X (hX : X ∈ S.ξ.treated), X ⊆ D.Y₂ → S.IsComponentInput hX (fc X) (Cb * S.Φ.ρ.ρ₁ n) (fieldAverage C.toScales B.hr n S.t.1.label.ord_le U)) →
          (∀ X ∈ S.ξ.treated, S.t.1.label.IsBoxHalfRegular (S.op n) X S.A.𝔫 (S.A.centre.chainOf S.ξ.treated fc).oldField) →
          ∃ 𝒵 : S.t.1.label.BodyCentre (S.op n).toOperationParams G S.A.𝔫.cubeTest.hG, 𝒵.chain.base = U ∧ (S.withCentre 𝒵).IsArgumentChain Cb {D} D.Y fc := by
  have hL : 28 ≤ B.L := B.hL
  have hL₀ : 0 < B.L := (by norm_num : 0 < 28).trans_le hL
  have hL₁ : 1 < B.L := (by norm_num : 1 < 28).trans_le hL
  obtain ⟨c₀, hc₀, HZ⟩ := Label.TermPieceChain.exists_isRealCentre (G := G) (hr := B.hr) (hG := B.hG) (L := B.L) hL₀
  obtain ⟨Q₀, -, HQ⟩ := B.hKₘ.exists_twoMinimisersComparison
  obtain ⟨m₂, hm₂⟩ := Filter.eventually_atTop.1 (HQ B.Kd)
  have hB₃ : 0 ≤ B.Kₘ.B₃ := B.Kₘ.B₃_nonneg
  have hB₃' : 0 < B.Kₘ.B₃ + 1 := by linarith only [hB₃]
  refine ⟨max m₂ (B.Kₘ.eM₁ + B.Kₘ.R₂ + 1), c₀ / (B.Kₘ.B₃ + 1), div_pos hc₀ hB₃', fun K hm hKε Cb hCb ↦ ?_⟩
  have hMc : B.L * B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L ^ K.eMc := by
    have e₁ : B.Kₘ.R₂ ≤ B.L ^ B.Kₘ.R₂ := (Nat.lt_pow_self hL₁).le
    calc B.L * B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L * B.L ^ B.Kₘ.R₂ * B.L ^ B.Kₘ.eM₁ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ e₁)
      _ = B.L ^ (B.Kₘ.eM₁ + B.Kₘ.R₂ + 1) := by ring
      _ ≤ B.L ^ K.eMc := Nat.pow_le_pow_right hL₀ ((le_max_right _ _).trans hm)
  have hBε : B.Kₘ.B₃ * K.nb.ε ≤ c₀ := by
    have h : K.nb.ε * (B.Kₘ.B₃ + 1) ≤ c₀ := (le_div_iff₀ hB₃').1 hKε
    linarith only [h, K.hε.1]
  have hCdε : B.Kd.Cd' * K.nb.ε ≤ B.Kₘ.a₁v := K.hKd ▸ K.hε.2
  -- the constants of the boxes and of the data of the label
  obtain ⟨c₁₀, C₁₄, hgen⟩ : ∃ c₁₀ C₁₄ : ℝ, B.Kₘ.IsBoxGeneralConstants B.hr B.hG K.eMc K.c₉ K.B₈ c₁₀ C₁₄ := box_general (G := G) B.hr B.hG B.Kₘ B.hKₘ K.eMc (B.Kₘ.R₂_mul_M₁_le_pow ((Nat.le_succ _).trans ((le_max_right _ _).trans hm))) K.hfree
  obtain ⟨c₁₀', c₁₄, C₂₄, hc₁₀', -, hc₁₄, hC₂₄, hpair⟩ : ∃ c₁₀' c₁₄ C₂₄ : ℝ, 0 < c₁₀' ∧ c₁₀' ≤ c₁₀ ∧ 0 < c₁₄ ∧ 1 ≤ C₂₄ ∧ B.Kₘ.IsBoxPairConstants B.hr B.hG B.Kd K.eMc K.c₉ K.B₈ c₁₀' c₁₄ C₂₄ := B.moved.exists_boxPairProperty hL B.hKₘ hMc K.hfree hgen
  obtain ⟨d₁, hd₁, HB⟩ := B.moved.exists_boxFields hL B.hKₘ hMc K.hfree hgen hpair hc₁₀'
  obtain ⟨a₀, δ, ha₀, hδ, HX⟩ := B.moved.exists_labelCentre B.hKₘ hMc K.hfree hgen (hm₂ K.eMc ((le_max_left _ _).trans hm)).2 K.hε.1 hCdε
  refine ⟨a₀, ha₀, fun aₛ haₛ haₛ' T f c ϖ hf h₁ h₂ h₃ ↦ ?_⟩
  obtain ⟨d₂, hd₂, HX⟩ := HX aₛ haₛ haₛ'
  have hC₂₄₀ : 0 < C₂₄ := one_pos.trans_le hC₂₄
  have hB₈ : 1 ≤ K.B₈ := K.hfree.one_le
  have hLr : (1 : ℝ) ≤ (B.L : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 hL₀)
  have hL2 : (0 : ℝ) < (B.L : ℝ) ^ 2 := one_pos.trans_le hLr
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : ℝ, A₁ = (B.L : ℝ) ^ 2 + K.B₈ := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A₂ : ℝ, A₂ = 2 * ((B.L : ℝ) ^ 2 * (B.Kₘ.B₃ * A₁)) + (K.B₈ + 8 * C₂₄) := ⟨_, rfl⟩
  have hA₁₀ : 0 < A₁ := by linarith only [hA₁, hL2, hB₈]
  have hA₁' : 0 ≤ 2 * ((B.L : ℝ) ^ 2 * (B.Kₘ.B₃ * A₁)) := mul_nonneg zero_le_two (mul_nonneg hL2.le (mul_nonneg hB₃ hA₁₀.le))
  have hA₂₀ : 0 < A₂ := by linarith only [hA₂, hA₁', hB₈, hC₂₄₀]
  obtain ⟨A₃, hA₃⟩ : ∃ A₃ : ℝ, A₃ = 2 * ((B.L : ℝ) ^ 2 * (B.Kₘ.B₃ * A₂)) + 1 := ⟨_, rfl⟩
  have hA₃₀ : 0 < A₃ := by
    have h : 0 ≤ 2 * ((B.L : ℝ) ^ 2 * (B.Kₘ.B₃ * A₂)) := mul_nonneg zero_le_two (mul_nonneg hL2.le (mul_nonneg hB₃ hA₂₀.le))
    linarith only [hA₃, h]
  obtain ⟨cr, hcr⟩ : ∃ cr : ℝ, cr = regAvgSmallConst G B.r B.L := ⟨_, rfl⟩
  have hcr₀ : 0 < cr := hcr ▸ regAvgSmallConst_pos G B.hr.pos hL₀
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = min (min d₁ d₂) (min (min (c₀ / (B.L : ℝ) ^ 2) cr) (min (c₁₄ / C₂₄) (K.nb.ε / A₃))) := ⟨_, rfl⟩
  have hτ₀ : 0 < τ := hτ ▸ lt_min (lt_min hd₁ hd₂) (lt_min (lt_min (div_pos hc₀ hL2) hcr₀) (lt_min (div_pos hc₁₄ hC₂₄₀) (div_pos K.hε.1 hA₃₀)))
  have τ₁ : τ ≤ d₁ := hτ ▸ (min_le_left _ _).trans (min_le_left _ _)
  have τ₂ : τ ≤ d₂ := hτ ▸ (min_le_left _ _).trans (min_le_right _ _)
  have τ₃ : τ ≤ c₀ / (B.L : ℝ) ^ 2 := hτ ▸ (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have τ₄ : τ ≤ cr := hτ ▸ (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have τ₅ : τ ≤ c₁₄ / C₂₄ := hτ ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have τ₆ : τ ≤ K.nb.ε / A₃ := hτ ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ((forSmall_boxNumbers B K (aₛ := aₛ) hCb hδ hτ₀ T (f := f) (c := c) (ϖ := ϖ) hf h₁ h₂ h₃).and (forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ one_pos 8)).mono fun a C hnum n S hSa hEp hEr htor hDne D hD U hU hax fc hfc hhalf ↦ ?_
  obtain ⟨hnum, -, -, -, -, hR⟩ := hnum
  obtain ⟨⟨hε₀, h16, h5, h7, hε₁⟩, hsize⟩ := hnum n S hSa
  have hn : n ≤ C.k := S.t.1.label.ord_le
  obtain ⟨ε₁, hε₁e⟩ : ∃ ε₁ : ℝ, ε₁ = Cb * S.Φ.ρ.ρ₁ n := ⟨_, rfl⟩
  have hαe : Cb / 2 * S.Φ.ρ.ρ₁ n = ε₁ / 2 := by rw [hε₁e]; ring
  rw [← hε₁e] at hε₀ h16 h5 h7 hε₁ hsize
  rw [hαe] at hU
  have hg : S.A.IsPieceGeometry := S.isPieceGeometry (hR n hn)
  have huse : S.A.𝔫.UsesMinimiserConstants B.Kₘ B.hr B.hG K.eMc := by
    rw [S.h𝔫]
    exact S.hmin.usesMinimiserConstants B.hr B.hG
  have h𝔱 : S.A.𝔫.UsesMeanTransports := by
    rw [S.h𝔫]
    exact S.hmean
  have hset : S.A.𝔫.MinimiserSetting B.Kₘ B.hr B.hG K.eMc := { huse with
    isMinimalOrbit := B.hKₘ
    R₂_mul_M₁_le := by rw [S.hCL]; exact (Nat.le_mul_of_pos_left _ hL₀).trans (by rw [← mul_assoc]; exact hMc)
    eMc_le_eM₂ := S.heMc }
  have hM₁ : (1 : ℝ) ≤ (C.M : ℝ) := Nat.one_le_cast.2 (Nat.one_le_pow _ _ C.L_pos)
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (C.M : ℝ) ^ 7 * ε₁ := ⟨_, rfl⟩
  have hqτ : q ≤ τ := hq ▸ h7
  have hεq : ε₁ ≤ q := by rw [hq]; exact le_mul_of_one_le_left hε₀.le (one_le_pow₀ hM₁)
  have hq₀ : 0 < q := hε₀.trans_le hεq
  have h7' : C₂₄ * (C.M : ℝ) ^ 7 * ε₁ ≤ c₁₄ := by
    rw [mul_assoc, ← hq]
    exact (mul_le_mul_of_nonneg_left (hqτ.trans τ₅) hC₂₄₀.le).trans (mul_div_cancel₀ c₁₄ hC₂₄₀.ne').le
  -- the averages of the gauge field in the components
  obtain ⟨V, hV⟩ : ∃ V : GField G (C.cellNum n), V = fieldAverage C.toScales B.hr n hn U := ⟨_, rfl⟩
  have hsm : (S.A.h𝒳.chainNewSeq S.A.hL).HasSmallPlaquettesOn ((C.pi n S.t.1.label.ord_le).unionSites D.Y ∩ (S.t.1.label.supportPlus ∪ S.t.1.label.treatedRegion S.ξ.treated)) U (ε₁ / 2) :=
    DomainSeq.HasSmallPlaquettesOn.of_restrict_mem_regularFields (half_pos hε₀).le hU
  have hplaq : ∀ X ∈ S.ξ.treated, X ⊆ D.Y → C.PlaqSmallOn n hn ((C.pi n S.t.1.label.ord_le).unionSites X) ε₁ V := fun X hX hXY ↦ by
    have hXn : (C.pi n S.t.1.label.ord_le).unionSites X ⊆ (S.A.h𝒳.chainNewSeq S.A.hL).Ω n := fun x hx ↦ by
      rw [Label.AreSmallOld.chainNewSeq_Ω, chainNewΩ, ite_eq_left le_rfl]
      exact mem_union_right _ (mem_treatedRegion.2 ⟨X, hX, hx⟩)
    have hXT : (C.pi n S.t.1.label.ord_le).unionSites X ⊆ (C.pi n S.t.1.label.ord_le).unionSites D.Y ∩ (S.t.1.label.supportPlus ∪ S.t.1.label.treatedRegion S.ξ.treated) := fun x hx ↦
      mem_inter.2 ⟨CubeGrid.unionSites_mono hXY hx, mem_union_right _ (mem_treatedRegion.2 ⟨X, hX, hx⟩)⟩
    have h : C.PlaqSmallOn n hn ((C.pi n S.t.1.label.ord_le).unionSites X) (2 * (ε₁ / 2)) (fieldAverage C.toScales B.hr n hn U) :=
      Scales.plaqSmallOn_fieldAverage B.hr hn ((CubeGrid.isUnion_unionSites X).of_dvd (C.cells_side_dvd_pi S.t.1.label.ord_le)) (half_pos hε₀).le
        (by rw [S.hCL, ← hcr]; linarith only [hε₁, τ₄, hε₀]) fun p hp ↦ hsm n hn p.1 p.2.1 p.2.2 ((mem_plaquettesIn.1 hp).2.trans (subset_inter hXT hXn))
    rw [hV]
    rwa [mul_div_cancel₀ ε₁ two_ne_zero] at h
  -- the fields of the boxes
  obtain ⟨z, hz⟩ : ∃ z : Finset (C.pi n S.t.1.label.ord_le).Idx → BoxPairCentre C n G, ∀ X, z X = S.t.1.label.boxPairCentreAt (S.op n) X S.A.𝔫 (S.A.R X) K.c₉ K.B₈ (B.Kd.trivialRadius B.Kₘ.a₁v) B.Kd.B₆ ε₁ V := ⟨_, fun _ ↦ rfl⟩
  have hbox : ∀ X, ∃ WΛ W₁ : GField G (C.cellNum n), ∀ hX : X ∈ S.ξ.treated, (X ⊆ D.Y →
      (∀ b ∈ S.t.1.label.treatedBoxBonds (S.op n) X, WΛ.toConfig b.1 b.2 = S.t.1.label.boxPairBackgroundAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (z X) V.toConfig b.1 b.2) ∧
      (∀ b ∈ S.t.1.label.treatedBoxBonds (S.op n) X, W₁.toConfig b.1 b.2 = S.t.1.label.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (z X) V.toConfig n b.1 b.2) ∧
      (S.A.h𝒳 X hX).BoxPairProperty S.A.hL S.A.𝔫 (S.A.R X) S.A.size (z X) V.toConfig (C₂₄ * q) ∧
      (∀ b ∈ C.bondsMeeting n S.t.1.label.ord_le (S.t.1.label.treatedBox (S.op n).toOperationParams X), WΛ b.1 b.2 = S.A.𝔫.cubeTest.boxBackground S.A.𝔫.𝔱 n S.t.1.label.ord_le ((C.pi n S.t.1.label.ord_le).unionSites X) (S.t.1.label.treatedBox (S.op n).toOperationParams X) S.A.size (LatticeSymm.ofSignedPerm (S.A.R X)) V b.1 b.2) ∧
      S.A.𝔫.cubeTest.BoxBackgroundProperty S.A.𝔫.𝔱 n S.t.1.label.ord_le ((C.pi n S.t.1.label.ord_le).unionSites X) (S.t.1.label.treatedBox (S.op n).toOperationParams X) S.A.size V (K.B₈ * (C.M : ℝ) ^ 6 * ε₁) (C₁₄ * (C.M : ℝ) ^ 7 * ε₁ / 5) (B.Kₘ.B₃ * K.B₈ * (C.M : ℝ) ^ 6 * ε₁)) ∧
      (¬ X ⊆ D.Y → WΛ = 1 ∧ W₁ = 1) := fun X ↦ by
    by_cases hX : X ∈ S.ξ.treated
    swap
    · exact ⟨1, 1, fun h ↦ absurd h hX⟩
    by_cases hXY : X ⊆ D.Y
    swap
    · exact ⟨1, 1, fun _ ↦ ⟨fun h ↦ absurd h hXY, fun _ ↦ ⟨rfl, rfl⟩⟩⟩
    obtain ⟨WΛ, W₁, h⟩ := HB C S.A.hL S.A.𝔫 hset h𝔱 n S.t.1.label (S.op n) X (S.A.h𝒳 X hX) ε₁ hε₀ (h16.trans τ₁) (h5.trans τ₁) h7' V (hplaq X hX hXY) (S.A.R X)
    rw [← S.hsize.2, ← hz X, mul_assoc C₂₄, ← hq] at h
    exact ⟨WΛ, W₁, fun _ ↦ ⟨fun _ ↦ h, fun h' ↦ absurd hXY h'⟩⟩
  choose WΛ W₁ hbox using hbox
  obtain ⟨VΛ, hVΛ⟩ : ∃ VΛ : GField G (C.cellNum n), VΛ = S.t.1.label.glueBoxes (S.op n) S.ξ.treated WΛ 1 := ⟨_, rfl⟩
  obtain ⟨W₀, hW₀⟩ : ∃ W₀ : Data G C.toScales, W₀ = Function.update (1 : Data G C.toScales) n (S.t.1.label.glueBoxes (S.op n) S.ξ.treated W₁ 1) := ⟨_, rfl⟩
  have hVΛX : ∀ X ∈ S.ξ.treated, ∀ b ∈ S.t.1.label.treatedBoxBonds (S.op n) X, VΛ b.1 b.2 = WΛ X b.1 b.2 := fun X hX b hb ↦ by
    rw [hVΛ]
    exact S.A.h𝒳.glueBoxes_of_mem hX hb
  have hW₀X : ∀ X ∈ S.ξ.treated, ∀ b ∈ S.t.1.label.treatedBoxBonds (S.op n) X, W₀ n b.1 b.2 = W₁ X b.1 b.2 := fun X hX b hb ↦ by
    rw [hW₀, Function.update_self]
    exact S.A.h𝒳.glueBoxes_of_mem hX hb
  have hnear : S.t.1.label.IsNearBoxFields (S.op n).toOperationParams S.ξ.treated W₀ VΛ (2 * (C₂₄ * q)) := by
    classical
    refine S.A.h𝒳.isNearBoxFields_of_subset (𝒴 := S.ξ.treated.filter (· ⊆ D.Y)) (by positivity) ?_ fun X hX hXY b hb ↦ ?_
    · refine Label.AreSmallOld.isNearBoxFields_of_boxPairProperty (P := S.op n) (fun X hX ↦ S.A.h𝒳 X (mem_filter.1 hX).1) S.A.hL (𝔫 := S.A.𝔫) (s := S.A.size) (R := S.A.R) (z := z) (Vn := V.toConfig) (fun X hX ↦ ((hbox X (mem_filter.1 hX).1).1 (mem_filter.1 hX).2).2.2.1) (fun X hX b hb ↦ ?_) fun X hX b hb ↦ ?_
      · rw [hVΛX X (mem_filter.1 hX).1 b hb]
        exact ((hbox X (mem_filter.1 hX).1).1 (mem_filter.1 hX).2).1 b hb
      · rw [hW₀X X (mem_filter.1 hX).1 b hb]
        exact ((hbox X (mem_filter.1 hX).1).1 (mem_filter.1 hX).2).2.1 b hb
    · have hXY' : ¬ X ⊆ D.Y := fun h ↦ hXY (mem_filter.2 ⟨hX, h⟩)
      obtain ⟨e₁, e₂⟩ : WΛ X = 1 ∧ W₁ X = 1 := (hbox X hX).2 hXY'
      rw [hVΛX X hX b hb, hW₀X X hX b hb, e₁, e₂]
      exact ⟨rfl, rfl⟩
  -- the centres of the data of the label
  have hlab : ∀ X, ∃ (Z : S.t.1.label.RealCentre (S.op n).toOperationParams X S.A.𝔫.cubeTest.hG) (Wd : Data G C.toScales), ∀ hX : X ∈ S.ξ.treated, X ⊆ D.Y₂ →
      ((S.A.h𝒳 X hX).IsRealFields S.A.hL S.A.𝔫 ε₁ V (fc X).old (fc X).box Z.coord ∧ (fc X).starForms S.t.1.label X = Z.coord.toForms) ∧
      Z.data.toComplex = (S.A.h𝒳 X hX).lastStageDataAt (P := S.op n) S.A.hL S.A.𝔫 B.Kₘ B.Kd K.c₉ K.B₈ ε₁ (S.A.R X) V V.toConfig (fc X).box (fc X).old.toComplex ∧
      (S.A.h𝒳 X hX).IsRegularCentre S.A.hL S.A.𝔫 B.Kd K.nb.ε Z ∧ (S.A.h𝒳 X hX).IsBackgroundCentre (P := (S.op n).toOperationParams) S.A.hL S.A.𝔫 Z ∧
      IsRegularData S.A.𝔫.cubeTest.hr (S.t.1.label.labelSeqOn S.A.𝔫.toBoundaryParams ((C.pi n S.t.1.label.ord_le).unionSites X)) (S.t.1.label.componentSupport X) ((S.A.h𝒳 X hX).realLabelData S.A.hL S.A.𝔫 Z.data Z.coord 0) K.nb.ε ∧
      Wd = (S.A.h𝒳 X hX).realLabelData S.A.hL S.A.𝔫 Z.data Z.coord 0 := fun X ↦ by
    by_cases hX : X ∈ S.ξ.treated ∧ X ⊆ D.Y₂
    swap
    · exact ⟨S.A.centre.label X, 1, fun h h' ↦ absurd ⟨h, h'⟩ hX⟩
    obtain ⟨Bs, hreal, hstar⟩ := (hfc X hX.1 hX.2).real
    rw [← hε₁e, ← hV] at hreal
    obtain ⟨Z, h₁, rfl, h₃, h₄, h₅⟩ := HX C S.A.hL S.A.𝔫 hset h𝔱 n S.t.1.label (S.op n) X (S.A.h𝒳 X hX.1) ((S.hop.aStar_eq n).trans hSa) ε₁ hε₀ (h16.trans τ₂) (h5.trans τ₂) ((hsize X hX.1).trans τ₂) (S.A.R X) V (fc X).old (fc X).box Bs hreal
    exact ⟨Z, (S.A.h𝒳 X hX.1).realLabelData S.A.hL S.A.𝔫 Z.data Z.coord 0, fun _ _ ↦ ⟨⟨hreal, hstar⟩, h₁, h₃, h₄, h₅, rfl⟩⟩
  choose Zl Wd hlab using hlab
  -- the centre
  have hdom : S.t.1.label.IsChainDomains S.A.𝔫.toBoundaryParams S.ξ.treated D.Y₁ ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) ((C.pi n S.t.1.label.ord_le).unionSites D.Y) := hg.isChainDomains S.hY₁ hD
  have hsub₃ : (C.pi n S.t.1.label.ord_le).unionSites D.Y₃ ⊆ (C.pi n S.t.1.label.ord_le).unionSites D.Y := (CubeGrid.subset_enlargeSites _ 1 _).trans hdom.toHasChainCollars.third
  have hcomp : ∀ X ∈ S.t.1.label.componentsIn S.ξ.treated D.Y₁, X ∈ S.ξ.treated ∧ X ⊆ D.Y₂ := fun X hX ↦
    ⟨(mem_componentsIn.1 hX).1, CubeGrid.unionSites_subset_unionSites.1 ((mem_componentsIn.1 hX).2.trans hdom.toHasChainCollars.subset₁₂)⟩
  have hfa {r' : ℝ} (hr' : G.IsLogRadius r') (h : r' = B.r) : fieldAverage C.toScales hr' n hn U = V := by
    subst h
    exact hV.symm
  have hVn : Data.averages S.A.𝔫.cubeTest.hr U n = V := (dite_eq_left hn).trans (hfa S.A.𝔫.cubeTest.hr huse.r_eq)
  obtain ⟨𝒵₀, h𝒵₀⟩ : ∃ 𝒵₀ : S.t.1.label.BodyCentre (S.op n).toOperationParams G S.A.𝔫.cubeTest.hG, 𝒵₀ =
      { chain := { base := U, boxField := VΛ, cutReference := W₀, labelData := Wd, oldField := 1, field₃ := 1, field₂ := 1, field₁ := 1, radius := 0, bound := 0 }
        label := Zl, box := z, full := S.A.centre.full, free := S.A.centre.free } := ⟨_, rfl⟩
  obtain ⟨Z₀, hZ₀⟩ : ∃ Z₀ : S.t.1.label.ChainCentre G, Z₀ = 𝒵₀.chainOf S.ξ.treated fc := ⟨_, rfl⟩
  have z₁ : Z₀.base = U := by rw [hZ₀, h𝒵₀]; rfl
  have z₂ : Z₀.boxField = VΛ := by rw [hZ₀, h𝒵₀]; rfl
  have z₃ : Z₀.cutReference = W₀ := by rw [hZ₀, h𝒵₀]; rfl
  have z₄ : Z₀.labelData = Wd := by rw [hZ₀, h𝒵₀]; rfl
  have hΛ : ∀ X ∈ S.ξ.treated, X ⊆ D.Y₃ → C.PlaqSmallOn n S.t.1.label.ord_le ((C.pi n S.t.1.label.ord_le).unionSites X) (K.B₈ * (C.M : ℝ) ^ 6 * ε₁) (S.t.1.label.chainBoxData (S.op n).toOperationParams S.ξ.treated (Data.averages S.A.𝔫.cubeTest.hr Z₀.base) Z₀.boxField n) := fun X hX hXY ↦ by
    have hXY' : X ⊆ D.Y := CubeGrid.unionSites_subset_unionSites.1 ((CubeGrid.unionSites_mono hXY).trans hsub₃)
    obtain ⟨-, -, -, k₄, k₅⟩ := (hbox X hX).1 hXY'
    rw [z₁, z₂]
    exact AreSmallOld.plaqSmallOn_chainBoxData S.A.h𝒳 hX k₅ (fun b _ ↦ (congrFun₂ hVn b.1 b.2).symm) fun b hb ↦ (hVΛX X hX b hb).trans (k₄ b hb)
  have hhold : ∀ X ∈ S.t.1.label.componentsIn S.ξ.treated D.Y₁, ∀ i hi, ∀ b ∈ S.t.1.label.toDomainSeq.layerBonds i hi, b ∈ C.bondsWithin i hi (S.t.1.label.componentInterior X) →
      b ∈ C.bondsMeeting i hi (S.t.1.label.chainNbhd (S.op n).toOperationParams (S.t.1.label.componentsIn S.ξ.treated D.Y₁) 1) → Z₀.oldField i b.1 b.2 = Z₀.labelData X i b.1 b.2 := fun X hX i hi b hb hbX hbN ↦ by
    obtain ⟨hX₁, hX₂⟩ := hcomp X hX
    obtain ⟨-, k₂, -, -, -, k₆⟩ := hlab X hX₁ hX₂
    have hi' : i ≤ n := DomainSeq.le_of_mem_layerBonds (S.t.1.label.Ω_of_lt _ n.lt_succ_self) hb
    have hbX' : b ∈ C.bondsMeeting i hi ((C.pi n S.t.1.label.ord_le).unionSites X) := Scales.bondsMeeting_mono (componentInterior_subset _) (Scales.bondsWithin_subset_bondsMeeting _ hbX)
    -- the bond meets the old region of `X` itself
    have hbW : b ∈ C.bondsMeeting i hi (S.t.1.label.oldNbhd X ((S.op n).oldOrder n) 1) := by
      have key {x : Site C.size} (hx : x ∈ S.t.1.label.chainNbhd (S.op n).toOperationParams (S.t.1.label.componentsIn S.ξ.treated D.Y₁) 1) (hxb : x ∈ S.t.1.label.componentInterior X) : x ∈ S.t.1.label.oldNbhd X ((S.op n).oldOrder n) 1 := by
        obtain ⟨X', hX', hxX'⟩ := mem_chainNbhd.1 hx
        have hX'₁ : X' ∈ S.ξ.treated := (hcomp X' hX').1
        have he : X' = X := eq_of_mem_unionSites_of_mem_largeComponents (S.A.h𝒳 X' hX'₁).mem_largeComponents (S.A.h𝒳 X hX₁).mem_largeComponents
          (componentInterior_subset _ ((S.A.h𝒳 X' hX'₁).oldNbhd_one_subset_componentInterior_two hxX')) (componentInterior_subset _ hxb)
        rwa [he] at hxX'
      obtain ⟨hb₁, hb₂⟩ := Scales.mem_bondsWithin.1 hbX
      exact Scales.mem_bondsMeeting.2 ((Scales.mem_bondsMeeting.1 hbN).imp (fun h ↦ key h hb₁) fun h ↦ key h hb₂)
    have hb₀ : b ∈ ((S.A.h𝒳 X hX₁).stageLocalSeq S.A.hL S.A.𝔫 0).layerBonds i hi := (S.A.h𝒳 X hX₁).mem_layerBonds_stageLocalSeq_zero S.A.hL S.A.𝔫 hb hbX
    rw [Label.IsSmallOld.lastStageDataAt_eq] at k₂
    have e₁ : Z₀.oldField i b.1 b.2 = (fc X).old i b.1 b.2 := by rw [hZ₀]; exact BodyCentre.chainOf_oldField S.A.h𝒳 hX₁ hi' hbX'
    rw [e₁, z₄, k₆]
    exact ((S.A.h𝒳 X hX₁).realLabelData_apply_of_mem_bondsMeeting (P := S.op n) k₂ (Zl X).coord hb₀ ((S.A.h𝒳 X hX₁).mem_bondsWithin_oldNbhd_three_of_mem_bondsMeeting S.A.hL S.A.𝔫 hb₀ hbW) hbW).symm
  have hshell : ∀ X ∈ S.t.1.label.componentsIn S.ξ.treated D.Y₁, ∀ i hi, ∀ b ∈ S.t.1.label.toDomainSeq.layerBonds i hi, b ∈ C.bondsWithin i hi (S.t.1.label.componentInterior X) →
      b ∉ C.bondsMeeting i hi (S.t.1.label.componentInterior X 2) → Z₀.labelData X i b.1 b.2 = Data.averages S.A.𝔫.cubeTest.hr Z₀.base i b.1 b.2 := fun X hX i hi b hb hbX hbI ↦ by
    obtain ⟨hX₁, hX₂⟩ := hcomp X hX
    obtain ⟨-, k₂, -, -, -, k₆⟩ := hlab X hX₁ hX₂
    have hi' : i ≤ n := DomainSeq.le_of_mem_layerBonds (S.t.1.label.Ω_of_lt _ n.lt_succ_self) hb
    have hbX' : b ∈ C.bondsWithin i hi ((C.pi n S.t.1.label.ord_le).unionSites X) := Scales.bondsWithin_mono (componentInterior_subset _) hbX
    -- outside `X^{∼-2}` the component lies in the last domain, so that the bond has the order `n`
    have hΩn : (C.cells i hi).centre b.2 ∈ S.t.1.label.Ω n := by
      by_contra h
      refine hbI (Scales.mem_bondsMeeting.2 (.inl ?_))
      rw [← (S.A.h𝒳 X hX₁).unionSites_sdiff_Ω_eq_componentInterior_two]
      exact mem_sdiff.2 ⟨(Scales.mem_bondsWithin.1 hbX').1, h⟩
    have hie : i = n := by
      by_contra hne
      exact ((S.t.1.label.toDomainSeq.mem_layerBonds).1 hb).2.1 (S.t.1.label.toDomainSeq.Ω_anti (by omega : i + 1 ≤ n) hΩn)
    subst hie
    have hb₀ : b ∈ ((S.A.h𝒳 X hX₁).stageLocalSeq S.A.hL S.A.𝔫 0).layerBonds i hi := (S.A.h𝒳 X hX₁).mem_layerBonds_stageLocalSeq_zero S.A.hL S.A.𝔫 hb hbX
    rw [Label.IsSmallOld.lastStageDataAt_eq] at k₂
    rw [z₄, k₆, z₁, (S.A.h𝒳 X hX₁).realLabelData_eq_cubeData (P := S.op i) S.A.hL S.A.𝔫 k₂ (U := V) (fun _ _ ↦ rfl) (Zl X).coord 0 (S.A.h𝒳 X hX₁).oldOrder_lt.le hb₀ hbX' hbI, cubeData_self, hVn]
  have hregU : SupportField.restrict ((C.pi n S.t.1.label.ord_le).unionSites D.Y ∩ (S.t.1.label.supportPlus ∪ S.t.1.label.treatedRegion S.ξ.treated)) Z₀.base ∈
      regularFields (S.A.h𝒳.chainNewSeq S.A.hL) ((C.pi n S.t.1.label.ord_le).unionSites D.Y ∩ (S.t.1.label.supportPlus ∪ S.t.1.label.treatedRegion S.ξ.treated)) B.hG (ε₁ / 2) := by rw [z₁]; exact hU
  have hc₁ : (B.L : ℝ) ^ 2 * (ε₁ / 2) ≤ c₀ := by
    have h : (B.L : ℝ) ^ 2 * τ ≤ c₀ := (mul_le_mul_of_nonneg_left τ₃ hL2.le).trans (mul_div_cancel₀ c₀ hL2.ne').le
    exact (mul_le_mul_of_nonneg_left (by linarith only [hε₁, hε₀] : ε₁ / 2 ≤ τ) hL2.le).trans h
  have hc₂ : ε₁ / 2 ≤ c₀ := (le_mul_of_one_le_left (half_pos hε₀).le hLr).trans hc₁
  -- the constants of the three links
  have hη : K.B₈ * (C.M : ℝ) ^ 6 * ε₁ ≤ K.B₈ * q := by
    rw [mul_assoc, hq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM₁ (by norm_num)) hε₀.le) (zero_le_one.trans hB₈)
  have hconst : 2 * ((B.L : ℝ) ^ 2 * (B.Kₘ.B₃ * max (2 * ((B.L : ℝ) ^ 2 * (B.Kₘ.B₃ * max (2 * ((B.L : ℝ) ^ 2 * (ε₁ / 2))) (K.B₈ * (C.M : ℝ) ^ 6 * ε₁)))) (K.B₈ * (C.M : ℝ) ^ 6 * ε₁ + 4 * (2 * (C₂₄ * q))))) ≤ K.nb.ε := by
    have s₁ : max (2 * ((B.L : ℝ) ^ 2 * (ε₁ / 2))) (K.B₈ * (C.M : ℝ) ^ 6 * ε₁) ≤ A₁ * q := by
      have t₁ : (B.L : ℝ) ^ 2 * ε₁ ≤ (B.L : ℝ) ^ 2 * q := mul_le_mul_of_nonneg_left hεq hL2.le
      have t₂ : 0 ≤ (B.L : ℝ) ^ 2 * q := mul_nonneg hL2.le hq₀.le
      have t₃ : 0 ≤ K.B₈ * q := mul_nonneg (zero_le_one.trans hB₈) hq₀.le
      rw [hA₁, add_mul]
      exact max_le (by linarith only [t₁, t₃]) (by linarith only [hη, t₂])
    have s₂ : 2 * ((B.L : ℝ) ^ 2 * (B.Kₘ.B₃ * max (2 * ((B.L : ℝ) ^ 2 * (ε₁ / 2))) (K.B₈ * (C.M : ℝ) ^ 6 * ε₁))) ≤ 2 * ((B.L : ℝ) ^ 2 * (B.Kₘ.B₃ * A₁)) * q := by
      have t : 2 * ((B.L : ℝ) ^ 2 * (B.Kₘ.B₃ * (A₁ * q))) = 2 * ((B.L : ℝ) ^ 2 * (B.Kₘ.B₃ * A₁)) * q := by ring
      rw [← t]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s₁ hB₃) hL2.le) zero_le_two
    have s₃ : max (2 * ((B.L : ℝ) ^ 2 * (B.Kₘ.B₃ * max (2 * ((B.L : ℝ) ^ 2 * (ε₁ / 2))) (K.B₈ * (C.M : ℝ) ^ 6 * ε₁)))) (K.B₈ * (C.M : ℝ) ^ 6 * ε₁ + 4 * (2 * (C₂₄ * q))) ≤ A₂ * q := by
      have t₁ : 0 ≤ 2 * ((B.L : ℝ) ^ 2 * (B.Kₘ.B₃ * A₁)) * q := mul_nonneg hA₁' hq₀.le
      have t₂ : 0 ≤ (K.B₈ + 8 * C₂₄) * q := mul_nonneg (by linarith only [hB₈, hC₂₄₀]) hq₀.le
      have t₃ : (K.B₈ + 8 * C₂₄) * q = K.B₈ * q + 4 * (2 * (C₂₄ * q)) := by ring
      rw [hA₂, add_mul]
      exact max_le (by linarith only [s₂, t₂]) (by linarith only [hη, t₁, t₃])
    have s₄ : A₃ * q ≤ K.nb.ε := (mul_le_mul_of_nonneg_left (hqτ.trans τ₆) hA₃₀.le).trans (mul_div_cancel₀ _ hA₃₀.ne').le
    have s₅ : 2 * ((B.L : ℝ) ^ 2 * (B.Kₘ.B₃ * (A₂ * q))) + q = A₃ * q := by rw [hA₃]; ring
    have s₆ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s₃ hB₃) hL2.le) (zero_le_two (α := ℝ))
    linarith only [s₄, s₅, s₆, hq₀]
  obtain ⟨Z, ⟨y₁, y₂, y₃, y₄, y₅⟩, hZ⟩ := HZ (K := B.Kₘ) (Kd := B.Kd) (eMc := K.eMc) B.hKₘ B.moved hMc S.A hset hg S.hY₁ hDne (D := D) hD Z₀ (α := ε₁ / 2) (η := K.B₈ * (C.M : ℝ) ^ 6 * ε₁) (δ := 2 * (C₂₄ * q)) (ε := K.nb.ε) (half_pos hε₀).le hc₁ hc₂ (by positivity) hregU hΛ
    (by rw [z₂, z₃]; exact hnear) (fun X hX ↦ by rw [z₄, (hlab X (hcomp X hX).1 (hcomp X hX).2).2.2.2.2.2]; exact (hlab X (hcomp X hX).1 (hcomp X hX).2).2.2.2.2.1) hhold hshell hconst hBε hCdε
  obtain ⟨𝒵, h𝒵⟩ : ∃ 𝒵 : S.t.1.label.BodyCentre (S.op n).toOperationParams G S.A.𝔫.cubeTest.hG, 𝒵 = { 𝒵₀ with chain := Z } := ⟨_, rfl⟩
  have w₁ : 𝒵.chain = Z := by rw [h𝒵]
  have w₂ : 𝒵.label = Zl := by rw [h𝒵, h𝒵₀]
  have w₃ : 𝒵.box = z := by rw [h𝒵, h𝒵₀]
  have w₄ : 𝒵.chainOf S.ξ.treated fc = Z := by
    have h : 𝒵.chainOf S.ξ.treated fc = { 𝒵.chain with oldField := (𝒵₀.chainOf S.ξ.treated fc).oldField } := rfl
    rw [h, w₁, ← hZ₀, ← y₄]
  have w₅ : (𝒵.chainOf S.ξ.treated fc).base = U := by rw [w₄, y₁, z₁]
  refine ⟨𝒵, by rw [w₁, y₁, z₁], ?_⟩
  exact {
    stage := by
      rintro D' rfl
      exact ⟨hD, rfl⟩
    component := by
      rintro D' rfl X hX hXD
      obtain ⟨⟨k₀, k₁⟩, k₂, k₃, k₄, -, k₆⟩ := hlab X hX hXD
      change (S.withCentre 𝒵).IsComponentField hX (fc X) (Cb * S.Φ.ρ.ρ₁ n) (fieldAverage C.toScales B.hr n S.t.1.label.ord_le (𝒵.chainOf S.ξ.treated fc).base)
      rw [w₅, ← hV, ← hε₁e]
      have hl : (𝒵.label X) = Zl X := congrFun w₂ X
      exact {
        isRealFields := by change (S.A.h𝒳 X hX).IsRealFields S.A.hL S.A.𝔫 ε₁ V (fc X).old (fc X).box (𝒵.label X).coord; rw [hl]; exact k₀
        starForms_eq := by change (fc X).starForms S.t.1.label X = (𝒵.label X).coord.toForms; rw [hl]; exact k₁
        data_eq := by change (𝒵.label X).data.toComplex = _; rw [hl]; exact k₂
        isBackgroundCentre := by change (S.A.h𝒳 X hX).IsBackgroundCentre (P := (S.op n).toOperationParams) S.A.hL S.A.𝔫 (𝒵.label X); rw [hl]; exact k₄
        labelRadius := by change (𝒵.label X).radius = _ ∧ (𝒵.label X).bound = _; rw [hl, K.hKd]; exact ⟨k₃.radius_eq, k₃.bound_eq⟩
        labelData_eq := by change 𝒵.chain.labelData X = (S.A.h𝒳 X hX).realLabelData S.A.hL S.A.𝔫 (𝒵.label X).data (𝒵.label X).coord 0; rw [hl, w₁, y₅, z₄]; exact k₆
        old_eq := (hfc X hX hXD).old_eq
        old_le := (hfc X hX hXD).old_le }
    pairFunction := hEp
    readsCurrent := hEr
    torus := htor
    box := fun X hX hXY ↦ by
      change 𝒵.box X = S.t.1.label.boxPairCentreAt (S.op n) X S.A.𝔫 (S.A.R X) K.c₉ K.B₈ (B.Kd.trivialRadius B.Kₘ.a₁v) B.Kd.B₆ (Cb * S.Φ.ρ.ρ₁ n) (fieldAverage C.toScales B.hr n S.t.1.label.ord_le (𝒵.chainOf S.ξ.treated fc).base)
      rw [w₅, ← hV, ← hε₁e, w₃, hz]
    centre := by
      rintro D' rfl
      have hZ' : (S.withCentre 𝒵).A.IsRealCentre B.Kd K.nb.ε D' Z := {
        isChainCentre := hZ.isChainCentre
        regular₃ := hZ.regular₃
        centre₃ := hZ.centre₃
        regular₂ := hZ.regular₂
        centre₂ := hZ.centre₂
        regular₁ := hZ.regular₁
        centre₁ := hZ.centre₁ }
      change (S.withCentre 𝒵).A.IsRealCentre K.nb.Kd K.nb.ε D' (𝒵.chainOf S.ξ.treated fc)
      rw [w₄, K.hKd]
      exact hZ'
    regular := by
      change SupportField.restrict _ (𝒵.chainOf S.ξ.treated fc).base ∈ _
      rw [w₅]
      exact regularFields_mono ((by linarith only [hε₀] : ε₁ / 2 ≤ ε₁).trans_eq hε₁e) hU
    axial := by
      rintro D' rfl
      change ∀ x ∈ (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D'.Y₃)).X, ∀ m < (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x,
        (TransportRule.mean C.toScales S.A.𝔫.cubeTest.hr S.A.𝔫.cubeTest.hG).chainStep S.A.𝔫.cubeTest.hr ((SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D'.Y₃)).X (𝒵.chainOf S.ξ.treated fc).base).extend 1) m x = 1
      rw [w₅]
      exact hax
    boxField := fun X hX hXY b hb ↦ by
      change 𝒵.chain.boxField.toConfig b.1 b.2 = S.t.1.label.boxPairBackgroundAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (𝒵.box X) (fieldAverage C.toScales S.A.𝔫.cubeTest.hr n S.t.1.label.ord_le (𝒵.chainOf S.ξ.treated fc).base).toConfig b.1 b.2
      rw [w₅, hfa S.A.𝔫.cubeTest.hr huse.r_eq, w₁, y₂, z₂, w₃, ← ((hbox X hX).1 hXY).1 b hb]
      exact congrArg ((↑) : G.carrier → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hVΛX X hX b hb)
    cutReference := fun X hX hXY b hb ↦ by
      change 𝒵.chain.cutReference.toComplex n b.1 b.2 = S.t.1.label.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (𝒵.box X) (fieldAverage C.toScales S.A.𝔫.cubeTest.hr n S.t.1.label.ord_le (𝒵.chainOf S.ξ.treated fc).base).toConfig n b.1 b.2
      rw [w₅, hfa S.A.𝔫.cubeTest.hr huse.r_eq, w₁, y₃, z₃, w₃, ← ((hbox X hX).1 hXY).2.1 b hb]
      exact congrArg ((↑) : G.carrier → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hW₀X X hX b hb)
    halfRegular := hhalf
    nonempty := hDne }

end CoreLean.WilsonLoop

end
