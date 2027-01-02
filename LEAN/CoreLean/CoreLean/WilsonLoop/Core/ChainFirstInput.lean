module

public import CoreLean.WilsonLoop.Core.ChainSecondTransform
public import CoreLean.WilsonLoop.Core.LinkCharts
public import CoreLean.WilsonLoop.Core.LinkStepFamily
public import CoreLean.WilsonLoop.Core.PlainEvaluation
public import CoreLean.WilsonLoop.Core.PlainEvaluationGauge

/-!
# The first link of a chain as an input of the comparison with the plain chain

Core, `def:chain-pair`(iii), `lem:chain-far`, "The domain of the third link": the data of the first link at a pair are small moves of the data of its centre, and the averages of the field of the centre are, up to the transformation of the boxes, near those of the base.

* `MinimiserConstants.IsMinimalOrbit.exists_chainInput_first`: **the first link as an input of the comparison**.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers}

/-- **The first link as an input of the comparison with the plain chain** (Core, `def:chain-pair`(iii), `lem:chain-far`): there are `c > 0` and `A ≥ 1`, which depend on the numbers of the minimisers only. Let the data of the first link at the centre be regular with the constant `ε`, let the field of the boxes at the centre be the transform by `h₀` of a field within `ϑ_f` of the averages of the base, and let `h₀` be `1` outside the boxes. Let the configuration of the pair be a move of the base of the size `t`, let the fields of its boxes be within `ϑ_f` of those of the centre, and let the chain field be at most `t` in the units of the layers. Then the data at the pair are moves of those of the centre of the size `At + ϑ_f`, the averages of the field of the centre are moves of those of the base of the size `6ϑ_f` in the gauge of the boxes, and this gauge is `1` outside the boxes. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_chainInput_first (hK : K.IsMinimalOrbit hr hG) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ ⦃eMc : ℕ⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc → ∀ ⦃C : CubeSystem⦄ ⦃𝔫 : StageNumbers C G⦄, 𝔫.MinimiserSetting K hr hG eMc →
      ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃P : ROperationParams⦄ ⦃𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)⦄ (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) ⦃J : ℓ.ChainDomains⦄ ⦃hg : 𝔫.toBoundaryParams.eMc + 1 ≤ C.mT + C.k⦄,
      (C.grid (𝔫.toBoundaryParams.eMc + 1) hg).IsUnion J.Y₁ → Cubes.IsUnionOfComponents 𝒳 J.Y₃ →
      letI 𝔟 := 𝔫.toBoundaryParams
      letI Y₃ := (C.pi n ℓ.ord_le).unionSites J.Y₃
      letI D₃ := h𝒳.newSeqOn 𝔟 hL Y₃
      letI W₃ := Y₃ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)
      letI N₃ := h𝒳.chainNewSeq hL
      ∀ ⦃ε ϑf t : ℝ⦄ ⦃ν : FlowNumbers⦄ ⦃Z : ℓ.ChainCentre G⦄ ⦃U₀ : GField G C.size⦄ ⦃A₀ : Form1 N C.size⦄ ⦃I : ℓ.ChainArguments N⦄ ⦃V₀ : Finset (C.pi n ℓ.ord_le).Idx → GField G (C.cellNum n)⦄ ⦃h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)⦄,
      0 ≤ ε → ε ≤ K.a₁v → K.B₃ * ε ≤ c → 0 ≤ ϑf → ϑf ≤ 1 / 64 → 0 ≤ t → t ≤ c →
      -- the centre of the link
      IsRegularData 𝔟.hr D₃ W₃ (h𝒳.firstLink 𝔟 hL Z).data ε → D₃.IsCentreAt 𝔟.hr 𝔟.hG W₃ K.a₀v K.a₁v Kd ε (h𝒳.firstLink 𝔟 hL Z).data (h𝒳.firstLink 𝔟 hL Z) →
      D₃.IsRegularCentre 𝔟.hr 𝔟.hG (h𝒳.firstSetting 𝔟 hL Y₃).Y ν.a₀v ν.a₁v (h𝒳.firstLink 𝔟 hL Z) → ν.radius ≤ Z.radius → Z.bound = ν.bound →
      -- the boxes at the centre
      (∀ X ∈ 𝒳, X ⊆ J.Y₃ → ∀ y ∉ (C.cells n ℓ.ord_le).pointsIn (ℓ.treatedBox P.toOperationParams X), h₀ X y = 1) →
      (∀ X ∈ 𝒳, X ⊆ J.Y₃ → G.IsMoveOn (ℓ.treatedBoxBonds P X) (fieldAverage C.toScales 𝔟.hr n ℓ.ord_le Z.base).toConfig ϑf (V₀ X).toConfig) →
      (∀ X ∈ 𝒳, X ⊆ J.Y₃ → ∀ b ∈ ℓ.treatedBoxBonds P X, Z.boxField.toConfig b.1 b.2 = (h₀ X • V₀ X).toConfig b.1 b.2) →
      -- the pair
      SupportField.restrict W₃ U₀ = SupportField.restrict W₃ Z.base → (∀ i ≤ C.k, IsComplexMoveOn G t t (C.spacing i) (W₃ ∩ N₃.Ω i) U₀ A₀ 0 (fun _ ↦ 1) I.config) →
      (∀ X ∈ 𝒳, X ⊆ J.Y₃ → G.IsMoveOn (ℓ.treatedBoxBonds P X) Z.boxField.toConfig ϑf I.boxField) → (∀ b ∈ bondsIn W₃, I.form₃ b.1 b.2 ∈ G.lieC ∧ N₃.spacingAt b.2 * ‖I.form₃ b.1 b.2‖ ≤ t) →
      ∃ h₃ : Site C.size → G.carrier,
        D₃.IsPlainInput D₃ 𝔟.hr 𝔟.hG W₃ W₃ K.a₀v K.a₁v Kd ε (A * t + ϑf) (6 * ϑf) Z.base (h𝒳.firstLink 𝔟 hL Z) (N₃.linkData (ℓ.pairBoxData P.toOperationParams 𝒳 I.boxField I.config) I.form₃ I.config) h₃ ∧
        ∀ x ∈ Y₃ \ ℓ.treatedBoxRegion P.toOperationParams 𝒳, D₃.cellGauge (fun x ↦ (h₃ x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) x = 1 := by
  obtain ⟨c₀, hc₀, H₀⟩ := hK.exists_plainInput (Kd := Kd)
  obtain ⟨c₁, A₁, hc₁, hA₁, H₁⟩ := DomainSeq.exists_isMoveOn_averages_of_isComplexMoveOn (N := N) (G := G) hr hG L
  obtain ⟨c₂, A₂, hc₂, hA₂, H₂⟩ := exists_isBaseStepChart_of_isComplexMoveOn (N := N) (G := G) hG L
  obtain ⟨c₃, A₃, hc₃, hA₃, H₃⟩ := exists_isMoveOn_of_isBaseStepChart (N := N) (G := G) hr hG L
  obtain ⟨c₄, hc₄, H₄⟩ := DomainSeq.exists_averagesAgree (N := N) (G := G) hr (h := max 1 ((L - 1) / 2)) (le_max_left _ _)
  have hA₁₀ : 0 < A₁ := one_pos.trans_le hA₁
  have hA₂₀ : 0 < A₂ := one_pos.trans_le hA₂
  have hA₃₀ : 0 < A₃ := one_pos.trans_le hA₃
  have hL₀ : (0 : ℝ) < (L : ℝ) ^ 2 + 1 := by positivity
  refine ⟨min c₀ (min (min c₁ c₂) (min (c₃ / A₂) (min c₃ c₄ / ((L : ℝ) ^ 2 + 1)))), A₁ + A₃ * A₂, by positivity, by linarith only [hA₁, mul_pos hA₃₀ hA₂₀], ?_⟩
  intro eMc hMc C 𝔫 h𝔫 n ℓ P 𝒳 h𝒳 hL J hg hY₁ hY₃ ε ϑf t ν Z U₀ A₀ I V₀ h₀ hε hεa hεc hϑ hϑ₁ ht htc hreg hcen hrc hrad hbd hone hV₀ hZb hU₀ hmove hbox hform
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  simp only [le_min_iff] at hεc htc
  obtain ⟨-, ⟨htc₁, htc₂⟩, htc₃, htL⟩ := htc
  have hA₂t : A₂ * t ≤ c₃ := (le_div_iff₀' hA₂₀).1 htc₃
  have hLt : (C.L : ℝ) ^ 2 * t ≤ min c₃ c₄ := by
    have h : ((C.L : ℝ) ^ 2 + 1) * t ≤ min c₃ c₄ := (le_div_iff₀' hL₀).1 htL
    linarith only [h, ht, show ((C.L : ℝ) ^ 2 + 1) * t = (C.L : ℝ) ^ 2 * t + t by ring]
  have hLt₀ : 0 ≤ (C.L : ℝ) ^ 2 * t := mul_nonneg (sq_nonneg _) ht
  have hrad₀ : C.toScales.blockRadius = max 1 ((C.L - 1) / 2) := by
    have h := C.toScales.L_eq_two_mul_blockRadius_add_one
    omega
  have h11 : 11 ≤ C.L := by omega
  have hRM : 2 * C.L ≤ 27 * C.L ^ C.eM := C.toScales.mul_L_le_mul_pow (by norm_num) (𝔫.one_le_eMc.trans 𝔫.toBoundaryParams.eMc_le_eM)
  -- the sets
  obtain ⟨Y₃, hY₃e⟩ : ∃ Y₃ : Finset (Site C.size), Y₃ = (C.pi n ℓ.ord_le).unionSites J.Y₃ := ⟨_, rfl⟩
  obtain ⟨W₃, hW₃e⟩ : ∃ W₃ : Finset (Site C.size), W₃ = (C.pi n ℓ.ord_le).unionSites J.Y₃ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳) := ⟨_, rfl⟩
  obtain ⟨⟨S₃, hS₃⟩, -, -⟩ := h𝔟.plainOperationSupports h𝒳 hL J hY₁
  have HW₃ : (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites J.Y₃)).MinimiserHyp 𝔫.cubeTest.hr S₃.sites 𝔫.cubeTest.hG K.a₀v K.a₁v K.B₃ := hK.minimiserHyp (h𝔫.fits le_rfl (by norm_num) _) S₃
  have hS₃W : S₃.sites = W₃ := hS₃.trans hW₃e.symm
  rw [hS₃W] at HW₃
  have hW₃Y {x : Site C.size} (hx : x ∈ W₃) : x ∈ (C.pi n ℓ.ord_le).unionSites J.Y₃ := (Finset.mem_inter.1 (hW₃e ▸ hx)).1
  have hblock : (h𝒳.chainNewSeq hL).IsBlockUnion W₃ := by
    obtain ⟨S', hS'⟩ := h𝔟.exists_support_toDomainSeq_eq_linkSupport ℓ
    have hΩ : (h𝒳.chainNewSeq hL).Ω 1 ⊆ ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳 := by
      have h := (h𝒳.chainNewUnionSupport hL h𝔟.eM₁_le_eM (h𝔟.R₂_mul_M₁_le.trans (Nat.pow_le_pow_right C.L_pos 𝔫.toBoundaryParams.eMc_le_eM)) S').Ω_one_subset
      exact h.trans (congrArg (· ∪ ℓ.treatedRegion 𝒳) hS').subset
    rw [hW₃e]
    exact (DomainSeq.isBlockUnion_of_isUnion ℓ.ord_le (ℓ.isUnion_cells_unionSites J.Y₃) fun x _ ↦ DomainSeq.sc_le_of_notMem (by rw [AreSmallOld.chainNewSeq_Ω_succ]; exact Finset.notMem_empty x)).inter (DomainSeq.isBlockUnion_of_Ω_one_subset hΩ)
  rw [← hW₃e] at hreg hcen hU₀ hmove hform
  -- the bonds of the link
  have hmeet {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites J.Y₃)).layerBonds i hi) : b ∈ C.bondsMeeting i hi ((h𝒳.chainNewSeq hL).Ω i) :=
    Scales.bondsMeeting_mono (DomainSeq.localisedSeq_Ω_subset i) (Scales.mem_bondsMeeting.2 ((DomainSeq.mem_layerBonds _).1 hb).1)
  have hcell {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites J.Y₃)).layerBonds i hi) (hbW : b ∈ C.bondsWithin i hi W₃) : C.bondCells hi b ⊆ W₃ :=
    HW₃.containsLayerBlocks i hi b hb (Scales.mem_bondsWithin.1 hbW).1 (Scales.mem_bondsWithin.1 hbW).2
  have hbase {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hbc : C.bondCells hi b ⊆ W₃) : (Data.averages 𝔫.cubeTest.hr U₀).toComplex i b.1 b.2 = (Data.averages 𝔫.cubeTest.hr Z.base).toComplex i b.1 b.2 :=
    congrArg (fun g : G.carrier ↦ (g : (Matrix (Fin N) (Fin N) ℂ)ˣ)) (Data.averages_apply_congr_of_restrict_eq hU₀ hi hbc)
  have hU : (h𝒳.chainNewSeq hL).PlaqDevLE W₃ t U₀ := fun j hj p hp ↦ (hmove j hj).plaq_le p hp
  have hpl {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites J.Y₃)).layerBonds i hi) (hbW : b ∈ C.bondsWithin i hi W₃) : C.PlaqLeOnBlocks hi b U₀ ((C.L : ℝ) ^ 2 * t) :=
    hU.plaqLeOnBlocks ht hRM hi (hmeet hb) (hcell hb hbW)
  have hav : (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites J.Y₃)).AveragesAgree 𝔫.cubeTest.hr W₃ U₀ :=
    H₄ hrad₀ fun i hi b hb hbW x ν' κ hx ↦ (hpl hb hbW x ν' κ hx).trans (hLt.trans (min_le_right _ _))
  -- the base and the pair as complex moves, with the chain field
  have hmove₀ : ∀ j ≤ C.k, IsComplexMoveOn G t t (C.spacing j) (W₃ ∩ (h𝒳.chainNewSeq hL).Ω j) U₀ 0 0 (fun _ ↦ 1) U₀.toConfig := fun j hj ↦
    { plaq_le := (hmove j hj).plaq_le
      eqOn := fun b _ ↦ by rw [smul_zero, moveC_zero]; exact (congrFun (congrFun (Config.gauge_one U₀.toConfig) b.1) b.2).symm
      base_le := fun b _ ↦ ⟨(G.lieCSubmodule 𝔫.cubeTest.hG).zero_mem, by simpa only [Pi.zero_apply, norm_zero, mul_zero] using ht⟩
      form_le := fun b _ ↦ ⟨(G.lieCSubmodule 𝔫.cubeTest.hG).zero_mem, by simpa only [Pi.zero_apply, norm_zero, mul_zero] using ht⟩
      gauge_mem := (hmove j hj).gauge_mem
      gauge_le := (hmove j hj).gauge_le }
  have hmove₁ : ∀ j ≤ C.k, IsComplexMoveOn G t t (C.spacing j) (W₃ ∩ (h𝒳.chainNewSeq hL).Ω j) U₀ A₀ I.form₃ (fun _ ↦ 1) I.config := fun j hj ↦
    { plaq_le := (hmove j hj).plaq_le
      eqOn := (hmove j hj).eqOn
      base_le := (hmove j hj).base_le
      form_le := fun b hb ↦ by
        obtain ⟨k₁, k₂⟩ := hform b (bondsIn_mono Finset.inter_subset_left hb)
        have hsc : j ≤ (h𝒳.chainNewSeq hL).toDomSeq.sc b.2 := ((h𝒳.chainNewSeq hL).toDomSeq.mem_iff b.2 j).1 ((h𝒳.chainNewSeq hL).mem_toDomSeq_Ω.2 (Finset.mem_inter.1 (mem_bondsIn.1 hb).1).2)
        exact ⟨k₁, (mul_le_mul_of_nonneg_right (C.spacing_monotone hsc) (norm_nonneg _)).trans k₂⟩
      gauge_mem := (hmove j hj).gauge_mem
      gauge_le := (hmove j hj).gauge_le }
  -- the gauge of the boxes
  obtain ⟨h₃, hh₃⟩ : ∃ h₃ : Site C.size → G.carrier, ∀ x, (h₃ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) = ℓ.glueTransform 𝒳 (fun X y ↦ (h₀ X y : (Matrix (Fin N) (Fin N) ℂ)ˣ)) x :=
    ⟨fun x ↦ ⟨_, h𝒳.glueTransform_mem x⟩, fun _ ↦ rfl⟩
  have hh₃' : (fun x ↦ (h₃ x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) = ℓ.glueTransform 𝒳 (fun X y ↦ (h₀ X y : (Matrix (Fin N) (Fin N) ℂ)ˣ)) := funext hh₃
  have hlink : (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites J.Y₃)).IsLinkCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑf (SupportField.restrict (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites J.Y₃)).X Z.base) (fun x ↦ (h₃ x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) (h𝒳.firstLink 𝔫.toBoundaryParams hL Z) := by
    rw [hh₃']
    exact h𝒳.isLinkCentre_firstLink hY₃ hϑ hrc hrad hbd hV₀ hone hZb
  refine ⟨h₃, ?_, by rw [hh₃']; exact (h𝒳.plainBoxGauges hL 𝔫.toBoundaryParams (Y₃ := J.Y₃) (Y₂ := J.Y₃) hY₃ Finset.Subset.rfl hone (fun _ ↦ 1)).1⟩
  have hAt : 0 ≤ (A₁ + A₃ * A₂) * t := mul_nonneg (by positivity) ht
  have hmain : ∀ i (hi : i ≤ C.k), G.IsMoveOn ((h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites J.Y₃)).layerBonds i hi ∩ C.bondsWithin i hi W₃) ((h𝒳.firstLink 𝔫.toBoundaryParams hL Z).data.toComplex i) ((A₁ + A₃ * A₂) * t + ϑf)
      ((h𝒳.chainNewSeq hL).linkData (ℓ.pairBoxData P.toOperationParams 𝒳 I.boxField I.config) I.form₃ I.config i) := by
    intro i hi b hb
    obtain ⟨hbl, hbW⟩ := Finset.mem_inter.1 hb
    have hbc : C.bondCells hi b ⊆ W₃ := hcell hbl hbW
    by_cases hbD : b ∈ (h𝒳.chainNewSeq hL).layerBonds i hi
    · have e₁ : (h𝒳.firstLink 𝔫.toBoundaryParams hL Z).data i b.1 b.2 = ℓ.chainBoxData P.toOperationParams 𝒳 (Data.averages 𝔫.cubeTest.hr Z.base) Z.boxField i b.1 b.2 := Data.piecewise_apply_of_mem hi hbD
      by_cases hbΛ : b ∈ ℓ.chainBoxBonds P.toOperationParams 𝒳 i hi
      · -- the bonds of the boxes
        obtain ⟨rfl, hbm⟩ := mem_chainBoxBonds.1 hbΛ
        obtain ⟨X, hX, hbX⟩ := exists_mem_treatedBoxBonds hbm
        have hXY : X ⊆ J.Y₃ := by
          obtain ⟨k₁, k₂⟩ := Scales.mem_bondsWithin.1 hbW
          have key {x : Site C.size} (hx : x ∈ ℓ.treatedBox P.toOperationParams X) (hxW : x ∈ W₃) : X ⊆ J.Y₃ :=
            hY₃ X hX ⟨(C.pi i ℓ.ord_le).cubeOf x, Finset.mem_inter.2 ⟨CubeGrid.mem_unionSites.1 ((h𝒳 X hX).treatedBox_subset_unionSites hx), CubeGrid.mem_unionSites.1 (hW₃Y hxW)⟩⟩
          rcases Scales.mem_bondsMeeting.1 hbX with h | h
          exacts [key h k₁, key h k₂]
        obtain ⟨Q, hQ, hQn, hQe⟩ := hbox X hX hXY b hbX
        refine ⟨Q, hQ, hQn.trans (le_add_of_nonneg_left hAt), ?_⟩
        have e₂ : ℓ.chainBoxData P.toOperationParams 𝒳 (Data.averages 𝔫.cubeTest.hr Z.base) Z.boxField i b.1 b.2 = Z.boxField b.1 b.2 := by
          refine (Data.piecewise_apply_of_mem hi hbΛ).trans ?_
          simp [Data.ofLayer]
        rw [DomainSeq.linkData_of_mem hi hbD, pairBoxData_of_mem_treatedBoxBonds hX hbX, hQe, Data.toComplex_apply, e₁, e₂]
        rfl
      · -- the other inner bonds
        obtain ⟨Q, hQ, hQn, hQe⟩ := H₁ (S := C.toScales) rfl C.two_le_mT (h𝒳.chainNewSeq hL) hRM ht htc₁ hmove hi (hmeet hbl) hbc b (Finset.mem_singleton_self b)
        have e₂ : ℓ.chainBoxData P.toOperationParams 𝒳 (Data.averages 𝔫.cubeTest.hr Z.base) Z.boxField i b.1 b.2 = Data.averages 𝔫.cubeTest.hr Z.base i b.1 b.2 := Data.piecewise_apply_of_notMem hi hbΛ
        have e₃ : ℓ.pairBoxData P.toOperationParams 𝒳 I.boxField I.config i b.1 b.2 = C.complexAverages I.config i b.1 b.2 := ComplexData.piecewise_apply_of_notMem hi hbΛ
        refine ⟨Q, hQ, hQn.trans ?_, ?_⟩
        · linarith only [hϑ, mul_nonneg (mul_nonneg hA₃₀.le hA₂₀.le) ht, show (A₁ + A₃ * A₂) * t = A₁ * t + A₃ * A₂ * t by ring]
        · rw [DomainSeq.linkData_of_mem hi hbD, e₃, hQe, hbase hbc, Data.toComplex_apply, Data.toComplex_apply, e₁, e₂]
    · -- the outer bonds
      have hbΩ : C.bondCells hi b ⊆ W₃ ∩ (h𝒳.chainNewSeq hL).Ω i :=
        Finset.subset_inter hbc (DomainSeq.bondCells_subset_of_notMem_layerBonds hRM (DomainSeq.hasCollar_univ (D := h𝒳.chainNewSeq hL)) h𝒳.chainNewSeq_Ω_succ hbl hbD).2
      have hq : ∀ y, y = b.2 ∨ y = b.2 + unit _ b.1 → ∃ l ∈ G.lieC, ‖l‖ ≤ t ∧ (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ) = expU (Complex.I • l) * ((1 : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) := fun _ _ ↦
        ⟨0, (G.lieCSubmodule 𝔫.cubeTest.hG).zero_mem, by rwa [norm_zero], by rw [smul_zero, expU_zero, one_mul, Subgroup.coe_one]⟩
      have g₀ := (H₂ (S := C.toScales) rfl h11 C.two_le_mT (h𝒳.chainNewSeq hL) hRM hi b (q := fun _ ↦ 1) ht htc₂ hblock hbΩ hmove₀ hq).1
      have g₁ := (H₂ (S := C.toScales) rfl h11 C.two_le_mT (h𝒳.chainNewSeq hL) hRM hi b (q := fun _ ↦ 1) ht htc₂ hblock hbΩ hmove₁ hq).2
      obtain ⟨Q, hQ, hQn, hQe⟩ := H₃ (S := C.toScales) rfl C.two_le_mT hi b hLt₀ (hLt.trans (min_le_left _ _)) (mul_nonneg hA₂₀.le ht) hA₂t (hpl hbl hbW) g₀ g₁ b (Finset.mem_singleton_self b)
      have e₁ : (h𝒳.firstLink 𝔫.toBoundaryParams hL Z).data i b.1 b.2 = Data.averages 𝔫.cubeTest.hr Z.base i b.1 b.2 := Data.piecewise_apply_of_notMem hi hbD
      have e₂ : C.complexAverages U₀.toConfig i b.1 b.2 = (Data.averages 𝔫.cubeTest.hr U₀).toComplex i b.1 b.2 := by
        rw [Scales.complexAverages_of_le _ hi, hav i hi b hbl hbW, Data.toComplex_apply, Data.averages_apply_of_le _ _ hi]
      refine ⟨Q, hQ, hQn.trans ?_, ?_⟩
      · linarith only [hϑ, mul_nonneg hA₁₀.le ht, show (A₁ + A₃ * A₂) * t = A₁ * t + A₃ * (A₂ * t) by ring]
      · rw [DomainSeq.linkData_of_notMem hi hbD, ← Scales.complexAverages_of_le _ hi, hQe, e₂, hbase hbc, Data.toComplex_apply, Data.toComplex_apply, e₁]
  rw [← hW₃e]
  have hfit : K.Fits (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites J.Y₃)).D' := h𝔫.fits le_rfl (by norm_num) _
  rw [← hS₃W] at hreg hcen hmain ⊢
  exact H₀ (𝔖 := h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites J.Y₃)) hfit S₃ hS₃.subset hε hεa hεc.1 hϑ hϑ₁ hlink hreg hcen hmain

end CoreLean.WilsonLoop

end
