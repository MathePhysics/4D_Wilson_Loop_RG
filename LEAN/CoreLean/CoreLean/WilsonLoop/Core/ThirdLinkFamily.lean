module

public import CoreLean.WilsonLoop.Core.LinkFamily
public import CoreLean.WilsonLoop.Core.ThirdOuterFamily

/-!
# The third link over a family of pairs

Core, `def:chain-pair`(v), `prop:chain-membership`(iii): for a family of pairs, holomorphic along the segment from `-i` to `i` and real at the real parameters near zero, the third configuration is holomorphic along the segment and real at the real parameters near zero, and so are the averages of the second and of the third configuration on the bonds of the common refinement of their sequences.
These are the hypotheses of `MinimiserConstants.IsMinimalOrbit.exists_family_thirdConfig` on the averages.

## Main statements

* `MinimiserConstants.IsMinimalOrbit.exists_analytic_thirdConfig`: **the third configuration over a family**.
-/

@[expose] public section

open Filter Set Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label AverageHolo

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- **The third configuration over a family of pairs** (Core, `def:chain-pair`(v), `prop:chain-membership`(iii)): there are `c > 0`, `ϱ`, `C`, and `ρ > 0`, depending on `G` and on the numbers of `thm:minimiser` and `thm:background-field` only, with the following property.  Let the regular data of the third link be regular with the constant `0 < ε ≤ c`, and let `A(z)` be a family of
arguments of the chain, for which the data of the third link are moves of the regular data by at most `η ≤ ε/18` on the segment from `-i` to `i`, and whose data `𝖵^{(0)}[𝐔]` on the inner bonds are holomorphic on the segment and real at the real `z` near zero.  Let the second configurations be a family `IsFamilyMoveOn` with the forms `𝐇₁(z)` on `(Y₁ ∩ W') ∖ 𝒲₂`.
Then the averages of `c₁(z)` and of `c₂(z)` on the bonds of the layers of the common refinement are holomorphic on the segment and real at the real `z` near zero; so is `c₁(z)` on the bonds of `Y₁ ∩ W'`, and it is `(e^{ia₀F(z)}U)^{w(z)}` near the segment, with the field `U` of the centre and with `F` and `w` holomorphic, real at the real `z` near zero, and at most `Cε`. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_analytic_thirdConfig [ConnectedSpace G.carrier] (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) :
    ∃ c ϱ C ρ : ℝ, 0 < c ∧ 0 ≤ C ∧ 0 < ρ ∧ ∀ ⦃eMc : ℕ⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc → ∀ ⦃C' : CubeSystem⦄ (hL : 28 ≤ C'.L) ⦃𝔫 : StageNumbers C' G⦄, 𝔫.MinimiserSetting K hr hG eMc →
      ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C' n⦄ ⦃P : OperationParams⦄ ⦃𝒳 : Finset (Finset (C'.pi n ℓ.ord_le).Idx)⦄ (h𝒳 : ℓ.AreSmallOld P 𝒳) ⦃Y₁ Y₂ Y₃ : Finset (Site C'.size)⦄, (∃ hg, (C'.grid (𝔫.toBoundaryParams.eMc + 1) hg).IsUnion Y₁) → (C'.cells n ℓ.ord_le).IsUnion Y₁ →
      (∀ X ∈ 𝒳, ((C'.pi n ℓ.ord_le).unionSites X ∩ Y₁).Nonempty → (C'.pi n ℓ.ord_le).unionSites X ⊆ Y₁) →
      ∀ ⦃Z : ℓ.ChainCentre G⦄ ⦃ε : ℝ⦄, 0 < ε → ε ≤ c → IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) (Y₁ ∩ ℓ.linkSupport) (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data ε →
      (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG (Y₁ ∩ ℓ.linkSupport) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z) → ∀ ⦃η : ℝ⦄, 0 ≤ η → 18 * η ≤ ε →
      ∀ ⦃A : ℂ → ℓ.ChainArguments N⦄, letI c₁ := fun z ↦ h𝒳.thirdConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₁ Y₂ Y₃ Z (A z); letI c₂ := fun z ↦ h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₂ Y₃ Z (A z)
      (∀ y ∈ Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ C'.k), G.IsMoveOn ((ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ ℓ.linkSupport)) ((ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data.toComplex i) η
        (ℓ.toDomainSeq.linkData (Z.pairLabelData P 𝒳 (A (y * Complex.I)) Y₁) (A (y * Complex.I)).form₁ (c₂ (y * Complex.I)) i)) →
      (∀ y ∈ Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ C'.k), ∀ b ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ ℓ.linkSupport), b ∈ ℓ.toDomainSeq.layerBonds i hi → AnalyticAt ℂ (fun z ↦ (Z.pairLabelData P 𝒳 (A z) Y₁ i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) →
      (∀ᶠ x : ℝ in 𝓝 0, ∀ i (hi : i ≤ C'.k), ∀ b ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ ℓ.linkSupport), b ∈ ℓ.toDomainSeq.layerBonds i hi → Z.pairLabelData P 𝒳 (A x) Y₁ i b.1 b.2 ∈ G.carrier) →
      ∀ ⦃U₀ : GField G C'.size⦄ ⦃B : ℂ → Form1 N C'.size⦄ ⦃k : ℂ → Site C'.size → (Matrix (Fin N) (Fin N) ℂ)ˣ⦄, ℓ.toDomainSeq.IsFamilyMoveOn G ρ (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) U₀ B (fun z ↦ (A z).form₁) k c₂ →
      -- the averages
      letI bonds i (hi : i ≤ C'.k) := (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport))
      ((∀ y ∈ Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ C'.k), ∀ b ∈ bonds i hi, AnalyticAt ℂ (fun z ↦ (C'.complexAverages (c₁ z) i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧
        (∀ y ∈ Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ C'.k), ∀ b ∈ bonds i hi, AnalyticAt ℂ (fun z ↦ (C'.complexAverages (c₂ z) i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧
        (∀ᶠ x : ℝ in 𝓝 0, ∀ i (hi : i ≤ C'.k), ∀ b ∈ bonds i hi, C'.complexAverages (c₁ x) i b.1 b.2 ∈ G.carrier) ∧ ∀ᶠ x : ℝ in 𝓝 0, ∀ i (hi : i ≤ C'.k), ∀ b ∈ bonds i hi, C'.complexAverages (c₂ x) i b.1 b.2 ∈ G.carrier) ∧
      -- the configuration
      ((∀ y ∈ Icc (-1 : ℝ) 1, ∀ b ∈ bondsIn (Y₁ ∩ ℓ.linkSupport), AnalyticAt ℂ (fun z ↦ (c₁ z b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧ ∀ᶠ x : ℝ in 𝓝 0, ∀ b ∈ bondsIn (Y₁ ∩ ℓ.linkSupport), c₁ x b.1 b.2 ∈ G.carrier) ∧
      ∃ (F : ℂ → Form1 N C'.size) (w : ℂ → Site C'.size → (Matrix (Fin N) (Fin N) ℂ)ˣ), (∀ᶠ x : ℝ in 𝓝 0, (∀ μ z, F x μ z ∈ G.lie) ∧ ∀ z, w x z ∈ G.carrier) ∧ ∀ y ∈ Icc (-1 : ℝ) 1, (∀ μ x, AnalyticAt ℂ (fun z ↦ F z μ x) (y * Complex.I)) ∧
        (∀ x, AnalyticAt ℂ (fun z ↦ (w z x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧ ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsSmoothLayerMove G (Y₁ ∩ ℓ.linkSupport) Z.field₁.toConfig (fun _ ↦ C * ε) (F z) (w z) (c₁ z) := by
  obtain ⟨c, ϱ, C, ρ₁, hc, hC, hρ₁, hlink⟩ := hK.exists_analytic_linkMinimiser hS
  obtain ⟨ρ₂, hρ₂, hav⟩ := DomainSeq.exists_analytic_averages hr hG L
  refine ⟨c, ϱ, C, min ρ₁ ρ₂, hc, hC, by positivity, ?_⟩
  intro eMc hMc hϱ C' hL 𝔫 h𝔫 n ℓ P 𝒳 h𝒳 Y₁ Y₂ Y₃ hY₁ hYu hYX Z ε hε hεc hV₁ hZ₁ η hη hηε A hm hin hinr U₀ B k h
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  obtain ⟨W₁, hW₁⟩ := h𝔟.exists_support_labelSeqOn_linkSupport (ℓ := ℓ) hY₁.choose_spec
  obtain ⟨W', hW'⟩ := h𝔟.exists_support_commonSeqOn h𝒳 hL hY₁.choose_spec
  have hpow : (C'.L : ℝ) ^ 𝔫.cubeTest.eMc ≤ ((27 * C'.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left (C'.L ^ 𝔫.cubeTest.eMc) (by norm_num : 0 < 27)
  have hfit (D : DomainSeq C'.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.heMc 27) : K.Fits D := h𝔫.fits le_rfl (by norm_num) D
  have H₁ := (hK.minimiserHyp (hfit _) W₁).containsLayerBlocks
  have H' := (hK.minimiserHyp (hfit _) W').containsLayerBlocks
  rw [hW₁] at H₁
  rw [hW'] at H'
  have hsub : Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport) ⊆ Y₁ ∩ ℓ.linkSupport := Finset.inter_subset_inter_left Finset.inter_subset_right
  have hT : ℓ.toDomainSeq.IsBlockUnion (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) :=
    (DomainSeq.isBlockUnion_of_isUnion ℓ.ord_le hYu fun x _ ↦ DomainSeq.sc_le_of_notMem (D := ℓ.toDomainSeq) (Finset.eq_empty_iff_forall_notMem.1 (ℓ.Ω_of_lt (n + 1) n.lt_succ_self) x)).inter
      ((h𝒳.isBlockUnion_chainNbhd (by norm_num)).compl.inter (DomainSeq.isBlockUnion_of_Ω_one_subset (ℓ.hasCollar_linkSupport hL).Ω_one_subset))
  have hLe : 2 * C'.L ≤ 27 * C'.L ^ C'.eM := C'.two_mul_L_le_mul_pow_eM
  -- the blocks of the outer bonds
  have hout : ∀ i (hi : i ≤ C'.k), ∀ b ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ ℓ.linkSupport), b ∉ ℓ.toDomainSeq.layerBonds i hi → C'.bondCells hi b ⊆ (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) ∩ ℓ.toDomainSeq.Ω i := by
    intro i hi b hb hb₀
    obtain ⟨hb₁, hb₂⟩ := Finset.mem_inter.1 hb
    have hcells := H₁ i hi b hb₁ (Scales.mem_bondsWithin.1 hb₂).1 (Scales.mem_bondsWithin.1 hb₂).2
    have hcY := hcells.trans Finset.inter_subset_left
    refine Finset.subset_inter (Finset.subset_inter hcY (Finset.subset_inter ((h𝒳.bondCells_subset_compl_chainNbhd_of_mem_layerBonds_labelSeqOn hL hYX hb₁ hb₀ hcY).trans (Finset.compl_subset_compl.2 (chainNbhd_mono (by norm_num)))) (hcells.trans Finset.inter_subset_right))) ?_
    obtain ⟨-, y, hy, hyΩ, -⟩ := DomainSeq.exists_end_mem_Ω_succ_of_notMem_layerBonds (ℓ.Ω_of_lt (n + 1) n.lt_succ_self) hb₁ hb₀
    refine DomainSeq.bondCells_subset_Ω_of_mem_bondsMeeting hLe hi (Nat.le_succ i) (Scales.mem_bondsMeeting.2 ?_)
    rcases hy with rfl | rfl
    exacts [.inl hyΩ, .inr hyΩ]
  -- the bonds of the refinement
  have hbond : ∀ i (hi : i ≤ C'.k), ∀ b ∈ (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)),
      b ∈ C'.bondsMeeting i hi ((ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).Ω i) ∧ b ∈ C'.bondsMeeting i hi (ℓ.toDomainSeq.Ω i) ∧ C'.bondCells hi b ⊆ Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport) := by
    intro i hi b hb
    obtain ⟨hb₁, hb₂⟩ := Finset.mem_inter.1 hb
    have h₁ := Scales.bondsMeeting_mono (hj := hi) (h𝒳.commonSeqOn_Ω_subset_labelSeqOn 𝔫.toBoundaryParams hL (Y := Y₁) i) (Scales.mem_bondsMeeting.2 ((DomainSeq.mem_layerBonds _).1 hb₁).1)
    exact ⟨h₁, Scales.bondsMeeting_mono (DomainSeq.localisedSeq_Ω_subset i) h₁, H' i hi b hb₁ (Scales.mem_bondsWithin.1 hb₂).1 (Scales.mem_bondsWithin.1 hb₂).2⟩
  obtain ⟨a₂, r₂⟩ := hav rfl C'.two_le_mT hLe (h.mono (min_le_right _ _))
  rw [← hW₁, h𝔫.a₀v_eq, h𝔫.a₁v_eq] at hZ₁
  rw [← hW₁] at hV₁ hm hin hinr hout
  have key := hlink C'.two_le_mT (hfit _) (hϱ.trans hpow) hMc le_rfl (D₀ := ℓ.toDomainSeq) W₁ hε hεc hV₁ hZ₁ hη hηε (V := fun z ↦ Z.pairLabelData P 𝒳 (A z) Y₁) (H := fun z ↦ (A z).form₁) (W₀ := fun z ↦ h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₂ Y₃ Z (A z)) hm hin hinr hT hout (h.mono (min_le_left _ _))
  rw [hW₁] at key
  obtain ⟨hU, a₁, r₁, hF⟩ := key
  refine ⟨⟨fun y hy i hi b hb ↦ a₁ y hy i hi b (hbond i hi b hb).1 ((hbond i hi b hb).2.2.trans hsub), fun y hy i hi b hb ↦ a₂ y hy i hi b (hbond i hi b hb).2.1 (hbond i hi b hb).2.2, ?_, ?_⟩, hU, hF⟩
  · exact r₁.mono fun x hx i hi b hb ↦ hx i hi b (hbond i hi b hb).1 ((hbond i hi b hb).2.2.trans hsub)
  · exact r₂.mono fun x hx i hi b hb ↦ hx i hi b (hbond i hi b hb).2.1 (hbond i hi b hb).2.2

end CoreLean.WilsonLoop

end
