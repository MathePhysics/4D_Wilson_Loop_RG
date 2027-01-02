module

public import CoreLean.WilsonLoop.Core.ChainAtPair
public import CoreLean.WilsonLoop.Core.ChainDomains
public import CoreLean.WilsonLoop.Core.LinkCharts

/-!
# The data of the third link in charts over the gauge field of the centre

Core, `def:chain-pair`(v), the proof of `prop:third-configuration` ("Boundary bonds"), and `lem:third-exists`: the data of the third link at a pair near the centre are moves of its regular data. On the outer bonds the second configurations of the pair and of the centre have charts over the gauge field `U` of
the centre in one gauge.

## Main statements

* `Label.AreSmallOld.exists_isMoveOn_thirdLink`: the charts on the outer bonds, and the data of the link.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The data of the third link at a pair are moves of those of the centre** (Core, `def:chain-pair`(v), `lem:third-exists`): there are `c > 0` and `K ≥ 1`, depending on `G`, `r` and `L` only. Let `T` contain the cells of the bonds at which the link reads the second configuration, let the second configurations `c₂` of the pair and
`c₂[U]` of the centre be on `T` transforms of moves of `U` of the size `s ≤ c`, with transformations which are close to the same transformation `q`, and let the pair and the data of its components be moves of those of the centre of the size `s`. Then on the outer bonds `c₂[U]` and the gauged move of `c₂` have charts of the
size `Ks` over `U` in the gauge `q`, and the data of the third link at the pair are moves of its regular data of the size `Ks`. -/
theorem Label.AreSmallOld.exists_isMoveOn_thirdLink (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧ ∀ {C : CubeSystem}, C.L = L → 28 ≤ C.L → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (_ : ℓ.AreSmallOld P 𝒳) {𝔟 : BoundaryParams C G} {Z : ℓ.ChainCentre G} {Y₁ Y T : Finset (Site C.size)} {α : ℝ}, 𝔟.r = r →
      (ℓ.labelSeqOn 𝔟 Y₁).ContainsLayerBlocks Y → ℓ.toDomainSeq.IsBlockUnion T → (∀ i (hi : i ≤ C.k), ∀ b ∈ (ℓ.labelSeqOn 𝔟 Y₁).layerBonds i hi ∩ C.bondsWithin i hi Y, b ∉ ℓ.toDomainSeq.layerBonds i hi → C.bondCells hi b ⊆ T ∩ ℓ.toDomainSeq.Ω i) →
      0 ≤ α → ℓ.toDomainSeq.PlaqDevLE Y α Z.base → (ℓ.labelSeqOn 𝔟 Y₁).AveragesAgree 𝔟.hr Y Z.base → ℓ.toDomainSeq.OuterAveragesAgree (ℓ.labelSeqOn 𝔟 Y₁) 𝔟.hr Y Z.field₂ →
      ∀ {s s₀ : ℝ} {F Fc F₀ : Form1 N C.size} {k kc : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {q : Site C.size → G.carrier} {c₂ : Config N C.size} {A : ℓ.ChainArguments N},
        -- the second configurations of the pair and of the centre
        (∀ j ≤ C.k, IsComplexMoveOn (S := C.toScales) G s s (C.spacing j) (T ∩ ℓ.toDomainSeq.Ω j) Z.base F A.form₁ k c₂) → (∀ x ∈ T, ∃ l ∈ G.lieC, ‖l‖ ≤ s ∧ k x = expU (Complex.I • l) * (q x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) →
        (∀ j ≤ C.k, IsComplexMoveOn (S := C.toScales) G s s (C.spacing j) (T ∩ ℓ.toDomainSeq.Ω j) Z.base Fc 0 kc Z.field₂.toConfig) → (∀ x ∈ T, ∃ l ∈ G.lieC, ‖l‖ ≤ s ∧ kc x = expU (Complex.I • l) * (q x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) →
        -- the pair, and the data of its components
        EqOnBondsIn Y A.config (expMul (C.spacing 0 : ℂ) F₀ Z.base.toConfig) → (∀ j ≤ C.k, ∀ d ∈ bondsIn (Y ∩ ℓ.toDomainSeq.Ω j), F₀ d.1 d.2 ∈ G.lieC ∧ C.spacing j * ‖F₀ d.1 d.2‖ ≤ s₀) →
        (∀ X ∈ ℓ.componentsIn 𝒳 Y₁, ∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi ∩ C.bondsWithin i hi (ℓ.componentInterior X), G.IsMoveOn {b} ((Z.labelData X).toComplex i) s (A.labelData X i)) →
        0 ≤ s → s ≤ c → (C.L : ℝ) ^ 2 * α ≤ c → C.L * s₀ ≤ s →
        ∀ i (hi : i ≤ C.k), (∀ b ∈ (ℓ.labelSeqOn 𝔟 Y₁).layerBonds i hi ∩ C.bondsWithin i hi Y, C.PlaqLeOnBlocks hi b Z.base ((C.L : ℝ) ^ 2 * α) ∧
            (b ∉ ℓ.toDomainSeq.layerBonds i hi → IsBaseStepChart (S := C.toScales) hi b Z.base q Z.field₂.toConfig (K * s) ∧ IsBaseStepChart (S := C.toScales) hi b Z.base q (ℓ.toDomainSeq.gaugedMove A.form₁ c₂) (K * s))) ∧
          G.IsMoveOn ((ℓ.labelSeqOn 𝔟 Y₁).layerBonds i hi ∩ C.bondsWithin i hi Y) ((ℓ.thirdLink P 𝒳 𝔟 Y₁ Z).data.toComplex i) (K * s) (ℓ.toDomainSeq.linkData (Z.pairLabelData P 𝒳 A Y₁) A.form₁ c₂ i) := by
  obtain ⟨c₁, K₁, hc₁, hK₁, H₁⟩ := exists_isBaseStepChart_of_isComplexMoveOn hG L
  obtain ⟨c₂', K₂, hc₂, hK₂, H₂⟩ := exists_isMoveOn_of_isBaseStepChart hr hG L
  have hK₁' : 0 < K₁ := one_pos.trans_le hK₁
  have hK₂' : 0 < K₂ := one_pos.trans_le hK₂
  refine ⟨min c₁ (min c₂' (c₂' / K₁)), K₂ * K₁, by positivity, one_le_mul_of_one_le_of_one_le hK₂ hK₁, ?_⟩
  intro C hCL hL n ℓ P 𝒳 h𝒳 𝔟 Z Y₁ Y T α hrr hYc hTb hout hα hU hav hav₂ s s₀ F Fc F₀ k kc q c₂ A hc hk hcc hkc hA hF₀ hlab hs hsc hα' hs₀ i hi
  subst hrr
  have hsc₁ : s ≤ c₁ := hsc.trans (min_le_left _ _)
  have hsc₂ : K₁ * s ≤ c₂' := (le_div_iff₀' hK₁').1 (hsc.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hsK : s ≤ K₁ * s := le_mul_of_one_le_left hs hK₁
  have hsKK : K₁ * s ≤ K₂ * K₁ * s := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg hK₁'.le hs) hK₂
  have hαc : (C.L : ℝ) ^ 2 * α ≤ c₂' := hα'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα₀ : 0 ≤ (C.L : ℝ) ^ 2 * α := mul_nonneg (sq_nonneg _) hα
  have hLpos : (0 : ℝ) ≤ C.L := Nat.cast_nonneg _
  have hRM : 2 * C.L ≤ 27 * C.L ^ C.eM := C.two_mul_L_le_mul_pow_eM
  have hmeet {b} (hb : b ∈ (ℓ.labelSeqOn 𝔟 Y₁).layerBonds i hi ∩ C.bondsWithin i hi Y) : b ∈ C.bondsMeeting i hi (ℓ.toDomainSeq.Ω i) ∧ C.bondCells hi b ⊆ Y := by
    obtain ⟨hb₁, hb₂⟩ := mem_inter.1 hb
    exact ⟨Scales.bondsMeeting_mono (DomainSeq.localisedSeq_Ω_subset i) (Scales.mem_bondsMeeting.2 ((DomainSeq.mem_layerBonds _).1 hb₁).1), hYc i hi b hb₁ (Scales.mem_bondsWithin.1 hb₂).1 (Scales.mem_bondsWithin.1 hb₂).2⟩
  have hpl {b} (hb : b ∈ (ℓ.labelSeqOn 𝔟 Y₁).layerBonds i hi ∩ C.bondsWithin i hi Y) : C.PlaqLeOnBlocks hi b Z.base ((C.L : ℝ) ^ 2 * α) :=
    hU.plaqLeOnBlocks hα hRM hi (hmeet hb).1 (hmeet hb).2
  -- the charts on the outer bonds
  have hch {b} (hb : b ∈ (ℓ.labelSeqOn 𝔟 Y₁).layerBonds i hi ∩ C.bondsWithin i hi Y) (hbD : b ∉ ℓ.toDomainSeq.layerBonds i hi) :
      IsBaseStepChart (S := C.toScales) hi b Z.base q Z.field₂.toConfig (K₁ * s) ∧ IsBaseStepChart (S := C.toScales) hi b Z.base q (ℓ.toDomainSeq.gaugedMove A.form₁ c₂) (K₁ * s) := by
    have hcl := hout i hi b hb hbD
    have hend {y} (hy : y = b.2 ∨ y = b.2 + unit _ b.1) : (C.cells i hi).centre y ∈ T := by
      refine (mem_inter.1 (hcl ?_)).1
      rcases hy with rfl | rfl
      exacts [C.centre_mem_bondCells_left hi b, C.centre_mem_bondCells_right hi b]
    exact ⟨(H₁ (S := C.toScales) hCL ((by norm_num : 11 ≤ 28).trans hL) C.two_le_mT ℓ.toDomainSeq hRM hi b (T := T) (U := Z.base) (A := Fc) (H := 0) (k := kc) (W := Z.field₂.toConfig) (q := q) hs hsc₁ hTb hcl hcc fun y hy ↦ hkc _ (hend hy)).1,
      (H₁ (S := C.toScales) hCL ((by norm_num : 11 ≤ 28).trans hL) C.two_le_mT ℓ.toDomainSeq hRM hi b (T := T) (U := Z.base) (A := F) (H := A.form₁) (k := k) (W := c₂) (q := q) hs hsc₁ hTb hcl hc fun y hy ↦ hk _ (hend hy)).2⟩
  refine ⟨fun b hb ↦ ⟨hpl hb, fun hbD ↦ ⟨(hch hb hbD).1.mono hsKK, (hch hb hbD).2.mono hsKK⟩⟩, ?_⟩
  refine DomainSeq.isMoveOn_linkData (D := ℓ.toDomainSeq) 𝔟.hr (V₀ := Z.realLabelData P 𝒳 𝔟.hr Y₁) (F := Z.field₂) hi (fun b hb hbD ↦ hav₂ i hi b (mem_inter.1 hb).1 (mem_inter.1 hb).2 hbD) (fun b hb hbD ↦ ?_) fun b hb hbD ↦ ?_
  · -- the data of the label
    have e : (Z.realLabelData P 𝒳 𝔟.hr Y₁).toComplex i b.1 b.2 = Z.pairLabelData P 𝒳 Z.arguments Y₁ i b.1 b.2 := by
      rw [Data.toComplex_apply]
      exact (Z.pairLabelData_arguments_apply (hi := hi) (hr := 𝔟.hr) (hav i hi b (mem_inter.1 hb).1 (mem_inter.1 hb).2)).symm
    intro d hd
    obtain rfl := mem_singleton.1 hd
    rw [e]
    by_cases hF : d ∈ C.bondsMeeting i hi (ℓ.chainNbhd P (ℓ.componentsIn 𝒳 Y₁) 1)
    · refine ⟨0, (G.lieCSubmodule hG).zero_mem, by simpa only [norm_zero] using mul_nonneg (mul_nonneg hK₂'.le hK₁'.le) hs, ?_⟩
      rw [ChainCentre.pairLabelData, ChainCentre.pairLabelData, gluedLabelData_of_mem_chainNbhd hF, gluedLabelData_of_mem_chainNbhd hF, smul_zero, expU_zero, one_mul]
    by_cases hX : ∃ X ∈ ℓ.componentsIn 𝒳 Y₁, d ∈ C.bondsWithin i hi (ℓ.componentInterior X)
    · obtain ⟨X, hX, hdX⟩ := hX
      obtain ⟨M, hM, hMn, eM⟩ := hlab X hX i hi d (mem_inter.2 ⟨hbD, hdX⟩) d (mem_singleton_self _)
      refine ⟨M, hM, hMn.trans (hsK.trans hsKK), ?_⟩
      rw [ChainCentre.pairLabelData, ChainCentre.pairLabelData, h𝒳.gluedLabelData_of_mem_componentInterior hX hF hdX, h𝒳.gluedLabelData_of_mem_componentInterior hX hF hdX, eM]
      rfl
    · push Not at hX
      have hchart : IsBaseStepChart (S := C.toScales) hi d Z.base (fun _ ↦ 1) A.config s := by
        refine IsBaseStepChart.of_form hG (F := F₀) (hA.mono (hmeet hb).2) hs fun a ha ↦ ?_
        rcases Nat.eq_zero_or_pos i with rfl | h0
        · obtain ⟨h₁, h₂⟩ := hF₀ 0 (Nat.zero_le _) a (bondsIn_mono (subset_inter (hmeet hb).2 (by rw [DomainSeq.Ω_zero]; exact subset_univ _)) ha)
          refine ⟨h₁, (h₂.trans ?_).trans hs₀⟩
          exact le_mul_of_one_le_left ((mul_nonneg (C.spacing_pos 0).le (norm_nonneg _)).trans h₂) (by exact_mod_cast C.L_pos)
        · obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
          obtain ⟨h₁, h₂⟩ := hF₀ l (by omega) a (bondsIn_mono (subset_inter (hmeet hb).2 (DomainSeq.bondCells_subset_Ω_of_mem_bondsMeeting (D := ℓ.toDomainSeq) hRM hi le_rfl (hmeet hb).1)) ha)
          refine ⟨h₁, le_trans ?_ hs₀⟩
          rw [C.toScales.spacing_succ, mul_assoc]
          exact mul_le_mul_of_nonneg_left h₂ hLpos
      have hchart₀ : IsBaseStepChart (S := C.toScales) hi d Z.base (fun _ ↦ 1) Z.base.toConfig s := by
        refine IsBaseStepChart.of_form hG (F := 0) (fun a _ ↦ ?_) hs fun a _ ↦ ⟨(G.lieCSubmodule hG).zero_mem, by simpa only [Pi.zero_apply, norm_zero, mul_zero] using hs⟩
        simp only [expMul, Pi.zero_apply, smul_zero, expU_zero, one_mul]
      obtain ⟨M, hM, hMn, eM⟩ := H₂ (S := C.toScales) hCL C.two_le_mT hi d hα₀ hαc hs (hsK.trans hsc₂) (hpl hb) hchart₀ hchart d (mem_singleton_self _)
      refine ⟨M, hM, hMn.trans ?_, ?_⟩
      · rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hsK hK₂'.le
      · rw [ChainCentre.pairLabelData, ChainCentre.pairLabelData, gluedLabelData_of_notMem hF hX, gluedLabelData_of_notMem hF hX, eM]
        rfl
  · -- the outer bonds
    rw [mul_assoc]
    exact H₂ (S := C.toScales) hCL C.two_le_mT hi b hα₀ hαc (hs.trans hsK) hsc₂ (hpl hb) (hch hb hbD).1 (hch hb hbD).2

end CoreLean.WilsonLoop

end
