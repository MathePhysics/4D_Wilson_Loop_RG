module

public import CoreLean.WilsonLoop.Core.BaseStepForms
public import CoreLean.WilsonLoop.Core.VariationalCovariance
public import CoreLean.WilsonLoop.Core.PairLayerAverages
public import CoreLean.WilsonLoop.Core.ComplexAverageGauge
public import CoreLean.WilsonLoop.Core.ChainSettingSupport

/-!
# Distances of the data of the third link

Core, `def:chain-pair` and `prop:third-configuration`. Compare the two
averages in the same real gauge on the two cells of a bond. The average
reads the transformation only at their centres.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Label

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {i : ℕ} {r : ℝ}

private theorem baseStepCompose (hG : G.LieInput) {X Y : Matrix (Fin N) (Fin N) ℂ}
    (hX : X ∈ G.lieC) (hY : Y ∈ G.lieC) (h : ‖X‖ + ‖Y‖ ≤ 1 / 16) :
    ∃ Z ∈ G.lieC, ‖Z‖ ≤ 3 / 2 * (‖X‖ + ‖Y‖) ∧
      expU (Complex.I • X) * expU (Complex.I • Y) = expU (Complex.I • Z) := by
  have h₁ : ‖X‖ < 1 / 4 := by linarith only [h, norm_nonneg Y]
  have h₂ : ‖Y‖ < 1 / 4 := by linarith only [h, norm_nonneg X]
  refine ⟨psi X Y, psi_mem_lieC hG hX hY h₁ h₂,
    norm_psi_le_mul (h.trans (by norm_num)), ?_⟩
  simpa using (expU_inv_smul_psi (X := X) (Y := Y) one_pos
    (by simpa using h₁) (by simpa using h₂)).symm

private theorem baseStepGauged (hG : G.LieInput) {l₁ l₂ B : Matrix (Fin N) (Fin N) ℂ}
    {V h₁ h₂ : (Matrix (Fin N) (Fin N) ℂ)ˣ} (hl₁ : l₁ ∈ G.lieC) (hl₂ : l₂ ∈ G.lieC)
    (hB : B ∈ G.lieC) (hV : V ∈ G.carrier) (hh₁ : h₁ ∈ G.carrier) (hh₂ : h₂ ∈ G.carrier)
    {η : ℝ} (h₁η : ‖l₁‖ ≤ η)
    (h₂η : ‖l₂‖ ≤ η) (hBη : ‖B‖ ≤ η) (hη : η ≤ 1 / 64) :
    ∃ Y ∈ G.lieC, ‖Y‖ ≤ 6 * η ∧
      expU (Complex.I • l₁) * h₁ * (expU (Complex.I • B) * V) * (expU (Complex.I • l₂) * h₂)⁻¹ =
        expU (Complex.I • Y) * (h₁ * V * h₂⁻¹) := by
  have hl₂' : -l₂ ∈ G.lieC := (G.lieCSubmodule hG).neg_mem hl₂
  have hV' : h₁ * V * h₂⁻¹ ∈ G.carrier := mul_mem (mul_mem hh₁ hV) (inv_mem hh₂)
  have hB' := G.opNorm_Ad hh₁ B
  have hl' : ‖Ad (h₁ * V * h₂⁻¹) (-l₂)‖ = ‖l₂‖ := (G.opNorm_Ad hV' _).trans (norm_neg _)
  obtain ⟨Z, hZ, hZn, eZ⟩ := baseStepCompose hG hl₁ (G.Ad_mem_lieC_of_mem hh₁ hB) (by linarith only [h₁η, hBη, hB', hη])
  obtain ⟨Y, hY, hYn, eY⟩ := baseStepCompose hG hZ (G.Ad_mem_lieC_of_mem hV' hl₂') (by linarith)
  refine ⟨Y, hY, by linarith, ?_⟩
  have e (g : (Matrix (Fin N) (Fin N) ℂ)ˣ) (X : Matrix (Fin N) (Fin N) ℂ) :
      expU (Complex.I • Ad g X) = g * expU (Complex.I • X) * g⁻¹ := by
    rw [expU_conj, Ad_smul]
  have e₂ : expU (Complex.I • -l₂) = (expU (Complex.I • l₂))⁻¹ := by rw [smul_neg, expU_inv]
  rw [← eY, ← eZ, e, e, e₂]
  group

section

variable {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)} {U : GField G S.size}
  {W : Config N S.size} {q q' : Site S.size → G.carrier} {s t r' : ℝ}

/-- The argument bonds of `def:chain-pair` carry no additional transformation. -/
theorem IsBaseStepChart.of_form (hG : G.LieInput) {F : Form1 N S.size}
    (hw : EqOnBondsIn (S.bondCells hi b) W (expMul (S.spacing 0 : ℂ) F U.toConfig))
    (ht : 0 ≤ t) (hv : ∀ d ∈ bondsIn (S.bondCells hi b),
      F d.1 d.2 ∈ G.lieC ∧ S.spacing i * ‖F d.1 d.2‖ ≤ t) :
    IsBaseStepChart hi b U (fun _ ↦ 1) W t := by
  refine ⟨F, 1, by rwa [Config.gauge_one], hv, fun y _ ↦ ?_⟩
  exact ⟨0, (G.lieCSubmodule hG).zero_mem, by simpa using ht, by simp⟩

/-- Pass from the second configuration to the gauge of the comparison
rows in `prop:third-configuration`, at the real centre. -/
theorem IsBaseStepChart.gauge (h : IsBaseStepChart hi b U q W t)
    (hG : G.LieInput) {u : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hu : ∀ y, y = b.2 ∨ y = b.2 + unit _ b.1 →
      let x := (S.cells i hi).centre y
      ∃ l ∈ G.lieC, ‖l‖ ≤ s ∧
        u x = expU (Complex.I • l) * ((q' x * (q x)⁻¹ : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hs : t + s ≤ 1 / 16) (ht : t ≤ r') (hr : 3 / 2 * (t + s) ≤ r') :
    IsBaseStepChart hi b U q' (W.gauge u) r' := by
  obtain ⟨F, k, he, hv, hk⟩ := h
  refine ⟨F, u * k, ?_, fun d hd ↦ ⟨(hv d hd).1, (hv d hd).2.trans ht⟩, ?_⟩
  · rw [← Config.gauge_gauge]
    intro d hd
    rw [Config.gauge, Config.gauge, he d hd]
  · intro y hy
    let x := (S.cells i hi).centre y
    let g := q' x * (q x)⁻¹
    obtain ⟨l, hl, hls, el⟩ := hu y hy
    obtain ⟨B, hB, hBt, eB⟩ := hk y hy
    have hn := G.opNorm_Ad g.2 B
    obtain ⟨Z, hZ, hZn, eZ⟩ := baseStepCompose hG hl
      (G.Ad_mem_lieC_of_mem g.2 hB) (by linarith only [hn, hls, hBt, hs])
    refine ⟨Z, hZ, hZn.trans (by linarith only [hn, hls, hBt, hr]), ?_⟩
    rw [Pi.mul_apply, el, eB, ← eZ, ← Ad_smul, ← expU_conj]
    simp only [g, x, Subgroup.coe_mul, Subgroup.coe_inv]
    group

end

variable [NeZero N] [CompactSpace G.carrier]

/-- The bondwise version of the averages estimate in `lem:frame-base`. -/
theorem exists_baseStepAverages (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT →
      ∀ {i : ℕ} (hi : i ≤ S.k) (b : Fin 4 × Site (S.cellNum i))
        {U : GField G S.size} {q : Site S.size → G.carrier} {W : Config N S.size}
        {α t : ℝ}, 0 ≤ α → α ≤ c → 0 ≤ t → t ≤ c → S.PlaqLeOnBlocks hi b U α →
      IsBaseStepChart hi b U q W t →
      G.IsMoveOn {b} (((Data.averages hr U).gauge q).toComplex i) (K * t)
        (S.complexAverages W i) := by
  obtain ⟨c, K, hc, hK, H⟩ := exists_isMoveOn_fieldAverage_bondCells hr hG L
  refine ⟨min c (1 / 64 / (K + 1)), 6 * (K + 1), by positivity, by linarith, ?_⟩
  intro S hS hmT i hi b U q W α t hα hαc ht htc hp hw
  obtain ⟨F, k, he, hf, hk⟩ := hw
  have hu := H hS hmT (hn := hi) (T := {b}) (U := U) (A := F)
    hα (hαc.trans (min_le_left _ _)) (htc.trans (min_le_left _ _))
    (by simpa using hp) (by simpa using hf)
  obtain ⟨B, hB, hBt, eB⟩ := hu b (mem_singleton_self _)
  obtain ⟨l₁, hl₁, hn₁, e₁⟩ := hk _ (.inl rfl)
  obtain ⟨l₂, hl₂, hn₂, e₂⟩ := hk _ (.inr rfl)
  have hη := (le_div_iff₀' (by positivity : 0 < K + 1)).1 (htc.trans (min_le_right _ _))
  have ht' : t ≤ (K + 1) * t := by linarith only [mul_nonneg hK ht]
  obtain ⟨Y, hY, hn, eY⟩ := baseStepGauged hG hl₁ hl₂ hB
    (fieldAverage S hr i hi U b.1 b.2).2 (q ((S.cells i hi).centre b.2)).2
    (q ((S.cells i hi).centre (b.2 + unit _ b.1))).2
    (hn₁.trans ht') (hn₂.trans ht') (hBt.trans (by linarith only [ht])) hη
  intro d hd
  obtain rfl := mem_singleton.1 hd
  refine ⟨Y, hY, hn.trans_eq (mul_assoc _ _ _).symm, ?_⟩
  have e : expMul (S.spacing 0 : ℂ) F U.toConfig =
      moveC U.toConfig ((S.spacing 0 : ℂ) • F) := by
    funext μ y
    simp only [expMul, moveC, Pi.smul_apply, smul_smul]
  rw [Scales.complexAverages_of_le _ hi, Scales.complexAverage_congr he, e,
    Scales.complexAverage_gauge, Config.gauge, e₁, e₂, eB, Data.toComplex_apply,
    Data.gauge_apply_of_le _ _ hi, Data.averages_apply_of_le _ _ hi]
  exact eY

/-- The distances from the real centre, on the label and on the common
sequence, in `prop:third-configuration`. -/
theorem exists_baseStepData (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧ ∀ {C : CubeSystem}, C.L = L →
    ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}, ℓ.AreSmallOld P 𝒳 →
    ∀ (𝔟 : BoundaryParams C G) (Y : Finset (Site C.size))
      (Z : ℓ.ChainCentre G) (A : ℓ.ChainArguments N) (W₂ : Config N C.size)
      (q : Site C.size → G.carrier) {α t : ℝ}, 0 ≤ α → α ≤ c → 0 ≤ t → t ≤ c →
    let D := ℓ.labelSeqOn 𝔟 Y
    ∀ {e R : ℕ} {he : e ≤ C.mT} (D' : DomainSeq C.toScales e he R),
    let T := Y ∩ ℓ.linkSupport
    let T' := Y ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)
    ℓ.toDomainSeq.OuterAveragesAgree D hr T Z.field₂ →
    (∀ i (hi : i ≤ C.k), ∀ b ∈ D.layerBonds i hi ∩ C.bondsWithin i hi T,
      C.PlaqLeOnBlocks hi b Z.base α ∧
      (b ∉ ℓ.toDomainSeq.layerBonds i hi →
        ∃ u : Site C.size → G.carrier,
          IsBaseStepChart (S := C.toScales) hi b Z.base u Z.field₂.toConfig t ∧
          IsBaseStepChart (S := C.toScales) hi b Z.base u (ℓ.toDomainSeq.gaugedMove A.form₁ W₂) t) ∧
      (b ∈ ℓ.toDomainSeq.layerBonds i hi →
        b ∉ C.bondsMeeting i hi (ℓ.chainNbhd P (ℓ.componentsIn 𝒳 Y) 1) →
        (∀ X ∈ ℓ.componentsIn 𝒳 Y, b ∈ C.bondsWithin i hi (ℓ.componentInterior X) →
          G.IsMoveOn {b} ((Z.labelData X).toComplex i) t (A.labelData X i)) ∧
        ((∀ X ∈ ℓ.componentsIn 𝒳 Y, b ∉ C.bondsWithin i hi (ℓ.componentInterior X)) →
          IsBaseStepChart (S := C.toScales) hi b Z.base (fun _ ↦ 1) A.config t))) →
    (∀ i (hi : i ≤ C.k), ∀ b ∈ D'.layerBonds i hi ∩ C.bondsWithin i hi T',
      C.PlaqLeOnBlocks hi b Z.base α ∧
        ∃ u : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ,
          IsBaseStepChart (S := C.toScales) hi b Z.base q (Z.field₂.toConfig.gauge u) t ∧
          ∃ Y ∈ G.lieC, ‖Y‖ ≤ t ∧ C.complexAverages Z.field₁.toConfig i b.1 b.2 =
            expU (Complex.I • Y) * (C.complexAverages Z.field₂.toConfig i).gauge
              (fun y ↦ u ((C.cells i hi).centre y)) b.1 b.2) →
    (∀ i (hi : i ≤ C.k), G.IsMoveOn (D.layerBonds i hi ∩ C.bondsWithin i hi T)
      ((ℓ.toDomainSeq.realLinkData hr (Z.realLabelData P 𝒳 hr Y) Z.field₂).toComplex i)
      (3 * K * t) (ℓ.toDomainSeq.linkData (Z.pairLabelData P 𝒳 A Y) A.form₁ W₂ i)) ∧
    ∀ i (hi : i ≤ C.k), G.IsMoveOn (D'.layerBonds i hi ∩ C.bondsWithin i hi T')
      (((Data.averages hr Z.base).gauge q).toComplex i) (3 * K * t)
      (C.complexAverages Z.field₁.toConfig i) := by
  obtain ⟨c, K, hc, hK, H⟩ := exists_baseStepAverages hr hG L
  have hK₀ := one_pos.trans_le hK
  refine ⟨min c (1 / 32 / K), K, by positivity, hK, ?_⟩
  intro C hCL n ℓ P 𝒳 h𝒳 𝔟 Y Z A W₂ q α t hα hαc ht htc D e R he D' T T' hreal h₁ h₂
  have hK₁ := (le_div_iff₀' hK₀).1 (htc.trans (min_le_right _ _))
  have ht₁ := le_mul_of_one_le_left ht hK
  have step := @H C.toScales hCL C.two_le_mT
  constructor
  · intro i hi b hb
    obtain ⟨hp, ho, hin⟩ := h₁ i hi b hb
    have avg := fun {u W} ↦ step hi b (q := u) (W := W) hα
      (hαc.trans (min_le_left _ _)) ht (htc.trans (min_le_left _ _)) hp
    rw [Data.toComplex_apply, DomainSeq.realLinkData]
    by_cases h : b ∈ ℓ.toDomainSeq.layerBonds i hi
    · rw [DomainSeq.linkData_of_mem hi h, Data.piecewise_apply_of_mem hi h,
        ChainCentre.pairLabelData, ChainCentre.realLabelData]
      by_cases hn : b ∈ C.bondsMeeting i hi (ℓ.chainNbhd P (ℓ.componentsIn 𝒳 Y) 1)
      · rw [gluedLabelData_of_mem_chainNbhd hn, gluedLabelData_of_mem_chainNbhd hn]
        exact GaugeGroup.IsMoveOn.self (V := Z.oldField.toComplex i) hG
          (by positivity : 0 ≤ 3 * K * t) b (mem_singleton_self _)
      obtain ⟨hcpt, ha⟩ := hin h hn
      by_cases hx : ∃ X ∈ ℓ.componentsIn 𝒳 Y, b ∈ C.bondsWithin i hi (ℓ.componentInterior X)
      · obtain ⟨X, hx, hX⟩ := hx
        rw [h𝒳.gluedLabelData_of_mem_componentInterior hx hn hX,
          h𝒳.gluedLabelData_of_mem_componentInterior hx hn hX]
        exact ((hcpt X hx hX).mono subset_rfl
          (by linarith only [ht₁, ht] : t ≤ 3 * K * t)) b (mem_singleton_self _)
      push Not at hx
      rw [gluedLabelData_of_notMem hn hx, gluedLabelData_of_notMem hn hx]
      have hv := (avg (ha hx)).mono subset_rfl
        (by linarith only [ht₁, ht] : K * t ≤ 3 * K * t)
      rw [show (fun _ : Site C.size ↦ (1 : G.carrier)) = 1 from rfl, Data.gauge_one] at hv
      exact hv b (mem_singleton_self _)
    · obtain ⟨u, hW, hW'⟩ := ho h
      obtain ⟨X, hX, hXn, ex⟩ := avg hW' b (mem_singleton_self _)
      obtain ⟨Y, hY, hYn, ey⟩ := avg hW b (mem_singleton_self _)
      obtain ⟨Z', hZ', hZn, ez⟩ := baseStepCompose hG hX ((G.lieCSubmodule hG).neg_mem hY)
        (by rw [norm_neg]; linarith only [hXn, hYn, hK₁])
      rw [Data.piecewise_apply_of_notMem hi h, Data.averages_apply_of_le _ _ hi,
        DomainSeq.linkData_of_notMem hi h, ← hreal i hi b (mem_inter.1 hb).1 (mem_inter.1 hb).2 h]
      refine ⟨Z', hZ', hZn.trans (by rw [norm_neg]; linarith only [hXn, hYn]), ?_⟩
      rw [Scales.complexAverages_of_le _ hi] at ex ey
      rw [ex, ey, ← ez, smul_neg, ← expU_inv, mul_assoc, inv_mul_cancel_left]
  · intro i hi b hb
    obtain ⟨hp, u, hv, Y, hY, hn, he⟩ := h₂ i hi b hb
    have hu := step hi b hα (hαc.trans (min_le_left _ _)) ht (htc.trans (min_le_left _ _))
      hp hv
    have hr' : G.IsMoveOn {b} (C.complexAverages (Z.field₂.toConfig.gauge u) i)
        t (C.complexAverages Z.field₁.toConfig i) := by
      intro d hd
      obtain rfl := mem_singleton.1 hd
      exact ⟨Y, hY, hn, by
        rw [he, Scales.complexAverages_of_le _ hi, Scales.complexAverages_of_le _ hi,
          Scales.complexAverage_gauge]⟩
    obtain ⟨X, hX, hXn, ex⟩ := hu b (mem_singleton_self _)
    obtain ⟨Y', hY', hYn, ey⟩ := hr' b (mem_singleton_self _)
    obtain ⟨Z', hZ', hZn, ez⟩ := baseStepCompose hG hY' hX
      (by linarith only [hXn, hYn, ht₁, hK₁])
    exact ⟨Z', hZ', hZn.trans (by linarith only [hXn, hYn, ht₁]),
      by rw [ey, ex, ← mul_assoc, ez]⟩

end CoreLean.WilsonLoop

end
