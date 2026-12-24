module

public import CoreLean.RetainedMinimalOrbitConstants
public import CoreLean.RetainedMinimalOrbitFinish
public import CoreLean.RetainedMinimalOrbitHolder
public import CoreLean.RetainedNearbyCriticalUniform
public import CoreLean.RetainedCriticalRegular
public import CoreLean.RetainedCriticalRegularUniform
public import CoreLean.RAF12
public import CoreLean.MO2

@[expose] public section

/-! # `prop:action-fluctuation`, RAF13: `thm:minimiser` and `lem:nearby-critical` with the functional

RAF9 on the chain of RAF12: `thm:minimiser` and `lem:nearby-critical` with one set of constants, the nearby clause in
the form `RetainedNearbyCriticalAtScaleF` (with the functional and `𝖵_π` at the chart). The proof is that of
`retained_minimal_orbit_of_critical_regular_at_least` (RetainedMinimalOrbitUniform) with
`retained_nearby_common_charts_at_least_F` in place of `retained_nearby_common_charts_at_least`.
* `retained_minimal_orbit_nearbyF_at_least`, `retained_minimal_orbit_nearbyF`. -/
namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge WalkLocal
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

omit [NeZero N] in
private theorem minimal_orbit_transport_data {S T : SeqDom} (e : T = S)
    (V : LBond S → Matˣ) {ε : ℝ} (hV : ∀ c, V c ∈ G.carrier) (hReg : RegularData S V ε) :
    let V' := e.symm ▸ V
    (∀ c, V' c ∈ G.carrier) ∧ RegularData T V' ε := by
  cases e
  exact ⟨hV, hReg⟩

omit [NeZero N] in
private theorem minimal_orbit_transport_singleton {S T : SeqDom} (e : T = S)
    (V : LBond S → Matˣ) :
    (DataFibre T G (e.symm ▸ V)).Subsingleton → (DataFibre S G V).Subsingleton := by
  cases e
  exact id

omit [NeZero N] in
private theorem minimal_orbit_transport_outcome (hG : G.LieInput) {S T : SeqDom} (e : T = S)
    (V : LBond S → Matˣ) {L m₁ R₂ : ℕ} {aV0 aV1 B₃ ε : ℝ} :
    RetainedMinimalOrbitAt hG T L m₁ R₂ aV0 aV1 B₃ ε (e.symm ▸ V) InteriorSchauder.CI →
    RetainedMinimalOrbitAt hG S L m₁ R₂ aV0 aV1 B₃ ε V InteriorSchauder.CI := by
  cases e
  exact id

/-- The common constants, the nearby clause, and all four minimal-orbit conclusions, using
only the physical point 29 regularity improvement on the same grid. -/
theorem retained_minimal_orbit_nearbyF_at_least (T : SeqDom) (hG : G.LieInput) (mMin : ℕ)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) :
    ∃ (m₁ R₁ : ℕ) (ρs c₄ cBox Cpf c₅ a₅ cb CJ B₅ C₃ a₄ B_H C₆ : ℝ),
      mMin ≤ m₁ ∧ 21 * T.L ≤ R₁ ∧ 1 ≤ Cpf ∧ 0 ≤ B₅ ∧ 0 ≤ CJ ∧ 0 < a₄ ∧ 0 < B_H ∧
      RetainedNearbyCriticalAtScaleF hG T.L m₁ R₁ ρs cBox Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ ∧
      (RetainedCriticalRegularTheorem hG T.L m₁ R₁ →
      RetainedMinimalOrbitTheoremM hG T.L m₁ R₁ ρs c₄ cBox Cpf c₅ a₅ cb CJ B₅ C₃
        InteriorSchauder.CI) := by
  let L := T.L
  have hL : 3 ≤ L := T.three_le_L
  have hL₀ : 0 < L := T.Lpos
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast hL₀
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL₀
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  have hh : 1 ≤ hS T := by unfold hS; have := T.three_le_L; omega
  obtain ⟨m₁, R₁, ρs, cBox, Cpf, a₄, B_H, C₆, a₅, B₅, c₄, cb, CJ, c₅, B₂, hMinGrid, hm₁, hR₁, hρs,
    hcBox, hCpf, ha₄, hBH, hC₆, ha₅, hB₅, hc₄, hcb, hCJ, hc₅, hB₂, hBox, hLandau, hPair⟩ :=
    retained_nearby_common_charts_at_least_F T hG mMin hGc hconn
  obtain ⟨cEx, cB, c₁, hcEx, hcB, hc₁, hFamily⟩ := retained_minimal_orbit_data_family G hGc L hL
  obtain ⟨cData, hcData, hDatum⟩ := retained_minimal_orbit_constraint_data hG hGc L hL
  obtain ⟨cGauge, hcGauge, hGauge⟩ := retained_minimal_orbit_gauge_chart hG hGc hconn (hS T) hh
  obtain ⟨_, _, C, _, _, _, _, hC, _, _, _⟩ :=
    constraintRemainderRowBounds_of_level_data (N := N) (hS T) hh
  let C₃ := max 1 C
  have hC₃ : 0 < C₃ := zero_lt_one.trans_le (le_max_left _ _)
  let M := L ^ m₁
  have hM : 0 < M := pow_pos hL₀ _
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hBoxSize : 2 ≤ R₁ * M := by
    exact (show 2 ≤ R₁ by omega).trans (Nat.le_mul_of_pos_right _ hM)
  obtain ⟨cCover, BBox, hcCover, hBBox, hCover⟩ :=
    retained_minimal_orbit_cover_clauses hG L m₁ R₁ hL T.L_odd hBoxSize hBox
  have hPairF := hPair
  replace hPair := nearbyAtScale_of_F hPairF
  refine ⟨m₁, R₁, ρs, c₄, cBox, Cpf, c₅, a₅, cb, CJ, B₅, C₃, a₄, B_H, C₆, hMinGrid, hR₁, hCpf, hB₅, hCJ, ha₄, hBH, hPairF, ?_⟩
  intro hRegular
  obtain ⟨R₃, cLC, BLC, hR₃, hcLC, hBLC, hLC⟩ := hRegular
  obtain ⟨r, hr⟩ := exists_nat_ge ρs
  let R₂ := max R₃ (max r (L * (20 + 5 * R₁) + 6))
  have hR₃₂ : R₃ ≤ R₂ := le_max_left _ _
  have hR₁₂ : R₁ ≤ R₂ := hR₃.trans hR₃₂
  have hρ₂ : ρs ≤ ((R₂ * M : ℕ) : ℝ) := by
    have he : r ≤ R₂ * M :=
      ((le_max_left r _).trans (le_max_right R₃ _)).trans (Nat.le_mul_of_pos_right _ hM)
    exact hr.trans (by exact_mod_cast he)
  let B₃ := max BLC (2 * BBox * (L : ℝ)^3 * BLC)
  have hB₃ : 1 ≤ B₃ := hBLC.trans (le_max_left _ _)
  obtain ⟨aV0, haV0, hRef⟩ := retained_minimal_orbit_reference_budget L M R₁
    (Cpf := Cpf) (B₂ := B₂) hc₄ hcBox hc₅ ha₅ hcGauge hcData hcLC ha₄
  obtain ⟨aV1, haV1, hData⟩ := retained_minimal_orbit_data_budget L N M R₂
    (B₅ := B₅) (CJ := CJ) (B_H := B_H) (B₃ := B₃) (c₁ := c₁) (cB := cB) (BLC := BLC)
    (zero_lt_one.trans_le hCpf) hcb hc₄ hC₃ ha₄ ha₅ hcData hcEx hcCover haV0
  refine ⟨R₂, aV0, aV1, B₃, hR₁₂, hρ₂, haV0, haV1, hB₃, hData.allowance,
    (le_div_iff₀ (sq_pos_of_pos hLr)).2 (by simpa only [mul_comm] using hRef.critical),
    hData.block, hRef.box, hRef.pair, hData.support, hData.support_current,
    hData.support_plaquette, hData.support_move, ?_⟩
  intro S hSL hSm hRS hWalk V hV ε hε hε₁ hVReg
  have hRM : 4 * S.L ≤ S.R * S.L ^ S.mM := by
    have hRs : 21 * S.L ≤ S.R := by
      rw [hSL]
      exact hR₁.trans (hR₁₂.trans hRS)
    exact (show 4 * S.L ≤ S.R by omega).trans
      (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  have hρS : ρs ≤ ((S.R * S.L ^ m₁ : ℕ) : ℝ) := by
    rw [hSL]
    exact hρ₂.trans (by exact_mod_cast Nat.mul_le_mul_right M hRS)
  have hSep : max ρs (4 * (S.L : ℝ)) ≤ ((S.R * S.L ^ m₁ : ℕ) : ℝ) := by
    refine max_le hρS ?_
    rw [← hSm]
    exact_mod_cast hRM
  let V' : LBond (S.truncate S.k) → Matˣ := S.truncate_full.symm ▸ V
  obtain ⟨hV', hVReg'⟩ := minimal_orbit_transport_data (G := G) S.truncate_full V hV hVReg
  obtain ⟨F⟩ := hFamily S hSL hRM V' hV' ε hε (hε₁.trans hData.descent) hVReg'
  let εOuter := cB * ε
  let α := (L : ℝ)^3 * (BLC * εOuter)
  let δ := c₁ * ε
  obtain ⟨hαCut, hδCap, hLift, hBudget⟩ := hData.ascent ε hε hε₁
  have hE : 0 ≤ εOuter := mul_nonneg (zero_le_one.trans hcB) hε
  have hδ : 0 ≤ δ := mul_nonneg hc₁.le hε
  have hα₁ : BLC * εOuter ≤ α :=
    le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans hBLC) hE) (one_le_pow₀ hL₁)
  have hεE : ε ≤ εOuter := le_mul_of_one_le_left hε hcB
  have hLC₀ : BLC * εOuter ≤ cLC := hα₁.trans (hαCut.trans hRef.improve)
  have hBoxAt : (20 * (S.L : ℝ) + 3 * R₁) * (S.L : ℝ)^m₁ * (S.L : ℝ)^3 * aV0 ≤ cBox := by
    simpa only [hSL, L, M, Nat.cast_pow] using hRef.box
  have hSmallAt : 2 * (((S.L ^ m₁ : ℕ) : ℝ) + 1) * Cpf * aV0 ≤ min c₅ a₅ := by
    simpa only [hSL] using hRef.pair
  have hP (m : ℕ) (U : Cfg[S]) (σ : ℝ) (hσ : 0 ≤ σ) (hσa : σ ≤ aV0)
      (hR : RegularField (S.truncate m) hG U σ) :
      RetainedNearbyCriticalPairAt hG (S.truncate m) U σ Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ := by
    apply hPair (S.truncate m) hSL hSm hSep hWalk U σ hσ hR
    · exact (mul_le_mul_of_nonneg_left hσa (by positivity)).trans hBoxAt
    · have hNonneg : 0 ≤ (((S.L ^ m₁ : ℕ) : ℝ) + 1) * Cpf * aV0 := by positivity
      have h : 2 * ((((S.L ^ m₁ : ℕ) : ℝ) + 1) * Cpf * aV0) ≤ a₅ := by
        convert hSmallAt.trans (min_le_right c₅ a₅) using 1 <;> ring
      have hSmall₅ : (((S.L ^ m₁ : ℕ) : ℝ) + 1) * Cpf * aV0 ≤ a₅ := by
        linarith only [hNonneg, h]
      exact (mul_le_mul_of_nonneg_left hσa (by positivity)).trans hSmall₅
    · have hc : (S.L : ℝ)^2 * aV0 ≤ c₄ := by rw [hSL]; exact hRef.critical
      exact (mul_le_mul_of_nonneg_left hσa (by positivity)).trans hc
  have hGauges (m : ℕ) : RetainedMinimalOrbitGaugeAt hG (S.truncate m) aV0 := by
    have hST : hS (S.truncate m) = hS T := by change hS S = hS T; simp only [hS, hSL]
    exact hGauge (S.truncate m) hST ((by omega : 2 * S.L ≤ 4 * S.L).trans hRM) aV0 haV0.le
      (by change (S.L : ℝ)^2 * aV0 ≤ cGauge; rw [hSL]; exact hRef.gauge)
  have hImp (m : ℕ) (U : Cfg[S]) (Z : LBond (S.truncate m) → Matˣ) (e : ℝ)
      (he : 0 ≤ e) (heE : e ≤ εOuter) (hDataZ : RegularData (S.truncate m) Z e)
      (hUF : U ∈ DataFibre (S.truncate m) G Z) (hUReg : RegularField (S.truncate m) hG U aV0)
      (hUC : CriticalField (S.truncate m) hG U) : RegularField (S.truncate m) hG U (BLC * e) := by
    have hBC : 0 ≤ BLC := zero_le_one.trans hBLC
    have hBE := (mul_le_mul_of_nonneg_left heE hBC).trans hLC₀
    exact retained_regularField_of_above hG (S.truncate m) U (mul_nonneg hBC he)
      (hLC (S.truncate m) hSL hSm (hR₃₂.trans hRS) U Z aV0 e haV0.le hRef.improve he hBE
        hDataZ hUF hUC hUReg).2
  have hα : 0 ≤ α := by positivity
  have hAsc : MinimalOrbitAscentBudget S.L N ((S.L : ℝ)^3 * (BLC * εOuter)) Cpf a₅ B₅
      c₄ cb CJ cData δ εOuter aV0 := by simpa only [hSL] using hBudget
  obtain ⟨U, hUF, hUC, hUR, hLast⟩ := retained_minimal_orbit_induction hG hComplex S V' F
    hE hδ (zero_le_one.trans hBLC) hCpf hB₅ hCJ hRM hAsc
    (fun m _ => hGauges m) (fun m _ U hR => hP m U _ (by positivity) (by simpa only [hSL] using hαCut) hR)
    (fun m _ U Z hg hd hc hf hR hRow =>
      hDatum (S.truncate m) hSL (by change 2 ≤ S.mM; rwa [hSm])
        hWalk ((by omega : 2 * S.L ≤ 4 * S.L).trans hRM) U _ (by positivity) hf hR Z δ hd hc hg hRow)
    (fun m hm U hF hR hC => hImp m U (F.data m) εOuter hE le_rfl (F.regular m hm) hF hR hC)
    S.k le_rfl
  rw [F.terminal] at hUF hLast
  let S' := S.truncate S.k
  have hRegU : RegularField S' hG U aV0 := retained_regularField_mono hG S' U
    (hα₁.trans hαCut) hUR
  have hULC := hImp S.k U V' ε hε hεE hVReg' hUF hRegU hUC
  have hULCBudget : BLC * ε ≤ aV0 :=
    ((mul_le_mul_of_nonneg_left hεE (zero_le_one.trans hBLC)).trans hα₁).trans hαCut
  have hLandauSmall : B₂ * (Cpf * aV0 + δ) ≤ min a₅ (a₄ / 4) := by
    have hSum : Cpf * aV0 + δ ≤ Cpf * aV0 + Cpf * aV0 :=
      add_le_add_right hδCap (Cpf * aV0)
    have h := mul_le_mul_of_nonneg_left hSum hB₂
    have he : B₂ * (Cpf * aV0 + Cpf * aV0) = 2 * B₂ * Cpf * aV0 := by ring
    exact (h.trans_eq he).trans hRef.comparison
  have hLandauCap : (((S.L ^ m₁ : ℕ) : ℝ) + 1) * Cpf * aV0 + δ ≤ c₅ := by
    have hM₀ : 1 ≤ ((S.L ^ m₁ : ℕ) : ℝ) := by rw [hSL]; exact hMr
    have hM₁ : 1 ≤ (((S.L ^ m₁ : ℕ) : ℝ) + 1) := by linarith
    have hA : 0 ≤ Cpf * aV0 := by positivity
    have hd := hδCap.trans (le_mul_of_one_le_left hA hM₁)
    have he := hSmallAt.trans (min_le_left c₅ a₅)
    nlinarith only [hd, he]
  have hInitial (hZero : S'.k = 0) : (DataFibre S' G V').Subsingleton := by
    have e : S.truncate 0 = S' := congrArg S.truncate hZero.symm
    obtain ⟨hV₀, hVReg₀⟩ := minimal_orbit_transport_data (G := G) e V' hV' hVReg'
    obtain ⟨W, _, _, hSingle⟩ := retained_minimal_orbit_initial hG S _ hV₀ hε hVReg₀
    exact minimal_orbit_transport_singleton e V' (fun _ hu _ hv => (hSingle _ hu).trans (hSingle _ hv).symm)
  have hLast' : S'.k = 0 ∨ MinimalOrbitLastMove hG S' V' α Cpf a₄ B_H C₆ a₅ B₅ CJ δ U := by
    change S.k = 0 ∨ MinimalOrbitLastMove hG (S.truncate S.k) V' α Cpf a₄ B_H C₆ a₅ B₅ CJ δ U
    simpa only [hSL, α, L] using hLast
  have hLift' : B_H * (480 * (S'.L : ℝ) * δ) ≤ a₄ / 4 := by
    change B_H * (480 * (S.L : ℝ) * δ) ≤ a₄ / 4
    rw [hSL]
    exact hLift
  obtain ⟨hMinimum, hUnique⟩ := retained_minimal_orbit_final_fields hG hComplex V' U hUF hUC hULC
    hULCBudget hαCut ((by omega : S.L ≤ 4 * S.L).trans hRM) (hGauges S.k)
    (fun W hWF hWR hWC => hImp S.k W V' ε hε hεE hVReg' hWF hWR hWC)
    (hP S.k U _ (by positivity) hULCBudget hULC) hLast'
    (fun hz _ hW => hInitial hz hW hUF) hB₂ hδ ha₄.le hBH.le
    hLift' hLandauSmall
    (fun U W e he hed hU hW hAx hRow => hLandau S' hSL hSm hρS hWalk U W aV0 e haV0 he
      hU hW hBoxAt hAx hRow ((add_le_add_right hed _).trans hLandauCap))
  have hMinCrit := retained_minimal_orbit_final_minimal_critical hG hComplex V' U hUC hULC
    hULCBudget hαCut ((by omega : S.L ≤ 4 * S.L).trans hRM) (hGauges S.k) hLast'
    (fun hz _ hW => hInitial hz hW hUF) hδ ha₄.le hBH.le hLift' hLandauSmall
    (fun U W e he hed hU hW hAx hRow => hLandau S' hSL hSm hρS hWalk U W aV0 e haV0 he
      hU hW hBoxAt hAx hRow ((add_le_add_right hed _).trans hLandauCap))
  refine ⟨?_, minimal_critical_transport hG S.truncate_full V hMinCrit⟩
  apply minimal_orbit_transport_outcome hG S.truncate_full V
  refine ⟨U, retained_regularField_mono hG S' U
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hε) hULC, hMinimum, hUnique, ?_⟩
  intro j hj B hCube width a side margin layerRegion hSide hSmall _ hRegion
  exact hCover S' hSL hSm R₂ hR₁₂ U ε BLC B₃ aV1 hε (zero_le_one.trans hBLC)
    (le_max_right _ _) hData.cover hULC j hj B hCube hSide hSmall hRegion

/-- **`thm:minimiser` and `lem:nearby-critical` with one set of constants.** -/
theorem retained_minimal_orbit_nearbyF (T : SeqDom) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) :
    ∃ (m₁ R₁ : ℕ) (ρs c₄ cBox Cpf c₅ a₅ cb CJ B₅ C₃ a₄ B_H C₆ : ℝ),
      21 * T.L ≤ R₁ ∧ 1 ≤ Cpf ∧ 0 ≤ B₅ ∧ 0 ≤ CJ ∧ 0 < a₄ ∧ 0 < B_H ∧
      RetainedNearbyCriticalAtScaleF hG T.L m₁ R₁ ρs cBox Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ ∧
      RetainedMinimalOrbitTheoremM hG T.L m₁ R₁ ρs c₄ cBox Cpf c₅ a₅ cb CJ B₅ C₃ InteriorSchauder.CI := by
  obtain ⟨mMin, hRegular⟩ := retained_critical_regular_at_least T hG hGc hconn
  obtain ⟨m₁, R₁, ρs, c₄, cBox, Cpf, c₅, a₅, cb, CJ, B₅, C₃, a₄, B_H, C₆, hM, h21, hCpf, hB₅, hCJ, ha₄, hBH, hNear,
    hOrbit⟩ := retained_minimal_orbit_nearbyF_at_least T hG mMin hGc hconn
  exact ⟨m₁, R₁, ρs, c₄, cBox, Cpf, c₅, a₅, cb, CJ, B₅, C₃, a₄, B_H, C₆, h21, hCpf, hB₅, hCJ, ha₄, hBH, hNear,
    hOrbit (hRegular m₁ R₁ hM)⟩

end

end CoreLean.RetainedVariational
