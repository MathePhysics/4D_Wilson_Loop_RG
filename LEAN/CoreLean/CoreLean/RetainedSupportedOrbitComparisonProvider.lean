module

public import CoreLean.RetainedSupportedOrbitComparison
public import CoreLean.RetainedCriticalSupportedZeroSlice
public import CoreLean.RetainedSupportInner

@[expose] public section

/-! The normalized supported comparison on the common physical grid. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge WalkLocal
  LatticeKappa LatticePaths BlockFormDirichlet SupportCont
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

omit [NeZero N] in
private theorem supported_comparison_axial_data_transport {S T : SeqDom} (e : S = T)
    (U X : Cfg[S]) (hAx : InAxialGauge S .mean U X) (hData : layerData S X = layerData S U) :
    let U' := cast (congrArg (fun Q : SeqDom => Cfg[Q]) e) U
    let X' := cast (congrArg (fun Q : SeqDom => Cfg[Q]) e) X
    InAxialGauge T .mean U' X' ∧ layerData T X' = layerData T U' := by
  cases e
  exact ⟨hAx, hData⟩

private theorem supported_comparison_landau_transport {S T : SeqDom} (e : T = S)
    (hG : G.LieInput) (Ω : Set (Torus[S])) (U X : Cfg[S]) {ε B₂ : ℝ}
    (h : RetainedPlaquetteLandauSupportedAt (S := T) hG
      (cast (congrArg (fun Q : SeqDom => Set (Torus[Q])) e.symm) Ω)
      (cast (congrArg (fun Q : SeqDom => Cfg[Q]) e.symm) U)
      (cast (congrArg (fun Q : SeqDom => Cfg[Q]) e.symm) X) ε B₂) :
    RetainedPlaquetteLandauSupportedAt (S := S) hG Ω U X ε B₂ := by
  cases e
  exact h

/-- The common real Landau theorem and the strict zero slice give the
physical action and equality comparison for the supported orbit. -/
theorem retained_supported_orbit_comparison_provider (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L m₁ R₁ : ℕ) (hL : 3 ≤ L) (hm₁ : 2 ≤ m₁)
    (ϱs cBox BBox : ℝ) (hcBox : 0 < cBox)
    (hP36 : RetainedPlaquetteFieldsTheorem hG L m₁ R₁ ϱs cBox BBox)
    (Rzero : ℕ) (cZero aZero rReal : ℝ) (hcZero : 0 < cZero) (haZero : 0 < aZero) (hrReal : 0 < rReal)
    (hZero : ∀ S : SeqDom, S.L = L → S.mM = m₁ → Rzero ≤ S.R →
        10 * S.L ^ S.mM < S.L ^ S.mT →
      ∀ W : Set (Torus[S]), RetainedSupportWideCollar S m₁ Rzero W →
      ∀ (U : SupportedConfig S (S.ef ⁻¹' W) N) (α : ℝ), 0 < α → α ≤ cZero →
        SupportedRegularField S hG (S.ef ⁻¹' W) U α →
        SupportedCriticalField S hG (S.ef ⁻¹' W) U →
        RetainedSupportedZeroSliceAt hG (retainedSupportInner S m₁ R₁ W)
          (supportedConfigValue S (S.ef ⁻¹' W) U) aZero rReal) :
    ∃ (Rmin : ℕ) (cComparison : ℝ), 0 < cComparison ∧
    ∀ S : SeqDom, S.L = L → S.mM = m₁ → Rmin ≤ S.R →
        10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ W : Set (Torus[S]), RetainedSupportWideCollar S m₁ Rmin W →
    ∀ (V : LBond S → Matˣ) (aV0 : ℝ), 0 < aV0 → aV0 ≤ cComparison →
      RetainedSupportedOrbitComparisonAt hG S (S.ef ⁻¹' W) V aV0 := by
  obtain ⟨c₅, B₂, a₄, B_H, C₆, a₅, B₅, hc₅, hB₂, ha₄, hBH, hC₆, ha₅, hB₅, hCrit⟩ := hP36
  obtain ⟨cAx, cCov, hcAx, hcCov, hComparison⟩ :=
    retained_supported_orbit_comparison_of_normalized hG hGc hconn L hL
  obtain ⟨cNear, t, hcNear, ht, hNearby⟩ := retained_critical_nearby_chart_of_local_plaquettes hG hGc L hL
  obtain ⟨r, hr⟩ := exists_nat_ge ϱs
  let Rmin := max (max r Rzero) (max (6 * L * R₁) (L * (20 + 5 * R₁) + 6))
  have hrMin : r ≤ Rmin := (le_max_left r Rzero).trans (le_max_left _ _)
  have hRzero : Rzero ≤ Rmin := (le_max_right r Rzero).trans (le_max_left _ _)
  have hRgeom : L * (20 + 5 * R₁) + 6 ≤ Rmin := (le_max_right _ _).trans (le_max_right _ _)
  let Cpf := retainedPlaquetteCoefficient L R₁ BBox
  have hCpf : 0 ≤ Cpf := zero_le_one.trans (le_max_left _ _)
  let bBox := (20 * (L : ℝ) + 3 * R₁) * (L : ℝ)^m₁ * (L : ℝ)^3
  let bData := ((L : ℝ)^m₁ + 1) * Cpf
  have hBox₀ : 0 ≤ bBox := by dsimp only [bBox]; positivity
  have hData₀ : 0 ≤ bData := by dsimp only [bData]; positivity
  have hB₀ : 0 ≤ B₂ * Cpf := mul_nonneg hB₂ hCpf
  let scale := 1 + (L : ℝ)^2 + bBox + bData + B₂ * Cpf
  have hScale : 0 < scale := by dsimp only [scale]; positivity
  let cap := min cAx (min cNear (min cBox (min c₅ (min (aZero/4) (min rReal cZero)))))
  have hCap : 0 < cap := lt_min hcAx (lt_min hcNear (lt_min hcBox
    (lt_min hc₅ (lt_min (div_pos haZero (by norm_num)) (lt_min hrReal hcZero)))))
  let cComparison := min cCov (cap / scale)
  refine ⟨Rmin, cComparison, lt_min hcCov (div_pos hCap hScale), ?_⟩
  intro S hSL hSm hRs hWalk W hW V aV0 haV0 ha
  let Z := S.ef ⁻¹' W
  let Ω := retainedSupportInner S m₁ R₁ W
  have hRgeom' : S.L * (20 + 5 * R₁) + 6 ≤ Rmin := by rw [hSL]; exact hRgeom
  have hR₄ : 4 * S.L ≤ Rmin := by
    have hProd := Nat.mul_le_mul_left S.L (show 4 ≤ 20 + 5 * R₁ by omega)
    rw [Nat.mul_comm S.L 4] at hProd
    exact hProd.trans ((Nat.le_add_right _ _).trans hRgeom')
  have hRm₀ : Rmin ≤ S.R * S.L ^ S.mM := hRs.trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  have hRM := hR₄.trans hRm₀
  have hRM₂ : 2 * S.L ≤ S.R * S.L ^ S.mM := by omega
  have hWcollar : SupportCollar S Z := retained_support_test_collar S m₁ Rmin hW (by omega)
  have hWzero : RetainedSupportWideCollar S m₁ Rzero W := by
    intro x hx y hy
    have h := mul_le_mul_of_nonneg_right (show (Rzero : ℝ) ≤ Rmin by exact_mod_cast hRzero)
      (show 0 ≤ (S.L : ℝ)^m₁ by positivity)
    exact (mul_le_mul_of_nonneg_right h (Lattices.sp_pos S.Lpos 1).le).trans_lt (hW x hx y hy)
  have hM : m₁ ≤ S.mM := hSm.ge
  have hWalk' : 10 * S.L ^ m₁ < S.L ^ S.mT := by rwa [← hSm]
  have hLpow : (4 : ℝ) < (S.L : ℝ)^m₁ := by
    have hL' : (3 : ℝ) ≤ S.L := by rw [hSL]; exact_mod_cast hL
    have h := (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hL' 2).trans
      (pow_le_pow_right₀ (by exact_mod_cast S.Lpos) hm₁)
    norm_num at h
    linarith only [h]
  have hSep : (20 + 5 * (R₁ : ℝ)) * (S.L : ℝ)^m₁ * S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h := mul_le_mul_of_nonneg_right
      (show (S.L : ℝ) * (20 + 5 * (R₁ : ℝ)) ≤ S.R by
        have he := hRgeom'.trans hRs
        exact_mod_cast (show S.L * (20 + 5 * R₁) ≤ S.R by omega))
      (show 0 ≤ (S.L : ℝ)^m₁ by positivity)
    rw [Nat.cast_mul, hSm, Nat.cast_pow]
    convert h using 1
    ring
  have hSep₆ : max ϱs (6 * (L : ℝ) * R₁ * (L : ℝ)^m₁) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    refine max_le (hr.trans (by exact_mod_cast hrMin.trans hRm₀)) ?_
    have hR : 6 * L * R₁ ≤ S.R := ((le_max_left _ _).trans (le_max_right _ _)).trans hRs
    rw [← hSL] at hR
    rw [← hSL, ← hSm]
    exact_mod_cast Nat.mul_le_mul_right (S.L ^ S.mM) hR
  let T := retainedBaseReblock S m₁ hM (retained_base_cells hM)
  have hSame : T = S := retainedBaseReblock_same S hSm.symm hM (retained_base_cells hM)
  obtain ⟨hΩT, hΩC, hGrid, hNbd⟩ := retained_support_inner_reblocked_of_spacing S m₁ R₁ Rmin
    (by omega) hM (mul_lt_mul_of_pos_right hLpow (a0_pos S)) hRgeom' hSep W hW
  have hΩ : S.IsWide Ω := retained_support_inner_wide S m₁ R₁ Rmin (by omega) hRgeom' W hW
  have hWide := (retained_landau_wide_domain_conditions Ω hΩ).1
  have hRMℝ : 2*(S.L : ℝ) ≤ ((S.R*S.L^S.mM : ℕ) : ℝ) := by exact_mod_cast hRM₂
  have hSmall (q : ℝ) (hq : q ≤ scale) : q * aV0 ≤ cap := by
    have h := (le_div_iff₀ hScale).1 (ha.trans (min_le_right cCov (cap / scale)))
    rw [mul_comm] at h
    exact (mul_le_mul_of_nonneg_right hq haV0.le).trans h
  have hA₁ : 1 * aV0 ≤ cap := hSmall _ (by
    dsimp only [scale]
    linarith only [sq_nonneg (L : ℝ), hBox₀, hData₀, hB₀])
  have hA₂ : (S.L : ℝ)^2 * aV0 ≤ cap := by
    rw [hSL]
    apply hSmall
    dsimp only [scale]
    linarith only [hBox₀, hData₀, hB₀]
  have hABox : bBox * aV0 ≤ cBox := (hSmall _ (by
    dsimp only [scale]; linarith only [sq_nonneg (L : ℝ), hData₀, hB₀])).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hAData : bData * aV0 ≤ c₅ := (hSmall _ (by
    dsimp only [scale]; linarith only [sq_nonneg (L : ℝ), hBox₀, hB₀])).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  let ε := Cpf * aV0
  have hBsmall : B₂ * ε ≤ cap := by
    rw [show B₂ * ε = (B₂ * Cpf) * aV0 by dsimp only [ε]; ring]
    apply hSmall
    dsimp only [scale]
    linarith only [sq_nonneg (L : ℝ), hBox₀, hData₀]
  have hBsmall₄ : B₂ * ε ≤ aZero / 4 := hBsmall.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))))
  have hBsmallReal : B₂ * ε ≤ rReal := hBsmall.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  have haZeroCut : aV0 ≤ cZero := (by simpa only [one_mul] using hA₁ : aV0 ≤ cap).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))
  have hBε : 0 ≤ B₂ * ε := mul_nonneg hB₂ (mul_nonneg hCpf haV0.le)
  obtain ⟨_, _, hInner⟩ := hCrit S hSL hM hSep₆ hWalk'
  apply hComparison S hSL hRM₂ Z hWcollar V aV0 haV0.le (ha.trans (min_le_left _ _))
    (hA₂.trans (min_le_left _ _))
  intro U X hUF hXF hUR hXR hUC hAx
  let F := supportedConfigValue S Z U
  let Y := supportedConfigValue S Z X
  have hF := supportedConfigValue_isGField S G Z U hUR.1
  have hY := supportedConfigValue_isGField S G Z X hXR.1
  have hData := retained_supported_same_fibre_layerData Z hWcollar hRM₂ V U X hUF hXF
  have hCanon (U' : SupportedConfig S Z N) :
      retainedBaseGaugeExtension Z (supportedConfigValue S Z U') = supportedConfigValue S Z U' := by
    funext i x
    by_cases hx : x ∈ Z ∧ x + unit _ i ∈ Z
    · exact ite_eq_left hx
    · have hb : (i, x) ∉ supportBondSet S Z := hx
      simp only [retainedBaseGaugeExtension, supportedConfigValue, ite_eq_right hx, dite_eq_right hb]
  have hCanonF : retainedBaseGaugeExtension Z F = F := hCanon U
  have hCanonY : retainedBaseGaugeExtension Z Y = Y := hCanon X
  obtain ⟨hAxT, hDataT⟩ := supported_comparison_axial_data_transport hSame.symm F Y hAx hData
  change InAxialGauge T .mean F Y at hAxT
  change layerData T Y = layerData T F at hDataT
  have hGrow : aV0 ≤ ε := le_mul_of_one_le_left haV0.le (show 1 ≤ Cpf from le_max_left _ _)
  have hYReg : RetainedBaseFieldBounds hG Z Y ε := by
    intro j hj
    exact ⟨fun i k x hx => ((hXR.2 j hj).1 i k x hx).trans
        (mul_le_mul_of_nonneg_right hGrow (sq_nonneg _)),
      fun i x hx hy hs => ((hXR.2 j hj).2 i x hx hy hs).trans
        (div_le_div_of_nonneg_right hGrow (pow_nonneg (Lattices.sp_pos S.Lpos j).le _))⟩
  have hLandauT := (hInner Ω Z hΩT hΩC hGrid hNbd F aV0 haV0 hABox (fun i x _ => hF i x) hUR.2).2.1
    Y 0 le_rfl (fun i x _ => hY i x) hYReg
    (fun i x _ hx => retained_support_fibre_exterior_agrees Z Ω hΩ V X U hXF hUF i x hx)
    (by rw [hCanonF, hCanonY]; exact hAxT)
    (fun c => by rw [hCanonF, hCanonY, hDataT, mul_inv_cancel, Units.val_one, sub_self, norm_zero])
    (by simpa only [Cpf, bData, mul_assoc, add_zero] using hAData)
  have hLandauT' : RetainedPlaquetteLandauSupportedAt (S := T) hG Ω F Y ε B₂ := by
    simpa only [hCanonF, hCanonY, ε, Cpf, add_zero] using hLandauT
  have hLandau : RetainedPlaquetteLandauSupportedAt hG Ω F Y ε B₂ :=
    supported_comparison_landau_transport hSame hG Ω F Y hLandauT'
  have hPla : SupportedChartPlaquettes S Z U aV0 := by
    intro j hj i k x _ hp
    have hAt (y : Site (SequenceAverages.N0 S)) (hy : y ∈ Z ∩ S.ef ⁻¹' S.Ω j) :
        y ∈ Z ∩ S.toDomSeq.Ω j := ⟨hy.1, S.mem_toDomSeq_Ω.mpr hy.2⟩
    exact (hUR.2 j hj).1 i k x ⟨hAt _ hp.1, hAt _ hp.2.1, hAt _ hp.2.2.1, hAt _ hp.2.2.2⟩
  have hN := hNearby S hSL hRM₂ (nearby_level_size S (hSm.symm ▸ hm₁) hWalk)
    F aV0 haV0.le (hA₂.trans ((min_le_right _ _).trans (min_le_left _ _))) hF (S.ef ⁻¹' Ω)
    (by rw [← hCanonF]; exact retained_plaquette_admissibility_region hG Ω Z hNbd hWide hRMℝ F aV0 hUR.2)
    (support_determining_plaquettes S hWcollar hRM₂ U haV0.le hPla)
  obtain ⟨r₀, θ, C₅, D, _, hr₀, hLin, hD, hH, hKH, hReal, hMin⟩ :=
    hZero S hSL hSm (hRzero.trans hRs) hWalk W hWzero U aV0 haV0 haZeroCut hUR hUC
  exact retained_supported_normalized_same_fibre_comparison hG Z Ω hWcollar hΩ hRM₂ U X V hUR.1 hUF hXF
    D haZero.le hr₀ hBsmall₄ hBε ht hAx hN hLandau hLin hD hH hKH
    (fun A hPA hAr hAn => hReal A hPA hAr (hAn.trans hBsmallReal)) hMin

end

end CoreLean.RetainedVariational