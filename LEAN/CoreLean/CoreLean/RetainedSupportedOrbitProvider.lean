module

public import CoreLean.RetainedSupportedOrbitStep
public import CoreLean.RetainedSupportInner

@[expose] public section

/-! The nearby induction step on the common grid of the supported critical theorem. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge WalkLocal SupportCont LatticeKappa
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))

private theorem supported_orbit_critical_transport {S T : SeqDom} (e : T = S) (hG : G.LieInput)
    (Ω : Set (Torus[S])) (U : Config N (SequenceAverages.N0 S)) {α a₄ B_H C₆ a₅ B₅ : ℝ}
    (h : RetainedPlaquetteCriticalSupportedAt (S := T) hG
      (cast (congrArg (fun Q : SeqDom => Set (Torus[Q])) e.symm) Ω)
      (cast (congrArg (fun Q : SeqDom => Config N (SequenceAverages.N0 Q)) e.symm) U)
      α a₄ B_H C₆ a₅ B₅) :
    RetainedPlaquetteCriticalSupportedAt (S := S) hG Ω U α a₄ B_H C₆ a₅ B₅ := by
  cases e
  exact h


/-- The physical supported critical theorem provides the nearby step on
every prefix for the same constants chosen before the sequence. -/
theorem retained_supported_orbit_step_provider (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (L m₁ R₁ : ℕ) (hL : 3 ≤ L) (hm₁ : 2 ≤ m₁) (ϱs cBox BBox : ℝ) (hcBox : 0 < cBox)
    (hP36 : RetainedPlaquetteFieldsTheorem hG L m₁ R₁ ϱs cBox BBox) :
    ∃ (Rmin : ℕ) (cStep Kstep : ℝ), 0 < cStep ∧ 0 ≤ Kstep ∧
    ∀ S : SeqDom, S.L = L → S.mM = m₁ → Rmin ≤ S.R →
        10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ W : Set (Torus[S]), RetainedSupportWideCollar S m₁ Rmin W →
    ∀ α δ aV0 : ℝ, 0 ≤ α → 0 ≤ δ → 0 < aV0 → aV0 ≤ cStep →
      Kstep * (α + δ) ≤ aV0 → RetainedSupportedOrbitStep hG S (S.ef ⁻¹' W) α δ aV0 := by
  obtain ⟨c₅, B₂, a₄, B_H, C₆, a₅, B₅, hc₅, hB₂, ha₄, hBH, hC₆, ha₅, hB₅, hCrit⟩ := hP36
  obtain ⟨cChart, cCov, cMove, CMove, hcChart, hcCov, hcMove, hCMove, hSolution⟩ :=
    retained_supported_nearby_solution_of_critical_at hG hGc hconn L hL
  obtain ⟨r, hr⟩ := exists_nat_ge ϱs
  let Rmin := max r (max (6 * L * R₁) (L * (20 + 5 * R₁) + 6))
  have hRgeom : L * (20 + 5 * R₁) + 6 ≤ Rmin :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hLr : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  let Cpf := retainedPlaquetteCoefficient L R₁ BBox
  have hCpf : 0 ≤ Cpf := zero_le_one.trans (le_max_left _ _)
  let kR := 1 + B₅ * (Cpf + 480 * (L : ℝ))
  let kP := Real.sqrt N + 10 * (L : ℝ)^2 * kR
  let K := 1 + CMove * kP
  have hkR : 0 < kR := by dsimp only [kR]; positivity
  have hkP : 0 < kP := by dsimp only [kP]; positivity
  have hCM : 0 ≤ CMove := zero_le_one.trans hCMove
  have hK : 1 ≤ K := le_add_of_nonneg_right (mul_nonneg hCM hkP.le)
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  let bBox := (20 * (L : ℝ) + 3 * R₁) * (L : ℝ)^m₁ * (L : ℝ)^3
  let bData := ((L : ℝ)^m₁ + 1) * Cpf
  have hBox₀ : 0 ≤ bBox := by dsimp only [bBox]; positivity
  have hData₀ : 0 ≤ bData := by dsimp only [bData]; positivity
  let scale := 1 + (L : ℝ)^2 + kR + Real.sqrt N + (L : ℝ)^2 * kR + kP + 480 * (L : ℝ) + bBox + bData
  have hScale : 0 < scale := by dsimp only [scale]; positivity
  let rCap := min (cChart / 4) (min cMove (min (1/512) (min a₅ (min (Real.log 2 / 2) cBox))))
  have hrCap : 0 < rCap := lt_min (div_pos hcChart (by norm_num))
    (lt_min hcMove (lt_min (by norm_num) (lt_min ha₅ (lt_min (half_pos (Real.log_pos one_lt_two)) hcBox))))
  let cStep := min cCov (rCap / scale)
  have hcStep : 0 < cStep := lt_min hcCov (div_pos hrCap hScale)
  let Kstep := 2 * K
  refine ⟨Rmin, cStep, Kstep, hcStep, by dsimp only [Kstep]; positivity, ?_⟩
  intro S hSL hSm hRS hWalk W hW α δ aV0 hα hδ haV0 haCut hMove
  let Z := S.ef ⁻¹' W
  let Ω := retainedSupportInner S m₁ R₁ W
  have hRm₀ : Rmin ≤ S.R * S.L ^ S.mM := hRS.trans
    (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  have hRgeom' : S.L * (20 + 5 * R₁) + 6 ≤ Rmin := by rw [hSL]; exact hRgeom
  have hR₄ : 4 * S.L ≤ Rmin := by
    have hProd := Nat.mul_le_mul_left S.L (show 4 ≤ 20 + 5 * R₁ by omega)
    rw [Nat.mul_comm S.L 4] at hProd
    exact hProd.trans ((Nat.le_add_right _ _).trans hRgeom')
  have hRM : 4 * S.L ≤ S.R * S.L ^ S.mM := hR₄.trans hRm₀
  have hRM₂ : 2 * S.L ≤ S.R * S.L ^ S.mM := by omega
  have hWcollar : SupportCollar S Z := retained_support_test_collar S m₁ Rmin hW (by omega)
  have hM : m₁ ≤ S.mM := hSm.ge
  have hWalk' : 10 * S.L ^ m₁ < S.L ^ S.mT := by rwa [← hSm]
  have hLpow : (4 : ℝ) < (S.L : ℝ)^m₁ := by
    have hL' : (3 : ℝ) ≤ S.L := by rw [hSL]; exact_mod_cast hL
    have h := (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hL' 2).trans
      (pow_le_pow_right₀ (by exact_mod_cast S.Lpos) hm₁)
    norm_num at h
    linarith only [h]
  have hSpacing := mul_lt_mul_of_pos_right hLpow (a0_pos S)
  have hSep : (20 + 5 * (R₁ : ℝ)) * (S.L : ℝ)^m₁ * S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h := mul_le_mul_of_nonneg_right
      (show (S.L : ℝ) * (20 + 5 * (R₁ : ℝ)) ≤ S.R by
        have he := hRgeom'.trans hRS
        exact_mod_cast (show S.L * (20 + 5 * R₁) ≤ S.R by omega))
      (show 0 ≤ (S.L : ℝ)^m₁ by positivity)
    rw [Nat.cast_mul, hSm, Nat.cast_pow]
    convert h using 1
    ring
  have hSep₆ : max ϱs (6 * (L : ℝ) * R₁ * (L : ℝ)^m₁) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    refine max_le (hr.trans (by exact_mod_cast (le_max_left r _).trans hRm₀)) ?_
    have hR : 6 * L * R₁ ≤ S.R := ((le_max_left _ _).trans (le_max_right _ _)).trans hRS
    rw [← hSL] at hR
    rw [← hSL, ← hSm]
    exact_mod_cast Nat.mul_le_mul_right (S.L ^ S.mM) hR
  let T := retainedBaseReblock S m₁ hM (retained_base_cells hM)
  have hSame : T = S := retainedBaseReblock_same S hSm.symm hM (retained_base_cells hM)
  obtain ⟨hΩT, hΩC, hGrid, hNbd⟩ := retained_support_inner_reblocked_of_spacing S m₁ R₁ Rmin
    (by omega) hM hSpacing hRgeom' hSep W hW
  have hΩ : S.IsWide Ω := retained_support_inner_wide S m₁ R₁ Rmin (by omega) hRgeom' W hW
  have hΩW : S.ef ⁻¹' Ω ⊆ Z := fun _ hx => retained_support_inner_subset S m₁ R₁ W hx
  let pad := aV0 / (2 * K)
  let σ := α + pad
  let z := α + δ + pad
  let ρ := kR * z
  have hPad : 0 < pad := div_pos haV0 (by positivity)
  have hσ : 0 < σ := add_pos_of_nonneg_of_pos hα hPad
  have hαopen : α ≤ σ := le_add_of_nonneg_right hPad.le
  have hz : 0 ≤ z := by dsimp only [z]; positivity
  have hσz : σ ≤ z := by dsimp only [σ, z]; linarith only [hδ]
  have hδz : δ ≤ z := by dsimp only [z]; linarith only [hα, hPad]
  have hρ : 0 ≤ ρ := mul_nonneg hkR.le hz
  have hPadEq : K * pad = aV0 / 2 := by dsimp only [pad]; field_simp [hKpos.ne']
  have hKz : K * z ≤ aV0 := by
    dsimp only [z]
    rw [mul_add, hPadEq]
    dsimp only [Kstep] at hMove
    nlinarith only [hMove]
  have hza : z ≤ aV0 := (le_mul_of_one_le_left hz hK).trans hKz
  have hSmall (q : ℝ) (hq : 0 ≤ q) (hle : q ≤ scale) : q * z ≤ rCap := by
    have h := (le_div_iff₀ hScale).1 (haCut.trans (min_le_right cCov (rCap / scale)))
    rw [mul_comm] at h
    exact (mul_le_mul_of_nonneg_right hle hz).trans ((mul_le_mul_of_nonneg_left hza hScale.le).trans h)
  have hzCoeffs : 0 ≤ (L : ℝ)^2 ∧ 0 ≤ Real.sqrt N ∧ 0 ≤ (L : ℝ)^2 * kR ∧ 0 ≤ 480 * (L : ℝ) :=
    ⟨sq_nonneg _, Real.sqrt_nonneg _, mul_nonneg (sq_nonneg _) hkR.le, by positivity⟩
  obtain ⟨hsq, hN, hsqr, h480⟩ := hzCoeffs
  have hCapSq : (L : ℝ)^2 * z ≤ rCap := hSmall _ hsq (by
    dsimp only [scale]; linarith only [hkR.le, hN, hsqr, hkP.le, h480, hBox₀, hData₀])
  have hCapR : ρ ≤ rCap := hSmall _ hkR.le (by
    dsimp only [scale]; linarith only [hsq, hN, hsqr, hkP.le, h480, hBox₀, hData₀])
  have hCapN : Real.sqrt N * z ≤ rCap := hSmall _ hN (by
    dsimp only [scale]; linarith only [hsq, hkR.le, hsqr, hkP.le, h480, hBox₀, hData₀])
  have hCapSqR : (L : ℝ)^2 * ρ ≤ rCap := by
    rw [show (L : ℝ)^2 * ρ = ((L : ℝ)^2 * kR) * z by dsimp only [ρ]; ring]
    exact hSmall _ hsqr (by dsimp only [scale]; linarith only [hsq, hkR.le, hN, hkP.le, h480, hBox₀, hData₀])
  have hCapP : kP * z ≤ rCap := hSmall _ hkP.le (by
    dsimp only [scale]; linarith only [hsq, hkR.le, hN, hsqr, h480, hBox₀, hData₀])
  have hCap480 : 480 * (L : ℝ) * z ≤ rCap := hSmall _ h480 (by
    dsimp only [scale]; linarith only [hsq, hkR.le, hN, hsqr, hkP.le, hBox₀, hData₀])
  have hCapBox : bBox * z ≤ rCap := hSmall _ hBox₀ (by
    dsimp only [scale]; linarith only [hsq, hkR.le, hN, hsqr, hkP.le, h480, hData₀])
  have hCapData : bData * z ≤ rCap := hSmall _ hData₀ (by
    dsimp only [scale]; linarith only [hsq, hkR.le, hN, hsqr, hkP.le, h480, hBox₀])
  have hCutChart : rCap ≤ cChart / 4 := min_le_left _ _
  have hCutMove : rCap ≤ cMove := (min_le_right _ _).trans (min_le_left _ _)
  have hCutPerturb : rCap ≤ 1/512 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hCutData : rCap ≤ a₅ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hCutLog : rCap ≤ Real.log 2 / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hCutBox : rCap ≤ cBox :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  let β := Real.sqrt N * σ + 10 * ((S.L : ℝ)^2 * ρ)
  have hBeta : β ≤ kP * z := by
    dsimp only [β, kP, ρ]
    rw [hSL]
    have h := mul_le_mul_of_nonneg_left hσz hN
    nlinarith only [h]
  have hRegular : CMove * β ≤ aV0 := by
    have h := mul_le_mul_of_nonneg_left hBeta hCM
    have hK' : CMove * kP ≤ K := le_add_of_nonneg_left zero_le_one
    exact (h.trans_eq (by ring)).trans ((mul_le_mul_of_nonneg_right hK' hz).trans hKz)
  have hρBound : B₅ * (Cpf * σ + 480 * (S.L : ℝ) * δ) ≤ ρ := by
    rw [hSL]
    have h := add_le_add (mul_le_mul_of_nonneg_left hσz hCpf)
      (mul_le_mul_of_nonneg_left hδz h480)
    have he : B₅ * (Cpf * z + 480 * (L : ℝ) * z) = (kR - 1) * z := by dsimp only [kR]; ring
    exact (((mul_le_mul_of_nonneg_left h hB₅).trans_eq he).trans
      (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hz))
  have hStepData : 480 * (S.L : ℝ) * δ ≤ rCap := by
    rw [hSL]
    exact (mul_le_mul_of_nonneg_left hδz h480).trans hCap480
  have hStepChart : (S.L : ℝ)^2 * σ ≤ cChart := by
    rw [hSL]
    exact (mul_le_mul_of_nonneg_left hσz hsq).trans
      (hCapSq.trans (hCutChart.trans (by linarith only [hcChart])))
  obtain ⟨_, _, hInner⟩ := hCrit S hSL hM hSep₆ hWalk'
  apply retained_supported_orbit_step_of_canonical hG S Z Ω hWcollar hΩ hΩW hRM₂ α δ aV0
  intro U hU hBase
  have hBaseσ : RetainedBaseFieldBounds hG Z U σ := fun j hj =>
    ⟨fun i k x hx => ((hBase j hj).1 i k x hx).trans (mul_le_mul_of_nonneg_right hαopen (sq_nonneg _)),
      fun i x hx hy hs => ((hBase j hj).2 i x hx hy hs).trans
        (div_le_div_of_nonneg_right hαopen (pow_nonneg (Lattices.sp_pos S.Lpos j).le _))⟩
  have hCritT := (hInner Ω Z hΩT hΩC hGrid hNbd U σ hσ
    ((mul_le_mul_of_nonneg_left hσz hBox₀).trans (hCapBox.trans hCutBox))
    (fun i x _ => hU i x) hBaseσ).2.2
    (by simpa only [bData, Cpf, mul_assoc] using
      (mul_le_mul_of_nonneg_left hσz hData₀).trans (hCapData.trans hCutData))
  change RetainedPlaquetteCriticalSupportedAt (S := T) hG Ω (retainedBaseGaugeExtension Z U)
    (Cpf * σ) a₄ B_H C₆ a₅ B₅ at hCritT
  have hCritS : RetainedPlaquetteCriticalSupportedAt (S := S) hG Ω (retainedBaseGaugeExtension Z U)
      (Cpf * σ) a₄ B_H C₆ a₅ B₅ := supported_orbit_critical_transport hSame hG Ω (retainedBaseGaugeExtension Z U) hCritT
  obtain ⟨hU', hBase'⟩ := retained_supported_nearby_extension_bounds hG S Z U hU hBaseσ
  exact hSolution S hSL hRM Z Ω hWcollar hΩ hΩW σ (Cpf * σ) δ ρ aV0 a₄ B_H C₆ a₅ B₅
    hσ.le hStepChart hδ hρ hB₅ (hStepData.trans hCutData)
    (hStepData.trans_lt (hCutLog.trans_lt (half_lt_self (Real.log_pos one_lt_two)))) hρBound (hCapR.trans hCutChart)
    ((mul_le_mul_of_nonneg_left hσz hN).trans (hCapN.trans hCutPerturb))
    (by rw [hSL]; exact hCapSqR.trans hCutPerturb)
    (hBeta.trans (hCapP.trans hCutMove)) hRegular (haCut.trans (min_le_left _ _))
    (retainedBaseGaugeExtension Z U) hU' hBase' hCritS

end

end CoreLean.RetainedVariational