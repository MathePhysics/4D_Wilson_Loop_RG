module

public import CoreLean.Linearising
public import Mathlib.Analysis.Analytic.Inverse
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section

/-! Analytic extension of the contraction solution across the boundary of its parameter ball. -/

namespace CoreLean.Linearising.Data

open Filter Metric Topology
open scoped Classical Topology

noncomputable section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-- Use the unique bounded solution wherever it exists. This leaves room for
the analytic continuation across the boundary of the original parameter ball. -/
def extendedFix (P : Data X Y) (A : X) : Y :=
  if h : ∃! D, ‖D‖ ≤ P.a₃ ∧ D = P.C (A - P.H D) then Classical.choose h.exists else 0

theorem extendedFix_eq (P : Data X Y) {A : X} (hA : ‖A‖ ≤ P.a₃) :
    P.extendedFix A = P.fix A := by
  have h := P.fix_spec hA
  have he : ∃! D, ‖D‖ ≤ P.a₃ ∧ D = P.C (A - P.H D) :=
    ⟨P.fix A, ⟨h.1, h.2.1⟩, fun D hD => P.linearising_unique hA hD.1 h.1 hD.2 h.2.1⟩
  rw [extendedFix, dif_pos he]
  have hd := Classical.choose_spec he.exists
  exact P.linearising_unique hA hd.1 h.1 hd.2 h.2.1

theorem extendedFix_locally_unique (P : Data X Y)
    (hWide : ∀ A, ‖A‖ ≤ 3 * P.r₀ / 2 → HasFDerivAt P.C (P.C' A) A ∧ ‖P.C' A‖ ≤ P.κ' * ‖A‖)
    {A : X} (hA : ‖A‖ ≤ 3 * P.a₃ / 2) {D D' : Y}
    (hD : ‖D‖ ≤ P.a₃) (hD' : ‖D'‖ ≤ P.a₃)
    (h : D = P.C (A - P.H D)) (h' : D' = P.C (A - P.H D')) : D = D' := by
  let r := 3 * ((1 + P.B) * P.a₃) / 2
  have hr : r ≤ 3 * P.r₀ / 2 := by dsimp only [r]; linarith [P.cond₁]
  have hBall {D : Y} (hD : ‖D‖ ≤ P.a₃) : A - P.H D ∈ closedBall 0 r := by
    rw [mem_closedBall_zero_iff]
    have hH := (P.norm_H D).trans (mul_le_mul_of_nonneg_left hD P.B_nonneg)
    have h := (norm_sub_le A (P.H D)).trans (add_le_add hA hH)
    exact h.trans (by dsimp only [r]; nlinarith [mul_nonneg P.B_nonneg P.a₃_pos.le])
  have hel : ‖P.C (A - P.H D) - P.C (A - P.H D')‖ ≤
      P.κ' * r * ‖(A - P.H D) - (A - P.H D')‖ := by
    refine (convex_closedBall (0 : X) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f' := P.C') ?_ ?_ (hBall hD') (hBall hD)
    · intro Z hZ
      exact (hWide Z ((mem_closedBall_zero_iff.1 hZ).trans hr)).1.hasFDerivWithinAt
    · intro Z hZ
      exact (hWide Z ((mem_closedBall_zero_iff.1 hZ).trans hr)).2.trans
        (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hZ) P.κ'_nonneg)
  have hDiff : (A - P.H D) - (A - P.H D') = P.H (D' - D) := by rw [map_sub]; abel
  have hCoef : P.κ' * r * P.B ≤ 3 / 4 := by
    have hB : P.B ≤ 1 + P.B := by linarith
    have hP : 0 ≤ P.κ' * r := mul_nonneg P.κ'_nonneg (by
      dsimp only [r]; have := P.B_nonneg; have := P.a₃_pos; positivity)
    calc
      _ ≤ P.κ' * r * (1 + P.B) := mul_le_mul_of_nonneg_left hB hP
      _ = (3 / 4) * (2 * P.κ' * (1 + P.B)^2 * P.a₃) := by dsimp only [r]; ring
      _ ≤ _ := by linarith [P.cond₃]
  rw [← h, ← h', hDiff] at hel
  have hp : 0 ≤ P.κ' * r := by
    dsimp only [r]
    have := P.B_nonneg
    have := P.a₃_pos
    have := P.κ'_nonneg
    positivity
  have hH := mul_le_mul_of_nonneg_left (P.norm_H (D' - D)) hp
  have hFinal : ‖D - D'‖ ≤ (3 / 4) * ‖D' - D‖ := (hel.trans hH).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hCoef (norm_nonneg (D' - D)))
  rw [norm_sub_rev D' D] at hFinal
  exact sub_eq_zero.1 (norm_eq_zero.1 (by linarith [norm_nonneg (D - D')]))

theorem fix_inside (P : Data X Y) (hB : 1 ≤ P.B) {A₀ : X} (hA₀ : ‖A₀‖ ≤ P.a₃) :
    ‖P.fix A₀‖ < P.a₃ := by
  have hQuad := (P.fix_spec hA₀).2.2
  have hB₂ : (4 : ℝ) ≤ (1 + P.B)^2 := by nlinarith
  have hk : 4 * P.κ * P.a₃ ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hB₂ (mul_nonneg P.κ_nonneg P.a₃_pos.le)
    nlinarith [P.cond₂]
  have hn : 2 * P.κ * ‖A₀‖^2 ≤ P.a₃ / 2 := by
    have hA := pow_le_pow_left₀ (norm_nonneg A₀) hA₀ 2
    have hMult := mul_le_mul_of_nonneg_left hA (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) P.κ_nonneg)
    nlinarith [mul_le_mul_of_nonneg_right hk P.a₃_pos.le]
  exact (hQuad.trans hn).trans_lt (by linarith [P.a₃_pos])

/-- Analytic implicit inversion of the nonlinear fixed-point equation. -/
theorem extendedFix_analytic_equation [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y]
    (P : Data X Y) (hB : 1 ≤ P.B)
    (hAn : ∀ A, ‖A‖ ≤ 3 * P.r₀ / 2 → AnalyticAt ℂ P.C A)
    (hWide : ∀ A, ‖A‖ ≤ 3 * P.r₀ / 2 → HasFDerivAt P.C (P.C' A) A ∧ ‖P.C' A‖ ≤ P.κ' * ‖A‖)
    {A₀ : X} (hA₀ : ‖A₀‖ ≤ P.a₃) : AnalyticAt ℂ P.extendedFix A₀ ∧
      ∀ᶠ A in 𝓝 A₀, P.extendedFix A = P.C (A - P.H (P.extendedFix A)) := by
  let D₀ := P.fix A₀
  let p : X × Y := (A₀, D₀)
  obtain ⟨hD₀, hFix, -⟩ := P.fix_spec hA₀
  have hD₀' : ‖D₀‖ < P.a₃ := P.fix_inside hB hA₀
  have hT : ‖P.T A₀‖ ≤ P.r₀ := (P.norm_arg_le hA₀ hD₀).trans P.cond₁
  have hr₀ : 0 < P.r₀ :=
    (mul_pos (by linarith [P.B_nonneg]) P.a₃_pos).trans_le P.cond₁
  let L := (ContinuousLinearMap.fst ℂ X Y) - P.H.comp (ContinuousLinearMap.snd ℂ X Y)
  let F (q : X × Y) := (q.1, q.2 - P.C (L q))
  let DF := (ContinuousLinearMap.fst ℂ X Y).prod
    (ContinuousLinearMap.snd ℂ X Y - (P.C' (P.T A₀)).comp L)
  have hA : AnalyticAt ℂ F p := analyticAt_fst.prod
    (analyticAt_snd.sub ((hAn (P.T A₀) (hT.trans (by linarith))).comp_of_eq (L.analyticAt p) rfl))
  have hFD : HasFDerivAt F DF p := hasFDerivAt_fst.prodMk
    (hasFDerivAt_snd.sub ((P.deriv_C _ hT).comp p L.hasFDerivAt))
  have hInjective : Function.Injective DF := by
    intro q q' hq
    have hZero : DF (q - q') = 0 := by rw [map_sub, hq, sub_self]
    have h₁ : (q - q').1 = 0 := congrArg Prod.fst hZero
    have h₂ : (q - q').2 + (P.C' (P.T A₀)).comp P.H (q - q').2 = 0 := by
      have := congrArg Prod.snd hZero
      change (q - q').2 - P.C' (P.T A₀) ((q - q').1 - P.H (q - q').2) = 0 at this
      rw [h₁, zero_sub, map_neg, sub_neg_eq_add] at this
      exact this
    have hNorm := ((P.C' (P.T A₀)).comp P.H).le_opNorm (q - q').2
    have hEq : (P.C' (P.T A₀)).comp P.H (q - q').2 = -(q - q').2 := by
      exact eq_neg_of_add_eq_zero_right h₂
    rw [hEq, norm_neg] at hNorm
    have h := hNorm.trans (mul_le_mul_of_nonneg_right (P.norm_CH_le hA₀) (norm_nonneg _))
    have h₃ : (q - q').2 = 0 := norm_eq_zero.1 (by linarith [norm_nonneg (q - q').2])
    exact sub_eq_zero.1 (Prod.ext h₁ h₃)
  let DF' := ContinuousLinearEquiv.ofBijective DF (LinearMap.ker_eq_bot.2 hInjective)
    (LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1 hInjective))
  have hStrict : HasStrictFDerivAt F (DF' : (X × Y) →L[ℂ] (X × Y)) p := by
    rw [ContinuousLinearEquiv.coe_ofBijective, ← hFD.fderiv]
    exact hA.hasStrictFDerivAt
  have hFp : F p = (A₀, (0 : Y)) := Prod.ext rfl (sub_eq_zero.2 hFix)
  let ψ := hStrict.localInverse F DF' p
  have hψ : AnalyticAt ℂ ψ (A₀, 0) := by
    have hCoe : ⇑(hStrict.toOpenPartialHomeomorph F) = F := hStrict.toOpenPartialHomeomorph_coe
    have hAna : AnalyticAt ℂ (hStrict.toOpenPartialHomeomorph F) p := by rwa [hCoe]
    have hfd : fderiv ℂ (hStrict.toOpenPartialHomeomorph F) p = (DF' : _ →L[ℂ] _) := by
      rw [hCoe]; exact hStrict.hasFDerivAt.fderiv
    have h := (hStrict.toOpenPartialHomeomorph F).analyticAt_symm'
      hStrict.mem_toOpenPartialHomeomorph_source hAna hfd
    rwa [hCoe, hFp] at h
  let g (A : X) := (ψ (A, 0)).2
  have hG : AnalyticAt ℂ g A₀ := analyticAt_snd.comp
    (hψ.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl)
  have hG₀ : g A₀ = D₀ := by
    change (ψ (A₀, 0)).2 = D₀
    rw [← hFp, show ψ (F p) = p from hStrict.localInverse_apply_image]
  have hGsmall : ∀ᶠ A in 𝓝 A₀, ‖g A‖ ≤ P.a₃ :=
    ((continuous_norm.continuousAt.comp hG.continuousAt).eventually_lt continuousAt_const
      (by change ‖g A₀‖ < P.a₃; rwa [hG₀])).mono fun _ h => h.le
  have hNear : ∀ᶠ A : X in 𝓝 A₀, ‖A‖ ≤ 3 * P.a₃ / 2 := by
    exact (continuous_norm.continuousAt.eventually_lt continuousAt_const
      (by linarith [P.a₃_pos] : ‖A₀‖ < 3 * P.a₃ / 2)).mono fun _ h => h.le
  have hEmbed : Tendsto (fun A : X => (A, (0 : Y))) (𝓝 A₀) (𝓝 (F p)) := by
    rw [hFp]
    exact (continuous_id.prodMk continuous_const).continuousAt
  have hRight : ∀ᶠ A : X in 𝓝 A₀, F (ψ (A, 0)) = (A, 0) :=
    hEmbed.eventually hStrict.eventually_right_inverse
  have hEq : ∀ᶠ A in 𝓝 A₀, g A = P.extendedFix A ∧ g A = P.C (A - P.H (g A)) := by
    filter_upwards [hGsmall, hNear, hRight] with A hg hA hEq
    have h₁ : (ψ (A, 0)).1 = A := congrArg Prod.fst hEq
    have h₂ : g A = P.C (A - P.H (g A)) := by
      have h := congrArg Prod.snd hEq
      have h₀ : g A - P.C ((ψ (A, 0)).1 - P.H (g A)) = 0 := h
      rw [h₁] at h₀
      exact sub_eq_zero.1 h₀
    have he : ∃! D, ‖D‖ ≤ P.a₃ ∧ D = P.C (A - P.H D) :=
      ⟨g A, ⟨hg, h₂⟩, fun D hD => P.extendedFix_locally_unique hWide hA hD.1 hg hD.2 h₂⟩
    refine ⟨?_, h₂⟩
    rw [extendedFix, dif_pos he]
    exact (P.extendedFix_locally_unique hWide hA (Classical.choose_spec he.exists).1 hg
      (Classical.choose_spec he.exists).2 h₂).symm
  refine ⟨hG.congr (hEq.mono fun _ h => h.1), ?_⟩
  filter_upwards [hEq] with A h using h.1 ▸ h.2

theorem extendedFix_fderiv (P : Data X Y) {A₀ : X} (hA₀ : ‖A₀‖ ≤ P.a₃)
    (hAn : AnalyticAt ℂ P.extendedFix A₀)
    (hEq : ∀ᶠ A in 𝓝 A₀, P.extendedFix A = P.C (A - P.H (P.extendedFix A))) :
    fderiv ℂ P.extendedFix A₀ = P.dfix A₀ := by
  have hT : ‖P.T A₀‖ ≤ P.r₀ := (P.norm_arg_le hA₀ (P.fix_spec hA₀).1).trans P.cond₁
  have hAt : A₀ - P.H (P.extendedFix A₀) = P.T A₀ := by rw [P.extendedFix_eq hA₀, T]
  have hC := P.deriv_C (P.T A₀) hT
  rw [← hAt] at hC
  have hd := hC.comp A₀ ((hasFDerivAt_id A₀).sub
    (P.H.hasFDerivAt.comp A₀ hAn.differentiableAt.hasFDerivAt))
  have hDeriv := (hd.congr_of_eventuallyEq hEq).fderiv
  apply ContinuousLinearMap.ext
  intro δ
  let d := fderiv ℂ P.extendedFix A₀ δ
  let d' := P.dfix A₀ δ
  have h : d = P.C' (P.T A₀) (δ - P.H d) := by
    simpa only [hAt, ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply]
      using congrArg (fun M : X →L[ℂ] Y => M δ) hDeriv
  have h' : d' = P.C' (P.T A₀) (δ - P.H d') := P.dfix_eq hA₀ δ
  have hh : d - d' = ((P.C' (P.T A₀)).comp P.H) (d' - d) := by
    calc
      _ = P.C' (P.T A₀) (δ - P.H d) - P.C' (P.T A₀) (δ - P.H d') := congrArg₂ (· - ·) h h'
      _ = _ := by simp only [ContinuousLinearMap.comp_apply, map_sub]; abel
  have hNorm : ‖d - d'‖ ≤ (1 / 2) * ‖d - d'‖ := by
    calc
      ‖d - d'‖ = ‖((P.C' (P.T A₀)).comp P.H) (d' - d)‖ := congrArg norm hh
      _ ≤ _ := (((P.C' (P.T A₀)).comp P.H).le_opNorm _).trans
        (by rw [norm_sub_rev d' d]; exact mul_le_mul_of_nonneg_right (P.norm_CH_le hA₀) (norm_nonneg _))
  exact sub_eq_zero.1 (norm_eq_zero.1 (by linarith [norm_nonneg (d - d')]))

end

end CoreLean.Linearising.Data
