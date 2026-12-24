module

public import CoreLean.RetainedHaarDensity
public import HaarChartDensity

@[expose] public section

/-!
# `lem:haar-density`: the exponential chart of `G`

BALABAN_CORE.tex (`5897e58756b5`), `lem:haar-density`. Plan: `SECTION10_PLAN.md`, A4, (F6), (L7).

The chart `X ↦ e^{iX}` of `G` by the ball `‖X‖ < log 2` of `𝔤` is an `ExpChart` of the library `HaarChartDensity`
(`expChart`): its image is open (`isOpen_chart_image`, by `log_mem_lie` and translation), its inverse is
`π ∘ (1/i)Log`, and its group law is `Ψ_𝔤` with the derivative `dPsi2`. `lem_haar_density` is the theorem
`ExpChart.haar_density` of the library for this chart, the normalised Haar measure, and `volG`.
-/

open Matrix MeasureTheory Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section Chart

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- `ι(V) = (1/i) Log V`. -/
def logG (V : G.carrier) : Mat := (1 / Complex.I : ℂ) • LogM (((V : G.carrier) : GLN) : Mat)

lemma continuousOn_logG : ContinuousOn (logG (G := G)) {V | ‖(((V : G.carrier) : GLN) : Mat) - 1‖ < 1} := by
  have h1 : ContinuousOn (LogM (N := N)) {W | ‖W - 1‖ < 1} := analyticOnNhd_LogM.continuousOn
  have h2 : Continuous fun V : G.carrier => (((V : G.carrier) : GLN) : Mat) :=
    Units.continuous_val.comp continuous_subtype_val
  exact (h1.comp h2.continuousOn fun V (hV : V ∈ {V : G.carrier | ‖(((V : G.carrier) : GLN) : Mat) - 1‖ < 1}) =>
    (hV : ‖(((V : G.carrier) : GLN) : Mat) - 1‖ < 1)).const_smul (1 / Complex.I : ℂ)

lemma mem_ball_iff (X : ↥(lieSub hG)) : X ∈ ball (0 : ↥(lieSub hG)) (Real.log 2) ↔ ‖(X : Mat)‖ < Real.log 2 := by
  rw [mem_ball, dist_zero_right]; rfl

lemma chartG_near_one' {X : ↥(lieSub hG)} (hX : ‖(X : Mat)‖ < Real.log 2) :
    ‖(((chartG hG X : G.carrier) : GLN) : Mat) - 1‖ < 1 := by
  rw [chartG_val]
  exact norm_exp_sub_one_lt_one (by rw [CoreLean.norm_I_smul]; exact hX)

/-- Near `id`, an element of `G` is `φ(A)` with a small `A ∈ 𝔤`. -/
lemma near_one (hGc : IsClosed G.mats) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ W : G.carrier, ‖(((W : G.carrier) : GLN) : Mat) - 1‖ < r →
      ∃ hA : logG (G := G) W ∈ G.lie, ‖logG (G := G) W‖ < ε ∧ chartG hG ⟨logG (G := G) W, hA⟩ = W := by
  obtain ⟨rl, hrl, hrl4, hlog⟩ := RelativeAverage.log_mem_lie G hGc
  refine ⟨min rl (ε / 2), lt_min hrl (by linarith), fun W hW => ?_⟩
  have hW' : ‖(((W : G.carrier) : GLN) : Mat) - 1‖ ≤ min rl (ε / 2) := hW.le
  obtain ⟨hA, hAn, hAe⟩ := hlog _ W.2 _ hW' (min_le_left _ _)
  refine ⟨hA, ?_, ?_⟩
  · have hpi : Real.pi < 4 := Real.pi_lt_four
    have : min rl (ε / 2) ≤ ε / 2 := min_le_right _ _
    show ‖(1 / Complex.I : ℂ) • LogM (((W : G.carrier) : GLN) : Mat)‖ < ε
    nlinarith [norm_nonneg ((1 / Complex.I : ℂ) • LogM (((W : G.carrier) : GLN) : Mat)), Real.pi_pos,
      norm_nonneg ((((W : G.carrier) : GLN) : Mat) - 1)]
  · apply Subtype.ext; apply Units.ext
    rw [chartG_val]
    show NormedSpace.exp (Complex.I • ((1 / Complex.I : ℂ) • LogM (((W : G.carrier) : GLN) : Mat))) = _
    rw [← hAe, exp_LogM (by linarith [min_le_left rl (ε / 2)])]

lemma chartG_zero : chartG hG 0 = 1 := by
  apply Subtype.ext; apply Units.ext
  rw [chartG_val, ZeroMemClass.coe_zero, smul_zero, NormedSpace.exp_zero]; rfl

/-- **The image of the ball is open in `G`**: near `φ(X₀)`, `W = φ(X₀)φ(A)` with `A = ι(φ(X₀)⁻¹W)` small, and
`φ(X₀)φ(A) = φ(Ψ(X₀, A))` with `Ψ(X₀, A)` in the ball. -/
theorem isOpen_chart_image (hGc : IsClosed G.mats) :
    IsOpen (chartG hG '' ball (0 : ↥(lieSub hG)) (Real.log 2)) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨X₀, hX₀, rfl⟩
  have hX₀' : ‖(X₀ : Mat)‖ < Real.log 2 := (mem_ball_iff hG X₀).1 hX₀
  set η := (Real.log 2 - ‖(X₀ : Mat)‖) / 2 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  have hηl : η < Real.log 2 := by rw [hη]; linarith [norm_nonneg (X₀ : Mat)]
  have hX₀η : ‖(X₀ : Mat)‖ ≤ Real.log 2 - η := by rw [hη]; linarith
  obtain ⟨δ, hδ, hδf⟩ := exists_delta' (N := N) (η := η) (ε := η / 2) hη0 hηl (by linarith)
  obtain ⟨r, hr, hnear⟩ := near_one hG hGc (ε := min δ (η / 2)) (lt_min hδ (by linarith))
  have hc : Continuous fun W : G.carrier => ‖((((chartG hG X₀)⁻¹ * W : G.carrier) : GLN) : Mat) - 1‖ :=
    ((Units.continuous_val.comp continuous_subtype_val).comp (continuous_const.mul continuous_id)
      |>.sub continuous_const).norm
  have h0 : ‖((((chartG hG X₀)⁻¹ * chartG hG X₀ : G.carrier) : GLN) : Mat) - 1‖ < r := by
    rw [inv_mul_cancel]; simpa using hr
  refine Filter.mem_of_superset (hc.continuousAt.preimage_mem_nhds (gt_mem_nhds h0)) fun W hW => ?_
  obtain ⟨hA, hAn, hAe⟩ := hnear _ hW
  set A : ↥(lieSub hG) := ⟨logG ((chartG hG X₀)⁻¹ * W), hA⟩
  have hAδ : ‖(A : Mat)‖ ≤ δ := hAn.le.trans (min_le_left _ _)
  have hsum : ‖(X₀ : Mat)‖ + ‖(A : Mat)‖ < Real.log 2 := by
    have : ‖(A : Mat)‖ < η / 2 := lt_of_lt_of_le hAn (min_le_right _ _)
    linarith
  refine ⟨psiL hG X₀ A, ?_, ?_⟩
  · rw [mem_ball_iff, psiL_val hG hGc hsum]
    have h1 := hδf (X₀ : Mat) (A : Mat) hX₀η hAδ
    have h2 := norm_add_le (X₀ : Mat) (psi (X₀ : Mat) (A : Mat) - (X₀ : Mat))
    rw [add_sub_cancel] at h2
    linarith
  · rw [← chartG_mul hG hGc hsum, hAe, mul_inv_cancel_left]

/-- The group law of the chart is `Ψ_𝔤`. -/
lemma log_chart_mul (X Z : ↥(lieSub hG)) :
    projL hG (logG (chartG hG X * chartG hG Z)) = psiL hG X Z := by
  simp only [logG, psiL, Subgroup.coe_mul, Units.val_mul, chartG_val]
  rw [psi_eq_Log, one_div]

variable (hGc : IsClosed G.mats)

/-- **The exponential chart of `G`.** -/
def expChart : HaarChartDensity.ExpChart G.carrier ↥(lieSub hG) where
  φ := chartG hG
  log V := projL hG (logG V)
  R := Real.log 2
  R_pos := Real.log_pos one_lt_two
  continuous_φ := continuous_chartG hG
  log_φ X hX := Subtype.ext (by
    have hX' : ‖(X : Mat)‖ < Real.log 2 := hX
    rw [show logG (chartG hG X) = (X : Mat) from log_chartG hG hX']; exact projL_val hG X.2)
  φ_zero := chartG_zero hG
  φ_neg X := chartG_neg hG X
  isOpen_image := isOpen_chart_image hG hGc
  continuousOn_log := by
    refine (projL hG).continuous.comp_continuousOn (continuousOn_logG.mono ?_)
    rintro _ ⟨X, hX, rfl⟩
    exact chartG_near_one' hG ((mem_ball_iff hG X).1 hX)
  D := dPsi2 hG
  hasFDerivAt X Y hX hY hXY := by
    have e : (fun Z => projL hG (logG (chartG hG X * chartG hG Z))) = psiL hG X :=
      funext fun Z => log_chart_mul hG X Z
    show HasFDerivAt (fun Z => projL hG (logG (chartG hG X * chartG hG Z))) (dPsi2 hG X Y) Y
    rw [e]
    obtain ⟨W, hW, hWe⟩ := hXY
    refine hasFDerivAt_psiL2_dom hG ?_
    show ‖NormedSpace.exp (Complex.I • (X : Mat)) * NormedSpace.exp (Complex.I • (Y : Mat)) - 1‖ < 1
    have := congrArg (fun V : G.carrier => (((V : G.carrier) : GLN) : Mat)) hWe
    simp only [Subgroup.coe_mul, Units.val_mul, chartG_val] at this
    rw [← this]
    exact norm_exp_sub_one_lt_one (by rw [CoreLean.norm_I_smul]; exact (mem_ball_iff hG W).1 hW)
  continuousOn_D := by
    refine (continuousOn_dPsi2_dom hG).mono ?_
    rintro ⟨X, Y⟩ ⟨-, -, W, hW, hWe⟩
    show ‖NormedSpace.exp (Complex.I • (X : Mat)) * NormedSpace.exp (Complex.I • (Y : Mat)) - 1‖ < 1
    have := congrArg (fun V : G.carrier => (((V : G.carrier) : GLN) : Mat)) hWe
    simp only [Subgroup.coe_mul, Units.val_mul, chartG_val] at this
    rw [← this]
    exact norm_exp_sub_one_lt_one (by rw [CoreLean.norm_I_smul]; exact (mem_ball_iff hG W).1 hW)

variable [CompactSpace G.carrier] [NeZero N]

/-- **`σ`**: the density of `lem:haar-density`. -/
def haarDensity : ↥(lieSub hG) → ℝ := (expChart hG hGc).density (WilsonLoop.haar G) (volG hG)

/-- **`lem:haar-density`, the first sentence**: there is exactly one function `σ`, continuous on the ball
`{X ∈ 𝔤 | ‖X‖ < log 2}`, with `∫ f dV = ∫ f(e^{iX}) σ(X) dX` for the continuous functions `f` on `G` supported in the
image of the ball; it is nonnegative and `σ₀ = σ(0) > 0`. -/
theorem lem_haar_density :
    ContinuousOn (haarDensity hG hGc) (ball 0 (Real.log 2)) ∧ (∀ X, 0 ≤ haarDensity hG hGc X) ∧
      0 < haarDensity hG hGc 0 ∧
      (∀ F : G.carrier → ℝ, Continuous F → tsupport F ⊆ chartG hG '' ball 0 (Real.log 2) →
        ∫ V, F V ∂(WilsonLoop.haar G) =
          ∫ X, (ball (0 : ↥(lieSub hG)) (Real.log 2)).indicator
            (fun X => F (chartG hG X) * haarDensity hG hGc X) X ∂(volG hG)) ∧
      ∀ σ' : ↥(lieSub hG) → ℝ, ContinuousOn σ' (ball 0 (Real.log 2)) →
        (∀ F : G.carrier → ℝ, Continuous F → tsupport F ⊆ chartG hG '' ball 0 (Real.log 2) →
          ∫ V, F V ∂(WilsonLoop.haar G) =
            ∫ X, (ball (0 : ↥(lieSub hG)) (Real.log 2)).indicator (fun X => F (chartG hG X) * σ' X) X ∂(volG hG)) →
        ∀ X, ‖X‖ < Real.log 2 → σ' X = haarDensity hG hGc X := by
  haveI : (WilsonLoop.haar G).IsHaarMeasure := by unfold WilsonLoop.haar; infer_instance
  exact (expChart hG hGc).haar_density (WilsonLoop.haar G) (volG hG)

end Chart

end RetainedUnit
end CoreLean

end
