module

public import CoreLean.RetainedLinearisingPairFixedPoint
public import CoreLean.RetainedConstraintRemainderTaylor

@[expose] public section

/-! Weighted derivatives of the physical linearising fixed point. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete SmallFieldBlocks SFBounds BlockFormDirichlet
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Layer[" ΩD "]" => retainedLayerBonds S ΩD
local notation "Rows[" ΩD "]" => (Layer[ΩD] → Mat)
local notation "V[" A "]" => landauValueNorm (fun _ => 1) (-1) A
local notation "logUnit" => (fun U : Matˣ => LogM (U : Mat))

private theorem remMap_analytic_zero_of_remainder {ΩD : Set Torus} {U : Cfg}
    {δ c₄ c₄''' C₂ C₃ C_Q C_K : ℝ} (hc₄ : 0 < c₄)
    (hR : RetainedConstraintRemainderAt ΩD U δ c₄ c₄''' C₂ C₃ C_Q C_K)
    (c : Layer[ΩD]) : AnalyticAt ℂ (remMap S (fun _ => True) logUnit U c.val) 0 := by
  have hzero : V[(0 : Forms)] = 0 := by rw [← retainedLinearisingFineScale_norm, map_zero, norm_zero]
  have hA : (S.L : ℝ) * V[(0 : Forms)] < c₄ := by simpa only [hzero, mul_zero] using hc₄
  have hRow := (analyticAt_pi_iff.1 (hR.analytic 0 hA)) c
  have hac : (c.val.ac : ℂ) ≠ 0 := by exact_mod_cast c.val.ac_pos.ne'
  have heq : remMap S (fun _ => True) logUnit U c.val = fun A =>
      (c.val.ac : ℂ) • retainedConstraintRemainder ΩD U A c +
        RemainderLink.Lseq S (fun _ => True) logUnit U c.val A := by
    funext A
    simp [retainedConstraintRemainder, smul_smul, hac, RemainderLink.Cseq]
  rw [heq]
  exact (hRow.fun_const_smul (c := (c.val.ac : ℂ))).add
    ((RemainderLink.Lseq S (fun _ => True) logUnit U c.val).analyticAt 0)

private theorem layerQuadratic_diagonal_fderiv (ΩD : Set Torus) (U : Cfg)
    (h₀ : ∀ c : Layer[ΩD], AnalyticAt ℂ (remMap S (fun _ => True) logUnit U c.val) 0)
    (A B : Forms) : fderiv ℂ (fun Z => retainedConstraintQuadratic ΩD U Z Z) A B =
      (2 : ℂ) • retainedConstraintQuadratic ΩD U A B := by
  have hDiff : DifferentiableAt ℂ (fun Z => retainedConstraintQuadratic ΩD U Z Z) A :=
    differentiableAt_pi.2 fun c => constraintQuadraticRow_differentiableAt U c.val A
  funext c
  have h := congrArg (fun L : Forms →L[ℂ] Mat => L B) (fderiv_apply hDiff c)
  exact h.symm.trans (constraintQuadraticRow_deriv U c.val (h₀ c).contDiffAt A B)

theorem retainedLinearisingFixedPoint_direction_bounds (ΩD : Set Torus) {U : Cfg}
    (H : Rows[ΩD] →ₗ[ℂ] Forms) {B θ δ c₄ c₄''' C₂ C₃ C_Q C_K : ℝ}
    (hB : 1 ≤ B) (hθ : 0 ≤ θ) (hθδ : θ ≤ δ / 8) (hc₄ : 0 < c₄)
    (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hH : RetainedLinearisingHBound ΩD U H B θ)
    (hR : RetainedConstraintRemainderAt ΩD U δ c₄ c₄''' C₂ C₃ C_Q C_K) :
    let P := retainedLinearisingData ΩD H (zero_le_one.trans hB) hθ hθδ hc₄ hC₂ hC₃ hH hR
    let D := retainedLinearisingFixedPoint ΩD P
    ∀ A', V[A'] ≤ P.a₃ → ∀ (w : Bp S → ℝ), landauWeightOfRate θ w → ∀ Z : Forms,
    let d := fderiv ℂ D A' Z
    let d₃ := fderiv ℂ (fun A => D A - retainedConstraintQuadratic ΩD U A A) A' Z
    retainedLinearisingLayerNorm ΩD w d ≤ 6 * P.κ' * V[A'] * landauValueNorm w (-1) Z ∧
    landauFieldNorm U w (Z - H d) ≤ 4 * landauFieldNorm U w Z ∧
    retainedLinearisingLayerNorm ΩD w d₃ ≤
      P.κ' * (2 * P.κ * P.B + 18 * P.κ' * P.B + 36 * (2 * S.L / c₄)) *
        V[A']^2 * landauValueNorm w (-1) Z := by
  intro P D A' hA' w hw Z d d₃
  let X := retainedLinearisingFineScale (N := N) S
  let Y := retainedLinearisingLayerScale (N := N) ΩD
  let A₀ := X A'
  let M := P.T A₀
  let v (A : Forms) := landauValueNorm w (-1) (X.symm A)
  let W (ν : Rows[ΩD]) := retainedLinearisingLayerNorm ΩD w (Y.symm ν)
  let q : ℝ := 2 * (S.L : ℝ) / c₄
  let pr : (LBond S → Mat) →ₗ[ℂ] Rows[ΩD] := LinearMap.pi fun c => LinearMap.proj c.val
  let C₂s := ((((C2 S (fun _ => True) logUnit U).comp X.symm.toLinearMap).compl₂ X.symm.toLinearMap).compr₂
    (Y.toLinearMap.comp pr)).toContinuousBilinearMap
  let C₃s (A : Forms) := P.C' A - (2 : ℂ) • C₂s A
  have h₀ := remMap_analytic_zero_of_remainder hc₄ hR
  have hWeak := retainedLinearisingWeight_mono w hθδ hw
  have hW₀ : ∀ ν, 0 ≤ W ν := fun ν => retainedLinearisingLayerNorm_nonneg ΩD w (fun _ => (hw.1 _).le) _
  have hv₀ : ∀ A, 0 ≤ v A := fun A => retainedLinearisingValue_nonneg w (fun _ => (hw.1 _).le) _
  have hs (A : Forms) : V[X.symm A] = ‖A‖ := by
    rw [← retainedLinearisingFineScale_norm, show X (X.symm A) = A from X.apply_symm_apply A]
  have hs₀ : ‖A₀‖ = V[A'] := retainedLinearisingFineScale_norm A'
  have hvSub (A Z : Forms) : v (A - Z) ≤ v A + v Z := by
    dsimp only [v]; rw [map_sub]; exact retainedLinearisingValue_sub w (fun _ => (hw.1 _).le) _ _
  have hwAdd (μ ν : Rows[ΩD]) : W (μ + ν) ≤ W μ + W ν := by
    dsimp only [W]; rw [map_add]; exact retainedLinearisingLayerNorm_add ΩD w (fun _ => (hw.1 _).le) _ _
  have hwNeg (μ : Rows[ΩD]) : W (-μ) = W μ := by
    dsimp only [W]; rw [map_neg]; exact retainedLinearisingLayerNorm_neg ΩD w _
  have hh (ν : Rows[ΩD]) : X.symm (P.H ν) = H (Y.symm ν) := X.symm_apply_apply _
  have hvH (ν : Rows[ΩD]) : v (P.H ν) ≤ P.B * W ν := by
    dsimp only [v, W]
    rw [hh]
    exact (le_max_left _ _).trans (hH w hw _)
  have ha : ‖A₀‖ ≤ P.a₃ := hs₀ ▸ hA'
  have hM : ‖M‖ ≤ P.r₀ := (P.norm_arg_le ha (P.fix_spec ha).1).trans P.cond₁
  have hL : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hHalf : (S.L : ℝ) * V[X.symm M] ≤ c₄ / 2 := by
    rw [hs]
    change ‖M‖ ≤ c₄ / (2 * (S.L : ℝ)) at hM
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (S.L : ℝ))).1 hM
    nlinarith only [h]
  have hSmall : (S.L : ℝ) * V[X.symm M] < c₄ := hHalf.trans_lt (by linarith)
  have han := hR.analytic (X.symm M) hSmall
  have hk : C₃ * (S.L : ℝ) * retainedAverageWeightLoss S δ ≤ P.κ' := by
    change _ ≤ (C₃ + 1) * (S.L : ℝ) * retainedAverageWeightLoss S δ
    have hLoss : 0 ≤ retainedAverageWeightLoss S δ := by unfold retainedAverageWeightLoss; positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hL.le) hLoss
  have hdc (Z : Forms) : Y.symm (P.C' M Z) = fderiv ℂ (retainedConstraintRemainder ΩD U) (X.symm M) (X.symm Z) := by
    change Y.symm (fderiv ℂ (retainedLinearisingScaledRemainder ΩD U) M Z) = _
    rw [retainedLinearisingScaledRemainder_fderiv ΩD han, Y.symm_apply_apply]
  have hdc_bound (Z : Forms) : W (P.C' M Z) ≤ P.κ' * ‖M‖ * v Z := by
    dsimp only [W, v]
    rw [hdc]
    apply (retainedLinearisingLayerNorm_le ΩD w _ (by positivity [P.κ'_nonneg, hv₀ Z])).2
    have h := hR.derivative_bound w hWeak (X.symm M) (X.symm Z) hSmall
    intro c
    refine (h c).trans ?_
    rw [hs]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (norm_nonneg _)) (hv₀ Z)
  have hq₀ (A Z : Forms) : Y.symm ((2 : ℂ) • C₂s A Z) =
      (2 : ℂ) • retainedConstraintQuadratic ΩD U (X.symm A) (X.symm Z) := by
    change Y.symm ((2 : ℂ) • Y (retainedConstraintQuadratic ΩD U (X.symm A) (X.symm Z))) = _
    rw [map_smul, Y.symm_apply_apply]
  have hq₂ (A Z : Forms) : W ((2 : ℂ) • C₂s A Z) ≤ P.κ' * ‖A‖ * v Z := by
    dsimp only [W, v]
    rw [hq₀]
    apply (retainedLinearisingLayerNorm_le ΩD w _ (by positivity [P.κ'_nonneg, hv₀ Z])).2
    have h := hR.second_bound w hWeak (X.symm A) (X.symm Z)
    intro c
    refine (h c).trans ?_
    rw [hs]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (norm_nonneg _)) (hv₀ Z)
  have hDiag (A : Forms) : DifferentiableAt ℂ (fun Z => retainedConstraintQuadratic ΩD U Z Z) A :=
    differentiableAt_pi.2 fun c => constraintQuadraticRow_differentiableAt U c.val A
  have hq₃ (Z : Forms) : W (C₃s M Z) ≤ q * P.κ' * ‖M‖^2 * v Z := by
    change retainedLinearisingLayerNorm ΩD w (Y.symm (P.C' M Z - (2 : ℂ) • C₂s M Z)) ≤ _
    rw [map_sub, hdc, hq₀, ← layerQuadratic_diagonal_fderiv ΩD U h₀,
      ← sub_apply, ← fderiv_fun_sub han.differentiableAt (hDiag _)]
    apply (retainedLinearisingLayerNorm_le ΩD w _ (by positivity [P.κ'_nonneg, hv₀ Z, hc₄])).2
    have h := hR.third_bound w hWeak (X.symm M) (X.symm Z) hHalf
    intro c
    refine (h c).trans ?_
    rw [hs]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ q)) (sq_nonneg _)) (hv₀ Z)
  have hd : d = Y.symm (P.dfix A₀ (X Z)) :=
    (retainedLinearisingFixedPoint_spec ΩD H hB hθ hθδ hc₄ hC₂ hC₃ hH hR A' hA').2.2.2 Z
  have he := P.dfix_weighted W v ha hdc_bound hvH hvSub hv₀ hW₀ (X Z)
  have hdz : retainedLinearisingLayerNorm ΩD w d ≤ 6 * P.κ' * V[A'] * landauValueNorm w (-1) Z := by
    rw [hd]
    simpa only [W, v, X.symm_apply_apply, hs₀] using he.1
  refine ⟨hdz, ?_, ?_⟩
  · have hκB : 6 * P.κ' * P.B * ‖A₀‖ ≤ 3 := by
      have hp : P.B ≤ (1 + P.B)^2 := by nlinarith only [P.B_nonneg, sq_nonneg P.B]
      have h₁ := mul_le_mul_of_nonneg_right hp (mul_nonneg P.κ'_nonneg P.a₃_pos.le)
      have h₂ := mul_le_mul_of_nonneg_left ha (mul_nonneg P.κ'_nonneg P.B_nonneg)
      nlinarith only [h₁, h₂, P.cond₃]
    rw [hs₀] at hκB
    let z := landauValueNorm w (-1) Z
    let s := landauFieldNorm U w Z
    have hz : 0 ≤ z := retainedLinearisingValue_nonneg w (fun _ => (hw.1 _).le) Z
    have hzs : z ≤ s := le_max_left _ _
    have hHd : landauFieldNorm U w (H d) ≤ P.B * retainedLinearisingLayerNorm ΩD w d := hH w hw d
    calc
      _ ≤ s + landauFieldNorm U w (H d) := landauFieldNorm_sub_le U w (fun _ => (hw.1 _).le) Z (H d)
      _ ≤ s + P.B * retainedLinearisingLayerNorm ΩD w d := add_le_add (le_refl s) hHd
      _ ≤ s + P.B * (6 * P.κ' * V[A'] * z) :=
        add_le_add (le_refl s) (mul_le_mul_of_nonneg_left hdz P.B_nonneg)
      _ = s + (6 * P.κ' * P.B * V[A']) * z := by ring
      _ ≤ s + 3 * z := add_le_add (le_refl s) (mul_le_mul_of_nonneg_right hκB hz)
      _ ≤ s + 3 * s := add_le_add (le_refl s) (mul_le_mul_of_nonneg_left hzs (by norm_num))
      _ = 4 * s := by ring
  · have hsplit (A Z : Forms) : P.C' A Z = C₃s A Z + (2 : ℂ) • C₂s A Z := by
      change _ = (P.C' A Z - (2 : ℂ) • C₂s A Z) + (2 : ℂ) • C₂s A Z
      rw [sub_add_cancel]
    have hc := (P.dfix3_weighted C₂s C₃s hsplit W v (by positivity : 0 ≤ q) ha hdc_bound hq₂ hq₃
      hvH hvSub hv₀ hW₀ hwAdd hwNeg (X Z)).2
    have hAn := (retainedLinearisingFixedPoint_spec ΩD H hB hθ hθδ hc₄ hC₂ hC₃ hH hR A' hA').2.2.1
    change retainedLinearisingLayerNorm ΩD w (fderiv ℂ (fun A => D A - retainedConstraintQuadratic ΩD U A A) A' Z) ≤ _
    rw [fderiv_fun_sub hAn.differentiableAt (hDiag A'), sub_apply, layerQuadratic_diagonal_fderiv ΩD U h₀]
    change retainedLinearisingLayerNorm ΩD w (d - (2 : ℂ) • retainedConstraintQuadratic ΩD U A' Z) ≤ _
    have hQ' : Y.symm ((2 : ℂ) • C₂s A₀ (X Z)) = (2 : ℂ) • retainedConstraintQuadratic ΩD U A' Z := by
      simpa only [A₀, X.symm_apply_apply] using hq₀ A₀ (X Z)
    rw [hd, ← hQ', ← map_sub]
    simpa only [W, v, X.symm_apply_apply, hs₀, q] using hc

end

end CoreLean.WalkLocal
