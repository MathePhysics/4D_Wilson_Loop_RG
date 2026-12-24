module

public import CoreLean.RetainedLandauGaugeCorrectionAssembly
public import CoreLean.RetainedGaugeAdmissibilityRemainder

@[expose] public section

/-! The actual residual vanishes at a field in the Landau constraint. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete SFBounds WalkLocal Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars[" S "]" => Form0 N (SequenceAverages.N0 S)

/-- At zero gauge parameter both of the actual nonlinear remainders
vanish, leaving the weighted scalar response to the Landau residual. -/
theorem correctionFixedPointMap_at_zero (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg[S]) (A : Forms[S]) {K : ℝ}
    (hK : K ≤ (2 : ℝ)⁻¹ ^ 14) (hA : ∀ i x, vectorBlockSpacing S x * ‖A i x‖ ≤ K) :
    correctionFixedPointMap S hG ΩD U A (admissibilityRemainder S U A) 0 =
      -correctionGreen S hG ΩD U (Ds1 (aC S) U A) := by
  have hF := correctedField_zero S U A hK hA
  have hLap : Lap (aC S) U (0 : Scalars[S]) = 0 := map_zero (Ds1L (aC S) U ∘ₗ D0L (aC S) U)
  have hArem : admissibilityRemainder S U A 0 = 0 := by
    unfold admissibilityRemainder
    rw [map_zero, sub_zero]
    funext y
    simp only [admissibilityLog, admissibilityProduct, hF, Pi.zero_apply, smul_zero,
      expU_zero, mul_one, inv_mul_cancel, Units.val_one, LogM_one]
  have hDrem : divergenceRemainder S U A 0 = 0 := by
    unfold divergenceRemainder
    rw [hF, hLap, sub_self, sub_zero]
  unfold correctionFixedPointMap
  simp only [hArem, hDrem, map_zero, hLap, neg_zero, zero_sub, add_zero, sub_zero]


/-- The correction chart is continuous at the zero parameter on every
field in the small weighted chart. -/
theorem correctedField_continuous_at_zero (S : SeqDom) (U : Cfg[S]) (A : Forms[S]) {K : ℝ}
    (hK : K ≤ (2 : ℝ)⁻¹ ^ 14) (hA : ∀ i x, vectorBlockSpacing S x * ‖A i x‖ ≤ K) :
    ContinuousAt (fun q : Forms[S] × Scalars[S] => correctedField S U q.1 q.2) (A, 0) := by
  let E := Forms[S] × Scalars[S]
  have hAnalytic : AnalyticAt ℂ (fun q : E => correctedField S U q.1 q.2) (A, 0) := by
    refine analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun x => ?_
    let l : E →ₗ[ℂ] Mat := (LinearMap.proj x).comp (LinearMap.snd ℂ Forms[S] Scalars[S])
    let a : E →ₗ[ℂ] Mat := aC S • (LinearMap.proj x).comp
      ((LinearMap.proj i).comp (LinearMap.fst ℂ Forms[S] Scalars[S]))
    let d : E →ₗ[ℂ] Mat := aC S • (LinearMap.proj x).comp
      ((LinearMap.proj i).comp ((D0L (aC S) U).comp (LinearMap.snd ℂ Forms[S] Scalars[S])))
    have hl : AnalyticAt ℂ l (A, 0) := l.toContinuousLinearMap.analyticAt _
    have ha : AnalyticAt ℂ a (A, 0) := a.toContinuousLinearMap.analyticAt _
    have hd : AnalyticAt ℂ d (A, 0) := d.toContinuousLinearMap.analyticAt _
    have hL : ‖l (A, 0)‖ ≤ 1 / 32 := by
      change ‖(0 : Scalars[S]) x‖ ≤ _
      simp
    have hD : ‖d (A, 0)‖ ≤ 1 / 32 := by
      change ‖aC S • D0L (aC S) U 0 i x‖ ≤ _
      simp
    have hA' : ‖a (A, 0)‖ ≤ 1 / 32 := by
      change ‖aC S • A i x‖ ≤ _
      simp only [norm_smul, aC, Complex.norm_real, Real.norm_of_nonneg (a0_pos S).le]
      exact ((mul_le_mul_of_nonneg_right (a0_le_correctionSpacing S x) (norm_nonneg _)).trans
        ((hA i x).trans hK)).trans (by norm_num)
    exact (correctionLog_analytic_at hl ha hd hL hA' hD).const_smul (c := (aC S)⁻¹)
  exact hAnalytic.continuousAt

/-- A vanishing Landau residual forces the selected corrections to
converge to the original Landau field. -/
theorem correctedField_tendsto_of_residual {E : Type*} {f : Filter E} (S : SeqDom)
    {G : GaugeGroup N} (hG : G.LieInput) (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg[S])
    (A₀ : Forms[S]) (A : E → Forms[S]) (lam : E → Scalars[S]) {K : ℝ}
    (hK : K ≤ (2 : ℝ)⁻¹ ^ 14) (hA₀ : ∀ i x, vectorBlockSpacing S x * ‖A₀ i x‖ ≤ K)
    (hGauge : InLandauGauge S hG ΩD U A₀)
    (hA : Tendsto A f (𝓝 A₀))
    (hResidual : ∀ᶠ x in f, ‖correctionDiamondMap S U (lam x)‖ ≤
      2 * ‖correctionDiamondMap S U (correctionGreen S hG ΩD U (Ds1 (aC S) U (A x)))‖) :
    Tendsto (fun x => correctedField S U (A x) (lam x)) f (𝓝 A₀) := by
  let R := correctionDiamondMap S U ∘ₗ correctionGreen S hG ΩD U ∘ₗ Ds1L (aC S) U
  have hR₀ : R A₀ = 0 := by
    change correctionDiamondMap S U (Gp S hG (fun _ => True) (fun W : Matˣ => LogM (W : Mat)) U
      1 (S.ef ⁻¹' ΩD) (RsD S hG (fun _ => True) (fun W : Matˣ => LogM (W : Mat)) U
      1 (S.ef ⁻¹' ΩD) (Ds1 (aC S) U A₀))) = 0
    rw [hGauge, map_zero, map_zero]
  have hR : Tendsto (fun x => R (A x)) f (𝓝 0) := by
    rw [← hR₀]
    exact (R.toContinuousLinearMap.continuous.tendsto A₀).comp hA
  have hSmall : Tendsto (fun x => 2 * ‖R (A x)‖) f (𝓝 0) := by
    simpa only [norm_zero, mul_zero] using hR.norm.const_mul (2 : ℝ)
  have hLam : Tendsto lam f (𝓝 0) := by
    refine squeeze_zero_norm' (hResidual.mono fun x hx => ?_) hSmall
    have h : ‖lam x‖ ≤ ‖correctionDiamondMap S U (lam x)‖ := le_max_left _ _
    exact h.trans hx
  have hBoth : Tendsto (fun x => (A x, lam x)) f (𝓝 (A₀, 0)) := hA.prodMk_nhds hLam
  have h := (correctedField_continuous_at_zero S U A₀ hK hA₀).tendsto.comp hBoth
  exact (correctedField_zero S U A₀ hK hA₀) ▸ h

end

end CoreLean.RetainedGauge