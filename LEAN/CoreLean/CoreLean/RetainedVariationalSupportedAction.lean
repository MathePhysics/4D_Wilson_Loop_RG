module

public import CoreLean.RetainedVariationalSupportedGeometry

@[expose] public section

/-! The action of the supported chart and its derivative. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths
  RetainedGauge AverageHolo ConcretePairing PairConcrete Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] (S : SeqDom)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Form" => Form1 N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

private theorem supportAction_restrict_sum (W : Set Fine) (U : Cfg) :
    supportAction S W (restrictSupport S W U) =
      ∑ x : Fine, ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν ∧ PlaqIn W μ ν x then (actionTerm U μ ν x).re else 0 := by
  unfold supportAction
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  by_cases h : μ < ν ∧ PlaqIn W μ ν x
  · have he := support_plaq_local S (supportedConfigValue S W (restrictSupport S W U)) U μ ν x
      (fun b hb => support_config_value_on S W U b.1 b.2 ((supportPlaquetteLinks_inside S W μ ν x).mpr h.2 hb))
    simp only [ite_eq_left h, actionTerm, he]
  · simp only [ite_eq_right h]

/-- Gauge covariance preserves each plaquette term in the supported action. -/
theorem supportAction_gauge (W : Set Fine) (U : Cfg) (u : Fine → GLN) :
    supportAction S W (restrictSupport S W (U.gauge u)) = supportAction S W (restrictSupport S W U) := by
  rw [supportAction_restrict_sum, supportAction_restrict_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  simp only [actionTerm, plaq_gauge, reW_conj, ntr, trace_conj]

/-- The ambient real action and the action on the support have the same
offset for fields that agree on the inactive fine bonds. -/
theorem supportAction_offset_of_eq_off_active {W : Set Fine} (hW : SupportCollar S W) (U V : Cfg)
    (he : ∀ μ x, (μ,x) ∉ supportInteriorBonds S → V μ x = U μ x) :
    (action V).re - supportAction S W (restrictSupport S W V) =
      (action U).re - supportAction S W (restrictSupport S W U) := by
  rw [supportAction_restrict_sum, supportAction_restrict_sum]
  simp only [action, Complex.re_sum, apply_ite Complex.re, Complex.zero_re, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  by_cases h : PlaqIn W μ ν x
  · simp only [h, and_true, sub_self]
  · have hp := support_plaq_local S V U μ ν x fun b hb =>
      he b.1 b.2 (supportPlaquetteLinks_off_active S hW μ ν x h b hb)
    simp only [h, and_false, ite_false, sub_zero, actionTerm, hp]

private theorem supportAction_move_offset {W : Set Fine} (hW : SupportCollar S W) (U : Cfg)
    (B : Form) (hB : VanishesOnScaleZero S B) :
    (action (moveC U (aC S • B))).re - supportAction S W (restrictSupport S W (moveC U (aC S • B))) =
      (action U).re - supportAction S W (restrictSupport S W U) := by
  apply supportAction_offset_of_eq_off_active S hW
  intro μ x hx
  have he := support_scale_zero_off_active S hB μ x hx
  simp only [moveC,Pi.smul_apply,he,smul_zero,expU_zero,one_mul]

/-- The actual restricted action has the masked-current derivative along
any differentiable form curve trivial on the scale-zero rows. -/
theorem supportAction_chart_curve {G : GaugeGroup N} (hG : G.LieInput) {W : Set Fine}
    (hW : SupportCollar S W) (U : SupportedConfig S W N)
    (hU : ∀ μ x, supportedConfigValue S W U μ x ∈ G.complexified)
    (A : Form) (hA : ∀ μ x, A μ x ∈ G.lieC) (hA₀ : VanishesOnScaleZero S A)
    (γ : ℝ → Form) (hγ₀ : γ 0 = 0) (hγ : HasDerivAt γ A 0)
    (hγW : ∀ᶠ t : ℝ in 𝓝 0, VanishesOnScaleZero S (γ t)) :
    HasDerivAt (fun t : ℝ => supportAction S W
      (restrictSupport S W (constraintChartMove S (supportedConfigValue S W U) (γ t))))
      (pairForm1 (aC S) A (supportCurrent S hG W (supportedConfigValue S W U))).re 0 := by
  let U₀ := supportedConfigValue S W U
  have hDeriv := constraintChartMove_action_curve S hG U₀ hU A hA γ hγ₀ hγ
  have hRe : HasDerivAt (fun t => (action (constraintChartMove S U₀ (γ t))).re)
      (pairForm1 (aC S) A (current (aC S) hG U₀)).re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hDeriv
  have hPair := support_active_pairing S hG W hW U₀ A (support_scale_zero_off_active S hA₀)
  rw [show restrictSupport S W U₀ = U from support_config_restrict S W U] at hPair
  rw [hPair]
  refine (hRe.sub_const ((action U₀).re - supportAction S W (restrictSupport S W U₀))).congr_of_eventuallyEq ?_
  filter_upwards [hγW] with t ht
  have hOffset := supportAction_move_offset S hW U₀ (γ t) ht
  rw [← constraintChartMove_action] at hOffset
  have hGauge : supportAction S W (restrictSupport S W (constraintChartMove S U₀ (γ t))) =
      supportAction S W (restrictSupport S W (moveC U₀ (aC S • γ t))) :=
    supportAction_gauge S W _ _
  change supportAction S W (restrictSupport S W (constraintChartMove S U₀ (γ t))) = _
  rw [hGauge]
  linarith only [hOffset]

end

end CoreLean.RetainedVariational
