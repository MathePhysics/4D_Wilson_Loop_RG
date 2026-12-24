module

public import CoreLean.RetainedSupportedInnerBackground
public import CoreLean.RetainedSupportedBackgroundFixedChart

@[expose] public section

/-! Principal layer data and the supported weighted triple response. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators
  BlockFormDirichlet PairConcrete RetainedGauge WalkLocal Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows" => (LBond S → Mat)
local notation "Dir[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Sel[" ΩD "]" => (retainedTripleSetRows ΩD → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG

/-- A common row ball works for both physical fixed points and both
linearising maps. -/
theorem retained_supported_triple_common_row_radius {B γ C a₄ a r₁ r₂ : ℝ}
    (ha₄ : 0 < a₄) (ha : 0 < a) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    ∃ η : ℝ, 0 < η ∧ B*η ≤ min a₄ a ∧ C*(γ*(B*η)+(B*η)^2) ≤ a₄ ∧
      C*(γ*(B*η)+(B*η)^2)+B*η < min r₁ r₂ := by
  let F (t : ℝ) := C*(γ*(B*t)+(B*t)^2)
  have hF : Continuous F :=
    continuous_const.mul ((continuous_const.mul (continuous_const.mul continuous_id)).add
      ((continuous_const.mul continuous_id).pow 2))
  have hLt₁ : ∀ᶠ t in 𝓝 (0 : ℝ), B*t < min a₄ a :=
    (continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const
      (by change B*0 < min a₄ a; simpa only [mul_zero] using lt_min ha₄ ha)
  have hF₀ : F 0 = 0 := by simp [F]
  have hLt₂ : ∀ᶠ t in 𝓝 (0 : ℝ), F t < a₄ :=
    hF.continuousAt.eventually_lt continuousAt_const (by rw [hF₀]; exact ha₄)
  have hLt₃ : ∀ᶠ t in 𝓝 (0 : ℝ), F t+B*t < min r₁ r₂ :=
    (hF.add (continuous_const.mul continuous_id)).continuousAt.eventually_lt continuousAt_const
      (by change F 0+B*0 < min r₁ r₂; simpa only [hF₀,mul_zero,add_zero] using lt_min hr₁ hr₂)
  have h : {t : ℝ | B*t < min a₄ a ∧ F t < a₄ ∧ F t+B*t < min r₁ r₂} ∈ 𝓝 (0 : ℝ) :=
    (hLt₁.and (hLt₂.and hLt₃))
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.1 h
  have hMem : ε/2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have he := hBall hMem
  exact ⟨ε/2,half_pos hε,he.1.le,he.2.1.le,he.2.2⟩

/-- The analytic branch of point 24 and the first-order bounds of point 26
apply to the actual principal-data solution on a common ball. -/
theorem retained_supported_inner_principal_response (hG : G.LieInput) (ΩD : Set Torus)
    (hΩ : S.IsWide ΩD) (hRM₂ : 2*S.L ≤ S.R*S.L^S.mM)
    (U : Cfg) (V₀ : LBond S → Matˣ) (D : Forms → Dir[ΩD]) (F₀ : Lie[hG] → Forms)
    {β B B' θ₀ θ γ c₄ κ κ' c₄' κ₁ κ₁' a₄ a C₇ r Ccf δ η : ℝ}
    (hB : 0 ≤ B) (hBB' : B ≤ B') (hθ : 0 ≤ θ) (hγ : 0 ≤ γ)
    (ha : 0 < a) (hC₇ : 0 ≤ C₇) (hη : 0 ≤ η)
    (hr : 0 < r) (hCcf : 0 ≤ Ccf) (hδ : 0 ≤ δ) (hδθ : δ ≤ θ/2)
    (hRM : 27*(S.L : ℝ) ≤ ((S.R*S.L^S.mM : ℕ) : ℝ))
    (hChart : RetainedBackgroundConstraintAt V₀ r Ccf)
    (hData : ∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lieC) → ∀ c, retainedBackgroundConstraint V₀ B c ∈ G.lieC)
    (d : RetainedSupportedBackgroundFixedChart hG ΩD U B θ₀ c₄ κ κ' a₄ D F₀)
    (hOps : RetainedTripleSetOperatorBounds hG ΩD U
      (retainedSupportedTripleOperators hG ΩD U (current (aC S) hG U)) β B' θ)
    (hTriple : RetainedSupportedTripleAt hG ΩD U β B' θ γ c₄' κ₁ κ₁' a C₇)
    (hJ : let J := current (aC S) hG U; retainedSecondProjectedGreen hG ΩD U J J = 0)
    (hR : Ccf*r ≤ η)
    (hBudget₀ : B'*η ≤ min a₄ a) (hBudget₁ : C₇*(γ*(B'*η)+(B'*η)^2) ≤ a₄)
    (hBudget₂ : C₇*(γ*(B'*η)+(B'*η)^2)+B'*η <
      min (retainedLinearisingRadius S.L c₄ κ κ' B) (retainedLinearisingRadius S.L c₄' κ₁ κ₁' B')) :
    let φ := retainedSupportedComparisonSolution hG ΩD U V₀ D F₀
    φ 0 = 0 ∧
    (∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lieC) → AnalyticAt ℂ φ B) ∧
    ∀ B : Rows, ‖B‖ ≤ r/2 → (∀ c, B c ∈ G.lieC) →
      retainedTripleResponseNorm U (fun _ => 1) β (φ B) ≤ (C₇*Ccf)*‖B‖ ∧
      ∀ c : LBond S, ∀ ΔB : Rows, (∀ d, ΔB d ∈ G.lieC) → (∀ d ≠ c, ΔB d = 0) →
        retainedTripleResponseNorm U (retainedBackgroundDerivativeWeight δ c) β (fderiv ℂ φ B ΔB) ≤
          C₇*(2*Ccf*Real.exp (δ*(24*(S.L : ℝ)+2)))*‖ΔB‖ := by
  intro φ
  obtain ⟨Ψ,hΨ₀,hΨ⟩ := retained_supported_triple_solution_chart hG ΩD hΩ hRM₂ U D F₀
    (hB.trans hBB') hθ hγ ha hC₇ hη hTriple hOps hJ (d.linearising_chart hG ΩD U) d.fixed
    hBudget₀ hBudget₁ hBudget₂
  let R := retainedSupportedSelectedRead (N := N) ΩD
  let C := retainedBackgroundConstraint V₀
  have hSelected (b : Rows) (hb : ‖b‖ < r) :
      retainedTripleSetLayerNorm ΩD (fun _ => 1) (R (C b)) ≤ η :=
    (retainedSupportedSelectedRead_norm ΩD (fun _ => 1) _ (mul_nonneg hCcf (norm_nonneg b))
      (retained_background_constraint_layer_norm V₀ hCcf hChart b hb.le)).trans
      ((mul_le_mul_of_nonneg_left hb.le hCcf).trans hR)
  have hAna (b : Rows) (hb : ‖b‖ < r) (hbl : ∀ c, b c ∈ G.lieC) : AnalyticAt ℂ φ b := by
    let R₀ : Rows →L[ℂ] Dir[ΩD] := LinearMap.toContinuousLinearMap (retainedLayerRestrictL ΩD)
    let ν := R₀ (C b)
    have hν : ∀ c, ν c ∈ G.lieC := fun c => hData b hb hbl c.val
    have hN : retainedLinearisingLayerNorm ΩD (fun _ => 1) ν ≤ η := by
      change retainedLinearisingLayerNorm ΩD (fun _ => 1) (retainedLayerRestrictL ΩD (C b)) ≤ η
      rw [← retainedSupportedSelectedRestrict_read]
      exact retainedSupportedSelectedRestrict_norm ΩD (fun _ => 1) (fun _ => zero_le_one) _ |>.trans (hSelected b hb)
    have hSmall := ((mul_le_mul_of_nonneg_left hN hB).trans
      (mul_le_mul_of_nonneg_right hBB' hη)).trans (hBudget₀.trans (min_le_left _ _))
    have hComp := (R₀.analyticAt _).comp_of_eq (hChart.2.1 b hb.le).2.1 rfl
    exact (d.analytic ν hν hSmall).comp_of_eq hComp rfl
  have hT (b : Rows) (hb : ‖b‖ < r) (hbl : ∀ c, b c ∈ G.lieC) :
      φ b = Ψ (R (C b)) ∧ AnalyticAt ℂ Ψ (R (C b)) ∧
      retainedTripleResponseNorm U (fun _ => 1) β (Ψ (R (C b))) ≤
        C₇*retainedTripleSetLayerNorm ΩD (fun _ => 1) (R (C b)) ∧
      ∀ w : Bp S → ℝ, landauWeightOfRate (θ/2) w → ∀ μ : Sel[ΩD], (∀ c, μ c ∈ G.lieC) →
        retainedTripleResponseNorm U w β (fderiv ℂ Ψ (R (C b)) μ) ≤ C₇*retainedTripleSetLayerNorm ΩD w μ := by
    obtain ⟨hEq,hAn,hVal,hD⟩ := hΨ (R (C b)) (fun c => hData b hb hbl c.val) (hSelected b hb)
    have he : retainedSupportedSelectedRestrict ΩD (R (C b)) = retainedLayerRestrictL ΩD (C b) :=
      retainedSupportedSelectedRestrict_read ΩD (C b)
    rw [he] at hEq
    exact ⟨hEq.symm,hAn,hVal,hD⟩
  obtain ⟨h0,hResponse⟩ := retained_supported_inner_first_order hG ΩD U V₀ D F₀ Ψ
    hr hCcf hC₇ hδ hδθ hRM hChart hΨ₀ hAna hData hT
  exact ⟨h0,hAna,hResponse⟩

end

end CoreLean.RetainedVariational
