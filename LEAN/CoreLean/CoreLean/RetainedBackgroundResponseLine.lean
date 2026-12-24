module

public import CoreLean.RetainedBackgroundFluctuationIdentity
public import CoreLean.RetainedBackgroundTripleSolution

@[expose] public section

/-! The response on an actual complex line of prescribed data. -/
namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge
  WalkLocal PairConcrete SFBounds Filter Topology BlockFormDirichlet
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Rows" => (LBond S → Mat)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Ω" => (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "Layer" => retainedLayerBonds S Ω

/-- The derivative of the constraint along a Lie-valued line is
itself Lie-valued. -/
theorem retained_background_constraint_direction_lie (hG : G.LieInput)
    (V₀ : LBond S → Matˣ) (B ΔB : Rows) (hAn : AnalyticAt ℂ (retainedBackgroundConstraint V₀) B)
    (hNear : ∀ᶠ t : ℂ in 𝓝 (0 : ℂ), ∀ c, retainedBackgroundConstraint V₀ (B + t • ΔB) c ∈ G.lieC) :
    ∀ c, fderiv ℂ (retainedBackgroundConstraint V₀) B ΔB c ∈ G.lieC := by
  let F := retainedBackgroundConstraint V₀
  let Γ (t : ℂ) := F (B + t • ΔB)
  let Q : Rows →L[ℂ] Rows := LinearMap.toContinuousLinearMap (piFun hG (LBond S))
  have hLine : HasDerivAt (fun t : ℂ => B + t • ΔB) ΔB 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℂ)).smul_const ΔB).const_add B
  have hΓ : HasDerivAt Γ (fderiv ℂ F B ΔB) 0 := hAn.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine (by simp)
  have hEq : (fun t => Q (Γ t)) =ᶠ[𝓝 0] Γ := hNear.mono fun t ht => funext fun c => RelativeAverage.piProj_self hG (ht c)
  have hQ := (Q.hasFDerivAt.comp_hasDerivAt 0 hΓ).congr_of_eventuallyEq hEq.symm
  have h := hQ.deriv.symm.trans hΓ.deriv
  intro c
  have hc : piProj hG (fderiv ℂ F B ΔB c) = fderiv ℂ F B ΔB c := congrFun h c
  change fderiv ℂ F B ΔB c ∈ G.lieC
  exact hc ▸ proj_mem hG _

/-- The weighted estimate transfers along the complex Lie line,
using the actual constraint and the chosen triple reconstruction. -/
theorem retained_background_response_on_line (U : Cfg) (V₀ : LBond S → Matˣ)
    (φ : Rows → Forms) (Ψ : (Layer → Mat) → Forms) {r Ccf δ β C₇ : ℝ}
    (hr : 0 < r) (hCcf : 0 ≤ Ccf) (hδ : 0 ≤ δ) (hC₇ : 0 ≤ C₇)
    (hRM : 27 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hChart : RetainedBackgroundConstraintAt V₀ r Ccf)
    (B ΔB : Rows) (hB : ‖B‖ ≤ r / 2) (c' : LBond S) (hΔB : ∀ b ≠ c', ΔB b = 0)
    (hφ : AnalyticAt ℂ φ B)
    (hMatch : ∀ᶠ t : ℂ in 𝓝 (0 : ℂ),
      φ (B + t • ΔB) = Ψ (retainedBackgroundRestrict (retainedBackgroundConstraint V₀ (B + t • ΔB))))
    (hΨ : AnalyticAt ℂ Ψ (retainedBackgroundRestrict (retainedBackgroundConstraint V₀ B)))
    (hLie : ∀ c, fderiv ℂ (retainedBackgroundConstraint V₀) B ΔB c ∈ G.lieC)
    (hResp : ∀ w : Bp S → ℝ, landauWeightOfRate δ w → ∀ ν : Layer → Mat,
      (∀ c, ν c ∈ G.lieC) →
      retainedTripleResponseNorm U w β (fderiv ℂ Ψ
        (retainedBackgroundRestrict (retainedBackgroundConstraint V₀ B)) ν) ≤
        C₇ * retainedLinearisingLayerNorm Ω w ν) :
    retainedTripleResponseNorm U (retainedBackgroundDerivativeWeight δ c') β (fderiv ℂ φ B ΔB) ≤
      C₇ * (2 * Ccf * Real.exp (δ * (24 * (S.L : ℝ) + 2))) * ‖ΔB‖ := by
  let F := retainedBackgroundConstraint V₀
  let p (t : ℂ) := B + t • ΔB
  have hLine : HasDerivAt p ΔB 0 := by
    simpa only [p, id_eq, one_smul] using ((hasDerivAt_id (0 : ℂ)).smul_const ΔB).const_add B
  have h₀ : B = p 0 := by simp [p]
  have hAn : AnalyticAt ℂ F B := (hChart.2.1 B (hB.trans (half_le_self hr.le))).2.1
  have hFD := hAn.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine h₀
  have hRD := retainedBackgroundRestrict.hasFDerivAt.comp_hasDerivAt 0 hFD
  have hΨD := hΨ.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hRD (congrArg
    (fun W => retainedBackgroundRestrict (F W)) h₀)
  have hφD := hφ.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine h₀
  have hEq := hφD.deriv.symm.trans (hΨD.congr_of_eventuallyEq hMatch).deriv
  let w := retainedBackgroundDerivativeWeight δ c'
  have hw := retained_background_derivative_weight δ hδ c'
  have hδb := retained_background_weighted_constraint_derivative V₀ hr hCcf hδ hRM hChart B ΔB hB c' hΔB
  rw [hEq]
  exact (hResp w hw _ (fun c => hLie c.val)).trans
    ((mul_le_mul_of_nonneg_left hδb hC₇).trans_eq (by ring))

end

end CoreLean.RetainedVariational
