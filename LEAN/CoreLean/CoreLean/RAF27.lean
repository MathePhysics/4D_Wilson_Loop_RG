module

public import CoreLean.WalkEnds0
public import CoreLean.RAF23
public import CoreLean.RAF26

@[expose] public section

/-! # `prop:action-fluctuation`, RAF27: the linear part vanishes at a minimum

At the chart `d` of a critical `U`, let `𝔟(B) = ΛB − R(B)` be the constraint fields of a family of data, `Λ` linear and
`‖R(B)‖ ≤ C‖B‖²` near `0`. If along the real line `t ↦ tv` the fields `𝔟(tv)` are real and small and
`Re A(U) ≤ Re A(e^{ia₀𝓗(𝔟(tv))}U)`, both actions being real, then `⟨H₁Λv, J⟩ = 0`. By `action_fluctuation_at` the
difference of the actions is `g(𝔟(tv))`, `g(b) = ⟨H₁b, J⟩ + ½⟨H₁b, ΓH₁b⟩ + 𝖶(b)`, whose derivative at `0` is
`b ↦ ⟨H₁b, J⟩`, the quadratic term and `𝖶` having derivative `0` (`quad_hasFDerivAt_zero`, RAF21); the derivative
of `B ↦ 𝔟(B)` at `0` is `Λ` (`hasFDerivAt_zero_of_sq`), and `deriv_zero_of_real_min` applies.
* `linPart`, `GammaOp`, `Wfun`, `quadPart`, `gfun`, `lift_current_zero_of_min`. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
  BlockFormDirichlet RetainedGauge RetainedVariational SFBounds ConcretePairing CompressedInverse
open Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
variable {Ω : Set (Tor (ellT S.L S.mT))}
local notation "Rows" => (retainedLayerBonds S Ω → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "logM" => (fun W : Matˣ => LogM (W : Mat))

/-- The linear part `b ↦ ⟨H₁b, J⟩`. -/
def linPart (hG : G.LieInput) (U : Cfg) : Rows →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap ((pairForm1 (aC S)).flip (current (aC S) hG U) ∘ₗ retainedCriticalLiftOne hG U)

theorem linPart_apply (hG : G.LieInput) (U : Cfg) (b : Rows) :
    linPart hG U b = pairForm1 (aC S) (retainedCriticalLiftOne hG U b) (current (aC S) hG U) := rfl

/-- `Γ = Δ(U) − Δ'_π − Δ^{(2)}_π`. -/
def GammaOp (hG : G.LieInput) (Ω : Set (Tor (ellT S.L S.mT))) (U : Cfg) : Module.End ℂ Forms :=
  hessLin (aC S) hG (aC_ne S) U - dirichletDeltaPi S hG (retainedFunctionalData Ω U (current (aC S) hG U)) -
    dirichletDelta2pi hG Ω U (current (aC S) hG U)

/-- `𝖶(b) = ½⟨𝒜₁, Γ𝒜₁⟩ + 𝖵_π(𝒜₁ + H₁b)`. -/
def Wfun (hG : G.LieInput) {U : Cfg} {α₀ a₄ B_H C₆ : ℝ} (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆ Ω)
    (b : Rows) : ℂ :=
  (1 / 2 : ℂ) * pairForm1 (aC S) (d.F₁ (retainedLieProjection hG (retainedCriticalLiftOne hG U b)))
      (GammaOp hG Ω U (d.F₁ (retainedLieProjection hG (retainedCriticalLiftOne hG U b)))) +
    retainedPotentialPi hG Ω U (current (aC S) hG U) d.D
      (d.F₁ (retainedLieProjection hG (retainedCriticalLiftOne hG U b)) + retainedCriticalLiftOne hG U b)

/-- The quadratic part `b ↦ ½⟨H₁b, ΓH₁b⟩`. -/
def quadPart (hG : G.LieInput) (U : Cfg) (b : Rows) : ℂ :=
  (1 / 2 : ℂ) * pairForm1 (aC S) (retainedCriticalLiftOne hG U b) (GammaOp hG Ω U (retainedCriticalLiftOne hG U b))

/-- `g(b) = ⟨H₁b, J⟩ + ½⟨H₁b, ΓH₁b⟩ + 𝖶(b)`. -/
def gfun (hG : G.LieInput) {U : Cfg} {α₀ a₄ B_H C₆ : ℝ} (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆ Ω)
    (b : Rows) : ℂ :=
  linPart hG U b + quadPart hG U b + Wfun hG d b

/-- **`⟨H₁Λv, J⟩ = 0` at a minimum along `t ↦ Λ(tv) − R(tv)`.** -/
theorem lift_current_zero_of_min (hG : G.LieInput) {U : Cfg} {α₀ a₄ B_H C₆ a₅ B₅ : ℝ}
    (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆ Ω)
    (hConf : RetainedPlaquetteCriticalSupportedConclusion hG Ω U d.D d.F₀ d.F₁ (α₀) a₅ B₅)
    (hCrit : SupportedCriticalField S hG (S.ef ⁻¹' Ω) (restrictSupport S (S.ef ⁻¹' Ω) U))
    (hFunc : RetainedFunctionalAtBackground hG Ω U (current (aC S) hG U)
      (retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B) d.D)
    (hPot : RetainedPotentialProperties hG (retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B)
      (fun A : Lie[hG] => retainedPotentialPi hG Ω U (current (aC S) hG U) d.D A.val))
    (hCurrent : RetainedLandauCurrentClauses hG Ω U (current (aC S) hG U))
    (hUnits : RetainedPropagatorInvertible hG Ω U)
    (hFine : IsUnit (ckern (piF1 hG (S.ef ⁻¹' Ω)) (dirichletG1Operator hG Ω U (current (aC S) hG U))))
    (hLayer : IsUnit (kerLin (ι := retainedLayerBonds S Ω) (V := lieCE hG)
      (retainedLayerGreenKernel hG U (dirichletG1 hG Ω U (current (aC S) hG U)) (ΩD := Ω))))
    (hWide : WideDom S (S.ef ⁻¹' Ω)) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hCQ : retainedFluctuationQ hG Ω U ∘ₗ retainedFluctuationCovariance hG Ω U (current (aC S) hG U) = 0)
    (hQc : ∀ A : Forms, piF1 hG (S.ef ⁻¹' Ω) A = A → ∀ c : retainedLayerBonds S Ω,
      Qseq S (fun _ => True) logM U A c.val ∈ G.lieC)
    (hΔ₂ : ∀ A C : Forms, pairForm1 (aC S) (dirichletDelta2 hG Ω U (current (aC S) hG U) A) C =
      pairForm1 (aC S) A (dirichletDelta2 hG Ω U (current (aC S) hG U) C))
    (hFA : RetainedFixedOneAnalytic d) (ha₄ : 0 < a₄)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (Λ : E →L[ℂ] Rows) (Rm : E → Rows) {C : ℝ}
    (hR : ∀ᶠ B in 𝓝 (0 : E), ‖Rm B‖ ≤ C * ‖B‖ ^ 2) (v : E)
    (hmin : ∀ᶠ t : ℝ in 𝓝 0,
      (∀ c, (Λ ((t : ℂ) • v) - Rm ((t : ℂ) • v)) c ∈ G.lie) ∧
      retainedLinearisingLayerNorm Ω (fun _ => 1) (Λ ((t : ℂ) • v) - Rm ((t : ℂ) • v)) ≤ a₅ ∧
      B_H * retainedLinearisingLayerNorm Ω (fun _ => 1) (Λ ((t : ℂ) • v) - Rm ((t : ℂ) • v)) ≤ a₄ ∧
      (action U).re ≤ (action (AverageHolo.moveC U (aC S •
        retainedCriticalSolution d (Λ ((t : ℂ) • v) - Rm ((t : ℂ) • v))))).re ∧
      (action (AverageHolo.moveC U (aC S •
        retainedCriticalSolution d (Λ ((t : ℂ) • v) - Rm ((t : ℂ) • v))))).im = 0 ∧
      (action U).im = 0) :
    pairForm1 (aC S) (retainedCriticalLiftOne hG U (Λ v)) (current (aC S) hG U) = 0 := by
  -- `𝖶` has derivative `0` at `0`
  have hn0 : (0 : Lie[hG]) ∈ {A : Lie[hG] | landauValueNorm (fun _ => 1) (-1) (A : Forms) <
      retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B} := by
    have hn : landauFieldNorm U (fun _ => 1) ((0 : Lie[hG]) : Forms) = 0 := by
      rw [← retainedDivergenceFixedFieldEquiv_norm hG U, ContinuousLinearEquiv.map_zero, norm_zero]
    have h0 : landauValueNorm (fun _ => 1) (-1) ((0 : Lie[hG]) : Forms) ≤
        landauFieldNorm U (fun _ => 1) ((0 : Lie[hG]) : Forms) := le_max_left _ _
    rw [hn] at h0
    have h2 : (0 : ℝ) < retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B := by
      have := d.argument_small
      linarith
    exact lt_of_le_of_lt h0 h2
  have hWo := fluctuation_potential_order hG d ha₄ hFA (hConf.2.2 hCrit).1 hPot hn0
    (CoreLean.RetainedUnit.pairCLM S) (LinearMap.toContinuousLinearMap (GammaOp hG Ω U))
  have hWeq : (fun b : Rows =>
      (1 / 2 : ℂ) * CoreLean.RetainedUnit.pairCLM S (d.F₁ (liftProj hG U b))
        ((LinearMap.toContinuousLinearMap (GammaOp hG Ω U)) (d.F₁ (liftProj hG U b))) +
      retainedPotentialPi hG Ω U (current (aC S) hG U) d.D
        (d.F₁ (liftProj hG U b) + retainedCriticalLiftOne hG U b)) = Wfun hG d := by
    funext b
    simp only [CoreLean.RetainedUnit.pairCLM_apply, LinearMap.coe_toContinuousLinearMap',
      CoreLean.RetainedUnit.liftProj_apply, Wfun]
  rw [hWeq] at hWo
  have hWd : HasFDerivAt (Wfun hG d) (0 : Rows →L[ℂ] ℂ) 0 := by
    have h := hWo.1.differentiableAt.hasFDerivAt
    rw [hWo.2.2.1] at h
    exact h
  -- `g` has derivative `⟨H₁·, J⟩` at `0`
  have hQd : HasFDerivAt (quadPart hG U) (0 : Rows →L[ℂ] ℂ) 0 := by
    have h := quad_hasFDerivAt_zero (E := Rows) (CoreLean.RetainedUnit.pairCLM S) (LinearMap.toContinuousLinearMap (GammaOp hG Ω U))
      (LinearMap.toContinuousLinearMap (retainedCriticalLiftOne hG U))
    have e : (fun b : Rows => (1 / 2 : ℂ) * CoreLean.RetainedUnit.pairCLM S
        (LinearMap.toContinuousLinearMap (retainedCriticalLiftOne hG U) b)
        ((LinearMap.toContinuousLinearMap (GammaOp hG Ω U))
          (LinearMap.toContinuousLinearMap (retainedCriticalLiftOne hG U) b))) = quadPart hG U := by
      funext b
      simp only [CoreLean.RetainedUnit.pairCLM_apply, LinearMap.coe_toContinuousLinearMap', quadPart]
    rw [e] at h
    exact h
  have hgd : HasFDerivAt (gfun hG d) (linPart hG U) 0 := by
    have h := ((linPart hG U).hasFDerivAt.add hQd).add hWd
    rw [add_zero, add_zero] at h
    exact h
  -- the constraint fields
  have hR0 : Rm 0 = 0 := by
    have h := hR.self_of_nhds
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h
    exact norm_le_zero_iff.1 h
  have hPd : HasFDerivAt (fun B => Λ B - Rm B) Λ 0 := by
    have h := Λ.hasFDerivAt.sub (hasFDerivAt_zero_of_sq hR)
    rw [sub_zero] at h
    exact h
  have hP0 : Λ 0 - Rm 0 = 0 := by rw [map_zero, hR0, sub_zero]
  have hΨ : HasFDerivAt (fun B => gfun hG d (Λ B - Rm B)) ((linPart hG U).comp Λ) 0 := by
    have hg' : HasFDerivAt (gfun hG d) (linPart hG U) (Λ 0 - Rm 0) := by rw [hP0]; exact hgd
    exact hg'.comp (0 : E) hPd
  have hg0 : gfun hG d 0 = 0 := by
    have h1 : linPart hG U (0 : Rows) = 0 := map_zero (linPart hG U)
    have h2 : quadPart hG U (0 : Rows) = 0 := by
      simp only [quadPart, map_zero, LinearMap.zero_apply, mul_zero]
    rw [gfun, h1, h2, hWo.2.1, add_zero, add_zero]
  have hΨ0 : gfun hG d (Λ 0 - Rm 0) = 0 := by rw [hP0, hg0]
  have hmin' : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ (gfun hG d (Λ ((t : ℂ) • v) - Rm ((t : ℂ) • v))).re ∧
      (gfun hG d (Λ ((t : ℂ) • v) - Rm ((t : ℂ) • v))).im = 0 := by
    filter_upwards [hmin] with t ⟨hl, h5, h4, hre, him, hUim⟩
    have hA := action_fluctuation_at hG d hConf hCrit hFunc hCurrent hUnits hFine hLayer hWide hRM hCQ hQc hΔ₂
      (Λ ((t : ℂ) • v) - Rm ((t : ℂ) • v)) hl h5 h4
    have he : gfun hG d (Λ ((t : ℂ) • v) - Rm ((t : ℂ) • v)) =
        action (AverageHolo.moveC U (aC S • retainedCriticalSolution d (Λ ((t : ℂ) • v) - Rm ((t : ℂ) • v)))) -
          action U := by
      rw [hA, gfun, linPart_apply, quadPart, Wfun, GammaOp]
      ring
    rw [he, Complex.sub_re, Complex.sub_im, him, hUim, sub_zero]
    exact ⟨by linarith, rfl⟩
  have h := deriv_zero_of_real_min hΨ hΨ0 v hmin'
  rw [ContinuousLinearMap.comp_apply, linPart_apply] at h
  exact h

end

end CoreLean.WalkLocal
