module

public import CoreLean.RetainedBackgroundCurrentIdentity
public import CoreLean.CubicGradient
public import CoreLean.RetainedLandauGaugeApriori
public import CoreLean.SchwarzCauchy

@[expose] public section

/-! The current remainder differentiated on its actual physical stencil. -/
namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
  RetainedGauge WalkLocal PairConcrete SFBounds RelativeAverage LatticeKappa LatticePaths
  Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Fine" => Site (SequenceAverages.N0 S)

def secondDifference (U : Cfg) (μ : Fin 4) (x : Fine) : Forms →L[ℂ] Mat :=
  (show Forms →ₗ[ℂ] Mat from
    { toFun := fun A => Ds2 (aC S) U (D1 (aC S) U A) μ x
      map_add' := by
        intro A K
        rw [show D1 (aC S) U (A + K) = D1 (aC S) U A + D1 (aC S) U K from
          by funext i j y; exact D1_add (aC S) U A K i j y]
        simpa only [one_smul, Pi.add_apply] using congrFun (congrFun
          (Ds2_add_smul (aC S) U (D1 (aC S) U A) (D1 (aC S) U K) 1) μ) x
      map_smul' := by
        intro t K
        rw [D1_smul_form, Ds2_smul]
        rfl }).toContinuousLinearMap

/-- The holomorphic nonlinear part of the current expansion at a bond. -/
def retainedBackgroundCurrentRemainder (hG : G.LieInput) (U : Cfg) (μ : Fin 4) (x : Fine)
    (A : Forms) : Mat :=
  current (aC S) hG (AverageHolo.moveC U (aC S • A)) μ x -
    current (aC S) hG U μ x - secondDifference U μ x A

theorem retained_background_current_remainder_analytic (hG : G.LieInput) (U : Cfg)
    (μ : Fin 4) (x : Fine) (A : Forms) :
    AnalyticAt ℂ (retainedBackgroundCurrentRemainder hG U μ x) A := by
  let V (X : Forms) := AverageHolo.moveC U (aC S • X)
  have hJ := complexCurrent_analyticAt_of_links S hG V A (fun i y =>
    (RelativeAverage.moveC_analyticAt U (aC S • A) i y).comp
      (analyticAt_id.fun_const_smul (c := aC S)))
  have hi := (analyticAt_pi_iff.mp hJ) μ
  have hx := (analyticAt_pi_iff.mp hi) x
  exact (hx.sub analyticAt_const).sub ((secondDifference U μ x).analyticAt A)

/-- Cauchy's estimate for the remainder uses only the size of the
direction at the same plaquette stencil, in the layer's physical units. -/
theorem retained_background_current_remainder_derivative (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (U : Cfg) (hU : IsGField G U) (A K : Forms)
    (hA : ∀ i y, A i y ∈ G.lieC) (hK : ∀ i y, K i y ∈ G.lieC)
    (Z : Set Fine) (μ : Fin 4) (x : Fine) {s α ρ d : ℝ}
    (hsScale : a0 S ≤ s) (hα : 0 ≤ α) (hρ : 0 < ρ) (hd : 0 < d)
    (hαs : α ≤ 1 / (48 * Real.sqrt N)) (hρs : 2 * ρ ≤ 1 / (48 * Real.sqrt N))
    (hLocal : ∀ i y, y ∈ ({x, x - unit _ i} : Finset Fine) → PlaqIn Z i μ y)
    (hP : ∀ i j y, i ≠ j → PlaqIn Z i j y → hs ((plaq U i j y : Mat) - 1) ≤ α * (a0 S / s)^2)
    (hValA : ∀ i y, y ∈ Z → s * ‖A i y‖ ≤ ρ)
    (hGradA : ∀ i j y, y ∈ Z → s^2 * ‖Dfw (aC S) U i (A j) y‖ ≤ ρ)
    (hValK : ∀ i y, y ∈ Z → s * ‖K i y‖ ≤ d)
    (hGradK : ∀ i j y, y ∈ Z → s^2 * ‖Dfw (aC S) U i (K j) y‖ ≤ d) :
    s^3 * ‖fderiv ℂ (retainedBackgroundCurrentRemainder hG U μ x) A K‖ ≤
      (512 * N * (3 * (2 * ρ) * (2 * ρ) + 3 * (2 * ρ) * α + (2 * ρ)^3) / ρ) * d := by
  let F := retainedBackgroundCurrentRemainder hG U μ x
  let R := ρ / d
  let Γ := fun t : ℂ => A + t • K
  let c := 512 * (N : ℝ) * (3 * (2 * ρ) * (2 * ρ) + 3 * (2 * ρ) * α + (2 * ρ)^3)
  have hs₀ := (a0_pos S).trans_le hsScale
  have hR : 0 < R := div_pos hρ hd
  have hΓ (t : ℂ) : HasDerivAt Γ K t := by
    simpa only [Γ, id_eq, one_smul] using ((hasDerivAt_id t).smul_const K).const_add A
  have hΓ₀ : Γ 0 = A := by simp [Γ]
  have hFD : HasDerivAt (fun t => F (Γ t)) (fderiv ℂ F A K) 0 :=
    (retained_background_current_remainder_analytic hG U μ x A).differentiableAt.hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 (hΓ 0) hΓ₀.symm
  have hDiff : DifferentiableOn ℂ (fun t => F (Γ t)) (ball 0 R) :=
    fun t _ => ((retained_background_current_remainder_analytic hG U μ x (Γ t)).differentiableAt.comp t
      (hΓ t).differentiableAt).differentiableWithinAt
  have hBound (t : ℂ) (ht : t ∈ ball 0 R) : ‖F (Γ t)‖ ≤ c / s^3 := by
    have ht' : ‖t‖ * d ≤ ρ := (le_div_iff₀ hd).1 (mem_ball_zero_iff.mp ht).le
    have hLie : ∀ i y, Γ t i y ∈ G.lieC := (lieCForms S hG).add_mem hA ((lieCForms S hG).smul_mem t hK)
    have hVal (i : Fin 4) (y : Fine) (hy : y ∈ Z) : ‖Γ t i y‖ ≤ 2 * ρ / s := by
      apply (le_div_iff₀ hs₀).2
      rw [mul_comm]
      change s * ‖A i y + t • K i y‖ ≤ _
      refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hs₀.le).trans ?_
      rw [norm_smul, mul_add, mul_left_comm s ‖t‖]
      exact (add_le_add (hValA i y hy)
        ((mul_le_mul_of_nonneg_left (hValK i y hy) (norm_nonneg _)).trans ht')).trans_eq (by ring)
    have hGrad (i j : Fin 4) (y : Fine) (hy : y ∈ Z) : ‖Dfw (aC S) U i (Γ t j) y‖ ≤ 2 * ρ / s^2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hs₀)).2
      rw [mul_comm]
      change s^2 * ‖Dfw (aC S) U i (fun z => A j z + t • K j z) y‖ ≤ _
      rw [Dfw_add'', CoreLean.Dfw_smul']
      refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg _)).trans ?_
      rw [norm_smul, mul_add, mul_left_comm (s^2) ‖t‖]
      exact (add_le_add (hGradA i j y hy)
        ((mul_le_mul_of_nonneg_left (hGradK i j y hy) (norm_nonneg _)).trans ht')).trans_eq (by ring)
    have hb := current_remainder_on_stencil hG hGc hconn U (Γ t) Z x μ hLie hsScale hα
      (by positivity : 0 ≤ 2 * ρ) (by positivity : 0 ≤ 2 * ρ) hαs hρs hU hLocal hP hVal hGrad
    exact hb.trans_eq (by unfold c; ring)
  have h := SchwarzCauchy.cauchy_fderiv hDiff hBound (mem_ball_self hR) (1 : ℂ)
  rw [← deriv, hFD.deriv, sub_self, norm_zero, sub_zero, norm_one, mul_one] at h
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ s^3)).trans_eq (by
    unfold R c
    field_simp [hs₀.ne', hρ.ne', hd.ne'])

/-- Differentiate the current expansion at the actual background
solution, on a complex line of admissible data. -/
theorem retained_background_current_second_eq_at (hG : G.LieInput) (U : Cfg)
    (φ : ℂ → Forms) (K : Forms) (hφ : HasDerivAt φ K 0)
    (hK : ∀ i x, K i x ∈ G.lieC) (Jhat : lieCForms S hG → Forms)
    (hJ : AnalyticAt ℂ Jhat (retainedBackgroundLieCompress hG (φ 0)))
    (i : Fin 4) (x : Fine)
    (hId : (fun t => current (aC S) hG (AverageHolo.moveC U (aC S•φ t)) i x) =ᶠ[𝓝 0]
      fun t => Jhat (retainedBackgroundLieCompress hG (φ t)) i x) :
    Ds2 (aC S) U (D1 (aC S) U K) i x =
      (fderiv ℂ Jhat (retainedBackgroundLieCompress hG (φ 0)) (⟨K,hK⟩ : lieCForms S hG)) i x -
        fderiv ℂ (retainedBackgroundCurrentRemainder hG U i x) (φ 0) K := by
  let P := retainedBackgroundLieCompress (S := S) hG
  let F := retainedBackgroundCurrentRemainder hG U i x
  let ev : Forms →L[ℂ] Mat :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fine => Mat) x).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Fine → Mat) i)
  have hP : P K = (⟨K,hK⟩ : lieCForms S hG) := Subtype.ext (retainedBackgroundLieCompress_eq hG K hK)
  have hφP : HasDerivAt (fun t => P (φ t)) (P K) 0 := P.hasFDerivAt.comp_hasDerivAt 0 hφ
  have hJ₁ : HasDerivAt (fun t => Jhat (P (φ t))) (fderiv ℂ Jhat (P (φ 0)) (P K)) 0 :=
    hJ.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hφP
  have hJ₂ : HasDerivAt (fun t => ev (current (aC S) hG (AverageHolo.moveC U (aC S • φ t))))
      (ev (fderiv ℂ Jhat (P (φ 0)) (P K))) 0 :=
    (ev.hasFDerivAt.comp_hasDerivAt 0 hJ₁).congr_of_eventuallyEq hId
  have hF : HasDerivAt (fun t => F (φ t)) (fderiv ℂ F (φ 0) K) 0 :=
    (retained_background_current_remainder_analytic hG U i x (φ 0)).differentiableAt.hasFDerivAt
      |>.comp_hasDerivAt 0 hφ
  have hLin := (secondDifference U i x).hasFDerivAt.comp_hasDerivAt 0 hφ
  have hIdentity : HasDerivAt (fun t => F (φ t))
      (ev (fderiv ℂ Jhat (P (φ 0)) (P K)) - secondDifference U i x K) 0 :=
    (hJ₂.sub_const _).sub hLin
  have hEq := hF.deriv.symm.trans hIdentity.deriv
  rw [hP] at hEq
  change Ds2 (aC S) U (D1 (aC S) U K) i x = ev (fderiv ℂ Jhat (P (φ 0)) ⟨K,hK⟩) - fderiv ℂ F (φ 0) K
  rw [hEq]
  abel

theorem retained_background_current_second_eq (hG : G.LieInput) (U : Cfg)
    (φ : ℂ → Forms) (K : Forms) (hφ : HasDerivAt φ K 0)
    (hK : ∀ i x, K i x ∈ G.lieC) (Jhat : lieCForms S hG → Forms)
    (hJ : AnalyticAt ℂ Jhat (retainedBackgroundLieCompress hG (φ 0)))
    (hId : (fun t => current (aC S) hG (AverageHolo.moveC U (aC S • φ t))) =ᶠ[𝓝 0]
           fun t => Jhat (retainedBackgroundLieCompress hG (φ t))) (i : Fin 4) (x : Fine) :
    Ds2 (aC S) U (D1 (aC S) U K) i x =
      (fderiv ℂ Jhat (retainedBackgroundLieCompress hG (φ 0)) (⟨K,hK⟩ : lieCForms S hG)) i x -
        fderiv ℂ (retainedBackgroundCurrentRemainder hG U i x) (φ 0) K :=
  retained_background_current_second_eq_at hG U φ K hφ hK Jhat hJ i x
    (hId.mono fun _ ht => congrFun (congrFun ht i) x)
end

end CoreLean.RetainedVariational
