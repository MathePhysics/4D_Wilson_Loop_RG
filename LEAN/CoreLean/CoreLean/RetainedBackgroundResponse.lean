module

public import CoreLean.RetainedBackgroundConstraintDerivative
public import CoreLean.RetainedTripleOperators

@[expose] public section

/-! Attach the checked weighted triple response to the physical
background solution under equality of the two reconstructions. -/
namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge WalkLocal
  SFBounds BlockFormDirichlet BlockFormDirichlet.LayerBump PairConcrete
  RelativeAverage Filter Topology SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Rows" => (LBond S → Mat)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Ω" => (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "Space[" hG "]" => retainedTripleFineSpace hG Ω
local notation "Layer" => retainedLayerBonds S Ω

/-- Restrict the actual constraint rows to the support of the triple. -/
def retainedBackgroundRestrict : Rows →L[ℂ] (Layer → Mat) :=
  ContinuousLinearMap.pi fun c => ContinuousLinearMap.proj c.val

/-- At a common physical chart, the triple derivative and the Cauchy
bound for the actual datum give the weighted background response. -/
theorem retained_background_weighted_response_of_triple (hG : G.LieInput) (U : Cfg)
    {α₀ a₄ B_H C₆ : ℝ} (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆)
    (op : RetainedTripleOperators hG Ω) (D : Forms → (Layer → Mat))
    (F : Space[hG] → Space[hG] → Space[hG]) (f : Space[hG])
    (V₀ : LBond S → Matˣ) {r Ccf δ β C₇ : ℝ}
    (hr : 0 < r) (hCcf : 0 ≤ Ccf) (hδ : 0 ≤ δ) (hC₇ : 0 ≤ C₇)
    (hRM : 27 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hChart : RetainedBackgroundConstraintAt V₀ r Ccf)
    (B ΔB : Rows) (hB : ‖B‖ ≤ r / 2) (c' : LBond S) (hΔB : ∀ b ≠ c', ΔB b = 0) :
    let b := retainedBackgroundRestrict (retainedBackgroundConstraint V₀ B)
    let Δb := retainedBackgroundRestrict (fderiv ℂ (retainedBackgroundConstraint V₀) B ΔB)
    let w := retainedBackgroundDerivativeWeight δ c'
    let Ψ (ν : Layer → Mat) := (retainedTripleSolution hG Ω op D F ν f).val
    (retainedBackgroundSolution d V₀ =ᶠ[𝓝 B]
      fun Y => Ψ (retainedBackgroundRestrict (retainedBackgroundConstraint V₀ Y))) →
    AnalyticAt ℂ Ψ b →
    (∀ c, Δb c ∈ G.lieC) →
    (∀ v : Bp S → ℝ, landauWeightOfRate δ v → ∀ ν : Layer → Mat,
      (∀ c, ν c ∈ G.lieC) →
      retainedTripleResponseNorm U v β (fderiv ℂ Ψ b ν) ≤
        C₇ * retainedLinearisingLayerNorm Ω v ν) →
    retainedTripleResponseNorm U w β (fderiv ℂ (retainedBackgroundSolution d V₀) B ΔB) ≤
      C₇ * (2 * Ccf * Real.exp (δ * (24 * (S.L : ℝ) + 2))) * ‖ΔB‖ := by
  intro b Δb w Ψ hMatch hΨ hLie hResp
  have hAnal := (hChart.2.1 B (hB.trans (half_le_self hr.le))).2.1
  have hData : HasFDerivAt (retainedBackgroundConstraint V₀)
      (fderiv ℂ (retainedBackgroundConstraint V₀) B) B :=
    hAnal.differentiableAt.hasFDerivAt
  have hLayer := retainedBackgroundRestrict.hasFDerivAt.comp B hData
  have hPhysical := (hΨ.differentiableAt.hasFDerivAt.comp B hLayer).congr_of_eventuallyEq hMatch
  have hK : fderiv ℂ (retainedBackgroundSolution d V₀) B ΔB = fderiv ℂ Ψ b Δb :=
    congrArg (fun f : Rows →L[ℂ] Forms => f ΔB) hPhysical.fderiv
  have hw := retained_background_derivative_weight δ hδ c'
  have hδb := retained_background_weighted_constraint_derivative V₀ hr hCcf hδ hRM hChart B ΔB hB c' hΔB
  rw [hK]
  exact (hResp w hw Δb hLie).trans
    ((mul_le_mul_of_nonneg_left hδb hC₇).trans_eq (by ring))

/-- The pointwise value and gradient estimate in the determining cube,
from the first-order part of the weighted triple response. -/
theorem retained_background_response_first (U : Cfg) (c : LBond S) {δ β P : ℝ} (hP : 0 ≤ P)
    (K : Forms)
    (hK : retainedTripleResponseNorm U (retainedBackgroundDerivativeWeight δ c) β K ≤ P)
    (y : Bp S) (x : Fine) (hx : bc S.toDomSeq x = y.val) :
    let a := sp S.L S.k (S.toDomSeq.sc y.val)
    a * ‖fun i => K i x‖ + a^2 * ‖fun i => retainedBackgroundGradient U K i x‖ ≤
      2 * P * Real.exp (-δ * S.dF y.val (initialFine S c)) := by
  intro a
  let w := retainedBackgroundDerivativeWeight δ c
  have hw (z : Bp S) : 0 < w z := Real.exp_pos _
  have hW : landauSiteWeight w x = w y := by
    change w ⟨bc S.toDomSeq x, bc_mem_detB S x⟩ = w y
    exact congrArg w (Subtype.ext hx)
  have hScale : vectorBlockSpacing S x = a := by
    change a0 S * (S.L : ℝ)^S.toDomSeq.sc x = sp S.L S.k (S.toDomSeq.sc y.val)
    rw [← hx, sc_bc]
    unfold sp a0
    ring
  have ha : 0 < a := Lattices.sp_pos S.Lpos _
  have hF := (retainedTripleResponseNorm_field_le U w hw β K).trans hK
  have hVal (i : Fin 4) : w y * a * ‖K i x‖ ≤ P := by
    have h := (landauValue_sample_le w (-1) K i x).trans ((le_max_left _ _).trans hF)
    simpa only [hW, hScale, neg_neg, Real.rpow_one] using h
  have hGrad (i : Fin 4 × Fin 4) : w y * a^2 * ‖retainedBackgroundGradient U K i x‖ ≤ P := by
    have h := (landauValue_sample_le w (-2) (retainedBackgroundGradient U K) i x).trans
      ((le_max_right _ _).trans hF)
    simpa only [hW, hScale, neg_neg, Real.rpow_ofNat] using h
  have hVal' : ‖fun i => K i x‖ ≤ P / (w y * a) :=
    (pi_norm_le_iff_of_nonneg (div_nonneg hP (mul_pos (hw y) ha).le)).2
      fun i => (le_div_iff₀ (mul_pos (hw y) ha)).2 (by rw [mul_comm]; exact hVal i)
  have hGrad' : ‖fun i => retainedBackgroundGradient U K i x‖ ≤ P / (w y * a^2) :=
    (pi_norm_le_iff_of_nonneg (div_nonneg hP (mul_pos (hw y) (sq_pos_of_pos ha)).le)).2
      fun i => (le_div_iff₀ (mul_pos (hw y) (sq_pos_of_pos ha))).2 (by rw [mul_comm]; exact hGrad i)
  have h₁ := mul_le_mul_of_nonneg_left hVal' ha.le
  have h₂ := mul_le_mul_of_nonneg_left hGrad' (sq_nonneg a)
  refine (add_le_add h₁ h₂).trans_eq ?_
  show a * (P / (w y * a)) + a^2 * (P / (w y * a^2)) =
    2 * P * Real.exp (-δ * S.dF y.val (initialFine S c))
  rw [neg_mul, Real.exp_neg]
  change _ = 2 * P * (w y)⁻¹
  field_simp [ha.ne', (hw y).ne']
  ring

end

end CoreLean.RetainedVariational