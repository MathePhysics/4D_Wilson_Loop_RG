module

public import CoreLean.RetainedComparison
public import CoreLean.RetainedTripleSet
public import CoreLean.RetainedBackgroundSecondDifferences
public import CoreLean.RetainedBackgroundDerivativeBounds
public import CoreLean.RetainedSupportedTripleOperators
public import CoreLean.RetainedBackgroundResponseLine
public import CoreLean.RetainedSupportedBackgroundSecondDifferences

@[expose] public section

/-! The complex interior solution for the physical supported comparison problem. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators
  BlockFormDirichlet PairConcrete RetainedGauge WalkLocal SFBounds Filter Topology BlockHolonomies
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows" => (LBond S → Mat)
local notation "Layer[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Sel[" ΩD "]" => (retainedTripleSetRows ΩD → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG

/-- The complex part of the supported background theorem on an inner
Dirichlet domain. The solution uses the second physical fixed point,
the Dirichlet lift and the principal constraint of the moved data. -/
def RetainedSupportedInnerBackgroundAt (hG : G.LieInput)
    (ΩD : Set Torus) (U : Cfg) (V₀ : LBond S → Matˣ)
    (D : Forms → Layer[ΩD]) (F₀ : Lie[hG] → Forms)
    (r δ βb B₆ B₆' : ℝ) : Prop :=
  let φ := retainedSupportedComparisonSolution hG ΩD U V₀ D F₀
  φ 0 = 0 ∧
  ∀ B : Rows, (∀ c, B c ∈ G.lieC) → ‖B‖ ≤ r →
    let A := φ B
    let Z := S.ef ⁻¹' ΩD
    let n₃ := landauValueNorm (S := S) (fun _ => 1) (-3)
    AnalyticAt ℂ φ B ∧
    piF1 hG Z A = A ∧ InLandauGauge S hG ΩD U A ∧
    landauFieldNorm U (fun _ => 1) A +
      n₃ (Ds2 (aC S) U (D1 (aC S) U A)) +
      n₃ (fun i => Lap (aC S) U (A i)) ≤ B₆*‖B‖ ∧
    ∀ c : LBond S, ∀ ΔB : Rows, (∀ d, ΔB d ∈ G.lieC) → (∀ d ≠ c, ΔB d = 0) →
      RetainedBackgroundDerivativeBounds U c δ βb B₆ B₆' ‖ΔB‖ (fderiv ℂ φ B ΔB)

/-- The principal constraint's single-row derivative gives the actual
weighted response on the selected rows of an arbitrary inner domain. -/
theorem retained_supported_inner_response_on_line (hG : G.LieInput)
    (ΩD : Set Torus) (U : Cfg) (V₀ : LBond S → Matˣ)
    (D : Forms → Layer[ΩD]) (F₀ : Lie[hG] → Forms) (Ψ : Sel[ΩD] → Forms)
    {r Ccf δ β C₇ : ℝ}
    (hr : 0 < r) (hCcf : 0 ≤ Ccf) (hδ : 0 ≤ δ) (hC₇ : 0 ≤ C₇)
    (hRM : 27*(S.L : ℝ) ≤ ((S.R*S.L^S.mM : ℕ) : ℝ))
    (hChart : RetainedBackgroundConstraintAt V₀ r Ccf)
    (B ΔB : Rows) (hB : ‖B‖ ≤ r/2) (c' : LBond S) (hΔB : ∀ b ≠ c', ΔB b = 0)
    (hLie : ∀ c, fderiv ℂ (retainedBackgroundConstraint V₀) B ΔB c ∈ G.lieC) :
    let φ := retainedSupportedComparisonSolution hG ΩD U V₀ D F₀
    let R := retainedSupportedSelectedRead (N := N) ΩD
    let ν := R (retainedBackgroundConstraint V₀ B)
    AnalyticAt ℂ φ B →
    (∀ᶠ t : ℂ in 𝓝 (0 : ℂ), φ (B+t•ΔB) = Ψ (R (retainedBackgroundConstraint V₀ (B+t•ΔB)))) →
    AnalyticAt ℂ Ψ ν →
    (∀ w : Bp S → ℝ, landauWeightOfRate δ w → ∀ μ : Sel[ΩD], (∀ c, μ c ∈ G.lieC) →
      retainedTripleResponseNorm U w β (fderiv ℂ Ψ ν μ) ≤ C₇*retainedTripleSetLayerNorm ΩD w μ) →
    retainedTripleResponseNorm U (retainedBackgroundDerivativeWeight δ c') β (fderiv ℂ φ B ΔB) ≤
      C₇*(2*Ccf*Real.exp (δ*(24*(S.L : ℝ)+2)))*‖ΔB‖ := by
  intro φ R ν hφ hEq hΨ hResp
  let F := retainedBackgroundConstraint V₀
  let p (t : ℂ) := B+t•ΔB
  have hp : HasDerivAt p ΔB 0 := by
    simpa only [p,id_eq,one_smul] using ((hasDerivAt_id (0 : ℂ)).smul_const ΔB).const_add B
  have hp₀ : B = p 0 := by simp [p]
  have hAn : AnalyticAt ℂ F B := (hChart.2.1 B (hB.trans (half_le_self hr.le))).2.1
  have hFD := hAn.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp hp₀
  have hRD := R.hasFDerivAt.comp_hasDerivAt 0 hFD
  have hΨD := hΨ.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hRD
    (congrArg (fun W => R (F W)) hp₀)
  have hφD := hφ.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp hp₀
  have he := hφD.deriv.symm.trans (hΨD.congr_of_eventuallyEq hEq).deriv
  let w := retainedBackgroundDerivativeWeight δ c'
  let M := 2*Ccf*Real.exp (δ*(24*(S.L : ℝ)+2))*‖ΔB‖
  let d := fderiv ℂ F B ΔB
  have hw := retained_background_derivative_weight δ hδ c'
  have hR : retainedTripleSetLayerNorm ΩD w (R d) ≤ M :=
    retainedSupportedSelectedRead_norm ΩD w d (by dsimp only [M]; positivity)
      (retained_background_weighted_constraint_derivative V₀ hr hCcf hδ hRM hChart B ΔB hB c' hΔB)
  rw [he]
  exact ((hResp w hw (R d) (fun c => hLie c.val)).trans (mul_le_mul_of_nonneg_left hR hC₇)).trans_eq
    (by dsimp only [M]; ring)


/-- The linear support and Landau equations are retained under differentiation. -/
theorem retained_supported_background_derivative_phase (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg)
    (φ : ℂ → Forms) (K : Forms) (hφ : HasDerivAt φ K 0)
    (hNear : ∀ᶠ t in 𝓝 (0 : ℂ), piF1 hG (S.ef ⁻¹' ΩD) (φ t) = φ t ∧ InLandauGauge S hG ΩD U (φ t)) :
    piF1 hG (S.ef ⁻¹' ΩD) K = K ∧ InLandauGauge S hG ΩD U K := by
  let P : Forms →L[ℂ] Forms := LinearMap.toContinuousLinearMap (piF1 hG (S.ef ⁻¹' ΩD))
  let R := LinearMap.toContinuousLinearMap (retainedFunctionalGauge hG ΩD U)
  have hP : (fun t => P (φ t)) =ᶠ[𝓝 (0 : ℂ)] φ := hNear.mono fun _ h => h.1
  have hR : (fun t => R (φ t)) =ᶠ[𝓝 (0 : ℂ)] (fun _ => 0) := hNear.mono fun _ h => by
    simpa only [R,LinearMap.coe_toContinuousLinearMap',InLandauGauge,LinearMap.comp_apply,Ds1L_apply] using h.2
  have hPD := (P.hasFDerivAt.comp_hasDerivAt 0 hφ).congr_of_eventuallyEq hP.symm
  have hRD := (R.hasFDerivAt.comp_hasDerivAt 0 hφ).congr_of_eventuallyEq hR.symm
  refine ⟨hPD.deriv.symm.trans hφ.deriv,?_⟩
  have hRK : R K = 0 := hRD.deriv.symm.trans (deriv_const _ _)
  simpa only [R,LinearMap.coe_toContinuousLinearMap',InLandauGauge,LinearMap.comp_apply,Ds1L_apply] using hRK

/-- Attach the weighted value and derivative of the selected
reconstruction to the prescribed principal-data ball. -/
theorem retained_supported_inner_first_order (hG : G.LieInput)
    (ΩD : Set Torus) (U : Cfg) (V₀ : LBond S → Matˣ)
    (D : Forms → Layer[ΩD]) (F₀ : Lie[hG] → Forms) (Ψ : Sel[ΩD] → Forms)
    {r Ccf C₇ δ θ βb : ℝ}
    (hr : 0 < r) (hCcf : 0 ≤ Ccf) (hC₇ : 0 ≤ C₇) (hδ : 0 ≤ δ) (hδθ : δ ≤ θ/2)
    (hRM : 27*(S.L : ℝ) ≤ ((S.R*S.L^S.mM : ℕ) : ℝ))
    (hChart : RetainedBackgroundConstraintAt V₀ r Ccf) (hΨ₀ : Ψ 0 = 0) :
    let φ := retainedSupportedComparisonSolution hG ΩD U V₀ D F₀
    let R := retainedSupportedSelectedRead (N := N) ΩD
    (∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lieC) → AnalyticAt ℂ φ B) →
    (∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lieC) → ∀ c, retainedBackgroundConstraint V₀ B c ∈ G.lieC) →
    (∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lieC) →
      let ν := R (retainedBackgroundConstraint V₀ B)
      φ B = Ψ ν ∧ AnalyticAt ℂ Ψ ν ∧
      retainedTripleResponseNorm U (fun _ => 1) βb (Ψ ν) ≤ C₇*retainedTripleSetLayerNorm ΩD (fun _ => 1) ν ∧
      ∀ w : Bp S → ℝ, landauWeightOfRate (θ/2) w → ∀ μ : Sel[ΩD], (∀ c, μ c ∈ G.lieC) →
        retainedTripleResponseNorm U w βb (fderiv ℂ Ψ ν μ) ≤ C₇*retainedTripleSetLayerNorm ΩD w μ) →
    φ 0 = 0 ∧ ∀ B : Rows, ‖B‖ ≤ r/2 → (∀ c, B c ∈ G.lieC) →
      retainedTripleResponseNorm U (fun _ => 1) βb (φ B) ≤ (C₇*Ccf)*‖B‖ ∧
      ∀ c : LBond S, ∀ ΔB : Rows, (∀ d, ΔB d ∈ G.lieC) → (∀ d ≠ c, ΔB d = 0) →
        retainedTripleResponseNorm U (retainedBackgroundDerivativeWeight δ c) βb (fderiv ℂ φ B ΔB) ≤
          C₇*(2*Ccf*Real.exp (δ*(24*(S.L : ℝ)+2)))*‖ΔB‖ := by
  intro φ R hAn hData hT
  have h0 : ‖(0 : Rows)‖ < r := by simpa only [norm_zero] using hr
  have hZ := (hT 0 h0 (fun _ => (G.lieCSubmodule hG).zero_mem)).1
  rw [hChart.1,map_zero,hΨ₀] at hZ
  refine ⟨hZ,?_⟩
  intro B hB hBL
  have hBr := hB.trans_lt (half_lt_self hr)
  obtain ⟨hEq,hΨ,hValue,hD⟩ := hT B hBr hBL
  have hν : retainedTripleSetLayerNorm ΩD (fun _ => 1) (R (retainedBackgroundConstraint V₀ B)) ≤ Ccf*‖B‖ :=
    retainedSupportedSelectedRead_norm ΩD (fun _ => 1) _ (mul_nonneg hCcf (norm_nonneg _))
      (retained_background_constraint_layer_norm V₀ hCcf hChart B hBr.le)
  constructor
  · rw [hEq]
    exact (hValue.trans (mul_le_mul_of_nonneg_left hν hC₇)).trans_eq (by ring)
  · intro c ΔB hΔL hΔ
    let p (t : ℂ) := B+t•ΔB
    have hp : HasDerivAt p ΔB 0 := by
      simpa only [p,id_eq,one_smul] using ((hasDerivAt_id (0 : ℂ)).smul_const ΔB).const_add B
    have hp₀ : B = p 0 := by simp [p]
    have hNear : ∀ᶠ t : ℂ in 𝓝 (0 : ℂ), ‖p t‖ < r ∧ ∀ c, p t c ∈ G.lieC := by
      have h : ‖p 0‖ < r := hp₀ ▸ hBr
      filter_upwards [hp.continuousAt.norm.eventually_lt continuousAt_const h] with t ht
      exact ⟨ht,fun j => (G.lieCSubmodule hG).add_mem (hBL j) ((G.lieCSubmodule hG).smul_mem t (hΔL j))⟩
    have hLie := retained_background_constraint_direction_lie hG V₀ B ΔB (hChart.2.1 B hBr.le).2.1
      (hNear.mono fun t ht => hData (p t) ht.1 ht.2)
    have hEq' := hNear.mono fun t ht => (hT (p t) ht.1 ht.2).1
    refine retained_supported_inner_response_on_line hG ΩD U V₀ D F₀ Ψ hr hCcf hδ hC₇ hRM hChart
      B ΔB hB c hΔ hLie (hAn B hBr hBL) hEq' hΨ ?_
    intro w hw μ hμ
    have hw' : landauWeightOfRate (θ/2) w := ⟨hw.1,fun y z => (hw.2 y z).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hδθ (dB_nonneg S y z))) (hw.1 z).le)⟩
    exact hD w hw' μ hμ



/-- The supported value, derivative and Hölder coefficients depend only
on the numerical first-order, current and scalar Green bounds. -/
def retainedSupportedInnerResponseConstants (N L : ℕ) (δ α ρ BG C P₀ P₁ : ℝ) : ℝ × ℝ :=
  let vD := C+512*(N : ℝ)*(3*ρ+3*α+ρ^2)*(L : ℝ)^5
  let vL := vD+max BG 2*(4*(L : ℝ)^2)+(60*Real.sqrt N*α)*(L : ℝ)^5
  let E := (L : ℝ)^5*Real.exp (6*δ)
  let dD := C+(512*N*(3*(2*ρ)*(2*ρ)+3*(2*ρ)*α+(2*ρ)^3)/ρ)*E
  let dL := dD+max BG (1+Real.exp (6*δ))*(4*(L : ℝ)^2*Real.exp (6*δ))+(60*Real.sqrt N*α)*E
  let e := 8*(1+Real.exp (6*δ))
  let q₀ := (1+max 16 vD+max 16 vL)*P₀
  let q₁ := max (2*P₁) ((max e dD+max e dL)*P₁)
  (max q₀ q₁,2*P₁)

theorem retainedSupportedInnerResponseConstants_nonneg (N L : ℕ) (δ α ρ BG C P₀ : ℝ)
    {P₁ : ℝ} (hP₁ : 0 ≤ P₁) :
    let c := retainedSupportedInnerResponseConstants N L δ α ρ BG C P₀ P₁
    0 ≤ c.1 ∧ 0 ≤ c.2 := by
  intro c
  have h : 0 ≤ 2*P₁ := mul_nonneg (by norm_num) hP₁
  exact ⟨h.trans ((le_max_left _ _).trans (le_max_right _ _)),h⟩

/-- The first-order response and the compressed current chart imply the
full complex interior estimates with explicit uniform coefficients. -/
theorem retained_supported_inner_background_with_response_constants (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (ΩD : Set Torus) (hΩ : S.IsWide ΩD)
    (U : Cfg) (hU : LatticeKappa.IsGField G U) (V₀ : LBond S → Matˣ)
    (D : Forms → Layer[ΩD]) (F₀ : Lie[hG] → Forms) (W : Set Fine)
    (hW : ∀ x : Fine, S.ef x ∈ ΩD → ∀ z, Blocks.d1 x z ≤ 2 → z ∈ W)
    {r δ βb α ρ R C aG BG P₀ P₁ : ℝ}
    (hr : 0 < r) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hρ : 0 < ρ) (hC : 0 ≤ C)
    (h₀ : 0 ≤ P₀) (h₁ : 0 ≤ P₁) (hδG : δ ≤ aG/8)
    (hαs : α ≤ 1/(48*Real.sqrt N)) (hρs : 2*ρ ≤ 1/(48*Real.sqrt N))
    (hRM : 8*(S.L : ℝ)^2 ≤ ((S.R*S.L^S.mM : ℕ) : ℝ))
    (hP : ∀ j ≤ S.k, PlaqBoundHS U (W ∩ S.toDomSeq.Ω j) (α*(a0 S/sp S.L S.k j)^2))
    (hGreen : RetainedGlobalGreenClaims hG ΩD U aG BG) :
    let φ := retainedSupportedComparisonSolution hG ΩD U V₀ D F₀
    φ 0 = 0 →
    (∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lieC) →
      AnalyticAt ℂ φ B ∧ piF1 hG (S.ef ⁻¹' ΩD) (φ B) = φ B ∧ InLandauGauge S hG ΩD U (φ B)) →
    (∀ B : Rows, ‖B‖ ≤ r/2 → (∀ c, B c ∈ G.lieC) →
      retainedTripleResponseNorm U (fun _ => 1) βb (φ B) ≤ P₀*‖B‖ ∧
      ∀ c : LBond S, ∀ ΔB : Rows, (∀ d, ΔB d ∈ G.lieC) → (∀ d ≠ c, ΔB d = 0) →
        retainedTripleResponseNorm U (retainedBackgroundDerivativeWeight δ c) βb (fderiv ℂ φ B ΔB) ≤ P₁*‖ΔB‖) →
    (S.L : ℝ)^2*(P₀*r) ≤ ρ → P₀*r < R →
    ∀ Jhat : lieCForms S hG → Forms,
      (∀ A, landauFieldNorm U (fun _ => 1) A.val ≤ R → AnalyticAt ℂ Jhat A) →
      (∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lieC) →
        Jhat (retainedBackgroundLieCompress hG (φ B)) =
          piF1 hG (S.ef ⁻¹' ΩD) (current (aC S) hG (AverageHolo.moveC U (aC S•φ B)))) →
      (∀ w : Bp S → ℝ, landauWeightOfRate δ w → ∀ A A' : lieCForms S hG,
        landauFieldNorm U (fun _ => 1) A.val ≤ R → landauFieldNorm U (fun _ => 1) A'.val ≤ R →
        landauValueNorm w (-3) (Jhat A-Jhat A') ≤ C*landauFieldNorm U w (A.val-A'.val)) →
      let c := retainedSupportedInnerResponseConstants N S.L δ α ρ BG C P₀ P₁
      0 ≤ c.1 ∧ 0 ≤ c.2 ∧ RetainedSupportedInnerBackgroundAt hG ΩD U V₀ D F₀ (r/2) δ βb c.1 c.2 := by
  intro φ hφ₀ hPhase hFirst hSmall hR Jhat hJ hId hLip
  let vD := C+512*(N : ℝ)*(3*ρ+3*α+ρ^2)*(S.L : ℝ)^5
  let vL := vD+max BG 2*(4*(S.L : ℝ)^2)+(60*Real.sqrt N*α)*(S.L : ℝ)^5
  let E := (S.L : ℝ)^5*Real.exp (6*δ)
  let dD := C+(512*N*(3*(2*ρ)*(2*ρ)+3*(2*ρ)*α+(2*ρ)^3)/ρ)*E
  let dL := dD+max BG (1+Real.exp (6*δ))*(4*(S.L : ℝ)^2*Real.exp (6*δ))+(60*Real.sqrt N*α)*E
  let e := 8*(1+Real.exp (6*δ))
  let q₀ := (1+max 16 vD+max 16 vL)*P₀
  let q₁ := max (2*P₁) ((max e dD+max e dL)*P₁)
  let B₆ := max q₀ q₁
  have hq₁ : 0 ≤ q₁ := (mul_nonneg (by norm_num) h₁).trans (le_max_left _ _)
  refine ⟨hq₁.trans (le_max_right _ _),mul_nonneg (by norm_num) h₁,hφ₀,?_⟩
  intro B hBL hB
  have hBr : ‖B‖ < r := hB.trans_lt (half_lt_self hr)
  obtain ⟨hφ,hSupport,hGauge⟩ := hPhase B hBr hBL
  let A := φ B
  let A' := retainedBackgroundLieCompress hG A
  have hLie : ∀ i x, A i x ∈ G.lieC := by
    change piF1 hG (S.ef ⁻¹' ΩD) A = A at hSupport
    rw [← hSupport]
    apply QLieC.piF1_mem
  have hA' : A'.val = A := retainedBackgroundLieCompress_eq hG A hLie
  have hBase : landauFieldNorm U (fun _ => 1) A ≤ P₀*‖B‖ :=
    (retainedTripleResponseNorm_field_le U (fun _ => 1) (fun _ => zero_lt_one) βb A).trans (hFirst B hB hBL).1
  have hNr := hBase.trans (mul_le_mul_of_nonneg_left hBr.le h₀)
  have hAρ := (mul_le_mul_of_nonneg_left hNr (sq_nonneg (S.L : ℝ))).trans hSmall
  have hAR : landauFieldNorm U (fun _ => 1) A'.val < R := by rw [hA']; exact hNr.trans_lt hR
  have hz : ‖(0 : Rows)‖ < r := by simpa only [norm_zero] using hr
  have hJ₀ : Jhat 0 = piF1 hG (S.ef ⁻¹' ΩD) (current (aC S) hG U) := by
    have h := hId 0 hz (fun _ => (G.lieCSubmodule hG).zero_mem)
    rwa [hφ₀,map_zero,smul_zero,RelativeAverage.moveC_zero] at h
  have hZero : landauFieldNorm U (fun _ => 1) (0 : Forms) = 0 := by
    have h := retainedDivergenceFixedFieldEquiv_norm hG U (0 : Lie[hG])
    rw [ContinuousLinearEquiv.map_zero,norm_zero] at h
    exact h.symm
  have hChange : landauValueNorm (fun _ => 1) (-3)
      (piF1 hG (S.ef ⁻¹' ΩD) (current (aC S) hG (AverageHolo.moveC U (aC S•A)) - current (aC S) hG U)) ≤
      C*landauFieldNorm U (fun _ => 1) A := by
    have hZeroR := hZero.trans_le ((mul_nonneg h₀ hr.le).trans hR.le)
    have h := hLip (fun _ => 1) (retainedLinearisingWeight_one δ hδ) A' 0 hAR.le hZeroR
    have he : Jhat A' = _ := hId B hBr hBL
    rw [he,hJ₀,← map_sub] at h
    change _ ≤ C*landauFieldNorm U (fun _ => 1) (A'.val-(0 : Forms)) at h
    rwa [hA',sub_zero] at h
  have hVal := retained_supported_second_difference_values hG hGc hconn ΩD hΩ U hU W hW A hLie hGauge
    hα hρ (by linarith only [hδ,hδG]) hαs hρs hP hRM hAρ hChange hGreen
  refine ⟨hφ,hSupport,hGauge,?_,?_⟩
  · have hCoef : 0 ≤ 1+max 16 vD+max 16 vL := by
      have hD : 0 ≤ max 16 vD := (by norm_num : (0 : ℝ) ≤ 16).trans (le_max_left _ _)
      have hL : 0 ≤ max 16 vL := (by norm_num : (0 : ℝ) ≤ 16).trans (le_max_left _ _)
      positivity
    let n := landauFieldNorm U (fun _ => 1) A
    calc
      _ ≤ n+max 16 vD*n+max 16 vL*n := add_le_add (add_le_add le_rfl hVal.1) hVal.2
      _ = (1+max 16 vD+max 16 vL)*n := by ring
      _ ≤ (1+max 16 vD+max 16 vL)*(P₀*‖B‖) := mul_le_mul_of_nonneg_left hBase hCoef
      _ = q₀*‖B‖ := by dsimp only [q₀]; ring
      _ ≤ B₆*‖B‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · intro c ΔB hΔL hΔ
    let p (t : ℂ) := B+t•ΔB
    let K := fderiv ℂ φ B ΔB
    have hp : HasDerivAt p ΔB 0 := by
      simpa only [p,id_eq,one_smul] using ((hasDerivAt_id (0 : ℂ)).smul_const ΔB).const_add B
    have hp₀ : B = p 0 := by simp [p]
    have hNear : ∀ᶠ t : ℂ in 𝓝 (0 : ℂ), ‖p t‖ < r ∧ ∀ c, p t c ∈ G.lieC := by
      have h : ‖p 0‖ < r := hp₀ ▸ hBr
      filter_upwards [hp.continuousAt.norm.eventually_lt continuousAt_const h] with t ht
      exact ⟨ht,fun j => (G.lieCSubmodule hG).add_mem (hBL j) ((G.lieCSubmodule hG).smul_mem t (hΔL j))⟩
    have hK : HasDerivAt (fun t => φ (p t)) K 0 := hφ.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp hp₀
    have hPG := hNear.mono fun t ht => (hPhase (p t) ht.1 ht.2).2
    obtain ⟨hKP,hKG⟩ := retained_supported_background_derivative_phase hG ΩD U (fun t => φ (p t)) K hK hPG
    have hKL : ∀ i x, K i x ∈ G.lieC := by
      rw [← hKP]
      apply QLieC.piF1_mem
    have hLA : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ i x, φ (p t) i x ∈ G.lieC :=
      hPG.mono fun t ht => by
        rw [← ht.1]
        apply QLieC.piF1_mem
    let w := retainedBackgroundDerivativeWeight δ c
    have hw := retained_background_derivative_weight δ hδ c
    have hKresp := (hFirst B hB hBL).2 c ΔB hΔL hΔ
    have hKnorm := (retainedTripleResponseNorm_field_le U w hw.1 βb K).trans hKresp
    have hpA : φ (p 0) = A := congrArg φ hp₀.symm
    have hEq := hNear.mono fun t ht => (hId (p t) ht.1 ht.2).symm
    have hD := retained_supported_second_differences hG hGc hconn ΩD hΩ U hU W hW (fun t => φ (p t)) K hK
      (by rw [hpA]; exact hLie) hKL hLA hKG hα hρ hαs hρs hP hRM (by rw [hpA]; exact hAρ)
      (by rw [hpA]; exact hNr.trans_lt hR) Jhat (by rw [hpA]; exact hJ A' hAR.le) hEq w hδ hδG hw hC (hLip w hw) hGreen
    have he : 0 ≤ e := by dsimp only [e]; positivity
    have hD₀ := he.trans (le_max_left e dD)
    have hL₀ := he.trans (le_max_left e dL)
    have hD₁ : landauValueNorm w (-3) (Ds2 (aC S) U (D1 (aC S) U K)) ≤ (max e dD*P₁)*‖ΔB‖ :=
      (hD.1.trans (mul_le_mul_of_nonneg_left hKnorm hD₀)).trans_eq (by ring)
    have hL₁ : landauValueNorm w (-3) (fun i => Lap (aC S) U (K i)) ≤ (max e dL*P₁)*‖ΔB‖ :=
      (hD.2.trans (mul_le_mul_of_nonneg_left hKnorm hL₀)).trans_eq (by ring)
    refine retained_background_derivative_bounds U hU c (norm_nonneg ΔB) h₁
      (mul_nonneg hD₀ h₁) (mul_nonneg hL₀ h₁) ?_ le_rfl K hKresp hD₁ hL₁
    calc
      _ = q₁ := by dsimp only [q₁]; congr 1; ring
      _ ≤ B₆ := le_max_right _ _



/-- The real supported phase identities extend to the physical complex
Dirichlet solution on the same data chart. -/
theorem retained_supported_inner_phase_of_real (hG : G.LieInput) (hGc : IsClosed G.mats)
    (ΩD : Set Torus) (U : Cfg) (V₀ : LBond S → Matˣ) (D : Forms → Layer[ΩD]) (F₀ : Lie[hG] → Forms)
    {r : ℝ} (hr : 0 < r) :
    let φ := retainedSupportedComparisonSolution hG ΩD U V₀ D F₀
    (∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lieC) → AnalyticAt ℂ φ B) →
    (∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lie) →
      piF1 hG (S.ef ⁻¹' ΩD) (φ B) = φ B ∧ InLandauGauge S hG ΩD U (φ B)) →
    ∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lieC) →
      AnalyticAt ℂ φ B ∧ piF1 hG (S.ef ⁻¹' ΩD) (φ B) = φ B ∧ InLandauGauge S hG ΩD U (φ B) := by
  intro φ hφ hReal
  let P : Forms →L[ℂ] Forms := LinearMap.toContinuousLinearMap (piF1 hG (S.ef ⁻¹' ΩD))
  let R := LinearMap.toContinuousLinearMap (retainedFunctionalGauge hG ΩD U)
  have hp := retained_background_extend_real_lie_identity hG hGc hr (fun B => P (φ B)) φ
    (fun B hB hL => (P.analyticAt _).comp_of_eq (hφ B hB hL) rfl) hφ
    (fun B hB hL => (hReal B hB hL).1)
  have hR : ∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lieC) → R (φ B) = 0 :=
    retained_background_extend_real_lie_identity hG hGc hr (fun B => R (φ B)) (fun _ => 0)
      (fun B hB hL => (R.analyticAt _).comp_of_eq (hφ B hB hL) rfl)
      (fun _ _ _ => analyticAt_const) (fun B hB hL => by
        simpa only [R,LinearMap.coe_toContinuousLinearMap',InLandauGauge,LinearMap.comp_apply,Ds1L_apply]
          using (hReal B hB hL).2)
  intro B hB hL
  refine ⟨hφ B hB hL,hp B hB hL,?_⟩
  simpa only [R,LinearMap.coe_toContinuousLinearMap',InLandauGauge,LinearMap.comp_apply,Ds1L_apply] using hR B hB hL

/-- The holomorphic projected current identity on the inner solution is
obtained from supported stationarity on its real data. -/
theorem retained_supported_inner_current_identity (hG : G.LieInput) (hGc : IsClosed G.mats)
    (ΩD : Set Torus) (U : Cfg) (V₀ : LBond S → Matˣ) (D : Forms → Layer[ΩD]) (F₀ : Lie[hG] → Forms)
    (Jhat : lieCForms S hG → Forms) {r R : ℝ} (hr : 0 < r) :
    let φ := retainedSupportedComparisonSolution hG ΩD U V₀ D F₀
    let P := piF1 hG (S.ef ⁻¹' ΩD)
    let V (B : Rows) := AverageHolo.moveC U (aC S•φ B)
    (∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lieC) → AnalyticAt ℂ φ B ∧
      landauFieldNorm U (fun _ => 1) (retainedBackgroundLieCompress hG (φ B)).val ≤ R) →
    (∀ A : lieCForms S hG, landauFieldNorm U (fun _ => 1) A.val ≤ R → AnalyticAt ℂ Jhat A) →
    (∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lie) →
      Jhat (retainedBackgroundLieCompress hG (φ B)) = P (current (aC S) hG (V B))) →
    ∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lieC) →
      Jhat (retainedBackgroundLieCompress hG (φ B)) = P (current (aC S) hG (V B)) := by
  intro φ P V hφ hJ hReal
  let C := retainedBackgroundLieCompress (S := S) hG
  let Pc : Forms →L[ℂ] Forms := LinearMap.toContinuousLinearMap P
  let F (B : Rows) := Jhat (C (φ B))
  let H (B : Rows) := P (current (aC S) hG (V B))
  have hF (B : Rows) (hB : ‖B‖ < r) (hBL : ∀ c, B c ∈ G.lieC) : AnalyticAt ℂ F B :=
    (hJ (C (φ B)) (hφ B hB hBL).2).comp_of_eq ((C.analyticAt _).comp_of_eq (hφ B hB hBL).1 rfl) rfl
  have hH (B : Rows) (hB : ‖B‖ < r) (hBL : ∀ c, B c ∈ G.lieC) : AnalyticAt ℂ H B := by
    have he (i : Fin 4) (x : Fine) : AnalyticAt ℂ (fun W => (V W i x : Mat)) B :=
      (RelativeAverage.moveC_analyticAt U (aC S•φ B) i x).comp_of_eq ((hφ B hB hBL).1.fun_const_smul) rfl
    exact (Pc.analyticAt _).comp_of_eq (complexCurrent_analyticAt_of_links S hG V B he) rfl
  exact retained_background_extend_real_lie_identity hG hGc hr F H hF hH hReal


end

end CoreLean.RetainedVariational

