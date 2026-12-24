module

public import CoreLean.RetainedPotentialFixedPoint

@[expose] public section

/-! The potentials on the physical complex Lie ball, with their proved Taylor orders. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete BlockFormDirichlet PotentialOrders SFBounds
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "V[" A "]" => landauValueNorm (fun _ => 1) (-1) A

private theorem retainedPotential_analytic_pair (hG : G.LieInput) {F K : Lie[hG] → Forms} {A : Lie[hG]}
    (hF : AnalyticAt ℂ F A) (hK : AnalyticAt ℂ K A) :
    AnalyticAt ℂ (fun B => pair1 (aC S) (F B) (K B)) A := by
  let P := pairL (N := N) (n := SequenceAverages.N0 S) (aC S)
  have hFK : AnalyticAt ℂ (fun B : Lie[hG] => (F B,K B)) A := hF.prod hK
  have h := (P.analyticAt_bilinear (F A,K A)).comp (f := fun B : Lie[hG] => (F B,K B)) hFK
  exact h

/-- Analyticity of the physical potential from its correction and
the part of the correction above quadratic order. -/
theorem retainedPotential_Vpot_analytic_of_corrections
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (hG : G.LieInput) (U : Cfg) (J : Forms)
    (H : F →ₗ[ℂ] Forms) (D D₃ : Forms → F) (Δ : Module.End ℂ Forms)
    {A : Lie[hG]} (hD : AnalyticAt ℂ (fun B : Lie[hG] => D B.val) A)
    (hD₃ : AnalyticAt ℂ (fun B : Lie[hG] => D₃ B.val) A) :
    AnalyticAt ℂ (fun B : Lie[hG] => Vpot (aC S) hG U J H D D₃ Δ B.val) A := by
  let HL := H.toContinuousLinearMap
  let DL := LinearMap.toContinuousLinearMap (Δ : Forms →ₗ[ℂ] Forms)
  have hI : AnalyticAt ℂ (fun B : Lie[hG] => B.val) A := (lieForms hG).subtypeL.analyticAt A
  have hH : AnalyticAt ℂ (fun B : Lie[hG] => H (D B.val)) A := (HL.analyticAt _).comp hD
  have hH₃ : AnalyticAt ℂ (fun B : Lie[hG] => H (D₃ B.val)) A := (HL.analyticAt _).comp hD₃
  have hΔ : AnalyticAt ℂ (fun B : Lie[hG] => Δ (H (D B.val))) A := (DL.analyticAt _).comp hH
  have hT : AnalyticAt ℂ (fun B : Lie[hG] => B.val - H (D B.val)) A := hI.sub hH
  have h₁ := (retainedPotential_analytic_pair hG hH₃ (K := fun _ : Lie[hG] => J) analyticAt_const).neg
  have h₂ := (retainedPotential_analytic_pair hG hI hΔ)
  have h₃ := (retainedPotential_analytic_pair hG hH hΔ).fun_const_smul (c := (1 / 2 : ℂ))
  have h₄ := (analyticAt_V0 (aC S) hG (aC_ne S) U (A.val - H (D A.val))).comp
    (f := fun B : Lie[hG] => B.val - H (D B.val)) hT
  exact ((h₁.sub h₂).add h₃).add h₄

/-- Analyticity of the physical potential expression from its analytic
linearising map. -/
theorem retainedPotential_Vpot_analytic (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg) (J : Forms)
    (H : Rows[ΩD] →ₗ[ℂ] Forms) (D : Forms → Rows[ΩD]) (Δ : Module.End ℂ Forms)
    {A : Lie[hG]} (hD : AnalyticAt ℂ (fun B : Lie[hG] => D B.val) A) :
    AnalyticAt ℂ (fun B : Lie[hG] => Vpot (aC S) hG U J H D
      (fun X => D X - retainedConstraintQuadratic ΩD U X X) Δ B.val) A :=
  retainedPotential_Vpot_analytic_of_corrections hG U J H D _ Δ hD
    (hD.sub ((retainedConstraintQuadratic_analytic ΩD U A.val).comp ((lieForms hG).subtypeL.analyticAt A)))

private theorem retainedPotential_Vpot_order (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg) (J : Forms)
    (hU : ∀ i x, U i x ∈ G.complexified) (H : Rows[ΩD] →ₗ[ℂ] Forms)
    (hH : ∀ ν i x, H ν i x ∈ G.lieC) (D : Forms → Rows[ΩD]) (Δ : Module.End ℂ Forms)
    (hD : Order (fun A : Lie[hG] => D A.val) 2)
    (hD₃ : Order (fun A : Lie[hG] => D A.val - retainedConstraintQuadratic ΩD U A.val A.val) 3) :
    Order (fun A : Lie[hG] => Vpot (aC S) hG U J H D
      (fun X => D X - retainedConstraintQuadratic ΩD U X X) Δ A.val) 3 := by
  let HL := H.toContinuousLinearMap
  let DL := LinearMap.toContinuousLinearMap (Δ : Forms →ₗ[ℂ] Forms)
  let P := pairL (N := N) (n := SequenceAverages.N0 S) (aC S)
  let JP : Forms →L[ℂ] ℂ := P.flip J
  let c : ℂ →L[ℂ] ℂ := (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ ℂ
  let T (A : Lie[hG]) : Lie[hG] := ⟨A.val - H (D A.val),
    (lieForms hG).sub_mem A.property (hH (D A.val))⟩
  have hI := retainedPotential_id_order (S := S) hG
  have hHD : Order (fun A : Lie[hG] => H (D A.val)) 2 := hD.clm HL (norm_nonneg HL) HL.le_opNorm
  have hH₃ := hD₃.clm HL (norm_nonneg HL) HL.le_opNorm
  have hΔ : Order (fun A : Lie[hG] => Δ (H (D A.val))) 2 := hHD.clm DL (norm_nonneg DL) DL.le_opNorm
  have h₁ := (hH₃.clm JP (norm_nonneg JP) JP.le_opNorm).neg
  have h₂ := (hI.bilin hΔ (fun A B => P A B) (norm_nonneg P) P.le_opNorm₂).neg
  have h₃ := ((hHD.bilin hΔ (fun A B => P A B) (norm_nonneg P) P.le_opNorm₂).clm c
    (norm_nonneg c) c.le_opNorm).of_succ
  obtain ⟨⟨K,r,hK,hr,hT⟩,-,-⟩ := retainedPotential_T_orders hG H D hD
  have hT' (A : Lie[hG]) (hA : ‖A‖ < r) : ‖T A‖ ≤ K * ‖A‖ := by
    rw [← Submodule.norm_coe (T A)]
    change ‖A.val - H (D A.val)‖ ≤ K * ‖A‖
    simpa only [pow_one] using hT A hA
  have h₄ := (order_V0_lie (aC S) hG (aC_ne S) U hU).comp hK hr hT'
  have h := ((h₁.add h₂).add h₃).add h₄
  change Order (fun A : Lie[hG] =>
    -pair1 (aC S) (H (D A.val - retainedConstraintQuadratic ΩD U A.val A.val)) J +
      -pair1 (aC S) A.val (Δ (H (D A.val))) +
      1 / 2 * pair1 (aC S) (H (D A.val)) (Δ (H (D A.val))) +
      V0 (aC S) hG U (A.val - H (D A.val))) 3 at h
  simpa only [Vpot,sub_eq_add_neg] using h

/-- The potential proposition needs only the small fixed-point equation,
its quadratic size, and the analytic relative-average chart. -/
theorem retained_potentials_of_fixedPoint (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg) (J : Forms)
    (hU : ∀ i x, U i x ∈ G.complexified) (H : Rows[ΩD] →ₗ[ℂ] Forms) (hH : ∀ ν i x, H ν i x ∈ G.lieC)
    (D : Forms → Rows[ΩD]) {a₃ C₅ δ c₄ η C₂ C₃ C_Q C_K : ℝ} (ha₃ : 0 < a₃) (hC₅ : 0 ≤ C₅)
    (hδ : 0 ≤ δ) (hc₄ : 0 < c₄) (hC₃ : 0 ≤ C₃)
    (hC : RetainedConstraintRemainderAt ΩD U δ c₄ η C₂ C₃ C_Q C_K)
    (hD : AnalyticOnNhd ℂ (fun A : Lie[hG] => D A.val) {A | V[A.val] < a₃})
    (hD₀ : ∀ A : Lie[hG], V[A.val] < a₃ →
      retainedLinearisingLayerNorm ΩD (fun _ => 1) (D A.val) ≤ C₅ * V[A.val]^2 ∧
      D A.val = retainedConstraintRemainder ΩD U (A.val - H (D A.val))) :
    ∀ Δ : Module.End ℂ Forms, RetainedPotentialProperties hG a₃
      (fun A : Lie[hG] => Vpot (aC S) hG U J H D
        (fun X => D X - retainedConstraintQuadratic ΩD U X X) Δ A.val) := by
  have hD₂ : Order (fun A : Lie[hG] => D A.val) 2 :=
    retainedPotential_D_order hG ΩD D hC₅ ha₃ (fun A hA => (hD₀ A hA).1)
  have hCubic := retainedConstraintCubic_order ΩD hδ hc₄ hC₃ hC
  have hD₃ := retainedPotential_D3_order hG ΩD U H D ha₃ hD₂ (fun A hA => (hD₀ A hA).2) hCubic hC.quadratic_symmetric
  intro Δ
  refine retainedPotential_properties_of_order hG ha₃ ?_
    (retainedPotential_Vpot_order hG ΩD U J hU H hH D Δ hD₂ hD₃)
  intro A hA
  exact retainedPotential_Vpot_analytic hG ΩD U J H D Δ (hD A hA)

/-- The actual two potentials of a regular retained Landau pair. -/
theorem retained_potentials (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg) (X J : Forms)
    {a₃ δ₂ C₅ δ c₄ η C₂ C₃ C_Q C_K : ℝ} (D : Forms → Rows[ΩD]) (ha₃ : 0 < a₃) (hC₅ : 0 ≤ C₅)
    (hδ : 0 ≤ δ) (hc₄ : 0 < c₄) (hC₃ : 0 ≤ C₃)
    (hLinear : RetainedLinearisingAt hG ΩD U X J a₃ δ₂ C₅ D)
    (hU : ∀ i x, U i x ∈ G.complexified) (hX : ∀ i x, X i x ∈ G.lieC)
    (hC : RetainedConstraintRemainderAt ΩD (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) δ c₄ η C₂ C₃ C_Q C_K) :
    RetainedPotentialsAt hG ΩD U X J a₃ D := by
  let Y := truncD S (S.ef ⁻¹' ΩD) X
  let V := AverageHolo.moveC U Y
  let H := retainedLinearisingHpi hG ΩD V J
  have hY (i : Fin 4) (x : Site (SequenceAverages.N0 S)) : Y i x ∈ G.lieC := by
    by_cases hx : x ∈ SFBounds.nearD S (S.ef ⁻¹' ΩD)
    · rw [show Y i x = X i x from SFBounds.truncD_of_mem hx]; exact hX i x
    · rw [show Y i x = 0 from SFBounds.truncD_of_not_mem hx]; exact (GaugeGroup.lieCSubmodule hG).zero_mem
  have hV_eq : expMul 1 Y U = V := by
    funext i x
    simp [expMul,V,AverageHolo.moveC]
  have hV : ∀ i x, V i x ∈ G.complexified := by
    rw [← hV_eq]
    exact expMul_mem 1 hG hU hY
  have hDA : AnalyticOnNhd ℂ (fun A : Lie[hG] => D A.val) {A | V[A.val] < a₃} := by
    intro A hA
    change V[A.val] < a₃ at hA
    exact (hLinear.2.1 A.val hA.le).comp ((lieForms hG).subtypeL.analyticAt A)
  have hD₀ (A : Lie[hG]) (hA : V[A.val] < a₃) :
      retainedLinearisingLayerNorm ΩD (fun _ => 1) (D A.val) ≤ C₅ * V[A.val]^2 ∧
      D A.val = retainedConstraintRemainder ΩD V (A.val - H (D A.val)) := by
    have h := hLinear.1 A.val A.property hA.le
    exact ⟨h.2.2.2.2.2.1,h.2.2.1⟩
  have h := retained_potentials_of_fixedPoint hG ΩD V J hV H (retainedLinearisingHpi_mem hG ΩD V J) D
    ha₃ hC₅ hδ hc₄ hC₃ hC hDA hD₀
  exact ⟨h (hessLin (aC S) hG (aC_ne S) V),
    h (hessLin (aC S) hG (aC_ne S) V - dirichletDeltaPi S hG (retainedFunctionalData ΩD V J))⟩

end

end CoreLean.WalkLocal
