module

public import CoreLean.RetainedDivergenceFixedProjectedResponse

@[expose] public section

/-! The two actual fixed maps with the quadratic source estimates. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete SmallFieldBlocks SFBounds
  BlockFormDirichlet
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Tensors" => Form2 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG

theorem retainedDivergence_fixed_green_map (hG : G.LieInput) (V : Cfg)
    (F : Module.End ℂ Forms) (hF : ∀ A, F A ∈ lieForms hG)
    (N : Lie[hG] → Forms) (P : Forms) (B : Lie[hG]) {β γ a C C_F : ℝ}
    (hγ : 0 ≤ γ) (ha : 0 < a) (hC : 0 ≤ C) (hCF : 0 ≤ C_F)
    (hCap : 16 * C * a ≤ 1)
    (hN : AnalyticOnNhd ℂ N {A | landauFieldNorm V (fun _ => 1) A.val ≤ 4 * a})
    (hQuad : ∀ A : Lie[hG], landauFieldNorm V (fun _ => 1) A.val ≤ 4 * a →
      retainedDivergenceFixedResponse V β (F (N A)) ≤ C * landauFieldNorm V (fun _ => 1) A.val^2)
    (hP : retainedDivergenceFixedResponse V β (F P) ≤ C_F * γ) (hSmall : C_F * γ ≤ a / 4)
    (hB : landauFieldNorm V (fun _ => 1) B.val ≤ a) :
    ∃ W : Lie[hG],
      RetainedDivergenceFixedOnBall hG V a (fun A => F P - F (N (A + B))) W.val ∧
      retainedDivergenceFixedResponse V β W.val ≤
        (C_F + 2 * C * (2 * a * (C_F + C) + 1)) * (γ + landauFieldNorm V (fun _ => 1) B.val^2) := by
  let FL := LinearMap.toContinuousLinearMap (F : Forms →ₗ[ℂ] Forms)
  let f (A : Lie[hG]) : Lie[hG] := ⟨F (N A),hF _⟩
  let f₀ : Lie[hG] := ⟨F P,hF _⟩
  have hAf : AnalyticOnNhd ℂ f {A | landauFieldNorm V (fun _ => 1) A.val ≤ 4 * a} := by
    intro A hA
    have hEq : f = fun B => retainedLieProjection hG (F (N B)) := by
      funext B
      exact (retainedLieProjection_self hG (f B)).symm
    rw [hEq]
    exact ((retainedLieProjection hG).analyticAt _).comp
      (f := fun B : Lie[hG] => F (N B)) ((FL.analyticAt _).comp (hN A hA))
  exact retainedDivergence_bounded_fixed_response hG V f f₀ B hγ ha hC hCF hCap hAf hQuad hP hSmall hB

/-- Bounds for the nonlinear terms and forcing of both physical maps. -/
theorem retainedDivergence_fixed_response_inputs (hG : G.LieInput) (ΩD : Set Torus)
    (U : Cfg) (X : Forms) (K : Tensors) (ψ : Scalars) (p : Forms) (D : Forms → Rows[ΩD])
    {δ Bg θ Bd κ γb CT α₁ β γ CQ a' a₄ C₄ : ℝ}
    (hδ : 0 ≤ δ) (hθ : 0 ≤ θ) (hBd : 0 ≤ Bd) (hγ : 0 ≤ γ) (ha₄₁ : a₄ ≤ 1) (hRadius : 4 * a₄ ≤ a')
    (hOps : RetainedDivergenceOperatorsAt hG ΩD U X K ψ p δ Bg θ Bd κ γb CT α₁ β γ CQ) :
    let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
    let J := landauDivergenceCurrent V K ψ p
    let P := piF1 hG (S.ef ⁻¹' ΩD)
    let N₀ (A : Lie[hG]) := retainedPotentialGradient hG (fun B : Lie[hG] => retainedPotential hG ΩD V J D B.val) A
    let N₁ (A : Lie[hG]) := retainedPotentialGradient hG (fun B : Lie[hG] => retainedPotentialPi hG ΩD V J D B.val) A
    let n := landauFieldNorm V (fun _ => 1)
    let E := retainedAverageWeightLoss S δ
    let C_F := 3 * Bd + Bd^2 * E^2
    let C := Bd * C₄
    let F₀ := retainedSecondProjectedGreen hG ΩD V J
    let F₁ := retainedFluctuationCovariance hG ΩD V J
    let Δ₂ := dirichletDelta2 hG ΩD V J
    let nr := retainedDivergenceFixedResponse V β
    RetainedPairDivergenceWitness G V J β γ K ψ p →
    (∀ A : Lie[hG], n A.val ≤ a' →
      ∃ (K₀ K₁ : Tensors) (ψ₀ ψ₁ : Scalars) (p₀ p₁ : Forms),
        P (N₀ A) = P (landauDivergenceCurrent V K₀ ψ₀ p₀) ∧
        P (N₁ A) = P (landauDivergenceCurrent V K₁ ψ₁ p₁) ∧
        retainedDivergenceOperatorSourceNorm V (fun _ => 1) β K₀ ψ₀ p₀ ≤ C₄ * n A.val^2 ∧
        retainedDivergenceOperatorSourceNorm V (fun _ => 1) β K₁ ψ₁ p₁ ≤ C₄ * n A.val^2) →
    ∀ B : Lie[hG], n B.val ≤ a₄ →
      (∀ A : Lie[hG], n A.val ≤ 4 * a₄ →
        nr (F₀ (N₀ A)) ≤ C * n A.val^2 ∧ nr (F₁ (N₁ A)) ≤ C * n A.val^2) ∧
      nr (F₀ (Δ₂ B.val - J)) ≤ C_F * γ ∧ nr (F₁ (-J)) ≤ C_F * γ := by
  intro V J P N₀ N₁ n E C_F C F₀ F₁ Δ₂ nr hWit hSrc B hB

  have hQuad (A : Lie[hG]) (hA : n A.val ≤ 4 * a₄) :
      nr (F₀ (N₀ A)) ≤ C * n A.val^2 ∧ nr (F₁ (N₁ A)) ≤ C * n A.val^2 := by
    obtain ⟨K₀,K₁,ψ₀,ψ₁,p₀,p₁,hN₀,hN₁,hK₀,hK₁⟩ := hSrc A (hA.trans hRadius)
    have h := retainedDivergence_projected_response_of_sources hG ΩD U X K ψ p hθ hOps
    exact ⟨((h F₀ (by exact List.mem_cons.2 (Or.inl rfl)) (N₀ A) K₀ ψ₀ p₀ hN₀).trans
        (mul_le_mul_of_nonneg_left hK₀ hBd)).trans_eq (by dsimp only [C]; ring),
      ((h F₁ (by exact List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inl rfl)))) (N₁ A) K₁ ψ₁ p₁ hN₁).trans
        (mul_le_mul_of_nonneg_left hK₁ hBd)).trans_eq (by dsimp only [C]; ring)⟩
  have hJ := retainedDivergence_projected_current_response hG ΩD U X K ψ p hθ hBd hOps hWit
  have hJ₀ : nr (F₀ J) ≤ 3 * Bd * γ := hJ _ (by exact List.mem_cons.2 (Or.inl rfl))
  have hJ₁ : nr (F₁ J) ≤ 3 * Bd * γ := hJ _ (by exact List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inl rfl))))
  have hΔ₂ : landauValueNorm (fun _ => 1) (-3) (Δ₂ B.val) ≤ Bd * E^2 * γ := by
    have h := hOps.1.1.2.2.2.2 (fun _ => 1) (retainedLinearisingWeight_one (δ / 8) (by positivity)) B.val
    have hOne : landauValueNorm (fun _ => 1) (-1) B.val ≤ 1 :=
      (le_max_left _ _).trans (hB.trans ha₄₁)
    exact h.trans ((mul_le_mul_of_nonneg_left hOne (by positivity : 0 ≤ Bd * E^2 * γ)).trans_eq (mul_one _))
  have hΔresp : nr (F₀ (Δ₂ B.val)) ≤ Bd^2 * E^2 * γ := by
    have hS : landauDivergenceCurrent V 0 0 (Δ₂ B.val) = Δ₂ B.val := by
      funext i x
      simp [landauDivergenceCurrent,Ds2,Dbw,D0,Dfw,Ad]
    have h := retainedDivergence_projected_response_of_sources hG ΩD U X K ψ p hθ hOps F₀
      (by exact List.mem_cons.2 (Or.inl rfl)) (Δ₂ B.val) 0 0 (Δ₂ B.val) (by rw [hS])
    have hZero : retainedDivergenceOperatorSourceNorm V (fun _ => 1) β 0 0 (Δ₂ B.val) =
        landauValueNorm (fun _ => 1) (-3) (Δ₂ B.val) := by
      simp only [retainedDivergenceOperatorSourceNorm]
      rw [show (fun i : Fin 4 × Fin 4 => (0 : Tensors) i.1 i.2) = 0 from rfl,
        show (fun _ : Unit => (0 : Scalars)) = 0 from rfl]
      rw [retainedFixed_holder_zero,retainedFixed_holder_zero,zero_add,zero_add]
    rw [hZero] at h
    exact (h.trans (mul_le_mul_of_nonneg_left hΔ₂ hBd)).trans_eq (by ring)
  have hForce₀ : nr (F₀ (Δ₂ B.val - J)) ≤ C_F * γ := by
    rw [map_sub]
    exact ((retained_divergence_response_norm_sub_le V _ (fun _ => zero_lt_one) β _ _).trans
      (add_le_add hΔresp hJ₀)).trans_eq (by dsimp only [C_F]; ring)
  have hForce₁ : nr (F₁ (-J)) ≤ C_F * γ := by
    rw [map_neg]
    change retainedDivergenceFixedResponse V β (-(F₁ J)) ≤ C_F * γ
    rw [retainedDivergenceFixedResponse_neg]
    exact hJ₁.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity : 0 ≤ Bd^2 * E^2)) hγ)
  exact ⟨hQuad,hForce₀,hForce₁⟩

/-- The actual two maps have unique fixed points on the physical small
ball with their order-star and first-difference Hölder bound. -/
theorem retainedDivergence_fixed_bounded_at (hG : G.LieInput) (ΩD : Set Torus)
    (U : Cfg) (X : Forms) (K : Tensors) (ψ : Scalars) (p : Forms) (D : Forms → Rows[ΩD])
    {δ Bg θ Bd κ γb CT α₁ β γ CQ a₃ a' a₄ C₄ : ℝ}
    (hδ : 0 ≤ δ) (hθ : 0 ≤ θ) (hBd : 0 ≤ Bd) (hγ : 0 ≤ γ) (hC₄ : 0 ≤ C₄)
    (ha₄ : 0 < a₄) (ha₄₁ : a₄ ≤ 1) (hRadius : 4 * a₄ ≤ a') (ha' : a' < a₃)
    (hCap : 16 * (Bd * C₄) * a₄ ≤ 1)
    (hOps : RetainedDivergenceOperatorsAt hG ΩD U X K ψ p δ Bg θ Bd κ γb CT α₁ β γ CQ) :
    let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
    let J := landauDivergenceCurrent V K ψ p
    let P := piF1 hG (S.ef ⁻¹' ΩD)
    let N₀ (A : Lie[hG]) := retainedPotentialGradient hG (fun B : Lie[hG] => retainedPotential hG ΩD V J D B.val) A
    let N₁ (A : Lie[hG]) := retainedPotentialGradient hG (fun B : Lie[hG] => retainedPotentialPi hG ΩD V J D B.val) A
    let n := landauFieldNorm V (fun _ => 1)
    let E := retainedAverageWeightLoss S δ
    let C_F := 3 * Bd + Bd^2 * E^2
    let C := Bd * C₄
    let C₆ := C_F + 2 * C * (2 * a₄ * (C_F + C) + 1)
    RetainedPairDivergenceWitness G V J β γ K ψ p →
    RetainedPotentialsAt hG ΩD U X J a₃ D →
    (∀ A : Lie[hG], n A.val ≤ a' →
      ∃ (K₀ K₁ : Tensors) (ψ₀ ψ₁ : Scalars) (p₀ p₁ : Forms),
        P (N₀ A) = P (landauDivergenceCurrent V K₀ ψ₀ p₀) ∧
        P (N₁ A) = P (landauDivergenceCurrent V K₁ ψ₁ p₁) ∧
        retainedDivergenceOperatorSourceNorm V (fun _ => 1) β K₀ ψ₀ p₀ ≤ C₄ * n A.val^2 ∧
        retainedDivergenceOperatorSourceNorm V (fun _ => 1) β K₁ ψ₁ p₁ ≤ C₄ * n A.val^2) →
    C_F * γ ≤ a₄ / 4 →
    ∀ B : Lie[hG], n B.val ≤ a₄ →
      ∃ W₀ W₁ : Lie[hG],
        RetainedDivergenceFixedOnBall hG V a₄ (retainedDivergenceFixedMapZero hG ΩD V J D B) W₀.val ∧
        RetainedDivergenceFixedOnBall hG V a₄ (retainedDivergenceFixedMapOne hG ΩD V J D B) W₁.val ∧
        retainedDivergenceFixedResponse V β W₀.val ≤ C₆ * (γ + n B.val^2) ∧
        retainedDivergenceFixedResponse V β W₁.val ≤ C₆ * (γ + n B.val^2) := by
  intro V J P N₀ N₁ n E C_F C C₆ hWit hPot hSrc hSmall B hB
  let F₀ := retainedSecondProjectedGreen hG ΩD V J
  let F₁ := retainedFluctuationCovariance hG ΩD V J
  let Δ₂ := dirichletDelta2 hG ΩD V J
  let nr := retainedDivergenceFixedResponse V β
  have hE : 0 ≤ E := by dsimp only [E,retainedAverageWeightLoss]; positivity
  have hCF : 0 ≤ C_F := by dsimp only [C_F]; positivity
  have hC : 0 ≤ C := mul_nonneg hBd hC₄
  have hF₀ (A : Forms) : F₀ A ∈ lieForms hG := by
    have h := (retainedDivergence_projected_green_support hG ΩD V J A).1
    rw [← h]
    exact QLieC.piF1_mem hG _ _
  have hF₁ (A : Forms) : F₁ A ∈ lieForms hG := by
    have h := (retainedDivergence_projected_green_support hG ΩD V J A).2.2.1
    rw [← h]
    exact QLieC.piF1_mem hG _ _
  have hA₀ : AnalyticOnNhd ℂ N₀ {A | n A.val ≤ 4 * a₄} := by
    intro A hA
    exact hPot.1.2.1 A ((le_max_left _ _).trans_lt ((hA.trans hRadius).trans_lt ha'))
  have hA₁ : AnalyticOnNhd ℂ N₁ {A | n A.val ≤ 4 * a₄} := by
    intro A hA
    exact hPot.2.2.1 A ((le_max_left _ _).trans_lt ((hA.trans hRadius).trans_lt ha'))
  obtain ⟨hQuad,hForce₀,hForce₁⟩ :=
    retainedDivergence_fixed_response_inputs hG ΩD U X K ψ p D hδ hθ hBd hγ ha₄₁ hRadius hOps hWit hSrc B hB
  obtain ⟨W₀,hW₀,hW₀b⟩ := retainedDivergence_fixed_green_map hG V F₀ hF₀ N₀ (Δ₂ B.val - J) B
    hγ ha₄ hC hCF hCap hA₀ (fun A hA => (hQuad A hA).1) hForce₀ hSmall hB
  obtain ⟨W₁,hW₁,hW₁b⟩ := retainedDivergence_fixed_green_map hG V F₁ hF₁ N₁ (-J) B
    hγ ha₄ hC hCF hCap hA₁ (fun A hA => (hQuad A hA).2) hForce₁ hSmall hB
  have hEq₀ : retainedDivergenceFixedMapZero hG ΩD V J D B = fun A => F₀ (Δ₂ B.val - J) - F₀ (N₀ (A + B)) := by
    funext A
    change -F₀ J + F₀ (Δ₂ B.val) - F₀ (N₀ (A + B)) = _
    rw [map_sub F₀]
    abel
  have hEq₁ : retainedDivergenceFixedMapOne hG ΩD V J D B = fun A => F₁ (-J) - F₁ (N₁ (A + B)) := by
    funext A
    change -F₁ J - F₁ (N₁ (A + B)) = _
    rw [map_neg F₁]
  refine ⟨W₀,W₁,?_,?_,hW₀b,hW₁b⟩
  · rw [hEq₀]; exact hW₀
  · rw [hEq₁]; exact hW₁

end

end CoreLean.WalkLocal
