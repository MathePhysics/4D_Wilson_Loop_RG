module

public import CoreLean.RetainedDivergenceFixedMapAssembly
public import CoreLean.RetainedDivergenceFixedGreenAnalytic

@[expose] public section

/-! The physical two fixed maps at the retained divergence entry. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators BlockFormDirichlet
  PairConcrete SmallFieldBlocks SFBounds Filter Topology
open scoped Classical Matrix.Norms.L2Operator Topology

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
local notation "Chart" => Forms × Tensors × Scalars × Forms
local notation "Source" => Tensors × Scalars × Forms
local notation "LogU" => (fun W : Matˣ => LogM (W : Mat))

/-- The uniquely bounded fixed fields belong to the physical chart
and are holomorphic in the pair and the prescribed lift. -/
theorem retainedDivergence_fixed_maps_at (hG : G.LieInput) (ΩD : Set Torus)
    (U : Cfg) (X : Forms) (K : Tensors) (ψ : Scalars) (p : Forms)
    (D : Chart × Forms → Rows[ΩD]) {δ Bg θ Bd κRef γb CT α₁ β γ CQ a' a₄ C₄ : ℝ}
    (hδ : 0 ≤ δ) (hθ : 0 ≤ θ) (hBd : 0 ≤ Bd) (hγ : 0 ≤ γ) (hC₄ : 0 ≤ C₄)
    (ha₄ : 0 < a₄) (ha₄₁ : a₄ ≤ 1) (hRadius : 4 * a₄ ≤ a')
    (hCap : 16 * (Bd * C₄) * a₄ ≤ 1)
    (hOps : RetainedDivergenceOperatorsAt hG ΩD U X K ψ p δ Bg θ Bd κRef γb CT α₁ β γ CQ) :
    let q₀ : Chart := (X,K,ψ,p)
    let W := S.ef ⁻¹' ΩD
    let V (q : Chart) := AverageHolo.moveC U (truncD S W q.1)
    let J (q : Chart) := landauDivergenceCurrent (V q) q.2.1 q.2.2.1 q.2.2.2
    let P := piF1 hG W
    let n := landauFieldNorm (V q₀) (fun _ => 1)
    let nr := retainedDivergenceFixedResponse (V q₀) β
    let ns := retainedDivergenceOperatorSourceNorm (V q₀) (fun _ => 1) β
    let C := Bd * C₄
    let C_F := 3 * Bd + Bd^2 * retainedAverageWeightLoss S δ ^ 2
    let C_R := C_F + 2 * C * (2 * a₄ * (C_F + C) + 1)
    let N₀ (z : Chart × Lie[hG]) :=
      retainedPotentialGradient hG
        (fun A => retainedPotential hG ΩD (V z.1) (J z.1) (fun W => D (z.1,W)) A.val) z.2
    let N₁ (z : Chart × Lie[hG]) :=
      retainedPotentialGradient hG
        (fun A => retainedPotentialPi hG ΩD (V z.1) (J z.1) (fun W => D (z.1,W)) A.val) z.2
    RetainedPairDivergenceWitness G (V q₀) (J q₀) β γ K ψ p →
    (∀ f : Scalars, AnalyticAt ℂ (fun q => RsD S hG (fun _ => True) LogU (V q) 1 W f) q₀) →
    (∀ A : Forms, AnalyticAt ℂ (fun q => Qseq S (fun _ => True) LogU (V q) A) q₀) →
    (∀ A : Forms, P A = A → ∀ c : retainedLayerBonds S ΩD, Qseq S (fun _ => True) LogU (V q₀) A c.val ∈ G.lieC) →
    (∀ A : Lie[hG], n A.val ≤ 4 * a₄ → AnalyticAt ℂ N₀ (q₀,A) ∧ AnalyticAt ℂ N₁ (q₀,A)) →
    (∀ A : Lie[hG], n A.val ≤ a' →
      ∃ s₀ s₁ : Source,
        P (N₀ (q₀,A)) = P (landauDivergenceCurrent (V q₀) s₀.1 s₀.2.1 s₀.2.2) ∧
        P (N₁ (q₀,A)) = P (landauDivergenceCurrent (V q₀) s₁.1 s₁.2.1 s₁.2.2) ∧
        ns s₀.1 s₀.2.1 s₀.2.2 ≤ C₄ * n A.val^2 ∧ ns s₁.1 s₁.2.1 s₁.2.2 ≤ C₄ * n A.val^2) →
    C_F * γ ≤ a₄ / 4 →
    ∃ F₀ F₁ : Chart × Lie[hG] → Forms,
      ∀ A : Lie[hG], n A.val ≤ a₄ →
        let z := (q₀,A)
        let Φ₀ := retainedDivergenceFixedMapZero hG ΩD (V q₀) (J q₀) (fun W => D (q₀,W)) A
        let Φ₁ := retainedDivergenceFixedMapOne hG ΩD (V q₀) (J q₀) (fun W => D (q₀,W)) A
        RetainedDivergenceFixedOnBall hG (V q₀) a₄ Φ₀ (F₀ z) ∧
        RetainedDivergenceFixedOnBall hG (V q₀) a₄ Φ₁ (F₁ z) ∧
        AnalyticAt ℂ F₀ z ∧ AnalyticAt ℂ F₁ z ∧
        (∀ᶠ q in 𝓝 z, retainedDivergenceFixedMapZero hG ΩD (V q.1) (J q.1) (fun W => D (q.1,W))
          q.2 (retainedLieProjection hG (F₀ q)) = F₀ q) ∧
        (∀ᶠ q in 𝓝 z, retainedDivergenceFixedMapOne hG ΩD (V q.1) (J q.1) (fun W => D (q.1,W))
          q.2 (retainedLieProjection hG (F₁ q)) = F₁ q) ∧
        retainedLinearisingAverage ΩD (V q₀) (F₀ z) = 0 ∧
        nr (F₀ z) ≤ C_R * (γ + n A.val^2) ∧ nr (F₁ z) ≤ C_R * (γ + n A.val^2) := by
  intro q₀ W V J P n nr ns C C_F C_R N₀ N₁ hWit hRs hQA hQ hN hS hSmall
  let G₀ (q : Chart) := retainedSecondProjectedGreen hG ΩD (V q) (J q)
  let G₁ (q : Chart) := retainedFluctuationCovariance hG ΩD (V q) (J q)
  let Δ (q : Chart) := dirichletDelta2 hG ΩD (V q) (J q)
  have hB : RetainedPairBlockInverse hG ΩD (V q₀) (dirichletGc hG ΩD (V q₀) (J q₀)) θ _ :=
    hOps.1.1.2.1.2.2.2.1
  have hV (i : Fin 4) (x : Site (SequenceAverages.N0 S)) :
      AnalyticAt ℂ (fun q => (V q i x : Mat)) q₀ := by
    have h := BlockFormDirichlet.LayerBump.truncated_moveC_analyticAt S W U X i x
    exact h.fun_comp_of_eq (analyticAt_fst : AnalyticAt ℂ (Prod.fst : Chart → Forms) q₀) rfl
  obtain ⟨hG₀,hG₁⟩ := retainedDivergence_fixed_greens_analytic hG ΩD (V := V) (J := J)
    hV hQA hRs (fun A => (hOps.1.2.1 A).2.2.1) (fun A => (hOps.1.2.1 A).2.2.2)
    (fun ν => (hOps.1.2.2 ν).2.1) hB
  have hJ : AnalyticAt ℂ J q₀ := retained_divergence_operator_current_analytic U W X K ψ p
  have hGS₀ (q : Chart) (A : Forms) : G₀ q A ∈ lieForms hG := by
    have h := (retainedDivergence_projected_green_support hG ΩD (V q) (J q) A).1
    rw [show G₀ q A = P (G₀ q A) from h.symm]
    exact QLieC.piF1_mem hG _ _
  have hGS₁ (q : Chart) (A : Forms) : G₁ q A ∈ lieForms hG := by
    have h := (retainedDivergence_projected_green_support hG ΩD (V q) (J q) A).2.2.1
    rw [show G₁ q A = P (G₁ q A) from h.symm]
    exact QLieC.piF1_mem hG _ _
  have hSrc (A : Lie[hG]) (hA : n A.val ≤ a') :
      ∃ (K₀ K₁ : Tensors) (ψ₀ ψ₁ : Scalars) (p₀ p₁ : Forms),
        P (N₀ (q₀,A)) = P (landauDivergenceCurrent (V q₀) K₀ ψ₀ p₀) ∧
        P (N₁ (q₀,A)) = P (landauDivergenceCurrent (V q₀) K₁ ψ₁ p₁) ∧
        ns K₀ ψ₀ p₀ ≤ C₄ * n A.val^2 ∧ ns K₁ ψ₁ p₁ ≤ C₄ * n A.val^2 := by
    obtain ⟨s₀,s₁,he₀,he₁,hb₀,hb₁⟩ := hS A hA
    exact ⟨s₀.1,s₁.1,s₀.2.1,s₁.2.1,s₀.2.2,s₁.2.2,he₀,he₁,hb₀,hb₁⟩
  have hResp (B : Lie[hG]) (hB : n B.val ≤ a₄) :=
    retainedDivergence_fixed_response_inputs hG ΩD U X K ψ p (fun W => D (q₀,W))
      hδ hθ hBd hγ ha₄₁ hRadius hOps hWit hSrc B hB
  have hC : 0 ≤ C := mul_nonneg hBd hC₄
  have hCF : 0 ≤ C_F := by dsimp only [C_F]; positivity
  have hB₀ : n (0 : Forms) ≤ a₄ := by
    have h := retainedDivergenceFixedFieldEquiv_norm hG (V q₀) (0 : Lie[hG])
    rw [map_zero,norm_zero] at h
    exact h.symm.trans_le ha₄.le
  have hQuad := (hResp (0 : Lie[hG]) hB₀).1
  obtain ⟨F₀,hF₀⟩ := retainedDivergence_fixed_map_assembly hG (V q₀) q₀ G₀ Δ J N₀
    hγ ha₄ hC hCF hCap hSmall hGS₀ hG₀ (fun A => (hOps.1.2.1 A).2.1) hJ
    (fun A hA => (hN A hA).1) (fun A hA => (hQuad A hA).1)
    (fun B hB => (hResp B hB).2.1)
  obtain ⟨F₁,hF₁⟩ := retainedDivergence_fixed_map_assembly hG (V q₀) q₀ G₁ (fun _ => 0) J N₁
    hγ ha₄ hC hCF hCap hSmall hGS₁ hG₁ (fun _ => analyticAt_const) hJ
    (fun A hA => (hN A hA).2) (fun A hA => (hQuad A hA).2)
    (fun B hB => by simpa only [LinearMap.zero_apply,zero_sub] using (hResp B hB).2.2)
  refine ⟨F₀,F₁,?_⟩
  intro A hA z Φ₀ Φ₁
  obtain ⟨h₀,hO₀,hE₀,hBound₀⟩ := hF₀ A hA
  obtain ⟨h₁,hO₁,hE₁,hBound₁⟩ := hF₁ A hA
  have he₁ (q : Chart × Lie[hG]) (B : Lie[hG]) :
      -G₁ q.1 (J q.1) + G₁ q.1 ((0 : Module.End ℂ Forms) q.2.val) -
          G₁ q.1 (N₁ (q.1,B + q.2)) =
        retainedDivergenceFixedMapOne hG ΩD (V q.1) (J q.1) (fun W => D (q.1,W)) q.2 B := by
    rw [LinearMap.zero_apply,map_zero,add_zero]
    rfl
  have hΦ₁ : (fun B : Lie[hG] => -G₁ q₀ (J q₀) + G₁ q₀ ((0 : Module.End ℂ Forms) A.val) -
      G₁ q₀ (N₁ (q₀,B + A))) = Φ₁ := funext (he₁ (q₀,A))
  have h₁' : RetainedDivergenceFixedOnBall hG (V q₀) a₄ Φ₁ (F₁ z) := hΦ₁ ▸ h₁
  have hE₁' := hE₁.mono fun q hq => (he₁ q (retainedLieProjection hG (F₁ q))).symm.trans hq
  have hZero : retainedLinearisingAverage ΩD (V q₀) (F₀ (q₀,A)) = 0 := by
    have hFix := h₀.2.2.2.2.2
    rw [← hFix]
    let B := retainedLieProjection hG (F₀ (q₀,A))
    change retainedLinearisingAverage ΩD (V q₀)
      (-G₀ q₀ (J q₀) + G₀ q₀ (Δ q₀ A.val) - G₀ q₀ (N₀ (q₀,B + A))) = _
    simp only [map_sub,map_add,map_neg,
      retainedDivergence_projected_green_Q_zero hG ΩD (V q₀) (J q₀) hB.unit hQ,
      G₀,neg_zero,add_zero,sub_zero]
  exact ⟨h₀,h₁',hO₀,hO₁,hE₀,hE₁',hZero,hBound₀,hBound₁⟩

end

end CoreLean.WalkLocal
