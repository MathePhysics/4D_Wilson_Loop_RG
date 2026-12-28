module

public import CoreLean.RemBracketHolo
public import CoreLean.RemLocalFamilies
public import CoreLean.RemRowsSmall

@[expose] public section

/-! # `𝐏^{(n)}` is holomorphic at a point of the ball

`lem:remainder-local`(i), proof: "both sides are holomorphic for `g‖A‖_∞ < r_*` by `eq:fluctuation-remainder`". By
`fluctRemainder_eq_bracket`, `𝐏^{(n)}(g; A) = Σ_rJ_r(A) + g⁻²·gBracket(B)` at `B = C(gA)`. The bracket consists of
`ℓ(hD̃₃(B))`, the bilinear terms in `B` and `hD̃(B)`, which are holomorphic where `hD̃` is (`‖B‖ < a₇`, `hD_analyticOn`;
`hD̃₃ = hD̃ − ` its second-order part, `secondPart_comp_hD`), `𝖶(ΛB')`, the gauge-fixing term `Σ_yG_y(A)`
(`sum_gaugeY`), and the quadratic form `𝐆^{(2)}(B)`. So `𝐏^{(n)}` is holomorphic at `A₀` with `‖C(gA₀)‖ < a₇` where `𝖶`
is holomorphic at `ΛB'(gA₀)` and the terms `G_y` and the sum `Σ_rJ_r` are holomorphic at `A₀`.
* `fluctRemainder_analyticAt_of`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

open Classical in
/-- **`𝐏^{(n)}` is holomorphic at `A₀`** with `‖C(gA₀)‖ < a₇`, where `𝖶` is holomorphic at `ΛB'(gA₀)` and the
gauge-fixing terms and the sum of the Jacobian terms are holomorphic at `A₀`. -/
theorem fluctRemainder_analyticAt_of (hG : G.LieInput) (S : SeqDom) (n m₁ : ℕ) (hm : m₁ ≤ S.mM)
    {Ω : Set (Tor (ellT (oldSeq (reblockOf S m₁ hm) n).L (oldSeq (reblockOf S m₁ hm) n).mT))} {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData (S := oldSeq (reblockOf S m₁ hm) n) hG U α₀ a₄ B_H C₆ Ω)
    (hh : 1 ≤ hS S) (hmT : 1 ≤ S.mT) (hj : n < S.k) (hrM : 0 < rM) (g : ℝ) (A₀ : Form1 N (nn (hS S) S.mT S.k n))
    (hC : ‖σ.Cmap ((g : ℂ) • A₀)‖ < a7 (hS S) rM)
    (hW : AnalyticAt ℂ (Wfun hG d) (constraintRowL S n (Bprime σ ((g : ℂ) • A₀))))
    (hGa : ∀ y : Site (nn (hS S) S.mT S.k (n + 1)), levelPoint S (n + 1) y ∈ S.Γ (n + 1) →
      AnalyticAt ℂ (gaugeY S n σ g y) A₀)
    (hJ : AnalyticAt ℂ (fun A => ∑ r ∈ σ.cset.disjSum σ.bset, jacR hG σ g r A) A₀) :
    AnalyticAt ℂ (fluctRemainder hG S n m₁ hm σ U d g) A₀ := by
  set Λ := constraintRowL (N := N) S n
  set H₁ := retainedCriticalLiftOne (S := oldSeq S n) (ΩD := Ω) hG U
  set J := current (aC (oldSeq S n)) hG U
  set pr := ConcretePairing.pairForm1 (N := N) (n := SequenceAverages.N0 (oldSeq S n)) (aC (oldSeq S n))
  set Γ := GammaOp (S := oldSeq S n) hG Ω U
  obtain ⟨ℓ, pA⟩ : ∃ ℓ : Form1 N (nn (hS S) S.mT S.k n) →L[ℂ] ℂ, ∀ X, ℓ X = pr (H₁ (Λ X)) J :=
    ⟨LinearMap.toContinuousLinearMap ((pr.flip J) ∘ₗ (H₁ ∘ₗ Λ.toLinearMap)), fun X => rfl⟩
  obtain ⟨β, pB⟩ : ∃ β : Form1 N (nn (hS S) S.mT S.k n) →L[ℂ] Form1 N (nn (hS S) S.mT S.k n) →L[ℂ] ℂ,
      ∀ X Y, β X Y = pr (H₁ (Λ X)) (Γ (H₁ (Λ Y))) :=
    ⟨LinearMap.toContinuousLinearMap ((LinearMap.toContinuousLinearMap :
      (Form1 N (nn (hS S) S.mT S.k n) →ₗ[ℂ] ℂ) ≃ₗ[ℂ] _).toLinearMap ∘ₗ
        ((pr.compl₂ (Γ ∘ₗ H₁ ∘ₗ Λ.toLinearMap)) ∘ₗ (H₁ ∘ₗ Λ.toLinearMap))), fun X Y => by
      simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
        LinearMap.compl₂_apply, ContinuousLinearMap.coe_coe]⟩
  set L : Form1 N (nn (hS S) S.mT S.k n) →L[ℂ] Form1 N (nn (hS S) S.mT S.k n) :=
    (LinearMap.toContinuousLinearMap (CmapL σ)).comp ((g : ℂ) • ContinuousLinearMap.id ℂ _)
  have hL : ∀ A, L A = σ.Cmap ((g : ℂ) • A) := fun A => rfl
  obtain ⟨𝒟, h𝒟⟩ : ∃ 𝒟 : Form1 N (nn (hS S) S.mT S.k n) → Form1 N (nn (hS S) S.mT S.k n),
      𝒟 = fun B => σ.hmap (Dset σ (a7 (hS S) rM) B) := ⟨_, rfl⟩
  have h𝒟B : ∀ B, σ.hmap (Dset σ (a7 (hS S) rM) B) = 𝒟 B := fun B => by rw [h𝒟]
  have hBp : ∀ A, Bprime σ ((g : ℂ) • A) = L A - 𝒟 (L A) := fun A => by
    rw [hL, ← h𝒟B]; rfl
  set Λ' : Form1 N (nn (hS S) S.mT S.k n) →L[ℂ]
      (retainedLayerBonds (oldSeq (reblockOf S m₁ hm) n) Ω → Matrix (Fin N) (Fin N) ℂ) := constraintRowL S n
  have pC : ∀ X, Wfun hG d (Λ' X) = Wfun hG d (constraintRowL S n X) := fun X => rfl
  -- the bracket as a function of `B`, and its first part
  set P1 : Form1 N (nn (hS S) S.mT S.k n) → ℂ := fun B =>
    ℓ (σ.hmap fun c => Dset σ (a7 (hS S) rM) B c - σ.Ct2 B c) + β B (𝒟 B) - 1 / 2 * β (𝒟 B) (𝒟 B)
  have e : fluctRemainder hG S n m₁ hm σ U d g = fun A =>
      (∑ r ∈ σ.cset.disjSum σ.bset, jacR hG σ g r A) + ((g : ℂ) ^ 2)⁻¹ *
        (P1 (L A) - (Wfun hG d (Λ' (Bprime σ ((g : ℂ) • A))) +
          ((∑ y ∈ Finset.univ.filter (fun y : Site (nn (hS S) S.mT S.k (n + 1)) =>
            levelPoint S (n + 1) y ∈ S.Γ (n + 1)), gaugeY S n σ g y A) - 1 / 2 * G2 S n σ.Vref (L A)))) := by
    funext A
    rw [fluctRemainder_eq_bracket, sum_jacR, sum_gaugeY, pC]
    simp only [P1, pA, pB, ← h𝒟B, hL]
    unfold gBracket Bprime
    dsimp only
  rw [e]
  have hDa : AnalyticAt ℂ 𝒟 (L A₀) := by
    rw [h𝒟]; exact hD_analyticOn σ hh hmT hj hrM _ (mem_ball_zero_iff.2 (by rw [hL]; exact hC))
  -- `ℓ(hD̃₃(B)) = ℓ(hD̃(B)) − secondPart(ℓ ∘ hD̃)(B)`
  have h1 : AnalyticAt ℂ (fun B => ℓ (σ.hmap fun c => Dset σ (a7 (hS S) rM) B c - σ.Ct2 B c)) (L A₀) := by
    set f : Form1 N (nn (hS S) S.mT S.k n) → ℂ := fun B => ℓ (𝒟 B)
    have he : (fun B => ℓ (σ.hmap fun c => Dset σ (a7 (hS S) rM) B c - σ.Ct2 B c)) =
        fun B => f B - ((2 : ℂ)⁻¹ • fderiv ℂ (fderiv ℂ f) 0) B B := by
      funext B
      have hs := secondPart_comp_hD σ hh hmT hj hrM ℓ B
      simp only [h𝒟B] at hs
      rw [hmap_sub, map_sub, h𝒟B, ← hs]
      simp only [secondPart, f, smul_apply, smul_eq_mul]
    rw [he]
    exact ((ℓ.analyticAt _).comp hDa).sub (analyticAt_quad _ _)
  have hβ : ∀ {P Q : Form1 N (nn (hS S) S.mT S.k n) → Form1 N (nn (hS S) S.mT S.k n)},
      AnalyticAt ℂ P (L A₀) → AnalyticAt ℂ Q (L A₀) → AnalyticAt ℂ (fun B => β (P B) (Q B)) (L A₀) := fun hP hQ =>
    AnalyticAt.comp (g := fun p : Form1 N _ × Form1 N _ => β p.1 p.2) (β.analyticAt_bilinear _) (hP.prod hQ)
  have hP1 : AnalyticAt ℂ P1 (L A₀) :=
    (h1.add (hβ analyticAt_id hDa)).sub (analyticAt_const.mul (hβ hDa hDa))
  have hP1A : AnalyticAt ℂ (fun A => P1 (L A)) A₀ := hP1.comp (L.analyticAt A₀)
  -- `𝖶(ΛB'(gA))`
  have hBa : AnalyticAt ℂ (fun A => Bprime σ ((g : ℂ) • A)) A₀ :=
    Bprime_analyticAt_of σ hh hmT hj hrM g A₀ hC
  have hW' : AnalyticAt ℂ (Wfun hG d) (Λ' (Bprime σ ((g : ℂ) • A₀))) := hW
  have hΛB : AnalyticAt ℂ (fun A => Λ' (Bprime σ ((g : ℂ) • A))) A₀ :=
    AnalyticAt.comp (g := Λ') (f := fun A => Bprime σ ((g : ℂ) • A)) (Λ'.analyticAt _) hBa
  have hWA : AnalyticAt ℂ (fun A => Wfun hG d (Λ' (Bprime σ ((g : ℂ) • A)))) A₀ := by
    have h := AnalyticAt.comp (g := Wfun hG d) (f := fun A => Λ' (Bprime σ ((g : ℂ) • A))) hW' hΛB
    rw [Function.comp_def] at h
    exact h
  -- `𝐆^{(2)}(B)`
  have h6 : AnalyticAt ℂ (fun A => 1 / 2 * G2 S n σ.Vref (L A)) A₀ := by
    refine analyticAt_const.mul ?_
    have hG2 : AnalyticAt ℂ (G2 S n σ.Vref) (L A₀) := by
      unfold G2
      refine Finset.analyticAt_fun_sum _ fun y _ => Finset.analyticAt_fun_sum _ fun x _ => ?_
      have e2 : (fun B => ntr (Btil σ.Vref (up (hS S) S.mT S.k n y) (hS S) x B *
          Btil σ.Vref (up (hS S) S.mT S.k n y) (hS S) x B)) = fun B =>
          ((trBil (N := N)).bilinearComp (Btil σ.Vref (up (hS S) S.mT S.k n y) (hS S) x)
            (Btil σ.Vref (up (hS S) S.mT S.k n y) (hS S) x)) B B := by
        funext B
        simp only [ContinuousLinearMap.bilinearComp_apply, trBil_apply]
      rw [e2]
      exact analyticAt_quad _ _
    exact hG2.comp (L.analyticAt A₀)
  have hGs : AnalyticAt ℂ (fun A => ∑ y ∈ Finset.univ.filter (fun y : Site (nn (hS S) S.mT S.k (n + 1)) =>
      levelPoint S (n + 1) y ∈ S.Γ (n + 1)), gaugeY S n σ g y A) A₀ :=
    Finset.analyticAt_fun_sum _ fun y hy => hGa y (Finset.mem_filter.1 hy).2
  exact hJ.add (analyticAt_const.mul (hP1A.sub (hWA.add (hGs.sub h6))))

end RetainedUnit
end CoreLean
