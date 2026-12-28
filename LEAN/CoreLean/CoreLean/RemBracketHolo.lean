module

public import CoreLean.FamE
public import CoreLean.RemT2Weight

@[expose] public section

/-! # The bracket of `g⁻²` is holomorphic at `0`

For the identity of `E_g` at the `𝔤^c`-valued `A` (F598, `eq_of_real_forms`) the functions must be holomorphic on a
ball. Every term of `gBracket` is: `ℓ ∘ hD̃` and its part of the second order (`hD_analyticOn`), the bilinear forms in
`(B, hD̃(B))`, `𝖶 ∘ Λ ∘ (id − hD̃)` (`𝖶` holomorphic at `0`), the gauge-fixing terms (`gaugeTerm_analyticAt`, the
transports of `e^{iB'}V^{ref}` holomorphic where those of `V^{ref}` are good), and `𝐆^{(2)}`, a sum of quadratic forms;
and so is the unit form at the background (`uQuad_eq_bil`).
* `gBracket_analyticAt`, `uQuad_analyticAt`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- A function holomorphic at `0` composed with `B ↦ Λ(B − P(B))` for `P(0) = 0` holomorphic at `0`. -/
theorem analyticAt_comp_sub {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] (Λ : E →L[ℂ] F) {P : E → E} (hP : AnalyticAt ℂ P 0) (hP0 : P 0 = 0) {f : F → ℂ}
    (hf : AnalyticAt ℂ f 0) : AnalyticAt ℂ (fun B => f (Λ (B - P B))) 0 := by
  have hΛΦ : AnalyticAt ℂ (fun B => Λ (B - P B)) 0 := (Λ.analyticAt _).comp (analyticAt_id.sub hP)
  have h0 : (fun B => Λ (B - P B)) 0 = 0 := by simp only [hP0, sub_zero, map_zero]
  exact AnalyticAt.comp_of_eq (g := f) (f := fun B => Λ (B - P B)) hf hΛΦ h0

/-- **The unit form at the background is holomorphic.** -/
theorem uQuad_analyticAt (hG : G.LieInput) (S : SeqDom) {Ω : Set (Tor (ellT S.L S.mT))} (n : ℕ) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (U : Config N (SequenceAverages.N0 (oldSeq S n)))
    (hh : 1 ≤ hS S) (hmT : 1 ≤ S.mT) (hj : n < S.k) (hrM : 0 < rM) (B₀ : Form1 N (nn (hS S) S.mT S.k n)) :
    AnalyticAt ℂ (uQuad hG S n Ω σ U) B₀ := by
  obtain ⟨Q, hQ⟩ := uQuad_eq_bil (Ω := Ω) hG S n σ U hh hmT hj hrM
  have e : uQuad hG S n Ω σ U = fun B => Q B B := funext hQ
  rw [e]
  exact analyticAt_quad Q B₀

open Classical in
/-- **The bracket of `g⁻²` is holomorphic at `0`.** -/
theorem gBracket_analyticAt (hG : G.LieInput) (S : SeqDom) (n m₁ : ℕ) (hm : m₁ ≤ S.mM)
    {Ω : Set (Tor (ellT (oldSeq (reblockOf S m₁ hm) n).L (oldSeq (reblockOf S m₁ hm) n).mT))} {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData (S := oldSeq (reblockOf S m₁ hm) n) hG U α₀ a₄ B_H C₆ Ω)
    (hh : 1 ≤ hS S) (hmT : 1 ≤ S.mT) (hj : n < S.k) (hrM : 0 < rM)
    (hW : AnalyticAt ℂ (Wfun hG d) 0)
    (hgood : ∀ y : Site (nn (hS S) S.mT S.k (n + 1)), levelPoint S (n + 1) y ∈ S.Γ (n + 1) →
      GoodAt σ.Vref (up (hS S) S.mT S.k n y) (hS S)) :
    AnalyticAt ℂ (gBracket hG S n m₁ hm σ U d) 0 := by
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
  set Λ' : Form1 N (nn (hS S) S.mT S.k n) →L[ℂ]
      (retainedLayerBonds (oldSeq (reblockOf S m₁ hm) n) Ω → Matrix (Fin N) (Fin N) ℂ) := constraintRowL S n
  have pC : ∀ X, Wfun hG d (Λ' X) = Wfun hG d (constraintRowL S n X) := fun X => rfl
  have e : gBracket hG S n m₁ hm σ U d = fun B =>
      (ℓ (σ.hmap fun c => Dset σ (a7 (hS S) rM) B c - σ.Ct2 B c) + β B (σ.hmap (Dset σ (a7 (hS S) rM) B)) -
        1 / 2 * β (σ.hmap (Dset σ (a7 (hS S) rM) B)) (σ.hmap (Dset σ (a7 (hS S) rM) B))) -
      (Wfun hG d (Λ' (B - σ.hmap (Dset σ (a7 (hS S) rM) B))) +
        (gaugeFix S n σ.Vref (B - σ.hmap (Dset σ (a7 (hS S) rM) B)) - 1 / 2 * G2 S n σ.Vref B)) := by
    funext B
    rw [pA, pB, pB, pC]
    unfold gBracket
    dsimp only
  rw [e]
  obtain ⟨𝒟, h𝒟⟩ : ∃ 𝒟 : Form1 N (nn (hS S) S.mT S.k n) → Form1 N (nn (hS S) S.mT S.k n),
      𝒟 = fun B => σ.hmap (Dset σ (a7 (hS S) rM) B) := ⟨_, rfl⟩
  have h𝒟B : ∀ B, σ.hmap (Dset σ (a7 (hS S) rM) B) = 𝒟 B := fun B => by rw [h𝒟]
  simp only [h𝒟B]
  have hDa : AnalyticAt ℂ 𝒟 0 := by
    rw [h𝒟]; exact hD_analyticOn σ hh hmT hj hrM 0 (mem_ball_self (a7_pos hrM))
  have hD0 : 𝒟 0 = 0 := by rw [← h𝒟B]; exact (hD_order_two σ hh hmT hj hrM).1
  -- `ℓ(hD̃₃(B)) = ℓ(hD̃(B)) − secondPart(ℓ ∘ hD̃)(B)`
  have h1 : AnalyticAt ℂ (fun B => ℓ (σ.hmap fun c => Dset σ (a7 (hS S) rM) B c - σ.Ct2 B c)) 0 := by
    set f : Form1 N (nn (hS S) S.mT S.k n) → ℂ := fun B => ℓ (𝒟 B)
    have he : (fun B => ℓ (σ.hmap fun c => Dset σ (a7 (hS S) rM) B c - σ.Ct2 B c)) =
        fun B => f B - ((2 : ℂ)⁻¹ • fderiv ℂ (fderiv ℂ f) 0) B B := by
      funext B
      have hs := secondPart_comp_hD σ hh hmT hj hrM ℓ B
      simp only [h𝒟B] at hs
      rw [hmap_sub, map_sub, h𝒟B, ← hs]
      simp only [secondPart, f, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [he]
    exact ((ℓ.analyticAt _).comp hDa).sub (analyticAt_quad _ 0)
  have hβ : ∀ {P Q : Form1 N (nn (hS S) S.mT S.k n) → Form1 N (nn (hS S) S.mT S.k n)},
      AnalyticAt ℂ P 0 → AnalyticAt ℂ Q 0 → AnalyticAt ℂ (fun B => β (P B) (Q B)) 0 := fun hP hQ =>
    AnalyticAt.comp (g := fun p : Form1 N _ × Form1 N _ => β p.1 p.2) (β.analyticAt_bilinear _) (hP.prod hQ)
  have h2 : AnalyticAt ℂ (fun B => β B (𝒟 B)) 0 := hβ analyticAt_id hDa
  have h3 : AnalyticAt ℂ (fun B => 1 / 2 * β (𝒟 B) (𝒟 B)) 0 := analyticAt_const.mul (hβ hDa hDa)
  have hΦ : AnalyticAt ℂ (fun B => B - 𝒟 B) 0 := analyticAt_id.sub hDa
  have hΦ0 : (fun B => B - 𝒟 B) 0 = 0 := by simp only [hD0, sub_zero]
  have h4 : AnalyticAt ℂ (fun B => Wfun hG d (Λ' (B - 𝒟 B))) 0 := by
    exact analyticAt_comp_sub (F := retainedLayerBonds (oldSeq (reblockOf S m₁ hm) n) Ω →
      Matrix (Fin N) (Fin N) ℂ) Λ' hDa hD0 hW
  -- the gauge-fixing terms and `𝐆^{(2)}`
  have h5 : AnalyticAt ℂ (fun B => gaugeFix S n σ.Vref (B - 𝒟 B)) 0 := by
    unfold gaugeFix
    refine Finset.analyticAt_fun_sum _ fun y hy => ?_
    have hyF := (Finset.mem_filter.1 hy).2
    refine gaugeTerm_analyticAt (fun _ => σ.Vref) (fun B => B - 𝒟 B) (p₀ := 0) _ _ (fun x => ?_)
      (fun x => analyticAt_const)
    have ht : AnalyticAt ℂ (fun B => ((trans (moveC σ.Vref B) (up (hS S) S.mT S.k n y) (hS S) x :
        (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) 0 :=
      trans_moveC_analyticAt (B₀ := 0) (by rw [AverageHolo.moveC_zero]; exact hgood y hyF) x
    have ht' : AnalyticAt ℂ (fun p => ((trans (moveC σ.Vref (p - 𝒟 p)) (up (hS S) S.mT S.k n y) (hS S) x :
        (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) 0 :=
      AnalyticAt.comp_of_eq (g := fun B => ((trans (moveC σ.Vref B) (up (hS S) S.mT S.k n y) (hS S) x :
        (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) (f := fun p => p - 𝒟 p) ht hΦ hΦ0
    exact ht'
  have h6 : AnalyticAt ℂ (fun B => 1 / 2 * G2 S n σ.Vref B) 0 := by
    refine analyticAt_const.mul ?_
    unfold G2
    refine Finset.analyticAt_fun_sum _ fun y _ => Finset.analyticAt_fun_sum _ fun x _ => ?_
    have e : (fun B => ntr (Btil σ.Vref (up (hS S) S.mT S.k n y) (hS S) x B *
        Btil σ.Vref (up (hS S) S.mT S.k n y) (hS S) x B)) = fun B =>
        ((trBil (N := N)).bilinearComp (Btil σ.Vref (up (hS S) S.mT S.k n y) (hS S) x)
          (Btil σ.Vref (up (hS S) S.mT S.k n y) (hS S) x)) B B := by
      funext B
      simp only [ContinuousLinearMap.bilinearComp_apply, trBil_apply]
    rw [e]
    exact analyticAt_quad _ 0
  exact ((h1.add h2).sub h3).sub (h4.add (h5.sub h6))

end RetainedUnit
end CoreLean
