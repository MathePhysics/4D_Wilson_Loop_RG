module

public import CoreLean.RemT2Weight
public import CoreLean.RemT2Sub

@[expose] public section

/-! # `E_g − T₂E_g = g⁻²·gBracket(gCA)` at the `𝔤^c`-valued `A`

The proof of `lem:remainder-local`(i), "`T₂E_g = −½⟨A, C^*Δ^{(n)}CA⟩`", at the `𝔤^c`-valued `A`: `E_g` agrees with
`Ẽ = −½g⁻²uQuad(gC·) + g⁻²·gBracket(gC·)` on the `𝔤^c`-valued forms near `0` (`EgF_eq` and its extension from the
`𝔤`-valued forms), so `T₂E_g(A) = T₂Ẽ(A)` (`T2_congr_on_range`) and `T₂Ẽ(A) = −½g⁻²uQuad(gCA)` (`Eg_T2`).
* `EgF_sub_T2`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **`E(A) − T₂E(A) = g⁻²·gBracket(gCA)`** at a `𝔤^c`-valued `A` where `E(A) = Ẽ(A)`, for a function `E` which is
twice differentiable at `0` and agrees with `Ẽ` on the `𝔤^c`-valued forms near `0` (`E` is `E_g` composed with a
projection onto the `𝔤^c`-valued forms, where `E_g` is holomorphic only along them). -/
theorem EgF_sub_T2 (hG : G.LieInput) (S : SeqDom) (n m₁ : ℕ) (hm : m₁ ≤ S.mM)
    {Ω : Set (Tor (ellT (oldSeq (reblockOf S m₁ hm) n).L (oldSeq (reblockOf S m₁ hm) n).mT))} {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData (S := oldSeq (reblockOf S m₁ hm) n) hG U α₀ a₄ B_H C₆ Ω)
    (hh : 1 ≤ hS S) (hmT : 1 ≤ S.mT) (hj : n < S.k) (hrM : 0 < rM)
    (hW : AnalyticAt ℂ (Wfun hG d) 0 ∧ RetainedPotentialCubic (Wfun hG d))
    (hgood : ∀ y : Site (nn (hS S) S.mT S.k (n + 1)), levelPoint S (n + 1) y ∈ S.Γ (n + 1) →
      GoodAt σ.Vref (up (hS S) S.mT S.k n y) (hS S))
    (g : ℝ) (Ef : Form1 N (nn (hS S) S.mT S.k n) → ℂ) (hEgC : ContDiffAt ℂ 2 Ef 0)
    (hloc : ∀ᶠ w : ↥(lieForms (n := nn (hS S) S.mT S.k n) hG) in 𝓝 0,
      Ef (w : Form1 N _) = -(1 / 2) * ((g : ℂ) ^ 2)⁻¹ * uQuad hG S n Ω σ U (σ.Cmap ((g : ℂ) • (w : Form1 N _))) +
        ((g : ℂ) ^ 2)⁻¹ * gBracket hG S n m₁ hm σ U d (σ.Cmap ((g : ℂ) • (w : Form1 N _))))
    (A : Form1 N (nn (hS S) S.mT S.k n)) (hA : A ∈ lieForms hG)
    (hAeq : Ef A = -(1 / 2) * ((g : ℂ) ^ 2)⁻¹ * uQuad hG S n Ω σ U (σ.Cmap ((g : ℂ) • A)) +
        ((g : ℂ) ^ 2)⁻¹ * gBracket hG S n m₁ hm σ U d (σ.Cmap ((g : ℂ) • A))) :
    Ef A - T2 Ef A =
      ((g : ℂ) ^ 2)⁻¹ * gBracket hG S n m₁ hm σ U d (σ.Cmap ((g : ℂ) • A)) := by
  set Et : Form1 N (nn (hS S) S.mT S.k n) → ℂ := fun A =>
    -(1 / 2) * ((g : ℂ) ^ 2)⁻¹ * uQuad hG S n Ω σ U (σ.Cmap ((g : ℂ) • A)) +
      ((g : ℂ) ^ 2)⁻¹ * gBracket hG S n m₁ hm σ U d (σ.Cmap ((g : ℂ) • A))
  -- `Ẽ` is twice differentiable at `0`
  obtain ⟨Q, hQ⟩ := uQuad_eq_bil (Ω := Ω) hG S n σ U hh hmT hj hrM
  set L : Form1 N (nn (hS S) S.mT S.k n) →L[ℂ] Form1 N (nn (hS S) S.mT S.k n) :=
    (LinearMap.toContinuousLinearMap (CmapL σ)).comp ((g : ℂ) • ContinuousLinearMap.id ℂ _)
  have hL : ∀ A, L A = σ.Cmap ((g : ℂ) • A) := fun A => rfl
  obtain ⟨-, hcd⟩ := gBracket_cubic hG S n m₁ hm σ U d hh hmT hj hrM hW hgood
  have hEtC : ContDiffAt ℂ 2 Et 0 := by
    have e : Et = fun x => (-(1 / 2) * ((g : ℂ) ^ 2)⁻¹) * (Q.bilinearComp L L) x x +
        ((g : ℂ) ^ 2)⁻¹ * gBracket hG S n m₁ hm σ U d (L x) := by
      funext x
      simp only [Et, ContinuousLinearMap.bilinearComp_apply, ← hQ, hL]
    have hg' : ContDiffAt ℂ 2 (gBracket hG S n m₁ hm σ U d) (L 0) := by rw [map_zero]; exact hcd
    rw [e]
    exact (contDiffAt_const.mul (analyticAt_quad _ 0).contDiffAt).add
      (contDiffAt_const.mul (hg'.comp 0 L.contDiff.contDiffAt))
  -- `T₂E_g = T₂Ẽ` at the `𝔤^c`-valued forms
  set ι := (lieForms (n := nn (hS S) S.mT S.k n) hG).subtypeL
  have hT : T2 Ef (ι ⟨A, hA⟩) = T2 Et (ι ⟨A, hA⟩) :=
    T2_congr_on_range ι hEgC hEtC hloc ⟨A, hA⟩
  have hι : (ι ⟨A, hA⟩ : Form1 N _) = A := rfl
  rw [hι] at hT
  obtain ⟨-, h2⟩ := Eg_T2 hG S n m₁ hm σ U d hh hmT hj hrM hW hgood g Et (fun A => rfl) A
  rw [hT, hAeq]
  exact h2

end RetainedUnit
end CoreLean
