module

public import CoreLean.RemLocalI
public import CoreLean.RemLocalFamilies

@[expose] public section

/-! # `lem:remainder-local`(i) at the step, from the cube functions

The proof of `lem:remainder-local`(i): for the centred functions `f_□` of the cubes of the step, with their expansions
`f_□(1; A) = Σ_{Y₀}f_{□,Y₀}(A)` (`eq:parameter-localisation`) and terms holomorphic in `A`, and with
`f_□(1; A) = Φ_□(𝐇|_{Y_c(□)}) − Φ_□(𝐇₀|_{Y_c(□)})` (`prop:parameter-field`(i): at `s = (1, …, 1)` the function with
parameters is the critical field `𝐇 = ℋ_n(𝔟)`), the sums of the cube terms and of the gauge-fixing terms give
`E_f = E_g` (`hone_of_one`), which is `Ẽ = −½g⁻²⟨B, Δ^{(n)}B⟩ + g⁻²[…]` at the `𝔤^c`-valued `A` near `0` (`EfF_eq_Et`,
from the identity at the real `A`), and `remainder_local_i_core` gives `𝐏^{(n)}(g; A) = Σ_Y(𝐕_g(Y; A) + 𝐕_J(Y; A))`
with the Jacobian terms `J_c`, `J_b` (`jacR`).
* `remainder_local_i_step`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

open Classical in
/-- **`lem:remainder-local`(i) near `A = 0`, from the cube functions of the step.** -/
theorem remainder_local_i_step (hG : G.LieInput) (S : SeqDom) (n m₁ : ℕ) (hm : m₁ ≤ S.mM)
    {Ω : Set (Tor (ellT (oldSeq (reblockOf S m₁ hm) n).L (oldSeq (reblockOf S m₁ hm) n).mT))} {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData (S := oldSeq (reblockOf S m₁ hm) n) hG U α₀ a₄ B_H C₆ Ω)
    [NeZero (SequenceAverages.N0 (oldSeq S n))]
    (hM6 : 6 ≤ (oldSeq S n).L ^ (oldSeq S n).mM) (hnk : n ≤ (oldSeq S n).k)
    (hh : 1 ≤ hS S) (hmT : 1 ≤ S.mT) (hj : n < S.k) (hrM : 0 < rM)
    (hW : AnalyticAt ℂ (Wfun hG d) 0 ∧ RetainedPotentialCubic (Wfun hG d))
    (hcrit : AnalyticAt ℂ (retainedCriticalSolution d) 0)
    (hgood : ∀ y : Site (nn (hS S) S.mT S.k (n + 1)), levelPoint S (n + 1) y ∈ S.Γ (n + 1) →
      GoodAt σ.Vref (up (hS S) S.mT S.k n y) (hS S))
    (g : ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hreal : ∀ A : Form1 N (nn (hS S) S.mT S.k n), (∀ μ x, A μ x ∈ G.lie) → ‖A‖ < r₀ →
      EfF hG S n m₁ hm σ U d g A = -(1 / 2) * ((g : ℂ) ^ 2)⁻¹ * uQuad hG S n Ω σ U (σ.Cmap ((g : ℂ) • A)) +
        ((g : ℂ) ^ 2)⁻¹ * gBracket hG S n m₁ hm σ U d (σ.Cmap ((g : ℂ) • A)))
    -- the cells, the cubes of the step and their expansions
    {β : Type*} [DecidableEq β] (𝒰 : Finset β)
    (Yc : (Fin 4 → Fin (StepCubes.stepQ (oldSeq S n) n)) → Finset β) (hYc : ∀ k, Yc k ⊆ 𝒰)
    (σ₀ : (Fin 4 → Fin (StepCubes.stepQ (oldSeq S n) n)) → Finset β) (hσ₀ : ∀ k, σ₀ k ⊆ 𝒰)
    (hdis : ∀ k, Disjoint (σ₀ k) (Yc k))
    (P : ∀ k, Finset (σ₀ k) → Prop) [∀ k, DecidablePred (P k)] (l : ∀ k, List (σ₀ k))
    (F : ∀ k, Form1 N (nn (hS S) S.mT S.k n) → (σ₀ k → ℂ) → ℂ)
    (hexp : ∀ k, ∀ A : Form1 N (nn (hS S) S.mT S.k n), A ∈ lieForms hG → ‖A‖ < r₀ →
      F k A (fun _ => 1) = ∑ σ' ∈ Finset.univ.filter (P k), term (l k) σ' (F k A) 0)
    (hholo : ∀ k σ', AnalyticAt ℂ (fun A => term (l k) σ' (F k A) 0) 0)
    (H0 : Form1 N (SequenceAverages.N0 (oldSeq S n)))
    (hF1 : ∀ k, ∀ A : Form1 N (nn (hS S) S.mT S.k n), A ∈ lieForms hG → ‖A‖ < r₀ →
      F k A (fun _ => 1) = DirectAction.phiBox (StepCubes.stepZeta (oldSeq S n) n k) U (a0 (oldSeq S n))
        (WalkFamilies.formP (⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k,
          cell (StepCubes.stepSide (oldSeq S n) n) c)
          (retainedCriticalSolution (S := oldSeq (reblockOf S m₁ hm) n) d
            (rowsProj (ι := retainedLayerBonds (oldSeq S n) Ω) hG
            (constraintRowL S n (Bprime σ ((g : ℂ) • A)))))) -
      DirectAction.phiBox (StepCubes.stepZeta (oldSeq S n) n k) U (a0 (oldSeq S n))
        (WalkFamilies.formP (⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k,
          cell (StepCubes.stepSide (oldSeq S n) n) c) H0))
    -- the unions of the gauge-fixing terms and of the Jacobian terms
    (Yy : Site (nn (hS S) S.mT S.k (n + 1)) → Finset β)
    (hYy : ∀ y ∈ Finset.univ.filter (fun y : Site (nn (hS S) S.mT S.k (n + 1)) => levelPoint S (n + 1) y ∈ S.Γ (n + 1)),
      Yy y ⊆ 𝒰)
    (Yr : (Fin 4 × CoarseL (hS S) S.mT S.k n) ⊕ (Fin 4 × FineL (hS S) S.mT S.k n) → Finset β)
    (hYr : ∀ q ∈ σ.cset.disjSum σ.bset, Yr q ⊆ 𝒰) :
    ∃ r > 0, ∀ A : Form1 N (nn (hS S) S.mT S.k n), A ∈ lieForms hG → ‖A‖ < r →
      fluctRemainder hG S n m₁ hm σ U d g A =
        ∑ Y ∈ 𝒰.powerset, (Vg (g : ℂ) Finset.univ Yc (fun k => cubeT (σ₀ k) (P k) (l k) (F k))
          (Finset.univ.filter (fun y : Site (nn (hS S) S.mT S.k (n + 1)) => levelPoint S (n + 1) y ∈ S.Γ (n + 1)))
          Yy (gaugeY S n σ g) Y A + VJ (σ.cset.disjSum σ.bset) Yr (jacR hG σ g) Y A) := by
  obtain ⟨r, hr, hrr₀, hEt⟩ := EfF_eq_Et hG S n m₁ hm σ U d hh hmT hj hrM hcrit hW.1 hgood g hr₀ hreal
  have hEgC : ContDiffAt ℂ 2 (EfF hG S n m₁ hm σ U d g) 0 :=
    (EfF_analyticAt hG S n m₁ hm σ U d hh hmT hj hrM hcrit hgood g).contDiffAt
  -- the sums of the cube terms at the parameters `1` and of the gauge-fixing terms give `E_f`
  have hone : ∀ A : Form1 N (nn (hS S) S.mT S.k n), A ∈ lieForms hG → ‖A‖ < r →
      -((g : ℂ) ^ 2)⁻¹ * ((∑ k ∈ Finset.univ, F k A (fun _ => 1)) +
        (∑ y ∈ Finset.univ.filter (fun y : Site (nn (hS S) S.mT S.k (n + 1)) =>
          levelPoint S (n + 1) y ∈ S.Γ (n + 1)), gaugeY S n σ g y A) -
        -(action (AverageHolo.moveC U (PairConcrete.aC (oldSeq S n) • H0)) - action U)) =
      EfF hG S n m₁ hm σ U d g A := fun A hA hAr =>
    hone_of_one hG S n m₁ hm σ U d hM6 hnk g A (fun k => F k A (fun _ => 1)) _ H0 rfl
      (fun k => hF1 k A hA (hAr.trans_le hrr₀))
  refine ⟨r, hr, fun A hA hAr => ?_⟩
  exact remainder_local_i_core hG S n m₁ hm σ U d hh hmT hj hrM hW hgood g r 𝒰 Finset.univ Yc (fun k _ => hYc k)
    σ₀ (fun k _ => hσ₀ k) (fun k _ => hdis k) P l F
    (fun k _ A hA hAr => hexp k A hA (hAr.trans_le hrr₀)) hholo
    (Finset.univ.filter (fun y : Site (nn (hS S) S.mT S.k (n + 1)) => levelPoint S (n + 1) y ∈ S.Γ (n + 1))) Yy hYy
    (gaugeY S n σ g) (fun y => gaugeY_analyticAt S n σ hh hmT hj hrM hgood g y)
    (σ.cset.disjSum σ.bset) Yr hYr (jacR hG σ g)
    (-(action (AverageHolo.moveC U (PairConcrete.aC (oldSeq S n) • H0)) - action U)) hr
    (EfF hG S n m₁ hm σ U d g) hEgC hone hEt A hA hAr (sum_jacR hG σ g A)

end RetainedUnit
end CoreLean
