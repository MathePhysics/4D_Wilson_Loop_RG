module

public import CoreLean.NC2c
public import Mathlib.Analysis.Analytic.IteratedFDeriv

@[expose] public section

/-! # `lem:near-cancellation`, Step 3: the expansion

Proof of `lem:near-cancellation`, "Step 3: the expansion": "The function `g(s) ≔ D𝔚(sB̂)[ξ̂1_b]` is holomorphic for
`|s| ≤ 4` [...] and `g(0) = 0` by (a). Taylor's formula at `s = 0` gives
`D𝔚(B)[ξ1_b] = D²𝔚(0)[ξ̂1_b, B̂] + ½D³𝔚(0)[ξ̂1_b, B̂, B̂] + ∫₀¹ ½(1 − s)²D⁴𝔚(sB̂)[ξ̂1_b, B̂, B̂, B̂] ds`." We use the
remainder in the form of a bound (`taylor_three_real`): if `‖D⁴𝔚(sB̂)[ξ̂1_b, B̂, B̂, B̂]‖ ≤ K` for `s ∈ [0, 1]`, then
`‖D𝔚(B̂)[ξ̂1_b] − D²𝔚(0)[ξ̂1_b, B̂] − ½D³𝔚(0)[ξ̂1_b, B̂, B̂]‖ ≤ K` (`expansion`; the core's integral is at most `K/6`).
The derivatives along the line `s ↦ sB̂` put `B̂` in the first argument (`hasDerivAt_line_real`); the iterated
derivatives of the analytic `𝔚` are symmetric (`iteratedFDeriv_perm`, from `AnalyticOn.iteratedFDerivWithin_comp_perm`
on the open polydisc), which moves `ξ̂1_b` to the first argument.
* `iteratedFDeriv_perm`, `Wsum_analyticOnNhd`, `expansion`. -/

open Metric Filter Set
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace RetainedNear

open VanishingMoments NearCancellationR

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {q : P} {R : ℝ} {Ed : Type*} [Fintype Ed] [DecidableEq Ed]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The iterated derivatives of a function analytic on an open set are symmetric there. -/
theorem iteratedFDeriv_perm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] {f : E → F} {U : Set E} (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
    {x : E} (hx : x ∈ U) {n : ℕ} (v : Fin n → E) (σ : Equiv.Perm (Fin n)) :
    iteratedFDeriv ℂ n f x (v ∘ σ) = iteratedFDeriv ℂ n f x v := by
  rw [← iteratedFDerivWithin_of_isOpen n hU hx]
  exact AnalyticOn.iteratedFDerivWithin_comp_perm hf.analyticOn hU.uniqueDiffOn hx v σ

variable (Γ : NCGraph q R Ed)

theorem Wsum_analyticOnNhd {ι : Type*} [Fintype ι] {δ r CΦ Φ0 ϑ : ℝ} {Xs : ι → Set P} {Wf : ι → V hG Ed → ℂ}
    {Φx : ι → ℝ} (H : NCHyp hG Γ δ r CΦ Φ0 ϑ Xs Wf Φx) : AnalyticOnNhd ℂ (Wsum Wf) (ball 0 (2 * r)) :=
  fun B'' hB => Wsum_analyticAt Γ H (by rwa [Metric.mem_ball, dist_zero_right] at hB)

/-- **Step 3: the expansion** (see the module documentation). -/
theorem expansion {ι : Type*} [Fintype ι] {δ r CΦ Φ0 ϑ : ℝ} {Xs : ι → Set P} {Wf : ι → V hG Ed → ℂ}
    {Φx : ι → ℝ} (H : NCHyp hG Γ δ r CΦ Φ0 ϑ Xs Wf Φx) (hr : 0 < r) {Bh e : V hG Ed} (hBh : ‖Bh‖ ≤ r) {K : ℝ}
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℂ 4 (Wsum Wf) ((s : ℂ) • Bh) ![e, Bh, Bh, Bh]‖ ≤ K) :
    ‖fderiv ℂ (Wsum Wf) Bh e - iteratedFDeriv ℂ 2 (Wsum Wf) 0 ![e, Bh] -
        iteratedFDeriv ℂ 3 (Wsum Wf) 0 ![e, Bh, Bh] / 2‖ ≤ K := by
  have hA := Wsum_analyticOnNhd Γ H
  have hU : IsOpen (ball (0 : V hG Ed) (2 * r)) := isOpen_ball
  have hin : ∀ s ∈ Icc (0 : ℝ) 1, (0 : V hG Ed) + (s : ℂ) • Bh ∈ ball (0 : V hG Ed) (2 * r) := fun s hs => by
    rw [zero_add, Metric.mem_ball, dist_zero_right, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    have := mul_le_mul hs.2 hBh (norm_nonneg _) zero_le_one
    linarith only [this, hr]
  have h0 : (0 : V hG Ed) ∈ ball (0 : V hG Ed) (2 * r) := by
    rw [Metric.mem_ball, dist_self]; linarith only [hr]
  -- the derivatives along the line
  have d0 := fun s (hs : s ∈ Icc (0 : ℝ) 1) => hasDerivAt_line_real hA 0 Bh 1 ![e] (hin s hs)
  have d1 := fun s (hs : s ∈ Icc (0 : ℝ) 1) => hasDerivAt_line_real hA 0 Bh 2 (Fin.cons Bh ![e]) (hin s hs)
  have d2 := fun s (hs : s ∈ Icc (0 : ℝ) 1) =>
    hasDerivAt_line_real hA 0 Bh 3 (Fin.cons Bh (Fin.cons Bh ![e])) (hin s hs)
  -- the fourth derivative, with `e` moved to the front
  have hK' : ∀ s ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℂ 4 (Wsum Wf) ((0 : V hG Ed) + (s : ℂ) • Bh)
      (Fin.cons Bh (Fin.cons Bh (Fin.cons Bh ![e])))‖ ≤ K := fun s hs => by
    have hp : (Fin.cons Bh (Fin.cons Bh (Fin.cons Bh ![e])) : Fin 4 → V hG Ed) =
        ![e, Bh, Bh, Bh] ∘ finRotate 4 := by
      funext i; fin_cases i <;> rfl
    rw [hp, iteratedFDeriv_perm hU hA (hin s hs), zero_add]
    exact hK s hs
  have ht := taylor_three_real d0 d1 d2 hK'
  -- the values at `s = 0` and `s = 1`
  have e1 : iteratedFDeriv ℂ 1 (Wsum Wf) ((0 : V hG Ed) + ((1 : ℝ) : ℂ) • Bh) ![e] = fderiv ℂ (Wsum Wf) Bh e := by
    rw [Complex.ofReal_one, one_smul, zero_add, iteratedFDeriv_one_apply]; rfl
  have e0 : iteratedFDeriv ℂ 1 (Wsum Wf) ((0 : V hG Ed) + ((0 : ℝ) : ℂ) • Bh) ![e] = 0 := by
    rw [Complex.ofReal_zero, zero_smul, zero_add, iteratedFDeriv_one_apply, H.d1]; rfl
  have e2 : iteratedFDeriv ℂ 2 (Wsum Wf) ((0 : V hG Ed) + ((0 : ℝ) : ℂ) • Bh) (Fin.cons Bh ![e]) =
      iteratedFDeriv ℂ 2 (Wsum Wf) 0 ![e, Bh] := by
    have hp : (Fin.cons Bh ![e] : Fin 2 → V hG Ed) = ![e, Bh] ∘ finRotate 2 := by
      funext i; fin_cases i <;> rfl
    rw [Complex.ofReal_zero, zero_smul, zero_add, hp, iteratedFDeriv_perm hU hA h0]
  have e3 : iteratedFDeriv ℂ 3 (Wsum Wf) ((0 : V hG Ed) + ((0 : ℝ) : ℂ) • Bh) (Fin.cons Bh (Fin.cons Bh ![e])) =
      iteratedFDeriv ℂ 3 (Wsum Wf) 0 ![e, Bh, Bh] := by
    have hp : (Fin.cons Bh (Fin.cons Bh ![e]) : Fin 3 → V hG Ed) = ![e, Bh, Bh] ∘ finRotate 3 := by
      funext i; fin_cases i <;> rfl
    rw [Complex.ofReal_zero, zero_smul, zero_add, hp, iteratedFDeriv_perm hU hA h0]
  rw [e1, e0, e2, e3, sub_zero] at ht
  exact ht

end RetainedNear
end CoreLean

end
