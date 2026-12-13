import CoreLean.WilsonLoop.Core.OneLoopTotal
import CoreLean.WilsonLoop.Core.SecondOrderVanishingMatrix

/-!
# The bounds of the symbol of a term of the current from a split

Supplement `S-prop:current-terms` bounds the symbol `Π^{(k)}_𝒥` of the term of the current of the
step `k + 1`.  Its proof writes the part of the second order of `𝒥^{(k)}` as
`⟨Δ_{k+1}B, τB⟩ + ½ ⟨Δ_{k+1}B, R̃ Δ_{k+1}B⟩` (step (c), `S-eq:current-polarisation-split`), with
the leg `j₁ = Q_{k+1}^T Δ_{k+1} B` of `S-eq:current-leg`, `‖Δ_{k+1}(p)‖ ≤ C γ₁ |p|²`, the vertex
`τ = Q_{k+1} Θ₁` and the loop `R̃ = Q_{k+1} 𝓕_{jj} Q_{k+1}^T`, bounds `τ` and `R̃` by
`S-lem:one-loop-lipschitz` (step (d)), shows that `τ` annihilates the gradients (step (e)), and
concludes with `S-lem:second-order-vanishing`(b) (step (f)).

This file proves step (f) for a split with abstract factors (`CurrentPolarisationSplit`): a
symbol `R = Δ^* τ + τ'^* Δ + Δ^* R̃ Δ` with factors which have the properties of steps (c)–(e) has
the bounds of `S-prop:current-terms` (`IsCurrentTermSymbol`), with a constant which depends only
on the constant of the split.

## Main definitions

* `CoreLean.WilsonLoop.CurrentPolarisationSplit R C`: the symbol `R` is
  `Δ^* τ + τ'^* Δ + Δ^* R̃ Δ` with a leg `Δ` which annihilates the gradients and has
  `‖Δ(θ)‖ ≤ C |θ|²`, vertices `τ`, `τ'` which annihilate the gradients and are `C`-Lipschitz at `0`
  on `|θ| ≤ π`, and a loop `R̃`, all bounded by `C`.
* `CoreLean.WilsonLoop.currentTermSplitConst C`: the constant of the bounds which follow.

## Main statements

* `CoreLean.WilsonLoop.CurrentPolarisationSplit.isCurrentTermSymbol`: **step (f) of the proof of
  `S-prop:current-terms`**.

## Implementation notes

* **The factors are abstract.**  All four factors of `CurrentPolarisationSplit` are data of the
  structure, not the source's `Δ̂_{k+1}` (`minimalSymbol`), `τ = Q_{k+1} Θ₁` and
  `R̃ = Q_{k+1} 𝓕_{jj} Q_{k+1}^T`, which are not yet defined in Lean.  A split of `R` therefore
  exists, up to the constant, as soon as `R` has the bounds of `IsCurrentTermSymbol` and vanishes
  off `(-π, π]⁴`: take `Δ = |v|²(1 - P_v)`, `τ = R/|v|²`, `τ' = 0`, `R̃ = 0`, with `P_v` the
  projection onto `v(θ)`.  So the existence of a split is equivalent, up to constants, to the
  conclusion, and the split carries the content of steps (a)–(e) only once its factors are the
  named symbols of the source.
* The source's split has one vertex, `⟨Δ_{k+1}B, τB⟩`; the split here has the two orders
  `Δ^* τ + τ'^* Δ` of the sesquilinear symbol, so that it covers either convention for the symbol
  of a second-order coefficient.
* `|θ|` is `(∑_μ θ_μ²)^{1/2}`, as in `IsCurrentTermSymbol`.

## References

* Supplement `S-prop:current-terms` (steps (c)–(f) of its proof), `S-eq:current-leg`,
  `S-eq:current-polarisation-split`, `S-lem:second-order-vanishing`(b),
  `S-lem:one-loop-lipschitz`.
-/

open Matrix CoreLean.MomentumSymbols
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The split of the symbol of a term of the current -/

/-- **The split of the symbol of a term of the current** (Supplement `S-prop:current-terms`,
steps (c)–(e) of its proof): `R(θ) = Δ(θ)^* τ(θ) + τ'(θ)^* Δ(θ) + Δ(θ)^* R̃(θ) Δ(θ)`
(`S-eq:current-polarisation-split`), where

* the leg `Δ` (the symbol of `Δ_{k+1}`, `S-eq:current-leg`) annihilates the gradients,
  `Δ(θ) v(θ) = 0`, and `‖Δ(θ)‖ ≤ C |θ|²`, `‖Δ(θ)‖ ≤ C`;
* the vertices `τ`, `τ'` (the symbol of `τ = Q_{k+1} Θ₁`) annihilate the gradients (step (e)),
  and `‖τ(θ) - τ(0)‖ ≤ C |θ|` for `|θ| ≤ π`, `‖τ(θ)‖ ≤ C` (step (d), `S-lem:one-loop-lipschitz`);
* the loop `R̃ = Q_{k+1} 𝓕_{jj} Q_{k+1}^T` has `‖R̃(θ)‖ ≤ C` (step (d)).

Here `v(θ) = (e^{iθ_μ} - 1)_μ` (`MomentumSymbols.d1sym`) and `|θ|² = ∑_μ θ_μ²`.  The factors are
data of the structure, not the source's symbols (see the implementation notes of the module): a
split exists, up to the constant, whenever `R` has the conclusion of `isCurrentTermSymbol`. -/
structure CurrentPolarisationSplit (R : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ) (C : ℝ) where
  /-- The leg `Δ_{k+1}(θ)` (`S-eq:current-leg`). -/
  leg : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ
  /-- The vertex `τ(θ)` on the right. -/
  vertex : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ
  /-- The vertex `τ'(θ)` on the left. -/
  vertex' : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ
  /-- The loop `R̃(θ)`. -/
  loop : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ
  /-- `S-eq:current-polarisation-split`. -/
  apply_eq : ∀ θ, R θ = (leg θ)ᴴ * vertex θ + (vertex' θ)ᴴ * leg θ + (leg θ)ᴴ * loop θ * leg θ
  /-- The leg annihilates the gradients. -/
  leg_mulVec_d1sym : ∀ θ, leg θ *ᵥ d1sym θ = 0
  /-- `‖Δ_{k+1}(θ)‖ ≤ C |θ|²` (`S-eq:current-leg`). -/
  norm_leg_le_sq : ∀ θ, ‖leg θ‖ ≤ C * ∑ μ, θ μ ^ 2
  /-- `‖Δ_{k+1}(θ)‖ ≤ C`. -/
  norm_leg_le : ∀ θ, ‖leg θ‖ ≤ C
  /-- `τ(θ) v(θ) = 0` (step (e)). -/
  vertex_mulVec_d1sym : ∀ θ, vertex θ *ᵥ d1sym θ = 0
  /-- `τ'(θ) v(θ) = 0` (step (e)). -/
  vertex'_mulVec_d1sym : ∀ θ, vertex' θ *ᵥ d1sym θ = 0
  /-- `‖τ(θ) - τ(0)‖ ≤ C |θ|` for `|θ| ≤ π` (step (d)). -/
  norm_vertex_sub_le : ∀ θ, ∑ μ, θ μ ^ 2 ≤ Real.pi ^ 2 →
    ‖vertex θ - vertex 0‖ ≤ C * (∑ μ, θ μ ^ 2) ^ (1 / 2 : ℝ)
  /-- `‖τ'(θ) - τ'(0)‖ ≤ C |θ|` for `|θ| ≤ π` (step (d)). -/
  norm_vertex'_sub_le : ∀ θ, ∑ μ, θ μ ^ 2 ≤ Real.pi ^ 2 →
    ‖vertex' θ - vertex' 0‖ ≤ C * (∑ μ, θ μ ^ 2) ^ (1 / 2 : ℝ)
  /-- `‖τ(θ)‖ ≤ C` (step (d)). -/
  norm_vertex_le : ∀ θ, ‖vertex θ‖ ≤ C
  /-- `‖τ'(θ)‖ ≤ C` (step (d)). -/
  norm_vertex'_le : ∀ θ, ‖vertex' θ‖ ≤ C
  /-- `‖R̃(θ)‖ ≤ C` (step (d)). -/
  norm_loop_le : ∀ θ, ‖loop θ‖ ≤ C

/-- **The constant of `S-prop:current-terms`** from the constant `C` of the split:
`2 C (C + 2C/π) + π C³` for `|θ| ≤ π`, plus `2 C² + C³` for all `θ`. -/
def currentTermSplitConst (C : ℝ) : ℝ :=
  2 * C * (C + 2 * C / Real.pi) + Real.pi * C ^ 3 + (2 * C ^ 2 + C ^ 3)

theorem currentTermSplitConst_nonneg {C : ℝ} (hC : 0 ≤ C) : 0 ≤ currentTermSplitConst C := by
  unfold currentTermSplitConst
  have := Real.pi_pos
  positivity

namespace CurrentPolarisationSplit

variable {R : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ} {C : ℝ}

/-- **Step (f) of the proof of `S-prop:current-terms`**: a symbol with a split of constant
`C ≥ 0` annihilates the gradients on both sides and has `‖R(θ)‖ ≤ K |θ|³` for `|θ| ≤ π` and
`‖R(θ)‖ ≤ K` for all `θ`, with `K = currentTermSplitConst C`. -/
theorem isCurrentTermSymbol (s : CurrentPolarisationSplit R C) (hC : 0 ≤ C) :
    IsCurrentTermSymbol R (currentTermSplitConst C) := by
  have hπ := Real.pi_pos
  -- the norm of the split
  have hR : ∀ θ, ‖R θ‖ ≤ ‖s.leg θ‖ * ‖s.vertex θ‖ + ‖s.vertex' θ‖ * ‖s.leg θ‖ +
      ‖s.leg θ‖ * ‖s.loop θ‖ * ‖s.leg θ‖ := fun θ ↦ by
    have a := l2_opNorm_mul (s.leg θ)ᴴ (s.vertex θ)
    have b := l2_opNorm_mul (s.vertex' θ)ᴴ (s.leg θ)
    have c := l2_opNorm_mul ((s.leg θ)ᴴ * s.loop θ) (s.leg θ)
    have d := l2_opNorm_mul (s.leg θ)ᴴ (s.loop θ)
    rw [l2_opNorm_conjTranspose] at a b d
    have d' := mul_le_mul_of_nonneg_right d (norm_nonneg (s.leg θ))
    rw [s.apply_eq θ]
    linarith [norm_add₃_le (a := (s.leg θ)ᴴ * s.vertex θ) (b := (s.vertex' θ)ᴴ * s.leg θ)
      (c := (s.leg θ)ᴴ * s.loop θ * s.leg θ)]
  have hl := s.norm_leg_le
  have hτ := s.norm_vertex_le
  have hτ' := s.norm_vertex'_le
  have hL := s.norm_loop_le
  refine ⟨fun θ ↦ ⟨?_, ?_⟩, fun θ ↦ ?_, fun θ ↦ ?_⟩
  · -- `R(θ) v(θ) = 0`
    rw [s.apply_eq θ, add_mulVec, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
      s.vertex_mulVec_d1sym, s.leg_mulVec_d1sym]
    simp
  · -- `v(θ)^* R(θ) = 0`
    have h₁ : star (d1sym θ) ᵥ* (s.leg θ)ᴴ = 0 := by
      rw [← star_mulVec, s.leg_mulVec_d1sym, star_zero]
    have h₂ : star (d1sym θ) ᵥ* (s.vertex' θ)ᴴ = 0 := by
      rw [← star_mulVec, s.vertex'_mulVec_d1sym, star_zero]
    simp only [s.apply_eq θ, vecMul_add, ← vecMul_vecMul, h₁, h₂, zero_vecMul, add_zero]
  · -- `‖R(θ)‖ ≤ K |θ|³` for `|θ| ≤ π`
    intro hθ
    set N := ∑ μ, θ μ ^ 2
    have hN : 0 ≤ N := by positivity
    set x := N ^ (1 / 2 : ℝ)
    have hx : 0 ≤ x := by positivity
    have hNx : N = x ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN]
      norm_num
    have hx3 : N ^ (3 / 2 : ℝ) = x ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN]
      norm_num
    have hxπ : x ≤ Real.pi := by
      have : Real.pi = (Real.pi ^ 2) ^ ((1 : ℝ) / 2) := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hπ.le]
      rw [this]
      exact Real.rpow_le_rpow hN hθ (by norm_num)
    have hv := norm_le_of_mulVec_d1sym_eq_zero_of_lipschitzAt hC hπ s.vertex_mulVec_d1sym
      s.norm_vertex_sub_le hτ θ
    have hv' := norm_le_of_mulVec_d1sym_eq_zero_of_lipschitzAt hC hπ s.vertex'_mulVec_d1sym
      s.norm_vertex'_sub_le hτ' θ
    have hlθ : ‖s.leg θ‖ ≤ C * x ^ 2 := by
      rw [← hNx]
      exact s.norm_leg_le_sq θ
    rw [hx3]
    set C' := C + 2 * C / Real.pi
    have hC' : 0 ≤ C' := by positivity
    have e₁ : ‖s.leg θ‖ * ‖s.vertex θ‖ ≤ C * x ^ 2 * (C' * x) :=
      mul_le_mul hlθ hv (norm_nonneg _) (by positivity)
    have e₂ : ‖s.vertex' θ‖ * ‖s.leg θ‖ ≤ C' * x * (C * x ^ 2) :=
      mul_le_mul hv' hlθ (norm_nonneg _) (by positivity)
    have e₃ : ‖s.leg θ‖ * ‖s.loop θ‖ * ‖s.leg θ‖ ≤ C * x ^ 2 * C * (C * x ^ 2) :=
      mul_le_mul (mul_le_mul hlθ (hL θ) (norm_nonneg _) (by positivity)) hlθ (norm_nonneg _)
        (by positivity)
    have e₄ : C * x ^ 2 * C * (C * x ^ 2) ≤ Real.pi * C ^ 3 * x ^ 3 := by
      have : x ^ 4 ≤ Real.pi * x ^ 3 := by
        rw [show x ^ 4 = x * x ^ 3 by ring]
        exact mul_le_mul_of_nonneg_right hxπ (by positivity)
      calc C * x ^ 2 * C * (C * x ^ 2) = C ^ 3 * x ^ 4 := by ring
        _ ≤ C ^ 3 * (Real.pi * x ^ 3) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = Real.pi * C ^ 3 * x ^ 3 := by ring
    have hK : 2 * C * C' + Real.pi * C ^ 3 ≤ currentTermSplitConst C := by
      unfold currentTermSplitConst
      have : 0 ≤ 2 * C ^ 2 + C ^ 3 := by positivity
      linarith
    calc ‖R θ‖ ≤ (2 * C * C' + Real.pi * C ^ 3) * x ^ 3 := by nlinarith [hR θ]
      _ ≤ currentTermSplitConst C * x ^ 3 := by gcongr
  · -- `‖R(θ)‖ ≤ K` for all `θ`
    have e₁ : ‖s.leg θ‖ * ‖s.vertex θ‖ ≤ C * C := mul_le_mul (hl θ) (hτ θ) (norm_nonneg _) hC
    have e₂ : ‖s.vertex' θ‖ * ‖s.leg θ‖ ≤ C * C := mul_le_mul (hτ' θ) (hl θ) (norm_nonneg _) hC
    have e₃ : ‖s.leg θ‖ * ‖s.loop θ‖ * ‖s.leg θ‖ ≤ C * C * C :=
      mul_le_mul (mul_le_mul (hl θ) (hL θ) (norm_nonneg _) hC) (hl θ) (norm_nonneg _)
        (by positivity)
    have : 0 ≤ 2 * C * (C + 2 * C / Real.pi) + Real.pi * C ^ 3 := by positivity
    unfold currentTermSplitConst
    nlinarith [hR θ]

end CurrentPolarisationSplit

end CoreLean.WilsonLoop
