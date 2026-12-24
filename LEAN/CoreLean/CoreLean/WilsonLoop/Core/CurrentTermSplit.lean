module

public import CoreLean.WilsonLoop.Core.MinimalSymbolBound
public import CoreLean.WilsonLoop.Core.OneLoopTotal
public import CoreLean.WilsonLoop.Core.SecondOrderVanishingMatrix

@[expose] public section

/-!
# The bounds of the symbol of a term of the current from a split

Supplement `S-prop:current-terms` bounds the symbol `Π^{(k)}_𝒥` of the term of the current of the
step `k + 1`.  Its proof writes the part of the second order of `𝒥^{(k)}` as
`⟨Δ_{k+1}B, τB⟩ + ½ ⟨Δ_{k+1}B, R̃ Δ_{k+1}B⟩` (step (c), `S-eq:current-polarisation-split`), with
the leg `j₁ = Q_{k+1}^T Δ_{k+1} B` of `S-eq:current-leg`, `‖Δ_{k+1}(p)‖ ≤ C γ₁ |p|²`, the vertex
`τ = Q_{k+1} Θ₁` and the loop `R̃ = Q_{k+1} 𝓕_{jj} Q_{k+1}^T`, bounds `τ` and `R̃` by
`S-lem:one-loop-lipschitz` (step (d)), shows that `τ` annihilates the gradients (step (e)), and
concludes with `S-lem:second-order-vanishing`(b) (step (f)).

This file proves step (f) for a split along a given leg (`CurrentPolarisationSplit`): a symbol
`R = Δ^* τ + τ'^* Δ + Δ^* R̃ Δ`, with a leg `Δ` which has the properties of `S-eq:current-leg`
(`IsCurrentLeg`) and factors which have those of steps (d)–(e), has the bounds of
`S-prop:current-terms` (`IsCurrentTermSymbol`), with a constant which depends only on the
constant of the split.  The source's leg, the symbol `Δ̂_{k+1}` of the minimal form, is a leg
(`isCurrentLeg_minimalSymbol`).

## Main definitions

* `CoreLean.WilsonLoop.IsCurrentLeg Δ C`: `Δ` annihilates the gradients and
  `‖Δ(θ)‖ ≤ C |θ|²`, `‖Δ(θ)‖ ≤ C`.
* `CoreLean.WilsonLoop.CurrentPolarisationSplit R Δ C`: the symbol `R` is
  `Δ^* τ + τ'^* Δ + Δ^* R̃ Δ` with vertices `τ`, `τ'` which annihilate the gradients and are
  `C`-Lipschitz at `0` on `|θ| ≤ π`, and a loop `R̃`, all bounded by `C`.
* `CoreLean.WilsonLoop.currentTermSplitConst C`: the constant of the bounds which follow.

## Main statements

* `CoreLean.WilsonLoop.isCurrentLeg_minimalSymbol`: `Δ̂_k` is a leg, with a constant uniform in
  `k` (`S-eq:current-leg`).
* `CoreLean.WilsonLoop.CurrentPolarisationSplit.isCurrentTermSymbol`: **step (f) of the proof of
  `S-prop:current-terms`**.

## Implementation notes

* **The vertices and the loop are abstract.**  The leg of a split is a parameter, so that a
  split along `Δ̂_{k+1}` (`minimalSymbol`) is the source's; the vertices and the loop are data of
  the structure, not the source's `τ = Q_{k+1} Θ₁` and `R̃ = Q_{k+1} 𝓕_{jj} Q_{k+1}^T`, which are
  not yet defined in Lean.  Naming the leg does not make a split carry more than the conclusion:
  on `[-π, π]⁴ \ {0}`, `Δ̂_{k+1}(θ)` is invertible on `v(θ)^⊥` with an inverse of norm
  `O(|θ|⁻²)` (the lower bound of `S-eq:coarse-action-bounds`), so a symbol `R` with the bounds of
  `IsCurrentTermSymbol` which vanishes off `(-π, π]⁴ \ {0}` has the split `τ = Δ̂_{k+1}^+ R`,
  `τ' = 0`, `R̃ = 0` along it, up to the constant.  The split carries the content of steps
  (a)–(e) only once its vertex and loop are the named symbols of the source.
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

/-! ### The leg -/

/-- **A leg of a split of the symbol of a term of the current** (Supplement `S-eq:current-leg`:
the leg `j₁ = Q_{k+1}^T Δ_{k+1} B`, with `‖Δ_{k+1}(p)‖ ≤ C γ₁ |p|²`): `Δ(θ)` annihilates the
gradients, `Δ(θ) v(θ) = 0` with `v(θ) = (e^{iθ_μ} - 1)_μ` (`MomentumSymbols.d1sym`), and
`‖Δ(θ)‖ ≤ C |θ|²`, `‖Δ(θ)‖ ≤ C` for all `θ`, `|θ|² = ∑_μ θ_μ²`. -/
structure IsCurrentLeg (Δ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ) (C : ℝ) : Prop where
  /-- The leg annihilates the gradients. -/
  mulVec_d1sym : ∀ θ, Δ θ *ᵥ d1sym θ = 0
  /-- `‖Δ(θ)‖ ≤ C |θ|²`. -/
  norm_le_sq : ∀ θ, ‖Δ θ‖ ≤ C * ∑ μ, θ μ ^ 2
  /-- `‖Δ(θ)‖ ≤ C`. -/
  norm_le : ∀ θ, ‖Δ θ‖ ≤ C

theorem IsCurrentLeg.mono {Δ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ} {C C' : ℝ}
    (h : IsCurrentLeg Δ C) (hC : C ≤ C') : IsCurrentLeg Δ C' where
  mulVec_d1sym := h.mulVec_d1sym
  norm_le_sq θ := (h.norm_le_sq θ).trans (by gcongr)
  norm_le θ := (h.norm_le θ).trans hC

/-- **The source's leg** (Supplement `S-eq:current-leg`): the symbol `Δ̂_k` of the minimal form is
a leg, with the constant `80 γ'_1`, uniformly in the scale `k` (`2r + 1 = L^k`)
(`norm_minimalSymbol_le_sum_sq`, `norm_minimalSymbol_le`, `minimalSymbol_mulVec_d1sym`). -/
theorem isCurrentLeg_minimalSymbol (r : ℕ) :
    IsCurrentLeg (minimalSymbol r) (80 * minimalFormUpperConst) where
  mulVec_d1sym := minimalSymbol_mulVec_d1sym r
  norm_le_sq θ := (norm_minimalSymbol_le_sum_sq r θ).trans <| by
    have := minimalFormUpperConst_pos
    gcongr
    norm_num
  norm_le := norm_minimalSymbol_le r

/-! ### The split of the symbol of a term of the current -/

/-- **The split of the symbol of a term of the current along a leg** (Supplement
`S-prop:current-terms`, steps (c)–(e) of its proof):
`R(θ) = Δ(θ)^* τ(θ) + τ'(θ)^* Δ(θ) + Δ(θ)^* R̃(θ) Δ(θ)` (`S-eq:current-polarisation-split`), where

* the vertices `τ`, `τ'` (the symbol of `τ = Q_{k+1} Θ₁`) annihilate the gradients (step (e)),
  and `‖τ(θ) - τ(0)‖ ≤ C |θ|` for `|θ| ≤ π`, `‖τ(θ)‖ ≤ C` (step (d), `S-lem:one-loop-lipschitz`);
* the loop `R̃ = Q_{k+1} 𝓕_{jj} Q_{k+1}^T` has `‖R̃(θ)‖ ≤ C` (step (d)).

Here `v(θ) = (e^{iθ_μ} - 1)_μ` (`MomentumSymbols.d1sym`) and `|θ|² = ∑_μ θ_μ²`.  The source's
leg is `Δ = Δ̂_{k+1}` (`minimalSymbol`, `isCurrentLeg_minimalSymbol`).  The vertices and the loop
are data of the structure, not the source's symbols (see the implementation notes of the module):
a split along `Δ̂_{k+1}` exists, up to the constant, whenever `R` has the conclusion of
`isCurrentTermSymbol` and vanishes off `(-π, π]⁴ \ {0}`. -/
structure CurrentPolarisationSplit (R Δ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ) (C : ℝ) where
  /-- The vertex `τ(θ)` on the right. -/
  vertex : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ
  /-- The vertex `τ'(θ)` on the left. -/
  vertex' : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ
  /-- The loop `R̃(θ)`. -/
  loop : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ
  /-- `S-eq:current-polarisation-split`. -/
  apply_eq : ∀ θ, R θ = (Δ θ)ᴴ * vertex θ + (vertex' θ)ᴴ * Δ θ + (Δ θ)ᴴ * loop θ * Δ θ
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

variable {R Δ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ} {C : ℝ}

/-- A split of constant `C` is a split of every constant `C' ≥ C`. -/
def mono (s : CurrentPolarisationSplit R Δ C) {C' : ℝ} (hC : C ≤ C') :
    CurrentPolarisationSplit R Δ C' where
  __ := s
  norm_vertex_sub_le θ hθ := (s.norm_vertex_sub_le θ hθ).trans (by gcongr)
  norm_vertex'_sub_le θ hθ := (s.norm_vertex'_sub_le θ hθ).trans (by gcongr)
  norm_vertex_le θ := (s.norm_vertex_le θ).trans hC
  norm_vertex'_le θ := (s.norm_vertex'_le θ).trans hC
  norm_loop_le θ := (s.norm_loop_le θ).trans hC

/-- **Step (f) of the proof of `S-prop:current-terms`**: a symbol with a split of constant
`C ≥ 0` along a leg of constant `C` annihilates the gradients on both sides and has
`‖R(θ)‖ ≤ K |θ|³` for `|θ| ≤ π` and `‖R(θ)‖ ≤ K` for all `θ`, with
`K = currentTermSplitConst C`. -/
theorem isCurrentTermSymbol (s : CurrentPolarisationSplit R Δ C) (hΔ : IsCurrentLeg Δ C)
    (hC : 0 ≤ C) :
    IsCurrentTermSymbol R (currentTermSplitConst C) := by
  have hπ := Real.pi_pos
  -- the norm of the split
  have hR : ∀ θ, ‖R θ‖ ≤ ‖Δ θ‖ * ‖s.vertex θ‖ + ‖s.vertex' θ‖ * ‖Δ θ‖ +
      ‖Δ θ‖ * ‖s.loop θ‖ * ‖Δ θ‖ := fun θ ↦ by
    have a := l2_opNorm_mul (Δ θ)ᴴ (s.vertex θ)
    have b := l2_opNorm_mul (s.vertex' θ)ᴴ (Δ θ)
    have c := l2_opNorm_mul ((Δ θ)ᴴ * s.loop θ) (Δ θ)
    have d := l2_opNorm_mul (Δ θ)ᴴ (s.loop θ)
    rw [l2_opNorm_conjTranspose] at a b d
    have d' := mul_le_mul_of_nonneg_right d (norm_nonneg (Δ θ))
    rw [s.apply_eq θ]
    linarith [norm_add₃_le (a := (Δ θ)ᴴ * s.vertex θ) (b := (s.vertex' θ)ᴴ * Δ θ)
      (c := (Δ θ)ᴴ * s.loop θ * Δ θ)]
  have hl := hΔ.norm_le
  have hτ := s.norm_vertex_le
  have hτ' := s.norm_vertex'_le
  have hL := s.norm_loop_le
  refine ⟨fun θ ↦ ⟨?_, ?_⟩, fun θ ↦ ?_, fun θ ↦ ?_⟩
  · -- `R(θ) v(θ) = 0`
    rw [s.apply_eq θ, add_mulVec, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
      s.vertex_mulVec_d1sym, hΔ.mulVec_d1sym]
    simp
  · -- `v(θ)^* R(θ) = 0`
    have h₁ : star (d1sym θ) ᵥ* (Δ θ)ᴴ = 0 := by
      rw [← star_mulVec, hΔ.mulVec_d1sym, star_zero]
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
    have hlθ : ‖Δ θ‖ ≤ C * x ^ 2 := by
      rw [← hNx]
      exact hΔ.norm_le_sq θ
    rw [hx3]
    set C' := C + 2 * C / Real.pi
    have hC' : 0 ≤ C' := by positivity
    have e₁ : ‖Δ θ‖ * ‖s.vertex θ‖ ≤ C * x ^ 2 * (C' * x) :=
      mul_le_mul hlθ hv (norm_nonneg _) (by positivity)
    have e₂ : ‖s.vertex' θ‖ * ‖Δ θ‖ ≤ C' * x * (C * x ^ 2) :=
      mul_le_mul hv' hlθ (norm_nonneg _) (by positivity)
    have e₃ : ‖Δ θ‖ * ‖s.loop θ‖ * ‖Δ θ‖ ≤ C * x ^ 2 * C * (C * x ^ 2) :=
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
    have e₁ : ‖Δ θ‖ * ‖s.vertex θ‖ ≤ C * C := mul_le_mul (hl θ) (hτ θ) (norm_nonneg _) hC
    have e₂ : ‖s.vertex' θ‖ * ‖Δ θ‖ ≤ C * C := mul_le_mul (hτ' θ) (hl θ) (norm_nonneg _) hC
    have e₃ : ‖Δ θ‖ * ‖s.loop θ‖ * ‖Δ θ‖ ≤ C * C * C :=
      mul_le_mul (mul_le_mul (hl θ) (hL θ) (norm_nonneg _) hC) (hl θ) (norm_nonneg _)
        (by positivity)
    have : 0 ≤ 2 * C * (C + 2 * C / Real.pi) + Real.pi * C ^ 3 := by positivity
    unfold currentTermSplitConst
    nlinarith [hR θ]

end CurrentPolarisationSplit

end CoreLean.WilsonLoop
