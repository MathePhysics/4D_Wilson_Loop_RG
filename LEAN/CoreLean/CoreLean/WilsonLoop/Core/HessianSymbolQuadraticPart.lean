module

public import CoreLean.WilsonLoop.Core.HessianDefectSymbols
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.WeakSecond
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The part of second order of the symbol of the Hessian at `0`

Supplement `S-prop:bare-polarisation`, Step 2: "`Ĵ₁(ξ) = 𝐇₀(ξ) b̂ = O(|ξ|²)`", and Step 3: the
constant current `j` of size `C|ξ|²`.  The scalar symbol `𝐇₀(p)` of the Hessian at `U = 1`
vanishes at `p = 0` with its derivative (`scalarStencilSymbol_hessShift_hessCoeff_zero`,
`hasFDerivAt_scalarStencilSymbol_hessShift_hessCoeff`), so its leading part at `0` is the
quadratic form `k(ξ) = ½ D² 𝐇₀(0)(ξ, ξ)`.

## Main definitions

* `hessianSymbolSecondFDeriv u v`: the matrix `D² 𝐇₀(0)(u, v)`.
* `hessianSymbolQuadraticPart ξ`: the matrix `k(ξ) = ½ D² 𝐇₀(0)(ξ, ξ)`.

## Main statements

* `contDiff_scalarStencilSymbol`: the scalar symbol of a stencil is smooth.
* `weaklyHasSecondFDerivAt_scalarStencilSymbol_hessShift_hessCoeff`: `𝐇₀` has the second
  derivative `hessianSymbolSecondFDeriv` at `0`.
* `exists_norm_hessianSymbolQuadraticPart_apply_le`: its entries are `O(|ξ|²)`.

## References

* Supplement `S-prop:bare-polarisation`, Steps 2 and 3.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-- **The scalar symbol of a stencil is smooth** as a map into the matrices with the operator
norm (`weaklyContDiff_scalarStencilSymbol`). -/
theorem contDiff_scalarStencilSymbol {P ι' ι : Type*} [Fintype P] [Fintype ι'] [Fintype ι]
    [DecidableEq ι] {d : ℕ} (v : P → Fin d → ℤ) (c : P → ι' → ι → ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (scalarStencilSymbol v c) :=
  (weaklyContDiff_scalarStencilSymbol v c).contDiff

/-- **The second derivative at `0` of the scalar symbol of the Hessian**: the matrix
`D² 𝐇₀(0)(u, v)`, `𝐇₀(p)` the scalar symbol of `𝐇(1) = ∂ᵀ ∂`
(`scalarStencilSymbol hessShift hessCoeff`), which vanishes at `p = 0` with its derivative
(Supplement `S-prop:bare-polarisation`, Step 2: "`Ĵ₁(ξ) = 𝐇₀(ξ) b̂ = O(|ξ|²)`"; its value on the
diagonal is twice the symbol of the constant current `j` of Step 3). -/
def hessianSymbolSecondFDeriv (u v : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 4) (Fin 4) ℂ :=
  fderiv ℝ (fderiv ℝ (scalarStencilSymbol (ι' := Fin 4) (ι := Fin 4) hessShift hessCoeff)) 0 u v

/-- The scalar symbol of the Hessian has the second derivative `hessianSymbolSecondFDeriv` at
`0`. -/
theorem weaklyHasSecondFDerivAt_scalarStencilSymbol_hessShift_hessCoeff :
    WeaklyHasSecondFDerivAt ℂ (scalarStencilSymbol (ι' := Fin 4) (ι := Fin 4) hessShift hessCoeff)
      hessianSymbolSecondFDeriv 0 :=
  (contDiff_scalarStencilSymbol (n := 2) hessShift hessCoeff).contDiffAt.weaklyHasSecondFDerivAt

/-- **The part of second order of the symbol of the Hessian at `0`**: the matrix
`k(ξ) = ½ D² 𝐇₀(0)(ξ, ξ)`, `𝐇₀(p)` the scalar symbol of `𝐇(1) = ∂ᵀ ∂`
(`scalarStencilSymbol hessShift hessCoeff`), which vanishes at `p = 0` with its derivative
(Supplement `S-prop:bare-polarisation`, Step 2: "`Ĵ₁(ξ) = 𝐇₀(ξ) b̂ = O(|ξ|²)`"; Step 3: the
constant current `j` of size `C|ξ|²`). -/
def hessianSymbolQuadraticPart (ξ : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 4) (Fin 4) ℂ :=
  (2 : ℝ)⁻¹ • hessianSymbolSecondFDeriv ξ ξ

/-- The part of second order of the symbol of the Hessian is half its second derivative at `0`
on the diagonal. -/
theorem hessianSymbolQuadraticPart_eq (ξ : EuclideanSpace ℝ (Fin 4)) :
    hessianSymbolQuadraticPart ξ = (2 : ℝ)⁻¹ • hessianSymbolSecondFDeriv ξ ξ :=
  rfl

/-- The entries of the part of second order of the symbol of the Hessian are `O(|ξ|²)`. -/
theorem exists_norm_hessianSymbolQuadraticPart_apply_le :
    ∃ c : ℝ, ∀ ξ ρ μ, ‖hessianSymbolQuadraticPart ξ ρ μ‖ ≤ c * ‖ξ‖ ^ 2 := by
  obtain ⟨L, hL⟩ : ∃ L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ]
      Matrix (Fin 4) (Fin 4) ℂ, L = fderiv ℝ (fderiv ℝ
        (scalarStencilSymbol (ι' := Fin 4) (ι := Fin 4) hessShift hessCoeff)) 0 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Fin 4 → Fin 4 → (Matrix (Fin 4) (Fin 4) ℂ →L[ℝ] ℂ),
      ∀ ρ μ M, e ρ μ M = M ρ μ :=
    ⟨fun ρ μ ↦ LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ ρ μ),
      fun _ _ _ ↦ rfl⟩
  refine ⟨∑ ρ, ∑ μ, ‖e ρ μ‖ * ‖L‖, fun ξ ρ μ ↦ ?_⟩
  have h₁ : ‖e ρ μ‖ * ‖L‖ ≤ ∑ ρ, ∑ μ, ‖e ρ μ‖ * ‖L‖ :=
    (Finset.single_le_sum (f := fun μ ↦ ‖e ρ μ‖ * ‖L‖) (fun _ _ ↦ by positivity)
      (Finset.mem_univ μ)).trans (Finset.single_le_sum (f := fun ρ ↦ ∑ μ, ‖e ρ μ‖ * ‖L‖)
        (fun _ _ ↦ by positivity) (Finset.mem_univ ρ))
  have h₂ : ‖(2 : ℝ)⁻¹ • L ξ ξ‖ ≤ ‖L‖ * ‖ξ‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), sq, ← mul_assoc]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (L.le_opNorm₂ ξ ξ)
  calc ‖hessianSymbolQuadraticPart ξ ρ μ‖ = ‖e ρ μ ((2 : ℝ)⁻¹ • L ξ ξ)‖ := by
        rw [he, hL, hessianSymbolQuadraticPart, hessianSymbolSecondFDeriv]
    _ ≤ ‖e ρ μ‖ * ‖(2 : ℝ)⁻¹ • L ξ ξ‖ := (e ρ μ).le_opNorm _
    _ ≤ ‖e ρ μ‖ * (‖L‖ * ‖ξ‖ ^ 2) := by gcongr
    _ = ‖e ρ μ‖ * ‖L‖ * ‖ξ‖ ^ 2 := by ring
    _ ≤ (∑ ρ, ∑ μ, ‖e ρ μ‖ * ‖L‖) * ‖ξ‖ ^ 2 := by gcongr

end CoreLean.WilsonLoop
