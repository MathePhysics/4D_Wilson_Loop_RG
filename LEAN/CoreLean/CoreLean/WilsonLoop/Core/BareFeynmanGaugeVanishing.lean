module

public import CoreLean.WilsonLoop.Core.HessianVertexBlock
public import CoreLean.WilsonLoop.Core.SymbolsAtOneBounds
public import CoreLean.WilsonLoop.Core.VertexSymbolsVanishingBounds

/-!
# The vanishing at zero momenta of the symbols of the Feynman gauge

Supplement `S-prop:bare-polarisation`, Step 2: "`|D₀| ≤ a`", "`|𝐇₂| ≤ C`, `|(DᵀD)₁| ≤ C(a + a')`,
and `|𝐇₁| ≤ C(a + a')`, because `𝐇₁` is a trigonometric polynomial which vanishes at zero
momenta".

The vanishing of the vertices of first order of the level Hessian and of the ghost operator `Dᵀ D`
at zero momenta (`VertexSymbols.FirstOrderVanishesAtZero`) is read off the symbols: the matrix of
the vertex of `𝐇` at `p' = p = 0` vanishes (`levelHessianVertexMatrix_zero`), and the vertices of
`Dᵀ D` are those of a composite whose factors `D₀ = f`, `D₀ᵀ = f^*` vanish at `0`
(`forwardDifferenceSymbol_zero`, `backwardDifferenceSymbol_zero`).  Together with the symbols at
`0`, the symbols of `D`, `Dᵀ` vanish to the order `1` and those of `𝐇` to the order `2`
(`VertexSymbols.VanishesToOrder`): their degrees.

## Main statements

* `levelHessianVertexMatrix_zero`, `firstOrderVanishesAtZero_bareLevelHessianSymbols`: the
  vertices of first order of `𝐇` vanish at zero momenta.
* `firstOrderVanishesAtZero_bareGhostSymbols`: so do those of `Dᵀ D`.
* `vanishesToOrder_bareCovariantDerivativeSymbols`,
  `vanishesToOrder_bareAdjointCovariantDerivativeSymbols`: the symbols of `D`, `Dᵀ` vanish to the
  order `1` at zero momenta.
* `vanishesToOrder_bareLevelHessianSymbols`: the symbols of `𝐇` vanish to the order `2`.

## References

* Supplement `S-prop:bare-polarisation` (Step 2).
-/

@[expose] public section

open Asymptotics Filter Set
open scoped Real Topology LinearMap.ModuleTopology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-! ### The vertices of first order -/

/-- **The matrix of the vertex of first order of the level Hessian vanishes at zero momenta**:
each block `B(ν, κ)` of `H(0, 0)_ν` (`levelHessianVertexMatrix_eq_sum_plaqHessVertexBlock`) has
the coefficients `cos 0 - cos 0`, `(1 + 1)(1 + 1)(1 - 1)/2 - (1 - 1)`, … which vanish. -/
theorem levelHessianVertexMatrix_zero (ν : Fin 4) : levelHessianVertexMatrix 0 0 ν = 0 := by
  rw [levelHessianVertexMatrix_eq_sum_plaqHessVertexBlock]
  refine Finset.sum_eq_zero fun κ _ ↦ ?_
  simp [plaqHessVertexBlock]

/-- **The vertices of first order of the level Hessian vanish at zero momenta** (Supplement
`S-prop:bare-polarisation`, Step 2: "`𝐇₁` is a trigonometric polynomial which vanishes at zero
momenta"): `𝐇₁(0, 0)_ν[X] = H(0, 0)_ν ⊗ ⁅X, ·⁆` (`bondStencilVertexSymbol_levelHessianCoeff`) with
`H(0, 0)_ν = 0`, and `𝐇₁'(0, 0)_μ = 𝐇₁(0, 0)_μ`. -/
theorem firstOrderVanishesAtZero_bareLevelHessianSymbols :
    (bareLevelHessianSymbols hG).FirstOrderVanishesAtZero := by
  have h (ν : Fin 4) (X : LieSpace hG) : (bareLevelHessianSymbols hG).s₁ 0 0 ν X = 0 := by
    simp only [bareLevelHessianSymbols_s₁]
    rw [bondStencilVertexSymbol_levelHessianCoeff, levelHessianVertexMatrix_zero]
    simp only [Matrix.zero_apply, zero_smul]
    exact Representation.cellOperator_zero
  refine ⟨h, fun μ X ↦ ?_⟩
  simp only [bareLevelHessianSymbols_s₁', neg_zero]
  exact h μ X

/-- **The vertices of first order of `Dᵀ D` vanish at zero momenta** (Supplement
`S-prop:bare-polarisation`, Step 2: `|(DᵀD)₁| ≤ C(a + a')`): by the Leibniz rule
(`VertexSymbols.comp`) they are `(Dᵀ)₁ D₀ + D₀ᵀ D₁`, and `D₀ = f`, `D₀ᵀ = f^*` vanish at `0`. -/
theorem firstOrderVanishesAtZero_bareGhostSymbols :
    (bareGhostSymbols hG).FirstOrderVanishesAtZero :=
  (VertexSymbols.FirstOrderVanishesAtZero.comp_of_f₀_zero
    (by simp [bareAdjointCovariantDerivativeSymbols_f₀])
    (by simp [bareCovariantDerivativeSymbols_f₀])).withSymbolZero _

/-! ### The orders of vanishing -/

/-- **The symbols of `D` vanish to the order `1` at zero momenta** (Supplement
`S-prop:bare-polarisation`, Step 2: "`|D₀| ≤ a`"): `D₀ = f` vanishes at `0`. -/
theorem vanishesToOrder_bareCovariantDerivativeSymbols :
    (bareCovariantDerivativeSymbols hG).VanishesToOrder 1 :=
  VertexSymbols.vanishesToOrder_one_iff.2 (by simp [bareCovariantDerivativeSymbols_f₀])

/-- **The symbols of `Dᵀ` vanish to the order `1` at zero momenta**: `D₀ᵀ = f^*` vanishes at
`0`. -/
theorem vanishesToOrder_bareAdjointCovariantDerivativeSymbols :
    (bareAdjointCovariantDerivativeSymbols hG).VanishesToOrder 1 :=
  VertexSymbols.vanishesToOrder_one_iff.2 (by simp [bareAdjointCovariantDerivativeSymbols_f₀])

/-- **The symbols of `𝐇` vanish to the order `2` at zero momenta** (Supplement
`S-prop:bare-polarisation`, Step 2: "`|𝐇₁| ≤ C(a + a')`, because `𝐇₁` is a trigonometric
polynomial which vanishes at zero momenta"): `𝐇₀ = O(|p|²)` (`isBigO_hessianSymbol`) vanishes to
the second order at `0`, and the vertices of first order vanish at zero momenta
(`firstOrderVanishesAtZero_bareLevelHessianSymbols`). -/
theorem vanishesToOrder_bareLevelHessianSymbols :
    (bareLevelHessianSymbols hG).VanishesToOrder 2 := by
  have h₀ : (fun p : EuclideanSpace ℝ (Fin 4) ↦
      LinearMap.toContinuousLinearMap ((bareLevelHessianSymbols hG).f₀ p)) =O[𝓝 0]
      fun p ↦ ‖p - 0‖ ^ 2 := by
    rw [bareLevelHessianSymbols_f₀]
    refine (isBigO_hessianSymbol hG (𝓝 0) id).trans (IsBigO.of_bound 1 <|
      Eventually.of_forall fun p ↦ ?_)
    rw [id, Real.rpow_two, sub_zero, one_mul, norm_pow, norm_pow, norm_norm,
      Real.norm_of_nonneg (momentumDist_nonneg p)]
    exact pow_le_pow_left₀ (momentumDist_nonneg p) (momentumDist_le_norm p) 2
  exact (firstOrderVanishesAtZero_bareLevelHessianSymbols hG).vanishesToOrder_two
    (h₀.vanishesToOrder_two le_rfl)

end CoreLean.WilsonLoop
