module

public import CoreLean.WilsonLoop.Core.LaplacianSymbolSecondDiff
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContDiff.JetBoundsDeriv
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.ContDiffOfReal

/-!
# Jet bounds of the symbol of the lattice Laplacian

Supplement `S-prop:bare-polarisation`, Steps 2 and 3: the symbol `s(p) = Σ_μ (2 - 2 cos p_μ)` of
the lattice Laplacian is smooth and vanishes to the second order at `0`, `s(p) ≤ |p|²`.  So along
bounded momenta `p' ≠ 0`, `p = O(p')`, the functions `p ↦ s(p' + kp)` have the jet bounds
(`IsBigOJet`) with the weight `|p'|²` and the cost `|p'|⁻¹` of a derivative: the degree `2` of the
symbol at `0` of `Dᵀ D` and of `h_⊥` on the outer region.

## Main statements

* `isBigOJet_Del0_add_zsmul`: the jet bounds of `p ↦ s(p' + kp)`, with complex values.

## References

* Supplement `S-prop:bare-polarisation` (Steps 2 and 3).
-/

@[expose] public section

open Asymptotics Filter CoreLean.MomentumSymbols
open scoped Topology

namespace CoreLean.WilsonLoop

variable {α : Type*} {l : Filter α} {x' x : α → EuclideanSpace ℝ (Fin 4)} {n : ℕ}

/-- **The jet bounds of the symbol of the lattice Laplacian**: along bounded momenta `p' ≠ 0`,
`p = O(p')`, the symbol `s(p' + kp)`, as a function of `p`, has the jet bounds with the weight
`|p'|²` and the cost `|p'|⁻¹`: `s` is smooth and vanishes to the second order at `0`
(`Del0_ofLp_le_norm_sq`). -/
theorem isBigOJet_Del0_add_zsmul (hx' : x' =O[l] fun _ ↦ (1 : ℝ)) (hx'₀ : ∀ᶠ a in l, x' a ≠ 0)
    (hx : x =O[l] x') (k : ℤ) :
    IsBigOJet ℝ n l (fun a p ↦ (Del0 (x' a + k • p).ofLp : ℂ)) x (fun a ↦ ‖x' a‖ ^ 2)
      fun a ↦ ‖x' a‖⁻¹ := by
  have hs : ContDiff ℝ ⊤ fun p : EuclideanSpace ℝ (Fin 4) ↦ (Del0 p.ofLp : ℂ) :=
    Complex.contDiff_ofReal.comp contDiff_Del0_ofLp
  have h₀ : (fun p : EuclideanSpace ℝ (Fin 4) ↦ (Del0 p.ofLp : ℂ)) =O[𝓝 0]
      fun p ↦ ‖p - 0‖ ^ 2 :=
    IsBigO.of_bound 1 <| Eventually.of_forall fun p ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (Del0_nonneg _), sub_zero, one_mul, norm_pow,
        norm_norm]
      exact Del0_ofLp_le_norm_sq p
  have h := hs.isBigOJet_comp_add_clm (n := n) le_top le_top
    (h₀.vanishesToOrder_two le_rfl) hx' hx'₀ hx (isBigO_refl x' l)
    ((k : ℝ) • ContinuousLinearMap.id ℝ _)
  simpa [Int.cast_smul_eq_zsmul] using h

end CoreLean.WilsonLoop
