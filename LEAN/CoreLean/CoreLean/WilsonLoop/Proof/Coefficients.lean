import CoreLean.WilsonLoop.Cluster.ClusterGas
import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecificLimits.Normed

/-!
# The line and corner coefficients

The coefficients of the step factor ([WL] `def:step-factor`) are formed from the densities of the
line gas and of the bent-path gas (`CoreLean.WilsonLoop.ClusterGas.density`), gases of weighted
clusters on `ℤ`: the line coefficient `κ_v` is the sum of the density of the line gas over one
period (`eq:line-coefficient`), the coefficient `μ^𝐑` of an `𝐑`-step its mean over one period
(`eq:r-coefficients`), and the corner coefficient `ζ_{v,w}` (or `ζ^𝐑`) the sum over `ℤ` of the
excess of the density of the bent path over those of its two rays (`eq:corner-coefficient`).
This file defines them for arbitrary cluster gases on `ℤ` and proves the bounds of
`lem:coefficients` which follow from bounds on the densities.

## Main definitions

* `ClusterGas.lineCoeff`: `κ = Σ_{b=0}^{p-1} a(b)` (`eq:line-coefficient`).
* `ClusterGas.meanLineCoeff`: `μ = (1/p) Σ_{b=0}^{p-1} a(b)` (`eq:r-coefficients`).
* `ClusterGas.cornerExcess`, `ClusterGas.cornerCoeff`: `a_{v,w}(b) - k_{v,w}(b)` and
  `ζ = Σ_{b ∈ ℤ} (a_{v,w}(b) - k_{v,w}(b))` (`eq:corner-coefficient`, `eq:r-coefficients`).

## Main statements

* `ClusterGas.norm_lineCoeff_le`, `ClusterGas.norm_meanLineCoeff_le`: `|κ| ≤ pC` and `|μ| ≤ C` if
  `|a| ≤ C` (`lem:coefficients`(i)).
* `ClusterGas.summable_norm_cornerExcess`, `ClusterGas.norm_cornerCoeff_le`: exponential decay of
  `a_{v,w} - k_{v,w}` gives the absolute convergence of `ζ` and `|ζ| ≤ C(1 + y)/(1 - y)`
  (`lem:coefficients`(ii), `eq:corner-coefficient-bound`).

## References

* [WL] `Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:coefficients`,
  `eq:line-coefficient`, `eq:corner-coefficient`, `lem:coefficients`, `def:r-coefficients`,
  `def:step-factor`.
-/

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

namespace ClusterGas

variable {K K₁ K₂ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The line coefficients -/

/-- **The line coefficient** ([WL] `eq:line-coefficient`): `κ = Σ_{b=0}^{p-1} a(b)`, the sum of
the density over one period. -/
def lineCoeff (g : ClusterGas K ℤ E) (p : ℕ) : E := ∑ b ∈ range p, g.density b

/-- **The line coefficient of an `𝐑`-step** ([WL] `eq:r-coefficients`):
`μ = (1/p) Σ_{b=0}^{p-1} a(b)`, the mean of the density over one period. The source has `p ≥ 1`;
here `p = 0` is allowed, with `meanLineCoeff g 0 = 0` (the empty sum, and `(0 : ℝ)⁻¹ = 0`). -/
def meanLineCoeff (g : ClusterGas K ℤ E) (p : ℕ) : E := (p : ℝ)⁻¹ • g.lineCoeff p

/-- The bound on the line coefficient of [WL] `lem:coefficients`(i): `|κ| ≤ pC` if `|a| ≤ C`. -/
theorem norm_lineCoeff_le (g : ClusterGas K ℤ E) (p : ℕ) {C : ℝ}
    (hC : ∀ b, ‖g.density b‖ ≤ C) : ‖g.lineCoeff p‖ ≤ p * C := by
  refine (norm_sum_le _ _).trans ?_
  simpa using sum_le_sum fun b (_ : b ∈ range p) => hC b

/-- The bound on the line coefficient of an `𝐑`-step: `|μ| ≤ C` if `|a| ≤ C`. -/
theorem norm_meanLineCoeff_le (g : ClusterGas K ℤ E) (p : ℕ) {C : ℝ}
    (hC : ∀ b, ‖g.density b‖ ≤ C) : ‖g.meanLineCoeff p‖ ≤ C := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simpa [meanLineCoeff] using (norm_nonneg _).trans (hC 0)
  rw [meanLineCoeff, norm_smul, norm_inv, Real.norm_natCast, inv_mul_le_iff₀ (by positivity)]
  exact g.norm_lineCoeff_le p hC

/-! ### The corner coefficients -/

/-- The excess of the bent path over its two rays at the position `b` ([WL]
`eq:corner-coefficient`): `a_{v,w}(b) - k_{v,w}(b)`, with `k_{v,w}(b)` the density of the
incoming line `gIn` for `b < 0` and of the outgoing line `gOut` for `b ≥ 0`. -/
def cornerExcess (gB : ClusterGas K ℤ E) (gIn : ClusterGas K₁ ℤ E) (gOut : ClusterGas K₂ ℤ E)
    (b : ℤ) : E :=
  gB.density b - if b < 0 then gIn.density b else gOut.density b

/-- **The corner coefficient** ([WL] `eq:corner-coefficient`):
`ζ = Σ_{b ∈ ℤ} (a_{v,w}(b) - k_{v,w}(b))`. -/
def cornerCoeff (gB : ClusterGas K ℤ E) (gIn : ClusterGas K₁ ℤ E) (gOut : ClusterGas K₂ ℤ E) :
    E :=
  ∑' b, cornerExcess gB gIn gOut b

/-- **Absolute convergence of the corner coefficient** ([WL] `lem:coefficients`(ii)): if
`|a_{v,w}(b) - k_{v,w}(b)| ≤ C y^{|b|}` with `|y| < 1`, the series of `ζ` converges
absolutely. -/
theorem summable_norm_cornerExcess (gB : ClusterGas K ℤ E) (gIn : ClusterGas K₁ ℤ E)
    (gOut : ClusterGas K₂ ℤ E) {C y : ℝ} (hy : |y| < 1)
    (h : ∀ b, ‖cornerExcess gB gIn gOut b‖ ≤ C * y ^ b.natAbs) :
    Summable fun b => ‖cornerExcess gB gIn gOut b‖ :=
  ((summable_pow_natAbs_of_abs_lt_one hy).mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _) h

/-- **The bound on the corner coefficient** ([WL] `lem:coefficients`(ii),
`eq:corner-coefficient-bound`): if `|a_{v,w}(b) - k_{v,w}(b)| ≤ C y^{|b|}` with `|y| < 1`, then
`|ζ| ≤ C(1 + y)/(1 - y)`. -/
theorem norm_cornerCoeff_le (gB : ClusterGas K ℤ E) (gIn : ClusterGas K₁ ℤ E)
    (gOut : ClusterGas K₂ ℤ E) {C y : ℝ} (hy : |y| < 1)
    (h : ∀ b, ‖cornerExcess gB gIn gOut b‖ ≤ C * y ^ b.natAbs) :
    ‖cornerCoeff gB gIn gOut‖ ≤ C * ((1 + y) / (1 - y)) :=
  tsum_of_norm_bounded ((hasSum_pow_natAbs_of_abs_lt_one hy).mul_left C) h

end ClusterGas

end CoreLean.WilsonLoop
