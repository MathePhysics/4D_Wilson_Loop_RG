module

public import CoreLean.WilsonLoop.Core.GaugeParameterOne
public import CoreLean.WilsonLoop.Core.SymbolForm

/-!
# The covariant differences at `U = 1` on plane waves

At the trivial configuration the differences and the Laplacian of the fine lattice act on a
plane wave with values in the matrices as multiplication by their symbols.

## Main statements

* `CoreLean.Dfw_one_planeWave`, `CoreLean.Dbw_one_planeWave`: the forward and the backward
  difference multiply the wave of `q` by `a⁻¹ ∂¹(p)_μ` and by its conjugate, `p` the momentum
  of `q`.
* `CoreLean.Lap_one_planeWave`: the Laplacian multiplies it by `a⁻² Δ₀(p)`.

## Implementation notes

The wave carries an arbitrary matrix `X`, on which the operators at `U = 1` do not act, so no
gauge group is fixed.

## References

Core `def:differences`, `eq:forward-difference`, `eq:backward-difference`, `def:symbols`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

open MomentumSymbols WilsonLoop

variable {N n : ℕ} [NeZero n]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- Forward difference on a fine plane wave (Core `eq:forward-difference`, `def:symbols`). -/
theorem Dfw_one_planeWave (a : ℂ) (q : Site n) (μ : Fin 4) (X : Mat) :
    Dfw a 1 μ (fun x ↦ planeWave q x • X) =
      fun x ↦ planeWave q x • (a⁻¹ * d1sym (momentum q) μ) • X := by
  funext x
  rw [Dfw_one, AddChar.map_add_eq_mul, ← sub_smul, ← gradientSymbol_planeWave_eq_d1sym]
  simp only [gradientSymbol, unit, smul_smul]
  congr 1
  ring

/-- Backward difference on a fine plane wave (Core `eq:backward-difference`, `def:symbols`). -/
theorem Dbw_one_planeWave (a : ℂ) (q : Site n) (μ : Fin 4) (X : Mat) :
    Dbw a 1 μ (fun x ↦ planeWave q x • X) =
      fun x ↦ planeWave q x • (a⁻¹ * star (d1sym (momentum q) μ)) • X := by
  funext x
  rw [Dbw_one, sub_eq_add_neg x, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj,
    ← sub_smul, ← gradientSymbol_planeWave_eq_d1sym]
  simp only [gradientSymbol, unit, smul_smul, star_sub, star_one, Complex.star_def]
  congr 1
  ring

/-- The Laplacian on a fine plane wave (Core `def:differences` (iv), `def:symbols`). -/
theorem Lap_one_planeWave (a : ℂ) (q : Site n) (X : Mat) (x : Site n) :
    Lap a 1 (fun y ↦ planeWave q y • X) x =
      planeWave q x • ((a ^ 2)⁻¹ * (Del0 (momentum q) : ℂ)) • X := by
  simp only [Lap, Dfw_one_planeWave, Dbw_one_planeWave, ← Finset.smul_sum, Del0,
    Complex.ofReal_sum, Finset.mul_sum, Finset.sum_smul]
  congr 1
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  simp only [smul_smul, d1sym, Complex.star_def, Complex.ofReal_pow, ← Complex.conj_mul']
  congr 1
  ring

end CoreLean
