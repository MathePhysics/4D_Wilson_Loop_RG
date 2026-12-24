module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import CoreLean.MomentumFibre
public import CoreLean.WilsonLoop.Core.SecondOrderVanishing

@[expose] public section

/-!
# Second-order vanishing for matrix symbols

The symbols of the one-loop analysis of the Balaban supplement which act on the vector index
alone are `4 × 4` complex matrices `T(θ)` of a momentum `θ ∈ ℝ⁴` (`IsCurrentTermSymbol`,
`IsLevelSymbol`), with `T(θ) v(θ) = 0` for `v(θ) = (e^{iθ_μ} - 1)_μ` (`MomentumSymbols.d1sym`).
This file reads them as the symbols `T(θ) ⊗ 1` on `ℂ⁴ ⊗ W` of `Core/SecondOrderVanishing.lean`
with `W = ℂ`, through `Matrix.toEuclideanCLM`, and states `S-lem:second-order-vanishing`(b) for
them.

## Main statements

* `CoreLean.WilsonLoop.annihilatesPureGauge_toEuclideanCLM_iff`: `T(θ) ⊗ 1` annihilates the pure
  gauge amplitudes iff `T(θ) v(θ) = 0` for all `θ`.
* `CoreLean.WilsonLoop.norm_le_of_mulVec_d1sym_eq_zero`: **`S-lem:second-order-vanishing`(b)**
  for matrix symbols.
* `CoreLean.WilsonLoop.norm_le_of_mulVec_d1sym_eq_zero_of_lipschitzAt`: a bounded matrix symbol
  which annihilates `v` and is Lipschitz at `0` on a ball has `‖T(θ)‖ ≤ C' |θ|` everywhere.

## Implementation notes

`|θ|^γ` is written `(∑_μ θ_μ²)^{γ/2}`, as in `IsCurrentTermSymbol`; the norm of a matrix is the
operator norm of `ℓ²` (`Matrix.Norms.L2Operator`).

## References

* Balaban supplement, `lem:second-order-vanishing`(b), and step (f) of the proof of
  `prop:current-terms`.
-/

open Matrix CoreLean.MomentumSymbols
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-- `‖θ‖^γ = (∑_μ θ_μ²)^{γ/2}` for the Euclidean norm. -/
theorem norm_toLp_rpow (θ : Fin 4 → ℝ) (γ : ℝ) :
    ‖(WithLp.toLp 2 θ : EuclideanSpace ℝ (Fin 4))‖ ^ γ = (∑ μ, θ μ ^ 2) ^ (γ / 2) := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  simp [div_eq_inv_mul, mul_comm]

/-- **The pure gauge amplitudes of a matrix symbol** (with `W = ℂ`): the symbol
`p ↦ T(p) ⊗ 1` on `EuclideanSpace ℂ (Fin 4)` annihilates the pure gauge amplitudes iff
`T(θ) v(θ) = 0` for all `θ`, `v(θ) = (e^{iθ_μ} - 1)_μ`. -/
theorem annihilatesPureGauge_toEuclideanCLM_iff {T : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ} :
    AnnihilatesPureGauge (fun p ↦ toEuclideanCLM (n := Fin 4) (𝕜 := ℂ) (T (WithLp.ofLp p))) ↔
      ∀ θ, T θ *ᵥ d1sym θ = 0 := by
  have hamp (p : EuclideanSpace ℝ (Fin 4)) (w : ℂ) :
      pureGaugeAmplitude p w = w • WithLp.toLp 2 (d1sym (WithLp.ofLp p)) := by
    ext ν
    simp [d1sym, mul_comm]
  refine ⟨fun h θ ↦ ?_, fun h p w ↦ ?_⟩
  · have := h (WithLp.toLp 2 θ) 1
    rw [hamp, one_smul, toEuclideanCLM_toLp] at this
    simpa using congrArg WithLp.ofLp this
  · rw [hamp, map_smul, toEuclideanCLM_toLp, h]
    simp

/-- **`S-lem:second-order-vanishing`(b) for matrix symbols** (with `W = ℂ`): if `T(θ) v(θ) = 0`
for all `θ ∈ ℝ⁴`, `v(θ) = (e^{iθ_μ} - 1)_μ`, and `‖T(θ) - T(0)‖ ≤ M |θ|^γ` with `γ > 0`, then
`T(0) = 0` and `‖T(θ)‖ ≤ M |θ|^γ`, with `|θ|^γ = (∑_μ θ_μ²)^{γ/2}` and the operator norm of
`ℓ²`.  This is `AnnihilatesPureGauge.norm_le_of_norm_sub_le` for `T(θ) ⊗ 1` on `ℂ⁴`. -/
theorem norm_le_of_mulVec_d1sym_eq_zero {T : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ} {M γ : ℝ}
    (hγ : 0 < γ) (hT : ∀ θ, T θ *ᵥ d1sym θ = 0)
    (hM : ∀ θ, ‖T θ - T 0‖ ≤ M * (∑ μ, θ μ ^ 2) ^ (γ / 2)) :
    T 0 = 0 ∧ ∀ θ, ‖T θ‖ ≤ M * (∑ μ, θ μ ^ 2) ^ (γ / 2) := by
  obtain ⟨h₀, h⟩ := (annihilatesPureGauge_toEuclideanCLM_iff.2 hT).norm_le_of_norm_sub_le hγ
    fun p ↦ by
      have h := hM (WithLp.ofLp p)
      rw [← norm_toLp_rpow, WithLp.toLp_ofLp] at h
      simpa only [← map_sub, l2_opNorm_toEuclideanCLM, WithLp.ofLp_zero] using h
  refine ⟨?_, fun θ ↦ ?_⟩
  · simpa using h₀
  · simpa [l2_opNorm_toEuclideanCLM, norm_toLp_rpow] using h (WithLp.toLp 2 θ)

/-- **A bounded symbol which is Lipschitz at `0` on a ball** and annihilates `v` is `O(|θ|)`
everywhere (Balaban supplement, step (f) of the proof of `prop:current-terms`: "`τ` is bounded,
so `‖τ(p) - τ(0)‖ ≤ C|p|` for all `p`, and by (e) and `lem:second-order-vanishing`(b) with
`γ = 1`, `‖τ(p)‖ ≤ C|p|`"): if `T(θ) v(θ) = 0`, `‖T(θ)‖ ≤ C` and `‖T(θ) - T(0)‖ ≤ C |θ|` for
`|θ| ≤ r`, `r > 0`, then `‖T(θ)‖ ≤ (C + 2C/r) |θ|` for all `θ`. -/
theorem norm_le_of_mulVec_d1sym_eq_zero_of_lipschitzAt
    {T : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ} {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (hT : ∀ θ, T θ *ᵥ d1sym θ = 0)
    (hlip : ∀ θ, ∑ μ, θ μ ^ 2 ≤ r ^ 2 → ‖T θ - T 0‖ ≤ C * (∑ μ, θ μ ^ 2) ^ (1 / 2 : ℝ))
    (hbdd : ∀ θ, ‖T θ‖ ≤ C) (θ : Fin 4 → ℝ) :
    ‖T θ‖ ≤ (C + 2 * C / r) * (∑ μ, θ μ ^ 2) ^ (1 / 2 : ℝ) := by
  have key : ∀ θ, ‖T θ - T 0‖ ≤ (C + 2 * C / r) * (∑ μ, θ μ ^ 2) ^ ((1 : ℝ) / 2) := by
    intro θ
    set x := (∑ μ, θ μ ^ 2) ^ ((1 : ℝ) / 2)
    have hx : 0 ≤ x := by positivity
    have h2 : 0 ≤ 2 * C / r := by positivity
    by_cases hθ : ∑ μ, θ μ ^ 2 ≤ r ^ 2
    · calc ‖T θ - T 0‖ ≤ C * x := hlip θ hθ
        _ ≤ (C + 2 * C / r) * x := by gcongr; linarith
    · have hrx : r ≤ x := by
        have : r = (r ^ 2) ^ ((1 : ℝ) / 2) := by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hr.le]
        rw [this]
        exact Real.rpow_le_rpow (by positivity) (not_le.1 hθ).le (by norm_num)
      calc ‖T θ - T 0‖ ≤ ‖T θ‖ + ‖T 0‖ := norm_sub_le _ _
        _ ≤ 2 * C := by linarith [hbdd θ, hbdd 0]
        _ = 2 * C / r * r := by field_simp
        _ ≤ 2 * C / r * x := by gcongr
        _ ≤ (C + 2 * C / r) * x := by gcongr; linarith
  simpa [one_div] using (norm_le_of_mulVec_d1sym_eq_zero one_pos hT (by simpa using key)).2 θ

end CoreLean.WilsonLoop
