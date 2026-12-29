module

public import CoreLean.WilsonLoop.Core.KernelSymbol
public import CoreLean.WilsonLoop.Core.MinimalSymbol
public import CoreLean.WilsonLoop.Core.MomentumSigma
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The symbol of the action at small momenta

The symbol `Δ̂_k(p)` of the action (`minimalSymbol`) is `|p|² δ_{μν} - p_μ p_ν`
(`transverseSymbol`) up to `C|p|³`, uniformly in the scale `k`: this is what the proof of Supplement
`S-prop:gaussian-total` ("The symbols") uses of the action, through the decay and the moments of its
kernel (Core `lem:action-coefficient`(ii),(iii): the moments of `Π^a` are those of the tensor
`δ_{μκ}δ_{νλ} + δ_{μλ}δ_{νκ} - 2δ_{μν}δ_{κλ}`).

Here it is read on the closed form of the symbol.  Its entries are
`Δ̂_{ab}(p) = δ_{ab} Σ_μ σ_{aμ}(p) |∂¹_μ|² - σ_{ab}(p) ∂¹_a conj ∂¹_b` (`minimalSymbol_apply`), with
`∂¹_μ = e^{ip_μ} - 1 = ip_μ + O(p_μ²)`; so the bound reduces to `σ_{μν}(p) = 1 + O(|p|²)`
uniformly in `k` (`MomentumSymbols.abs_sigma_sub_one_le`, `Core/MomentumSigma.lean`).

## Main statements

* `MomentumSymbols.sigma_comm`: `σ_{μν} = σ_{νμ}`.
* `minimalSymbol_zero`: `Δ̂_k(0) = 0`.
* `minimalSymbol_apply`: the entries of `Δ̂_k(p)`.
* `exists_norm_minimalSymbol_sub_transverseSymbol_le`: `‖Δ̂_k(p) - (|p|² - ppᵀ)‖ ≤ C|p|³`, uniformly
  in `k`.

## References

* Supplement, the proof of `S-prop:gaussian-total`, "The symbols".
* Core `lem:action-coefficient`, `prop:momentum-space`(iv), `eq:minimal-form`.
-/

@[expose] public section

open Matrix CoreLean.MomentumSymbols
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- `σ_{μν}(p) = σ_{νμ}(p)`. -/
theorem CoreLean.MomentumSymbols.sigma_comm (r : ℕ) (μ ν : Fin 4) (p : Fin 4 → ℝ) :
    sigma r μ ν p = sigma r ν μ p := by
  simp only [sigma]
  ring

namespace CoreLean.WilsonLoop

/-- `Δ̂_k(0) = 0`: the symbol of the action vanishes at the momentum `0`. -/
@[simp]
theorem minimalSymbol_zero (r : ℕ) : minimalSymbol r 0 = 0 := by
  simp [minimalSymbol, curvatureVector, d1sym]

/-- **The entries of the symbol of the action**:
`Δ̂_{ab}(p) = δ_{ab} Σ_μ σ_{aμ}(p) |∂¹_μ(p)|² - σ_{ab}(p) ∂¹_a(p) conj ∂¹_b(p)`, with
`|∂¹_μ|² = ∂¹_μ conj ∂¹_μ`. -/
theorem minimalSymbol_apply (r : ℕ) (p : Fin 4 → ℝ) (a b : Fin 4) :
    minimalSymbol r p a b =
      (if a = b then ∑ μ, (sigma r a μ p : ℂ) * (d1sym p μ * star (d1sym p μ)) else 0) -
        (sigma r a b p : ℂ) * (d1sym p a * star (d1sym p b)) := by
  have h10 := sigma_comm r 1 0 p
  have h20 := sigma_comm r 2 0 p
  have h30 := sigma_comm r 3 0 p
  have h21 := sigma_comm r 2 1 p
  have h31 := sigma_comm r 3 1 p
  have h32 := sigma_comm r 3 2 p
  simp only [minimalSymbol, curvatureVector, Matrix.sum_apply, Fin.sum_univ_four]
  fin_cases a <;> fin_cases b <;>
    simp [vecMulVec_apply, h10, h20, h30, h21, h31, h32] <;> ring

/-- **The symbol of the action at small momenta** (the proof of Supplement `S-prop:gaussian-total`,
"The symbols", for the part `Π^a_j` of `R_j = Π_j - b_j Π^a_j`; Core `lem:action-coefficient`):
there is a number `C ≥ 0` such that `‖Δ̂_k(p) - (|p|² δ_{μν} - p_μ p_ν)‖ ≤ C|p|³` for every
scale `k` (`2r + 1 = L^k`) and every `p ∈ [-π, π]^4`.  From `σ_{μν} = 1 + O(|p|²)`
(`MomentumSymbols.exists_abs_sigma_sub_one_le_sum_sq`) and `|e^{ip_μ} - 1 - ip_μ| ≤ p_μ²/2`. -/
theorem exists_norm_minimalSymbol_sub_transverseSymbol_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℕ) (p : Fin 4 → ℝ), (∀ i, |p i| ≤ Real.pi) →
      ‖minimalSymbol r p - transverseSymbol p‖ ≤ C * (∑ i, p i ^ 2) ^ (3 / 2 : ℝ) := by
  obtain ⟨Cσ, hCσ, hσ⟩ := exists_abs_sigma_sub_one_le_sum_sq
  set K := 2 * Real.pi * Cσ + 1
  have hK : 0 ≤ K := by positivity
  refine ⟨20 * K, by positivity, fun r p hp ↦ ?_⟩
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  set ρ := ∑ i, p i ^ 2
  set R := Real.sqrt ρ
  have hR₀ : 0 ≤ R := Real.sqrt_nonneg _
  have hρR : ρ = R ^ 2 := (Real.sq_sqrt (by positivity)).symm
  have hpR (μ : Fin 4) : |p μ| ≤ R :=
    Real.abs_le_sqrt (Finset.single_le_sum (fun i _ ↦ sq_nonneg (p i)) (Finset.mem_univ μ))
  have hR : R ≤ 2 * Real.pi := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc ρ ≤ 4 * Real.pi ^ 2 := by exact_mod_cast sum_sq_le_of_abs_le_pi hp
      _ = (2 * Real.pi) ^ 2 := by ring
  have hd (μ : Fin 4) : ‖d1sym p μ‖ ≤ R :=
    Real.norm_exp_I_mul_ofReal_sub_one_le.trans (by rw [Real.norm_eq_abs]; exact hpR μ)
  have hdI (μ : Fin 4) : ‖d1sym p μ - Complex.I * p μ‖ ≤ R ^ 2 / 2 := by
    rw [d1sym]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_sub_le (p μ)).trans ?_
    rw [← sq_abs]
    gcongr
    exact hpR μ
  -- the products `∂¹_a conj ∂¹_b` are `p_a p_b` up to `R³`
  have hX (a b : Fin 4) :
      ‖d1sym p a * star (d1sym p b) - ((p a * p b : ℝ) : ℂ)‖ ≤ R ^ 3 := by
    have e : d1sym p a * star (d1sym p b) - ((p a * p b : ℝ) : ℂ) =
        (d1sym p a - Complex.I * p a) * star (d1sym p b) +
          Complex.I * p a * star (d1sym p b - Complex.I * p b) := by
      simp only [star_sub, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_star, norm_star, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    calc ‖d1sym p a - Complex.I * p a‖ * ‖d1sym p b‖ + |p a| * ‖d1sym p b - Complex.I * p b‖
        ≤ R ^ 2 / 2 * R + R * (R ^ 2 / 2) := by
          gcongr
          exacts [hdI a, hd b, hpR a, hdI b]
      _ = R ^ 3 := by ring
  -- the terms `σ_{ab} ∂¹_a conj ∂¹_b - p_a p_b`
  have hterm (c c' a b : Fin 4) :
      ‖(sigma r c c' p : ℂ) * (d1sym p a * star (d1sym p b)) - ((p a * p b : ℝ) : ℂ)‖ ≤
        K * R ^ 3 := by
    have e : (sigma r c c' p : ℂ) * (d1sym p a * star (d1sym p b)) - ((p a * p b : ℝ) : ℂ) =
        ((sigma r c c' p - 1 : ℝ) : ℂ) * (d1sym p a * star (d1sym p b)) +
          (d1sym p a * star (d1sym p b) - ((p a * p b : ℝ) : ℂ)) := by
      push_cast
      ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
    have hσce : |sigma r c c' p - 1| ≤ Cσ * R ^ 2 := hρR ▸ hσ r c c' p hp hp0
    calc |sigma r c c' p - 1| * (‖d1sym p a‖ * ‖d1sym p b‖) +
          ‖d1sym p a * star (d1sym p b) - ((p a * p b : ℝ) : ℂ)‖
        ≤ Cσ * R ^ 2 * (R * R) + R ^ 3 :=
          add_le_add (mul_le_mul hσce (mul_le_mul (hd a) (hd b) (norm_nonneg _) hR₀)
            (by positivity) (by positivity)) (hX a b)
      _ = Cσ * R * R ^ 3 + R ^ 3 := by ring
      _ ≤ Cσ * (2 * Real.pi) * R ^ 3 + R ^ 3 := by gcongr
      _ = K * R ^ 3 := by ring
  -- the entries are `δ_{ab} Σ_μ (σ_{aμ}|∂¹_μ|² - p_μ²) - (σ_{ab} ∂¹_a conj ∂¹_b - p_a p_b)`
  refine (l2_opNorm_le_of_apply_eq_ite_sum_sub (fun a b ↦ ?_) (fun a μ ↦ hterm a μ μ μ)
    (fun a b ↦ hterm a b a b)).trans_eq ?_
  · rw [Matrix.sub_apply, minimalSymbol_apply, transverseSymbol_apply]
    split_ifs
    · simp only [Finset.sum_sub_distrib, sq]
      push_cast
      ring
    · push_cast
      ring
  rw [Fintype.card_fin, Real.sqrt_pow_eq_rpow (by positivity)]
  norm_num
  ring

end CoreLean.WilsonLoop
