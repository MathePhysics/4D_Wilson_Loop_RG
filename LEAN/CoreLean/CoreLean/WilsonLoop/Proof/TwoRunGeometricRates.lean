module

public import CoreLean.WilsonLoop.GaugeGroup.Representation
public import CoreLean.WilsonLoop.Geometry
public import CoreLean.WilsonLoop.Proof.StoppingShells

/-!
# The geometric terms of the comparison of two cutoffs — [WL] `eq:cauchy-sequence`

The sequence `a_K` of [WL] `eq:cauchy-sequence` has two geometric terms: the difference
`λ_K` of the leading words of the two runs (`eq:leading-word-difference`) and the cost `b^{(S)}_K`
of the shells of the stopping tests of `ℓ₀` (`eq:stopping-shells`).  Both are constants times
`L^{-κ_h K'}` at the stopping step `K' = K - j_q`, with `j_q` fixed, so that "both `λ_K` and
`b^{(S)}_K` decay geometrically since `j_q` is fixed" (`sec:cauchy-proof`): they are at most
`C ρ^K` with `ρ = L^{-κ_h} < 1`, the geometric term of `ComparisonScales.cauchyRate`.

## Main definitions

* `Ensemble.leadingWordRate`: the number `λ_K` of [WL] `eq:leading-word-difference`.

## Main statements

* `rpow_neg_mul_sub_le_mul_pow`: `L^{-κ (K - j)} ≤ L^{κ j} (L^{-κ})^K`.
* `Ensemble.leadingWordRate_le`, `stoppingShellRate_le`: `λ_K` and `b^{(S)}_K` at `K' = K - j` are
  at most constants times `(L^{-κ})^K`.
* `Ensemble.leadingWordRate_add_stoppingShellRate_le`: `λ_K + b^{(S)}_K ≤ C ρ^K` with
  `ρ = L^{-min(κ, σ)}` for the exponents `κ` of `λ_K` and `σ` of `δ^f_{K'}`, which are both `κ_h`
  in [WL].

## Implementation notes

* The perimeter `P_{K'}(Cᵢ)` of a loop at the spacing `a_{K'}` of the stopping step is `r` times
  its perimeter at the level of the ensemble, for the refinement `r` of the two lattices (`L^{j_q -
  q}` in [WL]), which does not depend on `K`.  The constants `c_h (C_m + C_Y)` and `ε₁` of
  `eq:leading-word-difference` enter as numbers.
* `δ^f_{K'} = C_f (log ĝ_{K'}^{-2})^{r_F} L^{-κ_h K'}` (`cor:tested-quantities`), whose
  coefficient does not depend on `K` ([WL] `sec:configurations`), enters `stoppingShellRate` as
  `D L^{-σ K'}`.

## References

* [WL] `eq:leading-word-difference`, `prop:stopping-shells`, `eq:stopping-shells`,
  `cor:tested-quantities`, `eq:cauchy-sequence`, `sec:cauchy-proof`.
-/

@[expose] public section

noncomputable section

open Real

namespace CoreLean.WilsonLoop

/-- **`L^{-κ (K - j)} ≤ L^{κ j} (L^{-κ})^K`** for `L ≥ 1` and `κ ≥ 0`, with the truncated difference
`K - j`: a geometric sequence in the stopping step `K' = K - j` is geometric in `K`. -/
theorem rpow_neg_mul_sub_le_mul_pow {L κ : ℝ} (hL : 1 ≤ L) (hκ : 0 ≤ κ) (j K : ℕ) :
    L ^ (-(κ * ((K - j : ℕ) : ℝ))) ≤ L ^ (κ * j) * (L ^ (-κ)) ^ K := by
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  rw [← rpow_mul_natCast hL₀.le, ← rpow_add hL₀]
  refine rpow_le_rpow_of_exponent_le hL ?_
  have : (K : ℝ) - j ≤ ((K - j : ℕ) : ℝ) := by
    rcases le_total j K with h | h
    · rw [Nat.cast_sub h]
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
      linarith [(Nat.cast_le (α := ℝ)).2 h]
  nlinarith

/-- `b^{(S)}_K` is linear in `δ^f_{K'}` ([WL] `eq:stopping-shells`). -/
theorem stoppingShellRate_mul (κ C : ℝ) (N : ℕ) (D x : ℝ) :
    stoppingShellRate κ C N (D * x) = stoppingShellRate κ C N D * x := by
  unfold stoppingShellRate
  ring

theorem stoppingShellRate_nonneg {κ C D : ℝ} (hκ : 0 ≤ κ) (N : ℕ) (hD : 0 ≤ D) :
    0 ≤ stoppingShellRate κ C N D := by
  unfold stoppingShellRate
  positivity

/-- **`b^{(S)}_K` decays geometrically in `K`** ([WL] `prop:stopping-shells`, `sec:cauchy-proof`):
with `δ^f_{K'} = D L^{-σ K'}` at `K' = K - j`, `b^{(S)}_K ≤ b^{(S)}(D) L^{σ j} (L^{-σ})^K`. -/
theorem stoppingShellRate_le {κ C D L σ : ℝ} (hκ : 0 ≤ κ) (N : ℕ) (hD : 0 ≤ D) (hL : 1 ≤ L)
    (hσ : 0 ≤ σ) (j K : ℕ) :
    stoppingShellRate κ C N (D * L ^ (-(σ * ((K - j : ℕ) : ℝ)))) ≤
      stoppingShellRate κ C N D * L ^ (σ * j) * (L ^ (-σ)) ^ K := by
  rw [stoppingShellRate_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (rpow_neg_mul_sub_le_mul_pow hL hσ j K)
    (stoppingShellRate_nonneg hκ N hD)

variable {n N : ℕ} {G : GaugeGroup N}

/-- **The difference of the leading words of the two runs** ([WL] `eq:leading-word-difference`):
`λ_K = ∑ᵢ c_{πᵢ} c_h (C_m + C_Y) ε₁ P_{K'}(Cᵢ) L^{-κ_h K'}`, with the constant
`c = c_h (C_m + C_Y)`, the number `ε₁` of `sec:configurations`, the exponent `κ = κ_h` of
`prop:minimiser-distance`, and the perimeter `P_{K'}(Cᵢ) = r P(Cᵢ)` of each loop at the spacing
`a_{K'}` of the stopping step, `r` the refinement of the lattice of the ensemble (module
docstring). -/
def Ensemble.leadingWordRate (E : Ensemble n G) (c ε₁ κ : ℝ) (r : ℕ) (L : ℝ) (K' : ℕ) : ℝ :=
  (E.loops.map fun p ↦ p.2.repConst * c * ε₁ * (r * p.1.perimeter) * L ^ (-(κ * K'))).sum

namespace Ensemble

variable (E : Ensemble n G)

/-- The coefficient `∑ᵢ c_{πᵢ} c_h (C_m + C_Y) ε₁ P_{K'}(Cᵢ)` of `λ_K`, which does not depend on
`K`. -/
def leadingWordCoeff (c ε₁ : ℝ) (r : ℕ) : ℝ :=
  (E.loops.map fun p ↦ p.2.repConst * c * ε₁ * (r * p.1.perimeter)).sum

theorem leadingWordRate_eq (c ε₁ κ : ℝ) (r : ℕ) (L : ℝ) (K' : ℕ) :
    E.leadingWordRate c ε₁ κ r L K' = E.leadingWordCoeff c ε₁ r * L ^ (-(κ * K')) := by
  rw [leadingWordRate, leadingWordCoeff, ← List.sum_map_mul_right]

theorem leadingWordCoeff_nonneg {c ε₁ : ℝ} (hc : 0 ≤ c) (hε₁ : 0 ≤ ε₁) (r : ℕ) :
    0 ≤ E.leadingWordCoeff c ε₁ r :=
  List.sum_nonneg fun x hx ↦ by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
    have := p.2.repConst_nonneg
    positivity

/-- **`λ_K` decays geometrically in `K`** ([WL] `sec:cauchy-proof`): at `K' = K - j`,
`λ_K ≤ Λ L^{κ j} (L^{-κ})^K` with the coefficient `Λ` of `λ_K` (`leadingWordCoeff`). -/
theorem leadingWordRate_le {c ε₁ κ L : ℝ} (hc : 0 ≤ c) (hε₁ : 0 ≤ ε₁) (hκ : 0 ≤ κ) (hL : 1 ≤ L)
    (r j K : ℕ) :
    E.leadingWordRate c ε₁ κ r L (K - j) ≤
      E.leadingWordCoeff c ε₁ r * L ^ (κ * j) * (L ^ (-κ)) ^ K := by
  rw [leadingWordRate_eq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (rpow_neg_mul_sub_le_mul_pow hL hκ j K)
    (E.leadingWordCoeff_nonneg hc hε₁ r)

/-- **The geometric terms of [WL] `eq:cauchy-sequence`**: `λ_K + b^{(S)}_K ≤ C ρ^K` with
`ρ = L^{-min(κ, σ)}`, at the stopping step `K' = K - j`, for the exponent `κ` of `λ_K` and the
exponent `σ` of `δ^f_{K'} = D L^{-σ K'}` (both `κ_h` in [WL]).  For `L > 1` and `κ, σ > 0`,
`0 ≤ ρ < 1` (`rpow_nonneg`, `rpow_lt_one_of_one_lt_of_neg`). -/
theorem leadingWordRate_add_stoppingShellRate_le {c ε₁ κ L κs C D σ : ℝ} (hc : 0 ≤ c)
    (hε₁ : 0 ≤ ε₁) (hκ : 0 ≤ κ) (hL : 1 ≤ L) (hκs : 0 ≤ κs) (Nq : ℕ) (hD : 0 ≤ D)
    (hσ : 0 ≤ σ) (r j K : ℕ) :
    E.leadingWordRate c ε₁ κ r L (K - j) +
        stoppingShellRate κs C Nq (D * L ^ (-(σ * ((K - j : ℕ) : ℝ)))) ≤
      (E.leadingWordCoeff c ε₁ r * L ^ (κ * j) + stoppingShellRate κs C Nq D * L ^ (σ * j)) *
        (L ^ (-min κ σ)) ^ K := by
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hρ (t : ℝ) (ht : min κ σ ≤ t) : (L ^ (-t)) ^ K ≤ (L ^ (-min κ σ)) ^ K :=
    pow_le_pow_left₀ (rpow_nonneg hL₀ _) (rpow_le_rpow_of_exponent_le hL (neg_le_neg ht)) K
  have h₁ := (E.leadingWordRate_le hc hε₁ hκ hL r j K).trans (mul_le_mul_of_nonneg_left
    (hρ κ (min_le_left _ _)) (mul_nonneg (E.leadingWordCoeff_nonneg hc hε₁ r) (rpow_nonneg hL₀ _)))
  have h₂ := (stoppingShellRate_le (C := C) hκs Nq hD hL hσ j K).trans (mul_le_mul_of_nonneg_left
    (hρ σ (min_le_right _ _)) (mul_nonneg (stoppingShellRate_nonneg hκs Nq hD)
      (rpow_nonneg hL₀ _)))
  linarith

end Ensemble

end CoreLean.WilsonLoop
