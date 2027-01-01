module

public import CoreLean.WilsonLoop.Proof.ComparisonWeights

/-!
# Uniform trial constants for the comparison of two runs — Supplement `lem:young-constants`

The sequence argument `uniform_comparison` of Supplement `lem:young-constants` starts from trial
bounds `E m_i` for the forward errors and `Z w` for the endpoint errors. This file chooses `E` and
`Z`, then a coefficient `η` of the late errors and a bound `γ` on the couplings, before the
sequences, the couplings and the orders `J` and `K` are given.

## Main statements

* `ComparisonScales.exists_strictBound_of_comparisonWeight`: the hypotheses `he₀`, `hweight` and
  `hclose` of `uniform_comparison` at the weights of Supplement `eq:comparison-scales`.

## Implementation notes

The constants are `E = max C₀ (2 (A + Cf) + 1)`, `Z = 2 + 4 B (1 + E)`, `η = 1 / (4 Z)` and
`γ = η / (Cη + 1)`, with `A` and `Cη` of `exists_comparisonWeight_strict_bound`. The bounds on the
sequences and the smallness condition `eq:coupling-smallness` are hypotheses.

## References

Supplement `eq:first-comparison`, `eq:comparison-scales`, `lem:young-constants`,
`eq:coupling-backward`, `eq:coupling-smallness`.
-/

public section

namespace CoreLean.WilsonLoop.ComparisonScales

variable (S : ComparisonScales)

/-- Trial constants for Supplement `lem:young-constants`, uniform in the couplings, the orders `J`
and `K` and the sequences. For a forward system with the weights `m_i = Λ (i + 1) t^i + ĝ_i w` of
`eq:comparison-scales`, the constants `E`, `Z` and `η` satisfy the hypotheses `he₀`, `hweight` and
`hclose` of `uniform_comparison` as soon as the couplings are at most `γ`.

The constant `B` is the one of `uniform_comparison`, for the operation and boundary estimates. It
precedes `E` and `Z`. The number `Bp` includes the step coefficient: it is `a_p B_p` in the source.

Assumed here: the smallness condition `hsmall` (`eq:coupling-smallness`), the initial bound with
the constant `C₀` (expected from the individual estimates), and the bounds
`HasForwardComparisonBounds` on the kernel, the coefficients and the errors (expected from
`eq:first-comparison`, `eq:coupling-backward` and the individual estimates). -/
theorem exists_strictBound_of_comparisonWeight (hS : 0 ≤ S.logPower)
    {c t Cu Cz ag Cδ E₀ Bp B Cf C₀ : ℝ} (hc : 0 < c) (ht : 0 < t) (ht₁ : t < 1) (hCu : 0 ≤ Cu)
    (hCz : 0 ≤ Cz) (hag : 0 ≤ ag) (hCδ : 0 ≤ Cδ) (hE₀ : 0 ≤ E₀) (hB : 0 ≤ B) (hCf : 0 ≤ Cf)
    (hsmall : Bp + ag * Cδ * E₀ * ((1 - t)⁻¹ ^ 2 + 1 + 2 / c) ≤ 1 / 4) :
    ∃ E Z η γ : ℝ, 0 < E ∧ 0 < Z ∧ 0 < η ∧ 0 < γ ∧ 1 + 4 * (B * (1 + E) + η * Z) ≤ Z ∧
      ∀ {J : ℕ} (X : ForwardComparison J) {G : ℕ → ℝ} {gbar : ℝ}, 2 * J ≤ X.K →
        IsCouplingSlope G X.K c gbar → gbar ≤ γ → X.E₀ = E₀ → X.Cδ = Cδ →
        X.m = comparisonWeight (S.logFactor X.K) t (S.comparisonRate X.K) G →
        X.e 0 ≤ C₀ * X.m 0 →
        HasForwardComparisonBounds G J X.K (S.logFactor X.K) t (S.comparisonRate X.K)
          S.aStar Bp ag Cu Cz Cf X.P X.g X.u X.zpol X.f →
        X.e 0 ≤ E * X.m 0 ∧ X.IsStrictBound E (Z * S.comparisonRate X.K) := by
  obtain ⟨A, Cη, hA, hCη, hstrict⟩ := exists_comparisonWeight_strict_bound hc S.two_lt_aStar
    ht ht₁ hCu hCz hag hCδ hE₀ hsmall
  -- First `E`, next `Z`, then `η` with `η Z = 1 / 4`, and last the bound `γ` on the couplings.
  obtain ⟨E, hC₀E, hE⟩ : ∃ E, C₀ ≤ E ∧ 2 * (A + Cf) + 1 ≤ E :=
    ⟨max C₀ (2 * (A + Cf) + 1), le_max_left _ _, le_max_right _ _⟩
  have hE_pos : 0 < E := by linarith
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 2 + 4 * B * (1 + E) := ⟨_, rfl⟩
  have hZ_pos : 0 < Z := by rw [hZ]; positivity
  have hηZ : 1 / (4 * Z) * Z = 1 / 4 := by field_simp
  refine ⟨E, Z, 1 / (4 * Z), 1 / (4 * Z) / (Cη + 1), hE_pos, hZ_pos, by positivity,
    by positivity, by linarith, ?_⟩
  intro J X G gbar hJ hG hγ hXE₀ hXCδ hXm he₀ hX
  have hη : Cη * gbar ≤ 1 / (4 * Z) := by
    have hgbar : 0 ≤ gbar := (hG.pos 0 X.K.zero_le).le.trans (hG.le_bound 0 X.K.zero_le)
    rw [le_div_iff₀ (by positivity)] at hγ
    linarith
  refine ⟨he₀.trans (mul_le_mul_of_nonneg_right hC₀E (X.m_pos 0 X.K.zero_le).le), ?_⟩
  rw [ForwardComparison.IsStrictBound, hXE₀, hXCδ, hXm]
  exact (hstrict hCf hE hZ.ge hZ_pos.le hηZ.le hG hη hJ (S.logFactor_pos X.K)
    (S.rpow_le_comparisonRate hS X.K) hX).2

end CoreLean.WilsonLoop.ComparisonScales
