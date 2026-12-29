module

public import CoreLean.WilsonLoop.Core.Minimiser

/-!
# The bound `a^v_1` of `thm:minimiser` is small against `r_G`

The numbers of `thm:minimiser` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) satisfy
`2B₃a^v_1 ≤ a^v_0 ≤ L⁻²c'_4` with `B₃ ≥ 1`; with `L⁻²c'_4 ≤ c₂` (in Lean, `a^v_0 ≤ c₂` stands for
the Core's bound, `MinimiserConstants.a₀v_le_regAvgSmallConst`) and `√N · 8L²c₂ ≤ r_G`
(`lem:average-domain`, `prop:regular-averages`), the bound `a^v_1` of the regularity of the data is
at most `r_G/(16√N L²)`, in particular at most `r_G`.  So a field bounded by `C_dε₁` with
`C'_dε₁ ≤ a^v_1` (`thm:background-field`) lies in the ball of radius `r_G` on which the logarithm
of `G` is read (`lem:logarithm`(ii)); this is how the smallness `C_dε₁ ≤ r_G` behind (H2) of the
chain (`prop:chain-identities`) follows from (H1).

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.two_mul_a₁v_le_a₀v`: `2a^v_1 ≤ a^v_0`.
* `CoreLean.WilsonLoop.MinimiserConstants.le_regAvgSmallConst_of_two_mul_le`: `x ≤ c₂` for
  `2x ≤ a^v_1`.
* `CoreLean.WilsonLoop.MinimiserConstants.sqrt_mul_sixteen_mul_a₁v_le`: `√N · 16L²a^v_1 ≤ r_G`.
* `CoreLean.WilsonLoop.MinimiserConstants.a₁v_le_r`: `a^v_1 ≤ r_G`.

## References

* Core, `thm:minimiser`, `lem:average-domain`, `prop:regular-averages`, `lem:logarithm`,
  `thm:background-field`, (H1), (H2).
-/

@[expose] public section

namespace CoreLean.WilsonLoop.MinimiserConstants

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  (K : MinimiserConstants G r L)

/-- `2a^v_1 ≤ 2B₃a^v_1 ≤ a^v_0` (`thm:minimiser`, `B₃ ≥ 1`). -/
theorem two_mul_a₁v_le_a₀v : 2 * K.a₁v ≤ K.a₀v := by
  nlinarith [K.two_mul_B₃_mul_a₁v_le, K.one_le_B₃, K.a₁v_pos]

/-- **A number `x` with `2x ≤ a^v_1` is small enough for the averages** (`thm:minimiser`,
`prop:regular-averages`(ii)): `x ≤ c₂`, since `2a^v_1 ≤ a^v_0 ≤ c₂`.  With `x = L²α` it is the
condition under which a field with plaquettes at most `α(a₀/a_i)²` has averages which are regular
data with the constant `2L²α ≤ a^v_1`. -/
theorem le_regAvgSmallConst_of_two_mul_le {x : ℝ} (hx : 2 * x ≤ K.a₁v) :
    x ≤ regAvgSmallConst G r L := by
  linarith [K.two_mul_a₁v_le_a₀v, K.a₀v_le_regAvgSmallConst, K.a₁v_pos]

/-- **`√N · 16L²a^v_1 ≤ r_G`** (`thm:minimiser`, `prop:regular-averages`): `2a^v_1 ≤ a^v_0 ≤ c₂`
and `√N · 8L²c₂ ≤ r_G`. -/
theorem sqrt_mul_sixteen_mul_a₁v_le : Real.sqrt N * (16 * (L : ℝ) ^ 2 * K.a₁v) ≤ r := by
  have h₂ : 2 * K.a₁v ≤ regAvgSmallConst G r L :=
    K.two_mul_a₁v_le_a₀v.trans K.a₀v_le_regAvgSmallConst
  refine le_trans ?_ (sqrt_mul_regAvgSmallConst_le G K.L_pos)
  have : 16 * (L : ℝ) ^ 2 * K.a₁v ≤ 8 * (L : ℝ) ^ 2 * regAvgSmallConst G r L := by
    nlinarith [sq_nonneg (L : ℝ)]
  exact mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _)

/-- **`a^v_1 ≤ r_G`** (`sqrt_mul_sixteen_mul_a₁v_le`, with `√N ≥ 1` and `L ≥ 1`): a field bounded by
`C_dε₁ ≤ C'_dε₁ ≤ a^v_1` lies in the ball of radius `r_G` on which the logarithm of `G` is read. -/
theorem a₁v_le_r : K.a₁v ≤ r := by
  have hN : (1 : ℝ) ≤ Real.sqrt N :=
    Real.one_le_sqrt.2 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N))
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast K.L_pos
  have h16 : K.a₁v ≤ 16 * (L : ℝ) ^ 2 * K.a₁v := by
    nlinarith [K.a₁v_pos, one_le_pow₀ (n := 2) hL]
  refine h16.trans (le_trans ?_ K.sqrt_mul_sixteen_mul_a₁v_le)
  exact le_mul_of_one_le_left (by nlinarith [K.a₁v_pos, one_le_pow₀ (n := 2) hL]) hN

end CoreLean.WilsonLoop.MinimiserConstants
