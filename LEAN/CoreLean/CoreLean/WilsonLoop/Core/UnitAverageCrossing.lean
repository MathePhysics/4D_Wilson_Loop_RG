module

public import CoreLean.WilsonLoop.Core.UnitAverageEstimates

/-!
# The bonds which cross from one block of `c` to the other in the linear part of `eq:unit-average`

The central bond `b_0(c)` of a bond `c = (μ, y)` of the block lattice is one of the `L³` bonds of
the unit lattice which go from the block `B^1(c_-)` to the block `B^1(c_+)`: the bonds
`(μ, L y + v)` with `v_μ = h`, `|v_σ| ≤ h`, `L = 2h + 1`.  Each of them enters the average of `c` as
the central bond does (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, the remark before
`lem:unit-average-bond`): it lies on no path inside a block, and on `L` of the straight paths
`[x, x + L e_μ]`, `x ∈ B^1(c_-)`, so that at the trivial field `L Q̃ δ_b Z = L⁻³ Z`.  Near the
trivial field the linear part differs by at most `4 ‖A‖_c / r_0²` (the proof of
`lem:unit-average-bond`(i)), which is at most `L⁻³/8`; so `Z ↦ (Q̃ δ_b Z)(c)` is injective at every
crossing bond `b`, as `q_c` is.

## Main statements

* `CoreLean.WilsonLoop.smul_unitQ_one_single_ofs` gives `L Q̃ δ_b Z = L⁻³ Z` at the trivial field.
* `CoreLean.WilsonLoop.IsNearTrivialWith.eq_zero_of_unitQ_single_ofs_eq_zero`: the injectivity of
  `Z ↦ (Q̃ δ_b Z)(c)`.

## Implementation notes

* `Core/UnitAverageTrivial.lean` computes the line sums and the linear part at a crossing bond.
  `Core/UnitAverageLinearPart.lean` bounds the change in the linear part on every form.

## References

* Core, `def:block-paths`, `def:unit-average`, `lem:unit-average-bond`(i).
-/

@[expose] public section

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open AverageHolo LatticePaths

variable {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)] {G : GaugeGroup N} {V : Config N (L * m)}
  {c : Fin 4 × Site m} {v : Fin 4 → ℤ}

/-- **`L Q̃ δ_b Z = L⁻³ Z` at a crossing bond `b` of `c`, at the trivial field**
(`RelativeAverage.Qpl_oneC_single_ofs`): the bond `b = (μ, L y + v)`, `c = (μ, y)`, `v` an offset of
the block with `v_μ = ⌊L/2⌋`. -/
theorem smul_unitQ_one_single_ofs (hr : 0 < r) (hL : Odd L) (hm : 2 ≤ m)
    (hv : AxialReference.InM (L / 2) v) (hvμ : v c.1 = (L / 2 : ℕ)) (Z : Mat) :
    (L : ℂ) • unitQ r L (1 : Config N (L * m)) (Form1.single (c.1, ofs (scaleSite L c.2) v) Z)
      c.1 c.2 = ((L : ℂ) ^ 3)⁻¹ • Z := by
  have hQ := RelativeAverage.Qpl_oneC_single_ofs (N := N)
    ((Nat.four_mul_div_two_add_two_le_mul_iff hL).2 hm) (scaleSite L c.2) hv hvμ Z
  rw [Nat.two_mul_div_two_add_one_of_odd hL, RelativeAverage.oneC_eq_one] at hQ
  rw [unitQ_apply_eq_Qpl hL (Config.avgLoopsLtAt_one (μ := c.1) (y := c.2) hr), hQ]

/-- **`Z ↦ (Q̃ δ_b Z)(c)` is injective at every crossing bond `b` of `c`** under the hypothesis of
`lem:unit-average-bond`: with the gauge `u` of the hypothesis and `W = Ad_u Z`,
`L (Q̃ δ_b Z)(c) = L (Q̃(e^{iA}) δ_b W)(c)` is within `4 ‖A‖_c ‖W‖ / r_0² ≤ ‖W‖/(8 L³)` of
`L⁻³ W`.  For the central bond this is the invertibility of `q_c` (`isUnit_unitQc`). -/
theorem IsNearTrivialWith.eq_zero_of_unitQ_single_ofs_eq_zero {u : Site (L * m) → GLN}
    {A : Form1 N (L * m)} (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) (hv : AxialReference.InM (L / 2) v)
    (hvμ : v c.1 = (L / 2 : ℕ)) {Z : Mat}
    (hZ : unitQ r L V (Form1.single (c.1, ofs (scaleSite L c.2) v) Z) c.1 c.2 = 0) : Z = 0 := by
  have h0 := unitRadius_pos hr.pos hL.pos
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 hL.pos
  rw [h.unitQ_apply_eq hL hm, RelativeAverage.AdF_single] at hZ
  set w := u (c.1, ofs (scaleSite L c.2) v).2
  have hle := norm_smul_unitQ_moveC_one_sub_le (c := c) hr hL hm
    (h.blockNorm_le.trans_lt (unitNearRadius_lt_unitRadius_div_four hr.pos hL.pos))
    (Form1.single (c.1, ofs (scaleSite L c.2) v) (Ad w Z))
  rw [hZ, smul_zero, zero_sub, norm_neg, smul_unitQ_one_single_ofs hr.pos hL hm hv hvμ, norm_smul,
    Form1.norm_single, norm_inv, norm_pow, Complex.norm_natCast] at hle
  have hA : 4 * blockNorm L c A / unitRadius r L ^ 2 ≤ ((L : ℝ) ^ 3)⁻¹ / 8 := by
    have := h.blockNorm_le
    rw [unitNearRadius, le_div_iff₀ (by positivity)] at this
    rw [div_le_div_iff₀ (by positivity) (by positivity), inv_mul_eq_div,
      le_div_iff₀ (by positivity)]
    linarith
  have hW : Ad w Z = 0 := by
    have h3 : 0 < ((L : ℝ) ^ 3)⁻¹ := by positivity
    have := hle.trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
    exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg (Ad w Z)])
  have hZ' := congrArg (Ad w⁻¹) hW
  rwa [← Ad_mul, inv_mul_cancel, Ad_one, show Ad w⁻¹ (0 : Mat) = 0 by simp [Ad]] at hZ'

end WilsonLoop

end CoreLean
