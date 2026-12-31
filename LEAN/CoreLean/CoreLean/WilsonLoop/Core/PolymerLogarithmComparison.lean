module

public import CoreLean.WilsonLoop.Core.PolymerExpansion
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.SchwarzInterpolation

/-!
# The logarithms of two polymer sums with close activities

Two families of activities on the same polymers, which satisfy the bound of the Core's
`thm:polymer-logarithm` up to a factor `1/2` and differ by at most `η/2` times this bound, have
polymer logarithms whose terms `𝖤(X)` differ by at most `2 η` times the bound of `𝖤(X)`.

## Main statements

* `CoreLean.WilsonLoop.CubeGrid.norm_polymerLog_sub_le`: Supplement, `lem:quantitative-tools`(iii),
  for the logarithm of a polymer sum.

## Implementation notes

The activities are interpolated by `H_A + t (H_B - H_A)` on the disc `|t| < η⁻¹`, where the bound of
`thm:polymer-logarithm` holds, and the lemma of Schwarz
(`Complex.norm_sub_le_two_mul_mul_of_forall_norm_sub_le`) is applied to `𝖤(X)`. For a given
holomorphic family of activities, with the lemma of Schwarz already applied, see
`CubeGrid.norm_polymerLog_sub_le_of_ball`. The second half of the source's statement, for the terms
of an exponentiation over seeds, needs the Core's `prop:seed-exponentiation` and is not stated here.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`), `lem:quantitative-tools`(iii).
* Core (`BALABAN_CORE.tex`), `thm:polymer-logarithm`.
-/

public section

open CoreLean.PolymerGrid

namespace CoreLean.WilsonLoop.CubeGrid

variable {n : ℕ} [NeZero n] {g : CubeGrid n}

/-- **Expanding, for the logarithm of a polymer sum** (Supplement, `lem:quantitative-tools`(iii)):
if the activities satisfy `|H_A(Z)| ≤ ε e^{-κ d(Z)} / 2` and
`|H_B(Z) - H_A(Z)| ≤ η ε e^{-κ d(Z)} / 2` with `0 ≤ η ≤ 1`, and `ε ≤ c₇ e^{-3κ}`, `κ ≥ κ₂`, then
`|𝖤_B(X) - 𝖤_A(X)| ≤ 2 η C₇ ε e^{-(κ - κ₂) d(X)}` for every union `X` of cubes. -/
theorem norm_polymerLog_sub_le (P : Finset (Finset g.Idx)) (hP : ∀ Z ∈ P, Cubes.IsConn Z)
    {κ ε η : ℝ} (hκ : kappa2 ≤ κ) (hε₀ : 0 ≤ ε) (hε : ε ≤ c7 * Real.exp (-3 * κ)) (hη₀ : 0 ≤ η)
    (hη₁ : η ≤ 1) {HA HB : P → ℂ} (hA : ∀ Z, ‖HA Z‖ ≤ ε * Real.exp (-κ * g.linSize Z.1) / 2)
    (hAB : ∀ Z, ‖HB Z - HA Z‖ ≤ η * (ε * Real.exp (-κ * g.linSize Z.1)) / 2) (X : Finset g.Idx) :
    ‖Cubes.polymerLog P HB X - Cubes.polymerLog P HA X‖ ≤
      2 * η * (C7 * ε * Real.exp (-(κ - kappa2) * g.linSize X)) := by
  have hab (Z) : ‖HB Z - HA Z‖ ≤ η * (ε * Real.exp (-κ * g.linSize Z.1) - ‖HA Z‖) :=
    (hAB Z).trans (by nlinarith [hA Z])
  have hline (t : ℂ) (ht : t ∈ Metric.ball (0 : ℂ) η⁻¹) (Z : P) :
      ‖AffineMap.lineMap HA HB t Z‖ ≤ ε * Real.exp (-κ * g.linSize Z.1) := by
    rw [AffineMap.pi_lineMap_apply]
    have ht' := mem_ball_zero_iff.1 ht
    exact Complex.norm_lineMap_le_of_norm_sub_le (inv_pos.1 ((norm_nonneg t).trans_lt ht')) (hab Z)
      ht'.le
  have hhol (Z : P) : DifferentiableOn ℂ (fun t : ℂ ↦ AffineMap.lineMap HA HB t Z)
      (Metric.ball 0 η⁻¹) := by
    simp only [AffineMap.pi_lineMap_apply, AffineMap.lineMap_apply_module']
    fun_prop
  exact Complex.norm_sub_le_two_mul_mul_of_forall_norm_sub_le
    (L := fun H ↦ Cubes.polymerLog P H X) hη₀ hη₁ hab
    ((polymer_logarithm_holomorphic P hP hκ hε₀ hε Metric.isOpen_ball _ hhol hline).1 X)
    fun H hH ↦ (polymer_logarithm P hP hκ hε₀ hε H hH).2.2.2.2 X

end CoreLean.WilsonLoop.CubeGrid
