module

public import CoreLean.WilsonLoop.Core.GaugeParameterSymbol

/-!
# Continuity of the minimal form in momentum

## Main statements

* `continuous_minimalSymbol` and `momentumPeriodic_minimalSymbol`: the leg in
  `S-eq:current-polarisation-split` is continuous and periodic on all momenta.

## Implementation notes

Use the path average for the apparent singularities of `v` and hence of `|u|²`. Away from
zero in the cube the denominators of the alias sums and of `σ` are nonzero. At zero use
the quadratic bound on the matrix itself, since the formula for `σ` uses totalised inversion.

## References

Core `def:symbols`, `prop:momentum-space` (i)–(iv), `eq:phi-symbol`, `eq:minimal-form`,
Supplement `S-eq:current-leg`, `S-sec:symbols`.
-/

@[expose] public section

open Filter Matrix
open scoped Real Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.MomentumSymbols

/-- The symbol of the straight path average is a finite sum of exponentials, including where
the quotient in Core `def:symbols` has zero denominator (`prop:momentum-space` (i)). -/
theorem continuous_vs (n : ℕ) : Continuous (vs n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show vs 0 = fun _ ↦ 1 by ext; simp [vs]]
    exact continuous_const
  simp_rw [← funext (path_mean n hn)]
  fun_prop

/-- The square of the block average is continuous (Core `prop:momentum-space` (i)).
Only the square is needed in `eq:phi-symbol`. -/
theorem continuous_uk_sq (n : ℕ) : Continuous fun p ↦ uk n p ^ 2 := by
  simp only [uk, ← Finset.prod_pow]
  refine continuous_finsetProd _ fun μ _ ↦ ?_
  simp_rw [← sq_abs (uf n _), ← norm_vs_eq_abs_uf]
  exact ((continuous_vs n).comp (continuous_apply μ)).norm.pow 2

/-- Continuity of the alias sum wherever the unit Laplacian is positive (Core
`eq:phi-symbol`). Every alias Laplacian dominates the same positive number. -/
theorem continuousAt_phi (r : ℕ) (μ : Fin 4) {p : Fin 4 → ℝ} (hp : 0 < Del0 p) :
    ContinuousAt (phi r μ) p := by
  unfold phi
  refine tendsto_finsetSum _ fun m _ ↦ ?_
  have hs : Continuous fun q ↦ shift q m := by unfold shift; fun_prop
  have hc := (continuous_uk_sq (2 * r + 1)).comp hs
  have hv := ((continuous_vs (2 * r + 1)).comp ((continuous_apply μ).comp hs)).norm.pow 2
  have hD : Continuous fun q ↦ Del (2 * r + 1) (shift q m) := by unfold Del shift; fun_prop
  exact ((hc.mul hv).continuousAt.div hD.continuousAt (ne_of_gt <|
    lt_of_lt_of_le (by rwa [Del0_shift]) (Del0_le_Del (by omega) (shift p m))))

/-- Continuity of the weights at nonzero momenta of the cube (Core `eq:minimal-form`).
The lower bound on `σ` excludes a zero denominator. -/
theorem continuousAt_sigma (r : ℕ) (μ ν : Fin 4) {p : Fin 4 → ℝ} (hp : ∀ i, |p i| ≤ π)
    (hp₀ : p ≠ 0) : ContinuousAt (sigma r μ ν) p := by
  have hD := Del0_pos hp hp₀
  have hc := continuous_Del0.continuousAt (x := p)
  have hφ := fun i ↦ continuousAt_phi r i hD
  have hs : 0 < sigma r μ ν p :=
    lt_of_lt_of_le (by have := Real.pi_pos; positivity) (sigma_bounds r μ ν hp hp₀).1
  unfold sigma at hs ⊢
  refine Tendsto.inv₀ (Tendsto.mul ((hc.mul (hφ μ)).mul (hc.mul (hφ ν)))
    (tendsto_finsetSum _ fun i _ ↦ ?_)) (inv_pos.mp hs).ne'
  have he : Continuous fun q : Fin 4 → ℝ ↦ ‖Complex.exp (Complex.I * q i) - 1‖ ^ 2 := by
    fun_prop
  exact he.continuousAt.div ((hc.pow 2).mul (hφ i))
    (mul_pos (sq_pos_of_pos hD) (phi_pos r i hp hp₀)).ne'

end CoreLean.MomentumSymbols

namespace CoreLean.WilsonLoop

open MomentumSymbols

/-- Continuity of the leg in Core `eq:minimal-form` on the cube, including zero where the
quadratic bound of `S-eq:current-leg` applies directly. -/
theorem continuousAt_minimalSymbol_of_mem_cube (r : ℕ) {p : Fin 4 → ℝ} (hp : ∀ i, |p i| ≤ π) :
    ContinuousAt (minimalSymbol r) p := by
  rcases eq_or_ne p 0 with rfl | hp₀
  · rw [ContinuousAt, minimalSymbol_zero, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (norm_minimalSymbol_le_sum_sq r) ?_
    have h : Continuous fun q : Fin 4 → ℝ ↦
        20 * minimalFormUpperConst * ∑ μ, q μ ^ 2 := by fun_prop
    simpa using h.tendsto 0
  unfold minimalSymbol
  refine tendsto_finsetSum _ fun μ _ ↦ tendsto_finsetSum _ fun ν _ ↦ ?_
  have hv : Continuous fun q ↦ curvatureVector q μ ν := by
    refine continuous_pi fun i ↦ ?_
    simp only [curvatureVector, Pi.sub_apply, Pi.single_apply, d1sym]
    split_ifs <;> fun_prop
  exact ((continuousAt_sigma r μ ν hp hp₀).div_const 2).smul
    (hv.star.matrix_vecMulVec hv).continuousAt

/-- The leg is continuous at every momentum (Core `eq:minimal-form`, `S-eq:current-leg`).
Translate a neighbourhood into a neighbourhood of a point of the closed cube. -/
theorem continuous_minimalSymbol (r : ℕ) : Continuous (minimalSymbol r) := by
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  obtain ⟨l, hl⟩ := exists_abs_shift_le_pi p
  have hs : Continuous fun q ↦ shift q l := by unfold shift; fun_prop
  simpa only [ContinuousAt, Function.comp_def, minimalSymbol_shift] using
    (continuousAt_minimalSymbol_of_mem_cube r hl).tendsto.comp (hs.tendsto p)

/-- Periodicity of the leg in Euclidean momentum coordinates (`S-sec:symbols`). -/
theorem momentumPeriodic_minimalSymbol (r : ℕ) :
    MomentumPeriodic fun p : EuclideanSpace ℝ (Fin 4) ↦ minimalSymbol r p.ofLp :=
  MomentumPeriodic.of_shift (minimalSymbol_shift r)

end CoreLean.WilsonLoop
