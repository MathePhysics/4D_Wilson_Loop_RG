module

public import CoreLean.WilsonLoop.Core.PlaquetteBonds
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.Units
public import CoreLean.WilsonLoop.Proof.PlaquetteTest

/-!
# The holonomy and the deviation of a plaquette are real-analytic in the field

The holonomy `U(∂p) = u₀ u₁ u₂⁻¹ u₃⁻¹` of a plaquette (`plaqHol`, `plaq_eq_plaqHol`) is a
polynomial in the values of the configuration on the four bonds of `p` and in their inverses, and
the square `|U(∂p) - 1|² = Re tr (U(∂p) - 1)^* (U(∂p) - 1)` of its deviation from `1` (`plaqDev`,
Core `def:group`, `eq:plaquette-test`) is a real polynomial in its entries.  Along a family of
configurations whose values are real-analytic, both are therefore real-analytic.

## Main statements

* `CoreLean.analyticAt_hs2`: the square `|X|² = Re tr X^*X` of the Hilbert–Schmidt norm is
  real-analytic.
* `CoreLean.WilsonLoop.analyticAt_val_plaqHol`, `analyticAt_val_plaq`: the holonomy of a plaquette
  along a real-analytic family of values on its bonds, or of configurations.
* `CoreLean.WilsonLoop.sq_coe_plaqDev`: `|V(∂p) - 1|² = hs2 (V(∂p) - 1)`.
* `CoreLean.WilsonLoop.analyticAt_sq_plaqDev`: along a family of gauge fields whose values are
  real-analytic, `|V(∂p) - 1|²` is real-analytic.
-/

@[expose] public section

open Matrix

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open scoped Matrix.Norms.L2Operator

/-- **The square of the Hilbert–Schmidt norm is real-analytic**: `|X|² = Re N⁻¹ Tr X^*X` is a real
quadratic polynomial in the entries of `X`. -/
theorem analyticAt_hs2 (X₀ : Mat) : AnalyticAt ℝ hs2 X₀ := by
  have hstar : AnalyticAt ℝ (fun X : Mat ↦ Xᴴ) X₀ :=
    (starL' ℝ : Mat ≃L[ℝ] Mat).toContinuousLinearMap.analyticAt X₀
  have htr (Y : Mat) : AnalyticAt ℝ (fun Y : Mat ↦ Y.trace) Y :=
    (LinearMap.toContinuousLinearMap
      ((Matrix.traceLinearMap (Fin N) ℂ ℂ).restrictScalars ℝ)).analyticAt Y
  exact Complex.reCLM.analyticAt _ |>.comp
    (analyticAt_const.mul ((htr _).comp (hstar.mul analyticAt_id)))

namespace WilsonLoop

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {y₀ : E}

/-- **The holonomy of a plaquette is real-analytic in the values on its bonds**: along a family
`u(y)` of values on the four bonds whose entries are real-analytic at `y₀`,
`y ↦ u₀ u₁ u₂⁻¹ u₃⁻¹` is real-analytic at `y₀`, the inverses being analytic at the units
(`AnalyticAt.val_units_inv`). -/
theorem analyticAt_val_plaqHol {u : E → Fin 4 → GLN}
    (hu : ∀ k, AnalyticAt ℝ (fun y ↦ (u y k : Mat)) y₀) :
    AnalyticAt ℝ (fun y ↦ (plaqHol (u y) : Mat)) y₀ := by
  simp only [plaqHol, Units.val_mul]
  exact (((hu 0).mul (hu 1)).mul (hu 2).val_units_inv).mul (hu 3).val_units_inv

/-- **The holonomy of a plaquette is real-analytic in the configuration**: along a family of
configurations whose values are real-analytic at `y₀`, the holonomy `U(∂p_{μν}(x))` is
real-analytic at `y₀` (`plaq_eq_plaqHol`, `analyticAt_val_plaqHol`). -/
theorem analyticAt_val_plaq {n : ℕ} [NeZero n] {U : E → Config N n}
    (hU : ∀ μ x, AnalyticAt ℝ (fun y ↦ (U y μ x : Mat)) y₀) (μ ν : Fin 4) (x : Site n) :
    AnalyticAt ℝ (fun y ↦ (plaq (U y) μ ν x : Mat)) y₀ := by
  simp only [plaq_eq_plaqHol]
  exact analyticAt_val_plaqHol fun k ↦ hU _ _

/-- **The square of the deviation of a plaquette**: `|V(∂p) - 1|² = hs2 (V(∂p) - 1)`. -/
theorem sq_coe_plaqDev {n : ℕ} {G : GaugeGroup N} (V : GField G n) (p : Site n × Fin 4 × Fin 4) :
    (plaqDev V p : ℝ) ^ 2 = hs2 (((plaq V.toConfig p.2.1 p.2.2 p.1 : GLN) : Mat) - 1) := by
  rw [coe_plaqDev, hs, Real.sq_sqrt (hs2_nonneg _)]

/-- **The deviation of a plaquette is real-analytic in the field**: along a family of gauge fields
whose values are real-analytic at `y₀`, `y ↦ |V_y(∂p) - 1|²` is real-analytic at `y₀`. -/
theorem analyticAt_sq_plaqDev {n : ℕ} [NeZero n] {G : GaugeGroup N} {V : E → GField G n}
    (hV : ∀ μ x, AnalyticAt ℝ (fun y ↦ ((V y μ x : GLN) : Mat)) y₀) (p : Site n × Fin 4 × Fin 4) :
    AnalyticAt ℝ (fun y ↦ (plaqDev (V y) p : ℝ) ^ 2) y₀ := by
  simp only [sq_coe_plaqDev]
  exact (analyticAt_hs2 _).comp ((analyticAt_val_plaq hV _ _ _).sub analyticAt_const)

end WilsonLoop

end CoreLean
