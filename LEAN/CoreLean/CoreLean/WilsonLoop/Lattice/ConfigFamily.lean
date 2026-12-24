module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import CoreLean.WilsonLoop.Lattice.GField

@[expose] public section

/-!
# Analytic and continuous families of configurations and of gauge fields

The analyticity statements of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`lem:unit-average-bond`(i), `thm:unit-lattice`(iii), `thm:background-field`(iii)) are read along
families `p ↦ U(p)` of configurations over a real parameter space: a family is *analytic at
`p₀`* if its values on the positive bonds, as matrices with the operator norm
(`Matrix.Norms.L2Operator`), are real analytic at `p₀`, and *continuous at `p₀`* likewise.  This
file names the two conditions, for configurations and for gauge fields.

## Main definitions

* `CoreLean.Config.AnalyticFamilyAt U p₀`, `CoreLean.Config.ContinuousFamilyAt U p₀`: the values
  of the family `U` of configurations on the positive bonds are real analytic (continuous) at
  `p₀`.
* `CoreLean.WilsonLoop.GField.AnalyticFamilyAt`, `CoreLean.WilsonLoop.GField.ContinuousFamilyAt`:
  the same for families of gauge fields, read on their configurations.

## Main statements

* `Config.AnalyticFamilyAt.continuousFamilyAt`, `GField.AnalyticFamilyAt.continuousFamilyAt`: an
  analytic family is continuous.

## Implementation notes

The matrices carry the operator norm, as in the other analyticity statements of the library
(`Config.analyticAt_comp_of_forall_analyticAt`); analyticity and continuity do not depend on the
choice of the norm, the space being of finite dimension.
-/

open scoped Matrix.Norms.L2Operator

namespace CoreLean

variable {N n : ℕ} {E : Type*}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace Config

/-- **A family of configurations analytic at `p₀`**: its values on the positive bonds, as
matrices with the operator norm, are real analytic functions of the parameter at `p₀`. -/
def AnalyticFamilyAt [NormedAddCommGroup E] [NormedSpace ℝ E] (U : E → Config N n) (p₀ : E) :
    Prop :=
  ∀ μ x, AnalyticAt ℝ (fun p ↦ (U p μ x : Mat)) p₀

/-- **A family of configurations continuous at `p₀`**: its values on the positive bonds are
continuous functions of the parameter at `p₀`. -/
def ContinuousFamilyAt [TopologicalSpace E] (U : E → Config N n) (p₀ : E) : Prop :=
  ∀ μ x, ContinuousAt (fun p ↦ (U p μ x : Mat)) p₀

/-- An analytic family of configurations is continuous. -/
theorem AnalyticFamilyAt.continuousFamilyAt [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : E → Config N n} {p₀ : E} (h : AnalyticFamilyAt U p₀) : ContinuousFamilyAt U p₀ :=
  fun μ x ↦ (h μ x).continuousAt

end Config

namespace WilsonLoop.GField

variable {G : GaugeGroup N}

/-- **A family of gauge fields analytic at `p₀`**: its configurations form an analytic family
(`Config.AnalyticFamilyAt`), i.e. its values on the positive bonds are real analytic at `p₀`. -/
def AnalyticFamilyAt [NormedAddCommGroup E] [NormedSpace ℝ E] (U : E → GField G n) (p₀ : E) :
    Prop :=
  Config.AnalyticFamilyAt (fun p ↦ (U p).toConfig) p₀

/-- **A family of gauge fields continuous at `p₀`**: its configurations form a continuous family
(`Config.ContinuousFamilyAt`). -/
def ContinuousFamilyAt [TopologicalSpace E] (U : E → GField G n) (p₀ : E) : Prop :=
  Config.ContinuousFamilyAt (fun p ↦ (U p).toConfig) p₀

/-- An analytic family of gauge fields is continuous. -/
theorem AnalyticFamilyAt.continuousFamilyAt [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : E → GField G n} {p₀ : E} (h : AnalyticFamilyAt U p₀) : ContinuousFamilyAt U p₀ :=
  Config.AnalyticFamilyAt.continuousFamilyAt h

end WilsonLoop.GField

end CoreLean
