module

public import CoreLean.Lattice
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.FiniteDimensionalTendsto
public import CoreLean.WilsonLoop.Lattice.ConfigFamily
public import CoreLean.WilsonLoop.Lattice.GFieldConfig

/-!
# The topology of the configurations

A configuration `U : Config N n` is a family of invertible matrices `U(μ, x) ∈ GL(N, ℂ)`, and
carries the product topology.  The invertible matrices carry the topology of the matrices
(`Matrix.isEmbedding_units_val`), so that a family of configurations converges iff its values
do, as matrices.

## Main statements

* `CoreLean.Config.tendsto_nhds_iff`: a family of configurations converges iff its values,
  read in the matrices, do.
* `CoreLean.Config.continuousFamilyAt_iff_tendsto` characterises continuity by convergence to
  the value at the base point (`ContinuousFamilyAt.tendsto`, `AnalyticFamilyAt.tendsto`).
* `GField.exists_tendsto_of_eventually_isGField` lifts a convergent family of configurations
  eventually in `G` to a convergent family of gauge fields.
-/

@[expose] public section

open Filter
open scoped Topology

namespace CoreLean.Config

variable {N n : ℕ}

/-- **A family of configurations tends to `U` iff its values, read in the matrices, do**: the
topology of `GL(N, ℂ)` is that of the matrices (`Matrix.isEmbedding_units_val`). -/
theorem tendsto_nhds_iff {α : Type*} {l : Filter α} {f : α → Config N n} {U : Config N n} :
    Tendsto f l (𝓝 U) ↔
      ∀ μ x, Tendsto (fun a ↦ ((f a μ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ))
        l (𝓝 ((U μ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) := by
  simp only [tendsto_pi_nhds, Matrix.isEmbedding_units_val.tendsto_nhds_iff, Function.comp_def]

/-- Continuity on the positive bonds is convergence to the configuration at the base point. -/
theorem continuousFamilyAt_iff_tendsto {E : Type*} [TopologicalSpace E]
    {U : E → Config N n} {p₀ : E} :
    ContinuousFamilyAt U p₀ ↔ Tendsto U (𝓝 p₀) (𝓝 (U p₀)) :=
  tendsto_nhds_iff.symm

/-- A continuous family of configurations converges to its value at the base point. -/
theorem ContinuousFamilyAt.tendsto {E : Type*} [TopologicalSpace E]
    {U : E → Config N n} {p₀ : E} (hU : ContinuousFamilyAt U p₀) {V : Config N n}
    (hV : U p₀ = V) : Tendsto U (𝓝 p₀) (𝓝 V) := by
  rw [← hV]
  exact continuousFamilyAt_iff_tendsto.mp hU

/-- An analytic family of configurations converges to its value at the base point. -/
theorem AnalyticFamilyAt.tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : E → Config N n} {p₀ : E} (hU : AnalyticFamilyAt U p₀) {V : Config N n}
    (hV : U p₀ = V) : Tendsto U (𝓝 p₀) (𝓝 V) :=
  hU.continuousFamilyAt.tendsto hV

end CoreLean.Config

namespace CoreLean.WilsonLoop.GField

/-- A family of configurations converging to the configuration of a gauge field `V₀` and
eventually taking values in `G` lifts along the filter to a family converging to `V₀`. -/
theorem exists_tendsto_of_eventually_isGField {N n : ℕ} {G : GaugeGroup N}
    {α : Type*} {l : Filter α} {U : α → Config N n} {V₀ : GField G n}
    (hU : Tendsto U l (𝓝 V₀.toConfig)) (hG : ∀ᶠ p in l, LatticeKappa.IsGField G (U p)) :
    ∃ V : α → GField G n, (fun p ↦ (V p).toConfig) =ᶠ[l] U ∧ Tendsto V l (𝓝 V₀) := by
  classical
  let V p := if h : LatticeKappa.IsGField G (U p) then ofConfig (U p) h else V₀
  have he : (fun p ↦ (V p).toConfig) =ᶠ[l] U :=
    hG.mono fun p hp ↦ by simp only [V, hp, ↓reduceDIte, toConfig_ofConfig]
  have ht := hU.congr' he.symm
  refine ⟨V, he, tendsto_pi_nhds.2 fun μ ↦ tendsto_pi_nhds.2 fun x ↦ tendsto_subtype_rng.2 ?_⟩
  exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ht μ) x

end CoreLean.WilsonLoop.GField
