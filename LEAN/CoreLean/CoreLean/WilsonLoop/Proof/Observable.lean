module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.Basic
public import CoreLean.WilsonLoop.GaugeGroup.Trace
public import CoreLean.WilsonLoop.Proof.Expectation

/-!
# The Wilson loop observables are bounded and continuous

A normalised character satisfies `|χ| ≤ 1` ([WL], before `eq:representation-constant`), so that the
observable `W_𝒞` of a loop ensemble ([WL] `eq:ensemble-observable`) is bounded by one, and so is its
expectation at every cutoff and every coupling.

## Main results

* `CoreLean.WilsonLoop.Irrep.norm_character_le_one`: `|χ(g)| ≤ 1`.
* `CoreLean.WilsonLoop.Irrep.continuous_character`: a character is continuous.
* `CoreLean.WilsonLoop.Ensemble.norm_observable_le_one`,
  `CoreLean.WilsonLoop.Ensemble.continuous_observable`: the observable of an ensemble is bounded
  by one and continuous.
* `CoreLean.WilsonLoop.Ensemble.norm_expect_observable_le_one`: `|𝔼[W_𝒞]| ≤ 1`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N n : ℕ} {G : GaugeGroup N}

/-- `|χ(g)| ≤ 1` for the normalised character of a unitary representation ([WL], before
`eq:representation-constant`). -/
theorem Irrep.norm_character_le_one (π : Irrep G) (g : G.carrier) : ‖π.character g‖ ≤ 1 :=
  norm_ntr_le_one (π.toHom g).2

/-- A character is a continuous function on the group. -/
theorem Irrep.continuous_character (π : Irrep G) : Continuous π.character := by
  unfold Irrep.character ntr
  have h : Continuous fun g : G.carrier ↦
      (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ) :=
    continuous_subtype_val.comp π.continuous_toHom
  fun_prop

/-- The Wilson loop `χ(U(C))` depends continuously on the gauge field. -/
theorem Loop.continuous_character_hol (C : Loop n) (π : Irrep G) (r : ℕ) :
    Continuous fun V : GField G (r * n) ↦ π.character (C.hol r V) :=
  π.continuous_character.comp (GField.continuous_hol _)

namespace Ensemble

variable (E : Ensemble n G) (r : ℕ)

/-- The observable of an ensemble is bounded by one. -/
theorem norm_observable_le_one (V : GField G (r * n)) : ‖E.observable r V‖ ≤ 1 := by
  unfold observable
  refine List.norm_prod_le_one fun z hz ↦ ?_
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hz
  exact p.2.norm_character_le_one _

/-- The observable of an ensemble is a continuous function of the gauge field. -/
theorem continuous_observable : Continuous (E.observable r) := by
  unfold observable
  exact continuous_list_prod _ fun p _ ↦ p.1.continuous_character_hol p.2 r

/-- `|𝔼[W_𝒞]| ≤ 1` at every cutoff and every coupling. -/
theorem norm_expect_observable_le_one [CompactSpace G.carrier] [NeZero (r * n)] (β : ℝ) :
    ‖expect G (r * n) β (E.observable r)‖ ≤ 1 :=
  norm_expect_le G β (E.norm_observable_le_one r)

end Ensemble

end WilsonLoop

end CoreLean
