module

public import CoreLean.WilsonLoop.Core.Localisation
public import CoreLean.WilsonLoop.Core.LocalisedFamily

/-!
# The localised terms summed over the domains of a grid

The class `𝐃` of the localisation domains of a grid (`Cubes.domains`, Core `def:localisation`(iv))
is the set of the connected unions of its cubes, and the localised terms of a family with
connected centres sum over it to the family at the parameters one (the proof of Core
`lem:remainder-local`(i)).  The class is defined with the classical decidability of connectedness,
which need not be the instance at which a statement about connected sets is used; the first
lemma below identifies the class with the filter of the connected sets for any instance.

## Main statements

* `Cubes.domains_eq_filter`: `𝐃` is the filter of the connected sets, for any decidability
  instance.
* `ParamExp.IsLocalisedFamily.sum_localisedTerm_domains`: `Σ_{Y ∈ 𝐃} F_Y(A) = Σ_k g_k(A; 1)` for
  a family with connected centres on the cubes of a grid.

## References

* Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `def:localisation`,
  `eq:parameter-localisation`, the proof of `lem:remainder-local`(i).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop.Cubes

variable {m : ℕ} [NeZero m]

/-- **The domains of a grid are the connected unions of its cubes**, for any decidability of
connectedness (`Cubes.domains` is defined with the classical one). -/
theorem domains_eq_filter [DecidablePred (IsConn (m := m))] :
    domains m = univ.filter IsConn := by
  ext X
  simp

end WilsonLoop.Cubes

namespace ParamExp.IsLocalisedFamily

open WilsonLoop

variable {m : ℕ} [NeZero m] {K : Type*} [Fintype K] {X : Type*} [NormedAddCommGroup X]
  [NormedSpace ℂ X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {D : K → Finset (Fin 4 → ZMod m)} {g : K → X → ((Fin 4 → ZMod m) → ℂ) → E} {U : Set X} {r : ℝ}

/-- **The localised terms sum over the domains of the grid to the family at the parameters one**
(Balaban Core, the proof of `lem:remainder-local`(i)): for connected centres,
`Σ_{Y ∈ 𝐃} F_Y(A) = Σ_k g_k(A; 1)` (`sum_localisedTerm_connected`, with `Cubes.domains_eq_filter`).
-/
theorem sum_localisedTerm_domains (h : IsLocalisedFamily (wallGraph (ZMod m)) D g U r)
    (hr : 1 < r) (hD : ∀ k, Cubes.IsConn (D k)) {A : X} (hA : A ∈ U) :
    ∑ Y ∈ Cubes.domains m, localisedTerm (wallGraph (ZMod m)) D g Y A = ∑ k, g k A 1 := by
  classical
  rw [Cubes.domains_eq_filter]
  exact h.sum_localisedTerm_connected hr hD hA

end ParamExp.IsLocalisedFamily

end CoreLean
