module

public import CoreLean.WilsonLoop.Core.RegularFields

/-!
# The term of a plaquette in the action reads four bonds

The term of a plaquette in the Wilson action depends on the configuration at the four bonds of the
plaquette only, and so on the bonds of a set of sites which contains the corners.

## Main statements

* `CoreLean.WilsonLoop.actionTerm_congr_of_bonds`: two configurations which agree on the four bonds.
* `CoreLean.WilsonLoop.actionTerm_congr_of_bondsIn`: two configurations which agree on the bonds of
  a set.

## References

* Core, `def:background-regular`; [WL], `sec:lattice-reflection-positivity`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

variable {N n : ℕ} [NeZero n] {U U' : Config N n}

/-- The term of a plaquette in the action depends on the configuration on its four bonds. -/
theorem actionTerm_congr_of_bonds {μ ν : Fin 4} {x : Site n} (h1 : U μ x = U' μ x)
    (h2 : U ν (x + unit n μ) = U' ν (x + unit n μ)) (h3 : U μ (x + unit n ν) = U' μ (x + unit n ν))
    (h4 : U ν x = U' ν x) : actionTerm U μ ν x = actionTerm U' μ ν x := by
  simp only [actionTerm, plaq_eq, h1, h2, h3, h4]

/-- The term of a plaquette with its corners in `W` reads a configuration on the bonds in `W`. -/
theorem actionTerm_congr_of_bondsIn {W : Finset (Site n)}
    {p : Site n × Fin 4 × Fin 4} (hp : p ∈ plaquettesIn W)
    (h : ∀ b ∈ bondsIn W, U b.1 b.2 = U' b.1 b.2) :
    actionTerm U p.2.1 p.2.2 p.1 = actionTerm U' p.2.1 p.2.2 p.1 := by
  rw [actionTerm, actionTerm, plaq_congr_of_bondsIn h (mem_plaquettesIn.1 hp).2]

end CoreLean.WilsonLoop
