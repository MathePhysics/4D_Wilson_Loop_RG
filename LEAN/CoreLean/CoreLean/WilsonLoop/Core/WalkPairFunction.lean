module

public import CoreLean.WilsonLoop.Core.WalkTermFamily

/-!
# Dependence of walk terms on the second entry

## Main definitions

* `WalkFamilies.Quad.IsCore` gives the conditions on torus representatives in
  `lem:second-entry`(i).
* `WalkTermFamily.IsPairFunction.mono`: `WalkTermFamily.IsPairFunction` (in `WalkTermFamily`)
  for smaller local domains.

## Implementation notes

Admissibility is a separate condition on the enlarged cubes of the walk.
`WalkFamilySecondEntry` relates `IsPairFunction` to upstream's `SEProper` and gives the
comparison for configurations agreeing only on the bonds of the walk.

## References

Core, `def:configurations`, `def:walk-expansion`, `eq:same-second-entry`, `lem:second-entry`(i).
-/

@[expose] public section

namespace CoreLean.WalkFamilies

/-- The configuration takes values in `G^c` and the two-form is antisymmetric
(`def:configurations`, `def:walk-expansion`). We impose both conditions on the torus
representative of a quadruple on the set of a walk. -/
def Quad.IsCore {N : ℕ} {T : Lattices.SeqDom} (G : GaugeGroup N) (Φ : Quad T N) : Prop :=
  (∀ μ x, Φ.U μ x ∈ G.complexified) ∧ ∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x

end CoreLean.WalkFamilies

namespace CoreLean.WilsonLoop

open Lattices WalkBridge WalkFamilies

variable {N : ℕ} {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R}
  {ΩD : Set (Tor (ellT T.L T.mT))}

namespace WalkTermFamily

variable {hD : GridDirichlet T hM hR ΩD} {RW : ℕ} {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
  [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] {G : GaugeGroup N}

/-- A family whose terms depend on the second entry only, at the quadruples admissible for `𝔔'`,
does so at those admissible for smaller local domains. -/
theorem IsPairFunction.mono {F : WalkTermFamily hD RW N E₁ E₂}
    {𝔔 𝔔' : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)}
    (h : F.IsPairFunction G 𝔔')
    (h𝔔 : ∀ q r, 𝔔 q r ⊆ 𝔔' q r) : F.IsPairFunction G 𝔔 :=
  fun ι Φ Φ' ho ho' hΦ hΦ' ↦ h ι Φ Φ' ho ho'
    (fun q r hq hr hX ↦ h𝔔 q r (hΦ q r hq hr hX))
    (fun q r hq hr hX ↦ h𝔔 q r (hΦ' q r hq hr hX))

end WalkTermFamily

end CoreLean.WilsonLoop
