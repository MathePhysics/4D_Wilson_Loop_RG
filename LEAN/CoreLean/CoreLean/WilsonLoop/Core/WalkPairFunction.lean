module

public import CoreLean.WilsonLoop.Core.WalkTermFamily

/-!
# Dependence of walk terms on the second entry

## Main definitions

* `WalkFamilies.Quad.IsCore` gives the conditions on torus representatives in
  `lem:second-entry`(i).
* `WalkTermFamily.IsPairFunction` compares terms at two such representatives.

## Implementation notes

Admissibility is a separate condition on the enlarged cubes of the walk.  The configurations
are compared on the whole torus; for a walk family on local domains, (W2) reduces this to the
bonds of the walk, as in the Core.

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

/-- **`lem:second-entry`(i)** for terms with values in sources, fields or data.
Two admissible quadruples of the Core give the same term if their configurations agree
everywhere and their second entries agree at the bonds whose six incident plaquettes lie
in `X(ω)` (`eq:same-second-entry`). The Core asks the configurations to agree on the bonds of
`X(ω)` only; for a walk family on local domains the two are equivalent by (W2). -/
def IsPairFunction (F : WalkTermFamily hD RW N E₁ E₂) (G : GaugeGroup N)
    (𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)) : Prop :=
  ∀ ι Φ Φ', Φ.IsCore G → Φ'.IsCore G → WalkFamilies.Admissible hD RW 𝔔 (F.walk ι).X Φ →
    WalkFamilies.Admissible hD RW 𝔔 (F.walk ι).X Φ' → SameSecondEntryOn Φ Φ' (F.walk ι).X →
      F.term ι Φ = F.term ι Φ'

/-- The union of two families whose terms depend on the second entry only depends on the second
entry only. -/
theorem IsPairFunction.union {F F' : WalkTermFamily hD RW N E₁ E₂}
    {𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)}
    (h : F.IsPairFunction G 𝔔) (h' : F'.IsPairFunction G 𝔔) :
    (F.union F').IsPairFunction G 𝔔 :=
  Sum.rec h h'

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
