module

public import CoreLean.WilsonLoop.Core.Density

@[expose] public section

/-!
# The exponent of a term of a density at a configuration

The step of a term of a density of the order `n` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`lem:step-term`) reads the exponent of the term with another configuration in the place of its
background: at the background `U_n(A)` of the field `eq:step-field`, and at the new background
`U_{n+1}`.  This file defines the two exponents which the proof of `lem:step-term` and
`def:inner-integral` use, as functions of a configuration, and relates them.

## Main definitions

* `CoreLean.WilsonLoop.CoreTerm.exponentAt`: the exponent `𝒲(U) - E` of a term
  (`lem:step-term`) at a configuration `U`, the fluctuation fields and the pending variables of a
  field of the term fixed, the boundary and relic terms at the boundary fields of `U`.
* `CoreLean.WilsonLoop.CoreTerm.reducedExponentAt`: the exponent `𝒲_n(U)` of `def:inner-integral`:
  `𝒲` without the action at the coupling `g_n` and without the constant `E`.

## Main statements

* `CoreLean.WilsonLoop.CoreTerm.IsDensityTerm.exponent_eq_exponentAt`: the exponent of a term is
  `𝒲 - E` at its background.
* `CoreLean.WilsonLoop.CoreTerm.reducedExponentAt_eq`: `𝒲_n = 𝒲 + g_n^{-2} A` (the proof of
  `lem:step-term`).

## Implementation notes

* **Two exponents.**  `exponentAt` is the exponent `𝒲 - E` of `lem:step-term` (the action at the
  position-dependent coupling `g_n(·)` included, the constant `E` subtracted, as in
  `CoreTerm.exponent`); `reducedExponentAt` is the exponent `𝒲_n` of `def:inner-integral` (the
  action at `g_n(·)^{-2} - g_n^{-2}`, no constant).  The Core writes `𝒲` for the first in
  `lem:step-term` and `𝒲_n` for the second in `def:inner-integral`; they differ by
  `E + g_n^{-2} A(U)` (`reducedExponentAt_eq`).

## References

* Core, `lem:step-term` and its proof ("The Gaussian weight"), `def:inner-integral`,
  `def:density`, `def:other-terms`(ii).
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace CoreTerm

variable [NeZero N] {n : ℕ} (t : CoreTerm C G n) (c : DensityConstants C G)
  (D : DensityCouplings N C)

/-- **The exponent `𝒲(U) - E` of a term at a configuration `U`** (Core, `lem:step-term`): the
exponent `-A(g_n(·)⁻², U) + 𝐄_n(U) + 𝐑_n(U) + 𝐁_n(U) + 𝐂_n(U) - E` of the term with the
configuration `U` in the place of the background, the fluctuation fields and the pending variables
of the field `x` fixed, and the boundary terms and the relic terms `𝐂_n` taken at the boundary
fields of `U` (`Label.Formation.boundaryFields`, `def:other-terms`(ii)).  It includes the action
at the position-dependent coupling and the constant `E`: at the background it is the exponent of
the term (`IsDensityTerm.exponent_eq_exponentAt`).  The exponent `𝒲_n` of `def:inner-integral`,
without the action at `g_n` and without `E`, is `reducedExponentAt`. -/
def exponentAt (x : t.Field) (U : GField G C.size) : ℂ :=
  t.action.eval D t.label (C.spacing 0) c.hG U.toConfig (t.fluct x) (t.pending x)
      (t.formation.boundaryFields c.boundaryParams U) +
    t.action.relicPart t.label (C.spacing 0) c.hG U.toConfig (t.fluct x) (t.pending x)
      (t.formation.boundaryFields c.boundaryParams U)

/-- **The exponent `𝒲_n(U)` of `def:inner-integral`** (Core): the exponent of `eq:density` without
the action at the coupling `g_n` and without the constant, at a configuration `U` in the place of
the background, together with the relic terms `𝐂_n(U)`:
`-A(g_n(·)⁻² - g_n⁻², U) + 𝐄_n(U) + 𝐑_n(U) + 𝐁_n(U) + 𝐂_n(U)`, the fluctuation fields and the
pending variables of the field `x` fixed and the boundary and relic terms at the boundary fields
of `U`.  The Core writes `𝒲` for the exponent `𝒲 - E` of `lem:step-term` (`exponentAt`, the action
at `g_n(·)` included) and `𝒲_n` for this one; they differ by `E + g_n⁻² A(U)`
(`reducedExponentAt_eq`). -/
def reducedExponentAt (x : t.Field) (U : GField G C.size) : ℂ :=
  -weightedAction (invCouplingSq D.coupling t.action.cutoff n - fun _ ↦ (D.coupling n ^ 2)⁻¹)
      U.toConfig +
    t.action.regularPart D t.label (C.spacing 0) c.hG U.toConfig +
    t.action.rPart t.label (C.spacing 0) c.hG U.toConfig +
    t.action.boundaryPart t.label (C.spacing 0) c.hG U.toConfig (t.fluct x) (t.pending x)
      (t.formation.boundaryFields c.boundaryParams U) +
    t.action.relicPart t.label (C.spacing 0) c.hG U.toConfig (t.fluct x) (t.pending x)
      (t.formation.boundaryFields c.boundaryParams U)

/-- **`𝒲_n = 𝒲 + g_n⁻² A`** (Core, the proof of `lem:step-term`, "The Gaussian weight":
`-A(g_n(·)⁻², U) = -g_n⁻² A(U) - A(g_n(·)⁻² - g_n⁻², U)`, the weighted action being linear in the
weight): `𝒲_n(U)` is `𝒲(U) - E` (`exponentAt`) plus `E` plus `g_n⁻² A(U)`. -/
theorem reducedExponentAt_eq (x : t.Field) (U : GField G C.size) :
    t.reducedExponentAt c D x U =
      t.exponentAt c D x U + t.action.const +
        ((D.coupling n ^ 2)⁻¹ : ℝ) * CoreLean.action U.toConfig := by
  have h : (fun _ ↦ (D.coupling n ^ 2)⁻¹ : Site C.size → ℝ) = (D.coupling n ^ 2)⁻¹ • 1 := by
    ext; simp
  rw [reducedExponentAt, exponentAt, TermAction.eval, weightedAction_sub, h, weightedAction_smul,
    weightedAction_one]
  ring

variable {t c D}

/-- **The exponent of a term is `𝒲 - E` at its background** (Core, `lem:step-term`: the measure of
the term is `𝐓_n[χ_n(Ω_n) e^{𝒲(U_n) - E}]`): the boundary fields of the term are those of its
background (`IsDensityTerm.boundaryField_eq`). -/
theorem IsDensityTerm.exponent_eq_exponentAt {S : DensitySpaces N C}
    (ht : t.IsDensityTerm c D S) (x : t.Field) :
    t.exponent c D x = t.exponentAt c D x (t.backgroundField x) := by
  rw [exponent, exponentAt, ← ht.boundaryField_eq x, backgroundConfig_eq]

end CoreTerm

end WilsonLoop

end CoreLean
