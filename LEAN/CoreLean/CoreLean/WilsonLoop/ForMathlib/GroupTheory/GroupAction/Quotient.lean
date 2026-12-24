module

public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

/-!
# The inverse of the decomposition of a free action into orbits

If `G` acts freely on `X`, Mathlib identifies `X` with `X / G × G`
(`MulAction.selfEquivOrbitsQuotientProd`, and `MulAction.selfEquivOrbitsQuotientProd'` for a
choice `φ` of a point in each orbit).  Its inverse is `(ω, g) ↦ g • φ ω`.

## Main statements

* `MulAction.selfEquivOrbitsQuotientProd'_symm_apply`,
  `MulAction.selfEquivOrbitsQuotientProd_symm_apply`, and their additive versions (named
  explicitly: `to_additive` would translate `Prod` to `Sum`).
-/

namespace MulAction

variable {G X : Type*} [Group G] [MulAction G X]

/-- **The inverse of `selfEquivOrbitsQuotientProd'`** is `(ω, g) ↦ g • φ ω`. -/
@[to_additive (attr := simp) selfEquivOrbitsQuotientProd'_symm_apply
/-- **The inverse of `selfEquivOrbitsQuotientProd'`** is `(ω, g) ↦ g +ᵥ φ ω`. -/]
theorem selfEquivOrbitsQuotientProd'_symm_apply {φ : Quotient (orbitRel G X) → X}
    (hφ : Function.LeftInverse Quotient.mk'' φ) (h : ∀ b : X, stabilizer G b = ⊥)
    (p : Quotient (orbitRel G X) × G) :
    (selfEquivOrbitsQuotientProd' hφ h).symm p = p.2 • φ p.1 := by
  simp [selfEquivOrbitsQuotientProd', selfEquivSigmaOrbitsQuotientStabilizer',
    Equiv.sigmaEquivProd, selfEquivSigmaOrbits', orbitEquivQuotientStabilizer,
    Equiv.sigmaCongrRight_symm, QuotientGroup.quotientEquivSelf, Subgroup.quotientEquivOfEq]
  rfl

/-- **The inverse of `selfEquivOrbitsQuotientProd`** is `(ω, g) ↦ g • ω.out`. -/
@[to_additive (attr := simp) selfEquivOrbitsQuotientProd_symm_apply
/-- **The inverse of `selfEquivOrbitsQuotientProd`** is `(ω, g) ↦ g +ᵥ ω.out`. -/]
theorem selfEquivOrbitsQuotientProd_symm_apply (h : ∀ b : X, stabilizer G b = ⊥)
    (p : Quotient (orbitRel G X) × G) :
    (selfEquivOrbitsQuotientProd h).symm p = p.2 • p.1.out :=
  selfEquivOrbitsQuotientProd'_symm_apply _ h p

end MulAction
