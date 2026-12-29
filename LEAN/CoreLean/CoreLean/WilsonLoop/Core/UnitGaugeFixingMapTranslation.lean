module

public import CoreLean.WilsonLoop.Core.UnitBondGammaTranslation
public import CoreLean.WilsonLoop.Core.UnitGaugeFixingMap
public import CoreLean.WilsonLoop.Core.UnitMapsLatticeSymm
public import CoreLean.WilsonLoop.ForMathlib.Algebra.Group.Action.ProdFst
public import CoreLean.WilsonLoop.ForMathlib.GroupTheory.GroupAction.StabilizerEqBot
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochBlockFinrank

/-!
# The gauge-fixing map commutes with the translations of the block lattice

The gauge-fixing map `A : B ↦ (B̃(y, x) B)_{(y, x)}` of the unit lattice
(`unitGaugeFixingMap`, Core `def:unit-form`(i), `eq:unit-gauge-fixing`) takes its values on the
pairs `(y, x)` of a centre `y ∈ ys` of the block lattice and a point `x ≠ y` of the block.  The
translations of the block lattice move the centres and keep the points of the block:
`g · (y, x) = (φ g + y, x)` (`pairAddAction`, `pairTranslationRep`).  At a field `V` invariant
under the translations of the unit lattice by the lifts `L φ g` of those of the block lattice, `A`
intertwines the translations of the bonds through `L φ` with those of the pairs
(`isIntertwiningMap_unitGaugeFixingMap`): the linear parts of the transports are carried by the
translations (`unitTransportLin_pullback_translation`).  This is what makes the blocks of `A` on
the Bloch blocks of the translations of `T_p` the blocks of the gauge fixing of
Supplement `S-prop:current-terms`(b) (Supplement `S-sec:symbols`, "Cosets").

## Main definitions

* `CoreLean.WilsonLoop.pairAddAction φ hys`: the translations of the pairs `(y, x)` through `φ`.
* `CoreLean.WilsonLoop.pairTranslationRep φ hG hys`: the translations on the `𝔤`-valued `ℓ²`
  functions on the pairs.

## Main statements

* `CoreLean.WilsonLoop.isIntertwiningMap_unitGaugeFixingMap`: `A` commutes with the translations
  at an invariant field.
* `CoreLean.WilsonLoop.stabilizer_pairAddAction_eq_bot`,
  `CoreLean.WilsonLoop.finrank_blochBlock_pairTranslationRep_mul_card`: the translations act
  freely on the pairs, and the dimensions of the Bloch blocks of the pairs.

## References

* Core `def:unit-form`(i), `eq:unit-gauge-fixing`, `def:grid-maps`(iii).
* Supplement `S-sec:symbols` ("Cosets"), `S-prop:current-terms` (step (b)).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open GaugeGroup

variable {m L : ℕ} {H : Type*} [AddCommGroup H] (φ : H →+ Site m) {ys : Finset (Site m)}
  (hys : ∀ g, ∀ y ∈ ys, φ g + y ∈ ys)

/-- **The translations of the pairs `(y, x)` of a centre `y ∈ ys` and a point `x` of its block
through `φ`**: `g` moves `(y, x)` to `(φ g + y, x)`, for a set `ys` of centres invariant under the
translations: the translations of the sites (`siteAddAction`) restricted to `ys`
(`AddAction.subtype`), on the first factor (`AddAction.prodFst`). -/
abbrev pairAddAction : AddAction H (ys × blockPtsNonCentre L) :=
  letI := siteAddAction φ
  letI := AddAction.subtype H (· ∈ ys) hys
  AddAction.prodFst H ys (blockPtsNonCentre L)

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **The translations on the `𝔤`-valued `ℓ²` functions on the pairs**
(`Representation.translationL2` of `pairAddAction`): `(g · f)(y, x) = f(φ g + y, x)`. -/
def pairTranslationRep :
    Representation ℝ (Multiplicative H) (LieSpace.L2 hG (ys × blockPtsNonCentre L)) :=
  letI := pairAddAction (L := L) φ hys
  Representation.translationL2 ℝ (LieSpace hG) H (ys × blockPtsNonCentre L)

variable {φ hys hG}

@[simp]
theorem ofLp_pairTranslationRep_apply (g : Multiplicative H)
    (f : LieSpace.L2 hG (ys × blockPtsNonCentre L)) (p : ys × blockPtsNonCentre L) :
    (pairTranslationRep φ hys hG g f).ofLp p =
      f.ofLp (⟨φ g.toAdd + p.1, hys g.toAdd _ p.1.2⟩, p.2) :=
  rfl

/-- **The translations of the pairs preserve the `ℓ²` scalar product.** -/
theorem isUnitary_pairTranslationRep : (pairTranslationRep (L := L) φ hys hG).IsUnitary :=
  letI := pairAddAction (L := L) φ hys
  Representation.isUnitary_translationL2

/-- **The translations of the pairs act freely** when `φ` is injective: they move the centre by
`φ g` (`AddAction.stabilizer_eq_bot_of_map_vadd`). -/
theorem stabilizer_pairAddAction_eq_bot (hφ : Function.Injective φ)
    (p : ys × blockPtsNonCentre L) :
    letI := pairAddAction (L := L) φ hys
    AddAction.stabilizer H p = ⊥ :=
  letI := pairAddAction (L := L) φ hys
  AddAction.stabilizer_eq_bot_of_map_vadd (f := fun p : ys × blockPtsNonCentre L ↦ (p.1 : Site m))
    hφ (fun _ _ ↦ rfl) p

/-- **The dimension of a real Bloch block of the translations of the pairs**, for translations
which act through an injective homomorphism:
`dim X_O · |H| = |O ∪ (-O)| · |ys| · |B^1 \ {0}| · dim 𝔤`. -/
theorem finrank_blochBlock_pairTranslationRep_mul_card [Fintype H] (hφ : Function.Injective φ)
    (ψ₀ : AddChar H ℂ) (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    Module.finrank ℝ ((pairTranslationRep (L := L) φ hys hG).blochBlock ψ₀ O) * Nat.card H =
      #{χ | ψ₀.blochPair χ = O} * (#ys * #(blockPtsNonCentre L)) *
        Module.finrank ℝ (LieSpace hG) := by
  let := pairAddAction (L := L) φ hys
  rw [pairTranslationRep, Representation.finrank_blochBlock_translationL2_mul_card
    (stabilizer_pairAddAction_eq_bot (hys := hys) hφ), Nat.card_prod, Nat.card_eq_finsetCard,
    Nat.card_eq_finsetCard]

variable (hys) in
/-- **The gauge-fixing map commutes with the translations at an invariant field** (Core
`def:unit-form`(i), `def:grid-maps`(iii); Supplement `S-sec:symbols`, "Cosets"): if `V` is invariant
under the translations of the unit lattice by the lifts `L φ g` of the translations of the block
lattice, then `A(B(·, L φ g + ·))(y, x) = (A B)(φ g + y, x)`, for a set `ys` of centres invariant
under the translations: the linear parts of the transports are carried by the translations
(`unitTransportLin_pullback_translation`). -/
theorem isIntertwiningMap_unitGaugeFixingMap [NeZero m] [NeZero (L * m)] {V : Config N (L * m)}
    (hV : ∀ g, StraightExtension.translate V (scaleSite L (φ g)) = V) :
    (bondTranslationRep ((scaleSiteHom L).comp φ) hG).IsIntertwiningMap
      (pairTranslationRep φ hys hG) (unitGaugeFixingMap hG L V ys) where
  isIntertwining g f := by
    ext p
    have hV' : AverageHolo.act ((LatticeSymm.translation (φ g.toAdd)).scale L).bond V = V := by
      rw [LatticeSymm.scale_translation, LatticeSymm.act_translation, ← scaleSite_neg,
        ← map_neg]
      exact hV _
    have e := unitTransportLin_pullback_translation V (φ g.toAdd) p.1 p.2
      (LieSpace.valForm1L2 hG _ f)
    rw [hV', LatticeSymm.formPullback_scale_translation_apply] at e
    rw [ofLp_unitGaugeFixingMap_apply, ofLp_pairTranslationRep_apply,
      ofLp_unitGaugeFixingMap_apply, valForm1L2_bondTranslationRep _ rfl V,
      LatticeSymm.formPullback_translation_apply]
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, scaleSiteHom_apply]
    rw [e, add_comm]

end WilsonLoop

end CoreLean
