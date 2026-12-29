module

public import CoreLean.WilsonLoop.Core.LevelOperators
public import CoreLean.WilsonLoop.ForMathlib.GroupTheory.GroupAction.StabilizerEqBot
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochBlockFinrank

/-!
# The dimensions of the Bloch blocks of the translations of the sites and of the bonds

The translations `φ` of a torus act freely on its sites and on its bonds when `φ` is injective
(`stabilizer_siteAddAction_eq_bot`, `stabilizer_bondAddAction_eq_bot`), so the real Bloch blocks
of the `𝔤`-valued functions on the sites and on the bonds have the dimensions of
`finrank_blochBlock_translationL2_mul_card`:
`dim X_O · |H| = |O ∪ (-O)| · |Site n| · dim 𝔤` (`finrank_blochBlock_siteTranslationRep_mul_card`)
and the same with the bonds `Fin 4 × Site n` (`finrank_blochBlock_bondTranslationRep_mul_card`).

## Main statements

* `CoreLean.WilsonLoop.stabilizer_siteAddAction_eq_bot`,
  `CoreLean.WilsonLoop.stabilizer_bondAddAction_eq_bot`: the translations act freely.
* `CoreLean.WilsonLoop.finrank_blochBlock_siteTranslationRep_mul_card`,
  `CoreLean.WilsonLoop.finrank_blochBlock_bondTranslationRep_mul_card`: the dimensions of the
  blocks.

## References

* Supplement `S-sec:symbols` ("Cosets").
-/

@[expose] public section

open Finset Module

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {H : Type*} [AddCommGroup H] {n : ℕ}

/-- **The translations of the sites act freely** when `φ` is injective. -/
theorem stabilizer_siteAddAction_eq_bot {φ : H →+ Site n} (hφ : Function.Injective φ)
    (x : Site n) :
    letI := siteAddAction φ
    AddAction.stabilizer H x = ⊥ :=
  letI := siteAddAction φ
  AddAction.stabilizer_eq_bot_of_map_vadd (f := id) hφ (fun _ _ ↦ rfl) x

/-- **The dimension of a real Bloch block of the translations of the sites**, for translations
which act through an injective homomorphism:
`dim X_O · |H| = |O ∪ (-O)| · |Site n| · dim 𝔤`. -/
theorem finrank_blochBlock_siteTranslationRep_mul_card [Fintype H] [NeZero n]
    {φ : H →+ Site n} (hφ : Function.Injective φ) (ψ₀ : AddChar H ℂ)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    finrank ℝ ((siteTranslationRep φ hG).blochBlock ψ₀ O) * Nat.card H =
      #{χ | ψ₀.blochPair χ = O} * Nat.card (Site n) * finrank ℝ (LieSpace hG) := by
  let := siteAddAction φ
  exact Representation.finrank_blochBlock_translationL2_mul_card
    (stabilizer_siteAddAction_eq_bot hφ) ψ₀ O

/-- **The translations of the bonds act freely** when `φ` is injective: a bond moves with its
base point. -/
theorem stabilizer_bondAddAction_eq_bot {φ : H →+ Site n} (hφ : Function.Injective φ)
    (b : Fin 4 × Site n) :
    letI := bondAddAction φ
    AddAction.stabilizer H b = ⊥ :=
  letI := bondAddAction φ
  AddAction.stabilizer_eq_bot_of_map_vadd (f := Prod.snd) hφ (fun _ _ ↦ rfl) b

/-- **The dimension of a real Bloch block of the translations of the bonds**, for translations
which act through an injective homomorphism:
`dim X_O · |H| = |O ∪ (-O)| · |Fin 4 × Site n| · dim 𝔤`. -/
theorem finrank_blochBlock_bondTranslationRep_mul_card [Fintype H] [NeZero n]
    {φ : H →+ Site n} (hφ : Function.Injective φ) (ψ₀ : AddChar H ℂ)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    finrank ℝ ((bondTranslationRep φ hG).blochBlock ψ₀ O) * Nat.card H =
      #{χ | ψ₀.blochPair χ = O} * Nat.card (Fin 4 × Site n) * finrank ℝ (LieSpace hG) := by
  let := bondAddAction φ
  exact Representation.finrank_blochBlock_translationL2_mul_card
    (stabilizer_bondAddAction_eq_bot hφ) ψ₀ O

end CoreLean.WilsonLoop
