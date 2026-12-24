module

public import CoreLean.SecondEntry8

@[expose] public section

/-! # `lem:second-entry`, SE9: the structural induction for the families reading the configuration only

The families of the walk sections are formed from the terms of one cube and of the walk expansions of `thm:walks` by
unions, linked products, compositions, multiples, and the products along chains. A term of one cube reads the quadruple
through its configuration, and `K_ι(Φ) = K_ι(𝐔, 0, 0, 0)` holds for it by definition (`Quad.reset`); a union or a
product of families with the property has it, but the identity is not definitional when the index is a variable of a
sum or a chain, so it is carried through the constructions by the closure lemmata (`UOnly.sumElim`, `UOnly.prodK`,
`UOnly.comp₂`, `UOnly.foldr'`, `UOnly.neg'`, `UOnly.smul'`, `UOnly.add₂`), in the order of the constructions. The
tactic `uonly` applies them recursively and closes the terms of one cube by `rfl`.
-/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity

variable {N : ℕ} {S : SeqDom}

section Closure

variable {E₁ E₂ E₃ : Type*} [TopologicalSpace E₁] [AddCommMonoid E₁] [Module ℂ E₁] [TopologicalSpace E₂]
  [AddCommMonoid E₂] [Module ℂ E₂] [TopologicalSpace E₃] [AddCommMonoid E₃] [Module ℂ E₃]

/-- **The terms read the quadruple through its configuration only** (terms with values in any type). -/
def UOnly' {I β : Type*} (K : I → Quad S N → β) : Prop :=
  ∀ ι (Φ Φ' : Quad S N), Φ'.U = Φ.U → K ι Φ' = K ι Φ

lemma UOnly'.of_reset {I β : Type*} {K : I → Quad S N → β} (h : ∀ ι Φ, K ι Φ = K ι Φ.reset) :
    UOnly' K :=
  fun ι Φ Φ' hU => by rw [h ι Φ, h ι Φ', Quad.reset_congr hU]

lemma UOnly'.sumElim {I J β : Type*} {K : I → Quad S N → β} {L : J → Quad S N → β}
    (h : UOnly' K) (h' : UOnly' L) : UOnly' (Sum.elim K L) := by
  rintro (ι | κ)
  · exact h ι
  · exact h' κ

lemma UOnly'.prodK {I J : Type*} {RW : ℕ} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
    {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {ω : I → RWalk hD RW} {ω' : J → RWalk hD RW}
    {K : I → Quad S N → E₂ →L[ℂ] E₃} {K' : J → Quad S N → E₁ →L[ℂ] E₂} (h : UOnly' K) (h' : UOnly' K') :
    UOnly' (prodK (ω := ω) (ω' := ω') K K') :=
  fun x Φ Φ' hU => by
    show (K x.1.1 Φ').comp (K' x.1.2 Φ') = (K x.1.1 Φ).comp (K' x.1.2 Φ)
    rw [h _ Φ Φ' hU, h' _ Φ Φ' hU]

/-- Pointwise compositions of two families on one index set. -/
lemma UOnly'.comp₂ {I : Type*} {A : I → Quad S N → E₂ →L[ℂ] E₃} {B : I → Quad S N → E₁ →L[ℂ] E₂}
    (hA : UOnly' A) (hB : UOnly' B) : UOnly' (fun ι Φ => (A ι Φ).comp (B ι Φ)) :=
  fun ι Φ Φ' hU => by dsimp only; rw [hA ι Φ Φ' hU, hB ι Φ Φ' hU]

lemma UOnly'.neg' {I : Type*} {E₄ E₅ : Type*} [TopologicalSpace E₄] [AddCommGroup E₄] [Module ℂ E₄]
    [IsTopologicalAddGroup E₄] [TopologicalSpace E₅] [AddCommGroup E₅] [Module ℂ E₅]
    {K : I → Quad S N → E₅ →L[ℂ] E₄} (h : UOnly' K) : UOnly' (fun ι Φ => -K ι Φ) :=
  fun ι Φ Φ' hU => by dsimp only; rw [h ι Φ Φ' hU]

lemma UOnly'.add₂ {I : Type*} [ContinuousAdd E₂] {K L : I → Quad S N → E₁ →L[ℂ] E₂} (h : UOnly' K)
    (h' : UOnly' L) : UOnly' (fun ι Φ => K ι Φ + L ι Φ) :=
  fun ι Φ Φ' hU => by dsimp only; rw [h ι Φ Φ' hU, h' ι Φ Φ' hU]

lemma UOnly'.smul' {I : Type*} [ContinuousConstSMul ℂ E₂] {K : I → Quad S N → E₁ →L[ℂ] E₂} (h : UOnly' K)
    (c : I → ℂ) : UOnly' (fun ι Φ => c ι • K ι Φ) :=
  fun ι Φ Φ' hU => by dsimp only; rw [h ι Φ Φ' hU]

/-- **The products along lists** of the terms of a family reading the configuration only. -/
lemma UOnly'.foldr' {I J : Type*} {R : I → Quad S N → E₁ →L[ℂ] E₁} (h : UOnly' R) (l : J → List I) :
    UOnly' (fun j Φ => (l j).foldr (fun ι A => (R ι Φ).comp A) (ContinuousLinearMap.id ℂ E₁)) := by
  intro j Φ Φ' hU
  dsimp only
  induction l j with
  | nil => rfl
  | cons a t ih => simp only [List.foldr_cons]; rw [h a Φ Φ' hU, ih]

end Closure

/-- **`uonly`**: the property `UOnly'` of a family formed by the constructions from terms of one cube. -/
macro "uonly" : tactic => `(tactic| repeat' (first
  | apply UOnly'.sumElim
  | apply UOnly'.prodK
  | apply UOnly'.foldr'
  | apply UOnly'.neg'
  | apply UOnly'.smul'
  | apply UOnly'.add₂
  | apply UOnly'.comp₂
  | assumption
  | exact UOnly'.of_reset (fun _ _ => rfl)))

end WalkFamilies
end CoreLean
