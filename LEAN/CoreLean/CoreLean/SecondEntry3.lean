module

public import CoreLean.SecondEntry2

@[expose] public section

/-! # `lem:second-entry`, SE3: chains and sums of proper families

* `SEProper.chains`: the products along the chains of a proper family (`lem:walk-expansion-product`(ii), the series of
  the inverses of the operation (2)), with the walks of the concatenated cubes, form a proper family: each factor is
  a term of a walk whose region lies in that of the chain.
* `SEProper.add`, `SEProper.smul`, `SEProper.neg`: sums and multiples of the terms of proper families with the same
  walks (the operations (4) and (5) on terms).
-/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal LatticePaths

variable {N : ℕ} {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {ΩD : Set (Tor (ellT T.L T.mT))}
  {RW : ℕ} {hD : GridDirichlet T hM hR ΩD} {𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)}
  {Ok : Quad T N → Prop}

variable {E E₁ E₂ : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℂ E] [TopologicalSpace E₁]
  [AddCommMonoid E₁] [Module ℂ E₁] [TopologicalSpace E₂] [AddCommMonoid E₂] [Module ℂ E₂]

/-- **The chains of a proper family are proper.** -/
theorem SEProper.chains {I : Type*} {ω : I → RWalk hD RW} {R : I → Quad T N → E →L[ℂ] E} (h : SEProper 𝔔 Ok ω R)
    {P : List I → Prop} (W : {l : List I // P l} → RWalk hD RW)
    (hW : ∀ j, (W j).cubes = (j.1.map fun ι => (ω ι).cubes).flatten) :
    SEProper 𝔔 Ok W (fun j Φ => j.1.foldr (fun ι A => (R ι Φ).comp A) (ContinuousLinearMap.id ℂ E)) := by
  intro j Φ Φ' hO hO' hΦ hΦ' hU hJ
  have hX := RWalk.X_of_flatten ω j.1 (hW j)
  have hsub : ∀ ι ∈ j.1, (ω ι).X ⊆ (W j).X := fun ι hι x hx => by rw [hX]; exact ⟨ι, hι, hx⟩
  have key : ∀ l : List I, (∀ ι ∈ l, (ω ι).X ⊆ (W j).X) →
      l.foldr (fun ι A => (R ι Φ').comp A) (ContinuousLinearMap.id ℂ E) =
        l.foldr (fun ι A => (R ι Φ).comp A) (ContinuousLinearMap.id ℂ E) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a t ih =>
      intro hl
      have ha := hl a List.mem_cons_self
      simp only [List.foldr_cons]
      rw [h a Φ Φ' hO hO' (seAdm_mono ha hΦ) (seAdm_mono ha hΦ') hU (hJ.mono ha),
        ih (fun ι hι => hl ι (List.mem_cons_of_mem _ hι))]
  exact key j.1 hsub

/-- Sums of the terms of two proper families with the same walks. -/
theorem SEProper.add [ContinuousAdd E₂] {I : Type*} {ω : I → RWalk hD RW} {K L : I → Quad T N → E₁ →L[ℂ] E₂}
    (h : SEProper 𝔔 Ok ω K) (h' : SEProper 𝔔 Ok ω L) : SEProper 𝔔 Ok ω (fun ι Φ => K ι Φ + L ι Φ) :=
  fun ι Φ Φ' hO hO' hΦ hΦ' hU hJ => by
    dsimp only; rw [h ι Φ Φ' hO hO' hΦ hΦ' hU hJ, h' ι Φ Φ' hO hO' hΦ hΦ' hU hJ]

/-- Multiples of the terms of a proper family. -/
theorem SEProper.smul [ContinuousConstSMul ℂ E₂] {I : Type*} {ω : I → RWalk hD RW} {K : I → Quad T N → E₁ →L[ℂ] E₂}
    (h : SEProper 𝔔 Ok ω K) (c : I → ℂ) : SEProper 𝔔 Ok ω (fun ι Φ => c ι • K ι Φ) :=
  fun ι Φ Φ' hO hO' hΦ hΦ' hU hJ => by dsimp only; rw [h ι Φ Φ' hO hO' hΦ hΦ' hU hJ]

/-- Negatives of the terms of a proper family. -/
theorem SEProper.neg {E₄ E₅ : Type*} [TopologicalSpace E₄] [AddCommGroup E₄] [Module ℂ E₄]
    [IsTopologicalAddGroup E₄] [TopologicalSpace E₅] [AddCommGroup E₅] [Module ℂ E₅] {I : Type*}
    {ω : I → RWalk hD RW} {K : I → Quad T N → E₅ →L[ℂ] E₄}
    (h : SEProper 𝔔 Ok ω K) : SEProper 𝔔 Ok ω (fun ι Φ => -K ι Φ) :=
  fun ι Φ Φ' hO hO' hΦ hΦ' hU hJ => by dsimp only; rw [h ι Φ Φ' hO hO' hΦ hΦ' hU hJ]

end GridMaps
end CoreLean
