module

public import CoreLean.WilsonLoop.Core.FamilyInsertions

/-!
# Single factors in the word expansion

For [WL] `lem:word-expansion` and `lem:tensor-members`, a free factor has a single
place. The tensor at a factor is analytic at a point wherever the transports along
the loops and the insertions are analytic there, including in joint parameters.
-/

@[expose] public section

open Finset PiTensorProduct
open scoped TensorProduct

namespace CoreLean.WilsonLoop

open CyclicArc

variable {κ Q : Type*} [Fintype κ] [DecidableEq κ] {𝔅 : Finset Q}

/-- A free factor of the collapsed word has a single place ([WL] `lem:tensor-size`). -/
theorem card_familyFactorPlaces_of_isLeft {P : κ → ℕ} {ints : Q → Finset (Σ c, CyclicArc (P c))}
    {a : familyFactors ints 𝔅} (ha : a.1.isLeft) :
    Fintype.card (familyFactorPlaces ints 𝔅 a.1) = 1 := by
  have hm := a.2
  rw [← Sum.inl_getLeft _ ha] at hm ⊢
  rw [Fintype.card_coe, familyFactorPlaces_inl_of_notMem (inl_mem_familyFactors.1 hm),
    card_singleton]

variable {β : Type*} {γ : κ → List β} {ints : Q → Finset (Σ c, CyclicArc (γ c).length)}
  {𝒜 : κ → Type*} [∀ c, NormedRing (𝒜 c)]

/-- The tensor of a free factor consists of its bond transport ([WL] `lem:tensor-size`). -/
theorem IsArcFamily.factorTensor_of_isLeft {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [∀ c, NormedAlgebra 𝕜 (𝒜 c)] (h : IsArcFamily ints 𝔅) (u : ∀ c, β → 𝒜 c)
    (Y : ∀ W : 𝔅, ⨂[𝕜] I : ints W, 𝒜 I.1.1)
    {a : familyFactors ints 𝔅} (ha : a.1.isLeft) :
    h.factorTensor u Y a = ⨂ₜ[𝕜] i : familyFactorPlaces ints 𝔅 a.1,
      u i.1.1 ((γ i.1.1).get (heads (𝔅.biUnion ints) i.1.1)[i.1.2]) := by
  obtain ⟨x | W, hx⟩ := a
  · exact h.factorTensor_inl _ _ hx
  · contradiction

/-- Pointwise analyticity of a word factor in [WL] `lem:word-expansion`. Only the
transports on the loops are required. -/
theorem IsArcFamily.analyticAt_factorTensor [∀ c, NormedAlgebra ℂ (𝒜 c)]
    [∀ c, FiniteDimensional ℂ (𝒜 c)] (h : IsArcFamily ints 𝔅)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {x : X}
    {u : X → ∀ c, β → 𝒜 c} {Y : X → ∀ W : 𝔅, ⨂[ℂ] I : ints W, 𝒜 I.1.1}
    (hu : ∀ c (j : Fin (γ c).length), AnalyticAt ℂ (fun s ↦ u s c ((γ c).get j)) x)
    (hY : ∀ W, AnalyticAt ℂ (fun s ↦ Y s W) x) (a : familyFactors ints 𝔅) :
    AnalyticAt ℂ (fun s ↦ h.factorTensor (u s) (Y s) a) x := by
  obtain ⟨a | W, ha⟩ := a
  · simp only [h.factorTensor_inl]
    exact ((tprodL ℂ (E := fun i : familyFactorPlaces ints 𝔅 (.inl a) ↦
      𝒜 i.1.1)).analyticOnNhd _ (Set.mem_univ _)).comp
      (AnalyticAt.pi fun i ↦ hu i.1.1 (heads (𝔅.biUnion ints) i.1.1)[i.1.2])
  · exact (ContinuousLinearMap.analyticAt (h.collapsedInsertion ℂ 𝒜
      (inr_mem_familyFactors.1 ha)).toLinearIsometry.toContinuousLinearMap _).comp
      (hY ⟨W, inr_mem_familyFactors.1 ha⟩)

end CoreLean.WilsonLoop
