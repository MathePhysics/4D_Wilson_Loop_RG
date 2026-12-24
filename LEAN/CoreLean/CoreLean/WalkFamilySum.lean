module

public import CoreLean.WalkFamilies

@[expose] public section

/-! # The union of two families of walk terms

Two families on the same local domains, between the same kinds of objects, with the same order `p` and rate `δ`, form a
family indexed by the disjoint union, with the sum of the constants (W3 is checked on each part; W1, W2 are termwise)
(`IsWalkFamily.sum`), and the union of two expansions is an expansion of the sum (`IsWalkExpansion.sum`). -/

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom WalkBridge PartitionUnity

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}
variable {G : GaugeGroup N} {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℂ E₂] {κ₁ : ObjKind (S := S) E₁} {κ₂ : ObjKind (S := S) E₂}
  {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}

/-- **The union of two families of walk terms.** -/
theorem IsWalkFamily.sum {B₁ B₂ : ℝ} {p : ℤ} {δ : ℝ} {I J : Type*} {ω₁ : I → RWalk hD RW} {b₁ : I → ℝ}
    {K₁ : I → Quad S N → E₁ →L[ℂ] E₂} {ω₂ : J → RWalk hD RW} {b₂ : J → ℝ} {K₂ : J → Quad S N → E₁ →L[ℂ] E₂}
    (h₁ : IsWalkFamily G κ₁ κ₂ 𝔔 B₁ p δ ω₁ b₁ K₁) (h₂ : IsWalkFamily G κ₁ κ₂ 𝔔 B₂ p δ ω₂ b₂ K₂) :
    IsWalkFamily G κ₁ κ₂ 𝔔 (B₁ + B₂) p δ (Sum.elim ω₁ ω₂) (Sum.elim b₁ b₂) (Sum.elim K₁ K₂) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (ι | ι)
    exacts [h₁.b_nonneg ι, h₂.b_nonneg ι]
  · rintro (ι | ι)
    exacts [h₁.reads_last ι, h₂.reads_last ι]
  · rintro (ι | ι)
    exacts [h₁.vanishes_first ι, h₂.vanishes_first ι]
  · rintro (ι | ι)
    exacts [h₁.bound ι, h₂.bound ι]
  · rintro (ι | ι)
    exacts [h₁.local_quad ι, h₂.local_quad ι]
  · rintro (ι | ι) U v W _ _ φ hv hΦ
    exacts [h₁.holo ι U v φ hv hΦ, h₂.holo ι U v φ hv hΦ]
  · rintro (ι | ι)
    exacts [h₁.covariant ι, h₂.covariant ι]
  · intro q r s hs
    classical
    conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := s)]
    rw [Finset.sum_disjSum]
    exact add_le_add (h₁.majorant q r _ fun ι hι => hs _ (Finset.mem_toLeft.1 hι))
      (h₂.majorant q r _ fun ι hι => hs _ (Finset.mem_toRight.1 hι))

/-- **The union of two expansions is an expansion of the sum.** -/
lemma IsWalkExpansion.sum {I J : Type*} {K₁ : I → Quad S N → E₁ →L[ℂ] E₂} {K₂ : J → Quad S N → E₁ →L[ℂ] E₂}
    {Φ : Quad S N} {A₁ A₂ : E₁ →L[ℂ] E₂} (h₁ : IsWalkExpansion K₁ Φ A₁) (h₂ : IsWalkExpansion K₂ Φ A₂) :
    IsWalkExpansion (Sum.elim K₁ K₂) Φ (A₁ + A₂) := fun f =>
  HasSum.sum (f := fun ι => Sum.elim K₁ K₂ ι Φ f) (h₁ f) (h₂ f)

end WalkFamilies
end CoreLean

end
