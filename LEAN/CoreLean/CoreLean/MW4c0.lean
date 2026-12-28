module

public import CoreLean.WalkFamilies
public import Mathlib.Tactic.Monotonicity.Lemmas
public import CoreLean.WalkDirichletHolderGlobalScale
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # Families of walk terms on smaller local domains

`def:walk-expansion`: the conditions (W1), (W2) of a family on `𝔔` are required at the quadruples admissible for `𝔔`; a
quadruple admissible for a smaller family of local domains `𝔔' ⊆ 𝔔` is admissible for `𝔔`, so a family on `𝔔` is a family on
`𝔔'` with the same constants (the core's "all the families named are families on `𝔔_X`", proof of `lem:minimiser-walks`).
* `Admissible.of_sub`, `IsWalkFamily.mono_dom`. -/

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds Transports SmallFieldBlocks

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

/-- Admissibility for a smaller family of local domains implies admissibility for the larger one. -/
lemma Admissible.of_sub {𝔔 𝔔' : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
    (h𝔔 : ∀ q r Φ, Φ ∈ 𝔔' q r → Φ ∈ 𝔔 q r) {X : Set (Site (SequenceAverages.N0 S))} {Φ : Quad S N}
    (h : Admissible hD RW 𝔔' X Φ) : Admissible hD RW 𝔔 X Φ :=
  fun q r hq hr hX => h𝔔 q r Φ (h q r hq hr hX)

/-- **A family on `𝔔` is a family on every `𝔔' ⊆ 𝔔`**, with the same constants. -/
theorem IsWalkFamily.mono_dom {G : GaugeGroup N} {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] {κ₁ : ObjKind (S := S) E₁} {κ₂ : ObjKind (S := S) E₂}
    {𝔔 𝔔' : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {B : ℝ} {p : ℤ} {δ : ℝ} {I : Type*}
    {ω : I → RWalk hD RW} {b : I → ℝ} {K : I → Quad S N → E₁ →L[ℂ] E₂}
    (h : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) (h𝔔 : ∀ q r Φ, Φ ∈ 𝔔' q r → Φ ∈ 𝔔 q r) :
    IsWalkFamily G κ₁ κ₂ 𝔔' B p δ ω b K where
  b_nonneg := h.b_nonneg
  reads_last := fun ι Φ hΦ f => h.reads_last ι Φ (hΦ.of_sub h𝔔) f
  vanishes_first := fun ι Φ hΦ f y hy => h.vanishes_first ι Φ (hΦ.of_sub h𝔔) f y hy
  bound := fun ι Φ hΦ f y hy => h.bound ι Φ (hΦ.of_sub h𝔔) f y hy
  local_quad := h.local_quad
  holo := fun ι U v W _ _ φ hLie hΦ => h.holo ι U v φ hLie (hΦ.of_sub h𝔔)
  covariant := fun ι Φ u hu hΦ hΦ' f => h.covariant ι Φ u hu (hΦ.of_sub h𝔔) (hΦ'.of_sub h𝔔) f
  majorant := h.majorant

end WalkFamilies
end CoreLean

end
