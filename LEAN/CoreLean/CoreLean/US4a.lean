module

public import CoreLean.PB1
public import CoreLean.MW4c0

@[expose] public section

/-! # `lem:unit-second-entry`, US4a: families with their expansions — restriction, negation, series

Tools for the proof of `lem:unit-second-entry` on families with their expansions (`FamX`): a family on `𝔔` is one on a
smaller family of local domains (`FamX.mono_dom`); the negatives of a family into a kind with a block norm
(`FamX.neg`); the products `R_{ι₁}⋯R_{ι_m}`, `m ≥ 1`, of a family `(R_ι)` with the exponent `0` and a small constant,
an expansion of `(I - R)^{-1} - I` with `I - R` invertible (`FamX.series`, `lem:walk-expansion-product`(ii)).
* `FamX.mono_dom`, `FamX.neg`, `FamX.series`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ} {G : GaugeGroup N}
  {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {P : Quad S N → Prop}

local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
  {κ₁ : ObjKind (N := N) (S := S) E₁} {κ₂ : ObjKind (N := N) (S := S) E₂}

omit [NeZero N] in
/-- **A family on `𝔔` is a family on every smaller family of local domains.** -/
theorem FamX.mono_dom {𝔔' : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {B : ℝ} {p : ℤ} {δ : ℝ}
    {A : Quad S N → E₁ →L[ℂ] E₂} (h : FamX hD RW G 𝔔 κ₁ κ₂ B p δ P A) (h𝔔 : ∀ q r Φ, Φ ∈ 𝔔' q r → Φ ∈ 𝔔 q r) :
    FamX hD RW G 𝔔' κ₁ κ₂ B p δ P A := by
  obtain ⟨I, ω, b, K, hK, hA⟩ := h
  exact ⟨I, ω, b, K, hK.mono_dom h𝔔, hA⟩

/-- **The negatives of a family** into a kind with a block norm. -/
theorem FamX.neg {B : ℝ} {p : ℤ} {δ : ℝ} {A : Quad S N → E₁ →L[ℂ] E₂} (hκ₂ : κ₂.IsBlockNorm)
    (hact : ∀ u (g : E₂), κ₂.act u (-g) = -κ₂.act u g) (h : FamX hD RW G 𝔔 κ₁ κ₂ B p δ P A) :
    FamX hD RW G 𝔔 κ₁ κ₂ B p δ P (fun Φ => -A Φ) := by
  obtain ⟨I, ω, b, K, hK, hA⟩ := h
  refine ⟨I, ω, b, _, IsWalkFamily.neg_of_blockNorm hκ₂ hact hK, fun Φ hΦ f => ?_⟩
  simpa using (hA Φ hΦ f).neg

omit [NeZero N] in
/-- **The series of a family with a small constant** (`lem:walk-expansion-product`(ii)): if `(R_ι)` has the exponent `0`
and `c₁(½, δ/2)N''θ ≤ ½`, then at the quadruples of `P` the operator `I - R` is invertible, and the products of the
linked chains form a family with the constant `2θ` and the rate `δ/2`, an expansion of `(I - R)^{-1} - I`. -/
theorem FamX.series (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {κ : ObjKind (N := N) (S := S) E} (hκ : κ.IsBlockNorm) {θ δ : ℝ}
    {R : Quad S N → E →L[ℂ] E} (h : FamX hD RW G 𝔔 κ κ θ 0 δ P R) (hδ : 0 < δ)
    (hr : (S.toContSeq).r1 (1 / 2) (δ / 2) ≤ RM)
    (hθ : (S.toContSeq).c1 (1 / 2) (δ / 2) * countN2 S.L RW * θ ≤ 1 / 2)
    (hP : ∀ Φ, P Φ → Admissible hD RW 𝔔 Set.univ Φ) :
    (∀ Φ, P Φ → IsUnit (ContinuousLinearMap.id ℂ E - R Φ)) ∧
      FamX hD RW G 𝔔 κ κ (2 * θ) 0 (δ / 2) P
        (fun Φ => Ring.inverse (ContinuousLinearMap.id ℂ E - R Φ) - ContinuousLinearMap.id ℂ E) := by
  obtain ⟨I, ω, b, K, hK, hA⟩ := h
  obtain ⟨-, hii⟩ := walk_expansion_product (hD := hD) (RW := RW) G h28 hsep
  obtain ⟨ω'', -, hfam, hexp⟩ := hii κ hκ 𝔔 θ δ ω b K hK hδ hr hθ
  have key : ∀ Φ, P Φ → ∃ Inv : E →L[ℂ] E,
      (ContinuousLinearMap.id ℂ E - R Φ).comp Inv = ContinuousLinearMap.id ℂ E ∧
      Inv.comp (ContinuousLinearMap.id ℂ E - R Φ) = ContinuousLinearMap.id ℂ E ∧
      Ring.inverse (ContinuousLinearMap.id ℂ E - R Φ) = Inv ∧
      IsWalkExpansion (fun (j : {l : List I // l ≠ [] ∧ l.IsChain fun ι ι' => (ω ι).Linked (ω ι')})
        (Φ : Quad S N) => j.1.foldr (fun ι T => (K ι Φ).comp T) (ContinuousLinearMap.id ℂ E)) Φ
        (Inv - ContinuousLinearMap.id ℂ E) := fun Φ hΦ => by
    obtain ⟨Inv, h1, h2, h3⟩ := hexp Φ (R Φ) (hP Φ hΦ) (hA Φ hΦ)
    let u : (E →L[ℂ] E)ˣ := ⟨ContinuousLinearMap.id ℂ E - R Φ, Inv, h1, h2⟩
    have hu : Ring.inverse (ContinuousLinearMap.id ℂ E - R Φ) = Inv := by
      have := Ring.inverse_unit u
      exact this
    exact ⟨Inv, h1, h2, hu, h3⟩
  refine ⟨fun Φ hΦ => ?_, _, ω'', _, _, hfam, fun Φ hΦ => ?_⟩
  · obtain ⟨Inv, h1, h2, -, -⟩ := key Φ hΦ
    exact ⟨⟨ContinuousLinearMap.id ℂ E - R Φ, Inv, h1, h2⟩, rfl⟩
  · obtain ⟨Inv, -, -, hu, h3⟩ := key Φ hΦ
    beta_reduce
    rw [hu]
    exact h3

end WalkFamilies
end CoreLean

end
