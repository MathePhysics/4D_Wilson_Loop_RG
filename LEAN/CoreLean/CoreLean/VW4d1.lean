module

public import CoreLean.WalkFamilySum
public import CoreLean.GWG1
public import CoreLean.GD16
public import CoreLean.WalkEnds0

@[expose] public section

/-! # Families with their expansions

A family of walk terms together with the operators it expands at the quadruples of a set `P` (`FamX`), and the
operations of `lem:walk-expansion-product` on such pairs: the product of two families (`FamX.prod`, from `prod_family`
and `prod_expansion`, the quadruples of `P` admissible on the torus), the union (`FamX.add`), a bounded covariant
operator on the left or on the right (`FamX.compL`, `FamX.compR`), and the monotonicity in the rate and the constant.
These are the steps of the products of `lem:vertex-walks`(ii).
* `FamX`, `FamX.prod`, `FamX.add`, `FamX.compL`, `FamX.compR`, `FamX.mono_rate`, `FamX.mono_B`, `FamX.congr`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ} {G : GaugeGroup N}
  {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **A family of walk terms with the operators it expands** at the quadruples of `P`. -/
def FamX {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) (G : GaugeGroup N)
    (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] (κ₁ : ObjKind (N := N) (S := S) E₁)
    (κ₂ : ObjKind (N := N) (S := S) E₂) (B : ℝ) (p : ℤ) (δ : ℝ) (P : Quad S N → Prop) (A : Quad S N → E₁ →L[ℂ] E₂) : Prop :=
  ∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad S N → E₁ →L[ℂ] E₂),
    IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K ∧ ∀ Φ, P Φ → IsWalkExpansion K Φ (A Φ)

variable {E₀ E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℂ E₀] [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
  {κ₀ : ObjKind (N := N) (S := S) E₀} {κ₁ : ObjKind (N := N) (S := S) E₁} {κ₂ : ObjKind (N := N) (S := S) E₂}
  {κ₃ : ObjKind (N := N) (S := S) E₃}
  {P : Quad S N → Prop}

/-- A family from `IsWalkFamily` and its expansions. -/
lemma FamX.mk' {B : ℝ} {p : ℤ} {δ : ℝ} {I : Type} {ω : I → RWalk hD RW} {b : I → ℝ}
    {K : I → Quad S N → E₁ →L[ℂ] E₂} {A : Quad S N → E₁ →L[ℂ] E₂} (h : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K)
    (hA : ∀ Φ, P Φ → IsWalkExpansion K Φ (A Φ)) : FamX hD RW G 𝔔 κ₁ κ₂ B p δ P A :=
  ⟨I, ω, b, K, h, hA⟩

/-- **The product** of two families with expansions. -/
theorem FamX.prod [FiniteDimensional ℂ E₃] (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {B B' : ℝ} {p p' : ℤ} {δ : ℝ}
    {A : Quad S N → E₂ →L[ℂ] E₃} {A' : Quad S N → E₁ →L[ℂ] E₂}
    (h : FamX hD RW G 𝔔 κ₂ κ₃ B p δ P A) (h' : FamX hD RW G 𝔔 κ₁ κ₂ B' p' δ P A')
    (hκ₁ : κ₁.IsBlockNorm) (hκ₂ : κ₂.IsBlockNorm) (hκ₃ : κ₃.IsBlockNorm) (hδ : 0 < δ)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hp' : 4 * |(p' : ℝ)| * Real.log S.L ≤ δ * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hP : ∀ Φ, P Φ → Admissible hD RW 𝔔 Set.univ Φ) :
    FamX hD RW G 𝔔 κ₁ κ₃ ((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ p'.natAbs * countN2 S.L RW * B * B')
      (p + p') (δ / 2) P (fun Φ => (A Φ).comp (A' Φ)) := by
  obtain ⟨I, ω, b, K, hK, hA⟩ := h
  obtain ⟨I', ω', b', K', hK', hA'⟩ := h'
  exact ⟨_, _, _, _, prod_family hsep hK hK' hκ₁ hκ₂ hδ hr1 hp', fun Φ hΦ =>
    prod_expansion hsep hK hK' hκ₁ hκ₂ hκ₃ hδ hr1 hp' Φ (A Φ) (A' Φ) (hP Φ hΦ) (hA Φ hΦ) (hA' Φ hΦ)⟩

/-- **The union** of two families with expansions. -/
theorem FamX.add {B₁ B₂ : ℝ} {p : ℤ} {δ : ℝ} {A₁ A₂ : Quad S N → E₁ →L[ℂ] E₂}
    (h₁ : FamX hD RW G 𝔔 κ₁ κ₂ B₁ p δ P A₁) (h₂ : FamX hD RW G 𝔔 κ₁ κ₂ B₂ p δ P A₂) :
    FamX hD RW G 𝔔 κ₁ κ₂ (B₁ + B₂) p δ P (fun Φ => A₁ Φ + A₂ Φ) := by
  obtain ⟨I, ω, b, K, hK, hA⟩ := h₁
  obtain ⟨I', ω', b', K', hK', hA'⟩ := h₂
  exact ⟨_, _, _, _, hK.sum hK', fun Φ hΦ => (hA Φ hΦ).sum (hA' Φ hΦ)⟩

/-- **A bounded covariant operator on the left.** -/
theorem FamX.compL {B : ℝ} {p : ℤ} {δ : ℝ} {A : Quad S N → E₁ →L[ℂ] E₂} (h : FamX hD RW G 𝔔 κ₁ κ₂ B p δ P A)
    (M : E₂ →L[ℂ] E₃) {c : ℝ} (hc : 0 ≤ c) (hblk : ∀ U g y, κ₃.blk U (M g) y ≤ c * κ₂.blk U g y)
    (hnn : ∀ U g y, 0 ≤ κ₃.blk U g y)
    (hact : ∀ u : Fine → GLN, (∀ x, u x ∈ G.complexified) → ∀ g, M (κ₂.act u g) = κ₃.act u (M g)) :
    FamX hD RW G 𝔔 κ₁ κ₃ (c * B) p δ P (fun Φ => M.comp (A Φ)) := by
  obtain ⟨I, ω, b, K, hK, hA⟩ := h
  exact ⟨_, _, _, _, hK.comp_left M hc hblk hnn hact, fun Φ hΦ => (hA Φ hΦ).comp_left M⟩

/-- **A bounded covariant operator on the right**, commuting with the restrictions. -/
theorem FamX.compR {B : ℝ} {p : ℤ} {δ : ℝ} {A : Quad S N → E₁ →L[ℂ] E₂} (h : FamX hD RW G 𝔔 κ₁ κ₂ B p δ P A)
    (M : E₀ →L[ℂ] E₁) {c : ℝ} (hc : 0 ≤ c) (hblk : ∀ U f y, κ₁.blk U (M f) y ≤ c * κ₀.blk U f y)
    (hrest : ∀ X f, κ₁.rest X (M f) = M (κ₀.rest X f))
    (hact : ∀ u : Fine → GLN, (∀ x, u x ∈ G.complexified) → ∀ f, M (κ₀.act u f) = κ₁.act u (M f)) :
    FamX hD RW G 𝔔 κ₀ κ₂ (c * B) p δ P (fun Φ => (A Φ).comp M) := by
  obtain ⟨I, ω, b, K, hK, hA⟩ := h
  exact ⟨_, _, _, _, hK.comp_right M hc hblk hrest hact, fun Φ hΦ => (hA Φ hΦ).comp_right M⟩

/-- A smaller rate. -/
theorem FamX.mono_rate {B : ℝ} {p : ℤ} {δ δ' : ℝ} {A : Quad S N → E₁ →L[ℂ] E₂}
    (h : FamX hD RW G 𝔔 κ₁ κ₂ B p δ P A) (hκ₁ : ∀ U f y, 0 ≤ κ₁.blk U f y) (hδ : δ' ≤ δ) :
    FamX hD RW G 𝔔 κ₁ κ₂ B p δ' P A := by
  obtain ⟨I, ω, b, K, hK, hA⟩ := h
  exact ⟨_, _, _, _, hK.mono_rate hκ₁ hδ, hA⟩

/-- A larger constant. -/
theorem FamX.mono_B {B B' : ℝ} {p : ℤ} {δ : ℝ} {A : Quad S N → E₁ →L[ℂ] E₂}
    (h : FamX hD RW G 𝔔 κ₁ κ₂ B p δ P A) (hB : B ≤ B') : FamX hD RW G 𝔔 κ₁ κ₂ B' p δ P A := by
  obtain ⟨I, ω, b, K, hK, hA⟩ := h
  exact ⟨_, _, _, _, hK.mono_const hB, hA⟩

/-- A smaller exponent. -/
theorem FamX.mono_p {B : ℝ} {p p' : ℤ} {δ : ℝ} {A : Quad S N → E₁ →L[ℂ] E₂}
    (h : FamX hD RW G 𝔔 κ₁ κ₂ B p' δ P A) (hκ₁ : ∀ U f y, 0 ≤ κ₁.blk U f y) (hp : p ≤ p') :
    FamX hD RW G 𝔔 κ₁ κ₂ B p δ P A := by
  obtain ⟨I, ω, b, K, hK, hA⟩ := h
  exact ⟨_, _, _, _, hK.mono_p hκ₁ hp, hA⟩

/-- Equal parameters and operators. -/
theorem FamX.congr {B B' : ℝ} {p p' : ℤ} {δ δ' : ℝ} {A A' : Quad S N → E₁ →L[ℂ] E₂}
    (h : FamX hD RW G 𝔔 κ₁ κ₂ B p δ P A) (hB : B = B') (hp : p = p') (hδ : δ = δ')
    (hA : ∀ Φ, P Φ → A Φ = A' Φ) : FamX hD RW G 𝔔 κ₁ κ₂ B' p' δ' P A' := by
  obtain ⟨I, ω, b, K, hK, hA0⟩ := h
  subst hB hp hδ
  exact ⟨_, _, _, _, hK, fun Φ hΦ => hA Φ hΦ ▸ hA0 Φ hΦ⟩

/-- A smaller set of quadruples. -/
theorem FamX.mono_P {B : ℝ} {p : ℤ} {δ : ℝ} {A : Quad S N → E₁ →L[ℂ] E₂} {P' : Quad S N → Prop}
    (h : FamX hD RW G 𝔔 κ₁ κ₂ B p δ P A) (hP : ∀ Φ, P' Φ → P Φ) : FamX hD RW G 𝔔 κ₁ κ₂ B p δ P' A := by
  obtain ⟨I, ω, b, K, hK, hA⟩ := h
  exact ⟨_, _, _, _, hK, fun Φ hΦ => hA Φ (hP Φ hΦ)⟩

end WalkFamilies
end CoreLean

end
