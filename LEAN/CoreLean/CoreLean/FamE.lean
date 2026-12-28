module

public import CoreLean.WalkSer
public import CoreLean.VW4d2
public import CoreLean.US4a

@[expose] public section

/-! # Families of walk terms with given walks and terms, with the operators they expand

`FamE … ω K A`: the walks `ω` and the terms `K` given, some weights `b` making `(ω, b, K)` a family of walk terms
whose expansion at the quadruples of `P` is `A`. The operations of `FamX` (VW4d1) with their families explicit:
the product (`prodW`, `prodK`), the union (`Sum.elim`), a bounded covariant operator on either side, the monotonicity
in the parameters, and the restriction of the quadruples.
* `FamE`, `FamE.famX`, `FamE.prod`, `FamE.add`, `FamE.compL`, `FamE.compR`, `FamE.mono_rate`, `FamE.mono_B`,
  `FamE.mono_p`, `FamE.congr`, `FamE.mono_P`, `FamE.smul_div`, `FamE.mono_dom`, `FamE.neg`, `FamE.series`. -/

noncomputable section

namespace CoreLean
namespace WalkFamilies

open scoped Matrix.Norms.L2Operator

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ} {G : GaugeGroup N}
  {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **A family of walk terms with the walks `ω` and the terms `K`**, expanding `A` at the quadruples of `P`. -/
def FamE {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) (G : GaugeGroup N)
    (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] (κ₁ : ObjKind (N := N) (S := S) E₁)
    (κ₂ : ObjKind (N := N) (S := S) E₂) (B : ℝ) (p : ℤ) (δ : ℝ) (P : Quad S N → Prop) {I : Type}
    (ω : I → RWalk hD RW) (K : I → Quad S N → E₁ →L[ℂ] E₂) (A : Quad S N → E₁ →L[ℂ] E₂) : Prop :=
  ∃ b : I → ℝ, IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K ∧ ∀ Φ, P Φ → IsWalkExpansion K Φ (A Φ)

variable {E₀ E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℂ E₀] [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
  {κ₀ : ObjKind (N := N) (S := S) E₀} {κ₁ : ObjKind (N := N) (S := S) E₁} {κ₂ : ObjKind (N := N) (S := S) E₂}
  {κ₃ : ObjKind (N := N) (S := S) E₃}
  {P : Quad S N → Prop}

/-- A family with given walks and terms is a family. -/
lemma FamE.famX {B : ℝ} {p : ℤ} {δ : ℝ} {I : Type} {ω : I → RWalk hD RW} {K : I → Quad S N → E₁ →L[ℂ] E₂}
    {A : Quad S N → E₁ →L[ℂ] E₂} (h : FamE hD RW G 𝔔 κ₁ κ₂ B p δ P ω K A) : FamX hD RW G 𝔔 κ₁ κ₂ B p δ P A :=
  let ⟨b, hK, hA⟩ := h
  ⟨I, ω, b, K, hK, hA⟩

/-- **The product**: the walks `prodW ω ω'`, the terms `prodK K K'`. -/
theorem FamE.prod [FiniteDimensional ℂ E₃]
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {B B' : ℝ} {p p' : ℤ} {δ : ℝ}
    {A : Quad S N → E₂ →L[ℂ] E₃} {A' : Quad S N → E₁ →L[ℂ] E₂} {I I' : Type} {ω : I → RWalk hD RW}
    {K : I → Quad S N → E₂ →L[ℂ] E₃} {ω' : I' → RWalk hD RW} {K' : I' → Quad S N → E₁ →L[ℂ] E₂}
    (h : FamE hD RW G 𝔔 κ₂ κ₃ B p δ P ω K A) (h' : FamE hD RW G 𝔔 κ₁ κ₂ B' p' δ P ω' K' A')
    (hκ₁ : κ₁.IsBlockNorm) (hκ₂ : κ₂.IsBlockNorm) (hκ₃ : κ₃.IsBlockNorm) (hδ : 0 < δ)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hp' : 4 * |(p' : ℝ)| * Real.log S.L ≤ δ * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hP : ∀ Φ, P Φ → Admissible hD RW 𝔔 Set.univ Φ) :
    FamE hD RW G 𝔔 κ₁ κ₃ ((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ p'.natAbs * countN2 S.L RW * B * B')
      (p + p') (δ / 2) P (prodW ω ω') (prodK (ω := ω) (ω' := ω') K K') (fun Φ => (A Φ).comp (A' Φ)) := by
  obtain ⟨b, hK, hA⟩ := h
  obtain ⟨b', hK', hA'⟩ := h'
  exact ⟨_, prod_family hsep hK hK' hκ₁ hκ₂ hδ hr1 hp', fun Φ hΦ =>
    prod_expansion hsep hK hK' hκ₁ hκ₂ hκ₃ hδ hr1 hp' Φ (A Φ) (A' Φ) (hP Φ hΦ) (hA Φ hΦ) (hA' Φ hΦ)⟩

/-- **The union**: the walks `Sum.elim ω ω'`, the terms `Sum.elim K K'`. -/
theorem FamE.add {B₁ B₂ : ℝ} {p : ℤ} {δ : ℝ} {A₁ A₂ : Quad S N → E₁ →L[ℂ] E₂} {I I' : Type}
    {ω : I → RWalk hD RW} {K : I → Quad S N → E₁ →L[ℂ] E₂} {ω' : I' → RWalk hD RW}
    {K' : I' → Quad S N → E₁ →L[ℂ] E₂}
    (h₁ : FamE hD RW G 𝔔 κ₁ κ₂ B₁ p δ P ω K A₁) (h₂ : FamE hD RW G 𝔔 κ₁ κ₂ B₂ p δ P ω' K' A₂) :
    FamE hD RW G 𝔔 κ₁ κ₂ (B₁ + B₂) p δ P (Sum.elim ω ω') (Sum.elim K K') (fun Φ => A₁ Φ + A₂ Φ) := by
  obtain ⟨b, hK, hA⟩ := h₁
  obtain ⟨b', hK', hA'⟩ := h₂
  exact ⟨_, hK.sum hK', fun Φ hΦ => (hA Φ hΦ).sum (hA' Φ hΦ)⟩

/-- **A bounded covariant operator on the left**: the terms `M ∘ K`. -/
theorem FamE.compL {B : ℝ} {p : ℤ} {δ : ℝ} {A : Quad S N → E₁ →L[ℂ] E₂} {I : Type} {ω : I → RWalk hD RW}
    {K : I → Quad S N → E₁ →L[ℂ] E₂} (h : FamE hD RW G 𝔔 κ₁ κ₂ B p δ P ω K A)
    (M : E₂ →L[ℂ] E₃) {c : ℝ} (hc : 0 ≤ c) (hblk : ∀ U g y, κ₃.blk U (M g) y ≤ c * κ₂.blk U g y)
    (hnn : ∀ U g y, 0 ≤ κ₃.blk U g y)
    (hact : ∀ u : Fine → GLN, (∀ x, u x ∈ G.complexified) → ∀ g, M (κ₂.act u g) = κ₃.act u (M g)) :
    FamE hD RW G 𝔔 κ₁ κ₃ (c * B) p δ P ω (fun ι Φ => M.comp (K ι Φ)) (fun Φ => M.comp (A Φ)) := by
  obtain ⟨b, hK, hA⟩ := h
  exact ⟨_, hK.comp_left M hc hblk hnn hact, fun Φ hΦ => (hA Φ hΦ).comp_left M⟩

/-- **A bounded covariant operator on the right**: the terms `K ∘ M`. -/
theorem FamE.compR {B : ℝ} {p : ℤ} {δ : ℝ} {A : Quad S N → E₁ →L[ℂ] E₂} {I : Type} {ω : I → RWalk hD RW}
    {K : I → Quad S N → E₁ →L[ℂ] E₂} (h : FamE hD RW G 𝔔 κ₁ κ₂ B p δ P ω K A)
    (M : E₀ →L[ℂ] E₁) {c : ℝ} (hc : 0 ≤ c) (hblk : ∀ U f y, κ₁.blk U (M f) y ≤ c * κ₀.blk U f y)
    (hrest : ∀ X f, κ₁.rest X (M f) = M (κ₀.rest X f))
    (hact : ∀ u : Fine → GLN, (∀ x, u x ∈ G.complexified) → ∀ f, M (κ₀.act u f) = κ₁.act u (M f)) :
    FamE hD RW G 𝔔 κ₀ κ₂ (c * B) p δ P ω (fun ι Φ => (K ι Φ).comp M) (fun Φ => (A Φ).comp M) := by
  obtain ⟨b, hK, hA⟩ := h
  exact ⟨_, hK.comp_right M hc hblk hrest hact, fun Φ hΦ => (hA Φ hΦ).comp_right M⟩

/-- A smaller rate. -/
theorem FamE.mono_rate {B : ℝ} {p : ℤ} {δ δ' : ℝ} {A : Quad S N → E₁ →L[ℂ] E₂} {I : Type} {ω : I → RWalk hD RW}
    {K : I → Quad S N → E₁ →L[ℂ] E₂}
    (h : FamE hD RW G 𝔔 κ₁ κ₂ B p δ P ω K A) (hκ₁ : ∀ U f y, 0 ≤ κ₁.blk U f y) (hδ : δ' ≤ δ) :
    FamE hD RW G 𝔔 κ₁ κ₂ B p δ' P ω K A := by
  obtain ⟨b, hK, hA⟩ := h
  exact ⟨_, hK.mono_rate hκ₁ hδ, hA⟩

/-- A larger constant. -/
theorem FamE.mono_B {B B' : ℝ} {p : ℤ} {δ : ℝ} {A : Quad S N → E₁ →L[ℂ] E₂} {I : Type} {ω : I → RWalk hD RW}
    {K : I → Quad S N → E₁ →L[ℂ] E₂}
    (h : FamE hD RW G 𝔔 κ₁ κ₂ B p δ P ω K A) (hB : B ≤ B') : FamE hD RW G 𝔔 κ₁ κ₂ B' p δ P ω K A := by
  obtain ⟨b, hK, hA⟩ := h
  exact ⟨_, hK.mono_const hB, hA⟩

/-- A smaller exponent. -/
theorem FamE.mono_p {B : ℝ} {p p' : ℤ} {δ : ℝ} {A : Quad S N → E₁ →L[ℂ] E₂} {I : Type} {ω : I → RWalk hD RW}
    {K : I → Quad S N → E₁ →L[ℂ] E₂}
    (h : FamE hD RW G 𝔔 κ₁ κ₂ B p' δ P ω K A) (hκ₁ : ∀ U f y, 0 ≤ κ₁.blk U f y) (hp : p ≤ p') :
    FamE hD RW G 𝔔 κ₁ κ₂ B p δ P ω K A := by
  obtain ⟨b, hK, hA⟩ := h
  exact ⟨_, hK.mono_p hκ₁ hp, hA⟩

/-- Equal parameters and operators. -/
theorem FamE.congr {B B' : ℝ} {p p' : ℤ} {δ δ' : ℝ} {A A' : Quad S N → E₁ →L[ℂ] E₂} {I : Type}
    {ω : I → RWalk hD RW} {K : I → Quad S N → E₁ →L[ℂ] E₂}
    (h : FamE hD RW G 𝔔 κ₁ κ₂ B p δ P ω K A) (hB : B = B') (hp : p = p') (hδ : δ = δ')
    (hA : ∀ Φ, P Φ → A Φ = A' Φ) : FamE hD RW G 𝔔 κ₁ κ₂ B' p' δ' P ω K A' := by
  obtain ⟨b, hK, hA0⟩ := h
  subst hB hp hδ
  exact ⟨_, hK, fun Φ hΦ => hA Φ hΦ ▸ hA0 Φ hΦ⟩

/-- A smaller set of quadruples. -/
theorem FamE.mono_P {B : ℝ} {p : ℤ} {δ : ℝ} {A : Quad S N → E₁ →L[ℂ] E₂} {P' : Quad S N → Prop} {I : Type}
    {ω : I → RWalk hD RW} {K : I → Quad S N → E₁ →L[ℂ] E₂}
    (h : FamE hD RW G 𝔔 κ₁ κ₂ B p δ P ω K A) (hP : ∀ Φ, P' Φ → P Φ) :
    FamE hD RW G 𝔔 κ₁ κ₂ B p δ P' ω K A := by
  obtain ⟨b, hK, hA⟩ := h
  exact ⟨_, hK, fun Φ hΦ => hA Φ (hP Φ hΦ)⟩

/-- A scalar of modulus at most `1` on sources in divergence form: the terms `(c • 1) ∘ K`. -/
lemma FamE.smul_div {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] {κ₁ : ObjKind (N := N) (S := S) E₁}
    {β B : ℝ} (hB : 0 ≤ B) {p : ℤ} {δ : ℝ} {P : Quad S N → Prop}
    {A : Quad S N → E₁ →L[ℂ] (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S))} {I : Type} {ω : I → RWalk hD RW}
    {K : I → Quad S N → E₁ →L[ℂ] (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S))}
    (h : FamE hD RW G 𝔔 κ₁ (divKind β) B p δ P ω K A) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    FamE hD RW G 𝔔 κ₁ (divKind β) B p δ P ω
      (fun ι Φ => (c • ContinuousLinearMap.id ℂ (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
        Form1 N (SequenceAverages.N0 S))).comp (K ι Φ))
      (fun Φ => (c • ContinuousLinearMap.id ℂ (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
        Form1 N (SequenceAverages.N0 S))).comp (A Φ)) := by
  have dk := divKind_isBlockNorm (N := N) (S := S) β
  refine (h.compL (c • ContinuousLinearMap.id ℂ _) (norm_nonneg c) (fun U g y => ?_) dk.nonneg
    (fun u _ g => ?_)).mono_B (mul_le_of_le_one_left hB hc)
  · rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, dk.smul]
  · rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, divKind_act_smul]

omit [NeZero N] in
/-- A family on `𝔔` is a family on every smaller family of local domains. -/
theorem FamE.mono_dom {𝔔' : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {B : ℝ} {p : ℤ} {δ : ℝ}
    {A : Quad S N → E₁ →L[ℂ] E₂} {I : Type} {ω : I → RWalk hD RW} {K : I → Quad S N → E₁ →L[ℂ] E₂}
    (h : FamE hD RW G 𝔔 κ₁ κ₂ B p δ P ω K A) (h𝔔 : ∀ q r Φ, Φ ∈ 𝔔' q r → Φ ∈ 𝔔 q r) :
    FamE hD RW G 𝔔' κ₁ κ₂ B p δ P ω K A := by
  obtain ⟨b, hK, hA⟩ := h
  exact ⟨b, hK.mono_dom h𝔔, hA⟩

/-- **The negatives of a family** into a kind with a block norm: the terms `-K`. -/
theorem FamE.neg {B : ℝ} {p : ℤ} {δ : ℝ} {A : Quad S N → E₁ →L[ℂ] E₂} {I : Type} {ω : I → RWalk hD RW}
    {K : I → Quad S N → E₁ →L[ℂ] E₂} (hκ₂ : κ₂.IsBlockNorm)
    (hact : ∀ u (g : E₂), κ₂.act u (-g) = -κ₂.act u g) (h : FamE hD RW G 𝔔 κ₁ κ₂ B p δ P ω K A) :
    FamE hD RW G 𝔔 κ₁ κ₂ B p δ P ω (fun ι Φ => -K ι Φ) (fun Φ => -A Φ) := by
  obtain ⟨b, hK, hA⟩ := h
  refine ⟨b, IsWalkFamily.neg_of_blockNorm hκ₂ hact hK, fun Φ hΦ f => ?_⟩
  simpa using (hA Φ hΦ f).neg

omit [NeZero N] in
/-- **The series of a family with a small constant** (`lem:walk-expansion-product`(ii)): the walks `serW ω` of the
linked chains, the terms `serK K`, an expansion of `(I - R)^{-1} - I`. -/
theorem FamE.series (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {κ : ObjKind (N := N) (S := S) E} (hκ : κ.IsBlockNorm) {θ δ : ℝ}
    {R : Quad S N → E →L[ℂ] E} {I : Type} {ω : I → RWalk hD RW} {K : I → Quad S N → E →L[ℂ] E}
    (h : FamE hD RW G 𝔔 κ κ θ 0 δ P ω K R) (hδ : 0 < δ)
    (hr : (S.toContSeq).r1 (1 / 2) (δ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hθ : (S.toContSeq).c1 (1 / 2) (δ / 2) * countN2 S.L RW * θ ≤ 1 / 2)
    (hP : ∀ Φ, P Φ → Admissible hD RW 𝔔 Set.univ Φ) :
    (∀ Φ, P Φ → IsUnit (ContinuousLinearMap.id ℂ E - R Φ)) ∧
      FamE hD RW G 𝔔 κ κ (2 * θ) 0 (δ / 2) P (serW ω) (serK (ω := ω) K)
        (fun Φ => Ring.inverse (ContinuousLinearMap.id ℂ E - R Φ) - ContinuousLinearMap.id ℂ E) := by
  obtain ⟨b, hK, hA⟩ := h
  have hU := (FamX.series h28 hsep hκ (P := P) ⟨I, ω, b, K, hK, hA⟩ hδ hr hθ hP).1
  obtain ⟨-, hii⟩ := walk_expansion_product (hD := hD) (RW := RW) G h28 hsep
  obtain ⟨ω'', hc'', hfam, hexp⟩ := hii κ hκ 𝔔 θ δ ω b K hK hδ hr hθ
  obtain rfl : ω'' = serW ω := funext fun j => RWalk.ext_cubes (hc'' j)
  refine ⟨hU, _, hfam, fun Φ hΦ => ?_⟩
  obtain ⟨Inv, h1, h2, h3⟩ := hexp Φ (R Φ) (hP Φ hΦ) (hA Φ hΦ)
  have hu : Ring.inverse (ContinuousLinearMap.id ℂ E - R Φ) = Inv :=
    Ring.inverse_unit (⟨ContinuousLinearMap.id ℂ E - R Φ, Inv, h1, h2⟩ : (E →L[ℂ] E)ˣ)
  beta_reduce
  rw [hu]
  exact h3

end WalkFamilies
end CoreLean

end
