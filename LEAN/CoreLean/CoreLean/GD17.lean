import CoreLean.GD16

/-! # `lem:g-walks`: families of operators from `1`-forms to sources with expansions

BALABAN_CORE.tex, proof of `lem:g-walks` (l. 9966–9984): the families (G4)–(G12) of one direction `κ` are united, with
their signs, into one family whose sum is `Σ_□ D_κ gwTerms 𝒢_□`. `HasFam1 … B p δ P A` says that there is a family from
`1`-forms to sources with the constants `(B, p, δ)` which is an expansion of `A(Φ)` at the configurations of `P`. It is
stable under sums (`HasFam1.add`, constants added), signs (`HasFam1.neg`), smaller exponents and rates, and equal
operators. The terms of one cube of a family indexed by the cubes of `𝒟` are the operators of the cube
(`oneCubeT_sub`, `oneCubeG_sub`).
* `HasFam1`, `HasFam1.add`, `HasFam1.neg`, `HasFam1.mono_p`, `HasFam1.mono_rate`, `HasFam1.congr`, `oneCubeT_sub`,
  `oneCubeG_sub`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SmallFieldDecay CompressedInverse WalkIdentities

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

/-- **A family from `1`-forms to sources with an expansion of `A(Φ)` at the configurations of `P`.** -/
def HasFam1 {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
    (hD : GridDirichlet S hM hR ΩD) (RW : ℕ) (G : GaugeGroup N) (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N))
    (B : ℝ) (p : ℤ) (δ : ℝ) (P : Quad S N → Prop) (A : Quad S N → Forms →L[ℂ] (Fine → Mat)) : Prop :=
  ∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad S N → Forms →L[ℂ] (Fine → Mat)),
    IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind 𝔔 B p δ ω b K ∧ ∀ Φ, P Φ → IsWalkExpansion K Φ (A Φ)

variable {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
  {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
  {P : Quad S N → Prop}

lemma src1_nonneg (U : Config N (SequenceAverages.N0 S)) (J : Forms) (y : Bp S) :
    0 ≤ (sourceKind1 (N := N) (S := S)).blk U J y :=
  supSet_nonneg' _ _

lemma HasFam1.add {B₁ B₂ : ℝ} {p : ℤ} {δ : ℝ} {A₁ A₂ : Quad S N → Forms →L[ℂ] (Fine → Mat)}
    (h₁ : HasFam1 hD RW G 𝔔 B₁ p δ P A₁) (h₂ : HasFam1 hD RW G 𝔔 B₂ p δ P A₂) :
    HasFam1 hD RW G 𝔔 (B₁ + B₂) p δ P (fun Φ => A₁ Φ + A₂ Φ) := by
  obtain ⟨I₁, ω₁, b₁, K₁, hf₁, hx₁⟩ := h₁
  obtain ⟨I₂, ω₂, b₂, K₂, hf₂, hx₂⟩ := h₂
  exact ⟨I₁ ⊕ I₂, _, _, _, hf₁.sum hf₂, fun Φ hΦ => (hx₁ Φ hΦ).sum (hx₂ Φ hΦ)⟩

lemma HasFam1.neg {B : ℝ} {p : ℤ} {δ : ℝ} {A : Quad S N → Forms →L[ℂ] (Fine → Mat)}
    (h : HasFam1 hD RW G 𝔔 B p δ P A) : HasFam1 hD RW G 𝔔 B p δ P (fun Φ => -A Φ) := by
  obtain ⟨I, ω, b, K, hf, hx⟩ := h
  refine ⟨I, ω, b, fun ι Φ => -K ι Φ, hf.neg, fun Φ hΦ f => ?_⟩
  simpa using (hx Φ hΦ f).neg

lemma HasFam1.mono_p {B : ℝ} {p p' : ℤ} {δ : ℝ} {A : Quad S N → Forms →L[ℂ] (Fine → Mat)}
    (h : HasFam1 hD RW G 𝔔 B p' δ P A) (hp : p ≤ p') : HasFam1 hD RW G 𝔔 B p δ P A := by
  obtain ⟨I, ω, b, K, hf, hx⟩ := h
  exact ⟨I, ω, b, K, hf.mono_p src1_nonneg hp, hx⟩

lemma HasFam1.mono_rate {B : ℝ} {p : ℤ} {δ δ' : ℝ} {A : Quad S N → Forms →L[ℂ] (Fine → Mat)}
    (h : HasFam1 hD RW G 𝔔 B p δ P A) (hδ : δ' ≤ δ) : HasFam1 hD RW G 𝔔 B p δ' P A := by
  obtain ⟨I, ω, b, K, hf, hx⟩ := h
  exact ⟨I, ω, b, K, hf.mono_rate src1_nonneg hδ, hx⟩

lemma HasFam1.mono_B {B B' : ℝ} {p : ℤ} {δ : ℝ} {A : Quad S N → Forms →L[ℂ] (Fine → Mat)}
    (h : HasFam1 hD RW G 𝔔 B p δ P A) (hB : B ≤ B') : HasFam1 hD RW G 𝔔 B' p δ P A := by
  obtain ⟨I, ω, b, K, hf, hx⟩ := h
  exact ⟨I, ω, b, K, IsWalkFamily.mono_B hD hf hB, hx⟩

lemma HasFam1.congr {B B' : ℝ} {p : ℤ} {δ : ℝ} {A A' : Quad S N → Forms →L[ℂ] (Fine → Mat)}
    (h : HasFam1 hD RW G 𝔔 B p δ P A) (hB : B = B') (hA : ∀ Φ, P Φ → A Φ = A' Φ) :
    HasFam1 hD RW G 𝔔 B' p δ P A' := by
  obtain ⟨I, ω, b, K, hf, hx⟩ := h
  subst hB
  exact ⟨I, ω, b, K, hf, fun Φ hΦ => hA Φ hΦ ▸ hx Φ hΦ⟩

lemma HasFam1.mono_P {B : ℝ} {p : ℤ} {δ : ℝ} {A : Quad S N → Forms →L[ℂ] (Fine → Mat)} {P' : Quad S N → Prop}
    (h : HasFam1 hD RW G 𝔔 B p δ P A) (hP : ∀ Φ, P' Φ → P Φ) : HasFam1 hD RW G 𝔔 B p δ P' A := by
  obtain ⟨I, ω, b, K, hf, hx⟩ := h
  exact ⟨I, ω, b, K, hf, fun Φ hΦ => hx Φ (hP Φ hΦ)⟩

variable {hD' : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))}

omit [NeZero N] in
/-- The term of a family of one cube of `𝒟`, at a cube of `𝒟`. -/
lemma oneCubeT_sub (op : ∀ q : Cube S hM hR, (toDomainsDirichlet S hM hR hD').InD q →
    Config N (SequenceAverages.N0 S) → Module.End ℂ (Fine → Mat))
    (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD').InD q}) (Φ : Quad S N) :
    oneCubeT (hD := hD') op q.1 Φ = LinearMap.toContinuousLinearMap (op q.1 q.2 Φ.U) :=
  dif_pos q.2

omit [NeZero N] in
lemma oneCubeG_sub {E₁ E₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [FiniteDimensional ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [FiniteDimensional ℂ E₂]
    (op : ∀ q : Cube S hM hR, (toDomainsDirichlet S hM hR hD').InD q →
      Config N (SequenceAverages.N0 S) → E₁ →ₗ[ℂ] E₂)
    (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD').InD q}) (Φ : Quad S N) :
    oneCubeG hD' op q.1 Φ = LinearMap.toContinuousLinearMap (op q.1 q.2 Φ.U) :=
  dif_pos q.2

end WalkFamilies
end CoreLean

end
