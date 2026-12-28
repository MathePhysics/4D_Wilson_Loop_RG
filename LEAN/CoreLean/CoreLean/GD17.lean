module

public import CoreLean.GD16

@[expose] public section

/-! # `lem:g-walks`: families of operators from `1`-forms to sources with expansions

BALABAN_CORE.tex, proof of `lem:g-walks` (l. 9966–9984): the families (G4)–(G12) of one direction `κ` are united, with
their signs, into one family whose sum is `Σ_□ D_κ gwTerms 𝒢_□`. The explicit families from `1`-forms to sources
(`HasFamE`) are stable under signs (`HasFamE.neg1`), smaller exponents (`HasFamE.mono_p1`) and smaller rates
(`HasFamE.mono_rate1`); the source norm of a `1`-form is nonnegative (`src1_nonneg`). The terms of one cube of a family
indexed by the cubes of `𝒟` are the operators of the cube (`oneCubeT_sub`, `oneCubeG_sub`).
* `src1_nonneg`, `HasFamE.neg1`, `HasFamE.mono_p1`, `HasFamE.mono_rate1`, `oneCubeT_sub`, `oneCubeG_sub`. -/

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

variable {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
  {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
  {P : Quad S N → Prop}

lemma src1_nonneg (U : Config N (SequenceAverages.N0 S)) (J : Forms) (y : Bp S) :
    0 ≤ (sourceKind1 (N := N) (S := S)).blk U J y :=
  supSet_nonneg' _ _

/-- The negative of an explicit family from `1`-forms to sources. -/
lemma HasFamE.neg1 {B : ℝ} {p : ℤ} {δ : ℝ} {I : Type} {ω : I → RWalk hD RW}
    {K : I → Quad S N → Forms →L[ℂ] (Fine → Mat)} {A : Quad S N → Forms →L[ℂ] (Fine → Mat)}
    (h : HasFamE G sourceKind1 sourceKind 𝔔 B p δ P ω K A) :
    HasFamE G sourceKind1 sourceKind 𝔔 B p δ P ω (fun ι Φ => -K ι Φ) (fun Φ => -A Φ) := by
  obtain ⟨b, hf, hx⟩ := h
  refine ⟨b, hf.neg, fun Φ hΦ f => ?_⟩
  simpa using (hx Φ hΦ f).neg

lemma HasFamE.mono_p1 {B : ℝ} {p p' : ℤ} {δ : ℝ} {I : Type} {ω : I → RWalk hD RW}
    {K : I → Quad S N → Forms →L[ℂ] (Fine → Mat)} {A : Quad S N → Forms →L[ℂ] (Fine → Mat)}
    (h : HasFamE G sourceKind1 sourceKind 𝔔 B p' δ P ω K A) (hp : p ≤ p') :
    HasFamE G sourceKind1 sourceKind 𝔔 B p δ P ω K A := by
  obtain ⟨b, hf, hx⟩ := h
  exact ⟨b, hf.mono_p src1_nonneg hp, hx⟩

lemma HasFamE.mono_rate1 {B : ℝ} {p : ℤ} {δ δ' : ℝ} {I : Type} {ω : I → RWalk hD RW}
    {K : I → Quad S N → Forms →L[ℂ] (Fine → Mat)} {A : Quad S N → Forms →L[ℂ] (Fine → Mat)}
    (h : HasFamE G sourceKind1 sourceKind 𝔔 B p δ P ω K A) (hδ : δ' ≤ δ) :
    HasFamE G sourceKind1 sourceKind 𝔔 B p δ' P ω K A := by
  obtain ⟨b, hf, hx⟩ := h
  exact ⟨b, hf.mono_rate src1_nonneg hδ, hx⟩

variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD' : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)]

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
