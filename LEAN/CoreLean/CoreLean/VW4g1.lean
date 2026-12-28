module

public import CoreLean.VW4f3b

@[expose] public section

/-! # `lem:vertex-walks`(ii) on one sequence

BALABAN_CORE.tex, proof of `lem:vertex-walks`(ii) (l. 10215–10249), on one sequence: from the families of the factors
— the transposed walks of `lem:transposed-walks`(ii), (iii) and of `lem:scalar-walk-expansion`(ii) with their walk
operators `W_j`, the family of `λ_A` and of `P` (both independent of the second entry), the terms of one cube with the
walks `(□, 0)` — the family of `vw_ii_grouped` is a family on `𝔔`, an expansion of
`𝔰_A = (i[K, λ_A], ψ_s, ½m̃)` at the good quadruples, the `1`-form of `𝔰_A` is `Δ'_π(𝐔, 𝐉)A`
(`vertex_identity`), and the `1`-form of each term depends on `(K, ψ, p)` through `𝐉` at configurations in `G^c`.
* `embC`, `psiC`, `vw_ii_perS`. -/

open scoped Matrix.Norms.L2Operator
open Complex

noncomputable section

open Classical

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SFBounds PairConcrete
open SmallFieldDecay CompressedInverse SmallFieldBlocks SequenceSymmetry BlockFormDirichlet

variable {N : ℕ} [NeZero N] {S : SeqDom} {ΩD : Set (Tor (ellT S.L S.mT))} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "F0" => Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "E3" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
local notation "DD" => S.ef ⁻¹' ΩD
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

/-- `T ↦ (0, T, 0)`. -/
def embC (T : F0 →L[ℂ] F0) : F0 →L[ℂ] E3 :=
  (0 : F0 →L[ℂ] Form2 N (SequenceAverages.N0 S)).prod (T.prod (0 : F0 →L[ℂ] Form1 N (SequenceAverages.N0 S)))

/-- `(K', ψ', p') ↦ ψ'`. -/
def psiC : E3 →L[ℂ] F0 := (ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _)

omit [NeZero N] in
lemma psiC_apply (s : E3) : psiC (S := S) (N := N) s = s.2.1 := rfl

omit [NeZero N] in
/-- A family read through the `0`-form is an expansion where it is one on the sources with only a `0`-form. -/
lemma expansion_comp_psi {I : Type*} (Y : I → Quad S N → F0 →L[ℂ] E3) (X : F0 →L[ℂ] E3) (Φ : Quad S N)
    (h : ∀ s : E3, s.1 = 0 → s.2.2 = 0 → HasSum (fun i => (Y i Φ).comp psiC s) (X s.2.1)) :
    IsWalkExpansion (fun i Φ => (Y i Φ).comp psiC) Φ (X.comp psiC) := fun s => h (0, s.2.1, 0) rfl rfl

omit [NeZero N] in
lemma embC_apply (T : F0 →L[ℂ] F0) (f : F0) :
    embC (S := S) (N := N) T f = ((0 : Form2 N (SequenceAverages.N0 S)), T f, (0 : F1)) := rfl


section Ops

variable {G : GaugeGroup N} (hG : G.LieInput) (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

/-- `A ↦ λ_A`. -/
def vwLo (Φ : Quad S N) : F1 →L[ℂ] F0 := LinearMap.toContinuousLinearMap (lamD hG DD Φ)
/-- `Σ_□𝓜_□`. -/
def vwMo (Φ : Quad S N) : F0 →L[ℂ] E3 := ∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}, LinearMap.toContinuousLinearMap (MopL hD q.1 Φ)
/-- `Σ_□𝒩'_□`. -/
def vwNo (Φ : Quad S N) : F0 →L[ℂ] E3 :=
  ∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}, LinearMap.toContinuousLinearMap (NpL hG hD q.1 Φ (-(Complex.I / 2)))
/-- `Σ_□𝒩_□`. -/
def vwNo' (Φ : Quad S N) : F0 →L[ℂ] E3 :=
  ∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}, LinearMap.toContinuousLinearMap (NopL hD q.1 Φ (-(Complex.I / 2)))
/-- `Σ_□ℒ^{0,λ}_□`. -/
def vwL0L (Φ : Quad S N) : F0 →L[ℂ] F0 := ∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}, LinearMap.toContinuousLinearMap (L0LL hD q.1 Φ)
/-- `Σ_□ℒ^{μ,λ}_□`. -/
def vwLmuL (μ : Fin 4) (Φ : Quad S N) : F0 →L[ℂ] F0 :=
  ∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}, LinearMap.toContinuousLinearMap (LmuLL hD q.1 Φ μ)
/-- `Σ_□ℒ^{0,A}_□`. -/
def vwL0A (Φ : Quad S N) : F1 →L[ℂ] F0 := ∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}, LinearMap.toContinuousLinearMap (L0AL hD q.1 Φ)
/-- `Σ_□ℒ^{μ,A}_□`. -/
def vwLmuA (μ : Fin 4) (Φ : Quad S N) : F1 →L[ℂ] F0 :=
  ∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}, LinearMap.toContinuousLinearMap (LmuAL hD q.1 Φ μ)
/-- `Σ_□𝒞_□`. -/
def vwCo : F0 →L[ℂ] E3 := ∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}, LinearMap.toContinuousLinearMap (CopL (N := N) hD q.1)
/-- `Σ_□𝒮_□`. -/
def vwSo : E3 →L[ℂ] F0 := ∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}, LinearMap.toContinuousLinearMap (SdivL (N := N) hD q.1)
/-- `f ↦ (0, G_af, 0)`. -/
def vwT2 (Φ : Quad S N) : F0 →L[ℂ] E3 := embC (LinearMap.toContinuousLinearMap (Gaop ΩD Φ.U))
/-- `f ↦ (0, a₀G'D^*_{1,μ}f, 0)`. -/
def vwT3 (μ : Fin 4) (Φ : Quad S N) : F0 →L[ℂ] E3 :=
  embC (LinearMap.toContinuousLinearMap (aC S • Gp' S.toDomSeq Φ.U (Wf S Φ.U) DD * DbwL S Φ.U μ))
/-- `s ↦ (0, G'Δ_1ψ', 0)`. -/
def vwT4 (Φ : Quad S N) : E3 →L[ℂ] E3 :=
  (embC ((LinearMap.toContinuousLinearMap (Gp' S.toDomSeq Φ.U (Wf S Φ.U) DD)).comp
    (LinearMap.toContinuousLinearMap (LapM Φ.U)))).comp psiC
/-- `P`. -/
def vwPo (Φ : Quad S N) : F0 →L[ℂ] F0 :=
  LinearMap.toContinuousLinearMap (PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD)
/-- **The operator of the family of (ii)**. -/
def vwKop (Φ : Quad S N) : F1 →L[ℂ] E3 :=
  vwgOp (vwLo (ΩD := ΩD) hG Φ) (vwMo hD Φ) (vwNo hG hD Φ) ((piL hG S).comp (vwL0L hD Φ))
    (fun μ => (piL hG S).comp (vwLmuL hD μ Φ)) ((piL hG S).comp (vwL0A hD Φ))
    (fun μ => (piL hG S).comp (vwLmuA hD μ Φ)) (vwT2 (ΩD := ΩD) Φ) (fun μ => vwT3 (ΩD := ΩD) μ Φ) (vwT4 (ΩD := ΩD) Φ) (vwPo (ΩD := ΩD) hG Φ) (vwCo (N := N) hD) (vwSo (N := N) hD)

end Ops

section OpsLemmas

variable {G : GaugeGroup N} (hG : G.LieInput) (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

omit [NeZero N] in
lemma vwMo_exp (Φ : Quad S N) :
    IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) Φ => LinearMap.toContinuousLinearMap (MopL hD q.1 Φ)) Φ (vwMo hD Φ) :=
  oneCube_expansion _ Φ

lemma vwNo_exp (Φ : Quad S N) :
    IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) Φ => LinearMap.toContinuousLinearMap (NpL hG hD q.1 Φ (-(I / 2)))) Φ
      (vwNo hG hD Φ) :=
  oneCube_expansion _ Φ

lemma vwX0_exp (Φ : Quad S N) :
    IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) Φ => (piL hG S).comp (LinearMap.toContinuousLinearMap (L0LL hD q.1 Φ))) Φ
      ((piL hG S).comp (vwL0L hD Φ)) :=
  (oneCube_expansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) Φ => LinearMap.toContinuousLinearMap (L0LL hD q.1 Φ)) Φ).comp_left (piL hG S)

lemma vwXm_exp (μ : Fin 4) (Φ : Quad S N) :
    IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) Φ => (piL hG S).comp (LinearMap.toContinuousLinearMap (LmuLL hD q.1 Φ μ))) Φ
      ((piL hG S).comp (vwLmuL hD μ Φ)) :=
  (oneCube_expansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) Φ => LinearMap.toContinuousLinearMap (LmuLL hD q.1 Φ μ)) Φ).comp_left
    (piL hG S)

lemma vwA0_exp (Φ : Quad S N) :
    IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) Φ => (piL hG S).comp (LinearMap.toContinuousLinearMap (L0AL hD q.1 Φ))) Φ
      ((piL hG S).comp (vwL0A hD Φ)) :=
  (oneCube_expansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) Φ => LinearMap.toContinuousLinearMap (L0AL hD q.1 Φ)) Φ).comp_left (piL hG S)

lemma vwAm_exp (μ : Fin 4) (Φ : Quad S N) :
    IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) Φ => (piL hG S).comp (LinearMap.toContinuousLinearMap (LmuAL hD q.1 Φ μ))) Φ
      ((piL hG S).comp (vwLmuA hD μ Φ)) :=
  (oneCube_expansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) Φ => LinearMap.toContinuousLinearMap (LmuAL hD q.1 Φ μ)) Φ).comp_left
    (piL hG S)

omit [NeZero N] in
lemma vwCo_exp (Φ : Quad S N) :
    IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) (_ : Quad S N) => LinearMap.toContinuousLinearMap (CopL (N := N) hD q.1)) Φ
      (vwCo (N := N) hD) :=
  oneCube_expansion _ Φ

omit [NeZero N] in
lemma vwSo_exp (Φ : Quad S N) :
    IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) (_ : Quad S N) => LinearMap.toContinuousLinearMap (SdivL (N := N) hD q.1)) Φ
      (vwSo (N := N) hD) :=
  oneCube_expansion _ Φ

/-- The `1`-form of `𝓜_□λ` depends on `(K, ψ, p)` through `𝐉` only. -/
lemma vw_MJ (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) (Φ Φ₂ : Quad S N) (h : VxRel G Φ Φ₂) (l : F0) :
    fSource Φ.U (LinearMap.toContinuousLinearMap (MopL hD q.1 Φ) l) =
      fSource Φ.U (LinearMap.toContinuousLinearMap (MopL hD q.1 Φ₂) l) := by
  rw [fSource_MopL, h.1, fSource_MopL, h.2.1]

/-- **The operator of (ii) at a good quadruple** is `A ↦ (i[K, λ_A], ψ_s, ½m̃)`, the `0`-form part for the forms on the
bonds of `Ω_D`. -/
lemma vwKop_apply (Φ : Quad S N) (hUc : ∀ μ x, Φ.U μ x ∈ G.complexified)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S Φ.U y x ∈ G.complexified)
    (hΔ : IsUnit (CompressedInverse.ckern (piD (S.ef ⁻¹' ΩD)) (DeltaS S.toDomSeq Φ.U (Wf S Φ.U)))) (hMD : UnitMD S hG (quadData DD Φ)) (hψ : ∀ x, Φ.ψ x ∈ G.lieC) (A : F1) :
    (vwKop hG hD Φ A).1 =
        (fun μ ν x => Complex.I • (Φ.K μ ν x * lamD hG DD Φ A x - lamD hG DD Φ A x * Φ.K μ ν x)) ∧
      (vwKop hG hD Φ A).2.2 = (1 / 2 : ℂ) • mTilde (aC S) Φ.U Φ.K Φ.ψ Φ.p Φ.J (lamD hG DD Φ A) ∧
      (piF1 hG DD A = A → (vwKop hG hD Φ A).2.1 = landauDivergencePsi hG (quadData DD Φ) Φ.K Φ.ψ Φ.p A) := by
  have hl : ∀ x, S.ef x ∉ ΩD → lamD hG DD Φ A x = 0 :=
    zero_off_of_piF0 hG (dirichletGaugeFunction_supported hG (quadData DD Φ) A)
  have hN : vwNo hG hD Φ (vwLo (ΩD := ΩD) hG Φ A) = vwNo' hD Φ (vwLo (ΩD := ΩD) hG Φ A) := by
    show (∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}, LinearMap.toContinuousLinearMap (NpL hG hD q.1 Φ (-(I / 2)))) (lamD hG DD Φ A) =
      (∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}, LinearMap.toContinuousLinearMap (NopL hD q.1 Φ (-(I / 2)))) (lamD hG DD Φ A)
    rw [sumNp hG hD Φ _ _ hl, sumN hD Φ _ _ hl]
    have hfix := brk_fixed hG DD Φ.ψ (lamD hG DD Φ A) (dirichletGaugeFunction_supported hG (quadData DD Φ) A) hψ
    show ((0 : Form2 N (SequenceAverages.N0 S)),
        piL hG S (fun x => (-(I / 2)) • brk (Φ.ψ x) (lamD hG DD Φ A x)), (0 : F1)) =
      ((0 : Form2 N (SequenceAverages.N0 S)), (fun x => (-(I / 2)) • brk (Φ.ψ x) (lamD hG DD Φ A x)), (0 : F1))
    congr 1
    congr 1
    rw [show (fun x => (-(I / 2)) • brk (Φ.ψ x) (lamD hG DD Φ A x)) =
      (-(I / 2)) • (fun x => brk (Φ.ψ x) (lamD hG DD Φ A x)) from rfl, map_smul]
    exact congrArg _ (piL_fixed hG hfix)
  unfold vwKop
  rw [vwgOp_eq_vwiiOp hG (vwLo (ΩD := ΩD) hG Φ) (vwMo hD Φ) (vwNo hG hD Φ) (vwNo' hD Φ) (vwL0L hD Φ)
    (fun μ => vwLmuL hD μ Φ) (vwL0A hD Φ) (fun μ => vwLmuA hD μ Φ) (vwT2 Φ) (fun μ => vwT3 μ Φ) (vwT4 Φ)
    (vwPo hG Φ) (vwCo (N := N) hD) (vwSo (N := N) hD) A hN]
  obtain ⟨h1, h2, h3⟩ := vwii_identity hG Φ hUc hWS hΔ hMD hψ (Λ := vwLo (ΩD := ΩD) hG Φ) (Mo := vwMo hD Φ) (No := vwNo' hD Φ)
    (L0L := vwL0L hD Φ) (LmuL := fun μ => vwLmuL hD μ Φ) (L0A := vwL0A hD Φ) (LmuA := fun μ => vwLmuA hD μ Φ)
    (T2 := vwT2 Φ) (T3 := fun μ => vwT3 μ Φ) (T4 := vwT4 Φ) (Po := vwPo hG Φ) (Co := vwCo (N := N) hD)
    (Sd := vwSo (N := N) hD) (fun _ => rfl) (sumM hD Φ) (sumN hD Φ _) (sumL0L hD Φ)
    (sumLmuL hD Φ) (sumL0A hD Φ) (sumLmuA hD Φ) (fun _ => rfl) (fun μ f => by
      show ((0 : Form2 N (SequenceAverages.N0 S)),
          (aC S • Gp' S.toDomSeq Φ.U (Wf S Φ.U) DD * DbwL S Φ.U μ) f, (0 : F1)) = _
      rw [mul_apply_eq_comp, LinearMap.smul_apply,
        show DbwL S Φ.U μ f = Dbw 1 Φ.U μ f from funext fun x => DbwL_apply S Φ.U μ f x]) (fun _ => rfl) (fun _ => rfl)
    (sumC hD) (sumSdiv hD) A
  exact ⟨h1, h2, fun hA => h3 (zero_off_of_piF1 hG hA)⟩

/-- `vwKop A` is recovered from its `0`-form, its `1`-form and `i[K, λ_A]`. -/
lemma vwKop_split (Φ : Quad S N) (hUc : ∀ μ x, Φ.U μ x ∈ G.complexified)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S Φ.U y x ∈ G.complexified)
    (hΔ : IsUnit (CompressedInverse.ckern (piD (S.ef ⁻¹' ΩD)) (DeltaS S.toDomSeq Φ.U (Wf S Φ.U)))) (hMD : UnitMD S hG (quadData DD Φ)) (hψ : ∀ x, Φ.ψ x ∈ G.lieC) (A : F1) :
    ((fun μ ν x => Complex.I • (Φ.K μ ν x * lamD hG DD Φ A x - lamD hG DD Φ A x * Φ.K μ ν x) :
        Form2 N (SequenceAverages.N0 S)), (psiC.comp (vwKop hG hD Φ) A : Form0 N (SequenceAverages.N0 S)),
      (1 / 2 : ℂ) • ((2 : ℂ) • ((ContinuousLinearMap.snd ℂ _ _).comp
        ((ContinuousLinearMap.snd ℂ _ _).comp (vwKop hG hD Φ)))) A) = vwKop hG hD Φ A := by
  have h := vwKop_apply hG hD Φ hUc hWS hΔ hMD hψ A
  refine Prod.ext h.1.symm (Prod.ext ?_ ?_)
  · rfl
  · show (1 / 2 : ℂ) • (2 : ℂ) • (vwKop hG hD Φ A).2.2 = (vwKop hG hD Φ A).2.2
    rw [smul_smul]
    norm_num

end OpsLemmas



/-- **The `0`-form part `ψ_A` of the source `𝔰_A`** of `lem:vertex-walks`(ii). -/
abbrev vwPsi {G : GaugeGroup N} (hG : G.LieInput)
    (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (Φ : Quad S N) : F1 →L[ℂ] F0 :=
  psiC.comp (vwKop hG hD Φ)

/-- **Twice the `1`-form part of the source `𝔰_A`** of `lem:vertex-walks`(ii). -/
abbrev vwMt {G : GaugeGroup N} (hG : G.LieInput)
    (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (Φ : Quad S N) : F1 →L[ℂ] F1 :=
  (2 : ℂ) • ((ContinuousLinearMap.snd ℂ _ _).comp ((ContinuousLinearMap.snd ℂ _ _).comp (vwKop hG hD Φ)))

/-- **The terms of the family of `lem:vertex-walks`(ii)**: the grouped family (`vwgK`) with the terms of one cube
(`𝓜_□`, `N_□`, `X_□`, `A_□`, `𝒞_□`, `𝒮_□`) and the transposed walks `W`. -/
abbrev vwiiK {G : GaugeGroup N} (hG : G.LieInput)
    (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ} {IΛ IT IP : Type}
    {ωΛ : IΛ → RWalk hD RW} {ωQ : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW}
    {ωT : IT → RWalk hD RW} {ωP : IP → RWalk hD RW} (KΛ : IΛ → Quad S N → F1 →L[ℂ] F0)
    (W : IT → Config N (SequenceAverages.N0 S) → Module.End ℂ F0) (KP : IP → Quad S N → F0 →L[ℂ] F0) :=
  vwgK (ωΛ := ωΛ) (ωQ := ωQ) (ωT := ωT) (ωP := ωP) KΛ
    (fun q Φ => LinearMap.toContinuousLinearMap (MopL hD q.1 Φ))
    (fun q Φ => LinearMap.toContinuousLinearMap (NpL hG hD q.1 Φ (-(I / 2))))
    (fun q Φ => (piL hG S).comp (LinearMap.toContinuousLinearMap (L0LL hD q.1 Φ)))
    (fun μ q Φ => (piL hG S).comp (LinearMap.toContinuousLinearMap (LmuLL hD q.1 Φ μ)))
    (fun q Φ => (piL hG S).comp (LinearMap.toContinuousLinearMap (L0AL hD q.1 Φ)))
    (fun μ q Φ => (piL hG S).comp (LinearMap.toContinuousLinearMap (LmuAL hD q.1 Φ μ)))
    (fun q _ => LinearMap.toContinuousLinearMap (CopL hD q.1))
    (fun q _ => LinearMap.toContinuousLinearMap (SdivL hD q.1))
    (fun j Φ => embC (LinearMap.toContinuousLinearMap (aC S ^ 2 • W j Φ.U)))
    (fun μ j Φ => embC (LinearMap.toContinuousLinearMap (aC S • W j Φ.U * DbwL S Φ.U μ)))
    (fun j Φ => (embC ((LinearMap.toContinuousLinearMap (W j Φ.U)).comp
      (LinearMap.toContinuousLinearMap (LapM Φ.U)))).comp psiC) KP

/-- **`lem:vertex-walks`(ii) on one sequence.** -/
theorem vw_ii_perS {G : GaugeGroup N} (hG : G.LieInput)
    (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ} (β : ℝ)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {δ : ℝ} (hδ : 0 < δ)
    (hr : ∀ k : ℕ, k ≤ 4 → (S.toContSeq).r1 (1 / 4) (δ / 2 ^ k) ≤ RM ∧ 8 * Real.log S.L ≤ δ / 2 ^ k * RM)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {good : Quad S N → Prop}
    (hP : ∀ Φ, good Φ → Admissible hD RW 𝔔 Set.univ Φ)
    (hgood : ∀ Φ, good Φ → (∀ μ x, Φ.U μ x ∈ G.complexified) ∧
      (∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S Φ.U y x ∈ G.complexified) ∧
      IsUnit (CompressedInverse.ckern (piD (S.ef ⁻¹' ΩD)) (DeltaS S.toDomSeq Φ.U (Wf S Φ.U))) ∧ UnitMD S hG (quadData DD Φ) ∧ (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧
      ∀ x, Φ.ψ x ∈ G.lieC)
    {Bx By : ℝ}
    {IΛ : Type} {ωΛ : IΛ → RWalk hD RW} {bΛ : IΛ → ℝ} {KΛ : IΛ → Quad S N → F1 →L[ℂ] F0}
    (hΛ : IsWalkFamily G (fieldKind1 β) (fieldLapKind β) 𝔔 Bx 1 δ ωΛ bΛ KΛ)
    (hΛU : ∀ ι Φ Φ₂, Φ.U = Φ₂.U → KΛ ι Φ = KΛ ι Φ₂)
    (eΛ : ∀ Φ, good Φ → IsWalkExpansion KΛ Φ (LinearMap.toContinuousLinearMap (lamD hG DD Φ)))
    {ωQ : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW}
    {bM bN bX0 bA0 bC bS : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → ℝ}
    {bXm bAm : Fin 4 → {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → ℝ}
    (hMf : IsWalkFamily G (fieldKind β) (divKind β) 𝔔 By (-2) δ ωQ bM
      (fun q Φ => LinearMap.toContinuousLinearMap (MopL hD q.1 Φ)))
    (hNf : IsWalkFamily G (fieldKind β) (divKind β) 𝔔 By (-2) δ ωQ bN
      (fun q Φ => LinearMap.toContinuousLinearMap (NpL hG hD q.1 Φ (-(I / 2)))))
    (hX0 : IsWalkFamily G (fieldLapKind β) sourceKind 𝔔 By (-3) δ ωQ bX0
      (fun q Φ => (piL hG S).comp (LinearMap.toContinuousLinearMap (L0LL hD q.1 Φ))))
    (hXm : ∀ μ, IsWalkFamily G (fieldLapKind β) sourceKind 𝔔 By (-2) δ ωQ (bXm μ)
      (fun q Φ => (piL hG S).comp (LinearMap.toContinuousLinearMap (LmuLL hD q.1 Φ μ))))
    (hA0 : IsWalkFamily G (fieldKind1 β) sourceKind 𝔔 By (-2) δ ωQ bA0
      (fun q Φ => (piL hG S).comp (LinearMap.toContinuousLinearMap (L0AL hD q.1 Φ))))
    (hAm : ∀ μ, IsWalkFamily G (fieldKind1 β) sourceKind 𝔔 By (-1) δ ωQ (bAm μ)
      (fun q Φ => (piL hG S).comp (LinearMap.toContinuousLinearMap (LmuAL hD q.1 Φ μ))))
    (hC : IsWalkFamily G (fieldKind β) (divKind β) 𝔔 Bx 0 δ ωQ bC
      (fun q _ => LinearMap.toContinuousLinearMap (CopL hD q.1)))
    (hS : IsWalkFamily G (divKind β) sourceKind 𝔔 Bx 1 δ ωQ bS
      (fun q _ => LinearMap.toContinuousLinearMap (SdivL hD q.1)))
    {IT : Type} {ωT : IT → RWalk hD RW} (W : IT → Config N (SequenceAverages.N0 S) → Module.End ℂ F0)
    {b2 b4 : IT → ℝ} {b3 : Fin 4 → IT → ℝ}
    (hT2 : IsWalkFamily G sourceKind (divKind β) 𝔔 Bx 1 δ ωT b2
      (fun j Φ => embC (LinearMap.toContinuousLinearMap (aC S ^ 2 • W j Φ.U))))
    (hT3 : ∀ μ, IsWalkFamily G sourceKind (divKind β) 𝔔 Bx 0 δ ωT (b3 μ)
      (fun j Φ => embC (LinearMap.toContinuousLinearMap (aC S • W j Φ.U * DbwL S Φ.U μ))))
    (hT4 : IsWalkFamily G (divKind β) (divKind β) 𝔔 Bx 0 δ ωT b4
      (fun j Φ => (embC ((LinearMap.toContinuousLinearMap (W j Φ.U)).comp
        (LinearMap.toContinuousLinearMap (LapM Φ.U)))).comp psiC))
    (eT2 : ∀ Φ, good Φ → IsWalkExpansion (fun j Φ => embC (LinearMap.toContinuousLinearMap (aC S ^ 2 • W j Φ.U))) Φ
      (embC (LinearMap.toContinuousLinearMap (Gaop ΩD Φ.U))))
    (eT3 : ∀ μ Φ, good Φ → IsWalkExpansion
      (fun j Φ => embC (LinearMap.toContinuousLinearMap (aC S • W j Φ.U * DbwL S Φ.U μ))) Φ
      (embC (LinearMap.toContinuousLinearMap (aC S • Gp' S.toDomSeq Φ.U (Wf S Φ.U) DD * DbwL S Φ.U μ))))
    (eT4 : ∀ Φ, good Φ → ∀ s : E3, s.1 = 0 → s.2.2 = 0 →
      HasSum (fun j => (embC ((LinearMap.toContinuousLinearMap (W j Φ.U)).comp
        (LinearMap.toContinuousLinearMap (LapM Φ.U)))).comp psiC s)
        (embC ((LinearMap.toContinuousLinearMap (Gp' S.toDomSeq Φ.U (Wf S Φ.U) DD)).comp
          (LinearMap.toContinuousLinearMap (LapM Φ.U))) s.2.1))
    {IP : Type} {ωP : IP → RWalk hD RW} {bP : IP → ℝ} {KP : IP → Quad S N → F0 →L[ℂ] F0}
    (hPf : IsWalkFamily G sourceKind (fieldKind β) 𝔔 Bx (-1) δ ωP bP KP)
    (hPU : ∀ ι Φ Φ₂, Φ.U = Φ₂.U → KP ι Φ = KP ι Φ₂)
    (eP : ∀ Φ, good Φ → IsWalkExpansion KP Φ
      (LinearMap.toContinuousLinearMap (PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD))) :
    ∃ b : vwgI ωΛ ωQ ωT ωP → ℝ,
      let sA := fun (Φ : Quad S N) (A : F1) =>
        ((fun μ ν x => Complex.I • (Φ.K μ ν x * lamD hG DD Φ A x - lamD hG DD Φ A x * Φ.K μ ν x) :
            Form2 N (SequenceAverages.N0 S)),
          (vwPsi hG hD Φ A : Form0 N (SequenceAverages.N0 S)), (1 / 2 : ℂ) • vwMt hG hD Φ A)
      IsWalkFamily G (fieldKind1 β) (divKind β) 𝔔 (vwgC S RW δ Bx By) (-1) (δ / 32) (vwgW ωΛ ωQ ωT ωP) b
        (vwiiK hG hD (ωΛ := ωΛ) (ωQ := ωQ) (ωT := ωT) (ωP := ωP) KΛ W KP) ∧
      (∀ Φ, good Φ → ∀ A, HasSum (fun ι => (vwiiK hG hD (ωΛ := ωΛ) (ωQ := ωQ) (ωT := ωT) (ωP := ωP) KΛ W KP) ι Φ A) (sA Φ A)) ∧
      (∀ Φ, good Φ → ∀ A, piF1 hG DD A = A → fSource Φ.U (sA Φ A) = deltaPiD hG DD Φ A) ∧
      ∀ ι (Φ Φ' : Quad S N), Φ.U = Φ'.U → Φ.J = Φ'.J → (∀ μ x, Φ.U μ x ∈ G.complexified) →
        (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) → (∀ μ ν x, Φ'.K ν μ x = -Φ'.K μ ν x) →
        ∀ A, fSource Φ.U ((vwiiK hG hD (ωΛ := ωΛ) (ωQ := ωQ) (ωT := ωT) (ωP := ωP) KΛ W KP) ι Φ A) = fSource Φ.U ((vwiiK hG hD (ωΛ := ωΛ) (ωQ := ωQ) (ωT := ωT) (ωP := ωP) KΛ W KP) ι Φ' A) := by
  have eT4' : ∀ Φ, good Φ → IsWalkExpansion (fun j Φ => (embC ((LinearMap.toContinuousLinearMap (W j Φ.U)).comp
      (LinearMap.toContinuousLinearMap (LapM Φ.U)))).comp psiC) Φ (vwT4 Φ) :=
    fun Φ hΦ => expansion_comp_psi (fun j Φ => embC ((LinearMap.toContinuousLinearMap (W j Φ.U)).comp
      (LinearMap.toContinuousLinearMap (LapM Φ.U)))) _ Φ (eT4 Φ hΦ)
  have eT2' : ∀ Φ, good Φ → IsWalkExpansion
      (fun j Φ => embC (LinearMap.toContinuousLinearMap (aC S ^ 2 • W j Φ.U))) Φ (vwT2 Φ) := eT2
  have eT3' : ∀ μ Φ, good Φ → IsWalkExpansion
      (fun j Φ => embC (LinearMap.toContinuousLinearMap (aC S • W j Φ.U * DbwL S Φ.U μ))) Φ (vwT3 μ Φ) := eT3
  have eP' : ∀ Φ, good Φ → IsWalkExpansion KP Φ (vwPo hG Φ) := eP
  have eΛ' : ∀ Φ, good Φ → IsWalkExpansion KΛ Φ (vwLo (ΩD := ΩD) hG Φ) := eΛ
  have hthL := thL_eq hG W (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) => hhL hD q.1)
    (K2 := fun j Φ => embC (LinearMap.toContinuousLinearMap (aC S ^ 2 • W j Φ.U)))
    (K3 := fun μ j Φ => embC (LinearMap.toContinuousLinearMap (aC S • W j Φ.U * DbwL S Φ.U μ)))
    (K4 := fun j Φ => (embC ((LinearMap.toContinuousLinearMap (W j Φ.U)).comp
      (LinearMap.toContinuousLinearMap (LapM Φ.U)))).comp psiC)
    (KX0 := fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) Φ => (piL hG S).comp (LinearMap.toContinuousLinearMap (L0LL hD q.1 Φ)))
    (KXm := fun μ (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) Φ => (piL hG S).comp (LinearMap.toContinuousLinearMap (LmuLL hD q.1 Φ μ)))
    (KN := fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) Φ => LinearMap.toContinuousLinearMap (NpL hG hD q.1 Φ (-(I / 2))))
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun q Φ l => NpL_apply hG hD q.1 Φ _ l)
  have hthA := thA_eq hG W (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) => hhA hD q.1)
    (K2 := fun j Φ => embC (LinearMap.toContinuousLinearMap (aC S ^ 2 • W j Φ.U)))
    (K3 := fun μ j Φ => embC (LinearMap.toContinuousLinearMap (aC S • W j Φ.U * DbwL S Φ.U μ)))
    (KA0 := fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) Φ => (piL hG S).comp (LinearMap.toContinuousLinearMap (L0AL hD q.1 Φ)))
    (KAm := fun μ (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) Φ => (piL hG S).comp (LinearMap.toContinuousLinearMap (LmuAL hD q.1 Φ μ)))
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
  -- the grouped family
  obtain ⟨b, hfam, hexp, hJ⟩ := vw_ii_grouped (Rel := VxRel G) (Λo := fun Φ => vwLo (ΩD := ΩD) hG Φ)
    (Mo := fun Φ => vwMo hD Φ) (No := fun Φ => vwNo hG hD Φ) (X0o := fun Φ => (piL hG S).comp (vwL0L hD Φ))
    (Xmo := fun μ Φ => (piL hG S).comp (vwLmuL hD μ Φ)) (A0o := fun Φ => (piL hG S).comp (vwL0A hD Φ))
    (Amo := fun μ Φ => (piL hG S).comp (vwLmuA hD μ Φ)) (T2o := fun Φ => vwT2 Φ) (T3o := fun μ Φ => vwT3 μ Φ)
    (T4o := fun Φ => vwT4 Φ) (Po := fun Φ => vwPo hG Φ) (Co := fun _ => vwCo (N := N) hD)
    (So := fun _ => vwSo (N := N) hD) β hsep hδ hr hP (fun _ _ h => h.1)
    hΛ hMf hNf hX0 hXm hA0 hAm hC hS hT2 hT3 hT4 hPf (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ _ => ⟨rfl, rfl⟩)
    (fun _ _ _ => ⟨rfl, rfl⟩) eΛ' (fun Φ _ => vwMo_exp hD Φ) (fun Φ _ => vwNo_exp hG hD Φ)
    (fun Φ _ => vwX0_exp hG hD Φ) (fun μ Φ _ => vwXm_exp hG hD μ Φ) (fun Φ _ => vwA0_exp hG hD Φ)
    (fun μ Φ _ => vwAm_exp hG hD μ Φ) eT2' eT3' eT4' eP' (fun Φ _ => vwCo_exp hD Φ) (fun Φ _ => vwSo_exp hD Φ)
    hΛU hPU (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (vw_MJ (G := G) hD) hthL hthA
  refine ⟨b, ?_, fun Φ hΦ A => ?_, fun Φ hΦ A hA => ?_, ?_⟩
  · with_reducible exact hfam
  · obtain ⟨hUc, hWS, hΔ, hMD, _, hψ⟩ := hgood Φ hΦ
    have h := hexp Φ hΦ A
    beta_reduce
    rw [vwKop_split hG hD Φ hUc hWS hΔ hMD hψ A]
    unfold vwKop
    with_reducible exact h
  · obtain ⟨hUc, hWS, hΔ, hMD, hK, hψ⟩ := hgood Φ hΦ
    beta_reduce
    have h := vwKop_apply hG hD Φ hUc hWS hΔ hMD hψ A
    have e : vwKop hG hD Φ A =
        ((fun μ ν x => Complex.I • (Φ.K μ ν x * lamD hG DD Φ A x - lamD hG DD Φ A x * Φ.K μ ν x)),
          landauDivergencePsi hG (quadData DD Φ) Φ.K Φ.ψ Φ.p A,
          (1 / 2 : ℂ) • mTilde (aC S) Φ.U Φ.K Φ.ψ Φ.p Φ.J (lamD hG DD Φ A)) :=
      Prod.ext h.1 (Prod.ext (h.2.2 hA) h.2.1)
    rw [vwKop_split hG hD Φ hUc hWS hΔ hMD hψ A, e]
    exact vertex_identity hG Φ hUc hWS hΔ hMD hK hψ A
  · intro ι Φ Φ₃ hU hJe hc hK hK₃ A
    have hRel : VxRel G Φ Φ₃ := ⟨hU, hJe, hK, hK₃, hc⟩
    with_reducible exact hJ ι Φ Φ₃ hRel A

end WalkFamilies
end CoreLean

end
