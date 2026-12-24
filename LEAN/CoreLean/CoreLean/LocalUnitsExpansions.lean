module

public import CoreLean.LocalUnitsIIIFamily

@[expose] public section

/-! # `lem:local-units`(ii): the expansions, and the constants of the families

BALABAN_CORE.tex, proof of `lem:local-units`: "At an admissible pair on `T^{(0)}` the sums over `□` of the terms of (ii)
are the operators named there, because `Σ_□h_□² = 1`." In the Dirichlet problem `Σ_□h_□² = 1` holds on `Ω_D`
(`hWDir_sum_D`), so the sums are the operators on the inputs supported in `Ω_D`.

* `IsWalkFamily.mono_B`: a family with the constant `B` is one with every `B' ≥ B` (the constant enters (W3) only);
* `sum_hmul_h2`, `sum_HL_h2`, `sum_mulW_hbar2`: `Σ_□h_□²f = f` for `0`-forms, `1`-forms, and data supported in `Ω_D`;
* `expansionOn_of_sum`, and the six expansions of (ii). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity
  ConcretePairing BlockFormDirichlet.LayerBump
open Classical

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- **A family with the constant `B` is one with every larger constant** (the constant enters (W3) only). -/
lemma IsWalkFamily.mono_B {RW : ℕ} {G : GaugeGroup N} {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] {κ₁ : ObjKind (S := S) E₁} {κ₂ : ObjKind (S := S) E₂}
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {B B' : ℝ} {p : ℤ} {δ : ℝ} {I : Type*}
    {ω : I → RWalk hD RW} {b : I → ℝ} {K : I → Quad S N → E₁ →L[ℂ] E₂}
    (h : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) (hB : B ≤ B') : IsWalkFamily G κ₁ κ₂ 𝔔 B' p δ ω b K :=
  { h with majorant := fun q r s hs => (h.majorant q r s hs).trans hB }

omit [NeZero N] in
/-- **`Σ_□h_□²f = f` for a `0`-form supported in `Ω_D`.** -/
lemma sum_hmul_h2 (f : Site (SequenceAverages.N0 S) → Mat) (hf : ∀ x, S.ef x ∉ ΩD → f x = 0) :
    ∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q},
      hmulL (fun x => hWDir S hM hR hD q.1 x ^ 2) f = f := by
  funext x
  rw [Finset.sum_apply]
  simp only [hmulL, LinearMap.coe_mk, AddHom.coe_mk, hmul]
  by_cases hx : S.ef x ∈ ΩD
  · rw [← Finset.sum_smul, ← Complex.ofReal_sum, hWDir_sum_D hD hx, Complex.ofReal_one, one_smul]
  · rw [hf x hx]; simp

omit [NeZero N] in
/-- **`Σ_□h_□²A = A` for a `1`-form supported in `Ω_D`.** -/
lemma sum_HL_h2 (A : Form1 N (SequenceAverages.N0 S)) (hA : ∀ μ x, S.ef x ∉ ΩD → A μ x = 0) :
    ∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q},
      HL (fun x => hWDir S hM hR hD q.1 x ^ 2) A = A := by
  funext μ
  rw [Finset.sum_apply]
  simp only [HL_apply]
  exact sum_hmul_h2 hD (A μ) (hA μ)

omit [NeZero N] in
/-- **`Σ_□h̄_□²ν = ν` for data supported in `Ω_D`** (`h̄_□(c) = h_□(c₋)`). -/
lemma sum_mulW_hbar2 (ν : SequenceIndex.LBond S → Mat) (hν : ∀ c, S.ef (initialFine S c) ∉ ΩD → ν c = 0) :
    ∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q},
      mulW (fun c : SequenceIndex.LBond S => (((hWDir S hM hR hD q.1 (initialFine S c)) ^ 2 : ℝ) : ℂ)) ν = ν := by
  funext c
  rw [Finset.sum_apply]
  simp only [mulW, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hc : S.ef (initialFine S c) ∈ ΩD
  · rw [← Finset.sum_smul, ← Complex.ofReal_sum, hWDir_sum_D hD hc, Complex.ofReal_one, one_smul]
  · rw [hν c hc]; simp

omit [NeZero N] in
/-- An expansion on the inputs supported in `X` from the identity of the finite sum. -/
lemma expansionOn_of_sum {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] (κ : ObjKind (N := N) (S := S) E₁) (X : Set (Site (SequenceAverages.N0 S))) {I : Type*}
    [Fintype I] (K : I → Quad S N → E₁ →L[ℂ] E₂) (Φ : Quad S N) (Kop : E₁ →L[ℂ] E₂)
    (h : ∀ f, κ.rest X f = f → ∑ ι, K ι Φ f = Kop f) : IsWalkExpansionOn κ X K Φ Kop := fun f hf => by
  rw [← h f hf]
  exact hasSum_fintype _

omit [NeZero N] in
lemma rest0_zero {β : ℝ} {f : Site (SequenceAverages.N0 S) → Mat}
    (hf : (fieldKind (N := N) (S := S) β).rest (S.ef ⁻¹' ΩD) f = f) (x : Site (SequenceAverages.N0 S))
    (hx : S.ef x ∉ ΩD) : f x = 0 := by
  have h := congrFun hf x
  simp only [fieldKind, Set.mem_preimage, hx, ite_false] at h
  exact h.symm

omit [NeZero N] in
lemma rest1_zero {β : ℝ} {A : Form1 N (SequenceAverages.N0 S)}
    (hA : (fieldKind1 (N := N) (S := S) β).rest (S.ef ⁻¹' ΩD) A = A) (μ : Fin 4) (x : Site (SequenceAverages.N0 S))
    (hx : S.ef x ∉ ΩD) : A μ x = 0 := by
  have h := congrFun (congrFun hA μ) x
  simp only [fieldKind1, Set.mem_preimage, hx, ite_false] at h
  exact h.symm

omit [NeZero N] in
lemma restP_zero {f : Site (SequenceAverages.N0 S) → Mat}
    (hf : (pointDataKind (N := N) (S := S)).rest (S.ef ⁻¹' ΩD) f = f) (x : Site (SequenceAverages.N0 S))
    (hx : S.ef x ∉ ΩD) : f x = 0 := by
  have h := congrFun hf x
  simp only [pointDataKind, Set.mem_preimage, hx, ite_false] at h
  exact h.symm

omit [NeZero N] in
lemma restD_zero {ν : SequenceIndex.LBond S → Mat}
    (hν : (dataKind (N := N) S).rest (S.ef ⁻¹' ΩD) ν = ν) (c : SequenceIndex.LBond S)
    (hc : S.ef (initialFine S c) ∉ ΩD) : ν c = 0 := by
  have h := congrFun hν c
  simp only [dataKind, Set.mem_preimage, hc, ite_false] at h
  exact h.symm

/-- **The six expansions of (ii)**: on the inputs supported in `Ω_D`, the sums over `□` of the local factors are
`D_𝐔`, `D^*_𝐔`, `Q'`, `Q`, `Q'^*`, `Q^*`. -/
theorem local_factor_expansions (β : ℝ) (Φ : Quad S N) :
    let D := {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}
    let h2 := fun (q : Cube S hM hR) (x : Site (SequenceAverages.N0 S)) => hWDir S hM hR hD q x ^ 2
    let hbar2 := fun (q : Cube S hM hR) (c : SequenceIndex.LBond S) =>
      (((hWDir S hM hR hD q (initialFine S c)) ^ 2 : ℝ) : ℂ)
    let a := PairConcrete.aC S
    let inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop := fun _ => True
    let lg : (Matrix (Fin N) (Fin N) ℂ)ˣ → Mat := fun W => LogM (W : Mat)
    IsWalkExpansionOn (fieldKind β) (S.ef ⁻¹' ΩD)
        (fun (q : D) Φ => LinearMap.toContinuousLinearMap (D0L a Φ.U ∘ₗ hmulL (h2 q.1))) Φ
        (LinearMap.toContinuousLinearMap (D0L a Φ.U)) ∧
    IsWalkExpansionOn (fieldKind1 β) (S.ef ⁻¹' ΩD)
        (fun (q : D) Φ => LinearMap.toContinuousLinearMap (Ds1L a Φ.U ∘ₗ HL (h2 q.1))) Φ
        (LinearMap.toContinuousLinearMap (Ds1L a Φ.U)) ∧
    IsWalkExpansionOn (fieldKind β) (S.ef ⁻¹' ΩD)
        (fun (q : D) Φ => LinearMap.toContinuousLinearMap (Qd S Φ.U * hmulL (h2 q.1))) Φ
        (LinearMap.toContinuousLinearMap (Qd S Φ.U)) ∧
    IsWalkExpansionOn (fieldKind1 β) (S.ef ⁻¹' ΩD)
        (fun (q : D) Φ => LinearMap.toContinuousLinearMap (Qseq S inN lg Φ.U ∘ₗ HL (h2 q.1))) Φ
        (LinearMap.toContinuousLinearMap (Qseq S inN lg Φ.U)) ∧
    IsWalkExpansionOn pointDataKind (S.ef ⁻¹' ΩD)
        (fun (q : D) Φ => LinearMap.toContinuousLinearMap (Qsd S Φ.U * hmulL (h2 q.1))) Φ
        (LinearMap.toContinuousLinearMap (Qsd S Φ.U)) ∧
    IsWalkExpansionOn (dataKind S) (S.ef ⁻¹' ΩD)
        (fun (q : D) Φ => LinearMap.toContinuousLinearMap (QseqStar S inN lg Φ.U ∘ₗ mulW (hbar2 q.1))) Φ
        (LinearMap.toContinuousLinearMap (QseqStar S inN lg Φ.U)) := by
  intro D h2 hbar2 a inN lg
  refine ⟨expansionOn_of_sum _ _ _ _ _ fun f hf => ?_, expansionOn_of_sum _ _ _ _ _ fun f hf => ?_,
    expansionOn_of_sum _ _ _ _ _ fun f hf => ?_, expansionOn_of_sum _ _ _ _ _ fun f hf => ?_,
    expansionOn_of_sum _ _ _ _ _ fun f hf => ?_, expansionOn_of_sum _ _ _ _ _ fun f hf => ?_⟩
  · simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply]
    rw [← map_sum, sum_hmul_h2 hD f (rest0_zero hf)]
  · simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply]
    rw [← map_sum, sum_HL_h2 hD f (rest1_zero hf)]
  · simp only [LinearMap.coe_toContinuousLinearMap', Module.End.mul_apply]
    rw [← map_sum, sum_hmul_h2 hD f (rest0_zero hf)]
  · simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply]
    rw [← map_sum, sum_HL_h2 hD f (rest1_zero hf)]
  · simp only [LinearMap.coe_toContinuousLinearMap', Module.End.mul_apply]
    rw [← map_sum, sum_hmul_h2 hD f (restP_zero hf)]
  · simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply]
    rw [← map_sum, sum_mulW_hbar2 hD f (restD_zero hf)]

end WalkFamilies
end CoreLean

end
