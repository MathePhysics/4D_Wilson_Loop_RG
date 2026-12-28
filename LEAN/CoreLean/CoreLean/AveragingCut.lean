module

public import CoreLean.BlockInverseInst
public import CoreLean.LocalUnitsProof
public import CoreLean.RetainedNestedDirichlet

@[expose] public section

/-! **The factors `Qh²_□` and `Q^*h̄²_□` on a Dirichlet domain.** The sum `Σ_□h²_□` over the cubes of `Ω_D` equals one at
the sites of `Ω_D`, and nothing is known about its values outside. So the one-cube families `(Qh²_□)_□` and
`(Q^*h̄²_□)_□` are expansions of `Q∘σ` and of `Q^*∘σ̄`, with the multiplications `σ`, `σ̄` by the sums (`sigF1`, `sigDat`).
In a product `Q P Q^*` with an operator `P = π_DPπ_D` of the Dirichlet problem the multiplications disappear:
`σP = P`, and `PQ^*σ̄ = PQ^*`, since `π_DQ^*` reads its data at the bonds with both ends in `Ω_D`
(`retained_nested_adjoint_average_cut`).
* `sigF1`, `sigDat`, `sigF1_of_mem`, `sigDat_of_mem`, `exp_sigF1`, `exp_sigDat`, `sigF1_absorb`, `sigDat_absorb`,
  `cinv_piF1_supp`, `cinv_sub_piF1_supp`, `qsig_comp`, `comp_qsig_comp`, `qgq_sig`.
* On functions: `sigD0`, `exp_sigD0`, `sigD0_absorb`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

open Classical

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators ConcretePairing
  CompressedInverse

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "Dat" => (LBond S → Matrix (Fin N) (Fin N) ℂ)
local notation "DD" => S.ef ⁻¹' ΩD
local notation "lgM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)

omit [NeZero N] in
/-- An expansion of an operator is an expansion of an equal operator. -/
lemma IsWalkExpansion.of_eq {S : SeqDom} {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] {I : Type*} {K : I → Quad S N → E₁ →L[ℂ] E₂} {Φ : Quad S N}
    {A B : E₁ →L[ℂ] E₂} (h : IsWalkExpansion K Φ A) (e : A = B) : IsWalkExpansion K Φ B := e ▸ h

/-- **`h̄²_□`** on the layer bonds. -/
abbrev hbar2 (hD : GridDirichlet S hM hR ΩD) (q : Cube S hM hR) (c : LBond S) : ℂ :=
  (((hWDir S hM hR hD q (BlockFormDirichlet.LayerBump.initialFine S c)) ^ 2 : ℝ) : ℂ)

variable (N) in
/-- **`σ = Σ_□h²_□`** on `1`-forms. -/
def sigF1 (hD : GridDirichlet S hM hR ΩD) : F1 →L[ℂ] F1 :=
  ∑ q : DCube hD, LinearMap.toContinuousLinearMap (HL (N := N) (fun x => hWDir S hM hR hD q.1 x ^ 2))

variable (N) in
/-- **`σ̄ = Σ_□h̄²_□`** on the layer data. -/
def sigDat (hD : GridDirichlet S hM hR ΩD) : Dat →L[ℂ] Dat :=
  ∑ q : DCube hD, LinearMap.toContinuousLinearMap (mulW (N := N) (hbar2 hD q.1))

omit [NeZero N] in
lemma sigF1_of_mem (hD : GridDirichlet S hM hR ΩD) (A : F1) (μ : Fin 4) {x : Site (SequenceAverages.N0 S)}
    (hx : S.ef x ∈ ΩD) : sigF1 N hD A μ x = A μ x := by
  rw [sigF1, _root_.sum_apply, Finset.sum_apply, Finset.sum_apply]
  show ∑ q : DCube hD, ((hWDir S hM hR hD q.1 x ^ 2 : ℝ) : ℂ) • A μ x = A μ x
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, hWDir_sum_D hD hx, Complex.ofReal_one, one_smul]

omit [NeZero N] in
lemma sigDat_of_mem (hD : GridDirichlet S hM hR ΩD) (ν : Dat) {c : LBond S} (hc : c.1.2.1 ∈ ΩD) :
    sigDat N hD ν c = ν c := by
  rw [sigDat, _root_.sum_apply, Finset.sum_apply]
  show ∑ q : DCube hD, hbar2 hD q.1 c • ν c = ν c
  rw [← Finset.sum_smul]
  have h : ∑ q : DCube hD, hbar2 hD q.1 c = 1 := by
    have h1 := hWDir_sum_D hD (x := BlockFormDirichlet.LayerBump.initialFine S c)
      (by rw [BlockFormDirichlet.LayerBump.ef_initialFine]; exact hc)
    unfold hbar2
    rw [← Complex.ofReal_sum, h1, Complex.ofReal_one]
  rw [h, one_smul]

omit [NeZero N] in
/-- **The family `(Xh²_□)_□` is an expansion of `X∘σ`.** -/
lemma exp_sigF1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (hD : GridDirichlet S hM hR ΩD)
    (X : Quad S N → F1 →ₗ[ℂ] E) (Φ : Quad S N) :
    IsWalkExpansion (fun (q : DCube hD) Φ => LinearMap.toContinuousLinearMap
      (X Φ ∘ₗ HL (fun x => hWDir S hM hR hD q.1 x ^ 2))) Φ
      ((LinearMap.toContinuousLinearMap (X Φ)).comp (sigF1 N hD)) := fun f => by
  rw [ContinuousLinearMap.comp_apply, sigF1, _root_.sum_apply, map_sum]
  exact hasSum_fintype _

omit [NeZero N] in
/-- **The family `(Xh̄²_□)_□` is an expansion of `X∘σ̄`.** -/
lemma exp_sigDat {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (hD : GridDirichlet S hM hR ΩD)
    (X : Quad S N → Dat →ₗ[ℂ] E) (Φ : Quad S N) :
    IsWalkExpansion (fun (q : DCube hD) Φ => LinearMap.toContinuousLinearMap (X Φ ∘ₗ mulW (hbar2 hD q.1))) Φ
      ((LinearMap.toContinuousLinearMap (X Φ)).comp (sigDat N hD)) := fun f => by
  rw [ContinuousLinearMap.comp_apply, sigDat, _root_.sum_apply, map_sum]
  exact hasSum_fintype _

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **`σA = A`** for a form of the Dirichlet problem. -/
lemma sigF1_absorb (hD : GridDirichlet S hM hR ΩD) {A : F1} (hA : piF1 hG DD A = A) : sigF1 N hD A = A := by
  funext μ x
  by_cases hx : x ∈ bondsOf DD μ
  · exact sigF1_of_mem hD A μ hx.1
  · have h0 : ∀ ν z, z ∉ bondsOf DD ν → A ν z = 0 := fun ν z hz =>
      (congrFun (congrFun hA ν) z).symm.trans
        (Set.indicator_of_notMem hz (fun y => piProj hG (A ν y)))
    rw [h0 μ x hx, sigF1, _root_.sum_apply, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_eq_zero fun q _ => ?_
    show ((hWDir S hM hR hD q.1 x ^ 2 : ℝ) : ℂ) • A μ x = 0
    rw [h0 μ x hx, smul_zero]

/-- **`PQ^*σ̄ = PQ^*`** for an operator `P` with `Pπ_D = P` on a wide domain. -/
lemma sigDat_absorb [hW : Fact (S.IsWide ΩD)] (hD : GridDirichlet S hM hR ΩD) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (P : F1 →ₗ[ℂ] E) (hP : ∀ A, P (piF1 hG DD A) = P A) (U : Config N (SequenceAverages.N0 S)) (ν : Dat) :
    P (QseqStar S (fun _ => True) lgM U (sigDat N hD ν)) = P (QseqStar S (fun _ => True) lgM U ν) := by
  have hmM : 1 ≤ S.L ^ S.mM := Nat.one_le_pow _ _ S.Lpos
  have hRM : 2 * S.L ≤ S.R * S.L ^ S.mM := by
    calc 2 * S.L ≤ S.R := by omega
      _ ≤ S.R * S.L ^ S.mM := Nat.le_mul_of_pos_right _ hmM
  have hcut : retainedDirichletLayerCut ΩD (sigDat N hD ν) = retainedDirichletLayerCut ΩD ν := by
    funext c
    unfold retainedDirichletLayerCut BlockFormDirichlet.extendLayerData
    split_ifs with hc
    · exact sigDat_of_mem hD ν hc.1
    · rfl
  have hWD := (retained_landau_wide_domain_conditions ΩD hW.out).1
  rw [← hP, ← hP (QseqStar S (fun _ => True) lgM U ν), retained_nested_adjoint_average_cut hG ΩD hWD hRM U (sigDat N hD ν),
    hcut, ← retained_nested_adjoint_average_cut hG ΩD hWD hRM U ν]

/-- The compressed inverse of the Dirichlet problem has its values in the forms on `Ω_D` and reads them only. -/
lemma cinv_piF1_supp (T : Module.End ℂ F1) :
    (∀ A, piF1 hG DD (cinv (piF1 hG DD) T A) = cinv (piF1 hG DD) T A) ∧
      ∀ A, cinv (piF1 hG DD) T (piF1 hG DD A) = cinv (piF1 hG DD) T A :=
  ⟨fun A => P_cinv (fun B => piF1_idem hG DD B) A, fun A => cinv_P (fun B => piF1_idem hG DD B) A⟩

/-- The same for a difference of two compressed inverses. -/
lemma cinv_sub_piF1_supp (T T' : Module.End ℂ F1) :
    (∀ A, piF1 hG DD ((cinv (piF1 hG DD) T - cinv (piF1 hG DD) T') A) =
        (cinv (piF1 hG DD) T - cinv (piF1 hG DD) T') A) ∧
      ∀ A, (cinv (piF1 hG DD) T - cinv (piF1 hG DD) T') (piF1 hG DD A) =
        (cinv (piF1 hG DD) T - cinv (piF1 hG DD) T') A := by
  refine ⟨fun A => ?_, fun A => ?_⟩
  · rw [LinearMap.sub_apply, map_sub, (cinv_piF1_supp hG T).1, (cinv_piF1_supp hG T').1]
  · rw [LinearMap.sub_apply, LinearMap.sub_apply, (cinv_piF1_supp hG T).2, (cinv_piF1_supp hG T').2]

/-- **`(Xσ)P = XP`** for an operator `P` with values in the forms of the Dirichlet problem. -/
lemma qsig_comp (hD : GridDirichlet S hM hR ΩD) {E E₁ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] (X : F1 →L[ℂ] E) (P : E₁ →L[ℂ] F1)
    (hP : ∀ a, piF1 hG DD (P a) = P a) : (X.comp (sigF1 N hD)).comp P = X.comp P :=
  ContinuousLinearMap.ext fun a => congrArg X (sigF1_absorb hG hD (hP a))

/-- **`P(Q^*σ̄)Y = PQ^*Y`** for an operator `P` with `Pπ_D = P`. -/
lemma comp_qsig_comp [Fact (S.IsWide ΩD)] (hD : GridDirichlet S hM hR ΩD) {E₁ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℂ E₁] (P : F1 →ₗ[ℂ] F1) (hP : ∀ A, P (piF1 hG DD A) = P A) (U : Config N (SequenceAverages.N0 S))
    (Y : E₁ →L[ℂ] Dat) :
    (LinearMap.toContinuousLinearMap P).comp
        (((LinearMap.toContinuousLinearMap (QseqStar S (fun _ => True) lgM U)).comp (sigDat N hD)).comp Y) =
      (LinearMap.toContinuousLinearMap P).comp
        ((LinearMap.toContinuousLinearMap (QseqStar S (fun _ => True) lgM U)).comp Y) :=
  ContinuousLinearMap.ext fun a => sigDat_absorb hG hD P hP U (Y a)

/-- **`(Xσ)P(Q^*σ̄) = XPQ^*`** for an operator `P` of the Dirichlet problem. -/
lemma qgq_sig [Fact (S.IsWide ΩD)] (hD : GridDirichlet S hM hR ΩD) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (X : F1 →L[ℂ] E) (P : F1 →ₗ[ℂ] F1)
    (hP : (∀ A, piF1 hG DD (P A) = P A) ∧ ∀ A, P (piF1 hG DD A) = P A) (U : Config N (SequenceAverages.N0 S)) :
    (X.comp (sigF1 N hD)).comp ((LinearMap.toContinuousLinearMap P).comp
        ((LinearMap.toContinuousLinearMap (QseqStar S (fun _ => True) lgM U)).comp (sigDat N hD))) =
      X.comp ((LinearMap.toContinuousLinearMap P).comp
        (LinearMap.toContinuousLinearMap (QseqStar S (fun _ => True) lgM U))) :=
  ContinuousLinearMap.ext fun ν =>
    (congrArg X (sigF1_absorb hG hD (hP.1 _))).trans (congrArg X (sigDat_absorb hG hD P hP.2 U ν))

/-! ### Functions -/

variable (N) in
/-- **`σ₀ = Σ_□h²_□`** on functions. -/
def sigD0 (hD : GridDirichlet S hM hR ΩD) :
    (Site (SequenceAverages.N0 S) → Mat) →L[ℂ] (Site (SequenceAverages.N0 S) → Mat) :=
  ∑ q : DCube hD, LinearMap.toContinuousLinearMap (hmulL (fun x => hWDir S hM hR hD q.1 x ^ 2))

omit [NeZero N] in
/-- **`σ₀f = f`** for a function which vanishes outside `Ω_D`. -/
lemma sigD0_absorb (hD : GridDirichlet S hM hR ΩD) {f : Site (SequenceAverages.N0 S) → Mat}
    (hf : ∀ x, S.ef x ∉ ΩD → f x = 0) : sigD0 N hD f = f := by
  funext x
  rw [sigD0, _root_.sum_apply, Finset.sum_apply]
  show ∑ q : DCube hD, ((hWDir S hM hR hD q.1 x ^ 2 : ℝ) : ℂ) • f x = f x
  by_cases hx : S.ef x ∈ ΩD
  · rw [← Finset.sum_smul, ← Complex.ofReal_sum, hWDir_sum_D hD hx, Complex.ofReal_one, one_smul]
  · simp only [hf x hx, smul_zero, Finset.sum_const_zero]

omit [NeZero N] in
/-- **The family `(Xh²_□)_□` is an expansion of `X∘σ₀`.** -/
lemma exp_sigD0 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (hD : GridDirichlet S hM hR ΩD)
    (X : Quad S N → (Site (SequenceAverages.N0 S) → Mat) →ₗ[ℂ] E) (Φ : Quad S N) :
    IsWalkExpansion (fun (q : DCube hD) Φ => LinearMap.toContinuousLinearMap
      (X Φ ∘ₗ hmulL (fun x => hWDir S hM hR hD q.1 x ^ 2))) Φ
      ((LinearMap.toContinuousLinearMap (X Φ)).comp (sigD0 N hD)) := fun f => by
  rw [ContinuousLinearMap.comp_apply, sigD0, _root_.sum_apply, map_sum]
  exact hasSum_fintype _

end WalkFamilies
end CoreLean

end
