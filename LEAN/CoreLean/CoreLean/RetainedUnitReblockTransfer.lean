module

public import CoreLean.RetainedUnitLatticeAssembly

@[expose] public section

/-! # The operators of a sequence do not depend on its block size (F561, in Lean)

`retainedBaseReblock S m` has the same `L, k, mT, Ω` as `S` and another block size and separation. The operators of
Definitions `def:operators` and `def:landau-operators` read only `L, k, mT, Ω`. Most of them are definitionally the
same on the two sequences (`rfl`). The transposes and symmetrisations, built from `BilinForm.toDual`, are compared
through their characterising pairings (`transpose_unique`, `symOp_eq_of_pair`). These equalities let the Landau
theorem, applied to the old sequence regarded with the block size `M₁`, give the inputs of `thm:unit-lattice`(i) on
the old sequence itself. -/

open scoped Matrix.Norms.L2Operator


namespace CoreLean
namespace RetainedUnit

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

open Lattices SequenceAverages SequenceIndex SequenceOperators ConcretePairing PairConcrete WalkLocal

local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-- Symmetrisations with the same pairing values are equal. -/
lemma symOp_eq_of_pair {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {BE : LinearMap.BilinForm ℂ E}
    (hE : BE.Nondegenerate) {β β' : LinearMap.BilinForm ℂ E} (h : ∀ A B, β A B + β B A = β' A B + β' B A) :
    symOp BE hE β = symOp BE hE β' := by
  ext A
  rw [← sub_eq_zero]
  apply hE.1
  intro B
  rw [map_sub, LinearMap.sub_apply, symOp_spec, symOp_spec, h, sub_self]

section Reblock

variable (S : SeqDom) (m : ℕ) (hm : m ≤ S.mM) (hC : RetainedBaseCells S m)
  (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S)) (J : Form1 N (SequenceAverages.N0 S))

lemma reblock_QseqStar :
    QseqStar (retainedBaseReblock S m hm hC) (fun _ => True) logM U = QseqStar S (fun _ => True) logM U :=
  transpose_unique (pairForm1 ((a0 S : ℝ) : ℂ)) (pairLB S N) (pairForm1_nondegenerate (a0_pos S))
    (Qseq S (fun _ => True) logM U) (QseqStar (retainedBaseReblock S m hm hC) (fun _ => True) logM U)
    (fun μ A => QseqStar_spec (retainedBaseReblock S m hm hC) (fun _ => True) logM U μ A)

lemma reblock_dirichletHpi :
    dirichletHpi (S := retainedBaseReblock S m hm hC) hG ΩD U J = dirichletHpi (S := S) hG ΩD U J := by
  unfold dirichletHpi
  simp only
  rw [reblock_QseqStar]
  have e : dirichletGpi (retainedBaseReblock S m hm hC) hG
        { inN := fun x => True, log := logM, U := U, J := J, aa := 1,
          ΩD := (retainedBaseReblock S m hm hC).ef ⁻¹' ΩD } =
      dirichletGpi S hG { inN := fun x => True, log := logM, U := U, J := J, aa := 1, ΩD := S.ef ⁻¹' ΩD } := rfl
  rw [e]
  rfl

lemma reblock_HpiT :
    dirichletHpiTransposeCurrent (S := retainedBaseReblock S m hm hC) hG ΩD U J =
      dirichletHpiTransposeCurrent (S := S) hG ΩD U J := by
  unfold dirichletHpiTransposeCurrent
  rw [reblock_dirichletHpi]
  have h := transpose_unique (pairLB S N) (pairForm1 (aC S)) (pairLB_nondegenerate S N)
    (dirichletHpi (S := S) hG ΩD U J)
    (transpose (pairLB (retainedBaseReblock S m hm hC) N) (pairForm1 (aC (retainedBaseReblock S m hm hC)))
      (pairLB_nondegenerate (retainedBaseReblock S m hm hC) N) (dirichletHpi (S := S) hG ΩD U J))
    (fun μ A => transpose_spec (pairLB (retainedBaseReblock S m hm hC) N)
      (pairForm1 (aC (retainedBaseReblock S m hm hC))) (pairLB_nondegenerate (retainedBaseReblock S m hm hC) N)
      (dirichletHpi (S := S) hG ΩD U J) μ A)
  exact congrArg (fun T => T J) h

lemma reblock_dirichletDelta2 :
    dirichletDelta2 (S := retainedBaseReblock S m hm hC) hG ΩD U J = dirichletDelta2 (S := S) hG ΩD U J := by
  unfold dirichletDelta2
  rw [reblock_HpiT]
  refine LinearMap.ext fun A => ?_
  rw [← sub_eq_zero]
  apply (pairForm1_nondegenerate (a0_pos S)).1
  intro B
  have h1 : pairForm1 (aC S) (symOp (pairForm1 (aC (retainedBaseReblock S m hm hC)))
      (pairForm1_nondegenerate (a0_pos (retainedBaseReblock S m hm hC)))
      ((C2 (retainedBaseReblock S m hm hC) (fun _ => True) logM U).compr₂
        ((2 : ℂ) • pairLB (retainedBaseReblock S m hm hC) N (dirichletHpiTransposeCurrent (S := S) hG ΩD U J))) A) B =
      (2 : ℂ)⁻¹ * ((C2 S (fun _ => True) logM U).compr₂
          ((2 : ℂ) • pairLB S N (dirichletHpiTransposeCurrent (S := S) hG ΩD U J)) A B +
        (C2 S (fun _ => True) logM U).compr₂
          ((2 : ℂ) • pairLB S N (dirichletHpiTransposeCurrent (S := S) hG ΩD U J)) B A) :=
    symOp_spec A B
  have h2 : pairForm1 (aC S) (symOp (pairForm1 (aC S)) (pairForm1_nondegenerate (a0_pos S))
      ((C2 S (fun _ => True) logM U).compr₂
        ((2 : ℂ) • pairLB S N (dirichletHpiTransposeCurrent (S := S) hG ΩD U J))) A) B =
      (2 : ℂ)⁻¹ * ((C2 S (fun _ => True) logM U).compr₂
          ((2 : ℂ) • pairLB S N (dirichletHpiTransposeCurrent (S := S) hG ΩD U J)) A B +
        (C2 S (fun _ => True) logM U).compr₂
          ((2 : ℂ) • pairLB S N (dirichletHpiTransposeCurrent (S := S) hG ΩD U J)) B A) :=
    symOp_spec A B
  rw [map_sub, LinearMap.sub_apply]
  exact (congrArg₂ (· - ·) h1 h2).trans (sub_self _)

lemma reblock_dirichletPcal :
    dirichletPcal hG (⟨fun _ => True, logM, U, J, 1, (retainedBaseReblock S m hm hC).ef ⁻¹' ΩD⟩ :
      Data (retainedBaseReblock S m hm hC) N) =
    dirichletPcal hG (⟨fun _ => True, logM, U, J, 1, S.ef ⁻¹' ΩD⟩ : Data S N) := rfl

lemma reblock_dirichletPcalT :
    dirichletPcalT hG (⟨fun _ => True, logM, U, J, 1, (retainedBaseReblock S m hm hC).ef ⁻¹' ΩD⟩ :
      Data (retainedBaseReblock S m hm hC) N) =
    dirichletPcalT hG (⟨fun _ => True, logM, U, J, 1, S.ef ⁻¹' ΩD⟩ : Data S N) := rfl

lemma reblock_dirichletG1Operator :
    dirichletG1Operator (S := retainedBaseReblock S m hm hC) hG ΩD U J = dirichletG1Operator (S := S) hG ΩD U J := by
  unfold dirichletG1Operator dirichletDelta2pi
  simp only
  rw [reblock_dirichletDelta2, reblock_dirichletPcal, reblock_dirichletPcalT]
  rfl

lemma reblock_dirichletG1 :
    dirichletG1 (S := retainedBaseReblock S m hm hC) hG ΩD U J = dirichletG1 (S := S) hG ΩD U J := by
  unfold dirichletG1
  rw [reblock_dirichletG1Operator]
  rfl

lemma reblock_dirichletH1 :
    dirichletH1 (S := retainedBaseReblock S m hm hC) hG ΩD U J = dirichletH1 (S := S) hG ΩD U J := by
  unfold dirichletH1
  simp only
  rw [reblock_dirichletG1, reblock_QseqStar]
  rfl

lemma reblock_propagatorInvertible (h : RetainedPropagatorInvertible (S := retainedBaseReblock S m hm hC) hG ΩD U) :
    RetainedPropagatorInvertible (S := S) hG ΩD U := h

omit [NeZero N] in
lemma reblock_aC : aC (retainedBaseReblock S m hm hC) = aC S := rfl

lemma reblock_hessLin : hessLin (aC (retainedBaseReblock S m hm hC)) hG (aC_ne (retainedBaseReblock S m hm hC)) U =
    hessLin (aC S) hG (aC_ne S) U := rfl

lemma reblock_dirichletDeltaPi :
    dirichletDeltaPi (retainedBaseReblock S m hm hC) hG
      ⟨fun _ => True, logM, U, J, 1, (retainedBaseReblock S m hm hC).ef ⁻¹' ΩD⟩ =
    dirichletDeltaPi S hG ⟨fun _ => True, logM, U, J, 1, S.ef ⁻¹' ΩD⟩ := rfl

lemma reblock_dirichletGpi :
    dirichletGpi (retainedBaseReblock S m hm hC) hG
      ⟨fun _ => True, logM, U, J, 1, (retainedBaseReblock S m hm hC).ef ⁻¹' ΩD⟩ =
    dirichletGpi S hG ⟨fun _ => True, logM, U, J, 1, S.ef ⁻¹' ΩD⟩ := rfl

omit [NeZero N] in
lemma reblock_piF1 : piF1 hG ((retainedBaseReblock S m hm hC).ef ⁻¹' ΩD) = piF1 hG (S.ef ⁻¹' ΩD) := rfl

omit [NeZero N] in
lemma reblock_piF0 : piF0 hG ((retainedBaseReblock S m hm hC).ef ⁻¹' ΩD) = piF0 hG (S.ef ⁻¹' ΩD) := rfl

lemma reblock_Qpseq : Qpseq (retainedBaseReblock S m hm hC) (fun _ => True) logM U = Qpseq S (fun _ => True) logM U :=
  rfl

lemma reblock_Qseq : Qseq (retainedBaseReblock S m hm hC) (fun _ => True) logM U = Qseq S (fun _ => True) logM U :=
  rfl

omit [NeZero N] in
lemma reblock_D0L : D0L (aC (retainedBaseReblock S m hm hC)) U = D0L (aC S) U := rfl

omit [NeZero N] in
lemma reblock_Ds1L : Ds1L (aC (retainedBaseReblock S m hm hC)) U = Ds1L (aC S) U := rfl

lemma reblock_RsD : SFBounds.RsD (retainedBaseReblock S m hm hC) hG (fun _ => True) logM U 1
      ((retainedBaseReblock S m hm hC).ef ⁻¹' ΩD) = SFBounds.RsD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' ΩD) := rfl

omit [NeZero N] in
lemma reblock_pairLB : pairLB (retainedBaseReblock S m hm hC) N = pairLB S N := rfl

lemma reblock_currentClauses
    (h : RetainedLandauCurrentClauses (S := retainedBaseReblock S m hm hC) hG ΩD U J) :
    RetainedLandauCurrentClauses (S := S) hG ΩD U J := by
  unfold RetainedLandauCurrentClauses at h ⊢
  simp only at h ⊢
  rw [← reblock_dirichletG1 hG S m hm hC, ← reblock_dirichletH1 hG S m hm hC, ← reblock_dirichletHpi hG S m hm hC,
    ← reblock_QseqStar S m hm hC, ← reblock_dirichletPcal hG S m hm hC, ← reblock_dirichletDeltaPi hG S m hm hC,
    ← reblock_dirichletGpi hG S m hm hC, ← reblock_hessLin hG S m hm hC, ← reblock_D0L S m hm hC,
    ← reblock_Ds1L S m hm hC, ← reblock_RsD hG S m hm hC, ← reblock_Qpseq S m hm hC, ← reblock_Qseq S m hm hC,
    ← reblock_piF1 hG S m hm hC, ← reblock_piF0 hG S m hm hC, ← reblock_pairLB S m hm hC, ← reblock_aC S m hm hC]
  exact h

end Reblock

end RetainedUnit
end CoreLean
