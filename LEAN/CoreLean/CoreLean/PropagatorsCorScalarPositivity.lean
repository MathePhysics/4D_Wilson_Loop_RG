import CoreLean.BlockFormDirichletScalarUnits

/-! Real positivity of the retained scalar inverse and block form. -/

namespace CoreLean.WalkLocal

open Lattices SequenceAverages SequenceOperators ConcretePairing PairConcrete SFBounds
  SmallFieldBlocks SmallFieldDecay CompressedInverse CriticalSequence SequenceIndex SequenceSymmetry
  BlockFormDirichlet
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat

set_option maxHeartbeats 2200000 in
-- Move the physical inverse through the retained compression before applying the scalar energy.
/-- The scalar operator and its inverse are strictly positive on
nonzero retained real forms once the compressed inverse exists. -/
theorem retained_scalar_real_positive {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) (D : Set Fine) (hU : U.IsGaugeField)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S U y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, D⟩
    let P := piF0 hG D
    let A := DeltaP S d.inN d.log U 1
    let F := Gp S hG d.inN d.log U 1 D
    UnitG' S hG d → ∀ f : Form, P f = f → (∀ x, f x ∈ G.lie) → f ≠ 0 →
      0 < (pairForm0 (aC S) (A f) f).re ∧ 0 < (pairForm0 (aC S) (F f) f).re := by
  intro d P A F hK f hfP hfr hf0
  let B := pairForm0 (N := N) (n := SequenceAverages.N0 S) (aC S)
  have hP := piF0_idem hG D
  have hPos (g : Form) (hgP : P g = g) (hgR : cstar g = g) (hg0 : g ≠ 0) :
      0 < (B (A g) g).re := by
    obtain ⟨hn, hzero⟩ := BlockFormDirichlet.scalar_energy_nonneg_and_null S U hU hW g
    change 0 ≤ (B (A g) (cstar g)).re at hn
    change (B (A g) (cstar g)).re = 0 → A g = 0 at hzero
    rw [hgR] at hn hzero
    by_contra! he
    have hAz := hzero (le_antisymm he hn)
    have hi := cinv_T_P (P := P) (T := A) hP hK g
    rw [hgP, hAz, map_zero] at hi
    exact hg0 hi.symm
  have hfR : cstar f = f := funext fun x => (hfr x).1
  let v := F f
  have hvP : P v = v := (Gp_supp S hG U 1 D d.inN d.log f).1
  have hAv : P (A v) = f := (P_T_cinv (T := A) hP hK f).trans hfP
  have hv0 : v ≠ 0 := by
    intro he
    rw [he, map_zero, map_zero] at hAv
    exact hf0 hAv.symm
  have hvR : cstar v = v := by
    have hF := GpD_cstar_of_scalar_averages S hG d hU hK
      (Qpseq_commutes_of_unitary_transports S d rfl rfl hW)
      (QpseqStar_commutes_of_unitary_transports S d rfl rfl hW) f
    change F (cstar f) = cstar v at hF
    rw [hfR] at hF
    exact hF.symm
  have he : B v f = B (A v) v := by
    have hh : B (P (A v)) v = B (A v) (P v) := piF0_symm hG D (aC S) (A v) v
    rw [hAv, hvP] at hh
    exact (pairForm0_symm _ _ _).trans hh
  refine ⟨hPos f hfP hfR hf0, ?_⟩
  change 0 < (B v f).re
  rw [he]
  exact hPos v hvP hvR hv0

set_option maxHeartbeats 1800000 in
-- The same block energy used in the invertibility proof gives strict positivity.
/-- The retained data form is strictly positive on nonzero retained
real data, using the already constructed compressed data inverse. -/
theorem retained_scalar_block_real_positive {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) (D : Set Fine) (hU : U.IsGaugeField)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S U y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, D⟩
    let C := piB S hG D
    let F := Gp S hG d.inN d.log U 1 D
    let M := Mop F (Qpseq S d.inN d.log U) (QpseqStar S d.inN d.log U)
    UnitG' S hG d → UnitMD S hG d →
      ∀ μ : BPt S → Mat, C μ = μ → (∀ p, μ p ∈ G.lie) → μ ≠ 0 →
        0 < (pairB S N (M μ) μ).re := by
  classical
  intro d C F M hK hKM μ hμ hμR hμ0
  let v := F (QpseqStar S d.inN d.log U μ)
  have hv0 : v ≠ 0 := by
    intro hv
    have hM : M μ = 0 := by
      change Qpseq S d.inN d.log U (F v) = 0
      rw [hv, map_zero, map_zero]
    have he := cinv_T_P (P := C) (T := M) (piB_idem S hG D) hKM μ
    rw [hμ, hM, map_zero] at he
    exact hμ0 he.symm
  have he := BlockFormDirichlet.block_pair_eq_scalar_energy S hG U D hU hW hK μ
  change pairB S N (M μ) (fun p => (μ p).conjTranspose) = pairForm0 (aC S) (cstar v) v at he
  rw [show (fun p => (μ p).conjTranspose) = μ from funext fun p => (hμR p).1] at he
  rw [he]
  obtain ⟨hn, hz⟩ := scalar_pair_star_nonneg_and_null S v
  exact hn.lt_of_ne (fun h => hv0 (hz h.symm))

end CoreLean.WalkLocal
