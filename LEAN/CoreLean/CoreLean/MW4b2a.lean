module

public import CoreLean.LB1

@[expose] public section

/-! # `lem:minimiser-walks`: the expanded operators are the actual ones

BALABAN_CORE.tex, proof of `lem:minimiser-walks`(i), (iii) (l. 10421, 10427): the families expand `G_π`, `Q^*`, `Q` and the
two-sided inverse `Inv` of the shifted `QG_πQ^* + Σ𝒵`; the actual operators are `H = G_πQ^*(QG_πQ^*)^{-1}` and
`(QG_πQ^*)^{-1}QG_π` with the compressed inverse `(QG_πQ^*)^{-1} = Inv∘π` (`cinv_eq_shifted`). They agree with the products
of the expanded operators: `Inv` commutes with `π` (`ring_inv_comm`, `inv_comm_pi`), `F Q^*` kills the data with values off
`𝔤^c` for `F = cinv π_F X` (`fqs_kill`), and `QF` has values in `𝔤^c` (`pi_qf`).
* `ring_inv_comm`, `fqs_kill`, `pi_qf`, `inv_comm_pi`, `hpiD_eq_inv`, `tOp_eq_inv`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators
  CompressedInverse ConcretePairing

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Mat)

variable (hG : G.LieInput)

/-- **`F Q^*` kills the data with values in the complement of `𝔤^c`**, for `F = cinv π_F X`. -/
lemma fqs_kill (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop) (lg : (Matrix (Fin N) (Fin N) ℂ)ˣ → Mat)
    (U : Config N (SequenceAverages.N0 S)) (D : Set (Site (SequenceAverages.N0 S))) (X : Module.End ℂ F1)
    (hQ : ∀ (x : F1) (c : LBond S), Qseq S inN lg U (piF1 hG D x) c ∈ G.lieC)
    (ν : LBond S → Mat) (hν : ∀ c, piProj hG (ν c) = 0) :
    cinv (piF1 hG D) X (QseqStar S inN lg U ν) = 0 := by
  have hpair : ∀ A : F1,
      pairForm1 ((SequenceAverages.a0 S : ℝ) : ℂ) (piF1 hG D (QseqStar S inN lg U ν)) A = 0 := fun A => by
    rw [CriticalSequence.piF1_symm hG D, QseqStar_spec, pairLB_apply']
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [ntr_mul_comm, ntr_mul_of_proj_zero hG (hν c) (hQ A c), mul_zero]
  have hzero : piF1 hG D (QseqStar S inN lg U ν) = 0 :=
    (pairForm1_nondegenerate (a0_pos S)).1 _ hpair
  exact cinv_of_P_zero _ _ hzero

/-- **`QF` has values in `𝔤^c`**, for `F = cinv π_F X`: `π(QFA) = QFA` at the bonds with both ends in `Ω_D`. -/
lemma pi_qf (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S)) (D : Set (Site (SequenceAverages.N0 S))) (X : Module.End ℂ F1)
    (hQ : ∀ (x : F1) (c : LBond S), Qseq S (fun _ => True) logM U (piF1 hG D x) c ∈ G.lieC) (A : F1) :
    BlockFormDirichlet.piRet hG S ΩD (Qseq S (fun _ => True) logM U (cinv (piF1 hG D) X A)) =
      restrBonds (BlockFormDirichlet.retainedLayerBonds S ΩD) (Qseq S (fun _ => True) logM U (cinv (piF1 hG D) X A)) := by
  funext c
  rw [restr_apply]
  by_cases hc : c ∈ BlockFormDirichlet.retainedLayerBonds S ΩD
  swap
  · rw [BlockFormDirichlet.piRet_of_notMem hG hc, ite_eq_right hc]
  rw [BlockFormDirichlet.piRet_of_mem hG hc, ite_eq_left hc]
  have hmem : Qseq S (fun _ => True) logM U (cinv (piF1 hG D) X A) c ∈ G.lieC := by
    rw [cinv_apply]
    exact hQ _ c
  exact RelativeAverage.piProj_self hG hmem

/-- **The shifted inverse commutes with `π`.** -/
lemma inv_comm_pi (m : ℝ) {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]
    (U : Config N (SequenceAverages.N0 S)) (D : Set (Site (SequenceAverages.N0 S))) (X : Module.End ℂ F1)
    (hQ : ∀ (x : F1) (c : LBond S), Qseq S (fun _ => True) logM U (piF1 hG D x) c ∈ G.lieC)
    (Inv : (LBond S → Mat) →L[ℂ] (LBond S → Mat))
    (hInv : IsInvOn (BlockFormDirichlet.retainedLayerBonds S ΩD) (LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) logM U ∘ₗ cinv (piF1 hG D) X ∘ₗ
      QseqStar S (fun _ => True) logM U) + zsum hG m hD) Inv) :
    (Inv : (LBond S → Mat) →ₗ[ℂ] (LBond S → Mat)) * BlockFormDirichlet.piRet hG S ΩD =
      BlockFormDirichlet.piRet hG S ΩD * (Inv : (LBond S → Mat) →ₗ[ℂ] (LBond S → Mat)) :=
  (cinv_eq_shifted_and_comm hG m hD U D X hQ Inv hInv).2

/-- **`F Q^* Inv = F Q^* Inv π`**, for `Inv` a two-sided inverse of `QFQ^* + Σ𝒵`, `F = cinv π_F X`. -/
lemma fqs_inv_pi (m : ℝ) {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]
    (U : Config N (SequenceAverages.N0 S)) (D : Set (Site (SequenceAverages.N0 S))) (X : Module.End ℂ F1)
    (hQ : ∀ (x : F1) (c : LBond S), Qseq S (fun _ => True) logM U (piF1 hG D x) c ∈ G.lieC)
    (Inv : (LBond S → Mat) →L[ℂ] (LBond S → Mat))
    (hInv : IsInvOn (BlockFormDirichlet.retainedLayerBonds S ΩD) (LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) logM U ∘ₗ cinv (piF1 hG D) X ∘ₗ
      QseqStar S (fun _ => True) logM U) + zsum hG m hD) Inv) (ν : LBond S → Mat) :
    cinv (piF1 hG D) X (QseqStar S (fun _ => True) logM U (Inv ν)) =
      cinv (piF1 hG D) X (QseqStar S (fun _ => True) logM U (Inv (BlockFormDirichlet.piRet hG S ΩD ν))) := by
  have hcomm := inv_comm_pi hG m hD U D X hQ Inv hInv
  set w := ν - BlockFormDirichlet.piRet hG S ΩD ν with hw
  have hpw : BlockFormDirichlet.piRet hG S ΩD w = 0 := by
    rw [hw, map_sub, BlockFormDirichlet.piRet_idem, sub_self]
  have hIw : ∀ c, piProj hG (Inv w c) = 0 := fun c => by
    have e := congrArg (fun T : Module.End ℂ (LBond S → Mat) => T w) hcomm
    have e' : Inv (BlockFormDirichlet.piRet hG S ΩD w) = BlockFormDirichlet.piRet hG S ΩD (Inv w) := e
    rw [hpw, map_zero] at e'
    by_cases hc : c ∈ BlockFormDirichlet.retainedLayerBonds S ΩD
    · rw [← BlockFormDirichlet.piRet_of_mem hG hc, ← e']
      rfl
    · -- off the retained bonds `Inv w` vanishes
      have h0 : Inv w c = 0 := by
        rw [hInv.supp]
        exact (restr_apply _ _ c).trans (ite_eq_right hc)
      rw [h0]
      simpa using proj_smul hG 0 (0 : Mat)
  have hk := fqs_kill hG (fun _ => True) logM U D X hQ (Inv w) hIw
  have hsplit : ν = BlockFormDirichlet.piRet hG S ΩD ν + w := by rw [hw]; abel
  conv_lhs => rw [hsplit]
  rw [map_add, map_add, map_add, hk, add_zero]

end WalkFamilies
end CoreLean

end
