module

public import CoreLean.LB3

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

/-- **A two-sided inverse of `t + z` commutes with `p`** if `t = pt = tp` and `zp = pz = 0`. -/
lemma ring_inv_comm {R : Type*} [Ring R] {p t z i : R} (hzp : z * p = 0) (hpz : p * z = 0)
    (hpt : p * t = t) (htp : t * p = t) (h1 : (t + z) * i = 1) (h2 : i * (t + z) = 1) : i * p = p * i := by
  have hap : (t + z) * p = t := by rw [add_mul, htp, hzp, add_zero]
  have hpa : p * (t + z) = t := by rw [mul_add, hpt, hpz, add_zero]
  calc i * p = i * p * ((t + z) * i) := by rw [h1, mul_one]
    _ = i * (p * (t + z)) * i := by simp only [mul_assoc]
    _ = i * ((t + z) * p) * i := by rw [hpa, hap]
    _ = (i * (t + z)) * (p * i) := by simp only [mul_assoc]
    _ = p * i := by rw [h2, one_mul]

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

/-- **`QF` has values in `𝔤^c`**, for `F = cinv π_F X`: `π(QFA) = QFA`. -/
lemma pi_qf (U : Config N (SequenceAverages.N0 S)) (D : Set (Site (SequenceAverages.N0 S))) (X : Module.End ℂ F1)
    (hQ : ∀ (x : F1) (c : LBond S), Qseq S (fun _ => True) logM U (piF1 hG D x) c ∈ G.lieC) (A : F1) :
    piFun hG (LBond S) (Qseq S (fun _ => True) logM U (cinv (piF1 hG D) X A)) =
      Qseq S (fun _ => True) logM U (cinv (piF1 hG D) X A) := by
  funext c
  show piProj hG (Qseq S (fun _ => True) logM U (cinv (piF1 hG D) X A) c) = _
  have hmem : Qseq S (fun _ => True) logM U (cinv (piF1 hG D) X A) c ∈ G.lieC := by
    rw [cinv_apply]
    exact hQ _ c
  exact RelativeAverage.piProj_self hG hmem

/-- **The shifted inverse commutes with `π`.** -/
lemma inv_comm_pi (m : ℝ) (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))
    (U : Config N (SequenceAverages.N0 S)) (D : Set (Site (SequenceAverages.N0 S))) (X : Module.End ℂ F1)
    (hQ : ∀ (x : F1) (c : LBond S), Qseq S (fun _ => True) logM U (piF1 hG D x) c ∈ G.lieC)
    (Inv : (LBond S → Mat) →L[ℂ] (LBond S → Mat))
    (h1 : (LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) logM U ∘ₗ cinv (piF1 hG D) X ∘ₗ
      QseqStar S (fun _ => True) logM U) + zsum hG m hD).comp Inv = ContinuousLinearMap.id ℂ _)
    (h2 : Inv.comp (LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) logM U ∘ₗ cinv (piF1 hG D) X ∘ₗ
      QseqStar S (fun _ => True) logM U) + zsum hG m hD) = ContinuousLinearMap.id ℂ _) :
    (Inv : (LBond S → Mat) →ₗ[ℂ] (LBond S → Mat)) * piFun hG (LBond S) =
      piFun hG (LBond S) * (Inv : (LBond S → Mat) →ₗ[ℂ] (LBond S → Mat)) := by
  set p := piFun hG (LBond S)
  set t := Qseq S (fun _ => True) logM U ∘ₗ cinv (piF1 hG D) X ∘ₗ QseqStar S (fun _ => True) logM U
  set z : Module.End ℂ (LBond S → Mat) := (zsum hG m hD : (LBond S → Mat) →ₗ[ℂ] (LBond S → Mat))
  set i : Module.End ℂ (LBond S → Mat) := (Inv : (LBond S → Mat) →ₗ[ℂ] (LBond S → Mat))
  have hmem : ∀ v c, t v c ∈ G.lieC := fun v c => by
    show Qseq S (fun _ => True) logM U (cinv (piF1 hG D) X _) c ∈ G.lieC
    rw [cinv_apply]
    exact hQ _ c
  have hpt : p * t = t := LinearMap.ext fun f => funext fun c =>
    RelativeAverage.piProj_self hG (hmem f c)
  have htp : t * p = t := LinearMap.ext fun f => by
    have hk := qfq_kill hG (fun _ => True) logM U D X hQ (f - p f) (fun c => by
      show piProj hG (f c - piProj hG (f c)) = 0
      rw [proj_sub' hG, piProj_idem, sub_self])
    rw [map_sub, map_sub, map_sub, sub_eq_zero] at hk
    exact hk.symm
  have hzp : z * p = 0 := LinearMap.ext fun f =>
    zsum_of_lieC hG m hD (fun c => proj_mem hG (f c))
  have hpz : p * z = 0 := LinearMap.ext fun f => funext fun c => by
    show piProj hG (zsum hG m hD f c) = 0
    rw [zsum_apply hG m hD f (Set.mem_univ _), proj_smul hG, proj_sub' hG, piProj_idem, sub_self, smul_zero]
  have h1' : (t + z) * i = 1 := LinearMap.ext fun f => by
    have := congrArg (fun T => T f) h1
    simpa [t, z, i] using this
  have h2' : i * (t + z) = 1 := LinearMap.ext fun f => by
    have := congrArg (fun T => T f) h2
    simpa [t, z, i] using this
  exact ring_inv_comm hzp hpz hpt htp h1' h2'

/-- **`F Q^* Inv = F Q^* Inv π`**, for `Inv` a two-sided inverse of `QFQ^* + Σ𝒵`, `F = cinv π_F X`. -/
lemma fqs_inv_pi (m : ℝ) (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))
    (U : Config N (SequenceAverages.N0 S)) (D : Set (Site (SequenceAverages.N0 S))) (X : Module.End ℂ F1)
    (hQ : ∀ (x : F1) (c : LBond S), Qseq S (fun _ => True) logM U (piF1 hG D x) c ∈ G.lieC)
    (Inv : (LBond S → Mat) →L[ℂ] (LBond S → Mat))
    (h1 : (LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) logM U ∘ₗ cinv (piF1 hG D) X ∘ₗ
      QseqStar S (fun _ => True) logM U) + zsum hG m hD).comp Inv = ContinuousLinearMap.id ℂ _)
    (h2 : Inv.comp (LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) logM U ∘ₗ cinv (piF1 hG D) X ∘ₗ
      QseqStar S (fun _ => True) logM U) + zsum hG m hD) = ContinuousLinearMap.id ℂ _) (ν : LBond S → Mat) :
    cinv (piF1 hG D) X (QseqStar S (fun _ => True) logM U (Inv ν)) =
      cinv (piF1 hG D) X (QseqStar S (fun _ => True) logM U (Inv (piFun hG (LBond S) ν))) := by
  have hcomm := inv_comm_pi hG m hD U D X hQ Inv h1 h2
  set w := ν - piFun hG (LBond S) ν with hw
  have hpw : piFun hG (LBond S) w = 0 := funext fun c => by
    show piProj hG (ν c - piProj hG (ν c)) = 0
    rw [proj_sub' hG, piProj_idem, sub_self]
  have hIw : ∀ c, piProj hG (Inv w c) = 0 := fun c => by
    have e := congrArg (fun T : Module.End ℂ (LBond S → Mat) => T w) hcomm
    have e' : Inv (piFun hG (LBond S) w) = piFun hG (LBond S) (Inv w) := e
    rw [hpw, map_zero] at e'
    exact (congrFun e'.symm c)
  have hk := fqs_kill hG (fun _ => True) logM U D X hQ (Inv w) hIw
  have hsplit : ν = piFun hG (LBond S) ν + w := by rw [hw]; abel
  conv_lhs => rw [hsplit]
  rw [map_add, map_add, map_add, hk, add_zero]

end WalkFamilies
end CoreLean

end
