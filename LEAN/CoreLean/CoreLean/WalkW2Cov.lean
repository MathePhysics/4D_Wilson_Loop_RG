import CoreLean.WalkScalarDirichletCovariance
import CoreLean.LocalUnitsCubeCov
import CoreLean.SFFineKernel
import CoreLean.LocalUnitsCovChart

/-! # (W2) covariance of the walk terms of `G′` under complex gauge transformations

BALABAN_CORE.tex, l. 269 and l. 9820–9826. The factors of a cube are covariant under a gauge transformation `u` with
values in `G^c` when the configuration and its transform satisfy the cone conditions near the cube (`ConeHyp`): the
transports of every block of the local sequence are then covariant (`cubeTR_cone`, `SFCov.DeltaP_gauge_chart`), so is
the local operator `Δ_T` (`DeltaS_gauge_comm`) and its compressed inverse (`cinv_conj`), and the factors intertwine
(`scalar_dirichlet_factor_intertwines_frame`, which holds for every invertible `u`). No bound on `Ad_u` is used. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

/-- **The factors of a cube are covariant under complex gauge transformations** with the cone conditions at the
configuration and at its transform. -/
theorem scalar_factor_cov_complex {q : (WalkBridge.toScales S hM hR).Idx}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hM₃ : 3 ≤ S.mM) (he : 2 ≤ e)
    (hn2 : ∀ l, 4 * SequenceAverages.hS S + 2 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (hQU : WalkFamilies.ConeHyp (hM := hM) (hR := hR) q U)
    (hQV : WalkFamilies.ConeHyp (hM := hM) (hR := hR) q (U.gauge u)) :
    let P : Module.End ℂ (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) := piD (S.ef ⁻¹' ΩD)
    let A := SFCov.AdL0 S u
    let H := hCDir (N := N) S hM hR hD q
    let D := scalarCubeDir (S := S) hM hR hme heM hD q
    let K := fun U => cinv (piD D) (scalarCubeOp hM hR hme heM hD U q)
    let E := fun U => P * (WalksG.Kp (DeltaS S.toDomSeq U (Wf S U)) H * K U * H)
    K (U.gauge u) * A = A * K U ∧ E (U.gauge u) * A = A * E U := by
  have hq' := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hq' hme heM
  let D := scalarCubeDir (S := S) hM hR hme heM hD q
  obtain ⟨hcU, -⟩ := WalkFamilies.cubeTR_cone hme heM hD hq (le_refl m') he hn2 U hQU
  obtain ⟨hcV, -⟩ := WalkFamilies.cubeTR_cone hme heM hD hq (le_refl m') he hn2 (U.gauge u) hQV
  have hYc : SFCov.ChartBoth T U u := fun y => ⟨hcU y, hcV y⟩
  have hDP := SFCov.DeltaP_gauge_chart T U u hYc 1
  have hDg : DeltaS T.toDomSeq (U.gauge u) (Wf T (U.gauge u)) * SFCov.AdL0 T u =
      SFCov.AdL0 T u * DeltaS T.toDomSeq U (Wf T U) :=
    DeltaS_gauge_comm T U (U.gauge u) u hDP
  have hGp : Gp' T.toDomSeq (U.gauge u) (Wf T (U.gauge u)) D =
      SFCov.AdL0 T u * Gp' T.toDomSeq U (Wf T U) D * SFCov.AdL0 T (fun x => (u x)⁻¹) :=
    SFBounds.cinv_conj (SFCov.AdL0_mul_inv T u) (SFCov.AdL0_inv_mul T u) (piD_AdL0 T D u) hDg
  exact scalar_dirichlet_factor_intertwines_frame hM hR hme heM hD hq (U.gauge u) U u hM₃ hGp rfl hDg

omit [NeZero N] in
/-- `applyE` intertwines when every factor does. -/
lemma applyE_intertwines' {D V : Type*} (E F : D → V → V) (A : V → V) (l : List D) (v : V)
    (h : ∀ q ∈ l, ∀ w, F q (A w) = A (E q w)) :
    WalksG.applyE F l (A v) = A (WalksG.applyE E l v) := by
  induction l with
  | nil => rfl
  | cons q l ih =>
      simp only [WalksG.applyE]
      rw [ih (fun z hz => h z (List.mem_cons_of_mem _ hz)), h q List.mem_cons_self]

/-- **A walk term is covariant under complex gauge transformations** when the cone conditions hold at the
configuration and at its transform near every cube of the walk. -/
theorem walkTerm_cov_complex (U : Config N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hM₃ : 3 ≤ S.mM) (he : 2 ≤ e)
    (hn2 : ∀ l, 4 * SequenceAverages.hS S + 2 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (q : (WalkBridge.toScales S hM hR).Idx) (l : List (WalkBridge.toScales S hM hR).Idx)
    (hIn : ∀ z ∈ q :: l, (toDomainsDirichlet S hM hR hD).InD z)
    (hcone : ∀ z ∈ q :: l, WalkFamilies.ConeHyp (hM := hM) (hR := hR) z U ∧
      WalkFamilies.ConeHyp (hM := hM) (hR := hR) z (U.gauge u)) :
    let A := SFCov.AdL0 S u
    let H := hCDir (N := N) S hM hR hD
    let K := fun (U : Config N (SequenceAverages.N0 S)) q =>
      cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD U q)
    let Δ := fun (U : Config N (SequenceAverages.N0 S)) => DeltaS S.toDomSeq U (Wf S U)
    WalksG.walkTerm (Δ (U.gauge u)) H (K (U.gauge u)) q l * A = A * WalksG.walkTerm (Δ U) H (K U) q l := by
  intro A H K Δ
  let W := U.gauge u
  let P : Module.End ℂ (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) := piD (S.ef ⁻¹' ΩD)
  let E := fun U q => P * (WalksG.Kp (Δ U) (H q) * K U q * H q)
  have hE (z : (WalkBridge.toScales S hM hR).Idx) (hz : z ∈ q :: l) :
      K W z * A = A * K U z ∧ E W z * A = A * E U z :=
    scalar_factor_cov_complex hM hR hme heM hD (hIn z hz) U u hM₃ he hn2 (hcone z hz).1 (hcone z hz).2
  have hHA : H q * A = A * H q :=
    LinearMap.ext fun f => hmul_AdL0 (S := S) u (hWDir S hM hR hD q) f
  have hFirst : (H q * K W q * H q) * A = A * (H q * K U q * H q) := by
    calc
      _ = H q * K W q * (A * H q) := by rw [← hHA, mul_assoc]
      _ = (H q * (K W q * A)) * H q := by noncomm_ring
      _ = (H q * (A * K U q)) * H q := by rw [(hE q List.mem_cons_self).1]
      _ = (A * H q) * K U q * H q := by rw [← hHA, mul_assoc (H q) A]
      _ = _ := by simp only [mul_assoc]
  apply LinearMap.ext
  intro f
  change WalksG.walkTerm (Δ W) H (K W) q l (A f) = A (WalksG.walkTerm (Δ U) H (K U) q l f)
  rw [scalar_dirichlet_walk_apply_with_compression hM hR hme heM hD W,
    scalar_dirichlet_walk_apply_with_compression hM hR hme heM hD U]
  let v := WalksG.applyE (fun z w => E U z w) l f
  have hTail : WalksG.applyE (fun z w => E W z w) l (A f) = A v :=
    applyE_intertwines' (fun z w => E U z w) (fun z w => E W z w) A l f
      (fun z hz w => LinearMap.congr_fun (hE z (List.mem_cons_of_mem _ hz)).2 w)
  change (H q * K W q * H q) (WalksG.applyE (fun z w => E W z w) l (A f)) = A ((H q * K U q * H q) v)
  exact (congrArg (fun w => (H q * K W q * H q) w) hTail).trans (LinearMap.congr_fun hFirst v)

end CoreLean.WalkLocal
