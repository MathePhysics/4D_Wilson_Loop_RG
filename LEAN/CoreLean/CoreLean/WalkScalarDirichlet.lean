module

public import CoreLean.WalkDirichletBridge
public import CoreLean.WalkHloc

@[expose] public section

/-! Local scalar operators for the walk construction on a Dirichlet domain. -/

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldDecay SFBounds WalkBridge PartitionUnity CompressedInverse Set
open scoped Matrix.Norms.L2Operator

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Fine" => Site (SequenceAverages.N0 S)
set_option quotPrecheck false in
local notation "Cube" => (WalkBridge.toScales S hM hR).Idx

/-- The part of the cube's local fine domain retained by the global
Dirichlet compression. -/
noncomputable def scalarCubeDir (q : Cube) : Set Fine := by
  classical
  exact if hq : (toDomainsDirichlet S hM hR hD).InD q then
    (S.ef ⁻¹' ΩD) ∩ cubeDir hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq)
  else ∅

variable {N : ℕ}

local notation "Form" => Fine → Matrix (Fin N) (Fin N) ℂ

/-- The local scalar operator of a retained walk cube. -/
noncomputable def scalarCubeOp (U : Config N (SequenceAverages.N0 S)) (q : Cube) :
    Module.End ℂ Form := by
  classical
  exact if hq : (toDomainsDirichlet S hM hR hD).InD q then
    DeltaS (cubeDS hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq)) U
      (cubeW hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) U)
  else 1

lemma dist_dir_cutoff {q : Cube} {x : Fine} (hx : hWDir S hM hR hD q x ≠ 0) :
    dist (S.ef x) (cubeC hM hR (q := q)) < 2 / 3 * sM S q.1 := by
  apply lt_of_not_ge fun h => hx (hWDir_support S hM hR hD q ?_)
  have heq : dT (WalkBridge.toScales S hM hR).hℓ (lift S x)
      (cen ((WalkBridge.toScales S hM hR).s q.1) q.2) = dist (S.ef x) (cubeC hM hR (q := q)) := by
    rw [dT_eq, dist_eq_norm]
    rfl
  rwa [heq]
-- Agreement uses the two dependent local-sequence bridges at a retained site.
/-- The concrete scalar first remainder for the Dirichlet walk cubes. The
global and local operators are the fine scalar operators, and the local
inverse is compressed to the intersection with the retained domain. -/
theorem scalar_first_remainder_cubes (U : Config N (SequenceAverages.N0 S))
    (hK : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q))
        (scalarCubeOp hM hR hme heM hD U q))) :
    let P : Module.End ℂ Form := piD (S.ef ⁻¹' ΩD)
    let Δ := DeltaS S.toDomSeq U (Wf S U)
    let H : Cube → Module.End ℂ Form := hCDir S hM hR hD
    let G : Cube → Module.End ℂ Form := fun q => cinv (piD (scalarCubeDir hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    P * Δ * WalksG.G0 H G = P - P * WalksG.Rp Δ H G := by
  classical
  refine scalar_first_remainder_dirichlet S hM hR hD (DeltaS S.toDomSeq U (Wf S U))
    (scalarCubeDir hM hR hme heM hD) (scalarCubeOp hM hR hme heM hD U) ?_ hK ?_
  · intro q x hx hn
    have hq : (toDomainsDirichlet S hM hR hD).InD q := by
      by_contra hq
      exact hn (by simp [hWDir, Domains.hpu, hq])
    simp only [scalarCubeDir, dite_eq_left hq, Set.mem_inter_iff]
    refine ⟨hx, ?_⟩
    have hd := dist_dir_cutoff hM hR hD hn
    have hpos := sM_pos (S := S) q.1
    show dist (S.ef x) (cubeC hM hR (q := q)) ≤
      (5 + ((0 : ℕ) : ℝ)) * sM S q.1 + 2 * ((S.L ^ e : ℕ) : ℝ) * ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i
    have hsum : 0 ≤ 2 * ((S.L ^ e : ℕ) : ℝ) * ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (sp_pos (k := S.k) S.Lpos i).le)
    nlinarith
  · intro q
    refine LinearMap.ext fun f => ?_
    funext x
    simp only [mul_apply_eq_comp, piD_apply]
    by_cases hx : x ∈ S.ef ⁻¹' ΩD
    · simp only [ite_eq_left hx]
      by_cases hn : hWDir S hM hR hD q x = 0
      · simp [hCDir, hn]
      have hq : (toDomainsDirichlet S hM hR hD).InD q := by
        by_contra hq
        exact hn (by simp [hWDir, Domains.hpu, hq])
      let hq' := inD_of_inDdir S hM hR hD hq
      have hd := dist_dir_cutoff hM hR hD hn
      have hpos := sM_pos (S := S) q.1
      have hsc : (cubeDS hM hR hme heM (r := 0) hq').sc x = S.toDomSeq.sc x :=
        sc_local_eq (cubeLoc hM hR hme heM (r := 0) hq') fun n =>
          agree hR hme heM (by omega : 0 ≤ 4) (isWalkCube_of_InD hM hR hq') x (hd.le.trans (by nlinarith)) n
      have he (v : Form) : scalarCubeOp hM hR hme heM hD U q v x = DeltaS S.toDomSeq U (Wf S U) v x := by
        simp only [scalarCubeOp, dite_eq_left hq]
        exact DeltaS_local_eq (cubeLoc hM hR hme heM (r := 0) hq') U v hsc
      let v := cinv (piD (scalarCubeDir hM hR hme heM hD q))
        (scalarCubeOp hM hR hme heM hD U q) (hCDir S hM hR hD q f)
      change (hWDir S hM hR hD q x : ℂ) • DeltaS S.toDomSeq U (Wf S U) v x =
        (hWDir S hM hR hD q x : ℂ) • scalarCubeOp hM hR hme heM hD U q v x
      rw [he]
    · simp only [ite_eq_right hx]

/-- A clipped cube contains only sites of the global Dirichlet domain. -/
lemma scalarCubeDir_subset (q : Cube) : scalarCubeDir hM hR hme heM hD q ⊆ S.ef ⁻¹' ΩD := by
  classical
  unfold scalarCubeDir
  split_ifs
  · exact Set.inter_subset_left
  · exact Set.empty_subset _

/-- The scalar series for the actual clipped walk cubes, subject to the
local inverse hypotheses and a strict bound on the compressed remainder. -/
theorem scalar_series_cubes (U : Config N (SequenceAverages.N0 S))
    (hK : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q))
        (scalarCubeOp hM hR hme heM hD U q))) :
    let P : Module.End ℂ Form := piD (S.ef ⁻¹' ΩD)
    let Δ := DeltaS S.toDomSeq U (Wf S U)
    let H : Cube → Module.End ℂ Form := hCDir S hM hR hD
    let G : Cube → Module.End ℂ Form := fun q => cinv (piD (scalarCubeDir hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    let R := P * WalksG.Rp Δ H G
    ‖LinearMap.toContinuousLinearMap (R * P)‖ < 1 →
      IsUnit (ckern P Δ) ∧ cinv P Δ =
        WalksG.G0 H G * ((∑' n : ℕ, LinearMap.toContinuousLinearMap (R * P) ^ n : Form →L[ℂ] Form) :
          Module.End ℂ Form) := by
  classical
  dsimp only
  let P : Module.End ℂ Form := piD (S.ef ⁻¹' ΩD)
  let Δ := DeltaS S.toDomSeq U (Wf S U)
  let H : Cube → Module.End ℂ Form := hCDir S hM hR hD
  let G : Cube → Module.End ℂ Form := fun q => cinv (piD (scalarCubeDir hM hR hme heM hD q))
    (scalarCubeOp hM hR hme heM hD U q)
  let R := P * WalksG.Rp Δ H G
  intro hR₀
  change ‖LinearMap.toContinuousLinearMap (R * P)‖ < 1 at hR₀
  have hPP : P * P = P := LinearMap.ext (piD_idem _)
  have hH (q : Cube) : P * H q = H q * P := by
    refine LinearMap.ext fun f => ?_
    funext x
    by_cases hx : x ∈ S.ef ⁻¹' ΩD <;>
      simp [P, H, hCDir, piD_apply, hx, mul_apply_eq_comp]
  have hG (q : Cube) : P * G q = G q ∧ G q * P = G q := by
    let D := scalarCubeDir hM hR hme heM hD q
    let Pq : Module.End ℂ Form := piD D
    have hsub := scalarCubeDir_subset hM hR hme heM hD q
    have hPq : P * Pq = Pq ∧ Pq * P = Pq := by
      constructor <;> apply LinearMap.ext <;> intro f <;> funext x
      all_goals
        by_cases hx : x ∈ D
        · have hd : x ∈ S.ef ⁻¹' ΩD := hsub hx
          simp [P, Pq, piD_apply, mul_apply_eq_comp, hx, hd]
        · by_cases hd : x ∈ S.ef ⁻¹' ΩD <;>
            simp [P, Pq, piD_apply, mul_apply_eq_comp, hx, hd]
    have hl : Pq * G q = G q := LinearMap.ext (P_cinv (piD_idem D))
    have hr : G q * Pq = G q := LinearMap.ext (cinv_P (piD_idem D))
    constructor
    · calc
        _ = P * (Pq * G q) := by rw [hl]
        _ = Pq * G q := by rw [← mul_assoc, hPq.1]
        _ = _ := hl
    · calc
        _ = (G q * Pq) * P := by rw [hr]
        _ = G q * Pq := by rw [mul_assoc, hPq.2]
        _ = _ := hr
  have hPG : P * WalksG.G0 H G = WalksG.G0 H G := by
    unfold WalksG.G0
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    calc
      _ = (P * H q) * G q * H q := by noncomm_ring
      _ = H q * (P * G q) * H q := by rw [hH]; noncomm_ring
      _ = _ := by rw [(hG q).1]
  have hGP : WalksG.G0 H G * P = WalksG.G0 H G := by
    unfold WalksG.G0
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    calc
      _ = H q * (G q * (H q * P)) := by noncomm_ring
      _ = H q * ((G q * P) * H q) := by rw [← hH]; noncomm_ring
      _ = _ := by rw [(hG q).2, mul_assoc]
  have hA : P * Δ * WalksG.G0 H G = P - P * R := by
    change P * Δ * WalksG.G0 H G = P - P * (P * WalksG.Rp Δ H G)
    rw [← mul_assoc P P, hPP]
    exact scalar_first_remainder_cubes hM hR hme heM hD U hK
  exact WalkGSeries.cinv_series P Δ (WalksG.G0 H G) R hPP hPG hGP hA hR₀

end WalkLocal
end CoreLean
