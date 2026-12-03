import CoreLean.WalkScalarDirichletSupport
import CoreLean.SFFineLocal

/-! Locality of the concrete scalar walk factors on the enlarged cubes. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay
  SFBounds SequenceAverages CompressedInverse

private lemma applyE_eq_of_mem {D V : Type*} (E F : D → V → V) (l : List D) (v : V)
    (h : ∀ q ∈ l, E q = F q) : WalksG.applyE E l v = WalksG.applyE F l v := by
  induction l with
  | nil => rfl
  | cons q l ih =>
      simp only [WalksG.applyE]
      rw [h q List.mem_cons_self, ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]

variable {N : ℕ} [NeZero N] {S : SeqDom}
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat
local notation "Op" => Module.End ℂ Form
set_option quotPrecheck false in
local notation "Cube" => (WalkBridge.toScales S hM hR).Idx

set_option maxHeartbeats 4800000 in
-- The local inverse and the commutator use the dependent cube sequence.
/-- The retained inverse and commutator factor read only the bonds
with both ends in the fifth enlarged cube. -/
theorem scalar_dirichlet_factor_local (U V : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e)
    (hR₀ : 21 * S.L ≤ S.L ^ (e - m'))
    (hwide : WideDom S (S.ef ⁻¹' ΩD)) (q : Cube)
    (hUV : ∀ μ x, x ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 →
      x + unit _ μ ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 → U μ x = V μ x) :
    let P : Op := piD (S.ef ⁻¹' ΩD)
    let H := hCDir (N := N) S hM hR hD q
    let K := fun U => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    let E := fun U => P * (WalksG.Kp (DeltaS S.toDomSeq U (Wf S U)) H * K U * H)
    K U = K V ∧ E U = E V := by
  classical
  dsimp only
  let P : Op := piD (S.ef ⁻¹' ΩD)
  let H := hCDir (N := N) S hM hR hD q
  let D : Set Fine := scalarCubeDir (S := S) hM hR hme heM hD q
  let K := fun U : Config N (SequenceAverages.N0 S) =>
    cinv (piD D) (scalarCubeOp hM hR hme heM hD U q)
  let E := fun U => P * (WalksG.Kp (DeltaS S.toDomSeq U (Wf S U)) H * K U * H)
  change K U = K V ∧ E U = E V
  by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
  swap
  · have hH : H = 0 := inactive_scalar_cutoff hM hR hD q hq
    exact ⟨by simp [K, scalarCubeOp, hq], by simp [E, hH]⟩
  let hqt := inD_of_inDdir S hM hR hD hq
  let spec := cubeLoc hM hR hme heM (r := 0) hqt
  let T := cubeT hM hR hqt hme heM
  let D₀ := cubeDir (S := S) hM hR hme heM (r := 0) hqt
  let h := hWDir S hM hR hD q
  have hD_eq : D = (S.ef ⁻¹' ΩD) ∩ D₀ := by simp only [D, D₀, scalarCubeDir, dite_eq_left hq]
  have hWD : WideDom T D := by
    intro x y hy hxy
    rw [hD_eq]
    exact ⟨hwide x y (cube_first_layer_subset hM hR hme heM hqt he hy) hxy,
      cubeDir_wide hM hR hme heM (r := 0) hqt he x y hy hxy⟩
  have hNear (x : Fine) (hx : x ∈ nearD T D) : x ∈ nearD T D₀ := by
    obtain ⟨y, hy, hxy⟩ := hx
    rw [hD_eq] at hy
    exact ⟨y, hy.2, hxy⟩
  have hU (μ : Fin 4) (x : Fine) (hx : x ∈ nearD T D) : U μ x = V μ x := by
    apply hUV
    · exact near_mem_tcube hM hR hme heM (r := 0) hqt (hNear x hx)
        (by rw [dinf_self'' S]; omega)
    · exact near_mem_tcube hM hR hme heM (r := 0) hqt (hNear x hx)
        ((dinf_add_unit x μ).trans (by omega))
  have hRM : (2 * (T.L : ℝ)) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    have hn : 2 * T.L ≤ T.R * T.L ^ T.mM := by
      change 2 * S.L ≤ S.L ^ (e - m') * S.L ^ m'
      exact (show 2 * S.L ≤ S.L ^ (e - m') by omega).trans
        (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
    exact_mod_cast hn
  have hQ := Qpseq_local' (S := T) hRM (hn_of_mM T (show 2 ≤ T.mM from hm))
    (fun x hx => (hWD.hwide x hx).1) hWD (fun μ x hx _ => hU μ x (mem_nearD_of_mem hx))
  have hΔ := DeltaS_local_piD (S := T) hU hQ
  have hK : K U = K V := by
    simp only [K, scalarCubeOp, dite_eq_left hq]
    exact cinv_congr hΔ
  refine ⟨hK, ?_⟩
  apply LinearMap.ext
  intro f
  funext x
  let v := K V (H f)
  change P (fun z => commE S.toDomSeq U (Wf S U) h z (K U (H f))) x =
    P (fun z => commE S.toDomSeq V (Wf S V) h z v) x
  rw [hK]
  change piD (S.ef ⁻¹' ΩD) (fun z => commE S.toDomSeq U (Wf S U) h z v) x =
    piD (S.ef ⁻¹' ΩD) (fun z => commE S.toDomSeq V (Wf S V) h z v) x
  rw [piD_apply, piD_apply]
  split_ifs with hxR
  · by_cases hxQ : bc S.toDomSeq x ∈ ptsQ hM hR (q := q)
    · have hxD : x ∈ D := by
        rw [hD_eq]
        exact ⟨hxR, ptsQ_mem_cubeD hM hR hqt hme heM hM₃ hxQ rfl⟩
      have hsc : spec.toSeqDom.toDomSeq.sc x = S.toDomSeq.sc x :=
        sc_local_eq spec fun n => agree hR hme heM (by norm_num)
          (isWalkCube_of_InD hM hR hqt) x
          ((near_of_ptsQ hM hR hqt hM₃ hxQ rfl).trans
            (by push_cast; linarith [sM_pos (S := S) q.1])) n
      exact (commE_local spec U h hsc v).trans
        ((commE_piD T.toDomSeq T.toDomSeq U V (Wf T U) (Wf T V) D hΔ h hxD v).trans
          (commE_local spec V h hsc v).symm)
    · exact (dirichlet_scalar_commutator_vanish hM hR hD U q v x hxQ).trans
        (dirichlet_scalar_commutator_vanish hM hR hD V q v x hxQ).symm
  · rfl

set_option maxHeartbeats 2400000 in
-- The list of compressed factors uses the configuration only on the listed cubes.
/-- Agreement on the bonds of the union of fifth enlarged cubes
gives the same concrete scalar walk operator. -/
theorem scalar_dirichlet_walk_local_on_cubes (U V : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e)
    (hR₀ : 21 * S.L ≤ S.L ^ (e - m'))
    (hwide : WideDom S (S.ef ⁻¹' ΩD)) (q : Cube) (l : List Cube)
    (hUV : ∀ z ∈ q :: l, ∀ μ x, x ∈ tcube S z.1 (cubeC hM hR (q := z)) 5 →
      x + unit _ μ ∈ tcube S z.1 (cubeC hM hR (q := z)) 5 → U μ x = V μ x) :
    let H := hCDir (N := N) S hM hR hD
    let K := fun U q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    let Δ := fun U => DeltaS S.toDomSeq U (Wf S U)
    WalksG.walkTerm (Δ U) H (K U) q l = WalksG.walkTerm (Δ V) H (K V) q l := by
  classical
  dsimp only
  let H := hCDir (N := N) S hM hR hD
  let K := fun (U : Config N (SequenceAverages.N0 S)) q =>
    cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
  let Δ := fun (U : Config N (SequenceAverages.N0 S)) => DeltaS S.toDomSeq U (Wf S U)
  let P : Op := piD (S.ef ⁻¹' ΩD)
  let E := fun U q => P * (WalksG.Kp (Δ U) (H q) * K U q * H q)
  have hl (z : Cube) (hz : z ∈ q :: l) : K U z = K V z ∧ E U z = E V z :=
    scalar_dirichlet_factor_local hM hR hme heM hD U V hM₃ hm he hR₀ hwide z (hUV z hz)
  apply LinearMap.ext
  intro f
  rw [scalar_dirichlet_walk_apply_with_compression hM hR hme heM hD U,
    scalar_dirichlet_walk_apply_with_compression hM hR hme heM hD V]
  change (H q * K U q * H q) (WalksG.applyE (fun z w => E U z w) l f) =
    (H q * K V q * H q) (WalksG.applyE (fun z w => E V z w) l f)
  have hChain := applyE_eq_of_mem (fun z w => E U z w) (fun z w => E V z w) l f
    (fun z hz => congrArg (fun A : Op => fun w : Form => A w) (hl z (List.mem_cons_of_mem _ hz)).2)
  rw [(hl q List.mem_cons_self).1, hChain]

end CoreLean.WalkLocal
