module

public import CoreLean.WalkBlockDirichlet

@[expose] public section

/-! The scalar Green difference for the given and clipped local Dirichlet
domains. -/

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox
  WalkBridge PartitionUnity CompressedInverse
open scoped Matrix.Norms.L2Operator

private theorem resolvent_on_nested_domains {V : Type*} [AddCommGroup V] [Module ℂ V]
    (P Q A Al : Module.End ℂ V) (hP : ∀ f, P (P f) = P f) (hQ : ∀ f, Q (Q f) = Q f)
    (hPQ : P * Q = Q) (hA : IsUnit (ckern P A)) (hAl : IsUnit (ckern Q Al)) :
    cinv P A * Q - cinv Q Al = -(cinv P A * (P * A - Q * Al) * cinv Q Al) := by
  let G := cinv P A
  let Gq := cinv Q Al
  change G * Q - Gq = -(G * (P * A - Q * Al) * Gq)
  have hGP : G * P = G := LinearMap.ext (cinv_P hP)
  have hQGq : Q * Gq = Gq := LinearMap.ext (P_cinv hQ)
  have hGAP : G * A * P = P := LinearMap.ext (cinv_T_P hP hA)
  have hQAl : Q * Al * Gq = Q := LinearMap.ext (P_T_cinv hQ hAl)
  have hPGq : P * Gq = Gq := by
    calc P * Gq = P * (Q * Gq) := congrArg (P * ·) hQGq.symm
      _ = (P * Q) * Gq := (mul_assoc P Q Gq).symm
      _ = Gq := by rw [hPQ, hQGq]
  have hGAGq : G * (P * A) * Gq = Gq := by
    calc G * (P * A) * Gq = (G * P) * A * Gq := by noncomm_ring
      _ = (G * A * P) * Gq := by rw [hGP, mul_assoc (G * A) P, hPGq]
      _ = Gq := by rw [hGAP, hPGq]
  have hGAlGq : G * (Q * Al) * Gq = G * Q := by rw [mul_assoc G, hQAl]
  rw [mul_sub, sub_mul, hGAGq, hGAlGq, neg_sub]

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Op" => Module.End ℂ (Fine → Mat)
-- Both sequences have the same averaging scale and scalar stencil near the cube.
/-- The difference of the two compressed scalar operators vanishes at
sites near the retained cube, including exterior sites where both
spatial projections vanish. -/
theorem block_scalar_defect_vanish_near (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (f : Fine → Mat) (x : Fine)
    (hx : dist (S.ef x) (cubeC (S := S) hM hR (q := q)) ≤ 3 * sM S q.1) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := S.ef ⁻¹' ΩD
    let C := scalarCubeDir (S := S) hM hR hme heM hD q
    let A := DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) U 1
    let Al : Op := DeltaP T (fun _ => True) (fun W => LogM (W : Mat)) U 1
    (piF0 hG D * A - piF0 hG C * Al) f x = 0 := by
  classical
  dsimp only
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let D := S.ef ⁻¹' ΩD
  let C := scalarCubeDir (S := S) hM hR hme heM hD q
  let A : Op := DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) U 1
  let Al : Op := DeltaP T (fun _ => True) (fun W => LogM (W : Mat)) U 1
  have hC : C = D ∩ cubeD (S := S) hM hR hqt hme heM := by
    simp only [C, scalarCubeDir, D, dite_eq_left hq, cubeD, hqt] <;> rfl
  change D.indicator (fun y => piProj hG (A f y)) x -
    C.indicator (fun y => piProj hG (Al f y)) x = 0
  by_cases hxD : x ∈ D
  · have hxC : x ∈ C := by
      rw [hC]
      refine ⟨hxD, ?_⟩
      have hp := sM_pos (S := S) q.1
      have hn : 0 ≤ 2 * ((S.L ^ e : ℕ) : ℝ) *
          ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i :=
        mul_nonneg (by positivity)
          (Finset.sum_nonneg fun i _ => (sp_pos (k := S.k) S.Lpos i).le)
      change dist (S.ef x) (cubeC (S := S) hM hR (q := q)) ≤
        (5 + ((0 : ℕ) : ℝ)) * sM S q.1 +
          2 * ((S.L ^ e : ℕ) : ℝ) * ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i
      rw [Nat.cast_zero, add_zero]
      linarith only [hx, hp, hn]
    rw [Set.indicator_of_mem hxD, Set.indicator_of_mem hxC]
    have hsc := sc_near_eq hM hR hqt hme heM hx
    have hd := DeltaS_local_eq (cubeLoc hM hR hme heM (r := 0) hqt) U f hsc
    let a : ℂ := (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2)⁻¹
    have hA : A f x = a • DeltaS S.toDomSeq U (Wf S U) f x := by
      have h := LinearMap.congr_fun (DeltaP_eq S U) f
      exact congrFun h x
    have hAl : Al f x = a • DeltaS T.toDomSeq U (Wf T U) f x := by
      have h := LinearMap.congr_fun (DeltaP_eq T U) f
      exact congrFun h x
    rw [hA, hAl, hd, sub_self]
  · have hxC : x ∉ C := fun h => hxD (hC ▸ h).1
    rw [Set.indicator_of_notMem hxD, Set.indicator_of_notMem hxC, sub_self]

/-- The defect vanishes within two large-block spacings of the centre. -/
theorem block_scalar_defect_vanish (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (f : Fine → Mat) (x : Fine)
    (hx : dist (S.ef x) (cubeC (S := S) hM hR (q := q)) ≤ 2 * sM S q.1) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := S.ef ⁻¹' ΩD
    let C := scalarCubeDir (S := S) hM hR hme heM hD q
    let A := DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) U 1
    let Al : Op := DeltaP T (fun _ => True) (fun W => LogM (W : Mat)) U 1
    (piF0 hG D * A - piF0 hG C * Al) f x = 0 := by
  have hs := sM_pos (S := S) q.1
  exact block_scalar_defect_vanish_near hM hR hme heM hD hG U q hq f x (by linarith)
-- The scalar operators and both projections act on the common fine sites.
/-- The resolvent difference on sources in the clipped domain, for the
actual scalar Green operators of the block kernels. -/
theorem block_green_clip_difference (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := S.ef ⁻¹' ΩD
    let C := scalarCubeDir (S := S) hM hR hme heM hD q
    let P : Op := piF0 hG D
    let Q : Op := piF0 hG C
    let A := DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) U 1
    let Al : Op := DeltaP T (fun _ => True) (fun W => LogM (W : Mat)) U 1
    let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    let Fl : Op := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
    IsUnit (ckern P A) → IsUnit (ckern Q Al) →
      F * Q - Fl = -(F * (P * A - Q * Al) * Fl) := by
  classical
  dsimp only
  let D := S.ef ⁻¹' ΩD
  let C := scalarCubeDir (S := S) hM hR hme heM hD q
  let P : Op := piF0 hG D
  let Q : Op := piF0 hG C
  have hCD : C ⊆ D := by
    dsimp only [C, scalarCubeDir]
    simp only [dite_eq_left hq]
    exact Set.inter_subset_left
  have hPQ : P * Q = Q := by
    refine LinearMap.ext fun f => funext fun x => ?_
    change D.indicator (fun y => piProj hG (Q f y)) x = Q f x
    by_cases hx : x ∈ C
    · rw [Set.indicator_of_mem (hCD hx)]
      change piProj hG (C.indicator (fun y => piProj hG (f y)) x) =
        C.indicator (fun y => piProj hG (f y)) x
      rw [Set.indicator_of_mem hx, piProj_idem]
    · have h0 : Q f x = 0 := by
        change C.indicator (fun y => piProj hG (f y)) x = (0 : Mat)
        exact Set.indicator_of_notMem hx _
      have hz : piProj hG (0 : Mat) = 0 := by simpa using proj_smul hG (0 : ℂ) (0 : Mat)
      by_cases h : x ∈ D
      · rw [Set.indicator_of_mem h, h0, hz]
      · rw [Set.indicator_of_notMem h, h0]
  exact resolvent_on_nested_domains P Q _ _ (piF0_idem hG D) (piF0_idem hG C) hPQ

end WalkLocal
end CoreLean
