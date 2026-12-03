import CoreLean.WalkVectorDirichlet
import CoreLean.WalkVFacTDecomp
import CoreLean.WalkGSeriesVec

/-! Vector remainder factors on a wide Dirichlet domain. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SFBounds CompressedInverse SequenceOperators
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The divergence of a retained bond form is supported on the retained
sites. For links in the complexified group it also takes values in the
complexified Lie algebra. -/
theorem Ds1L_piF1_fixed (T : SeqDom) (U : Config N (SequenceAverages.N0 T))
    (hU : ∀ μ x, U μ x ∈ G.complexified) (a : ℂ)
    (D : Set (Site (SequenceAverages.N0 T))) {v : Form1 N (SequenceAverages.N0 T)}
    (hv : piF1 hG D v = v) :
    piF0 hG D (Ds1L a U v) = Ds1L a U v := by
  classical
  have hLie : piF1 hG Set.univ v = v := by
    have h := piF1_univ_piF1 hG D v
    rwa [hv] at h
  have h := Ds1L_scale_pi T hG U hU a v
  rw [hLie] at h
  funext x
  change D.indicator (fun z => piProj hG (Ds1L a U v z)) x = Ds1L a U v x
  by_cases hx : x ∈ D
  · rw [Set.indicator_of_mem hx]
    have hh := congrFun h x
    change (Set.univ : Set (Site (SequenceAverages.N0 T))).indicator
      (fun z => piProj hG (Ds1L a U v z)) x = _ at hh
    rwa [Set.indicator_of_mem (Set.mem_univ x)] at hh
  · rw [Set.indicator_of_notMem hx]
    apply Eq.symm
    change Ds1 a U v x = 0
    unfold Ds1
    refine Finset.sum_eq_zero fun μ _ => ?_
    have hvz (z : Site (SequenceAverages.N0 T)) (hz : z ∉ bondsOf D μ) : v μ z = 0 := by
      rw [← congrFun (congrFun hv μ) z]
      change (bondsOf D μ).indicator (fun t => piProj hG (v μ t)) z = (0 : Mat)
      exact Set.indicator_of_notMem hz _
    have hx₀ : x ∉ bondsOf D μ := fun hh => hx hh.1
    have hx₁ : x - unit _ μ ∉ bondsOf D μ := fun hh => hx (by
      simpa only [sub_add_cancel] using hh.2)
    simp [Dbw, hvz _ hx₀, hvz _ hx₁, Ad]

/-- The (DP_DD^*) term formed with the projection of a Dirichlet domain. -/
noncomputable def vectorDirichletDP (T : SeqDom) (U : Config N (SequenceAverages.N0 T))
    (D : Set (Site (SequenceAverages.N0 T))) :
    Module.End ℂ (Form1 N (SequenceAverages.N0 T)) :=
  D0L ((SequenceAverages.a0 T : ℝ) : ℂ) U ∘ₗ
    PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D ∘ₗ
    Ds1L ((SequenceAverages.a0 T : ℝ) : ℂ) U

/-- The correction from the full elliptic operator to the constrained
operator on a retained bond form is (DP_DD^*). -/
theorem As_sub_Delta_retained (T : SeqDom) (U : Config N (SequenceAverages.N0 T))
    (hU : ∀ μ x, U μ x ∈ G.complexified) (D : Set (Site (SequenceAverages.N0 T)))
    {v : Form1 N (SequenceAverages.N0 T)} (hv : piF1 hG D v = v) :
    (Asop T hG U - DeltaAD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne')) v =
      vectorDirichletDP hG T U D v := by
  rw [As_sub_Delta T hG U D]
  simp only [vectorDirichletDP, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
    one_apply_eq_self, Ds1L_piF1_fixed hG T U hU _ D hv, sub_self, zero_add]

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Forms" => Form1 N (SequenceAverages.N0 S)

lemma vectorCubeProjectionPart_active (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := scalarCubeDir (S := S) hM hR hme heM hD q
    vectorCubeProjectionPart hM hR hme heM hD hG U q = Asop T hG U -
      DeltaAD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne') := by
  classical
  dsimp only [vectorCubeProjectionPart]
  simp only [ite_eq_left hq]
  congr 1
  · exact dite_eq_left hq
  · exact dite_eq_left hq

set_option maxHeartbeats 1200000 in
-- The original and clipped operators share the fine lattice by reduction.
/-- The vector factor on the clipped cube splits into the elliptic
commutator, the projection difference and the local projection
commutator. The identity is for the actual retained local inverse. -/
theorem vector_factor_dirichlet (U : Config N (SequenceAverages.N0 S))
    (hU : ∀ μ x, U μ x ∈ G.complexified) (q : (WalkBridge.toScales S hM hR).Idx)
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (J : Forms) :
    let D := S.ef ⁻¹' ΩD
    let C := scalarCubeDir (S := S) hM hR hme heM hD q
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
    let A := Asop S hG U
    let H : Module.End ℂ Forms := HL (hWDir S hM hR hD q)
    let V := vectorCubeGreen hM hR hme heM hD hG U q (H J)
    let P := vectorDirichletDP hG S U D
    let Q : Module.End ℂ Forms := vectorDirichletDP hG T U C
    WalkIdentities.Wfac A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U q) H V =
      (H (A V) - A (H V)) + (P - Q) (H V) + (Q (H V) - H (Q V)) := by
  classical
  dsimp only
  let D := S.ef ⁻¹' ΩD
  let C := scalarCubeDir (S := S) hM hR hme heM hD q
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let A := Asop S hG U
  let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  let H : Module.End ℂ Forms := HL (hWDir S hM hR hD q)
  let V := vectorCubeGreen hM hR hme heM hD hG U q (H J)
  let P := vectorDirichletDP hG S U D
  let Q : Module.End ℂ Forms := vectorDirichletDP hG T U C
  let Qf := vectorCubeProjectionPart hM hR hme heM hD hG U q
  change WalkIdentities.Wfac A (A - Δ) Qf H V =
    (H (A V) - A (H V)) + (P - Q) (H V) + (Q (H V) - H (Q V))
  have hC : C ⊆ D := by
    change scalarCubeDir hM hR hme heM hD q ⊆ _
    rw [scalarCubeDir, dite_eq_left hq]
    exact Set.inter_subset_left
  have hvC : piF1 hG C V = V := P_cinv (piF1_idem hG C) (H J)
  have hvD : piF1 hG D V = V := by
    have hh := LinearMap.congr_fun (piF1_nested hG hC).1 V
    change piF1 hG D (piF1 hG C V) = piF1 hG C V at hh
    rwa [hvC] at hh
  have hhvD : piF1 hG D (H V) = H V := by
    change piF1 hG D (HL _ V) = _
    rw [piF1_hmul, hvD]
  have hP : (A - Δ) (H V) = P (H V) := As_sub_Delta_retained hG S U hU D hhvD
  have hQ : Qf V = Q V := by
    have he : Qf = Asop T hG U - DeltaAD T hG (fun _ => True)
        (fun W => LogM (W : Mat)) U 1 C
          (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne') :=
      vectorCubeProjectionPart_active hG hM hR hme heM hD U q hq
    rw [he]
    exact As_sub_Delta_retained hG T U hU C hvC
  unfold WalkIdentities.Wfac
  rw [LinearMap.sub_apply] at hP
  simp only [LinearMap.add_apply, LinearMap.sub_apply, mul_apply_eq_comp]
  rw [hP, hQ]
  abel

/-- The transposed vector factor before the external projections. -/
noncomputable def vectorDirichletFactorT (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) : Module.End ℂ Forms :=
  let D := S.ef ⁻¹' ΩD
  let A := Asop S hG U
  let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  let H : Module.End ℂ Forms := HL (hWDir S hM hR hD q)
  H * vectorCubeGreen hM hR hme heM hD hG U q *
    (-(H * A - A * H) + H * (A - Δ) -
      vectorCubeProjectionPart hM hR hme heM hD hG U q * H)

set_option maxHeartbeats 1600000 in
-- The local projection and the Green operator have dependent domain indices.
/-- The transposed formula on retained input bonds. The extra local
compression term vanishes after the local inverse reads the source. -/
theorem vector_factor_transposed_dirichlet (U : Config N (SequenceAverages.N0 S))
    (hU : ∀ μ x, U μ x ∈ G.complexified) (q : (WalkBridge.toScales S hM hR).Idx)
    (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (u : Forms) (hu : piF1 hG (S.ef ⁻¹' ΩD) u = u) :
    let D := S.ef ⁻¹' ΩD
    let C := scalarCubeDir (S := S) hM hR hme heM hD q
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let A := Asop S hG U
    let H : Module.End ℂ Forms := HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U q
    let P := vectorDirichletDP hG S U D
    let Q : Module.End ℂ Forms := vectorDirichletDP hG T U C
    vectorDirichletFactorT hG hM hR hme heM hD U q u =
      H (F (-(H (A u) - A (H u)) + H (P u) - Q (H u))) := by
  classical
  dsimp only
  let D := S.ef ⁻¹' ΩD
  let C := scalarCubeDir (S := S) hM hR hme heM hD q
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let A := Asop S hG U
  let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  let H : Module.End ℂ Forms := HL (hWDir S hM hR hD q)
  let F := vectorCubeGreen hM hR hme heM hD hG U q
  let P := vectorDirichletDP hG S U D
  let Q : Module.End ℂ Forms := vectorDirichletDP hG T U C
  let Qf := vectorCubeProjectionPart hM hR hme heM hD hG U q
  let a : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
  let corr := D0L a U ((1 - piF0 hG C) (Ds1L a U (H u)))
  have hu' : piF1 hG Set.univ u = u := by
    have hh := piF1_univ_piF1 hG D u
    rwa [hu] at hh
  have hHu : piF1 hG Set.univ (H u) = H u := by
    change piF1 hG Set.univ (HL _ u) = _
    rw [piF1_hmul, hu']
  have hglob : (A - Δ) u = P u := As_sub_Delta_retained hG S U hU D hu
  have hloc : Qf (H u) = Q (H u) + corr := by
    have he : Qf = Asop T hG U - DeltaAD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne') :=
      vectorCubeProjectionPart_active hG hM hR hme heM hD U q hq
    rw [he, As_sub_Delta T hG U C]
    let w := Ds1L a U (H u)
    let p : Module.End ℂ (Form0 N (SequenceAverages.N0 S)) :=
      PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
    change D0L a U (((1 - piF0 hG C) + p) w) =
      D0L a U (p w) + D0L a U ((1 - piF0 hG C) w)
    rw [LinearMap.add_apply, map_add, add_comm]
  have hcorr : F corr = 0 := by
    have hread : F (piF1 hG C corr) = F corr := cinv_P (piF1_idem hG C) corr
    have hzero : piF1 hG C corr = 0 := piD_D0L_one_sub S hG U hU a C hHu
    rw [← hread, hzero, map_zero]
  change H (F (-(H (A u) - A (H u)) + H ((A - Δ) u) - Qf (H u))) =
    H (F (-(H (A u) - A (H u)) + H (P u) - Q (H u)))
  rw [hglob, hloc, sub_add_eq_sub_sub, map_sub, hcorr, sub_zero]

end WalkLocal
end CoreLean
