module

public import CoreLean.RetainedVectorSchauder
public import CoreLean.WalkVectorDirichletLaplacianValue

@[expose] public section

/-! The component equations for the vector Schauder corollary. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SFBounds SequenceAverages SequenceOperators PairConcrete CompressedInverse
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "a" => (a0 S : ℂ)

/-- The mixed curvature part is covariant because each of its three
difference expressions is covariant. -/
theorem schauder_Kop_gauge (V : Config N (SequenceAverages.N0 S))
    (u : Fine → Matˣ) (v : Forms) :
    Kop a (V.gauge u) (AdF1 u v) = AdF1 u (Kop a V v) := by
  funext i x
  have he : AdF1 u v i = AdF0 u (v i) := rfl
  simp only [Kop, he, D1_gauge, Ds2_gauge, Ds1_gauge, Dfw_gauge, Lap_gauge,
    AdF0, AdF1, Ad_add, Ad_sub]

/-- The four lower-order terms, restricted to the same Lie space as
the compressed physical vector inverse. -/
def retainedVectorSchauderRemainder {G : GaugeGroup N} (hG : G.LieInput)
    (V : Config N (SequenceAverages.N0 S)) (D : Set Fine) (v : Forms) : Forms :=
  fun i x => piProj hG
    (vectorDirichletDP hG S V D v i x -
      (Kop a V v i x + hessOp' a hG V v i x + constraintOp S (fun _ => True) logM V 1 v i x))
-- Use the compressed inverse once and separate the four lower-order terms.
/-- On the retained bonds the physical vector Green response solves
the componentwise Laplacian equation. -/
theorem retained_vector_schauder_green_equation {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} (V : Config N (SequenceAverages.N0 S))
    (hInv : RetainedPropagatorInvertible hG ΩD V) (hV : ∀ i x, V i x ∈ G.complexified)
    (f : Forms) (hf : ∀ i x, f i x ∈ G.lieC)
    (i : Fin 4) (x : Fine) (hx : x ∈ bondsOf (S.ef ⁻¹' ΩD) i) :
    let D := S.ef ⁻¹' ΩD
    let v := GsD S hG (fun _ => True) logM V 1 D (aC_ne S) f
    Lap a V (v i) x = f i x + retainedVectorSchauderRemainder hG V D v i x := by
  intro D v
  let P := piF1 hG D
  let Δ := DeltaAD S hG (fun _ => True) logM V 1 D (aC_ne S)
  let lap := Lap a V (v i) x
  let K := Kop a V v i x
  let H := hessOp' a hG V v i x
  let Q := constraintOp S (fun _ => True) logM V 1 v i x
  let R := vectorDirichletDP hG S V D v i x
  have hv : P v = v := P_cinv (P := P) (T := Δ) (piF1_idem hG D) f
  have hUnit : IsUnit (ckern P Δ) := hInv.2.2
  have hCompressed : P (Δ v) = P f := P_T_cinv (piF1_idem hG D) hUnit f
  have hLie : piF0 hG Set.univ (v i) = v i := by
    have h := piF1_univ_piF1 hG D v
    rw [hv] at h
    funext z
    have hz := congrFun (congrFun h i) z
    simpa [piF0, piF1, bondsOf] using hz
  have hLap : piProj hG lap = lap := by
    dsimp only [lap]
    rw [Lap_scale' S, proj_smul, ← Lap_comm_pi S hG V hV, hLie]
  have hSource : piProj hG (Δ v i x) = f i x := by
    have he := congrFun (congrFun hCompressed i) x
    change (bondsOf D i).indicator (fun z => piProj hG (Δ v i z)) x =
      (bondsOf D i).indicator (fun z => piProj hG (f i z)) x at he
    simpa only [Set.indicator_of_mem (show x ∈ bondsOf D i from hx),
      RelativeAverage.piProj_self hG (hf i x)] using he
  have hOp := congrFun (congrFun (As_sub_Delta_retained hG S V hV D hv) i) x
  change Asop S hG V v i x - Δ v i x = R at hOp
  rw [Asop_eq_laplacian_add_curvature] at hOp
  change lap + K + H + Q - Δ v i x = R at hOp
  have projSub (B C : Mat) : piProj hG (B - C) = piProj hG B - piProj hG C := by
    simp [piProj, map_sub]
  have h := congrArg (piProj hG) hOp
  simp only [projSub, proj_add, hLap, hSource] at h
  change lap = f i x + piProj hG (R - (K + H + Q))
  simp only [projSub, proj_add]
  calc
    _ = (lap + piProj hG K + piProj hG H + piProj hG Q - f i x) +
        (f i x - piProj hG K - piProj hG H - piProj hG Q) := by abel
    _ = _ := by rw [h]; abel

/-- The equation after a gauge change, for an actual single backward
source difference on the torus. -/
theorem retained_vector_schauder_gauged_equation {G : GaugeGroup N} (hG : G.LieInput)
    (V : Config N (SequenceAverages.N0 S))
    (hInv : RetainedPropagatorInvertible hG Set.univ V) (hV : ∀ i x, V i x ∈ G.complexified)
    (J : Forms) (hJ : ∀ i x, J i x ∈ G.lieC) (u : Fine → Matˣ) (κ i : Fin 4) (x : Fine) :
    let D := S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))
    let v := GsD S hG (fun _ => True) logM V 1 D (aC_ne S) (vectorSignedDiff false a V κ J)
    Lap a (V.gauge u) (AdF0 u (v i)) x =
      Dbw a (V.gauge u) κ (AdF0 u (J i)) x +
        AdF0 u (retainedVectorSchauderRemainder hG V D v i) x := by
  intro D v
  have hDiff (j : Fin 4) (z : Fine) : Dbw a V κ (J j) z ∈ G.lieC := by
    let M := G.lieCSubmodule hG
    exact M.smul_mem _ (M.sub_mem
      (GaugeGroup.Ad_mem_lieC hG (G.complexified.inv_mem (hV κ _)) (hJ j _)) (hJ j z))
  have hSource (j : Fin 4) : vectorSignedDiff false a V κ J j = Dbw a V κ (J j) := by
    funext z
    rw [vectorSignedDiff_apply]
    rfl
  have hf (j : Fin 4) (z : Fine) : vectorSignedDiff false a V κ J j z ∈ G.lieC := by
    rw [hSource j]
    exact hDiff j z
  have h := retained_vector_schauder_green_equation hG V hInv hV _ hf i x
    (by simp [bondsOf])
  rw [hSource] at h
  rw [Lap_gauge, Dbw_gauge]
  change Ad (u x) (Lap a V (v i) x) =
    Ad (u x) (Dbw a V κ (J i) x) + Ad (u x) (retainedVectorSchauderRemainder hG V D v i x)
  rw [h, Ad_add]

/-- The remainder is bounded by the sum of the four physical terms. -/
theorem retained_vector_schauder_remainder_norm_le {G : GaugeGroup N} (hG : G.LieInput)
    (V : Config N (SequenceAverages.N0 S)) (D : Set Fine) (v : Forms) (i : Fin 4) (x : Fine) :
    ‖retainedVectorSchauderRemainder hG V D v i x‖ ≤ Real.sqrt N *
      (‖Kop a V v i x‖ + ‖hessOp' a hG V v i x‖ + ‖vectorDirichletDP hG S V D v i x‖ +
        ‖constraintOp S (fun _ => True) logM V 1 v i x‖) := by
  let K := Kop a V v i x
  let H := hessOp' a hG V v i x
  let R := vectorDirichletDP hG S V D v i x
  let Q := constraintOp S (fun _ => True) logM V 1 v i x
  change ‖piProj hG (R - (K + H + Q))‖ ≤ Real.sqrt N * (‖K‖ + ‖H‖ + ‖R‖ + ‖Q‖)
  refine (opNorm_proj_le hG _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  linarith only [norm_sub_le R (K + H + Q), norm_add_le (K + H) Q, norm_add_le K H]

end

end CoreLean.WalkLocal
