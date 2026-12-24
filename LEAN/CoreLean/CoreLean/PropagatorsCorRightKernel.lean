module

public import CoreLean.PropagatorsCorProjection
public import CoreLean.PropagatorsCorTraceTranspose
public import CoreLean.SequenceSymmetry

@[expose] public section

/-! The right kernel of the scalar Dirichlet projection product. -/

namespace CoreLean.WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat
local notation "Op" => Module.End ℂ Form
local notation "a" => SequenceAverages.a0 S

/-- The right kernel of the projection product, with the fine volume divided out. -/
noncomputable def projectionRightKernel {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) (D : Set Fine) (R : Op) (p : Bp S) (x : Fine) :
    Mat →ₗ[ℂ] Mat :=
  let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
  let ev : Form →ₗ[ℂ] Mat := LinearMap.proj p.1
  (((a ^ (-4 : ℤ) : ℝ) : ℂ)) • (ev.comp ((Qd S U * F * R).comp
    (LinearMap.single ℂ (fun _ : Fine => Mat) x)))

theorem projectionRightKernel_apply {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) (D : Set Fine) (R : Op) (p : Bp S) (x : Fine) (Z : Mat) :
    projectionRightKernel hG U D R p x Z =
      ((a ^ (-4 : ℤ) : ℝ) : ℂ) •
        Qd S U (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D (R (Pi.single x Z))) p.1 :=
  rfl

/-- The physical forward and backward differences are transposes in the fine pairing. -/
theorem physicalScalarDifference_trace_transpose
    (U : Config N (SequenceAverages.N0 S)) (b : Bool) (κ : Fin 4) (f g : Form) :
    pairForm0 (a : ℂ) f (physicalScalarDifference S U b κ g) =
      pairForm0 (a : ℂ) (physicalScalarDifference S U (!b) κ f) g := by
  rw [physicalScalarDifference_apply, physicalScalarDifference_apply]
  cases b
  · exact (pair0_Dfw (a : ℂ) U κ f g).symm
  · change pairForm0 (a : ℂ) f (Dfw (a : ℂ) U κ g) =
      pairForm0 (a : ℂ) (Dbw (a : ℂ) U κ f) g
    rw [SequenceSymmetry.pairForm0_symm (a : ℂ) f,
      show pairForm0 (a : ℂ) (Dfw (a : ℂ) U κ g) f =
        pairForm0 (a : ℂ) g (Dbw (a : ℂ) U κ f) from pair0_Dfw (a : ℂ) U κ g f]
    exact SequenceSymmetry.pairForm0_symm _ _ _

private theorem block_average_mem_lieC {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) (p : Bp S) (f : Form) (hf : ∀ x, f x ∈ G.lieC)
    (hW : ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1, Wf S U p.1 x ∈ G.complexified) :
    Qd S U f p.1 ∈ G.lieC := by
  have hval : Qd S U f p.1 = avgW S.toDomSeq (Wf S U) p.1 f := by
    change extB S (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U f) p.1 = _
    rw [extB, dite_eq_left p.2, Qpseq_eq, ptOfBP_toBP S p.1 p.2]
  rw [hval, avgW]
  let M := GaugeGroup.lieCSubmodule hG
  obtain ⟨hlat, hjk, -⟩ := detB_facts S p.2
  apply M.smul_mem
  refine M.sum_mem fun z hz => ?_
  exact GaugeGroup.Ad_mem_lieC hG (hW _ (phi_mem (S := S.toDomSeq) _ hjk hlat hz)) (hf _)

theorem projectionRightKernel_mem_lieC {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) (D : Set Fine) (R : Op) (p : Bp S) (x : Fine) (Z : Mat)
    (hW : ∀ z ∈ Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1, Wf S U p.1 z ∈ G.complexified) :
    projectionRightKernel hG U D R p x Z ∈ G.lieC := by
  rw [projectionRightKernel_apply]
  apply (GaugeGroup.lieCSubmodule hG).smul_mem
  apply block_average_mem_lieC hG U p _ _ hW
  intro z
  let v := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D (R (Pi.single x Z))
  have hv : piF0 hG D v = v := (Gp_supp S hG U 1 D _ _ _).1
  change v z ∈ G.lieC
  rw [← hv]
  change D.indicator (fun x => piProj hG (v x)) z ∈ G.lieC
  by_cases hz : z ∈ D
  · rw [Set.indicator_of_mem hz]
    exact proj_mem hG _
  · rw [Set.indicator_of_notMem hz]
    exact (GaugeGroup.lieCSubmodule hG).zero_mem

/-- A bound on the left kernel gives a bound on its weighted trace
transpose with the factor `N`. -/
theorem projectionRightKernel_norm_le_of_left
    {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) (D : Set Fine)
    (hcomm : ∀ f, piF0 hG Set.univ (DeltaS S.toDomSeq U (Wf S U) f) =
      DeltaS S.toDomSeq U (Wf S U) (piF0 hG Set.univ f))
    (hK : IsUnit (ckern (piD D) (DeltaS S.toDomSeq U (Wf S U))))
    (L R : Op) (hLR : ∀ u v : Form, pairForm0 (a : ℂ) u (R v) = pairForm0 (a : ℂ) (L u) v)
    (p : Bp S) (x : Fine)
    (hW : ∀ z ∈ Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1, Wf S U p.1 z ∈ G.complexified)
    {C : ℝ} (hC : 0 ≤ C)
    (hLeft : ∀ W ∈ G.lieC, ‖projectionLeftKernel hG U D L x p W‖ ≤ C * ‖W‖)
    (Z : Mat) (hZ : Z ∈ G.lieC) :
    ‖projectionRightKernel hG U D R p x Z‖ ≤ (N : ℝ) * C * ‖Z‖ := by
  apply trace_transpose_lieC_norm_le (G := G) (projectionLeftKernel hG U D L x p)
    (projectionRightKernel hG U D R p x) hC _ hLeft Z hZ
      (projectionRightKernel_mem_lieC hG U D R p x Z hW)
  intro W _ Z _
  rw [projectionLeftKernel_apply, projectionRightKernel_apply]
  exact retained_projection_trace_pair hG U D hcomm hK L R hLR p x W Z
-- The transpose switches the signed differences and keeps the physical block weights.
/-- The concrete right projection kernel at order zero and at either
signed first difference, in the physical units of clause (vii). -/
theorem retained_projection_right_kernel_bounds
    {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ}
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM) (hM₃ : 3 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : WalkBridge.GridDirichlet S hM hR ΩD)
    {δ B_sf B C_w : ℝ} (hC_w : 0 ≤ C_w) (hB_sf : 0 ≤ B_sf) (hB : 0 ≤ B)
    (hseries : RetainedWalkSeriesClaims S.L S hG hM hR hme heM hD U δ B_sf C_w)
    (hpoint : ScalarWalkPlainPointwiseClaims hM hR hme heM hD U C_w B_sf B (δ / 2))
    (hU : ∀ μ x, U μ x ∈ G.complexified)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S U y x ∈ G.complexified)
    (hWnorm : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hK : IsUnit (ckern (piD (S.ef ⁻¹' ΩD)) (DeltaS S.toDomSeq U (Wf S U))))
    (y p : Bp S) (Z : Mat) (hZ : Z ∈ G.lieC) {x : Fine}
    (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1) :
    let D := S.ef ⁻¹' ΩD
    let weight := (a * aB S p) ^ (-4 : ℤ) * Real.exp (-(δ / 2 * dB S y p))
    ‖projectionRightKernel hG U D 1 p x Z‖ ≤
      (N : ℝ) * (2 * (96 * B_sf) * (a * aB S y) ^ 2 * weight) * ‖Z‖ ∧
    (∀ b κ, ‖projectionRightKernel hG U D (physicalScalarDifference S U b κ) p x Z‖ ≤
      (N : ℝ) * (2 * (96 * B) * (a * aB S y) * weight) * ‖Z‖) := by
  intro D weight
  have hcomm := DeltaS_comm_pi S hG U (Wf S U) (fun μ x Z => proj_Ad hG (hU μ x) Z)
    (fun y hy x hx Z => proj_Ad hG (hW y hy x hx) Z)
  have ha : 0 < a := SequenceAverages.a0_pos S
  have hpy := aB_pos S y
  have hw : 0 ≤ weight := mul_nonneg (zpow_nonneg (mul_pos ha (aB_pos S p)).le _) (Real.exp_pos _).le
  have hLeft (W : Mat) (hW' : W ∈ G.lieC) :=
    retained_projection_left_kernel_bounds hG U hM hR hme heM hM₃ hD hC_w hB_sf hB
      hseries hpoint hU hW hWnorm hK y p W hW' hx
  refine ⟨?_, fun b κ => ?_⟩
  · exact projectionRightKernel_norm_le_of_left hG U D hcomm hK 1 1 (fun _ _ => rfl) p x (hW p.1 p.2)
      (by positivity) (fun W hW' => (hLeft W hW').1) Z hZ
  · exact projectionRightKernel_norm_le_of_left hG U D hcomm hK
      (physicalScalarDifference S U (!b) κ) (physicalScalarDifference S U b κ)
      (physicalScalarDifference_trace_transpose U b κ) p x (hW p.1 p.2)
      (by positivity) (fun W hW' => (hLeft W hW').2 (!b) κ) Z hZ

end CoreLean.WalkLocal
