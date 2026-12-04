import CoreLean.WalkBlockDirichletMiddle
import CoreLean.WalkScalarDirichletPropagatorBounds

/-! Kernels of the concrete Dirichlet projection in the physical pairing. -/

namespace CoreLean.WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat
local notation "Op" => Module.End ℂ Form
local notation "a" => SequenceAverages.a0 S

set_option maxHeartbeats 1800000 in
-- The scalar bridge removes the projection by commuting it to the input.
/-- On Lie-algebra-valued sources the physical scalar inverse is the
fine-lattice inverse times the square of the fine spacing. -/
theorem physical_Gp_apply_lieC {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) (D : Set Fine)
    (hU : ∀ μ x, U μ x ∈ G.complexified)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S U y x ∈ G.complexified)
    (hK : IsUnit (ckern (piD D) (DeltaS S.toDomSeq U (Wf S U))))
    (f : Form) (hf : ∀ x, f x ∈ G.lieC) :
    Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D f =
      ((a : ℂ) ^ 2) • Gp' S.toDomSeq U (Wf S U) D f := by
  let π : Op := piF0 hG Set.univ
  let P : Op := piD D
  let Δ := DeltaS S.toDomSeq U (Wf S U)
  have hπΔ : ∀ g : Form, π (Δ g) = Δ (π g) :=
    DeltaS_comm_pi S hG U (Wf S U) (fun μ x Z => proj_Ad hG (hU μ x) Z)
      (fun y hy x hx Z => proj_Ad hG (hW y hy x hx) Z)
  have hπP (g : Form) : π (P g) = P (π g) := by
    funext x
    by_cases hx : x ∈ D
    · simp [π, P, piF0, piD_apply, hx]
    · have h0 : piProj hG (0 : Mat) = 0 := by
        simpa using proj_smul hG (0 : ℂ) (0 : Mat)
      simp [π, P, piF0, piD_apply, hx, h0]
  have hπf : π f = f := by
    funext x
    change Set.univ.indicator (fun z => piProj hG (f z)) x = f x
    rw [Set.indicator_of_mem (Set.mem_univ x), RelativeAverage.piProj_self hG (hf x)]
  rw [Gp_eq S hG U D hπΔ hK]
  change (a : ℂ) ^ 2 • π (cinv P Δ f) = (a : ℂ) ^ 2 • cinv P Δ f
  rw [commute_cinv π P Δ hπP hπΔ hK, hπf]

/-- A signed scalar difference at the physical spacing. -/
noncomputable def physicalScalarDifference (S : SeqDom)
    (U : Config N (SequenceAverages.N0 S)) (b : Bool) (κ : Fin 4) :
    Module.End ℂ (Site (SequenceAverages.N0 S) → Mat) :=
  ((SequenceAverages.a0 S : ℂ)⁻¹) • DdL b U κ

omit [NeZero N] in
theorem physicalScalarDifference_apply (U : Config N (SequenceAverages.N0 S))
    (b : Bool) (κ : Fin 4) (f : Form) :
    physicalScalarDifference S U b κ f =
      if b then Dfw (a : ℂ) U κ f else Dbw (a : ℂ) U κ f := by
  cases b <;> funext x <;>
    simp [physicalScalarDifference, DdL_apply, Dd, Dfw, Dbw, Pi.smul_apply]

/-- A physical difference of the scalar inverse contributes one net
power of the fine spacing on Lie-algebra-valued sources. -/
theorem physical_Gp_difference_apply_lieC {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) (D : Set Fine)
    (hU : ∀ μ x, U μ x ∈ G.complexified)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S U y x ∈ G.complexified)
    (hK : IsUnit (ckern (piD D) (DeltaS S.toDomSeq U (Wf S U))))
    (f : Form) (hf : ∀ x, f x ∈ G.lieC) (b : Bool) (κ : Fin 4) :
    physicalScalarDifference S U b κ (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D f) =
      (a : ℂ) • Dd b U κ (Gp' S.toDomSeq U (Wf S U) D f) := by
  rw [physical_Gp_apply_lieC hG U D hU hW hK f hf]
  let u := Gp' S.toDomSeq U (Wf S U) D f
  change (a : ℂ)⁻¹ • DdL b U κ ((a : ℂ) ^ 2 • u) = (a : ℂ) • DdL b U κ u
  have ha : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  rw [map_smul, smul_smul, show (a : ℂ)⁻¹ * (a : ℂ) ^ 2 = a by field_simp [ha]]

/-- The left kernel of the projection product, with the input block
measure divided out. -/
noncomputable def projectionLeftKernel {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) (D : Set Fine) (L : Op) (x : Fine) (p : Bp S) :
    Mat →ₗ[ℂ] Mat :=
  let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
  let ev : Form →ₗ[ℂ] Mat := LinearMap.proj x
  let weight : ℝ := (a * aB S p) ^ (-4 : ℤ)
  (weight : ℂ) • (ev.comp ((L * F * Qsd S U).comp
    (LinearMap.single ℂ (fun _ : Fine => Mat) p.1)))

omit [NeZero N] in
theorem projectionLeftKernel_apply {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) (D : Set Fine) (L : Op) (x : Fine) (p : Bp S) (Z : Mat) :
    projectionLeftKernel hG U D L x p Z =
      (((a * aB S p) ^ (-4 : ℤ) : ℝ) : ℂ) •
        L (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D (Qsd S U (Pi.single p.1 Z))) x :=
  rfl

/-- The left kernel reconstructs the operator in the physical block measure. -/
theorem projectionLeftKernel_sum {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) (D : Set Fine) (L : Op) (x : Fine) (f : Form) :
    L (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D (Qsd S U f)) x =
      ∑ p : Bp S, ((a * aB S p : ℝ) : ℂ) ^ 4 • projectionLeftKernel hG U D L x p (f p.1) := by
  classical
  rw [block_transpose_sum_single, map_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [projectionLeftKernel_apply, smul_smul]
  have hp : 0 < a * aB S p := mul_pos (SequenceAverages.a0_pos S) (aB_pos S p)
  have hreal : (a * aB S p) ^ 4 * (a * aB S p) ^ (-4 : ℤ) = 1 := by
    rw [zpow_neg]
    exact mul_inv_cancel₀ (pow_ne_zero 4 hp.ne')
  have hw : ((a * aB S p : ℝ) : ℂ) ^ 4 * (((a * aB S p) ^ (-4 : ℤ) : ℝ) : ℂ) = 1 := by
    exact_mod_cast hreal
  rw [hw, one_smul]

private theorem block_transpose_single_lieC {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) (p : Bp S) (Z : Mat) (hZ : Z ∈ G.lieC)
    (hW : ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1, Wf S U p.1 x ∈ G.complexified) :
    ∀ x, Qsd S U (Pi.single p.1 Z) x ∈ G.lieC := by
  intro x
  rw [block_transpose_single_apply]
  split_ifs with hx
  · exact GaugeGroup.Ad_mem_lieC hG (G.complexified.inv_mem (hW x hx)) hZ
  · exact (GaugeGroup.lieCSubmodule hG).zero_mem

set_option maxHeartbeats 2600000 in
-- The fine-lattice estimates are converted at both output orders before inserting the block weight.
/-- The left projection kernel at order zero and at either signed first
difference, measured in the physical units of clause (vii). -/
theorem retained_projection_left_kernel_bounds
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
    ‖projectionLeftKernel hG U D 1 x p Z‖ ≤ 2 * (96 * B_sf) * (a * aB S y) ^ 2 * weight * ‖Z‖ ∧
      (∀ b κ, ‖projectionLeftKernel hG U D (physicalScalarDifference S U b κ) x p Z‖ ≤
        2 * (96 * B) * (a * aB S y) * weight * ‖Z‖) := by
  intro D weight
  let f := Qsd S U (Pi.single p.1 Z)
  let g := Gp' S.toDomSeq U (Wf S U) D f
  let w := Real.exp (-(δ / 2 * dB S y p))
  let c := (a * aB S p) ^ (-4 : ℤ)
  have ha : 0 ≤ a := (SequenceAverages.a0_pos S).le
  have hc : 0 ≤ c := zpow_nonneg (mul_nonneg ha (aB_pos S p).le) _
  have hf := block_transpose_single_lieC hG U p Z hZ (hW p.1 p.2)
  obtain ⟨hfSupp, hfNorm⟩ := block_transpose_single_bounds U p Z (fun z hz => hWnorm p.1 p.2 z hz Z)
  have hA : 0 ≤ 2 * ‖Z‖ := mul_nonneg (by norm_num) (norm_nonneg Z)
  have hpoint' := retained_scalar_inverse_plain_pointwise hM hR hme heM hD hG U hM₃ hC_w hB_sf hB
    hseries hpoint y p f hA hfSupp hfNorm
  have h0 : ‖g x‖ ≤ 96 * B_sf * aB S y ^ 2 * (w * (2 * ‖Z‖)) :=
    (norm_le_nrmB g y hx).trans hpoint'.1
  have h1 (b : Bool) (κ : Fin 4) : ‖Dd b U κ g x‖ ≤ 96 * B * aB S y * (w * (2 * ‖Z‖)) :=
    (norm_le_nrmB (Dd b U κ g) y hx).trans (hpoint'.2.1 b κ)
  refine ⟨?_, fun b κ => ?_⟩
  · rw [projectionLeftKernel_apply, one_apply_eq_self, physical_Gp_apply_lieC hG U D hU hW hK f hf]
    change ‖(c : ℂ) • ((a : ℂ) ^ 2 • g x)‖ ≤
      2 * (96 * B_sf) * (a * aB S y) ^ 2 * weight * ‖Z‖
    simp only [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hc, Real.norm_of_nonneg ha]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h0 (sq_nonneg a)) hc).trans_eq ?_
    change c * (a ^ 2 * (96 * B_sf * aB S y ^ 2 * (w * (2 * ‖Z‖)))) =
      2 * (96 * B_sf) * (a * aB S y) ^ 2 * (c * w) * ‖Z‖
    ring
  · rw [projectionLeftKernel_apply, physical_Gp_difference_apply_lieC hG U D hU hW hK f hf]
    change ‖(c : ℂ) • ((a : ℂ) • Dd b U κ g x)‖ ≤ 2 * (96 * B) * (a * aB S y) * weight * ‖Z‖
    simp only [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc, Real.norm_of_nonneg ha]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h1 b κ) ha) hc).trans_eq ?_
    change c * (a * (96 * B * aB S y * (w * (2 * ‖Z‖)))) =
      2 * (96 * B) * (a * aB S y) * (c * w) * ‖Z‖
    ring

end CoreLean.WalkLocal
