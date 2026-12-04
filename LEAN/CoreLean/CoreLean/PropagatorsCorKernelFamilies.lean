import CoreLean.PropagatorsCorKernelEstimate

/-! The gradient and divergence bounds for the physical projection kernels. -/

namespace CoreLean.WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators CompressedInverse
  WalkBridge
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat
local notation "Op" => Module.End ℂ Form
local notation "a" => SequenceAverages.a0 S
local notation "spacing[" y "]" => (a * aB S y)

/-- The left forward differences are the components of the projection gradient. -/
theorem projectionGradient_kernel_apply {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) (D : Set Fine) (x x' : Fine) (Z : Mat) :
    let P := PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    (fun μ => projectionKernel hG U D (physicalScalarDifference S U true μ) 1 x x' Z) =
      ((a ^ (-4 : ℤ) : ℝ) : ℂ) • (fun μ => D0L (a : ℂ) U (P (Pi.single x' Z)) μ x) := by
  intro P
  funext μ
  change ((a ^ (-4 : ℤ) : ℝ) : ℂ) •
      physicalScalarDifference S U true μ (P (Pi.single x' Z)) x =
    ((a ^ (-4 : ℤ) : ℝ) : ℂ) • D0L (a : ℂ) U (P (Pi.single x' Z)) μ x
  rw [physicalScalarDifference_apply]
  rfl

/-- The right backward differences sum to the kernel on a one-form source
passed through the physical divergence. -/
theorem projectionDivergence_kernel_apply {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) (D : Set Fine) (L : Op) (x x' : Fine) (J : Fin 4 → Mat) :
    let P := PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    (∑ ν : Fin 4, projectionKernel hG U D L (physicalScalarDifference S U false ν) x x' (J ν)) =
      ((a ^ (-4 : ℤ) : ℝ) : ℂ) • L (P (Ds1L (a : ℂ) U (fun ν => Pi.single x' (J ν)))) x := by
  intro P
  let f (ν : Fin 4) : Form := Pi.single x' (J ν)
  have hsum : Ds1L (a : ℂ) U f = ∑ ν : Fin 4, physicalScalarDifference S U false ν (f ν) := by
    funext z
    rw [Ds1L_apply, Ds1, Finset.sum_apply]
    exact Finset.sum_congr rfl fun ν _ => by rw [physicalScalarDifference_apply]; rfl
  change _ = ((a ^ (-4 : ℤ) : ℝ) : ℂ) • L (P (Ds1L (a : ℂ) U f)) x
  rw [hsum, map_sum, map_sum, Finset.sum_apply, Finset.smul_sum]
  rfl

omit [NeZero N] in
private theorem norm_sum_four_projection_components_le
    (v J : Fin 4 → Mat) {C : ℝ} (hC : 0 ≤ C) (h : ∀ ν, ‖v ν‖ ≤ C * ‖J ν‖) :
    ‖∑ ν, v ν‖ ≤ 4 * C * ‖J‖ := by
  calc
    _ ≤ ∑ ν, ‖v ν‖ := norm_sum_le _ _
    _ ≤ ∑ _ν : Fin 4, C * ‖J‖ := Finset.sum_le_sum fun ν _ =>
      (h ν).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm J ν) hC)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

set_option maxHeartbeats 2100000 in
-- Each component is estimated with its own physical scalar kernel before forming the norm of the family.
/-- The four projection bounds in clause (vii) from the scalar kernels.
The sums coming from a divergence cost at most a factor of four. -/
theorem projection_kernel_family_bounds {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) (D : Set Fine) (y : Bp S) (x x' : Fine)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s t W, W ∈ G.lieC →
      ‖projectionKernel hG U D (projectionDifference S U s) (projectionDifference S U t) x x' W‖ ≤
        C * spacing[y] ^ ((projectionSpacingPower s : ℤ) + (projectionSpacingPower t : ℤ) - 4) * ‖W‖)
    (Z : Mat) (hZ : Z ∈ G.lieC) (J : Fin 4 → Mat) (hJ : ∀ ν, J ν ∈ G.lieC) :
    let P := PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    let f : Form := Pi.single x' Z
    let g (ν : Fin 4) : Form := Pi.single x' (J ν)
    let c := ((a ^ (-4 : ℤ) : ℝ) : ℂ)
    ‖c • P f x‖ ≤ C * ‖Z‖ ∧
      ‖c • (fun μ => D0L (a : ℂ) U (P f) μ x)‖ ≤ C * spacing[y] ^ (-1 : ℤ) * ‖Z‖ ∧
      ‖c • P (Ds1L (a : ℂ) U g) x‖ ≤ 4 * (C * spacing[y] ^ (-1 : ℤ)) * ‖J‖ ∧
      ‖c • (fun μ => D0L (a : ℂ) U (P (Ds1L (a : ℂ) U g)) μ x)‖ ≤
        4 * (C * spacing[y] ^ (-2 : ℤ)) * ‖J‖ := by
  intro P f g c
  have ha := (mul_pos (SequenceAverages.a0_pos S) (aB_pos S y)).le
  have hc1 : 0 ≤ C * spacing[y] ^ (-1 : ℤ) := mul_nonneg hC (zpow_nonneg ha _)
  have hc2 : 0 ≤ C * spacing[y] ^ (-2 : ℤ) := mul_nonneg hC (zpow_nonneg ha _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ‖projectionKernel hG U D 1 1 x x' Z‖ ≤ _
    have hb := h none none Z hZ
    norm_num [projectionDifference, projectionSpacingPower] at hb
    exact hb
  · rw [← projectionGradient_kernel_apply hG U D x x' Z]
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hc1 (norm_nonneg _))).2
    intro μ
    have hb := h (some (true, μ)) none Z hZ
    norm_num [projectionDifference, projectionSpacingPower] at hb
    simpa only [zpow_neg, zpow_ofNat, pow_one, mul_inv_rev] using hb
  · change ‖c • (1 : Op) (P (Ds1L (a : ℂ) U g)) x‖ ≤ _
    rw [← projectionDivergence_kernel_apply hG U D 1 x x' J]
    apply norm_sum_four_projection_components_le _ J hc1
    intro ν
    have hb := h none (some (false, ν)) (J ν) (hJ ν)
    norm_num [projectionDifference, projectionSpacingPower] at hb
    simpa only [zpow_neg, zpow_ofNat, pow_one, mul_inv_rev] using hb
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro μ
    change ‖c • D0L (a : ℂ) U (P (Ds1L (a : ℂ) U g)) μ x‖ ≤ _
    have hμ := congrFun (physicalScalarDifference_apply U true μ (P (Ds1L (a : ℂ) U g))) x
    change physicalScalarDifference S U true μ (P (Ds1L (a : ℂ) U g)) x =
      D0L (a : ℂ) U (P (Ds1L (a : ℂ) U g)) μ x at hμ
    rw [← hμ, ← projectionDivergence_kernel_apply hG U D (physicalScalarDifference S U true μ) x x' J]
    apply norm_sum_four_projection_components_le _ J hc2
    intro ν
    have hb := h (some (true, μ)) (some (false, ν)) (J ν) (hJ ν)
    norm_num [projectionDifference, projectionSpacingPower] at hb
    exact hb

/-- The manuscript's common constant for the projection chain sum. -/
noncomputable def projectionSummationConstant (S : SeqDom) (δ : ℝ) : ℝ :=
  2 ^ (85 : ℕ) * (S.L : ℝ) ^ 8 * Real.exp (2 * δ) * δ⁻¹ ^ 4

/-- The separation assumed for the domain difference supplies the row sum
used in the projection estimate with the manuscript's constant. -/
theorem projection_summation_of_separation (S : SeqDom) {δ : ℝ} (hδ : 0 < δ)
    (hRM : S.toContSeq.r1 (1 / 4) (δ / 2 ^ (14 : ℕ)) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (y : Bp S) :
    (∑ z : Bp S, Real.exp (-(δ / 128 * dB S y z))) ≤ projectionSummationConstant S δ := by
  have hL : (1 : ℝ) ≤ (S.toContSeq.L : ℝ) := by
    change (1 : ℝ) ≤ S.L
    exact_mod_cast S.Lpos
  have hr₁ : S.toContSeq.r1 (1 / 2) (δ / 64) ≤ S.toContSeq.r1 (1 / 4) (δ / 2 ^ (14 : ℕ)) := by
    unfold Summation.ContSeq.r1
    refine max_le_max le_rfl (div_le_div_of_nonneg_left ?_ (by positivity) ?_)
    · have hlog := Real.log_nonneg hL
      linarith
    · norm_num
      linarith only [hδ]
  have hsum := S.summation_fine (α := 1 / 2) (δ := δ / 64) (by norm_num) (by positivity)
    (hr₁.trans hRM) y.2
  rw [show (1 / 2 : ℝ) * (δ / 64) = δ / 128 by ring] at hsum
  change (∑ z : Bp S, Real.exp (-(δ / 128 * S.dF y.1 z.1))) ≤ _
  rw [Finset.sum_coe_sort (detB S.toDomSeq) (fun z => Real.exp (-(δ / 128 * S.dF y.1 z)))]
  refine hsum.trans ?_
  unfold Summation.ContSeq.c1 projectionSummationConstant
  change (2 : ℝ) ^ 21 * (S.L : ℝ) ^ 8 * Real.exp (2 * ((1 / 2 : ℝ) * (δ / 64))) *
      ((1 / 2 : ℝ) * (δ / 64))⁻¹ ^ 4 ≤
    2 ^ 85 * (S.L : ℝ) ^ 8 * Real.exp (2 * δ) * δ⁻¹ ^ 4
  have hinv : (δ / 128)⁻¹ = 128 * δ⁻¹ := by rw [inv_div, div_eq_mul_inv]
  have hnum : (2 : ℝ) ^ 21 * 128 ^ 4 ≤ 2 ^ 85 := by norm_num
  have hexp : Real.exp (2 * (δ / 128)) ≤ Real.exp (2 * δ) :=
    Real.exp_le_exp.2 (by linarith only [hδ])
  rw [show (1 / 2 : ℝ) * (δ / 64) = δ / 128 by ring]
  calc
    _ = ((2 : ℝ) ^ 21 * 128 ^ 4) * (S.L : ℝ) ^ 8 * Real.exp (2 * (δ / 128)) * δ⁻¹ ^ 4 := by
      rw [hinv, mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_right hnum (by positivity)) hexp (Real.exp_pos _).le
        (by positivity)) (by positivity)

/-- A lower bound on the block exponent, depending only on the scale
ratio and the decay rate, supplies the projection separation inequality. -/
theorem exists_projection_separation_exponent (L : ℕ) (hL : 3 ≤ L) (δ : ℝ) :
    ∃ m : ℕ, ∀ S : SeqDom, S.L = L → m ≤ S.mM →
      S.toContSeq.r1 (1 / 4) (δ / 2 ^ (14 : ℕ)) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
  let K := max 1 ((16 * Real.log L + 4) / ((1 / 4) * (δ / 2 ^ (14 : ℕ))))
  have hL₁ : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt K hL₁
  refine ⟨m, fun S hSL hmS => ?_⟩
  have hR : 1 ≤ S.R := S.one_le_R
  calc
    S.toContSeq.r1 (1 / 4) (δ / 2 ^ (14 : ℕ)) = K := by
      unfold Summation.ContSeq.r1
      change max 1 ((16 * Real.log S.L + 4) / ((1 / 4) * (δ / 2 ^ (14 : ℕ)))) = K
      rw [hSL]
    _ ≤ (L : ℝ) ^ S.mM := hm.le.trans (pow_le_pow_right₀ hL₁.le hmS)
    _ ≤ _ := by
      rw [← hSL, Nat.cast_mul, Nat.cast_pow]
      exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hR)

set_option maxHeartbeats 2400000 in
-- The manuscript's separation gives the row sum, and the signed estimates assemble the four families.
/-- The four physical kernel bounds of clause (vii) on the retained
projection, with the manuscript's summation constant. -/
theorem retained_projection_four_kernel_bounds
    {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ}
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM) (hM₃ : 3 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : WalkBridge.GridDirichlet S hM hR ΩD)
    {δ B_sf B C_w B' : ℝ} (hδ : 0 < δ) (hC_w : 0 ≤ C_w) (hB_sf : 0 ≤ B_sf) (hB : 0 ≤ B)
    (hB₀ : 96 * B_sf ≤ B') (hB₁ : 96 * B ≤ B')
    (hseries : RetainedWalkSeriesClaims S.L S hG hM hR hme heM hD U δ B_sf C_w)
    (hpoint : ScalarWalkPlainPointwiseClaims hM hR hme heM hD U C_w B_sf B (δ / 2))
    (hRM : S.toContSeq.r1 (1 / 4) (δ / 2 ^ (14 : ℕ)) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hU : ∀ μ x, U μ x ∈ G.complexified)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S U y x ∈ G.complexified)
    (hWnorm : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hK : IsUnit (ckern (piD (S.ef ⁻¹' ΩD)) (DeltaS S.toDomSeq U (Wf S U))))
    (y y' : Bp S) (Z : Mat) (hZ : Z ∈ G.lieC) (J : Fin 4 → Mat) (hJ : ∀ ν, J ν ∈ G.lieC)
    {x x' : Fine}
    (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1)
    (hx' : x' ∈ Blk S.toDomSeq (S.toDomSeq.sc y'.1) y'.1) :
    let D := S.ef ⁻¹' ΩD
    let C := 4 * (N : ℝ) * (S.L : ℝ) ^ 10 * (projectionSummationConstant S δ) ^ 2 * B' ^ 2 *
      (96 * B_sf) * spacing[y'] ^ (-4 : ℤ) * Real.exp (-(δ / 128 * dB S y y'))
    let P := PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    let f : Form := Pi.single x' Z
    let g (ν : Fin 4) : Form := Pi.single x' (J ν)
    let c := ((a ^ (-4 : ℤ) : ℝ) : ℂ)
    ‖c • P f x‖ ≤ C * ‖Z‖ ∧
      ‖c • (fun μ => D0L (a : ℂ) U (P f) μ x)‖ ≤ C * spacing[y] ^ (-1 : ℤ) * ‖Z‖ ∧
      ‖c • P (Ds1L (a : ℂ) U g) x‖ ≤ 4 * (C * spacing[y] ^ (-1 : ℤ)) * ‖J‖ ∧
      ‖c • (fun μ => D0L (a : ℂ) U (P (Ds1L (a : ℂ) U g)) μ x)‖ ≤
        4 * (C * spacing[y] ^ (-2 : ℤ)) * ‖J‖ := by
  intro D C
  have hC : 0 ≤ C := by
    have hy := (mul_pos (SequenceAverages.a0_pos S) (aB_pos S y')).le
    dsimp only [C]
    positivity
  refine projection_kernel_family_bounds hG U D y x x' hC ?_ Z hZ J hJ
  intro s t W hW'
  exact (retained_projection_kernel_bound hG U hM hR hme heM hM₃ hD hδ.le hC_w hB_sf hB
    hB₀ hB₁ hseries hpoint (projection_summation_of_separation S hδ hRM)
    hU hW hWnorm hK s t y y' W hW' hx hx').trans_eq (by dsimp only [C]; ring)

/-- The block inverse and four projection kernel bounds of clause (vii). -/
def RetainedProjectionKernelClaims {G : GaugeGroup N} (hG : G.LieInput)
    (V : Config N (SequenceAverages.N0 S)) (ΩD : Set (Tor (ellT S.L S.mT))) (δ₀ B₀ : ℝ) : Prop :=
    let D := S.ef ⁻¹' ΩD
    let P := PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 D
    (∀ (y y' : Bp S) (Z : Mat), ‖projectionMiddleKernel hG V D y y' Z‖ ≤
      B₀ * spacing[y] ^ (-4 : ℤ) * spacing[y'] ^ (-4 : ℤ) *
        Real.exp (-(δ₀ * dB S y y')) * ‖Z‖) ∧
    ∀ (y y' : Bp S) (Z : Mat), Z ∈ G.lieC → ∀ (J : Fin 4 → Mat), (∀ ν, J ν ∈ G.lieC) →
      ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1,
      ∀ x' ∈ Blk S.toDomSeq (S.toDomSeq.sc y'.1) y'.1,
      let f : Form := Pi.single x' Z
      let g (ν : Fin 4) : Form := Pi.single x' (J ν)
      let c := ((a ^ (-4 : ℤ) : ℝ) : ℂ)
      let C := B₀ * spacing[y'] ^ (-4 : ℤ) * Real.exp (-((δ₀ / 2) * dB S y y'))
      ‖c • P f x‖ ≤ C * ‖Z‖ ∧
      ‖c • (fun μ => D0L (a : ℂ) V (P f) μ x)‖ ≤ C * spacing[y] ^ (-1 : ℤ) * ‖Z‖ ∧
      ‖c • P (Ds1L (a : ℂ) V g) x‖ ≤ C * spacing[y] ^ (-1 : ℤ) * ‖J‖ ∧
      ‖c • (fun μ => D0L (a : ℂ) V (P (Ds1L (a : ℂ) V g)) μ x)‖ ≤
        C * spacing[y] ^ (-2 : ℤ) * ‖J‖

/-- A common coefficient for the retained block inverse and projection
kernels at the propagator decay rate. -/
theorem retained_propagator_projection_bounds
    {G : GaugeGroup N} (hG : G.LieInput) (V : Config N (SequenceAverages.N0 S))
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ}
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM) (hM₃ : 3 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    {δ B_sf B C_w B' B₀ : ℝ} (hδ : 0 < δ) (hC_w : 0 ≤ C_w)
    (hB_sf : 0 ≤ B_sf) (hB : 0 ≤ B)
    (hB'_sf : 96 * B_sf ≤ B') (hB' : 96 * B ≤ B')
    (hB₀_sf : 96 * B_sf ≤ B₀)
    (hB₀ : 16 * (N : ℝ) * (S.L : ℝ) ^ 10 * (projectionSummationConstant S δ) ^ 2 *
      B' ^ 2 * (96 * B_sf) ≤ B₀)
    (hseries : RetainedWalkSeriesClaims S.L S hG hM hR hme heM hD V δ B_sf C_w)
    (hpoint : ScalarWalkPlainPointwiseClaims hM hR hme heM hD V C_w B_sf B (δ / 2))
    (hRM : S.toContSeq.r1 (1 / 4) (δ / 2 ^ (14 : ℕ)) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hV : ∀ μ x, V μ x ∈ G.complexified)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x, Wf S V y x ∈ G.complexified ∧
      ∀ Z : Mat, ‖Ad (Wf S V y x) Z‖ ≤ 2 * ‖Z‖ ∧
        ‖Ad (Wf S V y x)⁻¹ Z‖ ≤ 2 * ‖Z‖) :
    RetainedProjectionKernelClaims hG V ΩD (δ / 2 ^ (15 : ℕ)) B₀ := by
  unfold RetainedProjectionKernelClaims
  intro D P
  let δ₀ := δ / 2 ^ (15 : ℕ)
  have hSpacing (y : Bp S) : 0 ≤ spacing[y] :=
    (mul_pos (SequenceAverages.a0_pos S) (aB_pos S y)).le
  have hB₀_nonneg : 0 ≤ B₀ := (mul_nonneg (by norm_num) hB_sf).trans hB₀_sf
  have hDecay (y y' : Bp S) {r r' : ℝ} (hr : r' ≤ r) :
      Real.exp (-(r * dB S y y')) ≤ Real.exp (-(r' * dB S y y')) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hr (S.dF_nonneg y.1 y'.1)))
  constructor
  · intro y y' Z
    have hy := hSpacing y
    have hy' := hSpacing y'
    have hr : δ₀ ≤ δ / 32 := by dsimp only [δ₀]; linarith only [hδ]
    have h := retained_projection_middle_kernel_bound hG V hM hR hme heM hD hseries y y' Z
    refine h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul ?_ (hDecay y y' hr) (Real.exp_pos _).le
        (mul_nonneg (mul_nonneg hB₀_nonneg (zpow_nonneg hy _)) (zpow_nonneg hy' _)))
      (norm_nonneg Z))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB₀_sf (zpow_nonneg hy _))
      (zpow_nonneg hy' _)
  · intro y y' Z hZ J hJ x hx x' hx' f g c C
    let A := 4 * (N : ℝ) * (S.L : ℝ) ^ 10 * (projectionSummationConstant S δ) ^ 2 *
      B' ^ 2 * (96 * B_sf)
    let C₁ := A * spacing[y'] ^ (-4 : ℤ) * Real.exp (-(δ / 128 * dB S y y'))
    have hy := hSpacing y
    have hy' := hSpacing y'
    have hA : 0 ≤ A := by dsimp only [A]; positivity
    have hA₀ : 4 * A ≤ B₀ := by convert hB₀ using 1; dsimp only [A]; ring
    have hr : δ₀ / 2 ≤ δ / 128 := by dsimp only [δ₀]; linarith only [hδ]
    have hC : 4 * C₁ ≤ C := by
      calc
        _ = (4 * A * spacing[y'] ^ (-4 : ℤ)) * Real.exp (-(δ / 128 * dB S y y')) := by
          dsimp only [C₁]
          ring
        _ ≤ C := mul_le_mul
          (mul_le_mul_of_nonneg_right hA₀ (zpow_nonneg hy' _))
          (hDecay y y' hr) (Real.exp_pos _).le
          (mul_nonneg ((mul_nonneg (by norm_num) hA).trans hA₀) (zpow_nonneg hy' _))
    have hC₁ : C₁ ≤ C :=
      (le_mul_of_one_le_left (by dsimp only [C₁]; positivity) (by norm_num)).trans hC
    obtain ⟨h0, h1, h2, h3⟩ := retained_projection_four_kernel_bounds hG V hM hR hme heM hM₃ hD
      hδ hC_w hB_sf hB hB'_sf hB' hseries hpoint hRM hV
      (fun y hy x _ => (hW y hy x).1) (fun y hy x _ Z => ((hW y hy x).2 Z).2)
      hseries.scalarKernelUnit y y' Z hZ J hJ hx hx'
    refine ⟨h0.trans (mul_le_mul_of_nonneg_right hC₁ (norm_nonneg _)),
      h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁ (zpow_nonneg hy _))
        (norm_nonneg _)), ?_, ?_⟩
    · refine h2.trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (zpow_nonneg hy _))
        (norm_nonneg _)
    · refine h3.trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (zpow_nonneg hy _))
        (norm_nonneg _)

set_option maxHeartbeats 2000000 in
/-- Uniform wide-field projection bounds together with the scalar and
vector walk estimates at thresholds shared by the physical propagators.
The local size and separation exponents can be prescribed above their
thresholds. The coefficient inequalities account for the directional sums. -/
theorem retained_propagator_wide_bounds_at_local_exponents (R : SeqDom) (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ))
    {Cn a_sf δ_base B_base : ℝ} (hCn : 1 ≤ Cn) (ha_sf : 0 < a_sf) (hδ_base : 0 < δ_base) :
    ∃ m₀ e₀ mW : ℕ, 2 ≤ m₀ ∧ 3 ≤ mW ∧ ∃ aW δ B₀ B_sf B C_w B_G₀ : ℝ,
      0 < aW ∧ aW ≤ a_sf ∧ 0 < δ ∧ δ ≤ δ_base ∧ B_base ≤ B_sf ∧ 0 < B_sf ∧ 0 ≤ B ∧ 0 < C_w ∧
      96 * B_sf ≤ B₀ ∧ 1536 * B ≤ B₀ ∧ 0 ≤ B_G₀ ∧ 16 * B_G₀ ≤ B₀ ∧
      B₀ = max (max (16 * B_G₀) (96 * B_sf))
        (16 * (N : ℝ) * (R.L : ℝ)^10 * (projectionSummationConstant R δ)^2 *
          (96 * max B_sf B)^2 * (96 * B_sf)) ∧
      ∀ β₀ : ℝ, 0 ≤ β₀ → β₀ < 1 → ∃ Bβ B₁ B_G : ℝ, 0 ≤ B₁ ∧ 384 * B₁ ≤ Bβ ∧ 4 * B_G ≤ Bβ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ B'₀ B'β C B₂ B'_G₀ B'_G : ℝ,
        0 ≤ C ∧ 0 ≤ B₂ ∧ 384 * C ≤ B'₀ ∧ 4 * B'_G₀ ≤ B'₀ ∧
        384 * B₂ ≤ B'β ∧ 4 * B'_G ≤ B'β ∧
        ∀ S : SeqDom, S.L = R.L → mW ≤ S.mM → 21 * S.L ≤ S.R →
          10 * S.L ^ S.mM < S.L ^ S.mT →
          ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R),
          ∀ {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
            m₀ ≤ m' → max e₀ (m' + 4) ≤ e →
          ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
            WideDom S (S.ef ⁻¹' ΩD) →
          ∀ (U₀ : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
            LatticeKappa.IsGField G U₀ →
            S.toDomSeq.RegWide G S.mM U₀ α₀ (dirichletRegularSites S ΩD) →
          ∀ (A : Form1 N (SequenceAverages.N0 S)),
            (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
          ∀ α₁ : ℝ, 0 ≤ α₁ → RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U₀ A α₁ →
            (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ aW →
          let V := AverageHolo.moveC U₀ (truncD S (S.ef ⁻¹' ΩD) A)
          let δ₀ := δ / 2 ^ (15 : ℕ)
          RetainedProjectionKernelClaims hG V ΩD δ₀ B₀ ∧
          VectorWalkPointwiseClaims S hG ΩD U₀ V ε B_G₀ B'_G₀ δ₀ ∧
          VectorWalkL2Claims S hG ΩD V B_G₀ δ₀ ∧
          VectorWalkFullHolderClaims S hG ΩD U₀ V β₀ ε B_G B'_G δ₀ ∧
          (∀ μ x, V μ x ∈ G.complexified) ∧
          (∀ y ∈ detB S.toDomSeq, ∀ x, Wf S V y x ∈ G.complexified) ∧
          RetainedWalkSeriesClaims S.L S hG hM hR hme heM hD V δ B_sf C_w ∧
          ScalarWalkPlainPointwiseClaims hM hR hme heM hD V C_w B_sf B (δ / 2) ∧
          ScalarWalkL2Claims hM hR hme heM hD V C_w B δ ∧
          ScalarWalkFullHolderClaims hM hR hme heM hD U₀ V β₀ ε C_w B₁ B₂ (δ / 2) ∧
          ScalarWalkMixedPointwiseClaims hM hR hme heM hD U₀ V ε C_w C (δ / 2) 1 := by
  have hCn' : 0 < Cn := zero_lt_one.trans_le hCn
  obtain ⟨m₀, e₀, m_w, hm₀, hmw₀, aW, δ, B_sf, C_w, BG₀, haW, ha, hδ, hδbase, hBase, hSf, hC_w,
    hBG₀, hWalk⟩ := retained_walk_series_and_holder_bounds R G hGc hG hconn
    (B_base := B_base) hCn' ha_sf hδ_base
  obtain ⟨mSep, hSep₀⟩ := exists_projection_separation_exponent R.L R.three_le_L δ
  let mW := max mSep m_w
  let B := 24 * Cn * B_sf
  let B' := 96 * max B_sf B
  let BP := 16 * (N : ℝ) * (R.L : ℝ) ^ 10 * (projectionSummationConstant R δ) ^ 2 *
    B' ^ 2 * (96 * B_sf)
  let B₀ := max (16 * BG₀) (max (96 * B_sf) BP)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hB₀sf : 96 * B_sf ≤ B₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hB₀v : 16 * BG₀ ≤ B₀ := le_max_left _ _
  have hB₀s : 1536 * B ≤ B₀ := by
    dsimp only [B]
    linarith only [hBG₀, hB₀v]
  refine ⟨m₀, e₀, mW, hm₀, hmw₀.trans (le_max_right _ _), aW, δ, B₀, B_sf, B, C_w, BG₀,
    haW, ha, hδ, hδbase, hBase, hSf, hB, hC_w, hB₀sf, hB₀s,
    (by positivity : 0 ≤ 2304 * Cn * B_sf).trans hBG₀, hB₀v, ?_, ?_⟩
  · exact (max_assoc _ _ _).symm
  intro β₀ hβ₀ hβ₁
  obtain ⟨Bs₀, Bsβ, BG, hBs₀, hBsβ, hBG, hε⟩ := hWalk β₀ hβ₀ hβ₁
  let Be := B_sf + Bsβ
  let B₁ := 24 * Cn * Be
  have hB₁ : 0 ≤ B₁ := by dsimp only [B₁, Be]; positivity
  refine ⟨4 * BG, B₁, BG, hB₁, ?_, le_rfl, ?_⟩
  · dsimp only [B₁, Be]
    linarith only [hBG]
  intro ε hε₀ hε₁
  obtain ⟨Bs'₀, Bs'β, BG'₀, BG', hBs'₀, hBs'β, hBG'₀, hBG', hShared⟩ := hε ε hε₀ hε₁
  let Be'₀ := B_sf + Bs₀ + Bs'₀ + Bs'₀
  let Ce' := Cn * ((Be + Bs'₀ + Bs'β) + Be * Be'₀ / B_sf)
  let C := 24 * Cn * Be'₀
  let B₂ := 24 * Ce'
  have hC : 0 ≤ C := by dsimp only [C, Be'₀]; positivity
  have hB₂ : 0 ≤ B₂ := by dsimp only [B₂, Ce', Be, Be'₀]; positivity
  refine ⟨4 * max (96 * C) BG'₀, 4 * BG', C, B₂, BG'₀, BG', hC, hB₂,
    ?_, mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num), ?_, le_rfl, ?_⟩
  · exact (by ring : 384 * C = 4 * (96 * C)) ▸
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
  · dsimp only [B₂, Ce', Be, Be'₀]
    linarith only [hBG']
  intro S hSL hmW hR₂₁ hTor hM hR e m' hme heM hm₀' he ΩD hD hWide
    U₀ α₀ hα₀ hU₀ hReg A hAc α₁ hα₁ hA hSmall V δ₀
  obtain ⟨he₀, _, he₂, hM₃, _, _, hSep, hn, hRM⟩ :=
    retained_walk_product_geometry S m' e₀ e he heM hR₂₁ hTor
  have hmw : m_w ≤ S.mM := (le_max_right _ _).trans hmW
  have hSep' : 21 * R.L ≤ S.L ^ (e - m') := by simpa only [← hSL] using hSep
  obtain ⟨hSeries, _, hPlain, hL2, hHolder, hMix, hVecP, hVecL, hVecH, _, hV, hW⟩ :=
    hShared S hSL hM hR hme heM hTor he₂ hm₀' he₀ hmw hSep' hn hRM hD hWide
      U₀ α₀ hα₀ hU₀ hReg A hAc α₁ hα₁ hA (AverageHolo.moveC U₀ A) (fun _ _ _ => rfl) hSmall
  have hProjSize := hSep₀ S hSL ((le_max_left _ _).trans hmW)
  have hProjCoeff : 16 * (N : ℝ) * (S.L : ℝ) ^ 10 * (projectionSummationConstant S δ) ^ 2 *
      B' ^ 2 * (96 * B_sf) ≤ B₀ := by
    simp only [projectionSummationConstant, hSL]
    exact (le_max_right (96 * B_sf) BP).trans (le_max_right _ _)
  have hSeries' : RetainedWalkSeriesClaims S.L S hG hM hR hme heM hD V δ B_sf C_w := by
    rw [hSL]
    exact hSeries
  refine ⟨retained_propagator_projection_bounds hG V hM hR hme heM hM₃ hD hδ hC_w.le hSf.le hB
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) hB₀sf hProjCoeff
    hSeries' hPlain hProjSize hV hW,
    hVecP, hVecL, hVecH, hV, fun y hy x => (hW y hy x).1, hSeries', hPlain, hL2, hHolder, hMix⟩

set_option maxHeartbeats 2000000 in
/-- Uniform wide-field projection bounds together with the scalar and
vector walk estimates at common thresholds. The local sequence can be
chosen after the ambient sequence is given. -/
theorem retained_propagator_wide_bounds (R : SeqDom) (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ))
    {Cn a_sf δ_base B_base : ℝ} (hCn : 1 ≤ Cn) (ha_sf : 0 < a_sf) (hδ_base : 0 < δ_base) :
    ∃ mW : ℕ, ∃ aW δ B₀ B_sf B C_w B_G₀ : ℝ,
      0 < aW ∧ aW ≤ a_sf ∧ 0 < δ ∧ δ ≤ δ_base ∧ B_base ≤ B_sf ∧ 0 < B_sf ∧ 0 ≤ B ∧ 0 < C_w ∧
      96 * B_sf ≤ B₀ ∧ 1536 * B ≤ B₀ ∧ 0 ≤ B_G₀ ∧ 16 * B_G₀ ≤ B₀ ∧
      ∀ β₀ : ℝ, 0 ≤ β₀ → β₀ < 1 → ∃ Bβ B₁ B_G : ℝ, 0 ≤ B₁ ∧ 384 * B₁ ≤ Bβ ∧ 4 * B_G ≤ Bβ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ B'₀ B'β C B₂ B'_G₀ B'_G : ℝ,
        0 ≤ C ∧ 0 ≤ B₂ ∧ 384 * C ≤ B'₀ ∧ 4 * B'_G₀ ≤ B'₀ ∧
        384 * B₂ ≤ B'β ∧ 4 * B'_G ≤ B'β ∧
        ∀ S : SeqDom, S.L = R.L → mW ≤ S.mM → 21 * S.L ≤ S.R →
          10 * S.L ^ S.mM < S.L ^ S.mT →
          ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R),
          ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
            WideDom S (S.ef ⁻¹' ΩD) →
          ∀ (U₀ : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
            LatticeKappa.IsGField G U₀ →
            S.toDomSeq.RegWide G S.mM U₀ α₀ (dirichletRegularSites S ΩD) →
          ∀ (A : Form1 N (SequenceAverages.N0 S)),
            (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
          ∀ α₁ : ℝ, 0 ≤ α₁ → RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U₀ A α₁ →
            (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ aW →
          let V := AverageHolo.moveC U₀ (truncD S (S.ef ⁻¹' ΩD) A)
          let δ₀ := δ / 2 ^ (15 : ℕ)
          RetainedProjectionKernelClaims hG V ΩD δ₀ B₀ ∧
          VectorWalkPointwiseClaims S hG ΩD U₀ V ε B_G₀ B'_G₀ δ₀ ∧
          VectorWalkL2Claims S hG ΩD V B_G₀ δ₀ ∧
          VectorWalkFullHolderClaims S hG ΩD U₀ V β₀ ε B_G B'_G δ₀ ∧
          (∀ μ x, V μ x ∈ G.complexified) ∧
          (∀ y ∈ detB S.toDomSeq, ∀ x, Wf S V y x ∈ G.complexified) ∧
          ∃ (e m' : ℕ) (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
            3 ≤ S.mM ∧
            RetainedWalkSeriesClaims S.L S hG hM hR hme heM hD V δ B_sf C_w ∧
            ScalarWalkPlainPointwiseClaims hM hR hme heM hD V C_w B_sf B (δ / 2) ∧
            ScalarWalkL2Claims hM hR hme heM hD V C_w B δ ∧
            ScalarWalkFullHolderClaims hM hR hme heM hD U₀ V β₀ ε C_w B₁ B₂ (δ / 2) ∧
            ScalarWalkMixedPointwiseClaims hM hR hme heM hD U₀ V ε C_w C (δ / 2) 1 := by
  obtain ⟨m₀, e₀, mW, _, hmw, aW, δ, B₀, B_sf, B, C_w, B_G₀, haW, ha, hδ, hδbase, hBase, hSf,
    hB, hC_w, hB₀sf, hB₀s, hG₀, hB₀v, _, hβ⟩ :=
    retained_propagator_wide_bounds_at_local_exponents R G hGc hG hconn (B_base := B_base)
      hCn ha_sf hδ_base
  refine ⟨max mW (max e₀ (m₀ + 4) + 1), aW, δ, B₀, B_sf, B, C_w, B_G₀, haW, ha, hδ, hδbase,
    hBase, hSf, hB, hC_w, hB₀sf, hB₀s, hG₀, hB₀v, ?_⟩
  intro β hβ₀ hβ₁
  obtain ⟨Bβ, B₁, B_G, hB₁, hBβ, hGβ, hε⟩ := hβ β hβ₀ hβ₁
  refine ⟨Bβ, B₁, B_G, hB₁, hBβ, hGβ, ?_⟩
  intro ε hε₀ hε₁
  obtain ⟨B'₀, B'β, C, B₂, B'_G₀, B'_G, hC, hB₂, hB'₀, hG'₀, hB'β, hG'β, hW⟩ :=
    hε ε hε₀ hε₁
  refine ⟨B'₀, B'β, C, B₂, B'_G₀, B'_G, hC, hB₂, hB'₀, hG'₀, hB'β, hG'β, ?_⟩
  intro S hSL hSize hR₂₁ hTor hM hR ΩD hD hWide U₀ α₀ hα₀ hU₀ hReg A hAc α₁ hα₁ hA hSmall
  have hWSize := (le_max_left _ _).trans hSize
  have hLocalSize := (le_max_right mW (max e₀ (m₀ + 4) + 1)).trans hSize
  let e := S.mM - 1
  have he : max e₀ (m₀ + 4) ≤ e := by omega
  have hme : m₀ + 1 ≤ e := by
    have := (le_max_right e₀ (m₀ + 4)).trans he
    omega
  have heM : e + 1 ≤ S.mM := by dsimp only [e]; omega
  obtain ⟨hProj, hP, hL2, hH, hV, hWf, hSeries⟩ :=
    hW S hSL hWSize hR₂₁ hTor hM hR hme heM le_rfl he hD hWide
      U₀ α₀ hα₀ hU₀ hReg A hAc α₁ hα₁ hA hSmall
  exact ⟨hProj, hP, hL2, hH, hV, hWf, e, m₀, hme, heM, hmw.trans hWSize, hSeries⟩

end CoreLean.WalkLocal
