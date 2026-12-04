import CoreLean.PropagatorsCorKernelProduct

/-! The physical decay estimate for the three-factor projection kernel. -/

namespace CoreLean.WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators
  BlockCalc CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat
local notation "Op" => Module.End ℂ Form
local notation "a" => SequenceAverages.a0 S
local notation "spacing[" y "]" => (a * aB S y)

private theorem spacing_pos (y : Bp S) : 0 < spacing[y] :=
  mul_pos (SequenceAverages.a0_pos S) (aB_pos S y)

private theorem projection_inverse_spacing_ratio {ε : ℝ}
    (hspace : ∀ y z : Bp S, aB S z ≤ S.L * Real.exp (ε * dB S y z) * aB S y)
    (y z : Bp S) : spacing[z]⁻¹ ≤ (S.L : ℝ) * spacing[y]⁻¹ * Real.exp (ε * dB S y z) := by
  have hsym : dB S z y = dB S y z := S.dF_comm z.1 y.1
  have hs : spacing[y] ≤ (S.L : ℝ) * Real.exp (ε * dB S y z) * spacing[z] := by
    rw [← hsym]
    exact (mul_le_mul_of_nonneg_left (hspace z y) (SequenceAverages.a0_pos S).le).trans_eq (by ring)
  calc
    spacing[z]⁻¹ = 1 / spacing[z] := (one_div _).symm
    _ ≤ ((S.L : ℝ) * Real.exp (ε * dB S y z)) / spacing[y] :=
      (div_le_div_iff₀ (spacing_pos z) (spacing_pos y)).2 (by simpa only [one_mul] using hs)
    _ = _ := by rw [div_eq_mul_inv]; ring

private theorem zpow_neg_four (s : ℝ) : s ^ (-4 : ℤ) = s⁻¹ ^ (4 : ℕ) := by
  simp only [zpow_neg, zpow_ofNat, inv_pow]

set_option maxHeartbeats 1600000 in
-- The two internal block spacings are compared before spending part of the decay.
/-- The spacing ratios and the three rates leave the decay of a chain
of rate `δ / 64` at the claimed physical spacing powers. -/
private theorem projection_chain_scale_decay {δ : ℝ} (hδ : 0 ≤ δ)
    (hspace : ∀ y z : Bp S, aB S z ≤ S.L * Real.exp (δ / 2 ^ (20 : ℕ) * dB S y z) * aB S y)
    (k k' : ℕ) (hk' : k' ≤ 2) (y y' p q : Bp S) :
    spacing[y] ^ k * spacing[y'] ^ k' * spacing[p] ^ (-4 : ℤ) * spacing[q] ^ (-4 : ℤ) *
        Real.exp (-(δ / 2 * dB S y p + δ / 32 * dB S p q + δ / 2 * dB S q y')) ≤
      (S.L : ℝ) ^ 10 * spacing[y] ^ ((k : ℤ) + (k' : ℤ) - 4) * spacing[y'] ^ (-4 : ℤ) *
        Real.exp (-(δ / 64 * (dB S y p + dB S p q + dB S q y'))) := by
  let ε := δ / 2 ^ (20 : ℕ)
  let d₁ := dB S y p
  let d₂ := dB S p q
  let d₃ := dB S q y'
  let t := d₁ + d₂ + d₃
  let r := -(δ / 2 * d₁ + δ / 32 * d₂ + δ / 2 * d₃)
  have hε : 0 ≤ ε := by dsimp only [ε]; positivity
  have hd₁ : 0 ≤ d₁ := S.dF_nonneg y.1 p.1
  have hd₂ : 0 ≤ d₂ := S.dF_nonneg p.1 q.1
  have hd₃ : 0 ≤ d₃ := S.dF_nonneg q.1 y'.1
  have hdiag : dB S y y' ≤ t := by
    dsimp only [t, d₁, d₂, d₃, dB]
    linarith only [S.dF_triangle y.1 p.1 y'.1, S.dF_triangle p.1 q.1 y'.1]
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hs₁ := projection_inverse_spacing_ratio hspace y p
  have hs₂ := projection_inverse_spacing_ratio hspace y' q
  have hs₃ := projection_inverse_spacing_ratio hspace y' y
  have hs₂' : spacing[q]⁻¹ ≤ (S.L : ℝ) * spacing[y']⁻¹ * Real.exp (ε * d₃) := by
    rw [show d₃ = dB S y' q from S.dF_comm q.1 y'.1]
    exact hs₂
  have hs₃' : spacing[y]⁻¹ ≤ (S.L : ℝ) * spacing[y']⁻¹ * Real.exp (ε * dB S y y') := by
    rw [show dB S y y' = dB S y' y from S.dF_comm y.1 y'.1]
    exact hs₃
  have hRatio := PropagatorsCor.ratio_vii k k' hk' hL (spacing_pos y) (spacing_pos y')
    (spacing_pos p) (spacing_pos q) hε hd₁ hd₂ hd₃ hs₁ hs₂' hs₃' hdiag (S.dF_nonneg y.1 y'.1)
  have hy : spacing[y] ^ k * spacing[y] ^ k' * spacing[y]⁻¹ ^ (4 : ℕ) =
      spacing[y] ^ ((k : ℤ) + (k' : ℤ) - 4) := by
    rw [sub_eq_add_neg, zpow_add₀ (spacing_pos y).ne', zpow_add₀ (spacing_pos y).ne',
      zpow_natCast, zpow_natCast, zpow_neg_four]
  rw [hy, ← zpow_neg_four spacing[y']] at hRatio
  have he : Real.exp (6 * ε * t) * Real.exp r ≤ Real.exp (-(δ / 64 * t)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have hε' : 6 * ε ≤ δ / 64 := by
      dsimp only [ε]
      norm_num
      linarith
    have ht : 0 ≤ t := by dsimp only [t]; positivity
    have ht' := mul_le_mul_of_nonneg_right hε' ht
    dsimp only [r, t] at *
    nlinarith only [ht', mul_nonneg hδ hd₁, mul_nonneg hδ hd₃]
  calc
    _ = (spacing[y] ^ k * spacing[y'] ^ k' * spacing[p]⁻¹ ^ 4 * spacing[q]⁻¹ ^ 4) *
        Real.exp r := by rw [zpow_neg_four, zpow_neg_four]
    _ ≤ ((S.L : ℝ) ^ 10 * spacing[y] ^ ((k : ℤ) + (k' : ℤ) - 4) *
        spacing[y'] ^ (-4 : ℤ) * Real.exp (6 * ε * t)) * Real.exp r :=
      mul_le_mul_of_nonneg_right hRatio (Real.exp_pos _).le
    _ = ((S.L : ℝ) ^ 10 * spacing[y] ^ ((k : ℤ) + (k' : ℤ) - 4) *
        spacing[y'] ^ (-4 : ℤ)) * (Real.exp (6 * ε * t) * Real.exp r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he
      (mul_nonneg (mul_nonneg (by positivity) (zpow_nonneg (spacing_pos y).le _))
        (zpow_nonneg (spacing_pos y').le _))

private theorem projection_chain_sum_bound (S : SeqDom) {δ c : ℝ} (hδ : 0 ≤ δ)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(δ / 128 * dB S y z)) ≤ c)
    (y y' : Bp S) :
    (∑ p : Bp S, ∑ q : Bp S, Real.exp (-(δ / 64 * (dB S y p + dB S p q + dB S q y')))) ≤
      c ^ 2 * Real.exp (-(δ / 128 * dB S y y')) := by
  classical
  let E := expKernel (dB S) (δ / 64)
  have hsum' (y : Bp S) : (∑ z : Bp S, Real.exp (-((1 / 2 : ℝ) * (δ / 64) * dB S y z))) ≤ c := by
    rw [show (1 / 2 : ℝ) * (δ / 64) = δ / 128 by ring]
    exact hsum y
  have h := CoreLean.chain_summation (dB S) (fun u v => S.dF_nonneg u.1 v.1)
    (fun u v w => S.dF_triangle u.1 v.1 w.1) (1 / 2) (δ / 64) c
    (by norm_num) (by norm_num) (by positivity) hsum' 3 (by norm_num) y y'
  change (E ^ 3) y y' ≤ _ at h
  have hPower : (E ^ 3) y y' =
      ∑ p : Bp S, ∑ q : Bp S, Real.exp (-(δ / 64 * (dB S y p + dB S p q + dB S q y'))) := by
    rw [show E ^ 3 = E * (E * E) by simp [pow_succ']]
    simp only [Matrix.mul_apply, Finset.mul_sum, E, expKernel, Matrix.of_apply]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [hPower] at h
  rw [show (3 : ℕ) - 1 = 2 by norm_num, show (1 - (1 / 2 : ℝ)) * (δ / 64) = δ / 128 by ring] at h
  exact h

set_option maxHeartbeats 4200000 in
-- Expand the three actual kernels and apply the spacing comparison to each pair of block indices.
private theorem projectionKernel_norm_le_of_factors
    {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ}
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : WalkBridge.GridDirichlet S hM hR ΩD)
    {δ B_sf C_w B' cSum : ℝ} (hδ : 0 ≤ δ) (hB_sf : 0 ≤ B_sf) (hB' : 0 ≤ B')
    (hseries : RetainedWalkSeriesClaims S.L S hG hM hR hme heM hD U δ B_sf C_w)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(δ / 128 * dB S y z)) ≤ cSum)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S U y x ∈ G.complexified)
    (L R : Op) (k k' : ℕ) (hk' : k' ≤ 2) (y y' : Bp S) (x x' : Fine)
    (hLeft : ∀ p : Bp S, ∀ W ∈ G.lieC,
      ‖projectionLeftKernel hG U (S.ef ⁻¹' ΩD) L x p W‖ ≤
        2 * B' * spacing[y] ^ k * spacing[p] ^ (-4 : ℤ) *
          Real.exp (-(δ / 2 * dB S y p)) * ‖W‖)
    (hRight : ∀ q : Bp S, ∀ W ∈ G.lieC,
      ‖projectionRightKernel hG U (S.ef ⁻¹' ΩD) R q x' W‖ ≤
        (N : ℝ) * (2 * B' * spacing[y'] ^ k' * spacing[q] ^ (-4 : ℤ) *
          Real.exp (-(δ / 2 * dB S y' q))) * ‖W‖)
    (Z : Mat) (hZ : Z ∈ G.lieC) :
    ‖projectionKernel hG U (S.ef ⁻¹' ΩD) L R x x' Z‖ ≤
      4 * (N : ℝ) * (S.L : ℝ) ^ 10 * cSum ^ 2 * B' ^ 2 * (96 * B_sf) *
        spacing[y] ^ ((k : ℤ) + (k' : ℤ) - 4) * spacing[y'] ^ (-4 : ℤ) *
          Real.exp (-(δ / 128 * dB S y y')) * ‖Z‖ := by
  classical
  let D := S.ef ⁻¹' ΩD
  let A := 4 * (N : ℝ) * B' ^ 2 * (96 * B_sf) * ‖Z‖
  let coeff := A * ((S.L : ℝ) ^ 10 * spacing[y] ^ ((k : ℤ) + (k' : ℤ) - 4) * spacing[y'] ^ (-4 : ℤ))
  let term (p q : Bp S) :=
    ((spacing[p] : ℂ) ^ 4 * (spacing[q] : ℂ) ^ 4) •
      projectionLeftKernel hG U D L x p
        (projectionMiddleKernel hG U D p q (projectionRightKernel hG U D R q x' Z))
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hCoeff : 0 ≤ coeff := by
    have hy := (spacing_pos y).le
    have hy' := (spacing_pos y').le
    dsimp only [coeff]
    positivity
  have hcancel (p : Bp S) : spacing[p] ^ (4 : ℕ) * spacing[p] ^ (-4 : ℤ) = 1 := by
    rw [zpow_neg_four, inv_pow]
    exact mul_inv_cancel₀ (pow_ne_zero _ (spacing_pos p).ne')
  have hterm (p q : Bp S) : ‖term p q‖ ≤
      coeff * Real.exp (-(δ / 64 * (dB S y p + dB S p q + dB S q y'))) := by
    let W := projectionRightKernel hG U D R q x' Z
    let V := projectionMiddleKernel hG U D p q W
    let bL := 2 * B' * spacing[y] ^ k * spacing[p] ^ (-4 : ℤ) * Real.exp (-(δ / 2 * dB S y p))
    let bC := (96 * B_sf) * spacing[p] ^ (-4 : ℤ) * spacing[q] ^ (-4 : ℤ) *
      Real.exp (-(δ / 32 * dB S p q))
    let bR := (N : ℝ) * (2 * B' * spacing[y'] ^ k' * spacing[q] ^ (-4 : ℤ) *
      Real.exp (-(δ / 2 * dB S q y')))
    have hp := (spacing_pos p).le
    have hq := (spacing_pos q).le
    have hy := (spacing_pos y).le
    have hy' := (spacing_pos y').le
    have hWmem : W ∈ G.lieC := projectionRightKernel_mem_lieC hG U D R q x' Z (hW q.1 q.2)
    have hVmem : V ∈ G.lieC := projectionMiddleKernel_mem_lieC hG U D p q W
    have hL : ‖projectionLeftKernel hG U D L x p V‖ ≤ bL * ‖V‖ := hLeft p V hVmem
    have hC : ‖V‖ ≤ bC * ‖W‖ := retained_projection_middle_kernel_bound hG U hM hR hme heM hD
      hseries p q W
    have hR' : ‖W‖ ≤ bR * ‖Z‖ := by
      dsimp only [bR]
      rw [show dB S q y' = dB S y' q from S.dF_comm q.1 y'.1]
      exact hRight q Z hZ
    have hL₀ : 0 ≤ bL := by dsimp only [bL]; positivity
    have hC₀ : 0 ≤ bC := by dsimp only [bC]; positivity
    have hnorm := hL.trans (mul_le_mul_of_nonneg_left
      (hC.trans (mul_le_mul_of_nonneg_left hR' hC₀)) hL₀)
    let u := spacing[y] ^ k * spacing[y'] ^ k' * spacing[p] ^ (-4 : ℤ) * spacing[q] ^ (-4 : ℤ)
    let r := -(δ / 2 * dB S y p + δ / 32 * dB S p q + δ / 2 * dB S q y')
    have hexp : Real.exp (-(δ / 2 * dB S y p)) * Real.exp (-(δ / 32 * dB S p q)) *
        Real.exp (-(δ / 2 * dB S q y')) = Real.exp r := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp only [r]
      ring
    change ‖((spacing[p] : ℂ) ^ 4 * (spacing[q] : ℂ) ^ 4) •
      projectionLeftKernel hG U D L x p V‖ ≤ _
    simp only [norm_smul, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (SequenceAverages.a0_pos S).le,
      Real.norm_of_nonneg (aB_pos S p).le, Real.norm_of_nonneg (aB_pos S q).le]
    calc
      _ ≤ (spacing[p] ^ 4 * spacing[q] ^ 4) * (bL * (bC * (bR * ‖Z‖))) :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = A * (u * (Real.exp (-(δ / 2 * dB S y p)) * Real.exp (-(δ / 32 * dB S p q)) *
          Real.exp (-(δ / 2 * dB S q y')))) *
          (spacing[p] ^ 4 * spacing[p] ^ (-4 : ℤ)) * (spacing[q] ^ 4 * spacing[q] ^ (-4 : ℤ)) := by
        dsimp only [A, u, bL, bC, bR]
        ring
      _ = A * (u * Real.exp r) := by rw [hcancel p, hcancel q, mul_one, mul_one, hexp]
      _ ≤ coeff * Real.exp (-(δ / 64 * (dB S y p + dB S p q + dB S q y'))) := by
        have hprod := projection_chain_scale_decay hδ hseries.2.2.1 k k' hk' y y' p q
        exact (mul_le_mul_of_nonneg_left hprod hA).trans_eq (by dsimp only [coeff]; ring)
  rw [projectionKernel_three_factors]
  change ‖∑ p : Bp S, ∑ q : Bp S, term p q‖ ≤ _
  calc
    _ ≤ ∑ p : Bp S, ∑ q : Bp S, ‖term p q‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => norm_sum_le _ _)
    _ ≤ ∑ p : Bp S, ∑ q : Bp S,
        coeff * Real.exp (-(δ / 64 * (dB S y p + dB S p q + dB S q y'))) :=
      Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => hterm p q
    _ = coeff * ∑ p : Bp S, ∑ q : Bp S, Real.exp (-(δ / 64 * (dB S y p + dB S p q + dB S q y'))) :=
      by simp only [Finset.mul_sum]
    _ ≤ coeff * (cSum ^ 2 * Real.exp (-(δ / 128 * dB S y y'))) :=
      mul_le_mul_of_nonneg_left (projection_chain_sum_bound S hδ hsum y y') hCoeff
    _ = _ := by dsimp only [coeff, A]; ring

/-- The identity or a signed first difference on a scalar form. -/
noncomputable def projectionDifference (S : SeqDom) (U : Config N (SequenceAverages.N0 S)) :
    Option (Bool × Fin 4) → Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)
  | none => 1
  | some (b, κ) => physicalScalarDifference S U b κ

/-- Output spacing power of the scalar inverse with the specified difference. -/
def projectionSpacingPower : Option (Bool × Fin 4) → ℕ
  | none => 2
  | some _ => 1

private theorem projection_factor_coefficient_mono {B B' s w r : ℝ} (hB : B ≤ B')
    (hs : 0 ≤ s) (hw : 0 ≤ w) (hr : 0 ≤ r) :
    2 * B * s * (w * r) ≤ 2 * B' * s * w * r := by
  calc
    _ ≤ 2 * B' * s * (w * r) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by norm_num)) hs) (mul_nonneg hw hr)
    _ = _ := by ring

set_option maxHeartbeats 2500000 in
-- The two previously bounded kernel factors are used at the two independent choices of difference.
/-- The physical projection kernel of clause (vii), with an identity or
a signed first difference on either side. -/
theorem retained_projection_kernel_bound
    {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ}
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM) (hM₃ : 3 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : WalkBridge.GridDirichlet S hM hR ΩD)
    {δ B_sf B C_w B' cSum : ℝ} (hδ : 0 ≤ δ) (hC_w : 0 ≤ C_w) (hB_sf : 0 ≤ B_sf) (hB : 0 ≤ B)
    (hB₀ : 96 * B_sf ≤ B') (hB₁ : 96 * B ≤ B')
    (hseries : RetainedWalkSeriesClaims S.L S hG hM hR hme heM hD U δ B_sf C_w)
    (hpoint : ScalarWalkPlainPointwiseClaims hM hR hme heM hD U C_w B_sf B (δ / 2))
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(δ / 128 * dB S y z)) ≤ cSum)
    (hU : ∀ μ x, U μ x ∈ G.complexified)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S U y x ∈ G.complexified)
    (hWnorm : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hK : IsUnit (ckern (piD (S.ef ⁻¹' ΩD)) (DeltaS S.toDomSeq U (Wf S U))))
    (s t : Option (Bool × Fin 4)) (y y' : Bp S) (Z : Mat) (hZ : Z ∈ G.lieC) {x x' : Fine}
    (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1)
    (hx' : x' ∈ Blk S.toDomSeq (S.toDomSeq.sc y'.1) y'.1) :
    let D := S.ef ⁻¹' ΩD
    ‖projectionKernel hG U D (projectionDifference S U s) (projectionDifference S U t) x x' Z‖ ≤
      4 * (N : ℝ) * (S.L : ℝ) ^ 10 * cSum ^ 2 * B' ^ 2 * (96 * B_sf) *
        spacing[y] ^ ((projectionSpacingPower s : ℤ) + (projectionSpacingPower t : ℤ) - 4) *
        spacing[y'] ^ (-4 : ℤ) * Real.exp (-(δ / 128 * dB S y y')) * ‖Z‖ := by
  intro D
  have hB' : 0 ≤ B' := (mul_nonneg (by norm_num) hB_sf).trans hB₀
  have ht : projectionSpacingPower t ≤ 2 := by cases t <;> simp [projectionSpacingPower]
  apply projectionKernel_norm_le_of_factors hG U hM hR hme heM hD hδ hB_sf hB'
    hseries hsum hW _ _ _ _ ht y y' x x' _ _ Z hZ
  · intro p W hW'
    have hp := (spacing_pos p).le
    have hy := (spacing_pos y).le
    have hl := retained_projection_left_kernel_bounds hG U hM hR hme heM hM₃ hD hC_w hB_sf hB
      hseries hpoint hU hW hWnorm hK y p W hW' hx
    cases s with
    | none =>
        dsimp only [projectionDifference, projectionSpacingPower]
        exact hl.1.trans (mul_le_mul_of_nonneg_right
          (projection_factor_coefficient_mono hB₀ (sq_nonneg _) (zpow_nonneg hp _) (Real.exp_pos _).le)
          (norm_nonneg _))
    | some b =>
        simp only [projectionDifference, projectionSpacingPower, pow_one]
        exact (hl.2 b.1 b.2).trans (mul_le_mul_of_nonneg_right
          (projection_factor_coefficient_mono hB₁ hy (zpow_nonneg hp _) (Real.exp_pos _).le)
          (norm_nonneg _))
  · intro q W hW'
    have hq := (spacing_pos q).le
    have hy' := (spacing_pos y').le
    have hr := retained_projection_right_kernel_bounds hG U hM hR hme heM hM₃ hD hC_w hB_sf hB
      hseries hpoint hU hW hWnorm hK y' q W hW' hx'
    cases t with
    | none =>
        dsimp only [projectionDifference, projectionSpacingPower]
        exact hr.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (projection_factor_coefficient_mono hB₀ (sq_nonneg _) (zpow_nonneg hq _) (Real.exp_pos _).le)
          (Nat.cast_nonneg _)) (norm_nonneg _))
    | some b =>
        simp only [projectionDifference, projectionSpacingPower, pow_one]
        exact (hr.2 b.1 b.2).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (projection_factor_coefficient_mono hB₁ hy' (zpow_nonneg hq _) (Real.exp_pos _).le)
          (Nat.cast_nonneg _)) (norm_nonneg _))

end CoreLean.WalkLocal
