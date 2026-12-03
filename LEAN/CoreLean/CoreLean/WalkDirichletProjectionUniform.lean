import CoreLean.WalkDirichletProjectionComparison
import CoreLean.WalkBlockDirichletUniform
import CoreLean.WalkVectorDirichletProjectionTranspose

/-! Uniform size of the five terms in the interior projection comparison. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox
  SequenceOperators CompressedInverse BlockCalc

/-- The coefficient of the five-term projection difference. -/
noncomputable def projectionDifferenceCoeff (S T : SeqDom) (N : ℕ)
    (α C1 C2 bX bXl bC bCl δ cSigma cT : ℝ) : ℝ :=
  let c := (S.toContSeq).c1 (7 / 16) (dsf0 S)
  let r := 48 * max 0 (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) * c
  let Bl := SequenceAverages.a0 T ^ 2 * Real.sqrt N * max 0 (scalarValueCoeff T N (dsf0 S))
  let B := SequenceAverages.a0 S ^ 2 * Real.sqrt N *
      (48 * max 0 (scalarValueCoeff S N (dsf0 S)) * c / (1 - r))
  let d := (SequenceAverages.a0 S ^ 2)⁻¹ * Real.sqrt N * 32 * Real.exp (6 * (7 / 16 * dsf0 S))
  let E := Real.exp (-(7 / 32 * dsf0 S * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2)))
  let bL := (SequenceAverages.a0 T ^ 2 * Real.sqrt N) * scalarGradientCoeff T N α (dsf0 S)
  let bG := scalarSourceGradientCoeff S N α C1 C2
  let bD := B * d * Bl * (S.L : ℝ) ^ 2 * E
  let large := (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3
  let r₁ := cT * (S.L : ℝ) ^ 4 * (bXl * (bCl * Real.exp (-(δ / 2 * large))))
  let r₂ := cSigma * (S.L : ℝ) ^ 4 * (blockMiddleCoeff S T N α C1 C2 * bCl)
  let r₃ := cSigma * (S.L : ℝ) ^ 4 * (bX * bCl)
  let bCd := cSigma * (bC * r₁) + cSigma * (bC * r₂) +
      cSigma * (bC * r₃) * Real.exp (-(δ / 16 * large))
  let ρ := δ / 8
  let gap := large / 4
  let bA := SequenceAverages.a0 S ^ 2 * Real.sqrt N *
      (48 * scalarFirstGradientCoeff S N α (dsf0 S) C1 * c / (1 - r))
  let bRlocal := SequenceAverages.a0 T ^ 2 * Real.sqrt N * scalarValueCoeff T N (dsf0 S)
  let b₁ := cSigma * (S.L : ℝ) ^ 3 *
      (2 * (bA * d * Bl * Real.sqrt N * E) * (cSigma * (S.L : ℝ) * (bC * (2 * bG))))
  let b₂ := cSigma * (S.L : ℝ) ^ 3 * (2 * bL * (cSigma * (S.L : ℝ) * (bCd * (2 * bG))))
  let b₃ := cSigma * (S.L : ℝ) ^ 3 * (2 * bL * (cSigma * (S.L : ℝ) * (bCl * (2 * bD))))
  let b₄ := projectionExteriorCoeff S cSigma bA bC bG ρ gap
  let b₅ := projectionExteriorCoeff T cT bL bCl bRlocal ρ gap
  b₁ + b₂ + b₃ + b₄ + b₅

private theorem scalarValueCoeff_congr {S T : SeqDom} (h : T.L = S.L) (N : ℕ) (δ : ℝ) :
    scalarValueCoeff T N δ = scalarValueCoeff S N δ := by
  have hc (V : SeqDom) : V.toContSeq.L = V.L := rfl
  simp only [scalarValueCoeff, Cv, SFBounds.C2, CTh, CF, Csc, Summation.ContSeq.c1, hc, h]

private theorem scalarGradientCoeff_congr {S T : SeqDom} (h : T.L = S.L) (N : ℕ) (α δ : ℝ) :
    scalarGradientCoeff T N α δ = scalarGradientCoeff S N α δ := by
  have hc (V : SeqDom) : V.toContSeq.L = V.L := rfl
  simp only [scalarGradientCoeff, Cg, Cd, SFBounds.C2, CTh, CF, Csc, Summation.ContSeq.c1, hc, h]

/-- The same five terms in units where the fine spacing is one. The
last four exponential factors record the separation of the blocks.
`sourceDecay` appears in the bound for the global source gradient. -/
private noncomputable def projectionDifferenceNormalized (S : SeqDom) (N : ℕ)
    (α C1 x xl k kl cSigma cT inverseRemaining sourceDecay e eHalf eSixteenth eExterior : ℝ) : ℝ :=
  let L := (S.L : ℝ)
  let δs := dsf0 S
  let n := Real.sqrt N
  let c := S.toContSeq.c1 (7 / 16) δs
  let val := scalarValueCoeff S N δs
  let bl := n * max 0 val
  let B := n * (48 * max 0 val * c * inverseRemaining)
  let d := n * 32 * Real.exp (6 * (7 / 16 * δs))
  let gL := n * scalarGradientCoeff S N α δs
  let gA := n * (48 * scalarFirstGradientCoeff S N α δs C1 * c * inverseRemaining)
  let gG := bl * Real.exp (4 * (7 / 8 * δs)) + B * d * bl * L ^ 2 * sourceDecay
  let mid := 2 * n * (2 * (n * n)) *
    (B * (B * d * bl * L ^ 2 * S.toContSeq.c1 (7 / 64) δs) +
      L ^ 4 * (B * d * bl ^ 2 * c))
  let cd := cSigma * (k * (cT * L ^ 4 * (xl * (kl * eHalf)))) +
    cSigma * (k * (cSigma * L ^ 4 * (mid * e * kl))) +
    cSigma * (k * (cSigma * L ^ 4 * (x * kl))) * eSixteenth
  cSigma * L ^ 3 * (2 * (gA * d * bl * n * e) * (cSigma * L * (k * (2 * gG)))) +
    cSigma * L ^ 3 * (2 * gL * (cSigma * L * (cd * (2 * gG)))) +
    cSigma * L ^ 3 * (2 * gL * (cSigma * L * (kl * (2 * (B * d * bl * L ^ 2 * e))))) +
    2 * (cSigma ^ 2 * L ^ 5 * ((gA * 2) * k * (2 * gG)) * eExterior) +
    2 * (cT ^ 2 * L ^ 5 * ((gL * 2) * kl * (2 * (n * val))) * eExterior)

set_option maxHeartbeats 5500000 in
-- The four input coefficients carry powers four and minus four of the same fine spacing.
private theorem projectionDifference_normalize (S T : SeqDom) (N : ℕ)
    (α C1 C2 x xl k kl δ cSigma cT : ℝ) (hL : T.L = S.L)
    (ha : SequenceAverages.a0 T = SequenceAverages.a0 S) :
    let a := SequenceAverages.a0 S
    let L := (S.L : ℝ)
    let large := L ^ S.mM / L ^ 3
    let r := 48 * max 0 (Cw S N (dsf0 S) α C1 C2 / L ^ S.mM) * S.toContSeq.c1 (7 / 16) (dsf0 S)
    let E := Real.exp (-(7 / 32 * dsf0 S * (large - 2)))
    projectionDifferenceCoeff S T N α C1 C2 (a ^ 4 * x) (a ^ 4 * xl) ((a ^ 4)⁻¹ * k) ((a ^ 4)⁻¹ * kl)
        δ cSigma cT =
      projectionDifferenceNormalized S N α C1 x xl k kl cSigma cT (1 - r)⁻¹ E
        E (Real.exp (-(δ / 2 * large))) (Real.exp (-(δ / 16 * large)))
        (Real.exp (-(δ / 8 / 16 * (large / 4)))) := by
  dsimp only
  have hap := (SequenceAverages.a0_pos S).ne'
  simp only [projectionDifferenceCoeff, projectionDifferenceNormalized, scalarSourceGradientCoeff,
    blockMiddleCoeff, projectionExteriorCoeff, ha, scalarValueCoeff_congr hL, scalarGradientCoeff_congr hL,
    hL, div_eq_mul_inv]
  have hc : T.toContSeq.c1 (7 * (16 : ℝ)⁻¹) (dsf0 S) = S.toContSeq.c1 (7 * (16 : ℝ)⁻¹) (dsf0 S) := by
    have hx (V : SeqDom) : V.toContSeq.L = V.L := rfl
    simp only [Summation.ContSeq.c1, hx, hL]
  rw [hc]
  generalize (1 - 48 * max 0 (Cw S N (dsf0 S) α C1 C2 * ((S.L : ℝ) ^ S.mM)⁻¹) *
    S.toContSeq.c1 (7 * (16 : ℝ)⁻¹) (dsf0 S))⁻¹ = R
  generalize SequenceAverages.a0 S = a at *
  field_simp [hap]

private theorem projection_C2_nonneg (S : SeqDom) (N : ℕ) :
    0 ≤ SFBounds.C2 S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) := by
  have hc : 0 ≤ S.toContSeq.c1 (1 / 2) (dsf0 S) := by unfold Summation.ContSeq.c1; positivity
  unfold SFBounds.C2 SFLocal.Ksf CTh CF Csc
  positivity

private theorem scalarGradientCoeff_mono (S : SeqDom) (N : ℕ) {α A : ℝ} (hα : α ≤ A) :
    scalarGradientCoeff S N α (dsf0 S) ≤ scalarGradientCoeff S N A (dsf0 S) := by
  unfold scalarGradientCoeff Cg
  gcongr <;> first | exact projection_C2_nonneg S N | unfold Csc; positivity

private theorem scalarGradientCoeff_nonneg_of_small (S : SeqDom) (N : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    0 ≤ scalarGradientCoeff S N α (dsf0 S) := by
  have hc : 0 ≤ S.toContSeq.c1 (1 / 2) (dsf0 S) := by unfold Summation.ContSeq.c1; positivity
  have hC2 := projection_C2_nonneg S N
  have hkh := (by norm_num : (0 : ℝ) ≤ 472).trans (SFLocal.KH_ge (1 / 2) (by norm_num))
  have hkd := (by norm_num : (0 : ℝ) ≤ 472).trans
    (SFLocal.KD_ge (1 / 2) (by norm_num) (by norm_num))
  have hCsc : 0 ≤ Csc S N := by unfold Csc; positivity
  have hCTh : 0 ≤ CTh S (dsf0 S) (Csc S N) := by unfold CTh CF; positivity
  have hKsfb : 0 ≤ SFLocal.Ksfb (4 * N * (S.L : ℝ) ^ 4) (1 / 2) := by
    unfold SFLocal.Ksfb
    positivity
  have hCd : 0 ≤ Cd S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) := by unfold Cd; positivity
  unfold scalarGradientCoeff Cg
  positivity

/-- This constant uses the fixed lattice ratio, matrix dimension and
upper field strength. It has no fine-spacing or large-block factors. -/
noncomputable def projectionDifferenceConstant (S : SeqDom) (N : ℕ)
    (A C1 x xl k kl δ cSigma cT : ℝ) : ℝ :=
  let E := Real.exp (7 / 16 * dsf0 S)
  let rate := min (7 / 32 * dsf0 S) (δ / 512)
  projectionDifferenceNormalized S N A C1 x xl k kl cSigma cT 2 E E 1 1 1 *
    ((S.L : ℝ) ^ 3 / rate)

theorem projectionDifferenceConstant_nonneg (S : SeqDom) (N : ℕ)
    (A C1 x xl k kl δ cSigma cT : ℝ) (hA : 0 ≤ A)
    (hx : 0 ≤ x) (hxl : 0 ≤ xl) (hk : 0 ≤ k) (hkl : 0 ≤ kl)
    (hδ : 0 ≤ δ) (hcS : 0 ≤ cSigma) (hcT : 0 ≤ cT) :
    0 ≤ projectionDifferenceConstant S N A C1 x xl k kl δ cSigma cT := by
  have hd : 0 ≤ dsf0 S := by unfold dsf0; positivity
  have hg := scalarGradientCoeff_nonneg_of_small S N hA
  have hga := scalarFirstGradientCoeff_nonneg S N A (dsf0 S) C1
  have hc0 : 0 ≤ S.toContSeq.c1 (7 / 16) (dsf0 S) := by unfold Summation.ContSeq.c1; positivity
  have hc1 : 0 ≤ S.toContSeq.c1 (7 / 64) (dsf0 S) := by unfold Summation.ContSeq.c1; positivity
  have hval : 0 ≤ scalarValueCoeff S N (dsf0 S) := by
    have hC2 := projection_C2_nonneg S N
    have hCsc : 0 ≤ Csc S N := by unfold Csc; positivity
    unfold scalarValueCoeff Cv
    positivity
  dsimp only [projectionDifferenceConstant, projectionDifferenceNormalized]
  positivity

set_option maxHeartbeats 5500000 in
-- Factor the same exponential out of the five normalized coefficients.
/-- The sum of the five interior comparison coefficients has the
inverse-large-block bound at uniform normalized kernel coefficients. -/
theorem projectionDifferenceCoeff_le_inverse_size (S T : SeqDom) (N : ℕ)
    (α A C1 C2 x xl k kl δ cSigma cT : ℝ) (hL : T.L = S.L)
    (ha : SequenceAverages.a0 T = SequenceAverages.a0 S)
    (hα : 0 ≤ α) (hαA : α ≤ A) (hx : 0 ≤ x) (hxl : 0 ≤ xl) (hk : 0 ≤ k) (hkl : 0 ≤ kl)
    (hδ : 0 < δ) (hcS : 0 ≤ cSigma) (hcT : 0 ≤ cT)
    (hr : 48 * max 0 (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) *
      S.toContSeq.c1 (7 / 16) (dsf0 S) ≤ 1 / 2) :
    let a := SequenceAverages.a0 S
    projectionDifferenceCoeff S T N α C1 C2 (a ^ 4 * x) (a ^ 4 * xl) ((a ^ 4)⁻¹ * k) ((a ^ 4)⁻¹ * kl)
        δ cSigma cT ≤
      projectionDifferenceConstant S N A C1 x xl k kl δ cSigma cT / (S.L : ℝ) ^ S.mM := by
  dsimp only
  rw [projectionDifference_normalize S T N α C1 C2 x xl k kl δ cSigma cT hL ha]
  let L := (S.L : ℝ)
  let M := L ^ S.mM
  let large := M / L ^ 3
  let E := Real.exp (7 / 16 * dsf0 S)
  let t := min (7 / 32 * dsf0 S) (δ / 512)
  let w := Real.exp (-(t * large))
  let r := 48 * max 0 (Cw S N (dsf0 S) α C1 C2 / M) * S.toContSeq.c1 (7 / 16) (dsf0 S)
  let e := Real.exp (-(7 / 32 * dsf0 S * (large - 2)))
  have hL₀ : 0 < L := by dsimp only [L]; exact_mod_cast S.Lpos
  have hM : 0 < M := pow_pos hL₀ _
  have hlarge : 0 < large := div_pos hM (pow_pos hL₀ _)
  have ht : 0 < t := by
    have hd : 0 < dsf0 S := by unfold dsf0; positivity
    exact lt_min (by positivity) (by positivity)
  have hrem : 0 < 1 - r := by change r ≤ 1 / 2 at hr; linarith
  have hrem' : (1 - r)⁻¹ ≤ 2 := by
    rw [← one_div, div_le_iff₀ hrem]
    change r ≤ 1 / 2 at hr
    linarith
  have hw : w ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht.le hlarge.le))
  have he : e ≤ E * w := by
    dsimp only [e, E, w]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hb := mul_le_mul_of_nonneg_right (min_le_left (7 / 32 * dsf0 S) (δ / 512)) hlarge.le
    change t * large ≤ _ at hb
    linarith only [hb]
  have he₁ : e ≤ E := he.trans (mul_le_of_le_one_right (Real.exp_pos _).le hw)
  have hdecay (s : ℝ) (hs : t ≤ s) : Real.exp (-(s * large)) ≤ w :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hs hlarge.le))
  have htδ : t ≤ δ / 512 := min_le_right _ _
  have hhalf := hdecay (δ / 2) (by linarith)
  have hSixteenth := hdecay (δ / 16) (by linarith)
  have hExterior : Real.exp (-(δ / 8 / 16 * (large / 4))) ≤ w := by
    rw [show δ / 8 / 16 * (large / 4) = (δ / 512) * large by ring]
    exact hdecay _ htδ
  have hg₀ := scalarGradientCoeff_nonneg_of_small S N hα
  have hg₁ := scalarGradientCoeff_nonneg_of_small S N (hα.trans hαA)
  have hg := scalarGradientCoeff_mono S N hαA
  have hga₀ := scalarFirstGradientCoeff_nonneg S N α (dsf0 S) C1
  have hga₁ := scalarFirstGradientCoeff_nonneg S N A (dsf0 S) C1
  have hga : scalarFirstGradientCoeff S N α (dsf0 S) C1 ≤ scalarFirstGradientCoeff S N A (dsf0 S) C1 := by
    unfold scalarFirstGradientCoeff
    exact add_le_add (max_le_max le_rfl hg) le_rfl
  have hc0 : 0 ≤ S.toContSeq.c1 (7 / 16) (dsf0 S) := by unfold Summation.ContSeq.c1; positivity
  have hc1 : 0 ≤ S.toContSeq.c1 (7 / 64) (dsf0 S) := by unfold Summation.ContSeq.c1; positivity
  have hval : 0 ≤ scalarValueCoeff S N (dsf0 S) := by
    have hC2 := projection_C2_nonneg S N
    unfold scalarValueCoeff Cv
    have hCsc : 0 ≤ Csc S N := by unfold Csc; positivity
    positivity
  have hi : 0 ≤ (1 - r)⁻¹ := inv_nonneg.mpr hrem.le
  have hv : 0 ≤ projectionDifferenceNormalized S N A C1 x xl k kl cSigma cT 2 E E 1 1 1 := by
    dsimp only [projectionDifferenceNormalized]
    positivity
  have hmain :
      projectionDifferenceNormalized S N α C1 x xl k kl cSigma cT (1 - r)⁻¹ e e
        (Real.exp (-(δ / 2 * large))) (Real.exp (-(δ / 16 * large)))
        (Real.exp (-(δ / 8 / 16 * (large / 4)))) ≤
      projectionDifferenceNormalized S N A C1 x xl k kl cSigma cT 2 E (E * w) w w w := by
    dsimp only [projectionDifferenceNormalized]
    gcongr
  have hi' : w ≤ (L ^ 3 / t) / M := by
    have hpos : 0 < t * large := mul_pos ht hlarge
    calc
      w ≤ (t * large)⁻¹ := by
        dsimp only [w]
        rw [Real.exp_neg]
        exact inv_anti₀ hpos ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
      _ = _ := by
        dsimp only [large]
        field_simp [ht.ne', hL₀.ne', hM.ne']
  refine hmain.trans ?_
  have hfactor :
      projectionDifferenceNormalized S N A C1 x xl k kl cSigma cT 2 E (E * w) w w w =
      projectionDifferenceNormalized S N A C1 x xl k kl cSigma cT 2 E E 1 1 1 * w := by
    dsimp only [projectionDifferenceNormalized]
    ring
  rw [hfactor]
  exact (mul_le_mul_of_nonneg_left hi' hv).trans_eq (by
    dsimp only [projectionDifferenceConstant, L, M, t, E]
    ring)

/-- Changing the auxiliary sequence at a fixed lattice ratio changes
neither the scalar constants nor the projection prefactor. -/
theorem projectionDifferenceConstant_congr {S T : SeqDom} (h : T.L = S.L)
    (N : ℕ) (A C1 x xl k kl δ cSigma cT : ℝ) :
    projectionDifferenceConstant T N A C1 x xl k kl δ cSigma cT =
      projectionDifferenceConstant S N A C1 x xl k kl δ cSigma cT := by
  have hd : dsf0 T = dsf0 S := by simp only [dsf0, h]
  have hc (a b : ℝ) : T.toContSeq.c1 a b = S.toContSeq.c1 a b := by
    have hL (V : SeqDom) : V.toContSeq.L = V.L := rfl
    simp only [Summation.ContSeq.c1, hL, h]
  simp only [projectionDifferenceConstant, projectionDifferenceNormalized, h, hd, hc,
    scalarValueCoeff_congr h, scalarGradientCoeff_congr h, scalarFirstGradientCoeff]

section

open scoped Matrix.Norms.L2Operator
variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Op" => Module.End ℂ (Fine → Mat)

set_option maxHeartbeats 3200000 in
-- Apply the uniform coefficient estimate to the assembled comparison.
open scoped Classical in
/-- The interior projection difference has a uniform inverse-large-block
bound once the block operators and their inverses have their normalized
order-four and order-minus-four bounds. -/
theorem block_dirichlet_projection_difference_uniform (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {α A C1 C2 : ℝ} (hα : 0 ≤ α) (hαA : α ≤ A)
    (hC10 : 0 ≤ C1)
    (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C2 * (|a| * |b|))
    (hsum : (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∃ F : ClippedScalarFrame T D U α (dsf0 S), ∀ μ z, z ∈ nearD T D →
        U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (hK : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q))
        (scalarCubeOp hM hR hme heM hD U q)))
    (hsmall : 48 * (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) *
      (S.toContSeq).c1 (7 / 16) (dsf0 S) ≤ 1 / 2)
    (hgroup : ∀ μ x, U μ x ∈ G.complexified)
    (hcomm : ∀ f, piF0 hG Set.univ (DeltaS S.toDomSeq U (Wf S U) f) =
      DeltaS S.toDomSeq U (Wf S U) (piF0 hG Set.univ f))
    (hU : ∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWT : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y, ∀ Z : Mat,
        ‖Ad (Wf T U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hcommT : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ f, piF0 hG Set.univ (DeltaS T.toDomSeq U (Wf T U) f) =
        DeltaS T.toDomSeq U (Wf T U) (piF0 hG Set.univ f))
    (hεT : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤ 7 / 16 * dsf0 S)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hML : 6 * S.L + 12 ≤ S.L ^ S.mM)
    (Yo Yi : Finset (Bp S)) (hYo : Yo ⊆ inF hM hR (q := q)) (hYi : Yi ⊆ inF hM hR (q := q))
    (hside : Yi ⊆ projectionNearF hM hR q ∨ Yo ⊆ projectionNearF hM hR q)
    (κ ν : Fin 4) {x xl k kl δ cSigma cT : ℝ}
    (hx : 0 ≤ x) (hxl : 0 ≤ xl) (hk : 0 ≤ k) (hkl : 0 ≤ kl)
    (hδ : 0 < δ) (hδd : δ ≤ 7 / 64 * dsf0 S)
    (hε : 64 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ δ / 8)
    (hεloc : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      64 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ δ / 8)
    (hsumSigma : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(δ / 8 / 16 * dB S y z)) ≤ cSigma)
    (hsumS : (S.toContSeq).r1 (7 / 64) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hsumT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      (T.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ)) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := S.ef ⁻¹' ΩD
    let C := scalarCubeDir (S := S) hM hR hme heM hD q
    let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    let Fl : Op := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
    let Cg := blockSiteInverse hG S D U

    let a := SequenceAverages.a0 S
    let bX := a ^ 4 * x
    let bXl := a ^ 4 * xl
    let bC := (a ^ 4)⁻¹ * k
    let bCl := (a ^ 4)⁻¹ * kl
    let P := PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    let Pl : Op := PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
    IsUnit (ckern (piB S hG D) (Mop F (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U)
      (QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U))) →
    IsUnit (ckern (piB T hG C) (Mop Fl (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U)
      (QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) U))) →
    BB (aB S) (dB S) (blockSiteOp hG S D U) (nrmD S) (nrmD S)
      Finset.univ Finset.univ bX 4 δ →
    BB (aB T) (dB T) (blockSiteOp hG T C U) (nrmD T) (nrmD T)
      Finset.univ Finset.univ bXl 4 (δ / 2) →
    BB (aB S) (dB S) Cg (nrmD S) (nrmD S) Finset.univ Finset.univ bC (-4) (δ / 2) →
    BB (aB T) (dB T) (blockSiteInverse hG T C U) (nrmD T) (nrmD T)
      Finset.univ Finset.univ bCl (-4) δ →
    (∀ y : Bp T, ∑ z : Bp T, Real.exp (-(δ / 8 / 16 * dB T y z)) ≤ cT) →
    BB (aB S) (dB S) (fun f => hmul (blkI S Yo)
      ((DfwL S U κ * (P - Pl) * DbwL S U ν : Op) (hmul (blkI S Yi) f)))
      (nrmB S) (nrmB S) Yo Yi
      (projectionDifferenceConstant S N A C1 x xl k kl δ cSigma cT / (S.L : ℝ) ^ S.mM)
      (-2) (δ / 8 / 8) := by
  dsimp only
  intro hGinv hLinv hX hXl hC hCl hsumLocal
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let a := SequenceAverages.a0 S
  let bX := a ^ 4 * x
  let bXl := a ^ 4 * xl
  let bC := (a ^ 4)⁻¹ * k
  let bCl := (a ^ 4)⁻¹ * kl
  have hcS : 0 ≤ cSigma := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
    (hsumSigma ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩)
  have hcT : 0 ≤ cT := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
    (hsumLocal ⟨bc T.toDomSeq 0, bc_mem_detB T 0⟩)
  have hr : 48 * max 0 (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) *
      S.toContSeq.c1 (7 / 16) (dsf0 S) ≤ 1 / 2 := by
    by_cases h : 0 ≤ Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM
    · simpa only [max_eq_right h] using hsmall
    · simp only [max_eq_left (le_of_not_ge h), mul_zero, zero_mul]
      norm_num
  have hcoef := projectionDifferenceCoeff_le_inverse_size S T N α A C1 C2 x xl k kl δ cSigma cT
    rfl rfl hα hαA hx hxl hk hkl hδ hcS hcT hr
  have hraw := block_dirichlet_projection_difference_bound hM hR hme heM hD hG U
    hM3 hC10 hC1 hC20 hC2 hsum hframe hK (hsmall.trans_lt (by norm_num))
    hgroup hcomm hU hWS hWT hcommT hεT q hq hML Yo Yi hYo hYi hside κ ν
    (bX := bX) (bXl := bXl) (bC := bC) (bCl := bCl)
    (by dsimp only [bX]; positivity) (by dsimp only [bXl]; positivity)
    (by dsimp only [bC]; positivity) (by dsimp only [bCl]; positivity)
    hδ.le hδd hε hεloc hsumSigma hsumS hsumT hGinv hLinv hX hXl hC hCl hsumLocal
  exact BB_mono (fun f y => nrmB_nonneg f y) (aB_pos S) hcoef hraw

set_option maxHeartbeats 3400000 in
-- The output window consists of the blocks meeting the cutoff stencil.
open scoped Classical in
/-- The interior projection difference in the transposed vector factor
has order zero and a uniform inverse-large-block bound. -/
theorem vector_transposed_interior_projection_bound (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {α A C1 C2 : ℝ} (hα : 0 ≤ α) (hαA : α ≤ A)
    (hC10 : 0 ≤ C1)
    (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C2 * (|a| * |b|))
    (hsum : (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∃ F : ClippedScalarFrame T D U α (dsf0 S), ∀ μ z, z ∈ nearD T D →
        U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (hK : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q))
        (scalarCubeOp hM hR hme heM hD U q)))
    (hsmall : 48 * (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) *
      (S.toContSeq).c1 (7 / 16) (dsf0 S) ≤ 1 / 2)
    (hgroup : ∀ μ x, U μ x ∈ G.complexified)
    (hcomm : ∀ f, piF0 hG Set.univ (DeltaS S.toDomSeq U (Wf S U) f) =
      DeltaS S.toDomSeq U (Wf S U) (piF0 hG Set.univ f))
    (hU : ∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWT : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y, ∀ Z : Mat,
        ‖Ad (Wf T U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hcommT : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ f, piF0 hG Set.univ (DeltaS T.toDomSeq U (Wf T U) f) =
        DeltaS T.toDomSeq U (Wf T U) (piF0 hG Set.univ f))
    (hεT : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤ 7 / 16 * dsf0 S)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hML : 6 * S.L + 12 ≤ S.L ^ S.mM)
    {x xl k kl δ cSigma cT Bv Bg cV : ℝ} (hBv : 0 ≤ Bv)
    (hx : 0 ≤ x) (hxl : 0 ≤ xl) (hk : 0 ≤ k) (hkl : 0 ≤ kl)
    (hδ : 0 < δ) (hδd : δ ≤ 7 / 64 * dsf0 S)
    (hε : 64 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ δ / 8)
    (hεloc : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      64 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ δ / 8)
    (hsumSigma : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(δ / 8 / 16 * dB S y z)) ≤ cSigma)
    (hsumS : (S.toContSeq).r1 (7 / 64) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hsumT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      (T.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    (hsumV : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(δ / 8 / 8 / 4 * dB S y z)) ≤ cV)
    (hρv : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      δ / 8 / 8 ≤ 7 / 8 * dsf1 T N)
    (hkernel : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ClippedVectorKernel T U (vectorCubeGreen hM hR hme heM hD hG U q) Bv Bg) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := S.ef ⁻¹' ΩD
    let C := scalarCubeDir (S := S) hM hR hme heM hD q
    let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    let Fl : Op := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
    let Cg := blockSiteInverse hG S D U
    let a := SequenceAverages.a0 S
    let bX := a ^ 4 * x
    let bXl := a ^ 4 * xl
    let bC := (a ^ 4)⁻¹ * k
    let bCl := (a ^ 4)⁻¹ * kl
    IsUnit (ckern (piB S hG D) (Mop F (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U)
      (QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U))) →
    IsUnit (ckern (piB T hG C) (Mop Fl (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U)
      (QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) U))) →
    BB (aB S) (dB S) (blockSiteOp hG S D U) (nrmD S) (nrmD S)
      Finset.univ Finset.univ bX 4 δ →
    BB (aB T) (dB T) (blockSiteOp hG T C U) (nrmD T) (nrmD T)
      Finset.univ Finset.univ bXl 4 (δ / 2) →
    BB (aB S) (dB S) Cg (nrmD S) (nrmD S) Finset.univ Finset.univ bC (-4) (δ / 2) →
    BB (aB T) (dB T) (blockSiteInverse hG T C U) (nrmD T) (nrmD T)
      Finset.univ Finset.univ bCl (-4) δ →
    (∀ y : Bp T, ∑ z : Bp T, Real.exp (-(δ / 8 / 16 * dB T y z)) ≤ cT) →
    let Aglob := vectorDirichletDP hG S U D
    let Aloc : Module.End ℂ (Form1 N (SequenceAverages.N0 S)) := vectorDirichletDP hG T U C
    let H := HL (N := N) (hWDir S hM hR hD q)
    let Gcube := vectorCubeGreen hM hR hme heM hD hG U q
    let I := inF hM hR (q := q)
    BB (aB S) (dB S) (H * Gcube * H * (Aglob - Aloc) * HL (blkI S I) :
      Module.End ℂ (Form1 N (SequenceAverages.N0 S)))
      (nrmB1 S) (nrmB1 S) (ptsB hM hR q) I
      ((cV * (S.L : ℝ) ^ 2 * (32 * Real.sqrt N *
        projectionDifferenceConstant S N A C1 x xl k kl δ cSigma cT * Bv)) / (S.L : ℝ) ^ S.mM)
      0 (δ / 8 / 8 / 2) := by
  classical
  dsimp only
  intro hGinv hLinv hX hXl hC hCl hsumLocal
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let I := ptsB hM hR q
  let I' := inF hM hR (q := q)
  let B := projectionDifferenceConstant S N A C1 x xl k kl δ cSigma cT
  let b := B / (S.L : ℝ) ^ S.mM
  have hcS : 0 ≤ cSigma := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
    (hsumSigma ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩)
  have hcT : 0 ≤ cT := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
    (hsumLocal ⟨bc T.toDomSeq 0, bc_mem_detB T 0⟩)
  have hb : 0 ≤ b := div_nonneg
    (projectionDifferenceConstant_nonneg S N A C1 x xl k kl δ cSigma cT
      (hα.trans hαA) hx hxl hk hkl hδ.le hcS hcT) (by positivity)
  have hI : I ⊆ projectionNearF hM hR q := ptsB_subset_projectionNearF hM hR q
  have hI' : I ⊆ I' := fun y hy => (projectionNearF_distance hM hR hqt hML y (hI hy)).1
  have hm (κ ν : Fin 4) := block_dirichlet_projection_difference_uniform hM hR hme heM hD hG U
    hM3 hα hαA hC10 hC1 hC20 hC2 hsum hframe hK hsmall hgroup hcomm hU hWS hWT hcommT hεT
    q hq hML I I' hI' (fun _ h => h) (Or.inr hI) κ ν hx hxl hk hkl hδ hδd
    hε hεloc hsumSigma hsumS hsumT hGinv hLinv hX hXl hC hCl hsumLocal
  have hεV : 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ δ / 8 / 8 / 4 := by
    linarith only [hε]
  have hv := vector_transposed_projection_difference_bound hM hR hme heM hD hG U hM3 q hq
    I' hBv hb (by positivity : 0 ≤ δ / 8 / 8) hεV hsumV hρv hkernel hm
  have he : cV * (S.L : ℝ) ^ 2 * (32 * Real.sqrt N * b * Bv) =
      cV * (S.L : ℝ) ^ 2 * (32 * Real.sqrt N * B * Bv) / (S.L : ℝ) ^ S.mM := by
    dsimp only [b]
    ring
  rw [he] at hv
  exact hv

end

end WalkLocal
end CoreLean
