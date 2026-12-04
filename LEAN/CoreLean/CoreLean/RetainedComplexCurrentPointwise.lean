import CoreLean.RetainedComplexCurrentTestDataComparison

/-! Pointwise recovery of the weighted current bound from its physical probes. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex LatticePaths
  BlockFormDirichlet LayerBump ConcretePairing PairConcrete WalkLocal SmallFieldBlocks SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (S : SeqDom)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Form" => Form1 N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Layer" => LBond S → Mat
local notation "logUnit" => (fun W : Matˣ => LogM (W : Mat))
local notation "Q[" U "]" => Qseq S (fun _ => True) logUnit U

private theorem complexCurrent_probe_recovery
    {w : Bp S → ℝ} (hw : ∀ y, 0 < w y) (A : Form) (i : Fin 4) (x : Fine)
    {M : ℝ} (hM : 0 ≤ M)
    (h : ‖pairForm1 (aC S) (sgl S i x (A i x).conjTranspose) A‖ ≤
      M * (a0 S ^ 4 * retainedAverageFineWeight S (fun y => (w y)⁻¹) 3 x * ‖(A i x).conjTranspose‖)) :
    landauSiteWeight w x * vectorBlockSpacing S x ^ (3 : ℝ) * ‖A i x‖ ≤ (N : ℝ) * M := by
  let X := A i x
  let p := landauSiteWeight w x * vectorBlockSpacing S x ^ 3
  have hwx : 0 < landauSiteWeight w x := hw _
  have hp : 0 < p := mul_pos hwx (pow_pos (vectorBlockSpacing_pos S x) _)
  have hWeight : retainedAverageFineWeight S (fun y => (w y)⁻¹) 3 x = p⁻¹ := by
    change (landauSiteWeight w x)⁻¹ * vectorBlockSpacing S x ^ (-(3 : ℝ)) = _
    rw [Real.rpow_neg (vectorBlockSpacing_pos S x).le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    dsimp [p]
    field_simp [hwx.ne', (vectorBlockSpacing_pos S x).ne']
  have hPair : a0 S ^ 4 * hs X^2 ≤ ‖pairForm1 (aC S) (sgl S i x X.conjTranspose) A‖ := by
    rw [current_single_pair, norm_mul, norm_pow, aC, Complex.norm_of_nonneg (a0_pos S).le]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [hs_sq, hs2]
    exact Complex.re_le_norm _
  have hOp := pow_le_pow_left₀ (norm_nonneg X) (opNorm_le_sqrt_mul_hs X) 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)] at hOp
  rw [hWeight, opNorm_conjTranspose] at h
  have hEst : p * ‖X‖^2 ≤ (N : ℝ) * M * ‖X‖ := by
    apply le_of_mul_le_mul_left _ (pow_pos (a0_pos S) 4)
    calc
      _ ≤ a0 S ^ 4 * (p * ((N : ℝ) * hs X^2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hOp hp.le) (by positivity)
      _ = ((N : ℝ) * p) * (a0 S ^ 4 * hs X^2) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hPair.trans h) (by positivity)).trans_eq (by
        field_simp [hp.ne']
        <;> ring)
  rw [show vectorBlockSpacing S x ^ (3 : ℝ) = vectorBlockSpacing S x ^ (3 : ℕ) by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast (vectorBlockSpacing S x) 3]
  change p * ‖X‖ ≤ _
  by_cases hX : ‖X‖ = 0
  · rw [hX, mul_zero]
    positivity
  · apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg X) (Ne.symm hX))
    simpa only [pow_two, mul_assoc] using hEst

/-- The weighted current at one fine bond follows from the inverse
probe estimates and the transported curvature pairing. -/
theorem complexCurrent_weighted_pointwise
    (hG : G.LieInput) (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (U : Cfg) (hU : LatticeKappa.IsGField G U)
    (A A' : Form) {δ C Cq B : ℝ}
    (hδ : 0 ≤ δ) (hC : 0 ≤ C) (hCq : 0 ≤ Cq) (hB : 0 ≤ B)
    {w : Bp S → ℝ} (hw : RetainedAverageWeight S δ w) :
    let V := AverageHolo.moveC U (aC S • A)
    let V' := AverageHolo.moveC U (aC S • A')
    let T := retainedComplexTestInverse S U A
    let T' := retainedComplexTestInverse S U A'
    let K := retainedAverageWeightLoss S δ
    let M := landauFieldNorm U w (A' - A)
    (∀ ξ, Q[V] (complexCurrentTestField S U (T ξ)) = ξ) →
    (∀ ξ, Q[V'] (complexCurrentTestField S U (T' ξ)) = ξ) →
    (∀ ν, T' (Q[V'] (complexCurrentTestField S U ν)) = ν) →
    (∀ u : Bp S → ℝ, RetainedAverageWeight S δ u → ∀ ξ,
      complexCurrentWeightedDataNorm S u (T ξ) ≤ C * complexCurrentWeightedDataNorm S u ξ) →
    (∀ u : Bp S → ℝ, RetainedAverageWeight S δ u → ∀ ξ,
      complexCurrentWeightedDataNorm S u (T' ξ) ≤ C * complexCurrentWeightedDataNorm S u ξ) →
    (∀ (b : LBond S) (B₀ : Form), ‖Q[V] B₀ b‖ ≤ 3 * (((S.L : ℝ)^b.scale)^4)⁻¹ *
      ∑ e ∈ layerAverageSupport S b, ‖B₀ e.2 e.1‖) →
    (∀ (b : LBond S) (B₀ : Form), w (layerInitialCenter b) * ‖Q[V'] B₀ b - Q[V] B₀ b‖ ≤
      (Cq * M) * (((S.L : ℝ)^b.scale)^4)⁻¹ * ∑ e ∈ layerAverageSupport S b, ‖B₀ e.2 e.1‖) →
    (∀ ν, ‖complexCurrent_test_pair S hG U V' ν‖ ≤ 128000 * currentDataNorm ν ∧
      ‖complexCurrent_test_pair S hG U V' ν - complexCurrent_test_pair S hG U V ν‖ ≤
      12800000 * B * M * complexCurrentWeightedDataNorm S (fun y => (w y)⁻¹) ν) →
    landauValueNorm w (-3) (retainedComplexCurrent S hG U T' A' - retainedComplexCurrent S hG U T A) ≤
      ((N : ℝ) * (128000 * C * (24 * K + 24 * 1280 * K^2 * (C * (72 * K))) * Cq +
        12800000 * B * (C * (72 * K)))) * M := by
  intro V V' T T' K M hRight hRight' hLeft' hInv hInv' hRow hDiff hFlux
  let J := retainedComplexCurrent S hG U T A
  let J' := retainedComplexCurrent S hG U T' A'
  let Cpair := 128000 * C * (24 * K + 24 * 1280 * K^2 * (C * (72 * K))) * Cq +
    12800000 * B * (C * (72 * K))
  have hK : 0 ≤ K := by dsimp [K, retainedAverageWeightLoss]; positivity
  have hM : 0 ≤ M := landauFieldNorm_nonneg _ _ (fun y => (hw.1 y).le) _
  have hPair₀ : 0 ≤ Cpair * M := by dsimp [Cpair]; positivity
  apply landauValueNorm_le
  intro i x
  let X := (J' - J) i x
  let Z := X.conjTranspose
  let B₀ := sgl S i x Z
  let ν := T (Q[V] B₀)
  let ν' := T' (Q[V'] B₀)
  have hZ : Z ∈ G.lieC := GaugeGroup.conjTranspose_mem_lieC
    ((G.lieCSubmodule hG).sub_mem (retainedComplexCurrent_mem S hG U T' A' i x)
      (retainedComplexCurrent_mem S hG U T A i x))
  have hB₀ (j : Fin 4) (y : Fine) : B₀ j y ∈ G.lieC := by
    have hZero : (0 : Mat) ∈ G.lieC := (G.lieCSubmodule hG).zero_mem
    by_cases hj : j = i <;> by_cases hy : y = x <;>
      simp [B₀, sgl, hj, hy, hZ, hZero]
  have hP₀ : pairForm1 (aC S) B₀ J = complexCurrent_test_pair S hG U V ν := by
    unfold J complexCurrent_test_pair
    rw [pairForm1_symm _ B₀, retainedComplexCurrent_pair S hG U T A B₀ hB₀, pairForm1_symm]
  have hP₁ : pairForm1 (aC S) B₀ J' = complexCurrent_test_pair S hG U V' ν' := by
    unfold J' complexCurrent_test_pair
    rw [pairForm1_symm _ B₀, retainedComplexCurrent_pair S hG U T' A' B₀ hB₀, pairForm1_symm]
  let f := complexCurrent_test_pair S hG U V
  let f' := complexCurrent_test_pair S hG U V'
  have hfsub : f' (ν' - ν) = f' ν' - f' ν := by
    simp only [f', complexCurrent_test_pair, map_sub, LinearMap.sub_apply]
  have hP : pairForm1 (aC S) B₀ (J' - J) = f' (ν' - ν) + (f' ν - f ν) := by
    rw [map_sub, hP₀, hP₁, hfsub]
    change f' ν' - f ν = _
    abel
  obtain ⟨hν, hνdiff⟩ := complexCurrent_test_data_comparison S hRM U V V' hU
    hδ hC (mul_nonneg hCq hM) hw T T' hRight hRight' hLeft' hInv hInv' hRow hDiff i x Z
  let p := a0 S ^ 4 * retainedAverageFineWeight S (fun y => (w y)⁻¹) 3 x * ‖Z‖
  have hPair : ‖pairForm1 (aC S) B₀ (J' - J)‖ ≤ (Cpair * M) * p := by
    rw [hP]
    refine (norm_add_le _ _).trans ((add_le_add (hFlux (ν' - ν)).1 (hFlux ν).2).trans ?_)
    refine (add_le_add (mul_le_mul_of_nonneg_left hνdiff (by norm_num))
      (mul_le_mul_of_nonneg_left hν (by positivity))).trans_eq ?_
    dsimp only [Cpair, p]
    ring
  have h := complexCurrent_probe_recovery S hw.1 (J' - J) i x hPair₀ hPair
  exact h.trans_eq (by dsimp [Cpair]; ring)

end

end CoreLean.RetainedVariational
