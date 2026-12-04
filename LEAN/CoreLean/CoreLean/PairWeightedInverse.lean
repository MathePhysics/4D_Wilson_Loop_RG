import CoreLean.PairQuadraticWeighted
import Mathlib.Analysis.SpecificLimits.Normed

/-! Weighted perturbation estimates for the compressed inverses at a pair. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SmallFieldBlocks SFBounds SequenceAverages SequenceOperators
  CompressedInverse PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] (S : SeqDom)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Form" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Form

private def fineWeightedMaximum (w : Fine → ℝ) (A : Form) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun b : Fin 4 × Fine => w b.2 * ‖A b.1 b.2‖)

private lemma le_fineWeightedMaximum (w : Fine → ℝ) (A : Form) (i : Fin 4) (x : Fine) :
    w x * ‖A i x‖ ≤ fineWeightedMaximum S w A :=
  Finset.le_sup' (f := fun b : Fin 4 × Fine => w b.2 * ‖A b.1 b.2‖) (Finset.mem_univ (i, x))

private lemma fineWeightedMaximum_le (w : Fine → ℝ) (A : Form) {M : ℝ}
    (h : ∀ i x, w x * ‖A i x‖ ≤ M) : fineWeightedMaximum S w A ≤ M := by
  apply Finset.sup'_le
  exact fun b _ => h b.1 b.2

private lemma fineWeightedMaximum_nonneg (w : Fine → ℝ) (hw : ∀ x, 0 ≤ w x) (A : Form) :
    0 ≤ fineWeightedMaximum S w A :=
  (mul_nonneg (hw 0) (norm_nonneg _)).trans (le_fineWeightedMaximum S w A 0 0)

/-- Rewrite the projected equation using the unperturbed inverse. -/
theorem compressed_solution_eq_add {E : Type*} [AddCommGroup E] [Module ℂ E]
    (P T D : Module.End ℂ E) (hP : ∀ x, P (P x) = P x) (hT : IsUnit (ckern P T))
    {Y J : E} (hY : P Y = Y) (hEq : P ((T - D) Y) = P J) :
    Y = cinv P T J + cinv P T (D Y) := by
  rw [LinearMap.sub_apply, map_sub, sub_eq_iff_eq_add] at hEq
  calc
    Y = cinv P T (T (P Y)) := by rw [cinv_T_P hP hT, hY]
    _ = cinv P T (T Y) := by rw [hY]
    _ = cinv P T (P (T Y)) := (cinv_P hP _).symm
    _ = cinv P T J + cinv P T (D Y) := by rw [hEq, map_add, cinv_P hP, cinv_P hP]

/-- A small correction in a separating subadditive size leaves the
compressed operator invertible and bounds its resolvent difference. -/
theorem compressed_inverse_of_size_contraction {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (P T D : Module.End ℂ E)
    (hP : ∀ x, P (P x) = P x) (hT : IsUnit (ckern P T))
    (size : E → ℝ) (hSize : ∀ x, 0 ≤ size x) (hSep : ∀ x, size x = 0 → x = 0)
    (hAdd : ∀ x y, size (x + y) ≤ size x + size y)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 2)
    (hD : ∀ x, P x = x → size (cinv P T (D x)) ≤ q * size x) :
    IsUnit (ckern P (T - D)) ∧ ∀ A : E,
      size (cinv P (T - D) A) ≤ 2 * size (cinv P T A) ∧
      size (cinv P (T - D) A - cinv P T A) ≤ (2 * q) * size (cinv P T A) := by
  have hu : IsUnit (ckern P (T - D)) := by
    rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
    intro A hA
    have hEq : P ((T - D) (P A)) = 0 := by
      rw [← P_ckern hP, hA, map_zero]
    have hPA : P A = A := by
      rw [ckern_apply, hEq, zero_add] at hA
      exact (sub_eq_zero.mp hA).symm
    rw [hPA, ← P.map_zero] at hEq
    have hfix : A = cinv P T (D A) := by simpa using compressed_solution_eq_add P T D hP hT hPA hEq
    have hs : size A ≤ q * size A := by
      calc
        _ = size (cinv P T (D A)) := congrArg size hfix
        _ ≤ _ := hD A hPA
    apply hSep
    have := mul_le_mul_of_nonneg_right hq' (hSize A)
    linarith [hSize A]
  refine ⟨hu, fun A => ?_⟩
  let Y := cinv P (T - D) A
  have hYP : P Y = Y := P_cinv hP A
  have hY : Y = cinv P T A + cinv P T (D Y) :=
    compressed_solution_eq_add P T D hP hT hYP (P_T_cinv hP hu A)
  have hs : size Y ≤ size (cinv P T A) + q * size Y := by
    calc
      _ = size (cinv P T A + cinv P T (D Y)) := congrArg size hY
      _ ≤ size (cinv P T A) + size (cinv P T (D Y)) := hAdd _ _
      _ ≤ _ := add_le_add (le_refl _) (hD Y hYP)
  have hBound : size Y ≤ 2 * size (cinv P T A) := by
    have := mul_le_mul_of_nonneg_right hq' (hSize Y)
    linarith
  refine ⟨hBound, ?_⟩
  have hDiff : Y - cinv P T A = cinv P T (D Y) :=
    sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact hY)
  change size (Y - cinv P T A) ≤ _
  rw [hDiff]
  exact ((hD Y hYP).trans (mul_le_mul_of_nonneg_left hBound hq)).trans_eq (by ring)

set_option maxHeartbeats 1800000 in
-- Iterate the same projected inverse equation and dominate by a geometric sequence.
/-- The compressed inverse is the sum of its Neumann series whenever
the correction contracts a size that controls the norm on the range. -/
theorem compressed_inverse_hasSum_of_size_contraction {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (P T D : Module.End ℂ E)
    (hP : ∀ x, P (P x) = P x) (hT : IsUnit (ckern P T)) (hUnit : IsUnit (ckern P (T - D)))
    (size : E → ℝ) {C q : ℝ} (hC : 0 ≤ C) (hq : 0 ≤ q) (hq' : q < 1)
    (hControl : ∀ x, ‖x‖ ≤ C * size x)
    (hD : ∀ x, P x = x → size (cinv P T (D x)) ≤ q * size x) (A : E) :
    HasSum (fun n : ℕ => ((cinv P T * D)^n) (cinv P T A)) (cinv P (T - D) A) := by
  let K := cinv P T * D
  let G := cinv P T
  let Y := cinv P (T - D) A
  have hYrange : P Y = Y := P_cinv hP A
  have hY : Y = G A + K Y :=
    compressed_solution_eq_add P T D hP hT hYrange (P_T_cinv hP hUnit A)
  have hYsub : Y - G A = K Y := sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact hY)
  have hPower (X : E) (hX : P X = X) (n : ℕ) :
      P ((K^n) X) = (K^n) X ∧ size ((K^n) X) ≤ q^n * size X := by
    induction n with
    | zero =>
        simp only [pow_zero, Module.End.one_apply, one_mul]
        exact ⟨hX, le_rfl⟩
    | succ n ih =>
        rw [pow_succ' K, Module.End.mul_apply]
        have hrange : P (K ((K^n) X)) = K ((K^n) X) := P_cinv hP (D ((K^n) X))
        refine ⟨hrange, (hD ((K^n) X) ih.1).trans ?_⟩
        rw [pow_succ' q, mul_assoc]
        exact mul_le_mul_of_nonneg_left ih.2 hq
  let term (n : ℕ) := (K^n) (G A)
  have hTerm (n : ℕ) : ‖term n‖ ≤ q^n * (C * size (G A)) := by
    refine (hControl _).trans ?_
    exact (mul_le_mul_of_nonneg_left (hPower (G A) (P_cinv hP A) n).2 hC).trans_eq (by ring)
  have hSummable : Summable term :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hq hq').mul_right _) hTerm
  have hRem (n : ℕ) : Y - ∑ j ∈ Finset.range n, term j = (K^n) Y := by
    induction n with
    | zero => simp
    | succ n ih =>
        calc
          _ = (Y - ∑ j ∈ Finset.range n, term j) - term n := by rw [Finset.sum_range_succ]; abel
          _ = (K^n) Y - (K^n) (G A) := by rw [ih]
          _ = _ := by rw [← map_sub, hYsub, pow_succ]; rfl
  have hErr (n : ℕ) : ‖(∑ j ∈ Finset.range n, term j) - Y‖ ≤ q^n * (C * size Y) := by
    rw [norm_sub_rev, hRem]
    exact ((hControl _).trans (mul_le_mul_of_nonneg_left (hPower Y hYrange n).2 hC)).trans_eq (by ring)
  have hlim : Filter.Tendsto (fun n => ∑ j ∈ Finset.range n, term j) Filter.atTop (nhds Y) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) hErr ?_
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').mul_const (C * size Y)
  have he := tendsto_nhds_unique hSummable.hasSum.tendsto_sum_nat hlim
  change HasSum term Y
  rw [← he]
  exact hSummable.hasSum

/-- If the compressed Green operator times a correction contracts the
weighted fine-field maximum, the actual compressed inverse exists and
obeys the weighted resolvent and difference bounds. -/
theorem compressed_inverse_weighted_of_contraction (P T D : Op)
    (hP : ∀ x, P (P x) = P x) (hT : IsUnit (ckern P T))
    (w₁ w₃ : Fine → ℝ) (hw₁ : ∀ x, 0 < w₁ x)
    {B q : ℝ} (_hB : 0 ≤ B) (hq : 0 ≤ q) (hq' : q ≤ 1 / 2)
    (hG : ∀ (A : Form) (M : ℝ), 0 ≤ M → (∀ i x, w₃ x * ‖A i x‖ ≤ M) →
      ∀ i x, w₁ x * ‖cinv P T A i x‖ ≤ B * M)
    (hD : ∀ (A : Form) (M : ℝ), 0 ≤ M → (∀ i x, w₁ x * ‖A i x‖ ≤ M) →
      ∀ i x, w₁ x * ‖cinv P T (D A) i x‖ ≤ q * M) :
    IsUnit (ckern P (T - D)) ∧
    ∀ (A : Form) (M : ℝ), 0 ≤ M → (∀ i x, w₃ x * ‖A i x‖ ≤ M) →
      ∀ i x, w₁ x * ‖cinv P (T - D) A i x‖ ≤ (2 * B) * M ∧
        w₁ x * ‖(cinv P (T - D) A - cinv P T A) i x‖ ≤ (2 * q * B) * M := by
  let max₁ : Form → ℝ := fineWeightedMaximum S w₁
  have hmax (A : Form) (i : Fin 4) (x : Fine) : w₁ x * ‖A i x‖ ≤ max₁ A :=
    le_fineWeightedMaximum S w₁ A i x
  have hmax₀ (A : Form) : 0 ≤ max₁ A :=
    fineWeightedMaximum_nonneg S w₁ (fun x => (hw₁ x).le) A
  have hsep (A : Form) (hA : max₁ A = 0) : A = 0 := by
    ext i x j k
    have hz : ‖A i x‖ ≤ 0 := by
      apply nonpos_of_mul_nonpos_left _ (hw₁ x)
      rw [mul_comm]
      simpa only [hA] using hmax A i x
    rw [norm_le_zero_iff.mp hz]
    rfl
  have hadd (A A' : Form) : max₁ (A + A') ≤ max₁ A + max₁ A' := by
    apply fineWeightedMaximum_le S w₁
    intro i x
    change w₁ x * ‖A i x + A' i x‖ ≤ _
    calc
      _ ≤ w₁ x * (‖A i x‖ + ‖A' i x‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (hw₁ x).le
      _ = w₁ x * ‖A i x‖ + w₁ x * ‖A' i x‖ := by ring
      _ ≤ _ := add_le_add (hmax A i x) (hmax A' i x)
  have hcontract (A : Form) : max₁ (cinv P T (D A)) ≤ q * max₁ A :=
    fineWeightedMaximum_le S w₁ _ (hD A _ (hmax₀ A) (hmax A))
  obtain ⟨hu, hY⟩ := compressed_inverse_of_size_contraction P T D hP hT max₁ hmax₀ hsep hadd hq hq' (fun A _ => hcontract A)
  refine ⟨hu, fun A M hM hA i x => ?_⟩
  have hBound : max₁ (cinv P T A) ≤ B * M := fineWeightedMaximum_le S w₁ _ (hG A M hM hA)
  exact ⟨((hmax _ i x).trans ((hY A).1.trans (mul_le_mul_of_nonneg_left hBound (by norm_num)))).trans_eq (by ring),
    ((hmax _ i x).trans ((hY A).2.trans (mul_le_mul_of_nonneg_left hBound (by positivity)))).trans_eq (by ring)⟩

local notation "Gbase[" hG "," d "]" =>
  Gs S hG (Data.inN d) (Data.log d) (Data.U d) (Data.aa d) (Data.ΩD d) (aC_ne S)

set_option maxHeartbeats 1300000 in
-- Compose the two projected correction bounds before inverting the physical operator.
/-- Weighted bounds for the actual fluctuation inverse and its
difference from the unperturbed propagator. -/
theorem pair_g1_weighted_of_corrections {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N)
    (hBase : IsUnit (ckern (piF1 hG d.ΩD) (DA S hG d)))
    {ρ B Cπ C₂ CP CT : ℝ} (hB : 0 ≤ B) (hCπ : 0 ≤ Cπ) (hC₂ : 0 ≤ C₂)
    (hCP : 0 ≤ CP) (hCT : 0 ≤ CT) (hSmall : Cπ + CT * C₂ * CP ≤ 1 / 2) (p : Bp S)
    (hGreen : ∀ (A : Form) (M : ℝ), 0 ≤ M →
      (∀ i x, fineAveragingWeight S ρ 3 p x * ‖A i x‖ ≤ M) →
      ∀ i x, fineAveragingWeight S ρ 1 p x * ‖Gbase[hG,d] A i x‖ ≤ B * M)
    (hFirst : ∀ (A : Form) (M : ℝ), 0 ≤ M →
      (∀ i x, fineAveragingWeight S ρ 1 p x * ‖A i x‖ ≤ M) →
      ∀ i x, fineAveragingWeight S ρ 1 p x *
        ‖Gbase[hG,d] (DeltaPi S hG d A) i x‖ ≤ Cπ * M)
    (hProjection : ∀ (A : Form) (M : ℝ), 0 ≤ M →
      (∀ i x, fineAveragingWeight S ρ 1 p x * ‖A i x‖ ≤ M) →
      ∀ i x, fineAveragingWeight S ρ 1 p x * ‖Pcal S hG d A i x‖ ≤ CP * M)
    (hSecond : ∀ (A : Form) (M : ℝ), 0 ≤ M →
      (∀ i x, fineAveragingWeight S ρ 1 p x * ‖A i x‖ ≤ M) →
      ∀ i x, fineAveragingWeight S ρ 3 p x * ‖Delta2 S hG d A i x‖ ≤ C₂ * M)
    (hTranspose : ∀ (A : Form) (M : ℝ), 0 ≤ M →
      (∀ i x, fineAveragingWeight S ρ 3 p x * ‖A i x‖ ≤ M) →
      ∀ i x, fineAveragingWeight S ρ 1 p x *
        ‖Gbase[hG,d] (PcalT S hG d A) i x‖ ≤ CT * M) :
    IsUnit (ckern (piF1 hG d.ΩD) (DA S hG d - DeltaPi S hG d - Delta2pi S hG d)) ∧
    ∀ (A : Form) (M : ℝ), 0 ≤ M →
      (∀ i x, fineAveragingWeight S ρ 3 p x * ‖A i x‖ ≤ M) →
      ∀ i x, fineAveragingWeight S ρ 1 p x * ‖G1 S hG d A i x‖ ≤ (2 * B) * M ∧
        fineAveragingWeight S ρ 1 p x * ‖(G1 S hG d A - Gbase[hG,d] A) i x‖ ≤
          (2 * (Cπ + CT * C₂ * CP) * B) * M := by
  let w₁ : Fine → ℝ := fineAveragingWeight S ρ 1 p
  let w₃ : Fine → ℝ := fineAveragingWeight S ρ 3 p
  have hw (x : Fine) : 0 < w₁ x :=
    mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (vectorBlockSpacing_pos S x) _)
  let correction := DeltaPi S hG d + Delta2pi S hG d
  have hCorr (A : Form) (M : ℝ) (hM : 0 ≤ M)
      (hA : ∀ i x, w₁ x * ‖A i x‖ ≤ M) (i : Fin 4) (x : Fine) :
      w₁ x * ‖Gbase[hG,d] (correction A) i x‖ ≤ (Cπ + CT * C₂ * CP) * M := by
    have h := hTranspose (Delta2 S hG d (Pcal S hG d A)) (C₂ * (CP * M))
      (by positivity) (hSecond (Pcal S hG d A) (CP * M) (mul_nonneg hCP hM)
        (hProjection A M hM hA)) i x
    change w₁ x * ‖Gbase[hG,d] (Delta2pi S hG d A) i x‖ ≤ _ at h
    simp only [correction, LinearMap.add_apply, map_add, Pi.add_apply]
    calc
      _ ≤ w₁ x * (‖Gbase[hG,d] (DeltaPi S hG d A) i x‖ +
          ‖Gbase[hG,d] (Delta2pi S hG d A) i x‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (hw x).le
      _ = w₁ x * ‖Gbase[hG,d] (DeltaPi S hG d A) i x‖ +
          w₁ x * ‖Gbase[hG,d] (Delta2pi S hG d A) i x‖ := by ring
      _ ≤ Cπ * M + CT * (C₂ * (CP * M)) := add_le_add (hFirst A M hM hA i x) h
      _ = _ := by ring
  have h := compressed_inverse_weighted_of_contraction S (piF1 hG d.ΩD) (DA S hG d) correction
    (piF1_idem hG d.ΩD) hBase w₁ w₃ hw hB (by positivity) hSmall hGreen hCorr
  have hCorrection : DA S hG d - correction = DA S hG d - DeltaPi S hG d - Delta2pi S hG d := by
    dsimp only [correction]
    abel
  rw [hCorrection] at h
  exact h

end

end CoreLean.WalkLocal
