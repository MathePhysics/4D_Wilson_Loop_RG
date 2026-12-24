module

public import CoreLean.RetainedAverageWeightedGeometry

@[expose] public section

/-! Weighted transfer through the two physical layer averages. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SmallFieldBlocks SFBounds
  BlockFormDirichlet BlockFormDirichlet.LayerBump
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Layer" => LBond S
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "Q[" U "]" => Qseq S (fun _ => True) logM U
local notation "Qstar[" U "]" => QseqStar S (fun _ => True) logM U
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

private theorem layerSpacing (c : Layer) : c.ac = a0 S * (S.L : ℝ) ^ c.scale := by
  unfold LBond.ac LBond.scale sp
  ring

private theorem spacing_comparison {σ : ℝ} (hσ : |σ| ≤ 3) (c : Layer) (x : Fine)
    (h₁ : S.toDomSeq.sc x ≤ c.scale) (h₂ : c.scale ≤ S.toDomSeq.sc x + 1) :
    vectorBlockSpacing S x ^ (-σ) ≤ (S.L : ℝ) ^ 3 * c.ac ^ (-σ) ∧
      c.ac ^ (-σ) ≤ (S.L : ℝ) ^ 3 * vectorBlockSpacing S x ^ (-σ) := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hLp : (0 : ℝ) < S.L := zero_lt_one.trans_le hL
  have hPow : (1 : ℝ) ≤ (S.L : ℝ) ^ 3 := one_le_pow₀ hL
  have hPos : 0 ≤ vectorBlockSpacing S x ^ (-σ) :=
    Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _
  by_cases he : c.scale = S.toDomSeq.sc x
  · have h : c.ac = vectorBlockSpacing S x := by rw [layerSpacing, vectorBlockSpacing, he]
    rw [h]
    exact ⟨le_mul_of_one_le_left hPos hPow, le_mul_of_one_le_left hPos hPow⟩
  · have hstep : c.scale = S.toDomSeq.sc x + 1 := by omega
    have h : c.ac = vectorBlockSpacing S x * S.L := by
      rw [layerSpacing, hstep, pow_succ, vectorBlockSpacing, mul_assoc]
    have hLe (τ : ℝ) (hτ : τ ≤ 3) : (S.L : ℝ) ^ τ ≤ (S.L : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hL (by exact_mod_cast hτ)
    have hσ₁ := hLe σ (abs_le.mp hσ).2
    have hσ₂ := hLe (-σ) (by linarith only [(abs_le.mp hσ).1])
    rw [h, Real.mul_rpow (vectorBlockSpacing_pos S x).le hLp.le]
    constructor
    · rw [mul_left_comm]
      apply le_mul_of_one_le_right hPos
      rw [Real.rpow_neg hLp.le, ← div_eq_mul_inv]
      exact (le_div_iff₀ (Real.rpow_pos_of_pos hLp _)).2 (by simpa using hσ₁)
    · simpa only [mul_comm] using mul_le_mul_of_nonneg_left hσ₂ hPos

private theorem fineWeight_pos {δ₀ : ℝ} {w : Bp S → ℝ} (hw : RetainedAverageWeight S δ₀ w)
    (σ : ℝ) (x : Fine) : 0 < retainedAverageFineWeight S w σ x :=
  mul_pos (hw.1 _) (Real.rpow_pos_of_pos (vectorBlockSpacing_pos S x) _)

private theorem layerWeight_pos {δ₀ : ℝ} {w : Bp S → ℝ} (hw : RetainedAverageWeight S δ₀ w)
    (σ : ℝ) (c : Layer) : 0 < retainedAverageLayerWeight S w σ c :=
  mul_pos (hw.1 _) (Real.rpow_pos_of_pos c.ac_pos _)

/-- Comparison at order |σ| ≤ 3 across one actual support box. -/
theorem retainedAverage_weight_comparison {δ₀ : ℝ} (hδ : 0 ≤ δ₀)
    (hRM : 4 * (S.L : ℝ) ≤ RM) {w : Bp S → ℝ} (hw : RetainedAverageWeight S δ₀ w)
    {σ : ℝ} (hσ : |σ| ≤ 3) (c : Layer) (b : Fine × Fin 4) (hb : b ∈ layerAverageSupport S c) :
    retainedAverageFineWeight S w σ b.1 ≤
      retainedAverageWeightLoss S δ₀ * retainedAverageLayerWeight S w σ c ∧
    retainedAverageLayerWeight S w σ c ≤
      retainedAverageWeightLoss S δ₀ * retainedAverageFineWeight S w σ b.1 := by
  let y : Bp S := ⟨bc S.toDomSeq b.1, bc_mem_detB S b.1⟩
  let p := layerInitialCenter c
  have hLp : (0 : ℝ) ≤ S.L := Nat.cast_nonneg _
  have hdist : dB S y p ≤ 8 * S.L := retainedAverage_support_distance hRM c hb
  have hScl := retainedAverage_support_scales (show 2 * (S.L : ℝ) ≤ RM by linarith) c hb
  have hscale := spacing_comparison hσ c b.1 hScl.1 hScl.2
  have hdiff (u v : Bp S) (h : dB S u v ≤ 8 * S.L) :
      w u ≤ Real.exp (δ₀ * S.L) * w v := by
    refine (hw.2 u v).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (hw.1 v).le)
    have hh := mul_le_mul_of_nonneg_left h (div_nonneg hδ (by norm_num : (0 : ℝ) ≤ 8))
    linarith only [hh]
  have hdist' : dB S p y ≤ 8 * S.L := by simpa only [dB, S.dF_comm p.val y.val] using hdist
  constructor
  · exact (mul_le_mul (hdiff y p hdist) hscale.1
      (Real.rpow_nonneg (vectorBlockSpacing_pos S b.1).le _) (by positivity [hw.1 p])).trans_eq
      (by dsimp only [retainedAverageWeightLoss, retainedAverageLayerWeight, p]; ring)
  · exact (mul_le_mul (hdiff p y hdist') hscale.2
      (Real.rpow_nonneg c.ac_pos.le _) (by positivity [hw.1 y])).trans_eq
      (by dsimp only [retainedAverageWeightLoss, retainedAverageFineWeight, y]; ring)
/-- Weighted estimates for the physical average and its transpose. -/
theorem retainedAverage_weighted_bounds_of_transpose (U : Config N (SequenceAverages.N0 S))
    {δ₀ C_Q : ℝ} (hδ : 0 ≤ δ₀) (hRM : 4 * (S.L : ℝ) ≤ RM)
    (hLocal : RetainedAverageLocalBounds S U C_Q)
    (Qadj : (Layer → Mat) → Forms)
    (hAdj : ∀ ν i x, ‖Qadj ν i x‖ ≤ (N : ℝ) * C_Q *
      ∑ c ∈ layerAveragesThrough S x i, ‖ν c‖)
    {w : Bp S → ℝ} (hw : RetainedAverageWeight S δ₀ w) {σ : ℝ} (hσ : |σ| ≤ 3) :
    (∀ (A : Forms) (M : ℝ), 0 ≤ M →
      (∀ i x, retainedAverageFineWeight S w σ x * ‖A i x‖ ≤ M) →
      ∀ c, retainedAverageLayerWeight S w σ c * ‖Q[U] A c‖ ≤
        2 * retainedAverageWeightLoss S δ₀ * M) ∧
    (∀ (ν : Layer → Mat) (M : ℝ), 0 ≤ M →
      (∀ c, retainedAverageLayerWeight S w σ c * ‖ν c‖ ≤ M) →
      ∀ i x, retainedAverageFineWeight S w σ x * ‖Qadj ν i x‖ ≤
        16 * (N : ℝ) * C_Q * retainedAverageWeightLoss S δ₀ * M) := by
  let E := retainedAverageWeightLoss S δ₀
  have hE : 0 ≤ E := by dsimp only [E, retainedAverageWeightLoss]; positivity
  constructor
  · intro A M hM hA c
    let v := retainedAverageLayerWeight S w σ c
    have hv : 0 < v := layerWeight_pos hw σ c
    have hlocal (b : Fine × Fin 4) (hb : b ∈ layerAverageSupport S c) :
        ‖A b.2 b.1‖ ≤ E * M / v := by
      have h := (retainedAverage_weight_comparison hδ hRM hw hσ c b hb).2
      apply (le_div_iff₀ hv).2
      calc
        _ ≤ (E * retainedAverageFineWeight S w σ b.1) * ‖A b.2 b.1‖ := by
          rw [mul_comm ‖A b.2 b.1‖ v]
          exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hA b.2 b.1) hE
    have h := mul_le_mul_of_nonneg_left
      (hLocal.sup_bound A c _ (div_nonneg (mul_nonneg hE hM) hv.le) hlocal) hv.le
    exact h.trans_eq (by field_simp [hv.ne']; ring)
  · intro ν M hM hν i x
    let T := layerAveragesThrough S x i
    let v := retainedAverageFineWeight S w σ x
    have hv : 0 ≤ v := (fineWeight_pos hw σ x).le
    have hL : (0 : ℝ) ≤ S.L := Nat.cast_nonneg _
    have ht : (T.card : ℝ) ≤ 16 := by
      exact_mod_cast retainedAverage_support_card (show 2 * (S.L : ℝ) ≤ RM by linarith) x i
    have hterm (c : Layer) (hc : c ∈ T) : v * ‖ν c‖ ≤ E * M := by
      have hb : (x,i) ∈ layerAverageSupport S c := (Finset.mem_filter.1 hc).2
      have h := (retainedAverage_weight_comparison hδ hRM hw hσ c (x,i) hb).1
      refine (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hν c) hE
    have hNC : 0 ≤ (N : ℝ) * C_Q := mul_nonneg (Nat.cast_nonneg _) hLocal.nonneg
    refine (mul_le_mul_of_nonneg_left (hAdj ν i x) hv).trans ?_
    calc
      _ = ((N : ℝ) * C_Q) * ∑ c ∈ T, v * ‖ν c‖ := by rw [← Finset.mul_sum]; ring
      _ ≤ ((N : ℝ) * C_Q) * ((T.card : ℝ) * (E * M)) := by
        refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hterm).trans_eq ?_) hNC
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N : ℝ) * C_Q) * (16 * (E * M)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht (mul_nonneg hE hM)) hNC
      _ = _ := by dsimp only [E]; ring

/-- The physical weighted bounds with the matrix transpose. -/
theorem retainedAverage_weighted_bounds (U : Config N (SequenceAverages.N0 S))
    {δ₀ C_Q : ℝ} (hδ : 0 ≤ δ₀) (hRM : 4 * (S.L : ℝ) ≤ RM)
    (hLocal : RetainedAverageLocalBounds S U C_Q)
    {w : Bp S → ℝ} (hw : RetainedAverageWeight S δ₀ w) {σ : ℝ} (hσ : |σ| ≤ 3) :
    (∀ (A : Forms) (M : ℝ), 0 ≤ M →
      (∀ i x, retainedAverageFineWeight S w σ x * ‖A i x‖ ≤ M) →
      ∀ c, retainedAverageLayerWeight S w σ c * ‖Q[U] A c‖ ≤
        2 * retainedAverageWeightLoss S δ₀ * M) ∧
    (∀ (ν : Layer → Mat) (M : ℝ), 0 ≤ M →
      (∀ c, retainedAverageLayerWeight S w σ c * ‖ν c‖ ≤ M) →
      ∀ i x, retainedAverageFineWeight S w σ x * ‖Qstar[U] ν i x‖ ≤
        16 * (N : ℝ) * C_Q * retainedAverageWeightLoss S δ₀ * M) :=
  retainedAverage_weighted_bounds_of_transpose U hδ hRM hLocal (Qstar[U])
    (qseqStar_site_le_of_rows S U hLocal.nonneg hLocal.kernel_bound) hw hσ


end

end CoreLean.WalkLocal