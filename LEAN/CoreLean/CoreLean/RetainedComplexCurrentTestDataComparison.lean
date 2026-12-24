module

public import CoreLean.RetainedComplexCurrentFluxComparison
public import CoreLean.RetainedComplexCurrentAverageControl

@[expose] public section

/-! Weighted comparison of the two inversely averaged physical probes. -/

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
local notation "Q[" V "]" => Qseq S (fun _ => True) logUnit V

private theorem complexCurrent_unweight_sum (w : Bp S → ℝ)
    (hw : ∀ y, 0 < w y) (P : Layer) :
    (∑ c, (w (layerInitialCenter c))⁻¹ * c.ac * (w (layerInitialCenter c) * ‖P c‖)) =
      currentDataNorm P := by
  unfold currentDataNorm
  refine Finset.sum_congr rfl fun c _ => ?_
  field_simp [(hw _).ne']

private theorem complexCurrent_data_norm_sub_le (ξ ζ : Layer) :
    currentDataNorm (ξ - ζ) ≤ currentDataNorm ξ + currentDataNorm ζ := by
  simp only [currentDataNorm, ← Finset.sum_add_distrib, Pi.sub_apply]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) b.ac_pos.le

/-- The weighted norm of the reference inverse probe and the unweighted
norm of the difference of its two inversely averaged values. -/
theorem complexCurrent_test_data_comparison
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (U V V' : Cfg) (hU : LatticeKappa.IsGField G U)
    {δ C R : ℝ} (hδ : 0 ≤ δ) (hC : 0 ≤ C) (hR : 0 ≤ R)
    {w : Bp S → ℝ} (hw : RetainedAverageWeight S δ w)
    (T T' : Module.End ℂ Layer)
    (hRight : ∀ ξ, Q[V] (complexCurrentTestField S U (T ξ)) = ξ)
    (hRight' : ∀ ξ, Q[V'] (complexCurrentTestField S U (T' ξ)) = ξ)
    (hLeft' : ∀ ν, T' (Q[V'] (complexCurrentTestField S U ν)) = ν)
    (hInv : ∀ u : Bp S → ℝ, RetainedAverageWeight S δ u → ∀ ξ,
      complexCurrentWeightedDataNorm S u (T ξ) ≤ C * complexCurrentWeightedDataNorm S u ξ)
    (hInv' : ∀ u : Bp S → ℝ, RetainedAverageWeight S δ u → ∀ ξ,
      complexCurrentWeightedDataNorm S u (T' ξ) ≤ C * complexCurrentWeightedDataNorm S u ξ)
    (hRow : ∀ (b : LBond S) (B : Form),
      ‖Q[V] B b‖ ≤ 3 * (((S.L : ℝ)^b.scale)^4)⁻¹ *
        ∑ e ∈ layerAverageSupport S b, ‖B e.2 e.1‖)
    (hDiff : ∀ (b : LBond S) (B : Form),
      w (layerInitialCenter b) * ‖Q[V'] B b - Q[V] B b‖ ≤ R * (((S.L : ℝ)^b.scale)^4)⁻¹ *
        ∑ e ∈ layerAverageSupport S b, ‖B e.2 e.1‖)
    (i : Fin 4) (x : Fine) (Z : Mat) :
    let K := retainedAverageWeightLoss S δ
    let u : Bp S → ℝ := fun y => (w y)⁻¹
    let p := a0 S ^ 4 * retainedAverageFineWeight S u 3 x * ‖Z‖
    let B := sgl S i x Z
    let ν := T (Q[V] B)
    let ν' := T' (Q[V'] B)
    complexCurrentWeightedDataNorm S u ν ≤ C * (72 * K) * p ∧
    currentDataNorm (ν' - ν) ≤ C * (24 * K + (24 * 1280 * K^2) * (C * (72 * K))) * R * p := by
  intro K u p B ν ν'
  let P := Q[V'] - Q[V]
  let F := complexCurrentTestField S U
  have hu : RetainedAverageWeight S δ u := complexCurrent_reciprocal_weight S hw
  have hK : 0 ≤ K := by dsimp [K, retainedAverageWeightLoss]; positivity
  have hp : 0 ≤ p := by
    have h := (hu.1 ⟨bc S.toDomSeq x, bc_mem_detB S x⟩).le
    have h' := Real.rpow_nonneg (vectorBlockSpacing_pos S x).le (-(3 : ℝ))
    change 0 ≤ a0 S ^ 4 * (u ⟨bc S.toDomSeq x, bc_mem_detB S x⟩ *
      vectorBlockSpacing S x ^ (-(3 : ℝ))) * ‖Z‖
    positivity
  have hProbe : complexCurrentWeightedDataNorm S u (Q[V] B) ≤ (72 * K) * p := by
    have h := complexCurrent_probe_row_bound S hRM hδ (R := 3) (by norm_num) hu
      (fun F => Q[V] F) (fun _ => 1) (fun b F => by simpa only [one_mul] using hRow b F) i x Z
    simp only [one_mul] at h
    change complexCurrentWeightedDataNorm S u (Q[V] B) ≤ (24 * K * 3) * p at h
    exact h.trans_eq (by ring)
  have hν : complexCurrentWeightedDataNorm S u ν ≤ C * (72 * K) * p :=
    ((hInv u hu (Q[V] B)).trans (mul_le_mul_of_nonneg_left hProbe hC)).trans_eq (by ring)
  refine ⟨hν, ?_⟩
  have hDeltaProbe : currentDataNorm (P B) ≤ 24 * K * R * p := by
    have h := complexCurrent_probe_row_bound S hRM hδ hR hu
      (fun F => P F) (fun c => w (layerInitialCenter c)) hDiff i x Z
    rw [complexCurrent_unweight_sum S w hw.1 (P B)] at h
    exact h
  have hDeltaTest : currentDataNorm (P (F ν)) ≤
      (24 * 1280 * K^2 * R) * complexCurrentWeightedDataNorm S u ν :=
    complexCurrent_test_average_difference_norm S hRM U hU hδ hR hw P hDiff ν
  have hM' : Q[V'] (F (ν' - ν)) = P (B - F ν) := by
    change Q[V'] (F (ν' - ν)) = (Q[V'] - Q[V]) (B - F ν)
    rw [map_sub, map_sub, show Q[V'] (F ν') = Q[V'] B from hRight' _, LinearMap.sub_apply,
      map_sub, map_sub, show Q[V] (F ν) = Q[V] B from hRight _]
    abel
  have hEq : ν' - ν = T' (P (B - F ν)) := by rw [← hM', hLeft']
  have hw₁ := complexCurrent_constant_weight S hδ
  have hBound (ξ : Layer) : currentDataNorm (T' ξ) ≤ C * currentDataNorm ξ := by
    simpa only [complexCurrentWeightedDataNorm, currentDataNorm, one_mul] using hInv' _ hw₁ ξ
  rw [hEq, map_sub]
  refine (hBound _).trans (mul_le_mul_of_nonneg_left
    ((complexCurrent_data_norm_sub_le S _ _).trans (add_le_add hDeltaProbe hDeltaTest)) hC) |>.trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hν (by positivity))) hC).trans_eq ?_
  ring

end

end CoreLean.RetainedVariational
