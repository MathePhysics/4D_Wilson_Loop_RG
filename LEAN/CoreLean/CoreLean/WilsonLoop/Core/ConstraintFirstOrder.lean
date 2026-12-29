module

public import CoreLean.CubeRepCharts
public import CoreLean.WilsonLoop.Core.ComparisonAverageDerivative
public import CoreLean.WilsonLoop.Core.TransportFirstOrder

/-!
# The first order of the constraint field near trivial data

For data `V₀` within `ε` of `1` at a bond `c = (c₋, c₊)` of a layer and in the blocks which its factors read, and for rows `b`, the constraint field of the data `e^{itb}V₀` has at
`t = 0` a derivative `D` with `a_c D = b(c) - Y(c₋) + Y(c₊) + O(ε‖b‖)`, where `Y(p)` is the mean over the block of `p` of the path sums of `b` if `p` lies on the outer face of its
layer, and `0` otherwise (Core, the step (4) of the proof of `lem:box-shells-action`).

* `rowForm`: the rows of a layer as a form on its lattice.
* `rowMean`: the mean `Y(p)`.
* `exists_hasDerivAt_constraintField_near_one`: the statement.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceIndex SequenceAverages MultiscaleAverages RetainedGauge RetainedVariational
open AverageHolo RelativeAverage AxialReference BlockPaths LatticePaths BlockHolonomies RetainedSmallField

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The rows of the layer `n` as a form on the lattice `T^{(n)}`, equal to `0` off the bonds of the layer. -/
def rowForm (S : SeqDom) (b : LBond S → Mat) (n : ℕ) : Form1 N (nn (hS S) S.mT S.k n) := by
  classical
  exact fun μ x => if hq : IsLayerBond S (n, levelPoint S n x, μ) then b ⟨_, hq⟩ else 0

/-- The mean over the block of an end `p` of a bond of the layer `j` of the path sums of the rows of the layer `j - 1`, for `p` on the outer face of the layer. -/
def rowMean (S : SeqDom) (b : LBond S → Mat) (j : ℕ) (p : Tor (ellT S.L S.mT)) : Mat := by
  classical
  exact match j with
  | 0 => 0
  | n + 1 => if p ∈ S.Ω (n + 1) then 0 else siteL (N := N) (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S) (rowForm S b n)

theorem norm_rowForm_le (S : SeqDom) (b : LBond S → Mat) (n : ℕ) : ‖rowForm S b n‖ ≤ ‖b‖ := by
  classical
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun μ => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun x => ?_
  unfold rowForm
  split_ifs with hq
  · exact norm_le_pi_norm b _
  · rw [norm_zero]; exact norm_nonneg _

theorem layerConfig_movedData (S : SeqDom) (V₀ : LBond S → GLN) (b : LBond S → Mat) (n : ℕ) (t : ℝ) :
    layerConfig S (retainedBackgroundMovedData V₀ (t • b)) n = moveC (layerConfig S V₀ n) (t • rowForm S b n) := by
  classical
  funext μ x
  by_cases hq : IsLayerBond S (n, levelPoint S n x, μ)
  · simp only [layerConfig, moveC, rowForm, Pi.smul_apply, hq, dite_true, retainedBackgroundMovedData]
    rfl
  · simp [layerConfig, moveC, rowForm, hq]

/-- The data near `1` in the block which the factor at `p` reads. -/
def IsNearOneAt (S : SeqDom) (V₀ : LBond S → GLN) (ε : ℝ) (j : ℕ) (p : Tor (ellT S.L S.mT)) : Prop :=
  match j with
  | 0 => True
  | n + 1 => p ∉ S.Ω (n + 1) → ∀ σ w, Bm (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S) w →
      Bm (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S) (w + unit _ σ) → ‖(layerConfig S V₀ n σ w : Mat) - 1‖ ≤ ε

/-- **The first order of the factor `m_j(p)`.** -/
theorem exists_hasDerivAt_constraintFactor [NeZero N] (S : SeqDom) (hmT : 2 ≤ S.mT) {ε : ℝ} (h0 : 0 ≤ ε) (hε : ε ≤ blockTransportRadius (hS S) / 256)
    {V₀ : LBond S → GLN} {j : ℕ} {p : Tor (ellT S.L S.mT)} (hV : IsNearOneAt S V₀ ε j p) (b : LBond S → Mat) :
    constraintFactor S .mean V₀ V₀ j p = 1 ∧
    ∃ D : Mat, HasDerivAt (fun t : ℝ => (constraintFactor S .mean (retainedBackgroundMovedData V₀ (t • b)) V₀ j p : Mat)) (Complex.I • D) 0 ∧
      HasDerivAt (fun t : ℝ => (((constraintFactor S .mean (retainedBackgroundMovedData V₀ (t • b)) V₀ j p)⁻¹ : GLN) : Mat)) (-(Complex.I • D)) 0 ∧
      ‖D - rowMean S b j p‖ ≤ 25000 / blockTransportRadius (hS S) ^ 2 * ε * ‖b‖ ∧ ‖D‖ ≤ 128 / blockTransportRadius (hS S) * ‖b‖ := by
  classical
  have ha := blockTransportRadius_pos (hS S)
  rcases j with _ | n
  · refine ⟨rfl, 0, ?_, ?_, ?_, ?_⟩
    · simpa [constraintFactor] using hasDerivAt_const (0 : ℝ) (1 : Mat)
    · simpa [constraintFactor] using hasDerivAt_const (0 : ℝ) (1 : Mat)
    · simp only [rowMean, sub_zero, norm_zero]; positivity
    · rw [norm_zero]; positivity
  by_cases hp : p ∈ S.Ω (n + 1)
  · refine ⟨by simp [constraintFactor, hp], 0, ?_, ?_, ?_, ?_⟩
    · simpa [constraintFactor, hp] using hasDerivAt_const (0 : ℝ) (1 : Mat)
    · simpa [constraintFactor, hp] using hasDerivAt_const (0 : ℝ) (1 : Mat)
    · simp only [rowMean, hp, ite_true, sub_zero, norm_zero]; positivity
    · rw [norm_zero]; positivity
  obtain ⟨z, hz⟩ : ∃ z, z = up (hS S) S.mT S.k n (crd S (n + 1) p) := ⟨_, rfl⟩
  have hV' := hV hp
  rw [← hz] at hV'
  have hL : (S.L : ℂ) = ((2 * hS S + 1 : ℕ) : ℂ) := by rw [← L_eq S]
  have hF : ∀ t : ℝ, constraintFactor S .mean (retainedBackgroundMovedData V₀ (t • b)) V₀ (n + 1) p = expU (sExp (layerConfig S V₀ n) (t • rowForm S b n) z (hS S)) := fun t => by
    simp only [constraintFactor, hp, ite_false, expMeanLog, sExp, blockTransport, layerConfig_movedData, hL, ← hz]
  have hF0 : constraintFactor S .mean V₀ V₀ (n + 1) p = 1 := by
    have h1 := hF 0
    have h2 : retainedBackgroundMovedData V₀ ((0 : ℝ) • b) = V₀ := by funext c; simp [retainedBackgroundMovedData]
    rw [h2, zero_smul, sExp_zero] at h1
    rw [h1]
    refine Units.ext ?_
    simp [expU_val]
  obtain ⟨D, hD, hDs, hDn⟩ := hasDerivAt_siteMean ((level_size_all S hmT n).trans' (by omega)) h0 hε hV' (rowForm S b n)
  have hb := norm_rowForm_le S b n
  have hs0 : sExp (layerConfig S V₀ n) ((0 : ℝ) • rowForm S b n) z (hS S) = 0 := by rw [zero_smul, sExp_zero]
  have hexp : HasFDerivAt (NormedSpace.exp : Mat → Mat) (1 : Mat →L[ℂ] Mat) 0 := hasFDerivAt_exp_zero (𝕂 := ℂ) (𝔸 := Mat)
  refine ⟨hF0, D, ?_, ?_, ?_, ?_⟩
  · simp only [hF, expU_val]
    exact HasFDerivAt.comp_hasDerivAt (l := (NormedSpace.exp : Mat → Mat)) (l' := (1 : Mat →L[ℂ] Mat).restrictScalars ℝ) (0 : ℝ)
      (by rw [hs0]; exact hexp.restrictScalars ℝ) hD
  · simp only [hF, expU_inv, expU_val]
    exact HasFDerivAt.comp_hasDerivAt (l := (NormedSpace.exp : Mat → Mat)) (l' := (1 : Mat →L[ℂ] Mat).restrictScalars ℝ) (0 : ℝ)
      (by rw [hs0, neg_zero]; exact hexp.restrictScalars ℝ) hD.neg
  · have h1 : rowMean S b (n + 1) p = siteL (N := N) z (hS S) (rowForm S b n) := by simp only [rowMean, hp, ite_false, ← hz]
    rw [h1]
    exact hDs.trans (mul_le_mul_of_nonneg_left hb (by positivity))
  · exact hDn.trans (mul_le_mul_of_nonneg_left hb (by positivity))

/-- **The first order of the constraint field near trivial data** (Core, the step (4) of the proof of `lem:box-shells-action`). -/
theorem exists_hasDerivAt_constraintField_near_one [NeZero N] (S : SeqDom) (hmT : 2 ≤ S.mT) {ε : ℝ} (h0 : 0 ≤ ε) (hε : ε ≤ blockTransportRadius (hS S) / 256)
    {V₀ : LBond S → GLN} {c : LBond S} (hc : ‖(V₀ c : Mat) - 1‖ ≤ ε) (hV₁ : IsNearOneAt S V₀ ε c.scale c.val.2.1)
    (hV₂ : IsNearOneAt S V₀ ε c.scale (S.bend c.scale c.val.2.1 c.val.2.2)) (b : LBond S → Mat) :
    ∃ D : Mat, HasDerivAt (fun t : ℝ => constraintField S .mean (retainedBackgroundMovedData V₀ (t • b)) V₀ c) D 0 ∧
      ‖(c.ac : ℂ) • D - (b c - rowMean S b c.scale c.val.2.1 + rowMean S b c.scale (S.bend c.scale c.val.2.1 c.val.2.2))‖ ≤
        51000 / blockTransportRadius (hS S) ^ 2 * ε * ‖b‖ := by
  classical
  obtain ⟨a, haa⟩ : ∃ a, a = blockTransportRadius (hS S) := ⟨_, rfl⟩
  have ha : 0 < a := haa ▸ blockTransportRadius_pos (hS S)
  have ha1 : a ≤ 1 := haa ▸ blockTransportRadius_le (hS S)
  obtain ⟨h₁, D₁, hD₁, hD₁', hD₁s, hD₁n⟩ := exists_hasDerivAt_constraintFactor S hmT h0 hε hV₁ b
  obtain ⟨h₂, D₂, hD₂, -, hD₂s, hD₂n⟩ := exists_hasDerivAt_constraintFactor S hmT h0 hε hV₂ b
  obtain ⟨Y₁, hY₁⟩ : ∃ Y, Y = rowMean S b c.scale c.val.2.1 := ⟨_, rfl⟩
  obtain ⟨Y₂, hY₂⟩ : ∃ Y, Y = rowMean S b c.scale (S.bend c.scale c.val.2.1 c.val.2.2) := ⟨_, rfl⟩
  rw [← hY₁] at hD₁s ⊢
  rw [← hY₂] at hD₂s ⊢
  rw [← haa] at hD₁s hD₂s hD₂n hε ⊢
  have hac : (c.ac : ℂ) ≠ 0 := by exact_mod_cast c.ac_pos.ne'
  obtain ⟨T, hT⟩ : ∃ T : GLN, T = V₀ c := ⟨_, rfl⟩
  rw [← hT] at hc
  obtain ⟨-, hT3, hT4⟩ := CoreLean.CubeGaugeArith.norm_inv_sub_one_le (T : Mat) (hc.trans (by linarith only [hε, ha1]))
  rw [Ring.inverse_unit] at hT3 hT4
  have hm0 : retainedBackgroundMovedData V₀ ((0 : ℝ) • b) = V₀ := by funext c; simp [retainedBackgroundMovedData]
  -- the datum of the bond itself
  have hE : HasDerivAt (fun t : ℝ => (retainedBackgroundMovedData V₀ (t • b) c : Mat)) (Complex.I • b c * (T : Mat)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => Complex.I • (t • b) c) (Complex.I • b c) 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const (b c)).fun_const_smul Complex.I).congr_deriv (by rw [one_smul])
    have h2 : HasFDerivAt (NormedSpace.exp : Mat → Mat) (1 : Mat →L[ℂ] Mat) 0 := hasFDerivAt_exp_zero (𝕂 := ℂ) (𝔸 := Mat)
    have h3 := HasFDerivAt.comp_hasDerivAt (l := (NormedSpace.exp : Mat → Mat)) (l' := (1 : Mat →L[ℂ] Mat).restrictScalars ℝ) (f := fun t : ℝ => Complex.I • (t • b) c) (0 : ℝ)
      (by simpa using h2.restrictScalars ℝ) h1
    have h4 := h3.mul_const (T : Mat)
    simp only [retainedBackgroundMovedData, Units.val_mul, expU_val, ← hT]
    exact h4
  -- the product of the four factors
  have hP := ((hD₁'.mul hE).mul hD₂).mul_const ((T⁻¹ : GLN) : Mat)
  simp only [Pi.mul_apply, hm0, h₁, h₂, _root_.inv_one, Units.val_one, one_mul, mul_one, ← hT] at hP
  have hQ : ((constraintFactor S .mean (retainedBackgroundMovedData V₀ ((0 : ℝ) • b)) V₀ c.scale c.val.2.1)⁻¹ * retainedBackgroundMovedData V₀ ((0 : ℝ) • b) c *
      constraintFactor S .mean (retainedBackgroundMovedData V₀ ((0 : ℝ) • b)) V₀ c.scale (S.bend c.scale c.val.2.1 c.val.2.2) * (V₀ c)⁻¹ : GLN) = 1 := by
    rw [hm0, h₁, h₂]; simp
  have hlog : HasFDerivAt (LogM : Mat → Mat) (ContinuousLinearMap.id ℂ Mat) 1 := hasFDerivAt_LogM_one
  refine ⟨(Complex.I * (c.ac : ℂ))⁻¹ • (Complex.I • (-D₁ + b c + (T : Mat) * D₂ * ((T⁻¹ : GLN) : Mat))), ?_, ?_⟩
  · unfold constraintField
    refine HasDerivAt.fun_const_smul _ ?_
    refine HasFDerivAt.comp_hasDerivAt (l := (LogM : Mat → Mat)) (l' := (ContinuousLinearMap.id ℂ Mat).restrictScalars ℝ) (0 : ℝ)
      (by rw [hQ, Units.val_one]; exact hlog.restrictScalars ℝ) ?_
    have hTT : (T : Mat) * ((T⁻¹ : GLN) : Mat) = 1 := T.mul_inv
    refine (hP.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    · change _ = Complex.I • (-D₁ + b c + (T : Mat) * D₂ * ((T⁻¹ : GLN) : Mat))
      simp only [add_mul, smul_mul_assoc, mul_smul_comm, neg_mul, mul_assoc, hTT, mul_one, smul_add, smul_neg]
    · simp only [Pi.mul_apply, Units.val_mul, hT]
  · have h1 : (c.ac : ℂ) • ((Complex.I * (c.ac : ℂ))⁻¹ • (Complex.I • (-D₁ + b c + (T : Mat) * D₂ * ((T⁻¹ : GLN) : Mat)))) =
        -D₁ + b c + (T : Mat) * D₂ * ((T⁻¹ : GLN) : Mat) := by
      rw [smul_smul, smul_smul, show (c.ac : ℂ) * (Complex.I * (c.ac : ℂ))⁻¹ * Complex.I = 1 by field_simp, one_smul]
    have h2 : -D₁ + b c + (T : Mat) * D₂ * ((T⁻¹ : GLN) : Mat) - (b c - Y₁ + Y₂) =
        -(D₁ - Y₁) + (D₂ - Y₂) + (((T : Mat) - 1) * D₂ * ((T⁻¹ : GLN) : Mat) + D₂ * (((T⁻¹ : GLN) : Mat) - 1)) := by
      noncomm_ring
    rw [h1, h2]
    have h3 : ‖((T : Mat) - 1) * D₂ * ((T⁻¹ : GLN) : Mat)‖ ≤ ε * (128 / a * ‖b‖) * 2 :=
      (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hc hD₂n (norm_nonneg _) h0)) hT3 (norm_nonneg _) (by positivity))
    have h4 : ‖D₂ * (((T⁻¹ : GLN) : Mat) - 1)‖ ≤ 128 / a * ‖b‖ * (2 * ε) :=
      (norm_mul_le _ _).trans (mul_le_mul hD₂n (hT4.trans (mul_le_mul_of_nonneg_left hc zero_le_two)) (norm_nonneg _) (by positivity))
    have h5 : 1 / a ≤ 1 / a ^ 2 := one_div_le_one_div_of_le (by positivity) (by rw [pow_two]; exact mul_le_of_le_one_left ha.le ha1)
    have h6 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ ε * ‖b‖ by positivity)
    have h7 : 51000 / a ^ 2 * ε * ‖b‖ = 51000 * (1 / a ^ 2 * (ε * ‖b‖)) := by ring
    have h8 : 25000 / a ^ 2 * ε * ‖b‖ = 25000 * (1 / a ^ 2 * (ε * ‖b‖)) := by ring
    have h9 : ε * (128 / a * ‖b‖) * 2 = 256 * (1 / a * (ε * ‖b‖)) := by ring
    have h10 : 128 / a * ‖b‖ * (2 * ε) = 256 * (1 / a * (ε * ‖b‖)) := by ring
    have h11 : 0 ≤ 1 / a ^ 2 * (ε * ‖b‖) := by positivity
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
    rw [norm_neg]
    linarith only [h3, h4, h6, h7, h8, h9, h10, h11, hD₁s, hD₂s]

end CoreLean.WilsonLoop
