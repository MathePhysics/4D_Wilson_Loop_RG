module

public import CoreLean.RelativeAverageCov
public import CoreLean.RelativeAverageLinear

@[expose] public section

/-! Covariance of the mean when both configurations lie in the defining chart. -/

namespace CoreLean.RelativeAverage

open Filter Topology LatticePaths BlockPaths MeanTransports GroupMean
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

private theorem Ad_mean_step {k : ℕ} (g : GLN) (Y : Fin k → Mat) (Z : Mat) :
    Ad g (T Y Z) = T (fun i => Ad g (Y i)) (Ad g Z) := by
  simp only [T, Ad_smul, Ad_sum, Ad_add, Phi, Ad_sub, Ad_psi, Ad_neg]

private theorem mean_steps_tendsto {k : ℕ} (hk : 0 < k) (Y : Fin k → Mat)
    (hY : ∀ i, ‖Y i‖ ≤ 1 / 512) :
    Tendsto (fun n : ℕ => (T Y)^[n] 0) atTop (𝓝 (meanV Y)) := by
  obtain ⟨hV, hStationary⟩ := meanV_spec hk hY
  have hFix : T Y (meanV Y) = meanV Y := (sum_psi_eq_zero_iff hk Y _).1 hStationary
  have hBound (n : ℕ) : ‖(T Y)^[n] 0‖ ≤ 2 * (1 / 512 : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact T_mapsTo hk Y (1 / 512) hY hM512 ih
  have hDiff (n : ℕ) : ‖(T Y)^[n] 0 - meanV Y‖ ≤ (1 / 2 : ℝ) ^ n * ‖meanV Y‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have h := T_contract hk Y (1 / 512) hY hM512 (Z' := meanV Y) (hBound n) (by linarith)
      rw [hFix] at h
      refine h.trans ?_
      rw [pow_succ]
      linarith
  apply tendsto_iff_norm_sub_tendsto_zero.2
  refine squeeze_zero (fun _ => norm_nonneg _) hDiff ?_
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_const ‖meanV Y‖

/-- Similarity commutes with the mean on the intersection of the two
defining charts, including their boundaries. -/
theorem meanV_Ad_on_chart {k : ℕ} (hk : 0 < k) (g : GLN) (Y : Fin k → Mat)
    (hY : ∀ i, ‖Y i‖ ≤ 1 / 512) (hY' : ∀ i, ‖Ad g (Y i)‖ ≤ 1 / 512) :
    meanV (fun i => Ad g (Y i)) = Ad g (meanV Y) := by
  let Y' := fun i => Ad g (Y i)
  have hSteps (n : ℕ) : (T Y')^[n] 0 = Ad g ((T Y)^[n] 0) := by
    induction n with
    | zero => simp [Ad]
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Ad_mean_step]
  have hLim : Tendsto (fun n : ℕ => Ad g ((T Y)^[n] 0)) atTop (𝓝 (Ad g (meanV Y))) :=
    ((AdL g).continuous.continuousAt).tendsto.comp (mean_steps_tendsto hk Y hY)
  exact tendsto_nhds_unique (mean_steps_tendsto hk Y' hY') (hLim.congr (fun n => (hSteps n).symm))

/-- Source and target hypotheses use the logarithm and exponent
conditions in the definition of the mean transport. -/
def MeanTransportChartAt {n : ℕ} [NeZero n] (V : Config N n) (z : Site n) (h : ℕ) : Prop :=
  ∀ x i, ‖(quotG V z h x i : Mat) - 1‖ < 1 ∧ ‖expsG V z h x i‖ ≤ 1 / 512

/-- On its defining chart, every relative path holonomy has an
exponential representative with norm at most the chart radius. -/
theorem meanTransportChartAt_iff {n : ℕ} [NeZero n] (V : Config N n) (z : Site n) (h : ℕ) :
    MeanTransportChartAt V z h ↔
      ∀ x i, ∃ Y : Mat, quotG V z h x i = expU (Complex.I • Y) ∧ ‖Y‖ ≤ 1 / 512 := by
  constructor
  · intro hChart x i
    obtain ⟨hLog, hExp⟩ := hChart x i
    refine ⟨expsG V z h x i, ?_, hExp⟩
    apply Units.ext
    change (quotG V z h x i : Mat) =
      (expU (Complex.I • ((1 / Complex.I : ℂ) • LogM (quotG V z h x i : Mat))) : Mat)
    rw [expU_val, smul_smul, mul_one_div_cancel Complex.I_ne_zero, one_smul, exp_LogM hLog]
  · intro hChart x i
    obtain ⟨Y, hY, hSmall⟩ := hChart x i
    rw [show expsG V z h x i = (1 / Complex.I : ℂ) • LogM (quotG V z h x i : Mat) from rfl,
      hY, expU_val, LogM_exp (by rw [CoreLean.norm_I_smul]; linarith [log_two_gt_eighth]),
      smul_smul, one_div, inv_mul_cancel₀ Complex.I_ne_zero, one_smul]
    refine ⟨(BakerCampbellHausdorff.norm_exp_sub_one_le ℂ _).trans_lt ?_, hSmall⟩
    rw [sub_lt_iff_lt_add, ← show Real.exp (Real.log 2) = (1 : ℝ) + 1 by
      rw [Real.exp_log (by norm_num)]; norm_num, Real.exp_lt_exp, CoreLean.norm_I_smul]
    linarith [log_two_gt_eighth]

/-- Exact gauge covariance whenever both mean transports are defined
in the source and target charts. -/
theorem trans_gauge_on_chart {n : ℕ} [NeZero n] (V : Config N n) (g : Site n → GLN)
    (z : Site n) (h : ℕ) (hV : MeanTransportChartAt V z h)
    (hV' : MeanTransportChartAt (V.gauge g) z h) (x : Pts h) :
    trans (V.gauge g) z h x = g z * trans V z h x * (g (ofs z (offP h x)))⁻¹ := by
  have hExps (i : Fin (nG h x)) : ‖Ad (g z) (expsG V z h x i)‖ ≤ 1 / 512 := by
    have := (hV' x i).2
    rw [expsG_gauge] at this
    exact this
  rw [trans, expsG_gauge, holG_gauge]
  unfold mean trans
  rw [meanV_Ad_on_chart (card_ords_pos _) _ _ (fun i => (hV x i).2) hExps,
    ← Ad_smul, expU_Ad]
  unfold mean
  group

end

end CoreLean.RelativeAverage
