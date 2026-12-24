module

public import CoreLean.RetainedCriticalVariation
public import CoreLean.RetainedCriticalCharts
public import CoreLean.RetainedCriticalMoveBounds
public import CoreLean.RetainedAverageWeightedGeometry

@[expose] public section

/-! Real stationarity in the fixed-data chart, and the layer norm of Q. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete RetainedGauge
  RetainedVariational BlockFormDirichlet SFBounds Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Ω" => (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "𝑣[" A "]" => landauValueNorm (fun _ => 1) (-1) A

omit [NeZero N] in
private theorem critical_gauge_curve_smooth (Γ : ℝ → Cfg) (v : Fine → Matˣ)
    (i : Fin 4) (x : Fine) (hΓ : ContDiffAt ℝ 1 (fun t => (Γ t i x : Mat)) 0) :
    ContDiffAt ℝ 1 (fun t => ((Γ t).gauge v i x : Mat)) 0 := by
  have hL : ContDiffAt ℝ 1 (fun _ : ℝ => (v x : Mat)) 0 := contDiffAt_const
  have hR : ContDiffAt ℝ 1 (fun _ : ℝ => (((v (x + unit _ i))⁻¹ : Matˣ) : Mat)) 0 := contDiffAt_const
  simpa only [Config.gauge, Units.val_mul] using (hL.mul hΓ).mul hR

/-- A fixed real gauge change preserves stationarity along the actual data
fibres. This applies even when the representative chart itself varies. -/
theorem retained_critical_stationary_gauge (U : Cfg) (u : Fine → Matˣ)
    (hu : ∀ x, u x ∈ G.carrier) (hU : StationaryInDataFibre S G U) :
    StationaryInDataFibre S G (U.gauge u) := by
  intro Γ hΓ₀ hΓ hFibre
  let v : Fine → Matˣ := fun x => (u x)⁻¹
  let W (t : ℝ) := (Γ t).gauge v
  have hv (x : Fine) : v x ∈ G.carrier := G.carrier.inv_mem (hu x)
  have hInv : (U.gauge u).gauge v = U := RelativeAverage.gauge_gauge_inv U u
  have hW₀ : W 0 = U := by rw [show W 0 = (Γ 0).gauge v by rfl, hΓ₀, hInv]
  have hW (i : Fin 4) (x : Fine) : ContDiffAt ℝ 1 (fun t => (W t i x : Mat)) 0 :=
    critical_gauge_curve_smooth Γ v i x (hΓ i x)
  have hData : gaugeLayerData S (layerData S (U.gauge u)) v = layerData S U := by
    rw [← layerData_gauge, hInv]
  have hWFibre : ∀ᶠ t in 𝓝 (0 : ℝ), W t ∈ DataFibre S G (layerData S U) := by
    filter_upwards [hFibre] with t ht
    have ht' := DataFibre.gauge (show Γ t ∈ DataFibre S G (layerData S (U.gauge u)) from ht) hv
    rwa [hData] at ht'
  have hEq : (fun t => action (W t)) = fun t => action (Γ t) :=
    funext fun t => action_gauge (Γ t) v
  exact hEq ▸ hU W hW₀ hW hWFibre

/-- The unweighted norm of the full linear layer average uses only the
two scales met by each physical row. -/
theorem retained_critical_average_norm (U : Cfg) {CQ : ℝ}
    (hLocal : RetainedAverageLocalBounds S U CQ)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L^S.mM : ℕ) : ℝ)) (A : Forms) :
    retainedLinearisingLayerNorm Ω (fun _ => 1) (retainedLinearisingAverage Ω U A) ≤
      2 * (S.L : ℝ) * 𝑣[A] := by
  let n := 𝑣[A]
  have hL : 0 ≤ (S.L : ℝ) := Nat.cast_nonneg _
  have hn : 0 ≤ n := retainedLinearisingValue_nonneg (fun _ => 1) (fun _ => zero_le_one) A
  apply (retainedLinearisingLayerNorm_le Ω _ _ (by positivity : 0 ≤ 2 * (S.L : ℝ) * n)).2
  intro c
  let a := c.val.ac
  have ha : 0 < a := c.val.ac_pos
  have hBound (b : Fine × Fin 4) (hb : b ∈ layerAverageSupport S c.val) :
      ‖A b.2 b.1‖ ≤ (S.L : ℝ) * n / a := by
    have hs := (retainedAverage_support_scales hRM c.val hb).2
    have ht := S.sp_mono hs
    rw [SeqDom.sp_succ] at ht
    have hSp : a ≤ (S.L : ℝ) * vectorBlockSpacing S b.1 := by
      change sp S.L S.k c.val.scale ≤ _
      simpa only [vectorBlockSpacing, sp, a0, mul_comm] using ht
    have hSample := landauValue_sample_le (fun _ => 1) (-1) A b.2 b.1
    simp only [landauSiteWeight, neg_neg, Real.rpow_one, one_mul] at hSample
    apply (le_div_iff₀ ha).2
    rw [mul_comm ‖A b.2 b.1‖ a]
    exact (mul_le_mul_of_nonneg_right hSp (norm_nonneg _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hSample hL)
  have hQ := hLocal.sup_bound A c.val ((S.L : ℝ) * n / a)
    (div_nonneg (mul_nonneg hL hn) ha.le) hBound
  have h := mul_le_mul_of_nonneg_left hQ ha.le
  change retainedAverageLayerWeight S (fun _ => 1) (-1) c.val * ‖_‖ ≤ _
  simp only [retainedAverageLayerWeight, neg_neg, Real.rpow_one, one_mul]
  exact h.trans_eq (by field_simp [ha.ne'])

end

end CoreLean.WalkLocal