import CoreLean.RetainedLandauOperatorsGauge
import CoreLean.WardTaylor

/-! Matrix charts for using the Ward identities at a nontrivial background. -/

namespace CoreLean.WalkLocal

open Filter Asymptotics
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

variable {N n : ℕ} [NeZero N] [NeZero n]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "BondIndex" => Fin 4 × Site n
local notation "Chart" => BondIndex → Mat
local notation "GLN" => Matˣ

private def chartPlaquette (V : Config N n) (P : Chart) (i j : Fin 4) (x : Site n) : Mat :=
  let U (b : BondIndex) : Mat := P b * (V b.1 b.2 : Mat)
  U (i,x) * U (j,x + unit n i) * Ring.inverse (U (i,x + unit n j)) * Ring.inverse (U (j,x))

/-- The action evaluated on relative link matrices. At units it is the
usual action of the configuration obtained by multiplying the background. -/
def retainedLandauChartAction (V : Config N n) (P : Chart) : ℂ :=
  ∑ x : Site n, ∑ i : Fin 4, ∑ j : Fin 4,
    if i < j then
      1 - ntr ((1 / 2 : ℂ) • (chartPlaquette V P i j x + chartPlaquette V P j i x))
    else 0

private theorem chartPlaquette_units (V : Config N n) (P : BondIndex → GLN)
    (i j : Fin 4) (x : Site n) :
    chartPlaquette V (fun b => (P b : Mat)) i j x =
      (plaq (fun μ y => P (μ,y) * V μ y) i j x : Mat) := by
  have hInv (μ : Fin 4) (z : Site n) : Ring.inverse ((P (μ,z) : Mat) * (V μ z : Mat)) =
      (((P (μ,z) * V μ z)⁻¹ : GLN) : Mat) := by
    rw [← Units.val_mul, Ring.inverse_unit]
  simp only [chartPlaquette, plaq_eq, Units.val_mul, hInv]

/-- The chart action agrees with the physical action when the relative
matrices are supplied as units. -/
theorem retainedLandauChartAction_units (V : Config N n) (P : BondIndex → GLN) :
    retainedLandauChartAction V (fun b => (P b : Mat)) = action (fun μ x => P (μ,x) * V μ x) := by
  unfold retainedLandauChartAction action
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · simp only [hij, ite_true, actionTerm, reW, chartPlaquette_units]
    rw [plaq_swap (fun μ z => P (μ,z) * V μ z) i j x]
  · simp only [hij, ite_false]

private theorem chartPlaquette_analyticAt (V : Config N n) {P : Chart}
    (hP : ∀ b, IsUnit (P b)) (i j : Fin 4) (x : Site n) :
    AnalyticAt ℂ (fun W => chartPlaquette V W i j x) P := by
  let U (b : BondIndex) (W : Chart) : Mat := W b * (V b.1 b.2 : Mat)
  have hU (b : BondIndex) : AnalyticAt ℂ (U b) P :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : BondIndex => Mat) b).analyticAt P).fun_mul
      analyticAt_const
  have hI (b : BondIndex) : AnalyticAt ℂ (fun W => Ring.inverse (U b W)) P :=
    PropagatorsCor.analyticAt_inverse_comp (hU b) ((hP b).mul (V b.1 b.2).isUnit)
  exact (((hU (i,x)).fun_mul (hU (j,x + unit n i))).fun_mul (hI (i,x + unit n j))).fun_mul (hI (j,x))

/-- Analyticity of the matrix chart on the unit ball around the identity. -/
theorem retainedLandauChartAction_analytic (V : Config N n) :
    AnalyticOnNhd ℂ (retainedLandauChartAction V) (Metric.ball 1 1) := by
  intro P hP
  have hNear : ‖P - 1‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hP
  have hUnit (b : BondIndex) : IsUnit (P b) := by
    have h := (norm_le_pi_norm (P - 1) b).trans_lt hNear
    change ‖P b - 1‖ < 1 at h
    have h' : ‖1 - P b‖ < 1 := by rw [norm_sub_rev]; exact h
    simpa only [sub_sub_cancel] using IsUnit.one_sub_of_norm_lt_one h'
  unfold retainedLandauChartAction
  refine Finset.analyticAt_fun_sum _ fun x _ => Finset.analyticAt_fun_sum _ fun i _ =>
    Finset.analyticAt_fun_sum _ fun j _ => ?_
  by_cases h : i < j
  · simp only [h, ite_true]
    have hs := ((chartPlaquette_analyticAt V hUnit i j x).add
      (chartPlaquette_analyticAt V hUnit j i x)).fun_const_smul (c := (1 / 2 : ℂ))
    exact analyticAt_const.sub ((ntrL.analyticAt _).comp_of_eq hs rfl)
  · simp only [h, ite_false]
    exact analyticAt_const

private abbrev sourceLabel (b : BondIndex) : Sum BondIndex BondIndex := Sum.inl b
private abbrev targetLabel (b : BondIndex) : Sum BondIndex BondIndex := Sum.inr b

/-- The endpoint generators in the relative chart, with the right
generator transported by the background link. -/
def retainedLandauChartGauge (V : Config N n) (u : Form0 N n) :
    Sum BondIndex BondIndex → Mat
  | .inl (i,x) => u x
  | .inr (i,x) => Ad (V i x) (u (x + unit n i))

/-- Gauge invariance in the relative matrix chart in each physical
gauge direction. Both factors are viewed in the frame at the source. -/
theorem retainedLandauChartAction_gauge (V : Config N n) (u : Form0 N n) (B : Chart) (t : ℂ) :
    retainedLandauChartAction V
      (Ward.gauge sourceLabel targetLabel (t • retainedLandauChartGauge V u) (Ward.expI B)) =
    retainedLandauChartAction V (Ward.expI B) := by
  let Pt (b : BondIndex) : GLN := expU (Complex.I • B b)
  let gt (x : Site n) : GLN := expU (Complex.I • (t • u x))
  let Pt' (b : BondIndex) : GLN :=
    gt b.2 * Pt b * V b.1 b.2 * (gt (b.2 + unit n b.1))⁻¹ * (V b.1 b.2)⁻¹
  have hChar : Ward.expI B = fun b => (Pt b : Mat) := by
    funext b
    exact (expU_val _).symm
  have hG : Ward.gauge sourceLabel targetLabel (t • retainedLandauChartGauge V u) (Ward.expI B) =
      fun b => (Pt' b : Mat) := by
    funext b
    rcases b with ⟨i,x⟩
    change NormedSpace.exp (Complex.I • (t • u x)) * NormedSpace.exp (Complex.I • B (i,x)) *
      NormedSpace.exp (-(Complex.I • (t • Ad (V i x) (u (x + unit n i))))) = (Pt' (i,x) : Mat)
    have hAd (X : Mat) : NormedSpace.exp (Ad (V i x) X) =
        ((V i x * expU X * (V i x)⁻¹ : GLN) : Mat) := by
      rw [← expU_val, RelativeAverage.expU_Ad]
    rw [← Ad_smul, ← Ad_smul, ← Ad_neg, hAd]
    simp only [Pt', Pt, gt, Units.val_mul, expU_val, expU_inv_val]
    noncomm_ring
  rw [hG, hChar, retainedLandauChartAction_units, retainedLandauChartAction_units]
  have hCfg : (fun i x => Pt' (i,x) * V i x) =
      Config.gauge (fun i x => Pt (i,x) * V i x : Config N n) gt := by
    funext i x
    simp only [Pt', Config.gauge]
    group
  rw [hCfg, action_gauge]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
-- Compare the first two coefficients of the gauge derivative on an analytic ray.
/-- The linear and mixed second-order Ward identities at an arbitrary
background, expressed in relative bond coordinates. -/
theorem retainedLandauChart_ward (V : Config N n) (u : Form0 N n) (B : Chart) :
    let F := retainedLandauChartAction V ∘ Ward.expI
    let l := retainedLandauChartGauge V u
    let W₀ := Ward.wh0 sourceLabel targetLabel l
    let W₁ := Ward.wh1 sourceLabel targetLabel l B
    fderiv ℂ F 0 W₀ = 0 ∧
      iteratedFDeriv ℂ 2 F 0 ![B,W₀] + fderiv ℂ F 0 W₁ = 0 := by
  intro F l W₀ W₁
  let E := retainedLandauChartAction V
  let W₂ := Ward.wh2 sourceLabel targetLabel l B
  let g (W : Chart) (s : ℂ) := fderiv ℂ F (s • B) W
  have hE := retainedLandauChartAction_analytic V
  obtain ⟨r, hr, hBall⟩ := Metric.continuousAt_iff.mp
    (Ward.continuous_expI (Bd := BondIndex) (𝔸 := Mat)).continuousAt 1 zero_lt_one
  have hF : AnalyticOnNhd ℂ F (Metric.ball 0 r) := by
    intro U hU
    have hEU : Ward.expI U ∈ Metric.ball (1 : Chart) 1 := by
      have := hBall (Metric.mem_ball.mp hU)
      rwa [Ward.expI_zero] at this
    have he : AnalyticAt ℂ (Ward.expI (Bd := BondIndex) (𝔸 := Mat)) U := by
      refine analyticAt_pi_iff.2 fun b => ?_
      have hlin : AnalyticAt ℂ (fun U : Chart => Complex.I • U b) U :=
        ((Complex.I • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : BondIndex => Mat) b).analyticAt U)
      exact (NormedSpace.exp_analytic (𝕂 := ℂ) _).comp hlin
    exact (hE _ hEU).comp he
  have hRay : ∀ᶠ s in 𝓝 (0 : ℂ), s • B ∈ Metric.ball (0 : Chart) r :=
    Ward.ray_mem hr B
  have hBound : ∀ᶠ s in 𝓝 (0 : ℂ), ‖fderiv ℂ E (Ward.expI (s • B))‖ < ‖fderiv ℂ E 1‖ + 1 := by
    have he := Ward.continuous_expI (Bd := BondIndex) (𝔸 := Mat)
    have hc : ContinuousAt (fun s : ℂ => Ward.expI (s • B)) 0 :=
      he.continuousAt.comp (continuous_id.smul continuous_const).continuousAt
    have hd := (hE.fderiv 1 (Metric.mem_ball_self zero_lt_one)).continuousAt.norm
    have h := hd.comp_of_eq hc (by simp [Ward.expI_zero])
    have hbase : ‖fderiv ℂ E (Ward.expI ((0 : ℂ) • B))‖ < ‖fderiv ℂ E 1‖ + 1 := by
      rw [zero_smul, Ward.expI_zero]
      exact lt_add_one _
    exact h.eventually (gt_mem_nhds hbase)
  have hSmall : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s • B‖ ≤ 1 / 2 := by
    have hc : ContinuousAt (fun s : ℂ => ‖s • B‖) 0 := (continuous_id.smul continuous_const).norm.continuousAt
    have hbase : ‖(0 : ℂ) • B‖ < 1 / 2 := by norm_num
    exact (hc.eventually (gt_mem_nhds hbase)).mono (fun _ hs => hs.le)
  have hO : (fun s : ℂ => fderiv ℂ F (s • B) (Ward.H3 sourceLabel targetLabel l (s • B))) =O[𝓝 0]
      fun s => ‖s‖ ^ 4 := by
    refine IsBigO.of_bound ((‖fderiv ℂ E 1‖ + 1) * (640 * ‖l‖) * ‖B‖ ^ 4) ?_
    filter_upwards [hRay, hBound, hSmall] with s hs hb hs₂
    let Y := s • B
    let T : Chart := fun b => Complex.I • l (sourceLabel b) * Ward.expI Y b -
      Ward.expI Y b * (Complex.I • l (targetLabel b))
    have hY : Ward.expI Y ∈ Metric.ball (1 : Chart) 1 := by
      have := hBall (Metric.mem_ball.mp hs)
      rwa [Ward.expI_zero] at this
    have hE' : DifferentiableAt ℂ E (Ward.expI Y) := (hE _ hY).differentiableAt
    have hchain : fderiv ℂ F Y = (fderiv ℂ E (Ward.expI Y)).comp (Ward.dExpI Y) :=
      (hE'.hasFDerivAt.comp Y (Ward.hasFDerivAt_expI Y)).fderiv
    have hzero : fderiv ℂ E (Ward.expI Y) T = 0 :=
      Ward.fderiv_gauge_eq_zero sourceLabel targetLabel E l (Ward.expI Y) hE'
        (Eventually.of_forall (retainedLandauChartAction_gauge V u Y))
    have hRem := Ward.norm_dExpI_H3_sub_le sourceLabel targetLabel l Y hs₂
    let W := Ward.dExpI Y (Ward.H3 sourceLabel targetLabel l Y)
    change ‖fderiv ℂ F Y (Ward.H3 sourceLabel targetLabel l Y)‖ ≤ _
    rw [hchain, ContinuousLinearMap.comp_apply]
    change ‖fderiv ℂ E (Ward.expI Y) W‖ ≤ _
    rw [show W = (W - T) + T by abel, map_add, hzero, add_zero]
    calc
      _ ≤ ‖fderiv ℂ E (Ward.expI Y)‖ * ‖W - T‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℂ E 1‖ + 1) * (640 * ‖l‖ * ‖Y‖ ^ 4) :=
        mul_le_mul hb.le hRem (norm_nonneg _) (by positivity)
      _ = _ := by
        simp only [Y, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖s‖ ^ 4)]
        ring
  have h0 := Ward.analyticAt_ray hr hF B W₀
  have h1 := Ward.analyticAt_ray hr hF B W₁
  have h2 := Ward.analyticAt_ray hr hF B W₂
  obtain ⟨G₀, hG₀, hT₀⟩ := Ward.taylor_four h0
  obtain ⟨G₁, hG₁, hT₁⟩ := Ward.taylor_four h1
  obtain ⟨G₂, hG₂, hT₂⟩ := Ward.taylor_four h2
  have hMain : (fun s : ℂ => g W₀ s + s * g W₁ s + s ^ 2 * g W₂ s) =O[𝓝 0]
      fun s => ‖s‖ ^ 4 := by
    refine hO.congr' (Eventually.of_forall fun s => ?_) EventuallyEq.rfl
    simp only [g, Ward.H3_ray, W₀, W₁, W₂, map_add, map_smul, smul_eq_mul]
  let d (W : Chart) (i : ℕ) := iteratedDeriv i (g W) 0
  let K (s : ℂ) := G₀ s + d W₁ 3 / 6 + s * G₁ s + d W₂ 2 / 2 +
    s * (d W₂ 3 / 6) + s ^ 2 * G₂ s
  have hK : ContinuousAt K 0 :=
    ((((hG₀.add continuousAt_const).add (continuousAt_id.mul hG₁)).add continuousAt_const).add
      (continuousAt_id.mul continuousAt_const)).add ((continuousAt_id.pow 2).mul hG₂)
  have hKb : (fun s : ℂ => s ^ 4 * K s) =O[𝓝 0] fun s => ‖s‖ ^ 4 := by
    have h4 : (fun s : ℂ => s ^ 4) =O[𝓝 0] fun s => ‖s‖ ^ 4 :=
      IsBigO.of_bound 1 (Eventually.of_forall fun s => by simp [norm_pow])
    simpa using h4.mul (hK.isBigO_one ℝ)
  have hPoly : (fun s : ℂ => d W₀ 0 + (d W₀ 1 + d W₁ 0) * s +
    (d W₀ 2 / 2 + d W₁ 1 + d W₂ 0) * s ^ 2 +
      (d W₀ 3 / 6 + d W₁ 2 / 2 + d W₂ 1) * s ^ 3) =O[𝓝 0] fun s => ‖s‖ ^ 4 := by
    refine ((hMain.sub hKb).congr' ?_ EventuallyEq.rfl)
    filter_upwards [hT₀, hT₁, hT₂] with s hs₀ hs₁ hs₂
    change g W₀ s = _ at hs₀
    change g W₁ s = _ at hs₁
    change g W₂ s = _ at hs₂
    simp only [K, d]
    rw [hs₀, hs₁, hs₂]
    ring
  obtain ⟨e₀,e₁,_,_⟩ := Ward.cubic_eq_zero hPoly
  have hd (W : Chart) (k : ℕ) : d W k = iteratedFDeriv ℂ (k+1) F 0 (Ward.rayVec B W k) :=
    Ward.iteratedDeriv_ray hr hF B W k
  rw [hd] at e₀
  rw [hd, hd] at e₁
  refine ⟨?_, ?_⟩
  · change iteratedFDeriv ℂ 1 F 0 (fun _ => W₀) = 0 at e₀
    simpa only [iteratedFDeriv_one_apply] using e₀
  · have hb : Ward.rayVec B W₀ 1 = ![B,W₀] := by funext i; fin_cases i <;> rfl
    rw [hb] at e₁
    change iteratedFDeriv ℂ 2 F 0 ![B,W₀] + iteratedFDeriv ℂ 1 F 0 (fun _ => W₁) = 0 at e₁
    simpa only [iteratedFDeriv_one_apply] using e₁

end

end CoreLean.WalkLocal
