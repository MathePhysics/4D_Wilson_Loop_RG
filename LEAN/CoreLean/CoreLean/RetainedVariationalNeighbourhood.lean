module

public import CoreLean.RetainedVariationalRepresentative
public import CoreLean.RetainedVariationalInverseChart

@[expose] public section

/-! Local normalisation of real fields near a point of the constraint chart. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete RetainedGauge
  RetainedAdmissiblePair RetainedAxialRepresentative LatticeKappa LatticePaths
  RelativeAverage WalkLocal Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)

private theorem fine_norm_le_block_norm (S : SeqDom) (A : Mat) (x : Fine[S]) :
    ‖(aC S) • A‖ ≤ vectorBlockSpacing S x * ‖A‖ := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hSp : a0 S ≤ vectorBlockSpacing S x :=
    le_mul_of_one_le_right (a0_pos S).le (one_le_pow₀ hL)
  rw [norm_smul, show ‖aC S‖ = a0 S from Complex.norm_of_nonneg (a0_pos S).le]
  exact mul_le_mul_of_nonneg_right hSp (norm_nonneg _)

/-- The bond ratio after undoing a fixed reference gauge. -/
def fineFieldRatio (S : SeqDom) (U : Cfg[S]) (u : Fine[S] → GLN) (W : Cfg[S])
    (μ : Fin 4) (x : Fine[S]) : GLN :=
  (W.gauge (fun y => (u y)⁻¹)) μ x * (U μ x)⁻¹

/-- The fine exponential coordinate before the variable axial normalisation. -/
def fineFieldCoordinate (S : SeqDom) (U : Cfg[S]) (u : Fine[S] → GLN) (W : Cfg[S]) : Forms[S] :=
  fun μ x => fineLogCoordinate S (fineFieldRatio S U u W μ x)

/-- The fine exponential coordinate is differentiable along a differentiable
family of physical link matrices on the logarithm domain. -/
theorem fineFieldCoordinate_differentiableAt (S : SeqDom) (U : Cfg[S]) (u : Fine[S] → GLN)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (W : E → Cfg[S]) (p₀ : E)
    (hW : ∀ μ x, DifferentiableAt ℝ (fun p => (W p μ x : Mat)) p₀)
    (hRatio : ∀ μ x, ‖(fineFieldRatio S U u (W p₀) μ x : Mat) - 1‖ < 1) :
    DifferentiableAt ℝ (fun p => fineFieldCoordinate S U u (W p)) p₀ := by
  refine differentiableAt_pi.2 fun μ => differentiableAt_pi.2 fun x => ?_
  let R (p : E) : Mat := fineFieldRatio S U u (W p) μ x
  have hR : DifferentiableAt ℝ R p₀ := by
    let P (Z : Mat) : Mat := (((u x)⁻¹ : GLN) : Mat) * Z * (u (x + unit _ μ) : Mat) *
      (((U μ x)⁻¹ : GLN) : Mat)
    have hP : AnalyticAt ℂ P (W p₀ μ x : Mat) :=
      ((analyticAt_const.fun_mul analyticAt_id).fun_mul analyticAt_const).fun_mul analyticAt_const
    have hPℝ : AnalyticAt ℝ P (W p₀ μ x : Mat) := hP.restrictScalars
    have hD : DifferentiableAt ℝ (fun p => P (W p μ x : Mat)) p₀ :=
      DifferentiableAt.fun_comp' (f := fun p => (W p μ x : Mat)) (g := P) p₀
        hPℝ.differentiableAt (hW μ x)
    simpa only [R, P, fineFieldRatio, Config.gauge, Units.val_mul, _root_.inv_inv] using hD
  let F (Z : Mat) := (Complex.I * aC S)⁻¹ • LogM Z
  have hLog : AnalyticAt ℂ (LogM (N := N)) (R p₀) := analyticOnNhd_LogM _ (hRatio μ x)
  have hA : AnalyticAt ℂ F (R p₀) := hLog.fun_const_smul
  have hReal : AnalyticAt ℝ F (R p₀) := hA.restrictScalars
  change DifferentiableAt ℝ (F ∘ R) p₀
  exact hReal.differentiableAt.comp p₀ hR

/-- The fine exponential chart covers a neighbourhood in the real gauge
fields. The recovered coordinate can be confined to any neighbourhood of
the base generator. -/
theorem retained_fine_field_coordinate (G : GaugeGroup N) (hGc : IsClosed G.mats) :
    ∃ q : ℝ, 0 < q ∧ ∀ (S : SeqDom) (U : Cfg[S]), IsGField G U →
      ∀ (u : Fine[S] → GLN), (∀ x, u x ∈ G.carrier) →
      ∀ (A : Forms[S]), (∀ μ x, ‖aC S • A μ x‖ < q) →
      let W₀ := (AverageHolo.moveC U (aC S • A)).gauge u
      let B := fineFieldCoordinate S U u
      B W₀ = A ∧ ∀ s ∈ 𝓝 A, ∀ᶠ W in 𝓝[{W : Cfg[S] | IsGField G W}] W₀,
        B W ∈ s ∧ (∀ μ x, B W μ x ∈ G.lie) ∧ W = (AverageHolo.moveC U (aC S • B W)).gauge u := by
  obtain ⟨_, ⟨r, hr, hr₁, hChart⟩, _, _⟩ := Logarithm.logarithm G hGc
  let q := r / 4
  have hq : 0 < q := div_pos hr (by norm_num)
  have hqLog : q < Real.log 2 := by dsimp only [q]; linarith only [hr₁, Real.log_two_gt_d9]
  refine ⟨q, hq, ?_⟩
  intro S U hU u hu A hA W₀ B
  let R := fineFieldRatio S U u
  have hR₀ (μ : Fin 4) (x : Fine[S]) : R W₀ μ x = expU (Complex.I • (aC S • A μ x)) := by
    simp only [R, fineFieldRatio, W₀, gauge_gauge_inv]
    change (expU (Complex.I • (aC S • A μ x)) * U μ x) * (U μ x)⁻¹ = _
    rw [mul_assoc, mul_inv_cancel, mul_one]
  have hB₀ : B W₀ = A := by
    funext μ x
    change fineLogCoordinate S (R W₀ μ x) = A μ x
    rw [hR₀, fineLogCoordinate_exp S _ ((hA μ x).trans hqLog)]
  have hSmall₀ (μ : Fin 4) (x : Fine[S]) : ‖(R W₀ μ x : Mat) - 1‖ < r := by
    rw [hR₀, expU_val]
    let Z := Complex.I • (aC S • A μ x)
    have hN : ‖Z‖ < r / 4 := by simpa only [Z, q, norm_smul, Complex.norm_I, one_mul] using hA μ x
    have hN₁ : ‖Z‖ ≤ 1 := hN.le.trans (by linarith only [hr₁])
    exact ((BakerCampbellHausdorff.norm_exp_sub_one_le ℂ Z).trans
      (exp_sub_one_le_two_mul' (norm_nonneg Z) hN₁)).trans_lt (by linarith only [hN, hr])
  have hR (μ : Fin 4) (x : Fine[S]) : Continuous (fun W : Cfg[S] => (R W μ x : Mat)) := by
    have hRead : Continuous (fun W : Cfg[S] => (W μ x : Mat)) :=
      Units.continuous_val.comp ((continuous_apply x).comp (continuous_apply μ))
    simp only [R, fineFieldRatio, Config.gauge, Units.val_mul]
    exact ((continuous_const.mul hRead).mul continuous_const).mul continuous_const
  have hB : ContinuousAt B W₀ := by
    refine continuousAt_pi.2 fun μ => continuousAt_pi.2 fun x => ?_
    have hLog : AnalyticAt ℂ (LogM (N := N)) (R W₀ μ x : Mat) :=
      analyticOnNhd_LogM _ ((hSmall₀ μ x).trans hr₁)
    have hRAt : ContinuousAt (fun W : Cfg[S] => (R W μ x : Mat)) W₀ := (hR μ x).continuousAt
    have hLogR : ContinuousAt (fun W : Cfg[S] => LogM (R W μ x : Mat)) W₀ :=
      hLog.continuousAt.comp_of_eq hRAt rfl
    change ContinuousAt (fun W => (Complex.I * aC S)⁻¹ • LogM (R W μ x : Mat)) W₀
    exact hLogR.const_smul ((Complex.I * aC S)⁻¹)
  refine ⟨hB₀, ?_⟩
  intro s hs
  have hNearS : ∀ᶠ W in 𝓝 W₀, B W ∈ s :=
    hB.tendsto.eventually (by rwa [hB₀])
  have hNearR : ∀ᶠ W in 𝓝 W₀, ∀ μ x, ‖(R W μ x : Mat) - 1‖ < r := by
    refine eventually_all.2 fun μ => eventually_all.2 fun x => ?_
    exact (((hR μ x).sub continuous_const).norm.continuousAt).eventually_lt continuousAt_const (hSmall₀ μ x)
  filter_upwards [hNearS.filter_mono nhdsWithin_le_nhds, hNearR.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with W hWs hWr hWG
  have hCoord (μ : Fin 4) (x : Fine[S]) : B W μ x ∈ G.lie ∧
      expU (Complex.I • (aC S • B W μ x)) = R W μ x := by
    have hRatio : R W μ x ∈ G.carrier := by
      exact G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.inv_mem (hu x))
        (hWG μ x)) (G.carrier.inv_mem (G.carrier.inv_mem (hu (x + unit _ μ)))))
        (G.carrier.inv_mem (hU μ x))
    obtain ⟨X, hX, hExp, hN, hLog⟩ := hChart (R W μ x) hRatio (hWr μ x).le
    obtain ⟨hLie, _, he⟩ := fineLogCoordinate_of_real_log S _ hX hExp hN hLog
    exact ⟨hLie, he⟩
  have hMove : AverageHolo.moveC U (aC S • B W) = W.gauge (fun y => (u y)⁻¹) := by
    funext μ x
    change expU (Complex.I • (aC S • B W μ x)) * U μ x = (W.gauge (fun y => (u y)⁻¹)) μ x
    rw [(hCoord μ x).2]
    unfold R fineFieldRatio
    rw [mul_assoc, inv_mul_cancel, mul_one]
  refine ⟨hWs, fun μ x => (hCoord μ x).1, ?_⟩
  rw [hMove]
  have hUndo : (W.gauge (fun y => (u y)⁻¹)).gauge u = W := by
    simpa only [_root_.inv_inv] using gauge_gauge_inv W (fun y => (u y)⁻¹)
  exact hUndo.symm

/-- A neighbourhood in the real gauge fields is covered by arbitrarily
small neighbourhoods of the corresponding fine exponential coordinate. -/
theorem retained_fine_exponential_neighbourhood (G : GaugeGroup N) (hGc : IsClosed G.mats) :
    ∃ q : ℝ, 0 < q ∧ ∀ (S : SeqDom) (U : Cfg[S]), IsGField G U →
      ∀ (u : Fine[S] → GLN), (∀ x, u x ∈ G.carrier) →
      ∀ (A : Forms[S]), (∀ μ x, ‖aC S • A μ x‖ < q) →
      ∀ s ∈ 𝓝 A, ∀ᶠ W in 𝓝[{W : Cfg[S] | IsGField G W}]
          ((AverageHolo.moveC U (aC S • A)).gauge u),
        ∃ B ∈ s, (∀ μ x, B μ x ∈ G.lie) ∧ W = (AverageHolo.moveC U (aC S • B)).gauge u := by
  obtain ⟨q, hq, hChart⟩ := retained_fine_field_coordinate G hGc
  refine ⟨q, hq, ?_⟩
  intro S U hU u hu A hA s hs
  filter_upwards [(hChart S U hU u hu A hA).2 s hs] with W hW
  exact ⟨fineFieldCoordinate S U u W, hW.1, hW.2⟩

/-- In fine exponential coordinates at a chart point, the axial gauge and
the normalised fine coordinate are analytic. For real nearby fields they
give the exact decomposition and preserve the prescribed layer data. -/
theorem retained_constraintChart_nearby_moves_of_block_charts (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (S : SeqDom), hS S = h →
      2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (U : Cfg[S]) (α : ℝ), 0 ≤ α → (S.L : ℝ)^2 * α ≤ ε → IsGField G U →
      (∀ p : BPt S, 1 ≤ p.val.1 → DeterminingBlockPlaquetteChart S p U α) →
      ∀ (A₀ : Forms[S]), (∀ μ x, vectorBlockSpacing S x * ‖A₀ μ x‖ < ε) →
      (∀ μ x, A₀ μ x ∈ G.lie) →
      let u := principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • A₀))
      let W (B : Forms[S]) := (AverageHolo.moveC U (aC S • B)).gauge u
      let v (B : Forms[S]) := axialRepresentative S .mean U (W B)
      let Y (B : Forms[S]) := axialChartCoordinate S U (W B) u
      (∀ x, u x ∈ G.carrier) ∧ v A₀ = (fun _ => 1) ∧ Y A₀ = A₀ ∧
      (∀ x, AnalyticAt ℂ (fun B => (v B x : Mat)) A₀) ∧
      (∀ μ x, AnalyticAt ℂ (fun B => Y B μ x) A₀) ∧
      ∀ᶠ B in 𝓝 A₀, (∀ μ x, B μ x ∈ G.lie) →
        (∀ μ x, Y B μ x ∈ G.lie) ∧
        (W B).gauge (v B) = (AverageHolo.moveC U (aC S • Y B)).gauge u ∧
        (∃! g : Fine[S] → GLN, IsAxialRepresentative G S .mean U (W B) g) ∧
        layerData S ((W B).gauge (v B)) = layerData S (W B) ∧
        IsAxialRepresentative G S .mean U (W B) (v B) := by
  obtain ⟨_, ⟨r, hr, hr₁, hGroupChart⟩, _, _⟩ := Logarithm.logarithm G hGc
  obtain ⟨c₄, _, s, C₁, C₂, _, _, hs, _, _, _, _, _, hPairs⟩ :=
    retained_admissible_pair_small_fields_of_block_charts G hGc h hh (r₀ := 1) zero_lt_one
  let ε := min (s / 2) (r / 4)
  refine ⟨ε, lt_min (half_pos hs) (div_pos hr (by norm_num)), ?_⟩
  intro S hS' hRM U α hα hαε hU hP A₀ hA₀ hReal u W v Y
  have hαs : (S.L : ℝ)^2 * α ≤ s :=
    (hαε.trans (min_le_left _ _)).trans (half_le_self hs.le)
  have hRM₁ : S.L ≤ S.R * S.L ^ S.mM := by
    have h := (Nat.mul_le_mul_right S.L (by decide : 1 ≤ 2)).trans hRM
    simpa only [one_mul] using h
  let V (B : Forms[S]) := AverageHolo.moveC U (aC S • B)
  have hPair (B : Forms[S]) (hB : ∀ μ x, vectorBlockSpacing S x * ‖B μ x‖ ≤ s / 2) :
      AdmissiblePairAt G S U 0 B c₄ C₁ C₂ :=
    (hPairs S hS' U 0 B α hα hαs hU hP fun μ x =>
      ⟨by simpa only [Pi.zero_apply, norm_zero, mul_zero] using (half_pos hs).le, hB μ x⟩).1
  have hA₀s (μ : Fin 4) (x : Fine[S]) : vectorBlockSpacing S x * ‖A₀ μ x‖ < s / 2 :=
    (hA₀ μ x).trans_le (min_le_left _ _)
  have hAt := hPair A₀ (fun μ x => (hA₀s μ x).le)
  have hu (x : Fine[S]) : u x ∈ G.carrier := by
    have he : u x = pairTransformation S U 0 A₀ x := by
      simpa only [u, smul_zero, RelativeAverage.moveC_zero] using hAt.principal x
    rw [he]
    exact hAt.real (fun _ _ => G.zero_mem_lie) hReal x
  have hAV (B : Forms[S]) (hB : ∀ μ x, B μ x ∈ G.lie)
      (hPairB : AdmissiblePairAt G S U 0 B c₄ C₁ C₂) :
      AxialTransportData G S .mean U ∧ AxialTransportData G S .mean (V B) := by
    simpa only [V, smul_zero, RelativeAverage.moveC_zero] using
      hPairB.mean_transports (fun _ _ => G.zero_mem_lie) hB
  obtain ⟨hUT, hVT⟩ := hAV A₀ hReal hAt
  have hWT : AxialTransportData G S .mean (W A₀) := hVT.gauge u hu
  have hUavg (p : BPt S) (j : ℕ) (hj : j < p.val.1) :
      BlockAveragingChart S p j (averaged S U j) := by
    simpa only [smul_zero, RelativeAverage.moveC_zero] using (hAt.open_charts p j hj).1
  have hUtr (p : BPt S) (j : ℕ) (hj : j < p.val.1) :
      BlockTransportChart S .mean p j (averaged S U j) := by
    simpa only [smul_zero, RelativeAverage.moveC_zero] using (hAt.open_charts p j hj).2.2.2.1
  have hVavg (p : BPt S) (j : ℕ) (hj : j < p.val.1) :
      BlockAveragingChart S p j (averaged S (V A₀) j) := by
    simpa only [V, smul_zero, RelativeAverage.moveC_zero] using (hAt.open_charts p j hj).2.1
  have hVtr (p : BPt S) (j : ℕ) (hj : j < p.val.1) :
      BlockTransportChart S .mean p j (averaged S (V A₀) j) := by
    simpa only [V, smul_zero, RelativeAverage.moveC_zero] using (hAt.open_charts p j hj).2.2.2.2.1
  have hUD := axialRepresentativeAnalyticDomain_of_block_charts S U hUavg hUtr
  have hWD : AxialRepresentativeAnalyticDomain S .mean (W A₀) :=
    axialRepresentativeAnalyticDomain_gauge_of_block_charts S (V A₀) G u hu hVavg hVtr
  have hSmall (μ : Fin 4) (x : Fine[S]) : ‖(aC S) • A₀ μ x‖ < r / 4 := by
    exact (fine_norm_le_block_norm S (A₀ μ x) x).trans_lt
      ((hA₀ μ x).trans_le (min_le_right _ _))
  have hLog₂ : r / 4 < Real.log 2 := by linarith only [hr₁, Real.log_two_gt_d9]
  have hAx : InAxialGauge S .mean U (constraintChartMove S U A₀) :=
    (constraintChartMove_real_axial S G U A₀ hAt hU hReal).2
  obtain ⟨hv₀, hY₀⟩ := axialChartCoordinate_base S G U A₀ hUT hWT hAx
    (fun μ x => (hSmall μ x).trans hLog₂)
  have hWA (μ : Fin 4) (x : Fine[S]) : AnalyticAt ℂ (fun B => (W B μ x : Mat)) A₀ := by
    have hArg : AnalyticAt ℂ (fun B : Forms[S] => aC S • B) A₀ := analyticAt_id.fun_const_smul
    have hV : AnalyticAt ℂ (fun B => (V B μ x : Mat)) A₀ :=
      (moveC_analyticAt U (aC S • A₀) μ x).comp_of_eq hArg rfl
    simp only [W, Config.gauge, Units.val_mul]
    exact (analyticAt_const.fun_mul hV).fun_mul analyticAt_const
  have hRatio₀ (μ : Fin 4) (x : Fine[S]) : ‖(axialChartRatio S U (W A₀) u μ x : Mat) - 1‖ < r := by
    have hId : (W A₀).gauge (v A₀) = W A₀ := by
      rw [show v A₀ = fun _ => 1 from hv₀]
      funext ν y
      simp only [Config.gauge, one_mul, _root_.inv_one, mul_one]
    have he : axialChartRatio S U (W A₀) u μ x = expU (Complex.I • (aC S • A₀ μ x)) := by
      unfold axialChartRatio
      change (((W A₀).gauge (v A₀)).gauge (fun y => (u y)⁻¹)) μ x * (U μ x)⁻¹ = _
      rw [hId, show W A₀ = (V A₀).gauge u from rfl, gauge_gauge_inv]
      change (expU (Complex.I • (aC S • A₀ μ x)) * U μ x) * (U μ x)⁻¹ = _
      rw [mul_assoc, mul_inv_cancel, mul_one]
    rw [he, expU_val]
    let Z := Complex.I • (aC S • A₀ μ x)
    have hZ : ‖Z‖ < r / 4 := by rw [show ‖Z‖ = ‖aC S • A₀ μ x‖ by simp [Z, norm_smul]]; exact hSmall μ x
    have hZ₁ : ‖Z‖ ≤ 1 := hZ.le.trans (by linarith only [hr₁])
    exact ((BakerCampbellHausdorff.norm_exp_sub_one_le ℂ Z).trans
      (exp_sub_one_le_two_mul' (norm_nonneg Z) hZ₁)).trans_lt (by linarith only [hZ, hr])
  have hvA (x : Fine[S]) : AnalyticAt ℂ (fun B => (v B x : Mat)) A₀ :=
    retained_axial_representative_holomorphic S .mean (fun _ => U) W A₀
      (fun _ _ => analyticAt_const) hWA hUD hWD x
  have hYA (μ : Fin 4) (x : Fine[S]) : AnalyticAt ℂ (fun B => Y B μ x) A₀ :=
    axialChartCoordinate_analyticAt S U u W A₀ hUD hWD hWA μ x ((hRatio₀ μ x).trans hr₁)
  refine ⟨hu, hv₀, hY₀, hvA, hYA, ?_⟩
  have hNearB : ∀ᶠ B : Forms[S] in 𝓝 A₀, ∀ μ x, vectorBlockSpacing S x * ‖B μ x‖ < s / 2 := by
    refine eventually_all.2 fun μ => eventually_all.2 fun x => ?_
    exact (((analyticAt_coord μ x A₀).continuousAt.norm).const_mul (vectorBlockSpacing S x)).eventually_lt
      continuousAt_const (hA₀s μ x)
  have hNearRatio : ∀ᶠ B : Forms[S] in 𝓝 A₀, ∀ μ x, ‖(axialChartRatio S U (W B) u μ x : Mat) - 1‖ < r := by
    refine eventually_all.2 fun μ => eventually_all.2 fun x => ?_
    have hc := (axialChartRatio_analyticAt S U u W A₀ hUD hWD hWA μ x).continuousAt
    exact (hc.sub continuousAt_const).norm.eventually_lt continuousAt_const (hRatio₀ μ x)
  filter_upwards [hNearB, hNearRatio] with B hB hRatio
  intro hRealB
  have hPairB := hPair B (fun μ x => (hB μ x).le)
  have hVTB := (hAV B hRealB hPairB).2
  have hWB (μ : Fin 4) (x : Fine[S]) : W B μ x ∈ G.carrier := by
    have hVB : V B μ x ∈ G.carrier :=
      G.carrier.mul_mem (exp_mem_of_lie G (G.smul_mem_lie (hRealB μ x) (a0 S))) (hU μ x)
    exact G.carrier.mul_mem (G.carrier.mul_mem (hu x) hVB) (G.carrier.inv_mem (hu (x + unit _ μ)))
  obtain ⟨hY, hMove, hUnique, hData⟩ := axialChartCoordinate_decomposition_at S G U hU u hu hUT hRM₁
    hGroupChart (W B) hWB (hVTB.gauge u hu) (fun μ x => (hRatio μ x).le)
  have hvB := (retained_axial_representative.{0} G S .mean).representative U (W B)
    hUT (hVTB.gauge u hu)
  exact ⟨fun μ x => (hY μ x).1, hMove, hUnique, hData, hvB⟩

/-- The fine-coordinate chart for a globally regular field. -/
theorem retained_constraintChart_nearby_moves (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (S : SeqDom), hS S = h →
      2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (U : Cfg[S]) (α : ℝ), 0 ≤ α → (S.L : ℝ)^2 * α ≤ ε → IsGField G U →
      (∀ j ≤ S.k, ∀ μ ν x, μ ≠ ν → PlaqIn (S.ef ⁻¹' S.Ω j) μ ν x →
        hs ((plaq U μ ν x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k j)^2) →
      ∀ (A₀ : Forms[S]), (∀ μ x, vectorBlockSpacing S x * ‖A₀ μ x‖ < ε) →
      (∀ μ x, A₀ μ x ∈ G.lie) →
      let u := principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • A₀))
      let W (B : Forms[S]) := (AverageHolo.moveC U (aC S • B)).gauge u
      let v (B : Forms[S]) := axialRepresentative S .mean U (W B)
      let Y (B : Forms[S]) := axialChartCoordinate S U (W B) u
      (∀ x, u x ∈ G.carrier) ∧ v A₀ = (fun _ => 1) ∧ Y A₀ = A₀ ∧
      (∀ x, AnalyticAt ℂ (fun B => (v B x : Mat)) A₀) ∧
      (∀ μ x, AnalyticAt ℂ (fun B => Y B μ x) A₀) ∧
      ∀ᶠ B in 𝓝 A₀, (∀ μ x, B μ x ∈ G.lie) →
        (∀ μ x, Y B μ x ∈ G.lie) ∧
        (W B).gauge (v B) = (AverageHolo.moveC U (aC S • Y B)).gauge u ∧
        (∃! g : Fine[S] → GLN, IsAxialRepresentative G S .mean U (W B) g) ∧
        layerData S ((W B).gauge (v B)) = layerData S (W B) := by
  obtain ⟨ε, hε, hMoves⟩ := retained_constraintChart_nearby_moves_of_block_charts G hGc h hh
  refine ⟨ε, hε, ?_⟩
  intro S hS' hRM U α hα hSmall hU hP A₀ hA hReal
  have hRMreal : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hRM
  obtain ⟨hu, hv, hY, hva, hYa, hNear⟩ := hMoves S hS' hRM U α hα hSmall hU
    (fun p hp => determiningBlock_chart_plaquettes S p hp hRMreal U hα hP) A₀ hA hReal
  refine ⟨hu, hv, hY, hva, hYa, hNear.mono ?_⟩
  intro B hB hLie
  obtain ⟨hLieY, hMove, hUnique, hData, _⟩ := hB hLie
  exact ⟨hLieY, hMove, hUnique, hData⟩

/-- The real chart gives the normalisation and inverse coordinate on a
neighbourhood of the physical represented field in the gauge fields. -/
theorem retained_constraintChart_nearby_fields_of_block_charts (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (S : SeqDom), hS S = h →
      2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (U : Cfg[S]) (α : ℝ), 0 ≤ α → (S.L : ℝ)^2 * α ≤ ε → IsGField G U →
      (∀ p : BPt S, 1 ≤ p.val.1 → DeterminingBlockPlaquetteChart S p U α) →
      ∀ (A₀ : Forms[S]), (∀ μ x, vectorBlockSpacing S x * ‖A₀ μ x‖ < ε) →
      (∀ μ x, A₀ μ x ∈ G.lie) →
      let u := principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • A₀))
      let W₀ := constraintChartMove S U A₀
      let v (W : Cfg[S]) := axialRepresentative S .mean U W
      let Y (W : Cfg[S]) := axialChartCoordinate S U W u
      v W₀ = (fun _ => 1) ∧ Y W₀ = A₀ ∧
      ∀ s ∈ 𝓝 A₀, ∀ᶠ W in 𝓝[{W : Cfg[S] | IsGField G W}] W₀,
        Y W ∈ s ∧ (∀ μ x, Y W μ x ∈ G.lie) ∧
        W.gauge (v W) = (AverageHolo.moveC U (aC S • Y W)).gauge u ∧
        (∃! g : Fine[S] → GLN, IsAxialRepresentative G S .mean U W g) ∧
        layerData S (W.gauge (v W)) = layerData S W ∧
        IsAxialRepresentative G S .mean U W (v W) := by
  obtain ⟨e, he, hMoves⟩ := retained_constraintChart_nearby_moves_of_block_charts G hGc h hh
  obtain ⟨q, hq, hCover⟩ := retained_fine_exponential_neighbourhood G hGc
  refine ⟨min e q, lt_min he hq, ?_⟩
  intro S hS' hRM U α hα hαε hU hP A₀ hA hReal u W₀ v Y
  let expChart (B : Forms[S]) := (AverageHolo.moveC U (aC S • B)).gauge u
  have hW₀ : expChart A₀ = W₀ := rfl
  obtain ⟨hu, hv₀, hY₀, _, hY, hNear⟩ := hMoves S hS' hRM U α hα
    (hαε.trans (min_le_left _ _)) hU hP A₀ (fun μ x => (hA μ x).trans_le (min_le_left _ _)) hReal
  have hFine (μ : Fin 4) (x : Fine[S]) : ‖aC S • A₀ μ x‖ < q :=
    (fine_norm_le_block_norm S (A₀ μ x) x).trans_lt ((hA μ x).trans_le (min_le_right _ _))
  refine ⟨hv₀, hY₀, ?_⟩
  intro s hs
  have hYCont : ContinuousAt (fun B => Y (expChart B)) A₀ :=
    continuousAt_pi.2 fun μ => continuousAt_pi.2 fun x => (hY μ x).continuousAt
  have hYPt : Y (expChart A₀) = A₀ := hY₀
  have hsY : ∀ᶠ B in 𝓝 A₀, Y (expChart B) ∈ s :=
    hYCont.tendsto.eventually (by rwa [hYPt])
  let D := {B : Forms[S] | Y (expChart B) ∈ s ∧ ((∀ μ x, B μ x ∈ G.lie) →
    (∀ μ x, Y (expChart B) μ x ∈ G.lie) ∧
    (expChart B).gauge (v (expChart B)) = (AverageHolo.moveC U (aC S • Y (expChart B))).gauge u ∧
    (∃! g : Fine[S] → GLN, IsAxialRepresentative G S .mean U (expChart B) g) ∧
    layerData S ((expChart B).gauge (v (expChart B))) = layerData S (expChart B) ∧
    IsAxialRepresentative G S .mean U (expChart B) (v (expChart B)))}
  have hD : D ∈ 𝓝 A₀ := hsY.and hNear
  have hCoverD := hCover S U hU u hu A₀ hFine D hD
  change ∀ᶠ W in 𝓝[{W : Cfg[S] | IsGField G W}] (expChart A₀), _ at hCoverD
  rw [hW₀] at hCoverD
  filter_upwards [hCoverD] with W hW
  obtain ⟨B, hB, hLie, rfl⟩ := hW
  exact ⟨hB.1, hB.2 hLie⟩

/-- The nearby inverse chart for a globally regular field. -/
theorem retained_constraintChart_nearby_fields (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (S : SeqDom), hS S = h →
      2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (U : Cfg[S]) (α : ℝ), 0 ≤ α → (S.L : ℝ)^2 * α ≤ ε → IsGField G U →
      (∀ j ≤ S.k, ∀ μ ν x, μ ≠ ν → PlaqIn (S.ef ⁻¹' S.Ω j) μ ν x →
        hs ((plaq U μ ν x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k j)^2) →
      ∀ (A₀ : Forms[S]), (∀ μ x, vectorBlockSpacing S x * ‖A₀ μ x‖ < ε) →
      (∀ μ x, A₀ μ x ∈ G.lie) →
      let u := principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • A₀))
      let W₀ := constraintChartMove S U A₀
      let v (W : Cfg[S]) := axialRepresentative S .mean U W
      let Y (W : Cfg[S]) := axialChartCoordinate S U W u
      v W₀ = (fun _ => 1) ∧ Y W₀ = A₀ ∧
      ∀ s ∈ 𝓝 A₀, ∀ᶠ W in 𝓝[{W : Cfg[S] | IsGField G W}] W₀,
        Y W ∈ s ∧ (∀ μ x, Y W μ x ∈ G.lie) ∧
        W.gauge (v W) = (AverageHolo.moveC U (aC S • Y W)).gauge u ∧
        (∃! g : Fine[S] → GLN, IsAxialRepresentative G S .mean U W g) ∧
        layerData S (W.gauge (v W)) = layerData S W := by
  obtain ⟨ε, hε, hFields⟩ := retained_constraintChart_nearby_fields_of_block_charts G hGc h hh
  refine ⟨ε, hε, ?_⟩
  intro S hS' hRM U α hα hSmall hU hP A₀ hA hReal
  have hRMreal : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hRM
  obtain ⟨hv, hY, hNear⟩ := hFields S hS' hRM U α hα hSmall hU
    (fun p hp => determiningBlock_chart_plaquettes S p hp hRMreal U hα hP) A₀ hA hReal
  refine ⟨hv, hY, fun s hs => (hNear s hs).mono ?_⟩
  intro V hV
  obtain ⟨hIn, hLie, hMove, hUnique, hData, _⟩ := hV
  exact ⟨hIn, hLie, hMove, hUnique, hData⟩

/-- The inverse at the reference field is based at zero, and is analytic
in the fine exponential coordinates there. -/
theorem retained_constraintChart_inverse_at_zero (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (S : SeqDom), hS S = h →
      2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (U : Cfg[S]) (α : ℝ), 0 ≤ α → (S.L : ℝ)^2 * α ≤ ε → IsGField G U →
      (∀ j ≤ S.k, ∀ μ ν x, μ ≠ ν → PlaqIn (S.ef ⁻¹' S.Ω j) μ ν x →
        hs ((plaq U μ ν x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k j)^2) →
      axialChartCoordinate S U U (fun _ => 1) = 0 ∧
      AnalyticAt ℂ (fun A => axialChartCoordinate S U (AverageHolo.moveC U (aC S • A)) (fun _ => 1)) 0 := by
  obtain ⟨ε, hε, hMoves⟩ := retained_constraintChart_nearby_moves G hGc h hh
  refine ⟨ε, hε, ?_⟩
  intro S hS' hRM U α hα hSmall hU hP
  have hZero (μ : Fin 4) (x : Fine[S]) : vectorBlockSpacing S x * ‖(0 : Forms[S]) μ x‖ < ε := by
    simpa only [Pi.zero_apply, norm_zero, mul_zero] using hε
  obtain ⟨_, _, hY₀, _, hYA, _⟩ := hMoves S hS' hRM U α hα hSmall hU hP 0 hZero
    (fun _ _ => G.zero_mem_lie)
  have hId : principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • (0 : Forms[S]))) = fun _ => 1 := by
    rw [smul_zero, RelativeAverage.moveC_zero, principalAdmissibleTransformation_self]
  have hGaugeOne (V : Cfg[S]) : V.gauge (fun _ => 1) = V := by
    funext μ x
    simp only [Config.gauge, one_mul, _root_.inv_one, mul_one]
  refine ⟨?_, analyticAt_pi_iff.2 fun μ => analyticAt_pi_iff.2 fun x => ?_⟩
  · change axialChartCoordinate S U
      ((AverageHolo.moveC U (aC S • (0 : Forms[S]))).gauge
        (principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • (0 : Forms[S])))))
      (principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • (0 : Forms[S])))) = 0 at hY₀
    rwa [hId, hGaugeOne, smul_zero, RelativeAverage.moveC_zero] at hY₀
  · have h := hYA μ x
    change AnalyticAt ℂ (fun B : Forms[S] => axialChartCoordinate S U
      ((AverageHolo.moveC U (aC S • B)).gauge
        (principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • (0 : Forms[S])))))
      (principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • (0 : Forms[S])))) μ x) 0 at h
    simpa only [hId, hGaugeOne] using h

end

end CoreLean.RetainedVariational
