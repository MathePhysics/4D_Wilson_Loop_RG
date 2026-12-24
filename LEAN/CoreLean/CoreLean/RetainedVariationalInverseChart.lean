module

public import CoreLean.RetainedVariationalConstraintChart
public import CoreLean.RetainedLandauBoxAxial
public import CoreLean.Logarithm

@[expose] public section

/-! The inverse coordinate after normalising the determining-site gauge. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages PairConcrete RetainedGauge RetainedAxialRepresentative
  LatticeKappa RelativeAverage
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)

/-- Read the bond ratio after fixing the exterior representative and undoing
the base-point gauge. -/
def axialChartRatio (S : SeqDom) (U W : Cfg[S]) (u : Fine[S] → GLN)
    (μ : Fin 4) (x : Fine[S]) : GLN :=
  ((W.gauge (axialRepresentative S .mean U W)).gauge (fun z => (u z)⁻¹)) μ x * (U μ x)⁻¹

/-- The physical Lie generator read from a fine-bond quotient. -/
def fineLogCoordinate (S : SeqDom) (Z : GLN) : Mat :=
  (Complex.I * aC S)⁻¹ • LogM (Z : Mat)

/-- Rescaling the real logarithm recovers the bond quotient at the fine spacing. -/
theorem fineLogCoordinate_of_real_log (S : SeqDom) {G : GaugeGroup N} (Z : GLN) {X : Mat}
    (hX : X ∈ G.lie) (hExp : NormedSpace.exp (Complex.I • X) = (Z : Mat))
    (hNorm : ‖X‖ < Real.log 2) (hLog : LogM (Z : Mat) = Complex.I • X) :
    fineLogCoordinate S Z ∈ G.lie ∧ ‖(aC S) • fineLogCoordinate S Z‖ < Real.log 2 ∧
      expU (Complex.I • ((aC S) • fineLogCoordinate S Z)) = Z := by
  have ha : aC S ≠ 0 := aC_ne S
  have hScalar : (Complex.I * aC S)⁻¹ * Complex.I = (1 : ℂ) / aC S :=
    (eq_div_iff ha).2 (by rw [mul_assoc, inv_mul_cancel₀ (mul_ne_zero Complex.I_ne_zero ha)])
  have hA : fineLogCoordinate S Z = (aC S)⁻¹ • X := by
    rw [fineLogCoordinate, hLog, smul_smul, hScalar, one_div]
  have hScale : (aC S) • fineLogCoordinate S Z = X := by
    rw [hA, smul_smul, mul_inv_cancel₀ ha, one_smul]
  refine ⟨?_, by rwa [hScale], ?_⟩
  · rw [hA, show (aC S)⁻¹ = ((a0 S)⁻¹ : ℝ) from (Complex.ofReal_inv _).symm]
    exact G.smul_mem_lie hX _
  · rw [hScale]
    exact Units.ext (by rw [expU_val, hExp])

/-- The fine logarithm inverts the exponential on the small chart. -/
theorem fineLogCoordinate_exp (S : SeqDom) (A : Mat) (hA : ‖(aC S) • A‖ < Real.log 2) :
    fineLogCoordinate S (expU (Complex.I • ((aC S) • A))) = A := by
  have hNorm : ‖Complex.I • (aC S • A)‖ < Real.log 2 := by
    rw [norm_smul, Complex.norm_I, one_mul]
    exact hA
  rw [fineLogCoordinate, expU_val, LogM_exp hNorm, smul_smul Complex.I (aC S), smul_smul,
    inv_mul_cancel₀ (mul_ne_zero Complex.I_ne_zero (aC_ne S)), one_smul]

/-- The fine exponential coordinate of the normalised field. -/
def axialChartCoordinate (S : SeqDom) (U W : Cfg[S]) (u : Fine[S] → GLN) : Forms[S] :=
  fun μ x => fineLogCoordinate S (axialChartRatio S U W u μ x)

/-- Recover the normalised field at a specified real logarithm radius. -/
theorem axialChartCoordinate_decomposition_at (S : SeqDom) (G : GaugeGroup N)
    (U : Cfg[S]) (hU : IsGField G U)
    (u : Fine[S] → GLN) (hu : ∀ x, u x ∈ G.carrier)
    (hUTransport : AxialTransportData G S .mean U) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    {r : ℝ} (hChart : ∀ Z ∈ G.carrier, ‖(Z : Mat) - 1‖ ≤ r →
      ∃ X ∈ G.lie, NormedSpace.exp (Complex.I • X) = (Z : Mat) ∧
        ‖X‖ < Real.log 2 ∧ LogM (Z : Mat) = Complex.I • X)
    (W : Cfg[S]) (hW : IsGField G W) (hWTransport : AxialTransportData G S .mean W)
    (hSmall : ∀ μ x, ‖(axialChartRatio S U W u μ x : Mat) - 1‖ ≤ r) :
      let v := axialRepresentative S .mean U W
      let A := axialChartCoordinate S U W u
      (∀ μ x, A μ x ∈ G.lie ∧ ‖(aC S) • A μ x‖ < Real.log 2) ∧
        W.gauge v = (AverageHolo.moveC U (aC S • A)).gauge u ∧
        (∃! g : Fine[S] → GLN, IsAxialRepresentative G S .mean U W g) ∧
        layerData S (W.gauge v) = layerData S W := by
  intro v A
  have hv := (retained_axial_representative.{0} G S .mean).representative U W hUTransport hWTransport
  let Y := (W.gauge v).gauge (fun z => (u z)⁻¹)
  have hY (μ : Fin 4) (x : Fine[S]) : Y μ x ∈ G.carrier := by
    have hWv : (W.gauge v) μ x ∈ G.carrier :=
      G.carrier.mul_mem (G.carrier.mul_mem (hv.1 x) (hW μ x))
        (G.carrier.inv_mem (hv.1 (x + unit _ μ)))
    exact G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.inv_mem (hu x)) hWv)
      (G.carrier.inv_mem (G.carrier.inv_mem (hu (x + unit _ μ))))
  have hChartAt (μ : Fin 4) (x : Fine[S]) :
      ∃ X ∈ G.lie, NormedSpace.exp (Complex.I • X) = (axialChartRatio S U W u μ x : Mat) ∧
        ‖X‖ < Real.log 2 ∧ LogM (axialChartRatio S U W u μ x : Mat) = Complex.I • X :=
    hChart _ (G.carrier.mul_mem (hY μ x) (G.carrier.inv_mem (hU μ x))) (hSmall μ x)
  have hCoord (μ : Fin 4) (x : Fine[S]) :
      A μ x ∈ G.lie ∧ ‖(aC S) • A μ x‖ < Real.log 2 ∧
        expU (Complex.I • ((aC S) • A μ x)) = axialChartRatio S U W u μ x := by
    obtain ⟨X, hX, hExp, hNorm, hLog⟩ := hChartAt μ x
    exact fineLogCoordinate_of_real_log S _ hX hExp hNorm hLog
  have hMove : AverageHolo.moveC U (aC S • A) = Y := by
    funext μ x
    change expU (Complex.I • ((aC S) • A μ x)) * U μ x = Y μ x
    rw [(hCoord μ x).2.2]
    change (Y μ x * (U μ x)⁻¹) * U μ x = Y μ x
    rw [mul_assoc, inv_mul_cancel, mul_one]
  refine ⟨fun μ x => ⟨(hCoord μ x).1, (hCoord μ x).2.1⟩, ?_,
    retained_axial_representative_unique S .mean U W hUTransport hWTransport, ?_⟩
  · rw [hMove]
    have hUndo : Y.gauge u = W.gauge v := by
      simpa only [Y, _root_.inv_inv] using gauge_gauge_inv (W.gauge v) (fun z => (u z)⁻¹)
    exact hUndo.symm
  · exact layerData_gauge_fixing_determining S W v hv.2.1 hRM

/-- In the logarithm chart, the normalised field is recovered by the fine
move. The determining-site gauge is unique and the layer data are preserved. -/
theorem axialChartCoordinate_decomposition (S : SeqDom) (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (U : Cfg[S]) (hU : IsGField G U)
    (u : Fine[S] → GLN) (hu : ∀ x, u x ∈ G.carrier)
    (hUTransport : AxialTransportData G S .mean U) (hRM : S.L ≤ S.R * S.L ^ S.mM) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ (W : Cfg[S]), IsGField G W →
      AxialTransportData G S .mean W →
      (∀ μ x, ‖(axialChartRatio S U W u μ x : Mat) - 1‖ ≤ r) →
      let v := axialRepresentative S .mean U W
      let A := axialChartCoordinate S U W u
      (∀ μ x, A μ x ∈ G.lie ∧ ‖(aC S) • A μ x‖ < Real.log 2) ∧
        W.gauge v = (AverageHolo.moveC U (aC S • A)).gauge u ∧
        (∃! g : Fine[S] → GLN, IsAxialRepresentative G S .mean U W g) ∧
        layerData S (W.gauge v) = layerData S W := by
  obtain ⟨_, ⟨r, hr, hr₁, hChart⟩, _, _⟩ := Logarithm.logarithm G hGc
  exact ⟨r, hr, hr₁, axialChartCoordinate_decomposition_at S G U hU u hu hUTransport hRM hChart⟩

/-- The normalised bond ratio depends holomorphically on the field in the
axial chart. -/
theorem axialChartRatio_analyticAt (S : SeqDom) (U : Cfg[S]) (u : Fine[S] → GLN)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (W : E → Cfg[S]) (p₀ : E)
    (hU : AxialRepresentativeAnalyticDomain S .mean U)
    (hW : AxialRepresentativeAnalyticDomain S .mean (W p₀))
    (hAnalytic : ∀ μ x, AnalyticAt ℂ (fun p => (W p μ x : Mat)) p₀)
    (μ : Fin 4) (x : Fine[S]) :
    AnalyticAt ℂ (fun p => (axialChartRatio S U (W p) u μ x : Mat)) p₀ := by
  let v (p : E) := axialRepresentative S .mean U (W p)
  let z := x + unit _ μ
  have hv (y : Fine[S]) : AnalyticAt ℂ (fun p => (v p y : Mat)) p₀ :=
    retained_axial_representative_holomorphic S .mean (fun _ => U) W p₀
      (fun _ _ => analyticAt_const) hAnalytic hU hW y
  have hV : AnalyticAt ℂ (fun p => ((W p).gauge (v p) μ x : Mat)) p₀ := by
    simp only [Config.gauge, Units.val_mul]
    exact ((hv x).fun_mul (hAnalytic μ x)).fun_mul (inv_analyticAt (hv z))
  simp only [axialChartRatio, Units.val_mul]
  have hg : AnalyticAt ℂ (fun p => ((((W p).gauge (v p)).gauge (fun y => (u y)⁻¹)) μ x : Mat)) p₀ := by
    simp only [Config.gauge, Units.val_mul]
    exact (analyticAt_const.fun_mul hV).fun_mul analyticAt_const
  exact hg.fun_mul analyticAt_const

/-- The explicit inverse coordinate is holomorphic in the physical field on
the axial and fine logarithm charts. -/
theorem axialChartCoordinate_analyticAt (S : SeqDom) (U : Cfg[S]) (u : Fine[S] → GLN)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (W : E → Cfg[S]) (p₀ : E)
    (hU : AxialRepresentativeAnalyticDomain S .mean U)
    (hW : AxialRepresentativeAnalyticDomain S .mean (W p₀))
    (hAnalytic : ∀ μ x, AnalyticAt ℂ (fun p => (W p μ x : Mat)) p₀)
    (μ : Fin 4) (x : Fine[S]) (hRatio : ‖(axialChartRatio S U (W p₀) u μ x : Mat) - 1‖ < 1) :
    AnalyticAt ℂ (fun p => axialChartCoordinate S U (W p) u μ x) p₀ := by
  have hZ := axialChartRatio_analyticAt S U u W p₀ hU hW hAnalytic μ x
  have hL : AnalyticAt ℂ (LogM (N := N)) (axialChartRatio S U (W p₀) u μ x : Mat) :=
    analyticOnNhd_LogM _ hRatio
  have hLog : AnalyticAt ℂ (fun p => LogM (axialChartRatio S U (W p) u μ x : Mat)) p₀ :=
    hL.comp_of_eq hZ rfl
  exact hLog.fun_const_smul (c := (Complex.I * aC S)⁻¹)

/-- The explicit coordinate is the unique fine generator in the small
exponential chart for the normalised field. -/
theorem axialChartCoordinate_eq_of_move (S : SeqDom) (U W : Cfg[S]) (u : Fine[S] → GLN)
    (A : Forms[S]) (hA : ∀ μ x, ‖(aC S) • A μ x‖ < Real.log 2)
    (hRep : W.gauge (axialRepresentative S .mean U W) =
      (AverageHolo.moveC U (aC S • A)).gauge u) : axialChartCoordinate S U W u = A := by
  have hY : (W.gauge (axialRepresentative S .mean U W)).gauge (fun x => (u x)⁻¹) =
      AverageHolo.moveC U (aC S • A) := by
    rw [hRep, gauge_gauge_inv]
  funext μ x
  have hRatio : axialChartRatio S U W u μ x = expU (Complex.I • (aC S • A μ x)) := by
    unfold axialChartRatio
    rw [hY]
    change (expU (Complex.I • (aC S • A μ x)) * U μ x) * (U μ x)⁻¹ = _
    rw [mul_assoc, mul_inv_cancel, mul_one]
  change fineLogCoordinate S (axialChartRatio S U W u μ x) = A μ x
  rw [hRatio, fineLogCoordinate_exp S _ (hA μ x)]

/-- At a point of the representative chart the axial correction is the
identity and the inverse coordinate is the original generator. -/
theorem axialChartCoordinate_base (S : SeqDom) (G : GaugeGroup N) (U : Cfg[S]) (A : Forms[S])
    (hUTransport : AxialTransportData G S .mean U)
    (hTransport : AxialTransportData G S .mean (constraintChartMove S U A))
    (hAxial : InAxialGauge S .mean U (constraintChartMove S U A))
    (hA : ∀ μ x, ‖(aC S) • A μ x‖ < Real.log 2) :
    let V := constraintChartMove S U A
    let u := principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • A))
    axialRepresentative S .mean U V = (fun _ => 1) ∧ axialChartCoordinate S U V u = A := by
  intro V u
  have hIdGauge : V.gauge (fun _ => (1 : GLN)) = V := by
    funext μ x
    simp only [Config.gauge, one_mul, _root_.inv_one, mul_one]
  have hId : IsAxialRepresentative G S .mean U V (fun _ => 1) := by
    refine ⟨fun _ => G.carrier.one_mem, fun _ => rfl, ?_⟩
    rwa [hIdGauge]
  have hv := (retained_axial_representative.{0} G S .mean).representative U V hUTransport hTransport
  obtain ⟨v, _, hUnique⟩ := retained_axial_representative_unique S .mean U V hUTransport hTransport
  have hv₀ : axialRepresentative S .mean U V = fun _ => 1 :=
    (hUnique _ hv).trans (hUnique _ hId).symm
  refine ⟨hv₀, axialChartCoordinate_eq_of_move S U V u A hA ?_⟩
  calc V.gauge (axialRepresentative S .mean U V) = V := by rw [hv₀, hIdGauge]
    _ = (AverageHolo.moveC U (aC S • A)).gauge u := rfl

end

end CoreLean.RetainedVariational
