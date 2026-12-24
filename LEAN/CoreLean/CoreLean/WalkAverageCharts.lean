module

public import CoreLean.SFCovarianceLoc1
public import CoreLean.RetainedMeanTransportCovariance
public import CoreLean.SFAnalytic
public import CoreLean.SFAnalyticGp
public import CoreLean.RelativeAverageAnalytic
public import CoreLean.RelativeAverageLocal

@[expose] public section

/-! # The covariance of the block averages between two configurations in the charts

BALABAN_CORE.tex, the paragraph before `eq:background-covariance`: the averages are covariant under the complex gauge
transformations which map a configuration of the domain of these functions to one of their domain. For the block
averages `Q'_j` the domain is the chart of the mean transports at the centres of the block averages below a point
(`QChart`, `GoodAt` at every level); the covariance of one transport between two configurations in the chart is
`trans_gauge_on_chart`, and no bound on the gauge transformation enters (`Qpcomp_gauge_chart`, `Qpseq_gauge_chart`).
The bond cones of `QGood1` contain the site cones (`QChart_of_QGood1`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFCov

open MultiscaleAverages AverageHolo RelativeAverage LatticePaths RegularAverages BlockPaths AxialReference

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- `GoodAt` gives the chart of the mean transports. -/
lemma chart_of_goodAt {n : ℕ} [NeZero n] {V : Config N n} {y : Site n} {h : ℕ} (hg : GoodAt V y h) :
    MeanTransportChartAt V y h :=
  fun x i => ⟨hg.1 x i, (hg.expsG_le x i).trans (by norm_num)⟩

/-- **The covariance of a block average between two configurations in the chart.** -/
lemma blockAvg_gauge_chart {n : ℕ} [NeZero n] (V : Config N n) (w : Site n → GLN) (lam : Site n → Mat)
    (y : Site n) (h : ℕ) (hV : MeanTransportChartAt V y h) (hV' : MeanTransportChartAt (V.gauge w) y h) :
    blockAvg (V.gauge w) (fun z => Ad (w z) (lam z)) y h = Ad (w y) (blockAvg V lam y h) := by
  simp only [blockAvg, trans_gauge_on_chart V w y h hV hV' _, Ad_mul, Ad_inv_Ad, Ad_smul, Ad_sum]

/-- **The chart condition on the cone of points below `y`** (`y` at the level `j`): `GoodAt` of `M^l(U)` at the centres
of the block averages below `y`. -/
def QChart (h m k : ℕ) (U : Config N (nn h m k 0)) : (j : ℕ) → Site (nn h m k j) → Prop
  | 0, _ => True
  | j + 1, y => GoodAt (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U j) (up h m k j y) h ∧
      ∀ x : Pts h, QChart h m k U j (ofs (up h m k j y) (offP h x))

/-- **The covariance of `Q'_j` at a point between two configurations in the chart**:
`Q'_j(U^u)Ad_uλ(y) = Ad_{u(L^jy)}Q'_j(U)λ(y)` when the cone conditions hold at `U` and at `U^u`. -/
theorem Qpcomp_gauge_chart (h m k : ℕ) (U : Config N (nn h m k 0)) (u : Site (nn h m k 0) → GLN)
    (lam : Form0 N (nn h m k 0)) :
    ∀ j, j ≤ k → ∀ y, QChart h m k U j y → QChart h m k (U.gauge u) j y →
      SequenceOperators.Qpcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) j
          (fun z => Ad (u z) (lam z)) y =
        Ad (u (ups h m k j y))
          (SequenceOperators.Qpcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) U j lam y) := by
  intro j
  induction j with
  | zero => intro _ y _ _; rfl
  | succ j ih =>
      intro hj y hg hg'
      obtain ⟨hY, hrest⟩ := hg
      obtain ⟨hY', hrest'⟩ := hg'
      rw [Mpow_gauge h m k U u j (by omega)] at hY'
      rw [SequenceOperators.Qpcomp_succ, SequenceOperators.Qpcomp_succ, LinearMap.comp_apply, LinearMap.comp_apply,
        SequenceOperators.QpStep_apply, SequenceOperators.QpStep_apply, Mpow_gauge h m k U u j (by omega)]
      have hloc : blockAvg ((Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U j).gauge (u ∘ ups h m k j))
          (SequenceOperators.Qpcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) j
            (fun z => Ad (u z) (lam z))) (up h m k j y) h =
          blockAvg ((Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U j).gauge (u ∘ ups h m k j))
            (fun z => Ad ((u ∘ ups h m k j) z)
              (SequenceOperators.Qpcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) U j lam z))
            (up h m k j y) h := by
        unfold blockAvg
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [ih (by omega) _ (hrest x) (hrest' x)]
        rfl
      rw [hloc]
      exact blockAvg_gauge_chart _ (u ∘ ups h m k j) _ (up h m k j y) h (chart_of_goodAt hY) (chart_of_goodAt hY')

variable (S : Lattices.SeqDom)

/-- **The covariance of `Q'` at a point of `𝐁` between two configurations in the chart.** -/
theorem Qpseq_gauge_chart (U : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (lam : Form0 N (SequenceAverages.N0 S)) (y : SequenceIndex.BPt S)
    (hY : QChart (SequenceAverages.hS S) S.mT S.k U y.1.1 (SequenceAverages.crd S y.1.1 y.1.2))
    (hY' : QChart (SequenceAverages.hS S) S.mT S.k (U.gauge u) y.1.1 (SequenceAverages.crd S y.1.1 y.1.2)) :
    SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) (fun z => Ad (u z) (lam z)) y =
      Ad (uB S u y) (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U lam y) := by
  rw [SequenceOperators.Qpseq_apply, SequenceOperators.Qpseq_apply,
    Qpcomp_gauge_chart (SequenceAverages.hS S) S.mT S.k U u lam y.1.1 y.2.1 _ hY hY']
  rfl

/-- The bond `(z, z + e_κ)` from a site `z` of the block of `y` is a bond of the box of the bond `(y, κ)`. -/
lemma boxBond_self {n : ℕ} [NeZero n] (y : Site n) (h : ℕ) (hn : 4 * h + 2 ≤ n) (κ : Fin 4) (x : Pts h) :
    BoxBond y h κ κ (ofs y (offP h x)) := by
  have hb := offP_inM h x
  refine ⟨Or.inl (bm_ofs hn hb), ?_⟩
  rw [show ofs y (offP h x) + unit n κ = ofs y (offP h x + Pi.single κ 1) by rw [ofs_add_single, one_smul]]
  by_cases hk : offP h x κ < h
  · left
    refine bm_ofs hn fun σ => ?_
    have := hb σ
    by_cases hσ : σ = κ
    · subst hσ
      simp only [Pi.add_apply, Pi.single_eq_same]
      constructor <;> omega
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hσ, add_zero]
      exact this
  · right
    refine bp_ofs hn fun σ => ⟨fun hσ => ?_, fun hσ => ?_⟩
    · have := hb σ
      simp only [Pi.add_apply, Pi.single_eq_of_ne hσ, add_zero]
      exact this
    · subst hσ
      have := hb σ
      simp only [Pi.add_apply, Pi.single_eq_same]
      constructor <;> omega

/-- **The bond cones contain the site cones**: `QGood1` at a bond `(κ, y)` gives `QChart` at `y`. -/
theorem QChart_of_QGood1 (h m k : ℕ) (hn : ∀ l, 4 * h + 2 ≤ nn h m k l) (U : Config N (nn h m k 0)) :
    ∀ j κ y, QGood1 h m k U j κ y → QChart h m k U j y := by
  intro j
  induction j with
  | zero => intros; trivial
  | succ j ih =>
      intro κ y hg
      obtain ⟨h₀, -, -, hrec⟩ := hg
      exact ⟨h₀, fun x => ih κ _ (hrec κ _ (boxBond_self _ h (hn j) κ x))⟩

section Analytic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A block average depends on the configuration through its transports only. -/
lemma blockAvg_congr {n : ℕ} [NeZero n] {V V' : Config N n} {y : Site n} {h : ℕ} (lam : Site n → Mat)
    (hT : ∀ x, trans V y h x = trans V' y h x) : blockAvg V lam y h = blockAvg V' lam y h := by
  simp only [blockAvg, hT]

/-- **`Q'_j(U(p))λ(p)` at `y` is analytic along the cone condition `QGood1` at `U(p₀)`**, for analytic `U` and `λ`: each
block average reads the level on its box only (`trans_local`, `boxCfg`), where the level is analytic
(`Mpow_analyticAt_active`) and its transports are (`trans_analyticAt`, `GoodAt`). -/
theorem Qpcomp_analyticAt_cone (h m k : ℕ) (U : E → Config N (nn h m k 0)) {p₀ : E}
    (hU : ∀ μ z, AnalyticAt ℂ (fun p => ((U p μ z : GLN) : Mat)) p₀)
    (hn : ∀ l, l < k → 4 * h + 4 ≤ nn h m k l)
    (lam : E → Form0 N (nn h m k 0)) (hlam : ∀ z, AnalyticAt ℂ (fun p => lam p z) p₀) :
    ∀ j ≤ k, ∀ κ y, QGood1 h m k (U p₀) j κ y →
      AnalyticAt ℂ (fun p => SequenceOperators.Qpcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) (U p) j
        (lam p) y) p₀
  | 0, _ => fun _ y _ => hlam y
  | j + 1, hj => fun κ y hy => by
      obtain ⟨hg, -, -, hrec⟩ := hy
      have h42 : 4 * h + 2 ≤ nn h m k j := le_trans (by omega) (hn j (Nat.lt_of_succ_le hj))
      set V : E → Config N (nn h m k j) := fun p => Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) (U p) j
      set y' := up h m k j y
      have e : ∀ p, SequenceOperators.Qpcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) (U p) (j + 1)
          (lam p) y = blockAvg (SFAnalytic.boxCfg h (V p) y' κ)
            (SequenceOperators.Qpcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) (U p) j (lam p)) y' h :=
        fun p => by
          rw [SequenceOperators.Qpcomp_succ, LinearMap.comp_apply, SequenceOperators.QpStep_apply]
          exact blockAvg_congr _ fun x => trans_local h42 (V := V p) (V' := SFAnalytic.boxCfg h (V p) y' κ)
            (fun μ z hz hz' => SFAnalytic.boxCfg_eq h (V p) y' κ μ z (Or.inl hz) (Or.inl hz')) x
      simp only [e]
      have hVb := SFAnalytic.boxCfg_analyticAt h V y' κ fun ν z hb =>
        SFAnalytic.Mpow_analyticAt_active U hU hn j (by omega) ν z (hrec ν z hb)
      have hgb : GoodAt (SFAnalytic.boxCfg h (V p₀) y' κ) y' h :=
        (goodAt_local h42 fun ν z hz hz' => SFAnalytic.boxCfg_eq h (V p₀) y' κ ν z (Or.inl hz) (Or.inl hz')).1 hg
      unfold blockAvg
      refine AnalyticAt.fun_const_smul (Finset.analyticAt_fun_sum _ fun x _ => ?_)
      refine SFBounds.Ad_analyticAt (trans_analyticAt (fun p => SFAnalytic.boxCfg h (V p) y' κ) hVb y' h x
        (hgb.1 x) ((hgb.2 x).trans (by norm_num))) ?_
      exact Qpcomp_analyticAt_cone h m k U hU hn lam hlam j (by omega) κ _ (hrec κ _ (boxBond_self _ h h42 κ x))

/-- **`Q'(U(p))λ(p)` at a point of `𝐁` is analytic along the cone condition at `U(p₀)`.** -/
theorem Qpseq_analyticAt_cone (S : Lattices.SeqDom) (U : E → Config N (SequenceAverages.N0 S)) {p₀ : E}
    (hU : ∀ μ z, AnalyticAt ℂ (fun p => ((U p μ z : GLN) : Mat)) p₀)
    (hn : ∀ l, l < S.k → 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l)
    (lam : E → Form0 N (SequenceAverages.N0 S)) (hlam : ∀ z, AnalyticAt ℂ (fun p => lam p z) p₀)
    (b : SequenceIndex.BPt S) (κ : Fin 4)
    (hb : QGood1 (SequenceAverages.hS S) S.mT S.k (U p₀) b.1.1 κ (SequenceAverages.crd S b.1.1 b.1.2)) :
    AnalyticAt ℂ (fun p => SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) (U p) (lam p) b)
      p₀ := by
  simp only [SequenceOperators.Qpseq_apply]
  exact Qpcomp_analyticAt_cone _ _ _ U hU hn lam hlam b.1.1 b.2.1 κ _ hb

end Analytic

/-! ### The vector averages between two configurations in the charts -/

section ChartVector

open Filter Topology

section Rel

variable {n : ℕ} [NeZero n]

/-- **The covariance of the site factor** between two configurations in the charts (`trans_gauge_on_chart` in place
of `trans_gauge` in `siteFactor_gauge`). -/
theorem siteFactor_gauge_chart (V : Config N n) (u : Site n → GLN) (B : Fin 4 → Site n → Mat) (y : Site n) (h : ℕ)
    (h1 : MeanTransportChartAt V y h) (h2 : MeanTransportChartAt (V.gauge u) y h)
    (h3 : MeanTransportChartAt (moveC V B) y h) (h4 : MeanTransportChartAt ((moveC V B).gauge u) y h) :
    siteFactor (V.gauge u) (AdF u B) y h = u y * siteFactor V B y h * (u y)⁻¹ := by
  have e : ∀ x : Pts h, LogM ((trans (moveC (V.gauge u) (AdF u B)) y h x * (trans (V.gauge u) y h x)⁻¹ : GLN) :
      Mat) = Ad (u y) (LogM ((trans (moveC V B) y h x * (trans V y h x)⁻¹ : GLN) : Mat)) := fun x => by
    rw [moveC_gauge, trans_gauge_on_chart _ _ _ _ h3 h4 x, trans_gauge_on_chart _ _ _ _ h1 h2 x]
    rw [show (u y * trans (moveC V B) y h x * (u (ofs y (offP h x)))⁻¹ *
        (u y * trans V y h x * (u (ofs y (offP h x)))⁻¹)⁻¹ : GLN) =
        u y * (trans (moveC V B) y h x * (trans V y h x)⁻¹) * (u y)⁻¹ by group]
    rw [show ((u y * (trans (moveC V B) y h x * (trans V y h x)⁻¹) * (u y)⁻¹ : GLN) : Mat) =
        Ad (u y) ((trans (moveC V B) y h x * (trans V y h x)⁻¹ : GLN) : Mat) by
      simp only [Ad, Units.val_mul], CoreLean.LogM_Ad]
  simp only [siteFactor, e, ← Ad_sum, ← Ad_smul, expU_Ad]

/-- **The covariance of the relative average** between two configurations in the charts, at both ends of the bond. -/
theorem relAvg_gauge_chart (V : Config N n) (u : Site n → GLN) (B : Fin 4 → Site n → Mat) (y : Site n) (μ : Fin 4)
    (h : ℕ) (h1 : MeanTransportChartAt V y h) (h2 : MeanTransportChartAt (V.gauge u) y h)
    (h3 : MeanTransportChartAt (moveC V B) y h) (h4 : MeanTransportChartAt ((moveC V B).gauge u) y h)
    (h1' : MeanTransportChartAt V (cPlus y μ h) h) (h2' : MeanTransportChartAt (V.gauge u) (cPlus y μ h) h)
    (h3' : MeanTransportChartAt (moveC V B) (cPlus y μ h) h)
    (h4' : MeanTransportChartAt ((moveC V B).gauge u) (cPlus y μ h) h) :
    relAvg (V.gauge u) (AdF u B) y μ h = u y * relAvg V B y μ h * (u y)⁻¹ := by
  rw [relAvg, siteFactor_gauge_chart V u B y h h1 h2 h3 h4, siteFactor_gauge_chart V u B _ h h1' h2' h3' h4',
    moveC_gauge, avgM_gauge, avgM_gauge, relAvg]
  group

/-- **The covariance of the linear part `Q`** between two configurations in the charts: `Q(V^u)Ad_uB = Ad_{u(y)}Q(V)B`
when `V` satisfies the conditions at both ends of the bond and on its loops and `V^u` at both ends (the argument of
`Qlin_gauge`, with `relAvg_gauge_chart`; no bound on `u`). -/
theorem Qlin_gauge_chart {V : Config N n} {y : Site n} {μ : Fin 4} {h : ℕ} (u : Site n → GLN)
    (hg : GoodAt V y h) (hg' : GoodAt V (cPlus y μ h) h) (hl : LoopsGood V y μ h)
    (hgu : GoodAt (V.gauge u) y h) (hgu' : GoodAt (V.gauge u) (cPlus y μ h) h)
    (B : Fin 4 → Site n → Mat) :
    Qlin (V.gauge u) y μ h (AdF u B) = Ad (u y) (Qlin V y μ h B) := by
  set ui : Site n → GLN := fun z => (u z)⁻¹ with hui
  have htend : Tendsto (AdFL ui) (𝓝 0) (𝓝 0) := by
    have := (AdFL ui).continuous.tendsto 0
    rwa [map_zero] at this
  have hev : (fun B => relLog (V.gauge u) B y μ h) =ᶠ[𝓝 0]
      (fun B => AdL (u y) (relLog V (AdFL ui B) y μ h)) := by
    have h1 := htend.eventually (eventually_goodAt hg)
    have h2 := htend.eventually (eventually_goodAt hg')
    have h3 := eventually_goodAt hgu
    have h4 := eventually_goodAt hgu'
    filter_upwards [h1, h2, h3, h4] with B hB1 hB2 hB3 hB4
    have hmc : (moveC V (AdF ui B)).gauge u = moveC (V.gauge u) B := by rw [← moveC_gauge, AdF_inv]
    have he := relAvg_gauge_chart V u (AdF ui B) y μ h (chart_of_goodAt hg) (chart_of_goodAt hgu)
      (chart_of_goodAt hB1) (by rw [hmc]; exact chart_of_goodAt hB3) (chart_of_goodAt hg') (chart_of_goodAt hgu')
      (chart_of_goodAt hB2) (by rw [hmc]; exact chart_of_goodAt hB4)
    rw [AdF_inv] at he
    exact relLog_of_relAvg (u y) he
  have hd := relLog_differentiableAt hg hg' hl
  have hD : HasFDerivAt (fun B => AdL (u y) (relLog V (AdFL ui B) y μ h))
      ((AdL (u y)).comp ((fderiv ℂ (fun B => relLog V B y μ h) 0).comp (AdFL ui))) 0 := by
    have h1 : HasFDerivAt (fun B => relLog V B y μ h) (fderiv ℂ (fun B => relLog V B y μ h) 0) (AdFL ui 0) := by
      rw [map_zero]; exact hd.hasFDerivAt
    exact (AdL (u y)).hasFDerivAt.comp 0 (h1.comp 0 (AdFL ui).hasFDerivAt)
  have hfd : fderiv ℂ (fun B => relLog (V.gauge u) B y μ h) 0 =
      (AdL (u y)).comp ((fderiv ℂ (fun B => relLog V B y μ h) 0).comp (AdFL ui)) := by
    rw [hev.fderiv_eq]; exact hD.fderiv
  simp only [Qlin, ContinuousLinearMap.smul_apply, hfd, ContinuousLinearMap.comp_apply, AdFL_apply, AdL_apply,
    hui, AdF_inv', Ad_smul]

end Rel

/-- **The covariance of `Q_j` at a bond between two configurations in the charts**: under the cone conditions `QGood1`
at `U` and at `U^u`, `Q_j(U^u)Ad_uA(κ, y) = Ad_{u(L^jy)}Q_j(U)A(κ, y)`, with no bound on `u`. -/
theorem Qcomp_gauge_chart (h m k : ℕ) (hn : ∀ l, l < k → 4 * h + 4 ≤ nn h m k l) (U : Config N (nn h m k 0))
    (u : Site (nn h m k 0) → GLN) (A : Form1 N (nn h m k 0)) :
    ∀ j, j ≤ k → ∀ κ y, QGood1 h m k U j κ y → QGood1 h m k (U.gauge u) j κ y →
      MultiscaleAverages.Qcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) j (AdF1 u A) κ y =
        Ad (u (ups h m k j y)) (MultiscaleAverages.Qcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) U j A κ y) := by
  intro j
  induction j with
  | zero => intro _ κ y _ _; rfl
  | succ j ih =>
      intro hj κ y hgood hgood'
      obtain ⟨hg, hg', hl, hrest⟩ := hgood
      obtain ⟨hgu, hgu', -, hrest'⟩ := hgood'
      rw [Mpow_gauge h m k U u j (by omega)] at hgu hgu'
      rw [MultiscaleAverages.Qcomp_succ, MultiscaleAverages.Qcomp_succ, LinearMap.comp_apply, LinearMap.comp_apply,
        MultiscaleAverages.Qstep_apply, MultiscaleAverages.Qstep_apply, Mpow_gauge h m k U u j (by omega)]
      have hloc : Qlin ((Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U j).gauge (u ∘ ups h m k j))
          (up h m k j y) κ h
            (MultiscaleAverages.Qcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) j (AdF1 u A)) =
          Qlin ((Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U j).gauge (u ∘ ups h m k j))
            (up h m k j y) κ h
              (AdF (u ∘ ups h m k j) (MultiscaleAverages.Qcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) U j A)) :=
        Qlin_box' _ (by have := hn j (by omega); omega) fun ρ z hb => by
          rw [ih (by omega) ρ z (hrest ρ z hb) (hrest' ρ z hb)]; rfl
      rw [hloc]
      exact Qlin_gauge_chart (u ∘ ups h m k j) hg hg' hl hgu hgu' _

/-- **The covariance of `Q` at a layer bond between two configurations in the charts.** -/
theorem Qseq_gauge_chart (S : Lattices.SeqDom) (U : Config N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → GLN)
    (hn : ∀ l, l < S.k → 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l)
    (A : Form1 N (SequenceAverages.N0 S)) (c : SequenceIndex.LBond S)
    (hg : QGood1 (SequenceAverages.hS S) S.mT S.k U c.1.1 c.1.2.2 (SequenceAverages.crd S c.1.1 c.1.2.1))
    (hg' : QGood1 (SequenceAverages.hS S) S.mT S.k (U.gauge u) c.1.1 c.1.2.2 (SequenceAverages.crd S c.1.1 c.1.2.1)) :
    SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) (AdF1 u A) c =
      Ad (uC S u c) (SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U A c) := by
  rw [SequenceAverages.Qseq_apply, SequenceAverages.Qseq_apply,
    Qcomp_gauge_chart (SequenceAverages.hS S) S.mT S.k hn U u A c.1.1 c.2.1 _ _ hg hg']
  rfl

end ChartVector

end SFCov
end CoreLean

end
