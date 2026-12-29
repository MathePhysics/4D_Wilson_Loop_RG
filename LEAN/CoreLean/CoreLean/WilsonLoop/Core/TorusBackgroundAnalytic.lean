module

public import CoreLean.WilsonLoop.Core.BackgroundFieldAnalytic
public import CoreLean.WilsonLoop.Core.BackgroundFieldContinuity
public import CoreLean.WilsonLoop.Core.TorusMovedBackground

/-!
# The minimal configuration of the torus is analytic in its data — `thm:background-field`(iii)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:background-field`(iii),
`eq:moved-minimiser`) moves the minimal configuration `U₀` of regular data `V₀` to the moved data
`V_B = e^{iB}V₀`: on the polydisc `‖B‖_∞ < C_d ε₁` the configuration
`U(B) = (e^{ia₀ℋ(𝔟_B)}U₀)^{w_B}` is holomorphic in `B`, and for real `B` it is the minimal
configuration of `V_B` in the axial gauge of `U₀`.  So the minimal configuration is a real
analytic function of the data near regular data, at every base, not only at the trivial base
`V₀ = 1` of the polarisation (`DomainSeq.exists_analyticAt_stepBackground_expLayer`).

This file proves it for the minimal configurations `U_p(W)` of the torus (`torusBackground`):
along real analytic families of fields through a move `e^{iB₀}W₀` of regular data inside the
polydisc.  The moved minimisers of the fluctuation integral of a step, `U_n(A)` at the fields
`e^{iB'(gA)}V^{(n)}`, are read through it
(`ZeroCouplingSetting.eventually_analyticFamilyAt_stepMovedMinimiser`).

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.torusBackground_move_eq_of_isBackgroundFieldOn`: for
  real `B` in the polydisc, `U_p(e^{iB}W₀)` is the moved minimiser `(e^{ia₀φ(B)}U_p(W₀))^{w(B)}` of
  the background field at the base `(W₀, U_p(W₀))`.
* `CoreLean.WilsonLoop.MinimiserConstants.exists_analyticFamilyAt_torusBackground`: **the minimal
  configuration of the torus is real analytic along analytic families of data** through a move of
  regular data inside the polydisc of `thm:background-field`.
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.exists_continuousAt_torusBackground`:
  **the minimal configuration of the torus is continuous along continuous families of data**
  which are regular with a small constant, from the continuity of the minimiser
  (`IsMinimalOrbit.exists_continuousOn_axialMinimiser`).

## Implementation notes

* **The gauge.**  The Core's `U(B)` is in the axial gauge of `U₀`.  At the base `U₀ = U_p(W₀)`,
  itself in the axial gauge of the mean rule, the axial gauge of `U₀` is the axial gauge of the
  mean rule (`RetainedGauge.InAxialGauge.inAxialGauge_iff`), so that for real `B` the Core's `U(B)`
  is `U_p(e^{iB}W₀)` itself, the regular critical configuration of the moved data in the axial
  gauge being unique (`IsBackgroundFieldOn.eq_of_axialCriticalField`): no change of gauge is
  needed.
* **The family.**  Along the family, `W(q) = e^{iB(q)}W₀` with the chart
  `B(q) = (1/i) log(W(q) W₀⁻¹)` (`Config.logChart`, `GField.move_logChart`), real analytic in `q`
  (`Config.AnalyticFamilyAt.logChart`); the background field `(φ, w)` at the base is holomorphic
  in the rows of `B` (`DomainSeq.formRows`, `DomainSeq.toLayer_ofLayer_move`;
  `MinimiserConstants.exists_isBackgroundFieldOn`, from upstream's
  `RetainedVariational.exists_backgroundField`).

## References

* Core `thm:background-field`(iii), `eq:moved-minimiser`, `thm:minimiser`(ii), `def:axial-gauge`,
  `lem:axial-representative`, `lem:group-mean`, `lem:logarithm`.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

open _root_.CoreLean.GaugeGroup

namespace MinimiserConstants

section Move

variable {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {K : MinimiserConstants G r L}
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {p : ℕ} {hp : p ≤ S.k}

/-- **The minimal configuration of the torus of a move is the moved minimiser of the background
field** (Core, `thm:background-field`(iii): for real `B` the configuration `U(B)` of
`eq:moved-minimiser` is the configuration of `thm:minimiser` for `V_B` in the axial gauge of
`U₀`).  Let `thm:minimiser` hold at `K` on the torus sequence of an order `p ≥ 1`, with `R ≥ 27`
and `L ≤ M`, let the data of `W₀` be regular with a constant `ε'` with `4 B₃ ε' ≤ a^v_1`,
`B₃ ε' ≤ a^v_0`, `B₃ ε' ≤ a'_0` and `ε' ≤ α_M`, and let `(φ, w)` be a background field at the base
`(W₀, U_p(W₀))` (`RetainedVariational.IsBackgroundFieldOn`) whose moved data are regular with
`ε'`.  Then for every `B` with values in `𝔤` whose rows lie in the polydisc of `(φ, w)`, the
minimal configuration `U_p(e^{iB}W₀)` is the moved minimiser `(e^{ia₀φ(B)}U_p(W₀))^{w(B)}`.

Both are regular critical configurations of the moved data with the constant `a'_0`
(`IsStepSetting.axialCriticalField_stepBackground`): `U_p(W₀)` and `U_p(e^{iB}W₀)` are in the axial
gauge of the mean rule, so that the second is in the axial gauge of the first
(`RetainedGauge.InAxialGauge.inAxialGauge_iff`); the moved minimiser is the only such
configuration (`IsBackgroundFieldOn.eq_of_axialCriticalField`). -/
theorem torusBackground_move_eq_of_isBackgroundFieldOn (h : K.IsMinimalOrbit hr hG)
    (hfit : K.Fits (DomainSeq.torus S e he R p hp)) (hR : 27 ≤ R) (hLe : S.L ≤ S.L ^ e)
    (hp0 : p ≠ 0) {ε' aV0 r₁ B₃' B₆ B₆' δ₂ βb : ℝ} (h4 : 4 * K.B₃ * ε' ≤ K.a₁v)
    (hB₃ : K.B₃ * ε' ≤ K.a₀v) (haV0 : K.B₃ * ε' ≤ aV0) (hM : ε' ≤ avgDomainConst N r S.L)
    {W₀ : GField G (S.cellNum p)}
    (hW₀ : IsRegularData hr (DomainSeq.torus S e he R p hp) Finset.univ (Data.ofLayer p W₀) ε')
    {φ : (SequenceIndex.LBond (DomainSeq.torus S e he R p hp).toSeqDom →
      Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0
        (DomainSeq.torus S e he R p hp).toSeqDom)}
    {w : (SequenceIndex.LBond (DomainSeq.torus S e he R p hp).toSeqDom →
      Matrix (Fin N) (Fin N) ℂ) → Site (SequenceAverages.N0
        (DomainSeq.torus S e he R p hp).toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hφ : RetainedVariational.IsBackgroundFieldOn (DomainSeq.torus S e he R p hp).toSeqDom hG aV0
      ((Data.ofLayer p W₀).toLayer (DomainSeq.torus S e he R p hp))
      ((torusBackground hr hG S e he R K.a₀v K.a₁v p hp W₀).toConfig.cast
        (DomainSeq.torus S e he R p hp).size_eq_N0) r₁ ε' B₃' B₆ B₆' δ₂ βb φ w)
    {B : Form1 N (S.cellNum p)} (hB : ∀ μ x, B μ x ∈ G.lie)
    (hBr : (DomainSeq.torus S e he R p hp).formRows hG p B ∈
      RetainedVariational.rowPolydisc G _ r₁) :
    (torusBackground hr hG S e he R K.a₀v K.a₁v p hp (W₀.move B hB)).toConfig.cast
        (DomainSeq.torus S e he R p hp).size_eq_N0 =
      (AverageHolo.moveC ((torusBackground hr hG S e he R K.a₀v K.a₁v p hp W₀).toConfig.cast
          (DomainSeq.torus S e he R p hp).size_eq_N0)
        (PairConcrete.aC (DomainSeq.torus S e he R p hp).toSeqDom •
          φ ((DomainSeq.torus S e he R p hp).formRows hG p B))).gauge
        (w ((DomainSeq.torus S e he R p hp).formRows hG p B)) := by
  set D := DomainSeq.torus S e he R p hp
  have hRM := Fits.two_mul_L_le hfit
  have hε'a₁ : ε' ≤ K.a₁v := by nlinarith [K.one_le_B₃, hW₀.nonneg]
  -- the minimal configurations of data of the layer `p` regular with `ε'` are regular critical
  -- configurations in the axial gauge of the mean rule
  have hax : ∀ {V : GField G (S.cellNum p)},
      IsRegularData hr D Finset.univ (Data.ofLayer p V) ε' →
      RetainedVariational.AxialCriticalField D.toSeqDom hG aV0 ((Data.ofLayer p V).toLayer D)
        RelativeAverage.oneC
        ((torusBackground hr hG S e he R K.a₀v K.a₁v p hp V).toConfig.cast D.size_eq_N0) :=
    fun {V} hV ↦ by
      have hset : D.IsStepSetting hr hG K.a₀v K.a₁v K.B₃ S.L (p - 1) (Data.ofLayer p V) ε' :=
        { twentySeven_le_R := hR
          blockSize_le := hLe
          Ω_eq_empty := DomainSeq.torus_Ω_of_lt (by omega)
          minimalOrbit := h.minimalOrbit_univ hfit
          four_mul_le := h4
          isRegularData := hV }
      rw [torusBackground_of_ne_zero hr hG S e he R K.a₀v K.a₁v hp hp0]
      exact (hset.axialCriticalField_stepBackground le_rfl K.B₃_nonneg hε'a₁
        (hB₃.trans (Fits.a₀v_le_regAvgSmallConst hfit))).mono haV0
  -- the moved data are regular with `ε'`, and `U_p(e^{iB}W₀)` is the moved minimiser
  have hreg := hφ.regularData _ hBr
  rw [← D.toLayer_ofLayer_move hG p W₀ hB] at hreg
  have hq := hax ((isRegularData_univ_iff_of_le_avgDomainConst hr hRM hM).2 hreg)
  rw [D.toLayer_ofLayer_move hG p W₀ hB] at hq
  exact hφ.eq_of_axialCriticalField _ hBr _ ⟨hq.mem_dataFibre, hq.regularField, hq.criticalField,
    (hax hW₀).inAxialGauge.inAxialGauge_iff.2 hq.inAxialGauge⟩

end Move

variable (G) in
/-- **The minimal configuration of the torus is real analytic along analytic families of data**
(Core, `thm:background-field`(iii), `eq:moved-minimiser`: `U(B) = (e^{ia₀ℋ(𝔟_B)}U₀)^{w_B}` is
holomorphic in `B` on the polydisc `‖B‖_∞ < C_d ε₁`, and for real `B` it is the minimal
configuration of the moved data `e^{iB}V₀` in the axial gauge of `U₀`).  For a connected group
there is a number `M_c`, depending on `L` and `G` only, such that at numbers `K` at which
`thm:minimiser` holds there is a threshold `c > 0` with the following property.  For every torus
sequence of an order `p` which fits `K`, with `M ≥ M_c` and `R ≥ 27`, every field `W₀` of
`T^{(p)}` whose data are regular with a constant `ε ≤ c`, every move `B₀` with values in `𝔤` and
`‖B₀‖_∞ < c`, and every real analytic family `W` of fields of `T^{(p)}` with
`W(p₀) = e^{iB₀}W₀`, the minimal configurations `U_p(W(q))` (`torusBackground`) form a real
analytic family at `p₀`.

The proof reads the background field `(φ, w)` at the base `(W₀, U_p(W₀))`
(`exists_isBackgroundFieldOn`) along the chart `B(q) = (1/i) log(W(q) W₀⁻¹)` of the family
(`Config.logChart`): near `p₀`, `W(q) = e^{iB(q)}W₀` with `B(q)` real analytic, with values in `𝔤`
and small (`GField.move_logChart`, `Config.AnalyticFamilyAt.logChart`), so that
`U_p(W(q)) = (e^{ia₀φ(B(q))}U_p(W₀))^{w(B(q))}` (`torusBackground_move_eq_of_isBackgroundFieldOn`),
which is real analytic in `q`, `φ` and `w` being holomorphic.  No change of gauge is needed: the
axial gauge of `U_p(W₀)` is the axial gauge of the mean rule.  At `p = 0`, `U_0(W) = W`.  The
Core reduces `a^v_1` in `thm:background-field`; here the threshold `c` is taken against `a^v_1`
and `a^v_0`, as in `exists_backgroundField_isMinimal`. -/
theorem exists_analyticFamilyAt_torusBackground [ConnectedSpace G.carrier] (hG : G.LieInput) :
    ∃ Mc : ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r) {K : MinimiserConstants G r L},
      K.IsMinimalOrbit hr hG → ∃ c > (0 : ℝ), ∀ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      [NeZero R] {p : ℕ} (hp : p ≤ S.k), K.Fits (DomainSeq.torus S e he R p hp) →
      Mc ≤ S.L ^ e → 27 ≤ R →
      ∀ {W₀ : GField G (S.cellNum p)} {ε : ℝ}, ε ≤ c →
      IsRegularData hr (DomainSeq.torus S e he R p hp) Finset.univ (Data.ofLayer p W₀) ε →
      ∀ (B₀ : Form1 N (S.cellNum p)) (hB₀ : ∀ μ x, B₀ μ x ∈ G.lie), ‖B₀‖ < c →
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : E → GField G (S.cellNum p)}
        {p₀ : E}, GField.AnalyticFamilyAt W p₀ → W p₀ = W₀.move B₀ hB₀ →
        GField.AnalyticFamilyAt
          (fun q ↦ torusBackground hr hG S e he R K.a₀v K.a₁v p hp (W q)) p₀ := by
  obtain ⟨Kd, Mc, -, hKd⟩ :=
    exists_isBackgroundFieldOn hG L (βd := 1 / 2) (δMax := 1) (by norm_num) (by norm_num) one_pos
  obtain ⟨aV0, -, B₃', -, hbg⟩ := hKd
  have hCd := Kd.one_le_Cd
  have hCd' := Kd.one_add_four_mul_Cd_le
  set Cd := Kd.Cd
  set Cd' := Kd.Cd'
  refine ⟨max Mc L, fun {r} hr {K} h ↦ ?_⟩
  obtain ⟨c, hc, hbg⟩ := hbg hr h
  have hB₃ := K.one_le_B₃
  -- the threshold `t`: `2t ≤ c`, `t ≤ r_G`, and `C'_d · 2t` is small against `a^v_1`, `a^v_0`
  set κ := min (K.a₁v / (4 * K.B₃)) (K.a₀v / K.B₃)
  have hκ : 0 < κ := lt_min (div_pos K.a₁v_pos (by linarith)) (div_pos K.a₀v_pos (by linarith))
  set t := min (c / 2) (min r (κ / (2 * Cd')))
  have ht : 0 < t := lt_min (by linarith) (lt_min hr.pos (div_pos hκ (by linarith)))
  have htc : t ≤ c / 2 := min_le_left _ _
  have htr : t ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have htκ : Cd' * (2 * t) ≤ κ := by
    have h : t ≤ κ / (2 * Cd') := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at h
    linarith
  refine ⟨t, ht, fun {S e he R} _ {p} hp hfit hMc hR {W₀ ε} hε hW₀ B₀ hB₀ hB₀t {E} _ _ {W p₀}
    hWa hWp₀ ↦ ?_⟩
  rcases eq_or_ne p 0 with rfl | hp0
  · -- at the order `0` the minimal configuration is the field itself
    have e : (fun q ↦ torusBackground hr hG S e he R K.a₀v K.a₁v 0 hp (W q)) =
        fun q ↦ (W q).cast S.cellNum_zero :=
      funext fun q ↦ torusBackground_zero hr hG S e he R K.a₀v K.a₁v hp (W q)
    rw [e, GField.AnalyticFamilyAt]
    simp only [GField.toConfig_cast]
    exact Config.AnalyticFamilyAt.cast hWa _
  set D := DomainSeq.torus S e he R p hp
  have hd := D.size_eq_N0
  -- the constant `ε' = C'_d max {ε, 2t/C_d}` of the moved data and its smallness
  set ε' := Cd' * max ε (2 * t / Cd)
  have hε'κ : ε' ≤ κ := le_trans (mul_le_mul_of_nonneg_left (max_le (by linarith)
    (div_le_self (by linarith) hCd)) (by linarith)) htκ
  have hεε' : ε ≤ ε' := (le_max_left _ _).trans (le_mul_of_one_le_left
    (hW₀.nonneg.trans (le_max_left _ _)) (by linarith))
  have h4 : 4 * K.B₃ * ε' ≤ K.a₁v := by
    have h := hε'κ.trans (min_le_left _ _)
    rwa [le_div_iff₀ (by linarith), mul_comm] at h
  have hB₃ε' : K.B₃ * ε' ≤ K.a₀v := by
    have h := hε'κ.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by linarith), mul_comm] at h
  -- the background field `(φ, w)` at the base `(W₀, U_p(W₀))` on a polydisc of radius `≥ 2t`
  have hW₀' : IsRegularData hr D Finset.univ (Data.ofLayer p W₀) ε' := hW₀.mono hεε'
  obtain ⟨-, hM, haV0, -, -, φ, w, hφ⟩ := hbg D hfit ((le_max_left _ _).trans hMc) hR
    (hε.trans (by linarith)) hW₀
    (isMinimal_torusBackground (Fits.two_mul_L_le hfit) hp (h.minimalOrbit_univ hfit)
      K.a₁v_pos.le (hW₀'.mono (by nlinarith [hW₀'.nonneg]))) (ρ := 2 * t) (by linarith)
    (by linarith)
  -- near `p₀`, `W(q) = e^{iB(q)}W₀` with the chart `B(q) = (1/i) log(W(q) W₀⁻¹)`, whose rows
  -- lie in the real polydisc
  set Bq : E → Form1 N (S.cellNum p) := fun q ↦ Config.logChart W₀.toConfig (W q).toConfig
  have hQ := hWa.continuousFamilyAt.eventually_norm_mul_inv_sub_one_lt W₀ fun μ x ↦ by
    rw [hWp₀]
    exact (GField.norm_move_mul_inv_sub_one_le hG W₀ hB₀ μ x).trans_lt
      (((norm_le_pi_norm (B₀ μ) x).trans (norm_le_pi_norm B₀ μ)).trans_lt hB₀t)
  have hrow : ∀ᶠ q in 𝓝 p₀, ∃ hlie : ∀ μ x, Bq q μ x ∈ G.lie,
      W q = W₀.move (Bq q) hlie ∧
      D.formRows hG p (Bq q) ∈ RetainedVariational.rowPolydisc G _ (Cd * max ε (2 * t / Cd)) := by
    filter_upwards [hQ] with q hq
    have hq' := fun μ x ↦ (hq μ x).le.trans htr
    have hlie := GField.logChart_mem_lie hr hq'
    refine ⟨hlie, (GField.move_logChart hG hr hq').symm, DomainSeq.formRows_mem_lie p _, ?_⟩
    refine (D.norm_formRows_le p hlie).trans ((pi_norm_le_iff_of_nonneg (by positivity)).2
      fun μ ↦ (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x ↦ ?_)
    refine (GField.norm_logChart_le hr (hq' μ x)).trans ?_
    calc _ ≤ Real.pi / 2 * t := mul_le_mul_of_nonneg_left (hq μ x).le (by positivity)
      _ ≤ 2 * t := by nlinarith [Real.pi_lt_four]
      _ = Cd * (2 * t / Cd) := by field_simp
      _ ≤ Cd * max ε (2 * t / Cd) := mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
  -- there `U_p(W(q))` is the moved minimiser `U(B(q))` of the background field
  have heq : ∀ᶠ q in 𝓝 p₀,
      (torusBackground hr hG S e he R K.a₀v K.a₁v p hp (W q)).toConfig.cast hd =
        (AverageHolo.moveC ((torusBackground hr hG S e he R K.a₀v K.a₁v p hp W₀).toConfig.cast
          hd) (PairConcrete.aC D.toSeqDom • φ (D.formRows hG p (Bq q)))).gauge
          (w (D.formRows hG p (Bq q))) := by
    filter_upwards [hrow] with q ⟨hlie, hWq, hrq⟩
    rw [hWq]
    exact torusBackground_move_eq_of_isBackgroundFieldOn h hfit hR
      (by rw [hfit.L_eq]; exact (le_max_right _ _).trans (hfit.L_eq ▸ hMc)) hp0 h4 hB₃ε' haV0 hM
      hW₀' hφ hlie hrq
  -- the moved minimiser is holomorphic in the rows, and the rows are real analytic in `q`
  have hBa : AnalyticAt ℝ Bq p₀ := Config.AnalyticFamilyAt.logChart hWa W₀.toConfig
    fun μ x ↦ (hQ.self_of_nhds μ x).trans_le (htr.trans hr.lt_one.le)
  have hmem := RetainedVariational.rowPolydisc_subset_rowPolydiscC hrow.self_of_nhds.2.2
  intro μ x
  have hF := Config.analyticAt_gauge_apply_of_analyticAt (fun σ y ↦
    AverageHolo.analyticAt_moveC_apply (U := fun _ ↦
      (torusBackground hr hG S e he R K.a₀v K.a₁v p hp W₀).toConfig.cast hd)
      (fun _ _ ↦ analyticAt_const)
      ((hφ.analyticOnNhd _ hmem).fun_const_smul (c := PairConcrete.aC D.toSeqDom)) σ y)
    (fun y ↦ hφ.analyticOnNhd_gauge y _ hmem) μ (x.cast hd)
  refine ((hF.restrictScalars (𝕜 := ℝ)).comp_of_eq (((D.formRows hG p).analyticAt _).comp hBa)
    rfl).congr ?_
  filter_upwards [heq] with q hq
  simp only [Function.comp_apply, ← hq, Config.cast_apply_cast]

section Continuity

variable {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {K : MinimiserConstants G r L}

/-- **The minimal configuration of the torus is continuous in its data near regular data** (Core,
`thm:background-field`(iii), the continuity of the minimiser): for a connected `G`, at numbers `K`
at which `thm:minimiser` holds, there is a number `c > 0` such that on every torus sequence which
fits `K`, along every family `W` of fields continuous at `p₀` whose data are regular with the
constant `c` near `p₀`, the minimal configurations `U_p(W(q))` are continuous at `p₀`.  At the
order `0` the minimal configuration is the field itself (`torusBackground_zero`); at the orders
`p ≥ 1` it is the minimiser in the axial gauge of the mean transports continued by the data,
continuous on the regular data (`IsMinimalOrbit.exists_continuousOn_axialMinimiser` on the support
`W = 𝕋`, `continuousOn_stepBackgroundField`). -/
theorem IsMinimalOrbit.exists_continuousAt_torusBackground (h : K.IsMinimalOrbit hr hG)
    [ConnectedSpace G.carrier] :
    ∃ c > (0 : ℝ), ∀ ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R] ⦃p : ℕ⦄
      (hp : p ≤ S.k), K.Fits (DomainSeq.torus S e he R p hp) →
      ∀ {E : Type*} [TopologicalSpace E] {W : E → GField G (S.cellNum p)} {p₀ : E},
        ContinuousAt W p₀ → (∀ᶠ q in 𝓝 p₀, IsRegularData hr (DomainSeq.torus S e he R p hp)
          Finset.univ (Data.ofLayer p (W q)) c) →
        ContinuousAt (fun q ↦ torusBackground hr hG S e he R K.a₀v K.a₁v p hp (W q)) p₀ := by
  obtain ⟨c, hc, hcont⟩ := h.exists_continuousOn_axialMinimiser
  refine ⟨c, hc, fun S e he R _ p hp hfit E _ W p₀ hW hreg ↦ ?_⟩
  rcases eq_or_ne p 0 with rfl | hp0
  · simp only [torusBackground_zero]
    exact (GField.continuous_cast _).continuousAt.comp hW
  simp only [torusBackground_of_ne_zero hr hG S e he R K.a₀v K.a₁v hp hp0]
  have hU := continuousOn_stepBackgroundField (W := Finset.univ)
    (hcont _ hfit (DomainSeq.Support.univ _ _ hfit.eM₁_le_add _))
  have hV : ContinuousAt (fun q ↦ Data.ofLayer p (W q)) p₀ :=
    (continuous_mulSingle (A := fun j ↦ GField G (S.cellNum j)) p).continuousAt.comp hW
  exact (hU _ hreg.self_of_nhds).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hV, hreg⟩)

end Continuity

end MinimiserConstants

end CoreLean.WilsonLoop
