module

public import CoreLean.WilsonLoop.Core.ActionFluctuationField
public import CoreLean.WilsonLoop.Core.CovariantLinearMaps
public import CoreLean.WilsonLoop.Core.LieCBondForm
public import CoreLean.WilsonLoop.Core.LieFormComplex
public import CoreLean.WilsonLoop.Core.LocalDeviationTest
public import CoreLean.WilsonLoop.Core.OldSeqConstraints
public import CoreLean.WilsonLoop.Core.RegularDataPerturbation
public import CoreLean.WilsonLoop.Core.StepLocalisationSolution
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.Lipschitz

/-!
# The critical solution at the moves of a step as a field of the moves

Core `prop:action-fluctuation` and the proof of `lem:remainder-local`(i): at `s = 1` the field of
the chart of a step is `𝓗_n(𝔟)`, the critical solution of `thm:critical` at the constraint field
`𝔟 = a_n⁻¹B'` of the moves.  This file proves the properties of a field of the moves
(`DomainSeq.IsStepMoveField`) which hold for every map of the moves analytic on the closed polydisc,
and those of the critical solution of a critical ball.

## Main statements

* `DomainSeq.exists_norm_le_of_forall_analyticAt`: a map of the moves analytic on the closed
  polydisc and zero at zero has the bound of a field of the moves, with the rate `δ = 0`.
* `DomainSeq.IsStepSetting.isRegularData_oldMovedData`: the data of the old sequence moved by
  `e^{iB'}` on the layer `n` are regular with the constant `max(ε₁, 2 max(B₃, 0) ε₁) + 4‖B'‖_∞`.
* `MinimalOrbit.exists_isMinimal_spacingMove_criticalSolution`: at a real move which vanishes at the
  bonds with first end outside `Ω_n`, the moved critical solution of a critical ball is minimal, up
  to a gauge transformation, for the old sequence and the moved data.
* `LocalisationChart.analyticAt_criticalSolution_bondRows`: the critical solution of a critical
  ball at the rows of a function of the bonds with values in `𝔤^c` is holomorphic on the closed
  ball of the regularity of the ball.

## Main definitions

* `LocalisationChart.bondRows`: the rows of the chart at a function of the bonds with values in
  `𝔤^c`, on the bonds of the critical solution.

## References

* Core `prop:action-fluctuation`, `thm:critical`(iii), `thm:background-field`(ii)–(iv),
  `def:regular-data`, `lem:remainder-local`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex RetainedUnit RetainedGauge RetainedVariational
  SupportField WalkLocal WalkFamilies GaugeGroup Finset Metric SmallFieldBlocks
  MultiscaleAverages

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}

/-! ### The bound of a field of the moves -/

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)
  {n : ℕ}

/-- **A map of the moves analytic on the closed polydisc has the bound of a field of the moves**
(Core `thm:background-field`(iv), `prop:action-fluctuation`), with the rate `δ = 0`: if `𝓗` is
holomorphic at every move `‖B'‖_∞ ≤ a₈` and `𝓗(0) = 0`, then for some `B₆ ≥ 0`, at every site `x`
and every move in the open polydisc,
`a_j ‖𝓗(B')(x)‖ + a_j² ‖(∇_U 𝓗(B'))(x)‖ ≤ B₆ Σ_c ‖B'(c)‖`, `a_j` the spacing of the layer of `x`
in the old sequence.  The map is Lipschitz on the closed polydisc
(`exists_norm_sub_le_mul_of_forall_analyticAt`), and the covariant difference is linear. -/
theorem exists_norm_le_of_forall_analyticAt
    {𝓗 : (Fin 4 × Site (S.cellNum n) → G.lieCSubmodule hG) → Form1 N S.size} {a₈ : ℝ}
    (h𝓗 : ∀ B ∈ closedBall (0 : Fin 4 × Site (S.cellNum n) → G.lieCSubmodule hG) a₈,
      AnalyticAt ℂ 𝓗 B) (h0 : 𝓗 0 = 0) (hn : n ≤ S.k) (U : GField G S.size) :
    ∃ B₆ ≥ (0 : ℝ), ∀ B ∈ ball (0 : Fin 4 × Site (S.cellNum n) → G.lieCSubmodule hG) a₈,
      ∀ (μ ν : Fin 4) (x : Site S.size),
        S.spacing ((D.truncate n).toDomSeq.sc x) * ‖𝓗 B μ x‖ +
            S.spacing ((D.truncate n).toDomSeq.sc x) ^ 2 *
              ‖Dfw (S.spacing 0 : ℂ) U.toConfig ν (𝓗 B μ) x‖ ≤
          B₆ * ∑ c : Fin 4 × Site (S.cellNum n), ‖B c‖ *
            Real.exp (-(0 * (D.truncate n).siteDist (bc (D.truncate n).toDomSeq x)
              ((S.cells n hn).centre c.2))) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_sub_le_mul_of_forall_analyticAt h𝓗
  -- the spacings of the layers and the covariant differences, bounded by their sums
  set Ks := ∑ y : Site S.size, S.spacing ((D.truncate n).toDomSeq.sc y) with hKs
  let Dν : Fin 4 → (Form0 N S.size →L[ℂ] Form0 N S.size) := fun ν ↦
    LinearMap.toContinuousLinearMap (DfwLinearMap (S.spacing 0 : ℂ) U.toConfig ν)
  set KD := ∑ ν, ‖Dν ν‖ with hKD
  have hKs0 : 0 ≤ Ks := sum_nonneg fun y _ ↦ (S.spacing_pos _).le
  have hKD0 : 0 ≤ KD := sum_nonneg fun ν _ ↦ norm_nonneg _
  refine ⟨(Ks + Ks ^ 2 * KD) * C, by positivity, fun B hB μ ν x ↦ ?_⟩
  have hsum : 0 ≤ ∑ c, ‖B c‖ := sum_nonneg fun c _ ↦ norm_nonneg _
  have hH : ‖𝓗 B‖ ≤ C * ∑ c, ‖B c‖ := by
    have h := hC B (ball_subset_closedBall hB)
    rw [h0, sub_zero, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hsum).2 fun c ↦
      single_le_sum (fun c _ ↦ norm_nonneg (B c)) (mem_univ c)) hC0)
  have hs0 := (S.spacing_pos ((D.truncate n).toDomSeq.sc x)).le
  have hs : S.spacing ((D.truncate n).toDomSeq.sc x) ≤ Ks :=
    single_le_sum (f := fun y ↦ S.spacing ((D.truncate n).toDomSeq.sc y))
      (fun y _ ↦ (S.spacing_pos _).le) (mem_univ x)
  have hHμ : ‖𝓗 B μ x‖ ≤ ‖𝓗 B‖ := (norm_le_pi_norm _ _).trans (norm_le_pi_norm _ _)
  have hD : ‖Dfw (S.spacing 0 : ℂ) U.toConfig ν (𝓗 B μ) x‖ ≤ KD * ‖𝓗 B‖ :=
    calc _ ≤ ‖Dν ν (𝓗 B μ)‖ := norm_le_pi_norm (Dfw (S.spacing 0 : ℂ) U.toConfig ν (𝓗 B μ)) x
      _ ≤ ‖Dν ν‖ * ‖𝓗 B μ‖ := (Dν ν).le_opNorm _
      _ ≤ KD * ‖𝓗 B‖ := mul_le_mul (single_le_sum (fun ν _ ↦ norm_nonneg (Dν ν)) (mem_univ ν))
          (norm_le_pi_norm _ _) (norm_nonneg _) hKD0
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one]
  calc _ ≤ Ks * ‖𝓗 B‖ + Ks ^ 2 * (KD * ‖𝓗 B‖) :=
        add_le_add (mul_le_mul hs hHμ (norm_nonneg _) hKs0)
          (mul_le_mul (pow_le_pow_left₀ hs0 hs 2) hD (norm_nonneg _) (by positivity))
    _ = (Ks + Ks ^ 2 * KD) * ‖𝓗 B‖ := by ring
    _ ≤ (Ks + Ks ^ 2 * KD) * (C * ∑ c, ‖B c‖) := mul_le_mul_of_nonneg_left hH (by positivity)
    _ = _ := by ring

/-! ### The moved data -/

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {D}
  {a₀v a₁v B₃ ε₁ : ℝ} {Mc : ℕ} {V : Data G S}

/-- **The data of the old sequence moved on the layer `n` are regular** (Core
`prop:action-fluctuation`, "The data", the remark after `def:step-setting`, `def:regular-data`): in
the setting of a step of the order `n` with `L ≤ M_c`, `ε₁ ≤ a^v_1` and
`α = max(B₃, 0) ε₁ ≤ c₂` (`regAvgSmallConst`), for every transport rule and every move `B'` of the
layer `n` with `‖B'(b)‖ ≤ t`, the data `e^{iB'}V_o` (`oldMovedData`) at the background `U_{n+1}` are
regular for the old sequence with the constant `max(ε₁, 2α) + 4t`: the data `V_o` are regular with
`max(ε₁, 2α)` (`IsStepSetting.isRegularData_truncate_update`), the move changes the last layer `n`
of the old sequence only, and a bond there by at most `‖B'(b)‖`
(`bondDeviation_le_of_apply_eq_expChart_mul`, `IsRegularData.add_four_mul_of_bondDeviation_le`). -/
theorem IsStepSetting.isRegularData_oldMovedData
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hn : n ≤ S.k)
    (hε₁ : ε₁ ≤ a₁v) (hc : max B₃ 0 * ε₁ ≤ regAvgSmallConst G r S.L) (𝔱 : TransportRule G S)
    {B : Fin 4 × Site (S.cellNum n) → LieSpace hG} {t : ℝ} (ht : 0 ≤ t)
    (hB : ∀ b, ‖LieSpace.val (B b)‖ ≤ t) :
    IsRegularData hr (D.truncate n) univ
      (oldMovedData hr hG n hn V (stepBackgroundField hr D univ hG 𝔱 a₀v a₁v V) B)
      (max ε₁ (2 * (max B₃ 0 * ε₁)) + 4 * t) := by
  have hRM := hset.two_mul_L_le hLMc
  refine (hset.isRegularData_truncate_update hRM hn hε₁ hc
    (hset.isMinimal_stepBackgroundField hLMc hε₁ 𝔱)).add_four_mul_of_bondDeviation_le hRM
    (fun _ _ _ _ _ _ _ _ _ ↦ subset_univ _) (D.truncate_Ω_of_lt (Nat.lt_succ_self n)) ht
    (fun i _ hin _ _ _ _ ↦ ?_) (fun _ b _ _ _ ↦ ?_)
  · rw [oldMovedData, Function.update_of_ne hin.ne, Function.update_of_ne hin.ne]
  · rw [oldMovedData, Function.update_self, Function.update_self]
    refine (bondDeviation_le_of_apply_eq_expChart_mul (g := 1) (X := B b) ?_).trans ?_
    · rw [one_smul]
      rfl
    · rw [abs_one, one_mul]
      exact ENNReal.ofReal_le_ofReal (hB b)

/-! ### The minimality at the critical solution -/

/-- **The moved critical solution is minimal for the moved data** (Core
`prop:action-fluctuation`, "The minimiser", `thm:critical`(iii), `eq:moved-minimiser`): at numbers
at which `thm:minimiser` holds for the old sequence `D.truncate n`, let `U` have the data `V_o`
(`V` with `M^n(U)` on the layer `n`), and let a real move `B'` of the layer `n`, `‖B'‖_∞ < log 2`,
vanish at the bonds whose first end is outside `Ω_n` (in the Core `B'` lives on `𝖻(𝒪)`), with
regular moved data `e^{iB'}V_o` (`oldMovedData`).  For a critical ball of the regularity
`a ≥ ‖B'‖_∞` at `U` on the old sequence regarded with a block size `L^w`, `w ≤ e`, whose real
moves land in `𝔘(a₀)`, `0 ≤ a₀ ≤ a^v_0, c₂`, the configuration `e^{ia₀𝓗(𝔟)}U` is, up to a gauge
transformation, minimal for the old sequence and the moved data; `𝓗(𝔟)` is the critical solution at
the rows `𝔟 = a_n⁻¹B'` of the chart (`Lattices.SeqDom.localisationRows`).

The rows are the constraint field of the moved data (`Lattices.SeqDom.constraints_of_move`); the
ball gives a critical configuration in `𝔘(a₀)` with these data up to a gauge transformation
(`CriticalBall.nearby`), which is minimal (`MinimalOrbit.isMinimal_gauge_move_of_criticalField`).
The sequence of the ball differs from the old sequence in its block size and separation only, which
the constraints and the criticality do not read. -/
theorem _root_.CoreLean.WilsonLoop.MinimalOrbit.exists_isMinimal_spacingMove_criticalSolution
    (hold : MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hn : n ≤ S.k) (ha₁ : 0 ≤ a₁v) {U : GField G S.size}
    (hU : layerData (D.truncate n).toSeqDom (U.toConfig.cast (D.truncate n).size_eq_N0) =
      Data.toLayer (D.truncate n) (Function.update V n (fieldAverage S hr n hn U)))
    {B : Fin 4 × Site (S.cellNum n) → LieSpace hG}
    (hV : IsRegularData hr (D.truncate n) univ (oldMovedData hr hG n hn V U B) a₁v)
    (hB : ‖fun c ↦ LieSpace.toLieC hG (B c)‖ < Real.log 2)
    (hsupp : ∀ b, (S.cells n hn).centre b.2 ∉ D.Ω n → B b = 0)
    {w : ℕ} (hw : w ≤ e) {T : SeqDom} (hT : T = ((D.truncate n).reblock w hw).toSeqDom)
    (hs : S.size = SequenceAverages.N0 T) (hl : nn (hS T) T.mT T.k n = S.cellNum n)
    {U' : Config N (SequenceAverages.N0 T)} (hU' : U' = U.toConfig.cast hs)
    {a₀ a : ℝ} (ha₀ : 0 ≤ a₀) (ha₀v : a₀ ≤ a₀v) (ha₀c : a₀ ≤ regAvgSmallConst G r S.L)
    (A : CriticalBall T hG U' a₀ a) (ha : ‖fun c ↦ LieSpace.toLieC hG (B c)‖ ≤ a) :
    ∃ (hH : ∀ μ x, Form1.cast hs.symm (retainedCriticalSolution A.d fun c ↦
        T.localisationRows hG hl univ (lieCBondForm hG _ fun c ↦ LieSpace.toLieC hG (B c))
          c.val) μ x ∈ G.lie) (u : Site S.size → G.carrier),
      IsMinimal hr (D.truncate n) univ hG a₀v (oldMovedData hr hG n hn V U B)
        (restrict univ (U.spacingMove hH u)) := by
  subst hT hU'
  have hU' : layerData ((D.truncate n).reblock w hw).toSeqDom (U.toConfig.cast hs) =
      Data.toLayer (D.truncate n) (Function.update V n (fieldAverage S hr n hn U)) := hU
  set Bm := lieCBondForm hG (S.cellNum n) fun c ↦ LieSpace.toLieC hG (B c) with hBm
  have hBl : ∀ μ x, Bm μ x ∈ G.lie := fun μ x ↦ by
    rw [hBm, lieCBondForm_apply, LieSpace.coe_toLieC]
    exact LieSpace.val_mem _
  -- the rows of the move are the constraint field of the moved data
  have hcon := SeqDom.constraints_of_move (T := ((D.truncate n).reblock w hw).toSeqDom)
    (V := (oldMovedData hr hG n hn V U B).toLayer (D.truncate n)) (U := U.toConfig.cast hs)
    (fun j hj ↦ ?hΩ) hn hG hl univ hBl ((norm_lieCBondForm _).trans_lt hB) (fun c hc hrow ↦ ?hE)
    (fun c hc ↦ ?hlt) (fun c hc ↦ ?heq)
  case hΩ =>
    change S.toTorus ((D.truncate n).Ω j) = ∅
    rw [D.truncate_Ω_of_lt hj, Scales.toTorus_empty]
  case hE =>
    -- the first end of a bond of the layer `n` is the centre of its bond of `T^{(n)}`
    have hB0 : B ((c.levelBond hl).1, (c.levelBond hl).2) = 0 := by
      refine hsupp _ fun hmem ↦ hrow ⟨hc, ?_, mem_univ _⟩
      have hy : c.val.2.1 ∈ ((D.truncate n).reblock w hw).toSeqDom.TL c.scale := c.property.2.1
      rw [hc] at hy
      rw [← ((D.truncate n).reblock w hw).emb_centre_crd hn hy]
      change S.emb _ ∈ S.toTorus ((D.truncate n).Ω n)
      rw [Scales.emb_mem_toTorus, D.truncate_Ω_of_le le_rfl]
      exact hmem
    rw [hBm, lieCBondForm_apply, hB0, map_zero]
    rfl
  case hlt =>
    rw [hU']
    obtain ⟨⟨j, y, μ⟩, hc'⟩ := c
    change j < n at hc
    dsimp only [Data.toLayer, oldMovedData, LBond.scale]
    rw [Function.update_of_ne hc.ne, Function.update_of_ne hc.ne]
  case heq =>
    rw [hU']
    obtain ⟨⟨j, y, μ⟩, hc'⟩ := c
    change j = n at hc
    subst hc
    dsimp only [Data.toLayer, oldMovedData, LBond.scale]
    rw [Function.update_self, Function.update_self]
    rfl
  -- the critical ball at the rows: a critical configuration in `𝔘(a₀)` with the moved data
  obtain ⟨hdef, hrows⟩ := hcon
  have hnear := A.nearby _ (fun c ↦ Data.toLayer_mem (D.truncate n) _ c) hdef
  dsimp only at hnear
  rw [hrows] at hnear
  obtain ⟨hm, u, hu, hcrit, hfib, hreg⟩ := hnear <| Real.sSup_le (fun _ ⟨c, hc⟩ ↦ hc ▸
    (ac_mul_norm_localisationRows_le_of_mem_lieC (fun μ x ↦ G.lie_subset_lieC (hBl μ x)) c).trans
      ((norm_lieCBondForm _).trans_le ha)) ((norm_nonneg _).trans ha)
  have hHf := Form1.cast_apply_mem hs.symm hm
  refine ⟨hHf, fun y ↦ ⟨u (y.cast (D.truncate n).size_eq_N0), hu _⟩, ?_⟩
  -- it is minimal (`thm:minimiser`(ii))
  refine hold.isMinimal_gauge_move_of_criticalField hRM ha₁ le_rfl hV U hHf hu ha₀ ha₀v ha₀c
    ?_ ?_ ?_ <;> rw [Form1.cast_cast]
  · exact hfib
  · exact hreg
  · exact hcrit

end DomainSeq

/-! ### The critical solution at the rows of a move -/

namespace LocalisationChart

variable [NeZero N] {S : Scales} {e n : ℕ} {hn : n ≤ S.k} {g : CubeGrid S.size}
  {E : Finset (Fin 4 × Site (S.cellNum n))} {κ : ℝ} {X : LocalisationChart S e hn g hG κ E}

variable (X) in
/-- **The rows of a function on the bonds with values in `𝔤^c`, read on the bonds of the critical
solution**: the constraint field `𝔟 = a_n⁻¹B'` of the chart (`Lattices.SeqDom.localisationRows`)
at the form of `B'` (`lieCBondForm`), a complex continuous linear map. -/
def bondRows : (Fin 4 × Site (S.cellNum n) → G.lieCSubmodule hG) →L[ℂ]
    (BlockFormDirichlet.retainedLayerBonds X.T Set.univ → Matrix (Fin N) (Fin N) ℂ) :=
  .pi fun c ↦ (ContinuousLinearMap.proj c.val).comp
    ((X.T.localisationRows hG X.layer_eq E).comp (lieCBondForm hG _))

@[simp]
theorem bondRows_apply (B : Fin 4 × Site (S.cellNum n) → G.lieCSubmodule hG)
    (c : BlockFormDirichlet.retainedLayerBonds X.T Set.univ) :
    X.bondRows B c = X.T.localisationRows hG X.layer_eq E (lieCBondForm hG _ B) c.val :=
  rfl

/-- **The critical solution at the rows of a move is holomorphic on the ball of the critical
ball** (Core `thm:critical`(iii), `prop:action-fluctuation`): for a critical ball of the
regularity `a` at a configuration of the sequence of a chart, the map `B' ↦ 𝓗(𝔟)`, `𝔟` the rows of
`B'`
(`bondRows`), is holomorphic at every `B'` with values in `𝔤^c` and `‖B'‖_∞ ≤ a`: the layer norm of
the rows is at most `‖B'‖_∞` (`LocalisationChart.layerNorm_rows_le`). -/
theorem analyticAt_criticalSolution_bondRows {U : Config N (SequenceAverages.N0 X.T)}
    {a₀ a : ℝ} (A : CriticalBall X.T hG U a₀ a)
    {B : Fin 4 × Site (S.cellNum n) → G.lieCSubmodule hG} (hB : ‖B‖ ≤ a) :
    AnalyticAt ℂ (fun B ↦ retainedCriticalSolution A.d (X.bondRows B)) B := by
  have ha := A.analytic (X.T.localisationRows hG X.layer_eq E (lieCBondForm hG _ B))
    (localisationRows_mem hG _ E _) ((X.layerNorm_rows_le fun μ x ↦ (B (μ, x)).2).trans
      ((norm_lieCBondForm B).trans_le hB))
  exact ha.comp (X.bondRows.analyticAt B)

end LocalisationChart

end CoreLean.WilsonLoop
