module

public import CoreLean.WilsonLoop.Core.CubeAction
public import CoreLean.WilsonLoop.Core.LayerPotentials
public import CoreLean.WilsonLoop.Core.LieCBondForm
public import CoreLean.WilsonLoop.Core.LieFormComplex
public import CoreLean.WilsonLoop.Core.LocalisationChartField
public import CoreLean.WilsonLoop.Core.LocalisationFieldSMul
public import CoreLean.WilsonLoop.Core.LocalisationGridRows
public import CoreLean.WilsonLoop.Core.LocalisationNumbers
public import CoreLean.WilsonLoop.Core.PhiBoxLayers
public import CoreLean.WilsonLoop.Core.StepActionChange
public import CoreLean.WilsonLoop.Core.StepCriticalBall
public import CoreLean.WilsonLoop.Core.StepMoveBprime
public import CoreLean.WilsonLoop.Core.StepMoveComplex
public import CoreLean.WilsonLoop.Core.StepMoveReach
public import CoreLean.WilsonLoop.Core.StepCriticalMoveField
public import CoreLean.WilsonLoop.Core.StepSettingChart
public import CoreLean.WilsonLoop.Core.TorusComparison

/-!
# What the parameters ask of the chart of a step

A chart of the field with parameters (`LocalisationChart`, Core `prop:parameter-field`,
`lem:step-field`) on the grid of a general old sequence of a step carries a field of the
localisation expansion ([WL] `sec:localisation-expansion`, `LocalisationChart.toLocalisationField`).
This file states what the proof of Core `lem:remainder-local` ("The parameters") asks further of
it, at the chart of a step at its background `U_{n+1}` with the selection of all bonds of
`T^{(n)}`: the locality in the moves of the fluctuation, the field at the parameters one as a field
of the moves of `prop:action-fluctuation`, and the bound of the action of the cubes.  These three
are the branches of `DomainSeq.exists_stepParamField_of_localisationChart`; the first and the
third are proved, and the second is reduced to the critical solution of `thm:critical`.  The
second and the third are on `a_n⁻¹` times the field of the chart, which is `𝓗_n` in the units of
the fine lattice, the units of the moves `e^{ia₀𝓗}`.

## Main statements

* `LocalisationChart.field_eq_of_stepMoveReads`: the locality in the moves (the end of "The
  parameters"), from the margin of `Z(σ)` in `Y(σ)` (`StepMoveReach`).
* `DomainSeq.exists_isStepMoveField_localisationChart`: the field at the parameters one is a field
  of the moves (`prop:action-fluctuation`, the proof of `lem:remainder-local`(i)), for constants of
  the walks with critical balls: the chart has a critical ball at the background
  (`DomainSeq.IsStepSetting.nonempty_criticalBall`) and its field at one is the critical solution
  (`LocalisationChart.AtBackground.field_one`), which is a field of the moves
  (`DomainSeq.IsStepSetting.exists_isStepMoveField_criticalSolution`, proved except at the moves
  which do not vanish at the bonds of the layer `n` with first end outside `Ω_n`, where it is false
  on an old sequence which is not full; the moves of the Core live on `𝖻(𝒪)`).
* `DomainSeq.exists_norm_phiBox_localisationChart_le`: the bound `C'M⁴ #(Y)` of the action of the
  cubes ("The parameters"), from the bound of the action of a weight at a field bounded in the
  units of the layers (`WalkFamilies.norm_phiBox_le_card_mul_of_regularField`).

## Implementation notes

* **The critical balls.**  The field at one is identified with the critical solution of a critical
  ball at the sequence of the chart, which has the block exponent `w` of the walks.  Upstream's
  uniform critical balls (`exists_criticalBall`, from `retained_background_common_starting_chart`)
  exist at an exponent which they choose above any cutoff, not at every large exponent, so the
  statement on the field at one is for constants of the walks whose exponent carries such balls
  (`HasCriticalBalls`); `LocalisationWalkConstants.exists_supplies_and_localisationChart` chooses
  them so.
* **The constant of the field.**  The chart bounds the field in the units `a_j` of the layer of a
  site, `a_j ‖𝐇(s, B')(x)‖ ≤ a_n C_𝐇 ‖B'‖`
  (`LocalisationChart.vectorBlockSpacing_mul_norm_field_apply_le`); with `a_j ≥ a_0` this gives
  the constant `L^n C_𝐇` (`LocalisationChart.norm_field_le`), and the field of the step, `a_n⁻¹`
  times that of the chart (`LocalisationField.constSMul`), is built with
  `a_n⁻¹ L^n C_𝐇 = L^k C_𝐇`.  On a full sequence (the steps of a label, at `n = k`, `a_k = 1`)
  the units are those of the step and the constant is `C_𝐇` (`StepLocalisationChart`).  The
  predicate `DomainSeq.IsStepParamField` does not read the constant.  The bound of the action
  does not go through it: it uses the decay `ω^{n - j - 1}` of
  `LocalisationChart.yNorm_increment_le` across the layers, which with `ωL⁸ ≤ 1` makes each site
  of the layer `j` cost at most `(a₀/a_n)⁴L¹²` times the field.
* **The selection.**  The chart of the step is taken with the selection of all bonds of `T^{(n)}`:
  the moves of the fluctuation are forms on all of `T^{(n)}`, and the old sequence reads at the
  layer `n` exactly the bonds of its layer.
* **The uniformity.**  The two statements on the step quantify as `exists_stepParamField`: the
  block size, the radius `c e^{-112κ₁}` and the constant `C'` are chosen before the step.

## References

* Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `prop:parameter-field`(iii), (iv),
  `lem:step-field`(i), `prop:action-fluctuation`, the proof of `lem:remainder-local`
  ("The parameters").
* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `sec:localisation-expansion` (a)–(c).
-/

@[expose] public section

open Finset Metric

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

/-! ### The chart of a step: what the parameters ask of it -/

section StepChart

variable [NeZero N] {G : GaugeGroup N} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} [NeZero R] {hG : G.LieInput} {κ ε : ℝ}

/-- **The field of a chart of a step reads the moves at the bonds whose move reads the
fluctuation inside the cubes of its parameters** (Balaban Core `prop:parameter-field`(iv) and the
end of the proof of `lem:remainder-local`, "The parameters"): for the chart of the field with
parameters on the grid of the old sequence of a step (`StepLocalisationGrid.ofDomainSeq`), with
any selection of bonds of `T^{(n)}` (the step takes all of them), at parameters `s` vanishing
outside a union `Y` of cubes of `π_n`, the field `𝐇(s, B')` reads `B'` only at the bonds `c` of
`T^{(n)}` at which the move of the fluctuation reads the fluctuation on the bonds of `Y`
(`DomainSeq.stepMoveReads`).  In the Core
the field reads the constraint field `𝔟` at the bonds whose first end lies in `Z(σ)`, at a distance
`5M_w a_n` from the complement of `Y(σ)`, and the move reads the fluctuation within `2La_n` of
the bond.  The statement holds for every chart on the old sequence of `D`, without the setting of
the step: the index `hR` of the grid of the walks (`GridDirichlet`) gives `R_w ≥ 12L` and
reblocking keeps `R_w M_w = RM` (`retainedBaseReblock_R_mul_pow_mM`), so the separation
`RMa_n ≥ 12LM_w a_n` of `D` rules out walk cubes of an index below `n` near `𝒪` (Core l. 11313),
and `M_w ≥ 12` forces `w ≥ 1`, so `M_w = L^w ≥ L` and the margin `5M_w a_n ≥ 5La_n` of `Z(σ)`
exceeds the reach `2La_n` of the move
(`StepLocalisationGrid.mem_ySigma_of_mem_stepMoveReads`,
`LocalisationChart.field_eq_of_eqOn_zSigma`).
-/
theorem LocalisationChart.field_eq_of_stepMoveReads {D : DomainSeq S e he R} {n w : ℕ}
    (hn : n + 1 ≤ S.k) (hw : w ≤ e)
    {E : Finset (Fin 4 × Site (S.cellNum n))}
    (X : LocalisationChart S e (by omega) (S.grid (e + n) (by omega)) hG κ E)
    (hX : X.toStepLocalisationGrid = StepLocalisationGrid.ofDomainSeq D (by omega) hw (by omega))
    (hradius : Real.exp (112 * κ) * (Real.sqrt N * ε) ≤ X.c₁₂)
    (Y : Finset (S.grid (e + n) (by omega)).Idx) {s : (S.grid (e + n) (by omega)).Idx → ℂ}
    (hs : ‖s‖ < Real.exp κ) (hsY : ∀ i ∉ Y, s i = 0) {B₁ B₂ : Form1 N (S.cellNum n)}
    (hB₁ : ‖B₁‖ < ε) (hB₂ : ‖B₂‖ < ε)
    (h : ∀ c, D.stepMoveReads n hn c ⊆ ((D.stepFluctGeometry n hn).bondsIn Y : Set _) →
      B₁ c.1 c.2 = B₂ c.1 c.2) :
    X.field s B₁ = X.field s B₂ := by
  -- the field reads the rows of `Z(σ)` only, and the move at such a row reads bonds of `Y`
  refine X.field_eq_of_eqOn_zSigma hradius hs hB₁ hB₂ hsY fun b hb hz ↦ h _ fun β hβ ↦ ?_
  obtain ⟨h₁, h₂⟩ := StepLocalisationGrid.mem_ySigma_of_mem_stepMoveReads hn hw hX X.hD hb.1 hz hβ
  rw [X.mem_ySigma_centresIn_iff, Site.cast_symm_cast] at h₁ h₂
  rw [Finset.mem_coe, FluctuationGeometry.mem_bondsIn]
  intro i hi
  rw [DomainSeq.stepFluctGeometry, FluctuationGeometry.comapBonds_endCubes, Function.comp_apply,
    Scales.stepGeometry_eq_fluctuationGeometry, Scales.mem_endCubes_fluctuationGeometry] at hi
  rcases hi with rfl | rfl
  · exact h₁
  · exact h₂

/-- **The units of the layers of a chart of a step are the spacings `a_j`**: the old sequence of
the step has the scale factor and the order of `S`, so the spacing `sp` of its layer `j` is the
spacing `a_j` of the scales.  At `j = n` it is the unit with which the chart writes its field in
the units of the step (`LocalisationChart.field`), at `j = 0` the fine spacing `a₀`. -/
theorem LocalisationChart.sp_eq_spacing_of_eq_ofDomainSeq {D : DomainSeq S e he R} {n w : ℕ}
    (hn : n + 1 ≤ S.k) (hw : w ≤ e) {E : Finset (Fin 4 × Site (S.cellNum n))}
    (X : LocalisationChart S e (by omega) (S.grid (e + n) (by omega)) hG κ E)
    (hX : X.toStepLocalisationGrid =
      StepLocalisationGrid.ofDomainSeq D (by omega) hw (by omega)) (j : ℕ) :
    Lattices.sp X.T.L X.T.k j = S.spacing j := by
  rw [show X.T = _ from congrArg StepLocalisationGrid.T hX]
  exact S.sp_eq_spacing j

/-- `a_n⁻¹` times the unit of the layer `n` of a chart of a step is one: `a_n⁻¹` times the field of
the chart (`LocalisationChart.field`, `a_n(𝓗_n(s; 𝔟) - 𝓗_n(s; 0))`) is the difference of the two
solutions, in the units of the fine lattice. -/
theorem LocalisationChart.inv_spacing_mul_sp_eq_one {D : DomainSeq S e he R} {n w : ℕ}
    (hn : n + 1 ≤ S.k) (hw : w ≤ e) {E : Finset (Fin 4 × Site (S.cellNum n))}
    (X : LocalisationChart S e (by omega) (S.grid (e + n) (by omega)) hG κ E)
    (hX : X.toStepLocalisationGrid =
      StepLocalisationGrid.ofDomainSeq D (by omega) hw (by omega)) :
    (((S.spacing n)⁻¹ : ℝ) : ℂ) * (Lattices.sp X.T.L X.T.k n : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, X.sp_eq_spacing_of_eq_ofDomainSeq hn hw hX,
    inv_mul_cancel₀ (S.spacing_pos n).ne', Complex.ofReal_one]

/-- **The radius of a chart at a background for the forms `‖B'‖ < c e^{-112κ}`** (Core
`prop:parameter-field`, `lem:step-field`): at a background the chart has the radius coefficient
`c₁₂` of the constants of the walks, so the forms of norm below `c e^{-112κ}` with `c √N ≤ c₁₂`
are in its radius (the hypothesis `hradius` of `LocalisationChart`). -/
theorem LocalisationChart.AtBackground.exp_mul_sqrt_mul_le_c₁₂ {n : ℕ} {hn : n ≤ S.k}
    {g : CubeGrid S.size} {E : Finset (Fin 4 × Site (S.cellNum n))}
    {X : LocalisationChart S e hn g hG κ E} {L : ℕ} {W : LocalisationWalkConstants L}
    {U : Config N S.size} (hat : X.AtBackground W U) {c : ℝ}
    (hc : c ≤ W.c₁₂ / Real.sqrt N) (κ' : ℝ) :
    Real.exp (112 * κ') * (Real.sqrt N * (c * Real.exp (-(112 * κ')))) ≤ X.c₁₂ := by
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  have h : Real.exp (112 * κ') * (Real.sqrt N * (c * Real.exp (-(112 * κ')))) =
      Real.sqrt N * c := by
    calc _ = Real.sqrt N * c * (Real.exp (112 * κ') * Real.exp (-(112 * κ'))) := by ring
      _ = _ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [h, hat.radius]
  exact (mul_le_mul_of_nonneg_left hc hN.le).trans_eq (mul_div_cancel₀ _ hN.ne')

end StepChart

namespace DomainSeq

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The critical solution at the constraint field of the moves is a field of the moves** (Balaban
Core `prop:action-fluctuation`, `thm:critical`(iii), `thm:background-field`(ii)–(iv), and the proof
of `lem:remainder-local`(i): "at `s = 1` the field is `𝓗_n(𝔟)`"): in the setting of a step of the
order `n` with `L ≤ M_c`, in which `thm:minimiser` holds for the old sequence, with
`4 max(B₃, 1) ε₁ ≤ a^v_1` and `max(B₃, 0) ε₁ ≤ c₂` (`regAvgSmallConst`), for a chart with the
selection of all bonds of `T^{(n)}` on the grid of the old sequence
(`StepLocalisationGrid.ofDomainSeq`) at the background `U_{n+1}` of the mean rule, and a critical
ball `A` at its quadruple whose real moves land in `𝔘(a₀)`, `0 < a₀ ≤ a^v_0, c₂`, the map
`B' ↦ 𝓗(𝔟)`, `𝓗 = retainedCriticalSolution` of `A` at the constraint field `𝔟 = a_n⁻¹B'` of the
old sequence (`Lattices.SeqDom.localisationRows`), is a field of the moves of
`prop:action-fluctuation` (`IsStepMoveField`, with some constants `B₆`, `δ`) on the polydisc
`‖B'‖_∞ < a₈`, for `16 a₈ ≤ a^v_1`, `a₈ ≤ log 2` and `a₈ ≤ a`.  The critical solution is in the
units of the fine lattice: the moves of `thm:critical` are `e^{ia₀𝓗}`.

Proved except for the minimality at a real move which does not vanish at a bond of the layer `n`
whose first end lies outside `Ω_n`, which is false when the old sequence is not full (a remaining
`sorry`).  The holomorphy is that of the critical solution
(`LocalisationChart.analyticAt_criticalSolution_bondRows`), the bound holds with the rate `δ = 0`
(`DomainSeq.exists_norm_le_of_forall_analyticAt`), the moved data are regular
(`DomainSeq.IsStepSetting.isRegularData_oldMovedData`), and at a move which vanishes off the bonds
with first end in `Ω_n` the moved critical solution is minimal
(`MinimalOrbit.exists_isMinimal_spacingMove_criticalSolution`).  At a bond of the layer `n` of the
old sequence with its first end outside `Ω_n` and its second end in `Ω_n` the rows of the chart
vanish (`LBond.IsLevelRow`), so `𝓗` does not read the move there, while the moved data
`oldMovedData` move the datum of that bond: the configuration `e^{ia₀𝓗(B')}U_{n+1}` has the data of
`B'` with that value set to `0`, and is not in the fibre of the moved data.  The Core's moves `B'`
live on `𝖻(𝒪)`, whose first ends lie in `Ω_n` (`DomainSeq.centre_mem_Ω_of_mem_bondsMeeting`); the
field of the moves (`IsStepMoveField.isMinimal`) asks the minimality at every move.  Tentative:
`IsStepMoveField.isMinimal` is to be asked at the moves on those bonds only. -/
theorem IsStepSetting.exists_isStepMoveField_criticalSolution [ConnectedSpace G.carrier]
    {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {S : Scales} {e : ℕ} {he : e ≤ S.mT}
    {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {a₀v a₁v B₃ ε₁ : ℝ} {Mc n : ℕ} {V : Data G S}
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hn : n + 1 ≤ S.k)
    (hold : MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃)
    (hε : 4 * (max B₃ 1 * ε₁) ≤ a₁v) (hc : max B₃ 0 * ε₁ ≤ regAvgSmallConst G r S.L)
    {a₀ a a₈ : ℝ} (ha₀ : 0 < a₀) (ha₀v : a₀ ≤ a₀v)
    (ha₀c : a₀ ≤ regAvgSmallConst G r S.L) (h16 : 16 * a₈ ≤ a₁v) (hlog : a₈ ≤ Real.log 2)
    (ha : a₈ ≤ a) {w : ℕ} (hw : w ≤ e) {κ : ℝ}
    {X : LocalisationChart S e (by omega) (S.grid (e + n) (by omega)) hG κ univ}
    (hX : X.toStepLocalisationGrid = StepLocalisationGrid.ofDomainSeq D (by omega) hw (by omega))
    {L : ℕ} {W : LocalisationWalkConstants L}
    (hat : X.AtBackground W (D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V))
    (A : CriticalBall X.T hG (WalkFamilies.Quad.move (S := X.T) X.U X.v).U a₀ a) :
    ∃ B₆ δ : ℝ, D.IsStepMoveField hr hG a₀v a₁v n (by omega) V
      (stepBackgroundField hr D univ hG (TransportRule.mean S hr hG) a₀v a₁v V) a₈ B₆ δ
      (fun B ↦ Form1.cast X.size_eq.symm (WalkLocal.retainedCriticalSolution A.d
        (fun b ↦ X.T.localisationRows hG X.layer_eq univ (lieCBondForm hG _ B) b.val))) := by
  set U := stepBackgroundField hr D univ hG (TransportRule.mean S hr hG) a₀v a₁v V
  have hRM := hset.two_mul_L_le hLMc
  have hε0 := hset.nonneg
  have hB₃ : max B₃ 0 * ε₁ ≤ max B₃ 1 * ε₁ :=
    mul_le_mul_of_nonneg_right (max_le_max_left _ zero_le_one) hε0
  have hε₁ : ε₁ ≤ a₁v := by nlinarith [le_max_right B₃ 1]
  have ha₁ : 0 ≤ a₁v := hε0.trans hε₁
  -- the field and its holomorphy on the closed polydisc of the ball
  have han : ∀ B : Fin 4 × Site (S.cellNum n) → G.lieCSubmodule hG, ‖B‖ ≤ a →
      AnalyticAt ℂ (fun B ↦ Form1.cast X.size_eq.symm (WalkLocal.retainedCriticalSolution A.d
        (X.bondRows B))) B := fun B hB ↦
    ((Form1.castₗ (N := N) X.size_eq.symm).toContinuousLinearMap.analyticAt _).comp
      (X.analyticAt_criticalSolution_bondRows A hB)
  have h0 : Form1.cast X.size_eq.symm (WalkLocal.retainedCriticalSolution A.d (X.bondRows 0)) =
      0 := by
    rw [map_zero, A.zero, ← Form1.castₗ_apply, map_zero]
  obtain ⟨B₆, -, hB₆⟩ := D.exists_norm_le_of_forall_analyticAt
    (fun B hB ↦ han B ((mem_closedBall_zero_iff.1 hB).trans ha)) h0 (by omega) U
  -- the moved data are regular
  have hreg : ∀ B : Fin 4 × Site (S.cellNum n) → LieSpace hG,
      (fun c ↦ LieSpace.toLieC hG (B c)) ∈ ball 0 a₈ →
        IsRegularData hr (D.truncate n) univ (oldMovedData hr hG n (by omega) V U B) a₁v := by
    intro B hB
    refine (hset.isRegularData_oldMovedData hLMc (by omega) hε₁ hc _ (norm_nonneg _) fun b ↦
      (LieSpace.norm_toLieC (B b)).symm.trans_le
        (norm_le_pi_norm (fun c ↦ LieSpace.toLieC hG (B c)) b)).mono ?_
    have := mem_ball_zero_iff.1 hB
    have : max ε₁ (2 * (max B₃ 0 * ε₁)) ≤ 3 / 4 * a₁v :=
      max_le (by nlinarith [le_max_right B₃ 1]) (by linarith)
    linarith
  refine ⟨B₆, 0, fun B hB ↦ han B ((mem_ball_zero_iff.1 hB).le.trans ha), h0, hB₆, hreg,
    fun B hB ↦ ?_⟩
  -- the moved critical solution is minimal, at the moves which vanish off the rows
  by_cases hsupp : ∀ b, (S.cells n (by omega)).centre b.2 ∉ D.Ω n → B b = 0
  · have hBa := mem_ball_zero_iff.1 hB
    have hU := ((isCritical_restrict_univ_iff hr hRM hG hset.max_mul_nonneg hc U).1
      (hset.isCritical_truncate_update hRM (by omega) hε₁
        (hset.isMinimal_stepBackgroundField hLMc hε₁ _))).1.2
    exact hold.exists_isMinimal_spacingMove_criticalSolution hRM (by omega) ha₁ hU (hreg B hB)
      (hBa.trans_le hlog) hsupp hw
      ((congrArg StepLocalisationGrid.T hX).trans (D.walkSeq_eq_truncate_reblock n hw))
      X.size_eq X.layer_eq (by rw [hat.quad]; rfl) ha₀.le ha₀v ha₀c A (hBa.le.trans ha)
  · -- false at a move on a bond with its first end outside `Ω_n` (see the docstring)
    sorry

/-- **The field of the chart of a step at the parameters one is a field of the moves** (Balaban
Core `prop:action-fluctuation` and the proof of `lem:remainder-local`(i): at `s = 1` the field is
`𝓗_n(𝔟)`, `𝓗_n(0) = 0` since `U_{n+1}` is critical, `thm:critical`(iii)): for constants `W` of the
walks whose block exponent carries a uniform family of critical balls (`HasCriticalBalls`, as the
constants of `LocalisationWalkConstants.exists_supplies_and_localisationChart` do) there is a block
size `M_*(κ₁)` such that for the logarithm radius `r_G` and the numbers `a^v_0, a^v_1, B₃` of
`thm:minimiser` there is `c > 0` with the following property, for every `κ₁ ≥ 1` and every block
size `M = L^e ≥ M_*(κ₁)`, with a bound `ε₀ > 0` on `ε₁`.  In the setting of a step of the order
`n` with `ε₁ ≤ ε₀`, in which `thm:minimiser` holds for the old sequence, a chart of `W` with the
selection of all bonds of `T^{(n)}` on the grid of the old sequence at the background `U_{n+1}` of
the mean rule has, at `s = 1`, a field of the moves on the polydisc `‖B'‖_∞ < c e^{-112κ₁}`
(`IsStepMoveField`, with some constants `B₆`, `δ`): holomorphic, zero at zero, decaying away from
the moved bonds, and with `e^{ia₀𝐇(1, B')}U_{n+1}` minimal, up to a gauge transformation, for the
old sequence and the moved data at real `B'`.  The field of the moves is `𝓗_n(1; 𝔟)`, in the units
of the fine lattice: the chart writes it in the units of the step, `a_n 𝓗_n`
(`LocalisationChart.field`), so the statement is on `a_n⁻¹` times the field of the chart.

The background is regular and critical for the old sequence, so the chart has a critical ball at
its quadruple (`DomainSeq.IsStepSetting.nonempty_criticalBall`); on the polydisc the field at one
is `a_n` times the critical solution of the ball (`LocalisationChart.AtBackground.field_one`), which
is a field of the moves (`IsStepSetting.exists_isStepMoveField_criticalSolution`, except at the
moves off the rows of the chart, see there). -/
theorem exists_isStepMoveField_localisationChart [ConnectedSpace G.carrier] (hG : G.LieInput)
    {L : ℕ} (hL : 28 ≤ L) (W : LocalisationWalkConstants L) {ρ : ℝ}
    (hs : HasCriticalBalls hG L W.w ρ) :
    ∃ Mstar : ℝ → ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r) (a₀v a₁v B₃ : ℝ), 0 < a₀v → 0 < a₁v →
      ∃ c > (0 : ℝ), ∀ κ₁ : ℝ, 1 ≤ κ₁ → ∀ e : ℕ, Mstar κ₁ ≤ L ^ e → ∃ ε₀ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L → ∀ {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
        {n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ (Mstar κ₁) n V ε₁ →
        MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃ → ε₁ ≤ ε₀ →
        ∀ (hw : W.w ≤ e)
          (X : LocalisationChart S e (by omega) (S.grid (e + n) (by omega)) hG κ₁ univ),
          X.toStepLocalisationGrid =
            StepLocalisationGrid.ofDomainSeq D (by omega) hw (by omega) →
          X.AtBackground W (D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V) →
          ∃ B₆ δ : ℝ, D.IsStepMoveField hr hG a₀v a₁v n (by omega) V
            (stepBackgroundField hr D univ hG (TransportRule.mean S hr hG) a₀v a₁v V)
            (c * Real.exp (-(112 * κ₁))) B₆ δ
            (fun B ↦ (((S.spacing n)⁻¹ : ℝ) : ℂ) •
              X.field 1 (lieCBondForm hG _ B)) := by
  -- the block size: above `L`, `L^{w+1}` (so `w < e`) and `ρ` (the separation of the balls)
  refine ⟨fun _ ↦ max L (max (L ^ (W.w + 1)) ⌈ρ⌉₊), fun {r} hr a₀v a₁v B₃ h₀ h₁ ↦ ?_⟩
  -- the regularity of the critical balls, below `a^v_0` and the threshold `c₂` of the classes
  have hc₂ := regAvgSmallConst_pos G hr.pos (show 0 < L by omega)
  obtain ⟨a, ha, ball⟩ := hs (min a₀v (regAvgSmallConst G r L)) (lt_min h₀ hc₂)
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  set c := min (min (W.c₁₂ / Real.sqrt N) a) (min (Real.log 2) (a₁v / 16)) with hc
  have hc0 : 0 < c := lt_min (lt_min (div_pos W.c₁₂_pos hN) ha)
    (lt_min (Real.log_pos (by norm_num)) (by positivity))
  refine ⟨c, hc0, fun κ₁ hκ₁ e he ↦ ?_⟩
  have hB : 0 < max B₃ 0 + 1 := by positivity
  refine ⟨min a₁v (min a (min (a₁v / 4) (regAvgSmallConst G r L))) / (max B₃ 0 + 1),
    by positivity, fun {S} hSL {he'} {R} _ {D} {n} hn {V} {ε₁} hset hold hε hw X hX hat ↦ ?_⟩
  -- the numbers of the step
  have h1 := (le_div_iff₀ hB).1 hε
  have hε₀ : max B₃ 0 * ε₁ ≤ min a₁v (min a (min (a₁v / 4) (regAvgSmallConst G r L))) := by
    nlinarith [le_max_right B₃ 0, hset.nonneg]
  have hε₁ : ε₁ ≤ a₁v := by
    nlinarith [le_max_right B₃ 0, hset.nonneg,
      min_le_left a₁v (min a (min (a₁v / 4) (regAvgSmallConst G r L)))]
  have hε₄ : 4 * (max B₃ 1 * ε₁) ≤ a₁v := by
    have hm : max B₃ 1 ≤ max B₃ 0 + 1 := max_le (by linarith [le_max_left B₃ 0]) (by
      linarith [le_max_right B₃ 0])
    have h4 : min a₁v (min a (min (a₁v / 4) (regAvgSmallConst G r L))) ≤ a₁v / 4 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    nlinarith [hset.nonneg]
  have hεc : max B₃ 0 * ε₁ ≤ regAvgSmallConst G r S.L := by
    rw [hSL]
    exact hε₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hLMc : S.L ≤ max L (max (L ^ (W.w + 1)) ⌈ρ⌉₊) := hSL.le.trans (le_max_left _ _)
  have hL1 : 1 < L := by omega
  have hwe : W.w < e := Nat.succ_le_iff.1 <| (Nat.pow_le_pow_iff_right hL1).1
    (((le_max_left _ _).trans (le_max_right _ _)).trans he)
  have h10 : 10 * S.L ^ W.w < S.L ^ S.mT := by
    rw [hSL]
    calc 10 * L ^ W.w < L * L ^ W.w := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = L ^ (W.w + 1) := (pow_succ' _ _).symm
      _ ≤ L ^ S.mT := Nat.pow_le_pow_right (by omega) (by omega)
  have hρ : ρ ≤ ((R * S.L ^ e : ℕ) : ℝ) := by
    refine (Nat.le_ceil ρ).trans ?_
    rw [hSL]
    exact_mod_cast (((le_max_right _ _).trans (le_max_right _ _)).trans he).trans
      (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne R)))
  -- the critical ball at the quadruple of the chart
  have ball' : HasCriticalBallsAt hG S.L W.w ρ (min a₀v (regAvgSmallConst G r L)) a := by
    rw [hSL]
    exact ball
  have hc₂' : min a₀v (regAvgSmallConst G r L) ≤ regAvgSmallConst G r S.L := by
    rw [hSL]
    exact min_le_right _ _
  obtain ⟨A⟩ := hset.nonempty_criticalBall hLMc (by omega) hε₁ (TransportRule.mean S hr hG)
    ball' hρ h10 (hε₀.trans ((min_le_right _ _).trans (min_le_left _ _))) hw hX hat
  -- the radius and the field of the ball
  have hκ : 0 < κ₁ := zero_lt_one.trans_le hκ₁
  have hexp : Real.exp (-(112 * κ₁)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hc' : c * Real.exp (-(112 * κ₁)) ≤ c :=
    mul_le_of_le_one_right hc0.le hexp
  obtain ⟨B₆, δ, hF⟩ := hset.exists_isStepMoveField_criticalSolution hLMc hn hold hε₄ hεc
    (lt_min h₀ hc₂) (min_le_left _ _) hc₂'
    (by linarith [hc'.trans ((min_le_right _ _).trans (min_le_right _ _))])
    (hc'.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (hc'.trans ((min_le_left _ _).trans (min_le_right _ _))) hw hX hat A
  refine ⟨B₆, δ, hF.congr (mul_pos hc0 (Real.exp_pos _)) fun B hB ↦ ?_⟩
  -- on the polydisc the field at one is the critical solution
  have hradius := hat.exp_mul_sqrt_mul_le_c₁₂ (c := c)
    (by rw [hc]; exact (min_le_left _ _).trans (min_le_left _ _)) κ₁
  have hBa : ‖lieCBondForm hG _ B‖ <
      min (c * Real.exp (-(112 * κ₁))) a :=
    (norm_lieCBondForm B).le.trans_lt (lt_min (mem_ball_zero_iff.1 hB)
      ((mem_ball_zero_iff.1 hB).trans_le (hc'.trans ((min_le_left _ _).trans (min_le_right _ _)))))
  beta_reduce
  rw [hat.field_one hκ A hradius (B := lieCBondForm hG _ B) (fun μ x ↦ (B (μ, x)).2) hBa,
    Form1.cast_smul, smul_smul,
    X.inv_spacing_mul_sp_eq_one hn hw hX, one_smul]

/-- **The action of the cubes at the field of the chart of a step** (Balaban Core, the proof of
`lem:remainder-local`, "The parameters", with `lem:step-field`(i) and the Lipschitz bound of the
plaquettes, `DirectAction.phiBox_lipschitz`): for constants `W` of the walks there is a block size
`M_*(κ₁)` such that for the logarithm radius `r_G` and the numbers `a^v_0, a^v_1, B₃` there are
`c > 0` and `C' ≥ 0` with the following property, for every `κ₁ ≥ 1` and every block size
`M = L^e ≥ M_*(κ₁)`, with a bound `ε₀ > 0` on `ε₁`.  In the setting of a step of the order `n` with
`ε₁ ≤ ε₀`, for a chart of `W` with the selection of all bonds of `T^{(n)}` on the grid of the old
sequence at the background `U_{n+1}` of the mean rule, for every weight `ζ` with values in
`[0, 1]` which vanishes outside a union `Y` of cubes of `π_n`, every `s` in the polydisc
`‖s‖ < e^{κ₁}` and every `B'` with `‖B'‖_∞ < c e^{-112κ₁}`, the action `Φ(ζ)` of
`e^{ia₀𝐇(s, B')}U_{n+1}` (`DirectAction.phiBox`) is at most `C'M⁴ #(Y)`, where `𝐇 = 𝓗_n(s; 𝔟) -
𝓗_n(s; 0)` is in the units of the fine lattice, `a_n⁻¹` times the field of the chart
(`LocalisationChart.field`): the field in the units of the layers is at most
`η₀ ≤ Ce^{112κ₁}‖𝔟‖_{∞,(-1)} ≤ Cc` (`lem:step-field`(i),
`LocalisationChart.yNorm_increment_le`), with the decay `ω^{n - j - 1}`, `ω = e^{-(δ/16) R M}`,
from the layer `j` of a site to the layer `n`, and the sum over the plaquettes at the
`(Ma_n/a₀)⁴ #(Y)` sites of `Y` is at most `C'M⁴ #(Y)`
(`WalkFamilies.norm_phiBox_le_card_mul_of_regularField`, with the regularity of `U_{n+1}` for the
old sequence, `DomainSeq.IsStepSetting.regularField_criticalField_walkSeq`).  The block size
`M_*(κ₁) = L² + ⌈16L⁸/δ⌉` gives `2L < RM` and `ωL⁸ ≤ 1`. -/
theorem exists_norm_phiBox_localisationChart_le [ConnectedSpace G.carrier] (hG : G.LieInput)
    {L : ℕ} (hL : 28 ≤ L) (W : LocalisationWalkConstants L) :
    ∃ Mstar : ℝ → ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r) (a₀v a₁v B₃ : ℝ), 0 < a₀v → 0 < a₁v →
      ∃ c > (0 : ℝ), ∃ C' ≥ (0 : ℝ), ∀ κ₁ : ℝ, 1 ≤ κ₁ → ∀ e : ℕ, Mstar κ₁ ≤ L ^ e →
      ∃ ε₀ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L → ∀ {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
        {n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ (Mstar κ₁) n V ε₁ → ε₁ ≤ ε₀ →
        ∀ (hw : W.w ≤ e)
          (X : LocalisationChart S e (by omega) (S.grid (e + n) (by omega)) hG κ₁ univ),
          X.toStepLocalisationGrid =
            StepLocalisationGrid.ofDomainSeq D (by omega) hw (by omega) →
          X.AtBackground W (D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V) →
          ∀ (Y : Finset (S.grid (e + n) (by omega)).Idx) (ζ : Site S.size → ℝ),
          (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) →
          (∀ x ∉ (S.grid (e + n) (by omega)).unionSites Y, ζ x = 0) →
          ∀ s : (S.grid (e + n) (by omega)).Idx → ℂ, ‖s‖ < Real.exp κ₁ →
          ∀ B' : Form1 N (S.cellNum n), ‖B'‖ < c * Real.exp (-(112 * κ₁)) →
            ‖DirectAction.phiBox ζ
              (D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V)
              (S.spacing 0) ((((S.spacing n)⁻¹ : ℝ) : ℂ) • X.field s B')‖ ≤
              C' * ((L ^ e : ℕ) : ℝ) ^ 4 * #Y := by
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  -- the constant `20 C₁₉ c₁(½, δ_w/8) √N` of the decay of the field (`lem:step-field`(i))
  set K := 20 * W.C₁₉ * (2 ^ 21 * (L : ℝ) ^ 8 * Real.exp (2 * (1 / 2 * (W.δ / 4 / 2))) *
    (1 / 2 * (W.δ / 4 / 2))⁻¹ ^ 4) * Real.sqrt N with hK
  have hK0 : 0 ≤ K := by have := W.C₁₉_nonneg; have := W.δ_pos; positivity
  -- the block size: above `L²` (so `2L < RM`) and `16L⁸/δ_w` (so `ω L⁸ ≤ 1`)
  refine ⟨fun _ ↦ L ^ 2 + ⌈16 * (L : ℝ) ^ 8 / W.δ⌉₊, fun {r} hr a₀v a₁v B₃ _ h₁ ↦ ?_⟩
  -- the field in the units of the layers is at most `η₀ = (K + 1)c ≤ 1/2048`
  set c := min (W.c₁₂ / Real.sqrt N) (1 / (8192 * (K + 1))) with hc
  have hc0 : 0 < c := lt_min (div_pos W.c₁₂_pos hN) (by positivity)
  set η₀ := (K + 1) * c with hη₀
  refine ⟨c, hc0, 252 * (11 / 512) * (η₀ / 5) * (L : ℝ) ^ 12, by positivity,
    fun κ₁ hκ₁ e he ↦ ?_⟩
  have hB : 0 < Real.sqrt N * max B₃ 0 + 1 := by positivity
  refine ⟨min a₁v (1 / (512 * (Real.sqrt N * max B₃ 0 + 1))), lt_min h₁ (by positivity),
    fun {S} hSL {he'} {R} _ {D} {n} hn {V} {ε₁} hset hε hw X hX hat Y ζ hζ hζY s hs B' hB' ↦ ?_⟩
  -- the numbers of the step
  have hε₁ : ε₁ ≤ a₁v := hε.trans (min_le_left _ _)
  have hα := hset.max_mul_nonneg (B₃ := B₃)
  have hsm : Real.sqrt N * (max B₃ 0 * ε₁) ≤ 1 / 512 := by
    have h1 := (le_div_iff₀ (by positivity)).1 (hε.trans (min_le_right _ _))
    nlinarith [hset.nonneg, le_max_right B₃ 0]
  have hLMc : S.L ≤ L ^ 2 + ⌈16 * (L : ℝ) ^ 8 / W.δ⌉₊ := by
    rw [hSL]
    nlinarith
  -- the separation product of the sequence of the chart is `R M`
  have hRM : X.T.R * X.T.L ^ X.T.mM = R * L ^ e := by
    have h : X.T.R * X.T.L ^ X.T.mM = R * S.L ^ e := by
      rw [congrArg StepLocalisationGrid.T hX]
      exact StepLocalisationGrid.ofDomainSeq_separation ..
    rwa [hSL] at h
  have hXL : (X.T.L : ℝ) = L := by exact_mod_cast X.L_eq.trans hSL
  have hMe : (L : ℝ) ^ 2 + 16 * (L : ℝ) ^ 8 / W.δ ≤ ((R * L ^ e : ℕ) : ℝ) := by
    have h := (Nat.le_ceil (16 * (L : ℝ) ^ 8 / W.δ))
    have h' : ((L ^ 2 + ⌈16 * (L : ℝ) ^ 8 / W.δ⌉₊ : ℕ) : ℝ) ≤ ((R * L ^ e : ℕ) : ℝ) := by
      exact_mod_cast he.trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne R)))
    push_cast at h' ⊢
    linarith
  have hRMc : ((X.T.R * X.T.L ^ X.T.mM : ℕ) : ℝ) = ((R * L ^ e : ℕ) : ℝ) := by rw [hRM]
  have hδ := W.δ_pos
  have h2L : 2 * (X.T.L : ℝ) < ((X.T.R * X.T.L ^ X.T.mM : ℕ) : ℝ) := by
    have : 0 ≤ 16 * (L : ℝ) ^ 8 / W.δ := by positivity
    have h28 : (28 : ℝ) ≤ L := by exact_mod_cast hL
    rw [hXL, hRMc]
    nlinarith
  have hRM1 : 1 ≤ X.T.R * X.T.L ^ X.T.mM := by
    rw [hRM]
    exact Nat.one_le_iff_ne_zero.2 (mul_ne_zero (NeZero.ne R) (by positivity))
  -- the decay `ω = e^{-½(δ_w/8) R M}` of the field across the layers, with `ω L⁸ ≤ 1`
  have hωL : Real.exp (-(1 / 2 * (X.θ / 2) * ((X.T.R * X.T.L ^ X.T.mM : ℕ) : ℝ))) *
      (X.T.L : ℝ) ^ 8 ≤ 1 := by
    rw [hat.rate, hRMc, hXL]
    have hx : (L : ℝ) ^ 8 ≤ 1 / 2 * (W.δ / 4 / 2) * ((R * L ^ e : ℕ) : ℝ) := by
      have h16 : 16 * (L : ℝ) ^ 8 / W.δ ≤ ((R * L ^ e : ℕ) : ℝ) :=
        le_trans (le_add_of_nonneg_left (by positivity)) hMe
      rw [div_le_iff₀ hδ] at h16
      linarith
    calc _ ≤ Real.exp (-(1 / 2 * (W.δ / 4 / 2) * ((R * L ^ e : ℕ) : ℝ))) *
          Real.exp (1 / 2 * (W.δ / 4 / 2) * ((R * L ^ e : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (hx.trans ((le_add_of_nonneg_right zero_le_one).trans
          (Real.add_one_le_exp _))) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  -- the background is regular for the sequence of the chart
  have hT : X.T = ((D.truncate n).reblock W.w hw).toSeqDom :=
    (congrArg StepLocalisationGrid.T hX).trans (D.walkSeq_eq_truncate_reblock n hw)
  have hreg : RetainedGauge.RegularField X.T hG
      ((D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V).cast X.size_eq)
      (max B₃ 0 * ε₁) :=
    Config.prop_cast_of_eq (fun T V ↦ RetainedGauge.RegularField T hG V (max B₃ 0 * ε₁)) hT _
      _ _ (hset.regularField_criticalField_walkSeq hLMc hε₁ (TransportRule.mean S hr hG) hw).1
  have hQ : (WalkFamilies.Quad.move (S := X.T) X.U X.v).U =
      (D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V).cast X.size_eq := by
    rw [hat.quad]
    rfl
  -- the field in the units of the layers: `η₀/5` times the decay (`lem:step-field`(i))
  have hΔ : ∀ y, WalkFamilies.yNorm
      ((D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V).cast X.size_eq) X.β
      ((X.solution X.cells s B').val - (X.solution X.cells s 0).val) y ≤
      η₀ / 5 * Real.exp (-(1 / 2 * (X.θ / 2) * ((X.T.R * X.T.L ^ X.T.mM : ℕ) : ℝ))) ^
        (n - X.T.toDomSeq.sc y.1 - 1) := fun y ↦ by
    have hy := X.yNorm_increment_le
      (hat.exp_mul_sqrt_mul_le_c₁₂ (c := c) (min_le_left _ _) κ₁) hs hB' y
    rw [hQ] at hy
    refine hy.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have hKX : 20 * X.C₁₉ * X.T.toContSeq.c1 (1 / 2) (X.θ / 2) * Real.sqrt N = K := by
      rw [hK, hat.bound, hat.rate, Summation.ContSeq.c1]
      change 20 * W.C₁₉ * (2 ^ 21 * (X.T.L : ℝ) ^ 8 * _ * _) * _ = _
      rw [hXL]
    have hEB : Real.exp (112 * κ₁) * ‖B'‖ ≤ c := by
      have h := mul_lt_mul_of_pos_left hB' (Real.exp_pos (112 * κ₁))
      rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h
      exact h.le
    calc 1 / 5 * (20 * X.C₁₉ * X.T.toContSeq.c1 (1 / 2) (X.θ / 2) * Real.exp (112 * κ₁) *
          (Real.sqrt N * ‖B'‖))
        = 1 / 5 * (K * (Real.exp (112 * κ₁) * ‖B'‖)) := by rw [← hKX]; ring
      _ ≤ 1 / 5 * ((K + 1) * c) := by gcongr; linarith
      _ = η₀ / 5 := by rw [hη₀]; ring
  have h4 : 4 * (η₀ / 5) ≤ 1 / 512 := by
    have h := mul_le_mul_of_nonneg_left (show c ≤ 1 / (8192 * (K + 1)) from min_le_right _ _)
      (show (0 : ℝ) ≤ K + 1 by positivity)
    have h' : (K + 1) * (1 / (8192 * (K + 1))) = 1 / 8192 := by field_simp
    rw [hη₀]
    linarith
  -- the action of the weight, on the lattice of the chart
  have hfield : (((S.spacing n)⁻¹ : ℝ) : ℂ) • X.field s B' = Form1.cast X.size_eq.symm
      ((X.solution X.cells s B').val - (X.solution X.cells s 0).val) := by
    rw [LocalisationChart.field, Form1.cast_smul, smul_smul, X.inv_spacing_mul_sp_eq_one hn hw hX,
      one_smul]
  have ha0 : S.spacing 0 = SequenceAverages.a0 X.T := by
    rw [← X.sp_eq_spacing_of_eq_ofDomainSeq hn hw hX 0, Lattices.sp, pow_zero, one_mul]
  rw [hfield, DirectAction.phiBox_cast, ha0]
  refine (WalkFamilies.norm_phiBox_le_card_mul_of_regularField h2L hRM1 n
    (X.T.sc_toDomSeq_le_of_Ω_succ_eq_empty X.Ω_succ) hreg X.β _ _ (fun x ↦ hζ _) hα hsm
    (by positivity) h4 (Real.exp_pos _) hωL hΔ).trans ?_
  -- the weight lives on the `#Y (L^{e+n})⁴` sites of the cubes of `Y`
  have hcard : (#{x : Site (SequenceAverages.N0 X.T) | ζ (x.cast X.size_eq.symm) ≠ 0} : ℝ) ≤
      #Y * ((L : ℝ) ^ (e + n)) ^ 4 := by
    have h1 : #{x : Site (SequenceAverages.N0 X.T) | ζ (x.cast X.size_eq.symm) ≠ 0} ≤
        #((S.grid (e + n) (by omega)).unionSites Y) :=
      card_le_card_of_injOn (fun x ↦ x.cast X.size_eq.symm)
        (fun x hx ↦ by
          by_contra hY
          exact (mem_filter.1 hx).2 (hζY _ hY))
        (Site.cast_injective _).injOn
    rw [CubeGrid.card_unionSites, Scales.grid_side, hSL] at h1
    exact_mod_cast h1
  rw [hXL]
  push_cast
  have hq : 252 * (Real.sqrt N * (max B₃ 0 * ε₁) + 10 * (1 / 512)) * (η₀ / 5) * (L : ℝ) ^ 12 ≤
      252 * (11 / 512) * (η₀ / 5) * (L : ℝ) ^ 12 := by
    gcongr
    linarith
  have hLn : (0 : ℝ) < (L : ℝ) ^ (4 * n) := by positivity
  calc _ ≤ #Y * ((L : ℝ) ^ (e + n)) ^ 4 * (252 * (Real.sqrt N * (max B₃ 0 * ε₁) + 10 * (1 / 512)) *
        (η₀ / 5) * (L : ℝ) ^ 12 / (L : ℝ) ^ (4 * n)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = #Y * ((L : ℝ) ^ e) ^ 4 * (252 * (Real.sqrt N * (max B₃ 0 * ε₁) + 10 * (1 / 512)) *
        (η₀ / 5) * (L : ℝ) ^ 12) := by
      rw [show ((L : ℝ) ^ (e + n)) ^ 4 = ((L : ℝ) ^ e) ^ 4 * (L : ℝ) ^ (4 * n) by ring]
      field_simp
    _ = 252 * (Real.sqrt N * (max B₃ 0 * ε₁) + 10 * (1 / 512)) * (η₀ / 5) * (L : ℝ) ^ 12 *
        ((L : ℝ) ^ e) ^ 4 * #Y := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq (by positivity))
      (by positivity)

end DomainSeq

end CoreLean.WilsonLoop

end
