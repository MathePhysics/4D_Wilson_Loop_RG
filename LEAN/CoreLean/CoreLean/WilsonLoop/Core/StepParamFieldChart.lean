module

public import CoreLean.WilsonLoop.Core.CubeAction
public import CoreLean.WilsonLoop.Core.LayerPotentials
public import CoreLean.WilsonLoop.Core.LieFormComplex
public import CoreLean.WilsonLoop.Core.LocalisationChartField
public import CoreLean.WilsonLoop.Core.LocalisationFieldSMul
public import CoreLean.WilsonLoop.Core.LocalisationGridRows
public import CoreLean.WilsonLoop.Core.LocalisationNumbers
public import CoreLean.WilsonLoop.Core.StepActionChange
public import CoreLean.WilsonLoop.Core.StepCriticalBall
public import CoreLean.WilsonLoop.Core.StepMoveBprime
public import CoreLean.WilsonLoop.Core.StepMoveComplex
public import CoreLean.WilsonLoop.Core.StepMoveReach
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
are the branches of `DomainSeq.exists_stepParamField_of_localisationChart`; the first is proved, and
the second is reduced to the critical solution of `thm:critical`.  The second and the third are on
`a_n⁻¹` times the field of the chart, which is `𝓗_n` in the units of the fine lattice, the units of
the moves `e^{ia₀𝓗}`.

## Main statements

* `LocalisationChart.field_eq_of_stepMoveReads`: the locality in the moves (the end of "The
  parameters"), from the margin of `Z(σ)` in `Y(σ)` (`StepMoveReach`).
* `DomainSeq.exists_isStepMoveField_localisationChart`: the field at the parameters one is a field
  of the moves (`prop:action-fluctuation`, the proof of `lem:remainder-local`(i)), for constants of
  the walks with critical balls: the chart has a critical ball at the background
  (`DomainSeq.IsStepSetting.nonempty_criticalBall`) and its field at one is the critical solution
  (`LocalisationChart.AtBackground.field_one`), which is a field of the moves
  (`DomainSeq.IsStepSetting.exists_isStepMoveField_criticalSolution`, not proved).
* `DomainSeq.exists_norm_phiBox_localisationChart_le`: the bound `C'M⁴ #(Y)` of the action of the
  cubes ("The parameters"); not proved.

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
  times that of the chart (`LocalisationField.constSMul`), is built with `a_n⁻¹ L^n C_𝐇`.  On a
  full sequence (the steps of a label, at `n = k`, `a_k = 1`) the units are those of the step and
  the constant is `C_𝐇` (`StepLocalisationChart`); a constant
  uniform in `n` for a general sequence comes from the decay `ω_M^{max(0, n - j - 1)}` of
  `LocalisationChart.yNorm_increment_le` with `L ω_M ≤ 1`.  The predicate
  `DomainSeq.IsStepParamField` does not read the constant.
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

/-- **The unit of the layer `n` of a chart of a step is `a_n`**: the old sequence of the step has
the scale factor and the order of `S`, so the spacing `sp` of its layer `n`, with which the chart
writes its field in the units of the step (`LocalisationChart.field`), is the spacing `a_n` of the
scales. -/
theorem LocalisationChart.sp_eq_spacing_of_eq_ofDomainSeq {D : DomainSeq S e he R} {n w : ℕ}
    (hn : n + 1 ≤ S.k) (hw : w ≤ e) {E : Finset (Fin 4 × Site (S.cellNum n))}
    (X : LocalisationChart S e (by omega) (S.grid (e + n) (by omega)) hG κ E)
    (hX : X.toStepLocalisationGrid =
      StepLocalisationGrid.ofDomainSeq D (by omega) hw (by omega)) :
    Lattices.sp X.T.L X.T.k n = S.spacing n := by
  rw [show X.T = _ from congrArg StepLocalisationGrid.T hX]
  exact S.sp_eq_spacing n

end StepChart

namespace DomainSeq

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The critical solution at the constraint field of the moves is a field of the moves** (Balaban
Core `prop:action-fluctuation`, `thm:critical`(iii), `thm:background-field`(ii)–(iv), and the proof
of `lem:remainder-local`(i): "at `s = 1` the field is `𝓗_n(𝔟)`"): in the setting of a step of the
order `n` with `L ≤ M_c`, in which `thm:minimiser` holds for the old sequence, with
`4 max(B₃, 0) ε₁ ≤ a^v_1`, for a chart with the selection of all bonds of `T^{(n)}` on the grid of
the old sequence (`StepLocalisationGrid.ofDomainSeq`) at the background `U_{n+1}` of the mean rule,
and a critical ball `A` at its quadruple whose real moves land in `𝔘(a₀)`, `0 < a₀ ≤ a^v_0, c₂`,
the map `B' ↦ 𝓗(𝔟)`, `𝓗 = retainedCriticalSolution` of `A` at the constraint field
`𝔟 = a_n⁻¹B'` of the old sequence (`Lattices.SeqDom.localisationRows`), is a field of the moves of
`prop:action-fluctuation` (`IsStepMoveField`, with some constants `B₆`, `δ`) on the polydisc
`‖B'‖_∞ < a₈`, for `16 a₈ ≤ a^v_1`, `a₈ ≤ log 2` and `a₈ ≤ a`.  The critical solution is in the
units of the fine lattice: the moves of `thm:critical` are `e^{ia₀𝓗}`.  These are the numbers of
`realisesBlockField_of_criticalBall`, which proves the minimality at real `B'` on the steps of a
label, whose old sequence is full.  Not proved. -/
theorem IsStepSetting.exists_isStepMoveField_criticalSolution [ConnectedSpace G.carrier]
    {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {S : Scales} {e : ℕ} {he : e ≤ S.mT}
    {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {a₀v a₁v B₃ ε₁ : ℝ} {Mc n : ℕ} {V : Data G S}
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hn : n + 1 ≤ S.k)
    (hold : MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃)
    (hε : 4 * (max B₃ 0 * ε₁) ≤ a₁v) {a₀ a a₈ : ℝ} (ha₀ : 0 < a₀) (ha₀v : a₀ ≤ a₀v)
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
        (fun b ↦ X.T.localisationRows hG X.layer_eq univ
          (fun μ x ↦ (B (μ, x) : Matrix (Fin N) (Fin N) ℂ)) b.val))) := by
  -- the minimality at real moves: `realisesBlockField_of_criticalBall` on a full old sequence
  have _ := @realisesBlockField_of_criticalBall
  -- on the old sequence the rows at the bonds `𝖻(𝒪)` are the source's `𝔟`
  have _ := @DomainSeq.isLevelRow_walkSeq_iff
  -- `prop:action-fluctuation` for upstream's background field, and its decay
  have _ := @exists_isStepMoveField
  sorry

omit [NeZero N] [CompactSpace G.carrier] in
/-- The sup norm of the matrices of a family of elements of `𝔤^c` is at most that of the
family. -/
theorem norm_lieCSubmodule_coe_le {hG : G.LieInput} {m : ℕ} [NeZero m]
    (B : Fin 4 × Site m → G.lieCSubmodule hG) :
    ‖(fun μ x ↦ (B (μ, x) : Matrix (Fin N) (Fin N) ℂ) : Form1 N m)‖ ≤ ‖B‖ :=
  pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.2 fun μ ↦
    pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.2 fun x ↦ norm_le_pi_norm B (μ, x)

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
is a field of the moves (`IsStepSetting.exists_isStepMoveField_criticalSolution`, not proved). -/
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
              X.field 1 fun μ x ↦ (B (μ, x) : Matrix (Fin N) (Fin N) ℂ)) := by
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
  refine ⟨min a₁v (min a (a₁v / 4)) / (max B₃ 0 + 1), by positivity,
    fun {S} hSL {he'} {R} _ {D} {n} hn {V} {ε₁} hset hold hε hw X hX hat ↦ ?_⟩
  -- the numbers of the step
  have hε₀ : max B₃ 0 * ε₁ ≤ min a₁v (min a (a₁v / 4)) := by
    have h1 := (le_div_iff₀ hB).1 hε
    nlinarith [le_max_right B₃ 0, hset.nonneg]
  have hε₁ : ε₁ ≤ a₁v := by
    have h1 := (le_div_iff₀ hB).1 hε
    nlinarith [le_max_right B₃ 0, hset.nonneg, min_le_left a₁v (min a (a₁v / 4))]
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
  obtain ⟨B₆, δ, hF⟩ := hset.exists_isStepMoveField_criticalSolution hLMc hn hold
    (by linarith [(min_le_right _ _).trans (min_le_right a (a₁v / 4)) |> hε₀.trans])
    (lt_min h₀ hc₂) (min_le_left _ _) hc₂'
    (by linarith [hc'.trans ((min_le_right _ _).trans (min_le_right _ _))])
    (hc'.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (hc'.trans ((min_le_left _ _).trans (min_le_right _ _))) hw hX hat A
  refine ⟨B₆, δ, hF.congr (mul_pos hc0 (Real.exp_pos _)) fun B hB ↦ ?_⟩
  -- on the polydisc the field at one is the critical solution
  have hradius : Real.exp (112 * κ₁) * (Real.sqrt N * (c * Real.exp (-(112 * κ₁)))) ≤ X.c₁₂ := by
    have h : Real.exp (112 * κ₁) * (Real.sqrt N * (c * Real.exp (-(112 * κ₁)))) =
        Real.sqrt N * c := by
      calc _ = Real.sqrt N * c * (Real.exp (112 * κ₁) * Real.exp (-(112 * κ₁))) := by ring
        _ = _ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rw [h, hat.radius]
    exact (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_left _ _)) hN.le).trans_eq
      (mul_div_cancel₀ _ hN.ne')
  have hBa : ‖(fun μ x ↦ (B (μ, x) : Matrix (Fin N) (Fin N) ℂ) : Form1 N (S.cellNum n))‖ <
      min (c * Real.exp (-(112 * κ₁))) a :=
    (norm_lieCSubmodule_coe_le B).trans_lt (lt_min (mem_ball_zero_iff.1 hB)
      ((mem_ball_zero_iff.1 hB).trans_le (hc'.trans ((min_le_left _ _).trans (min_le_right _ _)))))
  have hsp : (((S.spacing n)⁻¹ : ℝ) : ℂ) * (Lattices.sp X.T.L X.T.k n : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, X.sp_eq_spacing_of_eq_ofDomainSeq hn hw hX,
      inv_mul_cancel₀ (S.spacing_pos n).ne', Complex.ofReal_one]
  beta_reduce
  rw [hat.field_one hκ A hradius (fun μ x ↦ (B (μ, x)).2) hBa, Form1.cast_smul, smul_smul, hsp,
    one_smul]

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
`η₀ ≤ Ce^{112κ₁}‖𝔟‖_{∞,(-1)} ≤ Cc` (`lem:step-field`(i)), and the sum over the `6(Ma_n/a₀)⁴`
plaquettes of a cube of `π_n` is at most `C'M⁴`.  Not proved. -/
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
  -- the bound `eq:step-field-block` with its decay, at most `ω_M` on a step, in the units of the
  -- layers, and the Lipschitz bound of the plaquettes
  have _ := @LocalisationChart.yNorm_increment_le
  have _ := @LocalisationChart.vectorBlockSpacing_mul_norm_field_apply_le
  have _ := @StepLocalisationGrid.exp_neg_separation_le
  -- the sum over the layers `j < n` of `L^{4(n-j)} ω_M^{n-j-1}` is uniform in `n` by
  -- `L⁴ω_M ≤ ½` (`def:block-size`, at the rate `δ₅ ≥ δ_M` of the chart)
  have _ := @RetainedSmallField.BlockSizeData.pow_four_mul_exp_neg_le
  -- the same bounds `L³ω_M ≤ 1`, `L⁴ω_M ≤ ½` for the layer factor `ω_M` of a sequence
  have _ := @layerOmega_le_of_isBlockSize
  have _ := @exp_neg_half_mul_cast_mul_le
  have _ := @DirectAction.phiBox_lipschitz
  sorry

end DomainSeq

end CoreLean.WilsonLoop

end
