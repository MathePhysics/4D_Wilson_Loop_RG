module

public import CoreLean.AverageHoloLogRel
public import CoreLean.RelativeAverageAnalytic
public import CoreLean.RetainedComplexCurrentAnalytic
public import CoreLean.RetainedCriticalCurrentRowBox

/-!
# The averages of a row depend continuously on a configuration with small plaquettes in the row

The average `(Q(U)A)(c)` at a bond `c` of a layer (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:operators`(i), `eq:composite-linear-part`;
upstream's `SequenceAverages.Qseq`) reads the configuration on the bonds of the two blocks of `c`
only (its *row*, upstream's `SFBounds.Xc`).  When the plaquettes of `U` in the row are small, at
the scale of the row, a gauge transformation in `G` makes the values of `U` on the row `e^{iX}`
with small `X` (`RetainedVariational.currentRow_gauge_logs`), and the averages are holomorphic
along every family of configurations which stays near such a gauge (`lem:average-domain`(ii),
upstream's `RetainedVariational.complexCurrent_Qseq_analyticAt_of_row_chart`).  The family
`X ↦ e^{iX}U` (`AverageHolo.moveC`) does near `X = 0`
(`RetainedVariational.complexCurrent_moved_row_logs`), so `X ↦ (Q(e^{iX}U)B)(c)` is holomorphic
at `0`, and `V ↦ (Q(V)B)(c)` is continuous at `U` (`AverageHolo.continuousAt_comp_moveC_iff`).
The smallness constant depends on `L` and `G` only.

Upstream proves the holomorphy along the moves under a condition on all rows at once
(`RetainedVariational.complexCurrent_moved_average_analytic_of_row_plaquettes`, with the larger
boxes `rowBox` of all bonds); the row-by-row form is what a configuration on a support satisfies,
whose plaquettes are small inside the support only.

## Main statements

* `CoreLean.RetainedVariational.exists_analyticAt_Qseq_moveC_of_rowPlaquettes`: the average at
  `c` is holomorphic along `X ↦ e^{iX}U` at `0`, when the plaquettes of `U` in the row of `c` are
  small.
* `CoreLean.RetainedVariational.exists_continuousAt_Qseq_of_rowPlaquettes`: under the same
  condition it is continuous in the configuration at `U`.

## References

* Core, `def:operators`(i), `eq:composite-linear-part`, `def:average`, `lem:average-domain`(ii).
-/

@[expose] public section

open Filter Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SFBounds AverageHolo BlockHolonomies
  BlockFormDirichlet.LayerBump

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Q[" S "," V "]" => Qseq S (fun _ => True) (fun W : Matˣ => LogM (W : Mat)) V

/-- **The average at a bond is holomorphic along the moves of a configuration with small
plaquettes in the row of the bond** (Core, `def:operators`(i), `lem:average-domain`(ii)): for a
closed `G` and every scale factor `L` there is `ε > 0`, depending on `L` and `G` only, such that
for every sequence of domains with the scale factor `L`, every configuration `U` with values in `G`,
and every bond `c` of a layer at whose row `SFBounds.Xc` the plaquettes of `U` are at most
`α (a₀/a_{j-1})²` with `0 ≤ α ≤ ε` (`j` the scale of `c`), `X ↦ (Q(e^{iX}U)B)(c)` is holomorphic
at `X = 0`, for every form `B`.  (A sequence of domains has `L ≥ 3`, `SeqDom.three_le_L`.) -/
theorem exists_analyticAt_Qseq_moveC_of_rowPlaquettes (hGc : IsClosed G.mats) (L : ℕ) :
    ∃ ε > (0 : ℝ), ∀ (S : SeqDom), S.L = L → ∀ (U : Cfg[S]), LatticeKappa.IsGField G U →
      ∀ {α : ℝ}, 0 ≤ α → α ≤ ε → ∀ c : LBond S,
        PlaqBoundHS U (Xc S c.scale (initialFine S c) c.val.2.2)
          (α * (a0 S / sp S.L S.k (c.scale - 1)) ^ 2) →
        ∀ B : Forms[S], AnalyticAt ℂ (fun X : Forms[S] ↦ Q[S, moveC U X] B c) 0 := by
  rcases lt_or_ge L 3 with hL | hL
  · exact ⟨1, one_pos, fun S hSL ↦ absurd S.three_le_L (by omega)⟩
  obtain ⟨d, hd, hChart⟩ := complexCurrent_Qseq_analyticAt_of_row_chart hGc L hL
  let K := 19 * Real.sqrt N * (L : ℝ) ^ 2
  let q := min (d / 4) (1 / 512)
  have hK : 0 ≤ K := by positivity
  have hq : 0 < q := lt_min (by positivity) (by norm_num)
  refine ⟨q / (K + 1), div_pos hq (by positivity), fun S hSL U hU α hα hαε c hP B ↦ ?_⟩
  by_cases hc : c.scale = 0
  · simp only [Qseq_scale_zero _ _ _ _ _ _ hc]
    exact analyticAt_const
  have hj := Nat.pos_of_ne_zero hc
  -- the size `s` of the logarithms of the gauge-fixed row and the size `t` of the moves
  let s := K * α
  have hs : 0 ≤ s := mul_nonneg hK hα
  have hsq : s ≤ q := by
    have h := (le_div_iff₀ (show 0 < K + 1 by positivity)).1 hαε
    dsimp only [s]
    nlinarith only [h, hα]
  have hsmall : 12 * Real.sqrt N * (S.L : ℝ) ^ 2 * α ≤ 1 / 4 := by
    have h₁ : 12 * Real.sqrt N * (S.L : ℝ) ^ 2 * α ≤ s := by
      rw [hSL]
      dsimp only [s, K]
      nlinarith only [show 0 ≤ Real.sqrt N * (L : ℝ) ^ 2 * α by positivity]
    have h₂ : q ≤ 1 / 512 := min_le_right _ _
    linarith only [h₁, hsq, h₂]
  obtain ⟨u, hu, hUlog⟩ := currentRow_gauge_logs S U hU hα hsmall c hj hP
  have hρ : 0 < ((S.L : ℝ) ^ c.scale)⁻¹ := inv_pos.2 (pow_pos (Nat.cast_pos.2 S.Lpos) _)
  have hBase (e : Site (SequenceAverages.N0 S) × Fin 4)
      (he : e ∈ Bq S c.scale (initialFine S c) c.val.2.2) :
      ∃ X : Mat, (U.gauge u) e.2 e.1 = expU (Complex.I • X) ∧
        ‖X‖ ≤ s * ((S.L : ℝ) ^ c.scale)⁻¹ := by
    have h := (Finset.mem_filter.1 he).2
    obtain ⟨X, hX, hXn⟩ := hUlog ⟨e.1, e.2, true⟩ h.1 h.2
    exact ⟨X, hX, by simpa only [s, K, hSL] using hXn⟩
  have hNear : ∀ᶠ X : Forms[S] in 𝓝 0, ∀ e ∈ Bq S c.scale (initialFine S c) c.val.2.2,
      ‖X e.2 e.1‖ ≤ q * ((S.L : ℝ) ^ c.scale)⁻¹ := by
    refine eventually_all.2 fun e ↦ eventually_imp_distrib_left.2 fun _ ↦ ?_
    have hev : Continuous fun X : Forms[S] ↦ X e.2 e.1 :=
      (continuous_apply e.1).comp (continuous_apply e.2)
    refine (hev.norm.continuousAt.eventually (Iio_mem_nhds ?_)).mono fun _ h ↦ le_of_lt h
    simpa only [Pi.zero_apply, norm_zero] using mul_pos hq hρ
  have hLogs : ∀ᶠ X : Forms[S] in 𝓝 0, ∀ e ∈ Bq S c.scale (initialFine S c) c.val.2.2,
      ∃ Y : Mat, ((moveC U X).gauge u) e.2 e.1 = expU (Complex.I • Y) ∧
        ‖Y‖ ≤ d * ((S.L : ℝ) ^ c.scale)⁻¹ := by
    have hst : s + q ≤ 1 / 256 := by
      have := min_le_right (d / 4) (1 / 512)
      linarith only [hsq, this]
    have hd' : 2 * (s + q) ≤ d := by
      have := min_le_left (d / 4) (1 / 512)
      linarith only [hsq, this]
    filter_upwards [hNear] with X hX e he
    obtain ⟨Y, hY, hYn⟩ :=
      complexCurrent_moved_row_logs S U c u hu X hs hq.le hst hBase hX e he
    exact ⟨Y, hY, hYn.trans (mul_le_mul_of_nonneg_right hd' hρ.le)⟩
  exact hChart S hSL (fun l hl ↦ RetainedInteriorAveragesStep.level_size S hl) c (moveC U) 0 u hu
    (fun e _ ↦ RelativeAverage.moveC_analyticAt U 0 e.2 e.1) hLogs B

/-- **The average at a bond is continuous in a configuration with small plaquettes in the row of
the bond** (Core, `def:operators`(i), `lem:average-domain`(ii)): with the number `ε` of
`exists_analyticAt_Qseq_moveC_of_rowPlaquettes`, `V ↦ (Q(V)B)(c)` is continuous at `U`.  Near `U`
every configuration is `e^{iX}U` with `X` continuous in it
(`AverageHolo.continuousAt_comp_moveC_iff`). -/
theorem exists_continuousAt_Qseq_of_rowPlaquettes (hGc : IsClosed G.mats) (L : ℕ) :
    ∃ ε > (0 : ℝ), ∀ (S : SeqDom), S.L = L → ∀ (U : Cfg[S]), LatticeKappa.IsGField G U →
      ∀ {α : ℝ}, 0 ≤ α → α ≤ ε → ∀ c : LBond S,
        PlaqBoundHS U (Xc S c.scale (initialFine S c) c.val.2.2)
          (α * (a0 S / sp S.L S.k (c.scale - 1)) ^ 2) →
        ∀ B : Forms[S], ContinuousAt (fun V : Cfg[S] ↦ Q[S, V] B c) U := by
  obtain ⟨ε, hε, H⟩ := exists_analyticAt_Qseq_moveC_of_rowPlaquettes hGc L
  exact ⟨ε, hε, fun S hSL U hU α hα hαε c hP B ↦ continuousAt_comp_moveC_iff.1
    (H S hSL U hU hα hαε c hP B).continuousAt⟩

end CoreLean.RetainedVariational
