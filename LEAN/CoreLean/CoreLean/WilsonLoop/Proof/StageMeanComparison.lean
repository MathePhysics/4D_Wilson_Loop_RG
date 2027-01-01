module

public import CoreLean.WilsonLoop.Core.LabelDataOrdersGaugeFixing
import CoreLean.StepPartsReal
import CoreLean.WilsonLoop.Proof.StageGaugeVariation

/-!
# The gauge action of a stage at two axial references

At a stage of a treated component the gauge fixing is the sum of `1 - Re tr T` over the sites `t`
off the block centres, `T` the mean transport to `t` of the reconstructed field
`V(R, P) = e^{iI(R, P)} R` (Supplement, `sec:two-run-density-operation`).  In the two runs the
fluctuation `P` is the same and the references `R_A`, `R_B` are both in axial gauge, so that the
transports at `P = 0` are the identity.  Hence the gauge action changes by at most a constant times
`‖P‖² ‖R_B - R_A‖` per site, the cancellation before `eq:gauge-exp-change`.

`abs_gaugeAction_sub_le_of_transport` is this estimate for an arbitrary holomorphic matrix `T`.
Here it is applied to the mean transports themselves: they are holomorphic and of norm at most `4`
where the field is within `ϱ_L / 4` of the identity on the bonds inside the blocks, `ϱ_L` the number
`blockTransportRadius`.

## Main statements

* `CoreLean.WilsonLoop.Scales.analyticAt_meanTrans`: the mean transport of a holomorphic family.
* `CoreLean.WilsonLoop.Scales.abs_re_aTerm_meanTrans_sub_le`: the change at one site.
* `CoreLean.WilsonLoop.Scales.abs_re_complexGaugeFixing_sub_le`: the change of the gauge action.

## Implementation notes

The family `V` is any chart holomorphic on the bonds inside the blocks.  The axial gauge is asked
only at the two references with zero fluctuation, and the values in `G` only at the two fields which
are compared: the continuation of the chart has neither property elsewhere.

## References

* Supplement, `sec:two-run-density-operation`, `eq:stage-iteration`, `eq:gauge-exp-change`.
* Core, `def:gauge-fixing`, `cor:label-data-orders`.
-/

public section

open Finset Metric
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.Scales

open AverageHolo RelativeAverage

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales} {j : ℕ} {hj : j < S.k}
  {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup P] [NormedSpace ℂ P]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

local notation "blockOf[" S ", " hj ", " t "]" => Scales.blockPts S hj
  (CubeGrid.parent (Scales.cells S _ (Nat.le_of_succ_le hj)) (Scales.cells S _ hj) t)

/-- On a block where the field is within `ϱ_L / 4` of the identity, the mean transports are in the
domain of the mean and have norm at most four: `goodAt_norm_meanTrans_moveC_le` without a move. -/
theorem goodAt_norm_meanTrans_le {t : Site (S.cellNum j)} {V : Config N (S.cellNum j)}
    (hV : ∀ b ∈ bondsIn (blockOf[S, hj, t]),
      ‖(V b.1 b.2 : Mat) - 1‖ ≤ blockTransportRadius S.L / 4) :
    GoodAt V (S.blockCentre j hj t) ((S.L - 1) / 2) ∧ ‖(S.meanTrans hj V t : Mat)‖ ≤ 4 := by
  simpa only [moveC_zero] using goodAt_norm_meanTrans_moveC_le hV (B := 0)
    (by rw [norm_zero]; exact (blockTransportRadius_pos _).le)

/-- **The mean transport of a holomorphic family** is holomorphic where the field is within
`ϱ_L / 4` of the identity on the bonds inside the block (Core, `cor:label-data-orders`).  Only
analyticity on these bonds is required. -/
theorem analyticAt_meanTrans {t : Site (S.cellNum j)} {V : E → Config N (S.cellNum j)} {p : E}
    (hV : ∀ b ∈ bondsIn (blockOf[S, hj, t]),
      ‖(V p b.1 b.2 : Mat) - 1‖ ≤ blockTransportRadius S.L / 4)
    (han : ∀ b ∈ bondsIn (blockOf[S, hj, t]), AnalyticAt ℂ (fun q ↦ (V q b.1 b.2 : Mat)) p) :
    AnalyticAt ℂ (fun q ↦ (S.meanTrans hj (V q) t : Mat)) p := by
  obtain ⟨V', he, he₀, hV'⟩ := exists_analyticAt_eqOn (V := V) _ han
  have hg := (goodAt_norm_meanTrans_le hV).1
  rw [← he₀] at hg
  exact (trans_analyticAt V' hV' _ _ (S.blockPt hj t) (hg.1 _)
    ((hg.2 _).trans (by norm_num))).congr
      (.of_forall fun q ↦ congrArg Units.val (S.meanTrans_congr hj (z := t) (he q)))

/-- The mean transports of a field with values in `G` which is within `ϱ_L / 4` of the identity on
the bonds inside the block are unitary. -/
theorem meanTrans_mem_unitaryGroup {t : Site (S.cellNum j)} {V : Config N (S.cellNum j)}
    (hG : ∀ μ a, V μ a ∈ G.carrier)
    (hV : ∀ b ∈ bondsIn (blockOf[S, hj, t]),
      ‖(V b.1 b.2 : Mat) - 1‖ ≤ blockTransportRadius S.L / 4) :
    (S.meanTrans hj V t : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
  RetainedUnit.trans_unitary hG (goodAt_norm_meanTrans_le hV).1 _

/-- **The change of the gauge action at one site** (Supplement, the cancellation before
`eq:gauge-exp-change`): let `V` be holomorphic on `ball o (R + r) ×ˢ ball 0 s` and within `ϱ_L / 4`
of the identity there, on the bonds inside the block of `t`.  If the mean transport to `t` is the
identity at `(x, 0)` and at `(y, 0)`, then at real fields `V(x, z)`, `V(y, z)` the gauge actions at
`t` differ by at most `(50 / (r s²)) ‖z‖² ‖y - x‖`. -/
theorem abs_re_aTerm_meanTrans_sub_le {t : Site (S.cellNum j)}
    {V : E × P → Config N (S.cellNum j)} {o x y : E} {z : P} {R r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hx : x ∈ closedBall o R) (hy : y ∈ closedBall o R) (hz : z ∈ ball (0 : P) s)
    (hV : ∀ u ∈ ball o (R + r) ×ˢ ball (0 : P) s, ∀ b ∈ bondsIn (blockOf[S, hj, t]),
      ‖(V u b.1 b.2 : Mat) - 1‖ ≤ blockTransportRadius S.L / 4 ∧
        AnalyticAt ℂ (fun q ↦ (V q b.1 b.2 : Mat)) u)
    (hx₀ : S.meanTrans hj (V (x, 0)) t = 1) (hy₀ : S.meanTrans hj (V (y, 0)) t = 1)
    (hGx : ∀ μ a, V (x, z) μ a ∈ G.carrier) (hGy : ∀ μ a, V (y, z) μ a ∈ G.carrier) :
    |(aTerm (S.meanTrans hj (V (y, z)) t)).re - (aTerm (S.meanTrans hj (V (x, z)) t)).re| ≤
      50 / (r * s ^ 2) * ‖z‖ ^ 2 * ‖y - x‖ := by
  have hball : closedBall o R ⊆ ball o (R + r) := closedBall_subset_ball (by linarith)
  have hux := meanTrans_mem_unitaryGroup hGx fun b hb ↦ (hV (x, z) ⟨hball hx, hz⟩ b hb).1
  have huy := meanTrans_mem_unitaryGroup hGy fun b hb ↦ (hV (y, z) ⟨hball hy, hz⟩ b hb).1
  have h := abs_gaugeAction_sub_le_of_transport (M := 5)
    (T := fun u ↦ (S.meanTrans hj (V u) t : Mat)) hr hs
    (fun u hu ↦ (analyticAt_meanTrans (fun b hb ↦ (hV u hu b hb).1)
      fun b hb ↦ (hV u hu b hb).2).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ (norm_sub_le _ _).trans (by
      rw [norm_one]
      linarith [(goodAt_norm_meanTrans_le fun b hb ↦ (hV u hu b hb).1).2]))
    hx hy hz (by rw [hx₀, Units.val_one]) (by rw [hy₀, Units.val_one]) hux huy
  rw [aTerm, aTerm, ntr_reW_of_unitary _ hux, ntr_reW_of_unitary _ huy]
  simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]
  exact h.trans_eq (by norm_num)

/-- **The change of the gauge action of a stage between two axial references** (Supplement, the
cancellation before `eq:gauge-exp-change`, with Core, `cor:label-data-orders`).  Let the chart
`V(u, w)` be holomorphic on `ball o (R + r) ×ˢ ball 0 s` and within `ϱ_L / 4` of the identity there,
on the bonds inside the blocks of the gauge fixing.  If its mean transports are the identity at the
two references `(x, 0)`, `(y, 0)`, then at real fields `V(x, z)`, `V(y, z)` the gauge actions differ
by at most `(50 / (r s²)) ‖z‖² ‖y - x‖` for each site off the centres.  With `‖z‖ ≤ δ'_j` and
`‖y - x‖ ≤ ξ_n` (`eq:stage-iteration`) this is `C (δ'_j)² ξ_n` per site. -/
theorem abs_re_complexGaugeFixing_sub_le (hj : j < S.k) (D : Finset (S.cells (j + 1) hj).Idx)
    (V : E × P → Config N (S.cellNum j)) {o x y : E} {z : P} {R r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hx : x ∈ closedBall o R) (hy : y ∈ closedBall o R) (hz : z ∈ ball (0 : P) s)
    (hV : ∀ u ∈ ball o (R + r) ×ˢ ball (0 : P) s, ∀ t ∈ S.offCentrePoints j hj D,
      ∀ b ∈ bondsIn (blockOf[S, hj, t]),
        ‖(V u b.1 b.2 : Mat) - 1‖ ≤ blockTransportRadius S.L / 4 ∧
          AnalyticAt ℂ (fun q ↦ (V q b.1 b.2 : Mat)) u)
    (hax : ∀ t ∈ S.offCentrePoints j hj D,
      S.meanTrans hj (V (x, 0)) t = 1 ∧ S.meanTrans hj (V (y, 0)) t = 1)
    (hG : ∀ μ a, V (x, z) μ a ∈ G.carrier ∧ V (y, z) μ a ∈ G.carrier) :
    |(S.complexGaugeFixing hj D (V (y, z))).re - (S.complexGaugeFixing hj D (V (x, z))).re| ≤
      (#(S.offCentrePoints j hj D) : ℝ) * (50 / (r * s ^ 2) * ‖z‖ ^ 2 * ‖y - x‖) := by
  rw [complexGaugeFixing, complexGaugeFixing, Complex.re_sum, Complex.re_sum, ← sum_sub_distrib,
    ← nsmul_eq_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ fun t ht ↦ ?_)
  exact abs_re_aTerm_meanTrans_sub_le hr hs hx hy hz (fun u hu ↦ hV u hu t ht) (hax t ht).1
    (hax t ht).2 (fun μ a ↦ (hG μ a).1) fun μ a ↦ (hG μ a).2

end CoreLean.WilsonLoop.Scales
