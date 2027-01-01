module

public import CoreLean.WilsonLoop.Core.BondLogDeviation
public import CoreLean.WilsonLoop.Core.BoxFluctuation
public import CoreLean.WilsonLoop.Proof.StagePeakDisplacement

/-!
# The logarithmic shell of a displaced box test — Supplement `eq:excess-tests`

The sharp test `χ'` in the box factor of Core `eq:operation-factors` inspects the logarithm
of the quotient of the gauged data and the reference data at each bond of `𝐁₀`. On the excess
where B passes and A fails, the proof of Supplement `eq:excess-tests` marks a nontree bond
of A before dropping the B restrictions in the volume estimate.

## Main results

* `Label.IsSmallOld.exists_boxFluctuation_mem_shell_of_test_change` finds such a bond with
  logarithm norm in `[δ'_n, δ'_n + 12 d]` and quotient within radius `r` of the identity.
* `Label.IsSmallOld.exists_boxFluctuation_mem_shell_of_threshold_add_le` supplies the required
  margin at every B partner from the scalar bound `δ'_n + d ≤ r`.

## Implementation notes

A failure can also mean that the logarithm series is outside its domain. The margin on B
brings both quotients into the ball of radius `r ≤ 1/2` before we use the failure on A.
Keeping `r` permits a later choice of a logarithm radius of the group. The comparison uses
only one partner per nontree bond, possibly at a different level on a different lattice.

## References

* Supplement, `eq:excess-tests`, `prop:two-run-density-operation`, `prop:two-run-stopping`.
* Core, `def:box-fluctuation`, `eq:operation-factors`, `lem:logarithm`.
* [WL], `lem:shared-parameters`(i) (`ParameterConstants.TubeSetting.IsShift.δ'_succ`),
  `thm:lf-comparison`.
-/

@[expose] public section

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

/-- Transfer a radius and a strict logarithm bound between two bonds (Supplement
`eq:excess-tests`, Core `lem:logarithm`). The second quotient is assumed to have room
for a change of `d` within radius `r`. The two link distances together cost at most `d` in
the radius and `12 d` in the logarithm norm. The factor `12` comes from
`RelativeAverage.LogM_lip` via `norm_bondLog_sub_bondLog_le`. -/
theorem bondDeviation_le_and_norm_bondLog_lt_add_of_linkDist_le
    {m m' : ℕ} {V W : GField G m} {V' W' : GField G m'}
    {b : Fin 4 × Site m} {b' : Fin 4 × Site m'} {δ d r : ℝ} (hr : r ≤ 1 / 2)
    (hmargin : bondDeviation V' W' b' + ENNReal.ofReal d ≤ ENNReal.ofReal r)
    (hdist : linkDist V V' b b' + linkDist W W' b b' ≤ d)
    (hlog : ‖bondLog V' W' b'‖ < δ) :
    bondDeviation V W b ≤ ENNReal.ofReal r ∧ ‖bondLog V W b‖ < δ + 12 * d := by
  have hdev : bondDeviation V W b ≤ ENNReal.ofReal r :=
    bondDeviation_le_add_linkDist.trans
      ((add_le_add le_rfl (ENNReal.ofReal_le_ofReal hdist)).trans hmargin)
  have hdev' : bondDeviation V' W' b' ≤ ENNReal.ofReal r := le_self_add.trans hmargin
  have hhalf := ENNReal.ofReal_le_ofReal hr
  have hdiff := norm_bondLog_sub_bondLog_le (hdev.trans hhalf) (hdev'.trans hhalf)
  refine ⟨hdev, ?_⟩
  calc
    ‖bondLog V W b‖ ≤ ‖bondLog V' W' b'‖ + ‖bondLog V W b - bondLog V' W' b'‖ :=
      sub_le_iff_le_add'.1 (norm_sub_norm_le _ _)
    _ < δ + 12 * d := add_lt_add_of_lt_of_le hlog
      (hdiff.trans (mul_le_mul_of_nonneg_left hdist (by norm_num)))

namespace Label.IsSmallOld

variable [CompactSpace G.carrier] {CA CB : CubeSystem} {nA nB : ℕ}
  {ℓA : Label CA nA} {ℓB : Label CB nB} {PA PB : ROperationParams}
  {XA : Finset (CA.pi nA ℓA.ord_le).Idx} {XB : Finset (CB.pi nB ℓB.ord_le).Idx}
  (hXA : ℓA.IsSmallOld PA.toOperationParams XA) (hXB : ℓB.IsSmallOld PB.toOperationParams XB)
  (hLA : 28 ≤ CA.L) (hLB : 28 ≤ CB.L)

section Tree

variable {R : SignedPerm (Fin 4)} {V₀ V : Data G CA.toScales}

include hXA hLA in
/-- Every tree edge passes the sharp bond test of Core `def:box-fluctuation`(iv).
The tree gauge makes the quotient one, so its series converges and its logarithm is zero. -/
theorem isBoxBondSmall_of_mem_boxTree {i : ℕ} {hi : i ≤ CA.k}
    {b : Fin 4 × Site (CA.cellNum i)} (hb : b ∈ ℓA.boxTree PA.toOperationParams XA R i hi) :
    ℓA.IsBoxBondSmall PA XA R V₀ V i b := by
  have heq := (hXA.isBoxTreeGauge_boxTreeGauge hLA R V₀ V).2 i hi b hb
  rw [IsBoxBondSmall, boxFluctuation, boxGaugedData_def]
  constructor
  · rw [bondDeviation, heq]
    exact (bondDeviation_self (V₀ i) b).trans_lt zero_lt_one
  · rw [bondLog, heq]
    change ‖bondLog (V₀ i) (V₀ i) b‖ < _
    rw [bondLog_self, norm_zero]
    exact PA.δ'_pos nA

/-- A failure of the box test is witnessed off the tree (Core `def:box-fluctuation`(iv),
Supplement `eq:excess-tests`). At this point the series might still fail to converge. -/
theorem exists_not_isBoxBondSmall_of_boxFluctuationTest_eq_zero
    (h : hXA.boxFluctuationTest hLA R V₀ V = 0) :
    ∃ i, ∃ hi : i ≤ CA.k, ∃ b ∈ hXA.boxBonds hLA i hi,
      b ∉ ℓA.boxTree PA.toOperationParams XA R i hi ∧
      ¬ ℓA.IsBoxBondSmall PA XA R V₀ V i b := by
  have hfail := (hXA.boxFluctuationTest_eq_zero_iff hLA).1 h
  push Not at hfail
  obtain ⟨i, hi, b, hb, hbad⟩ := hfail
  exact ⟨i, hi, b, hb, fun ht ↦ hbad (hXA.isBoxBondSmall_of_mem_boxTree hLA ht), hbad⟩

end Tree

variable (R S : SignedPerm (Fin 4)) (V₀ V : Data G CA.toScales) (W₀ W : Data G CB.toScales)
  (d r : ℝ)

local notation "VA" => (ℓA.boxGaugedData PA.toOperationParams XA R V₀ V)
local notation "VB" => (ℓB.boxGaugedData PB.toOperationParams XB S W₀ W)

/-- The box shell in the proof of Supplement `eq:excess-tests`. If B passes and A fails,
a nontree bond of A lies in the closed logarithmic shell of width `12 d` and its deviation
is at most `r`. We assume B's threshold is at most A's. At shared scales of shifted runs,
[WL] `lem:shared-parameters`(i) gives equality (`ParameterConstants.TubeSetting.IsShift.δ'_succ`).
The link comparison after tree gauging is assumed here (expected from the comparison
preceding `eq:excess-tests`), as is a margin of `d` within radius `r` for each B partner. -/
theorem exists_boxFluctuation_mem_shell_of_test_change
    (hδ : PB.δ' nB ≤ PA.δ' nA) (hr : r ≤ 1 / 2)
    (hB : hXB.boxFluctuationTest hLB S W₀ W = 1)
    (hA : hXA.boxFluctuationTest hLA R V₀ V = 0)
    (hmatch : ∀ i (hi : i ≤ CA.k), ∀ b ∈ hXA.boxBonds hLA i hi,
      b ∉ ℓA.boxTree PA.toOperationParams XA R i hi →
      ∃ j, ∃ hj : j ≤ CB.k, ∃ c ∈ hXB.boxBonds hLB j hj,
        bondDeviation (VB j) (W₀ j) c + ENNReal.ofReal d ≤ ENNReal.ofReal r ∧
        linkDist (VA i) (VB j) b c + linkDist (V₀ i) (W₀ j) b c ≤ d) :
    ∃ i, ∃ hi : i ≤ CA.k, ∃ b ∈ hXA.boxBonds hLA i hi,
      b ∉ ℓA.boxTree PA.toOperationParams XA R i hi ∧
      bondDeviation (VA i) (V₀ i) b ≤ ENNReal.ofReal r ∧
      ‖ℓA.boxFluctuation PA.toOperationParams XA R V₀ V i b‖ ∈
        Set.Icc (PA.δ' nA) (PA.δ' nA + 12 * d) := by
  obtain ⟨i, hi, b, hb, ht, hbad⟩ :=
    hXA.exists_not_isBoxBondSmall_of_boxFluctuationTest_eq_zero hLA hA
  obtain ⟨j, hj, c, hc, hmargin, hdist⟩ := hmatch i hi b hb ht
  have hlog := ((hXB.boxFluctuationTest_eq_one_iff hLB).1 hB j hj c hc).2
  obtain ⟨hdev, hupper⟩ := bondDeviation_le_and_norm_bondLog_lt_add_of_linkDist_le
    hr hmargin hdist (hlog.trans_le hδ)
  have hconv : bondDeviation (VA i) (V₀ i) b < 1 :=
    hdev.trans_lt (ENNReal.ofReal_lt_one.2 (hr.trans_lt (by norm_num)))
  refine ⟨i, hi, b, hb, ht, hdev, ?_, hupper.le⟩
  exact not_lt.1 fun h ↦ hbad ⟨hconv, h⟩

/-- The box shell of Supplement `eq:excess-tests` under the scalar smallness condition
`PA.δ' nA + d ≤ r ≤ 1/2`. We assume B's threshold is at most A's. At shared scales of
shifted runs, [WL] `lem:shared-parameters`(i) gives equality
(`ParameterConstants.TubeSetting.IsShift.δ'_succ`).
The link comparison after gauging is assumed here (expected from the comparison preceding
`eq:excess-tests`). For a passing B bond, Core `lem:logarithm`(iii) bounds the deviation by
the logarithm norm, so the scalar bound supplies the margin. -/
theorem exists_boxFluctuation_mem_shell_of_threshold_add_le
    (hδ : PB.δ' nB ≤ PA.δ' nA) (hd : 0 ≤ d) (hsmall : PA.δ' nA + d ≤ r) (hr : r ≤ 1 / 2)
    (hB : hXB.boxFluctuationTest hLB S W₀ W = 1)
    (hA : hXA.boxFluctuationTest hLA R V₀ V = 0)
    (hmatch : ∀ i (hi : i ≤ CA.k), ∀ b ∈ hXA.boxBonds hLA i hi,
      b ∉ ℓA.boxTree PA.toOperationParams XA R i hi →
      ∃ j, ∃ hj : j ≤ CB.k, ∃ c ∈ hXB.boxBonds hLB j hj,
        linkDist (VA i) (VB j) b c + linkDist (V₀ i) (W₀ j) b c ≤ d) :
    ∃ i, ∃ hi : i ≤ CA.k, ∃ b ∈ hXA.boxBonds hLA i hi,
      b ∉ ℓA.boxTree PA.toOperationParams XA R i hi ∧
      bondDeviation (VA i) (V₀ i) b ≤ ENNReal.ofReal r ∧
      ‖ℓA.boxFluctuation PA.toOperationParams XA R V₀ V i b‖ ∈
        Set.Icc (PA.δ' nA) (PA.δ' nA + 12 * d) := by
  refine hXA.exists_boxFluctuation_mem_shell_of_test_change hXB hLA hLB R S V₀ V W₀ W d r
    hδ hr hB hA ?_
  intro i hi b hb ht
  obtain ⟨j, hj, c, hc, hdist⟩ := hmatch i hi b hb ht
  refine ⟨j, hj, c, hc, ?_, hdist⟩
  obtain ⟨hconv, hlog⟩ := (hXB.boxFluctuationTest_eq_one_iff hLB).1 hB j hj c hc
  have hdev := bondDeviation_le_of_norm_bondLog_le hconv (hlog.trans_le hδ).le
  refine (add_le_add hdev le_rfl).trans ?_
  rw [← ENNReal.ofReal_add (PA.δ'_pos nA).le hd]
  exact ENNReal.ofReal_le_ofReal hsmall

end Label.IsSmallOld

end CoreLean.WilsonLoop
