module

public import CoreLean.WilsonLoop.Core.ChainMembers
public import CoreLean.WilsonLoop.Core.FirstStepLayer
public import CoreLean.WilsonLoop.Core.HistoryInductionSum
public import CoreLean.WilsonLoop.Core.HistoryLayerPlaquettes
public import CoreLean.WilsonLoop.Core.HistoryStepLayers
public import CoreLean.WilsonLoop.Core.StepTopLayer
public import CoreLean.WilsonLoop.Core.StepPlaquettes
public import CoreLean.WilsonLoop.Proof.HistoryBlockRun
public import CoreLean.WilsonLoop.Proof.HistoryRegularRun

/-!
# The plaquettes of the background along the run of a tube — `prop:history-regular`(ii)

The part (ii) of `prop:history-regular` (Core) bounds the minimal configuration `U` for data with
a history layer by layer, `A_j(U) ≤ B₃ ε̄_j + (5 C₃₄ + 5) ε_j ≤ K_b ε̄_j`
(`eq:layer-plaquettes-all`).  The Core proves it by an induction on the formation of the label, with
the bound `eq:history-induction`, which a step increases by the term of `lem:step-plaquettes` and an
operation by that of `lem:join-plaquettes`; the two sums of the bound are at most `5 ε_j` each.
This file states the proposition for the runs of the tubes, as the part (i) is stated in
`Proof/HistoryRegularRun.lean`, and reduces it to the two increments along the runs.

## Main definitions

* `ParameterConstants.TubeSetting.historyInductionBound`: the bound of `eq:history-induction`
  along the run of a tube, with the sum over the steps up to an order `m` and the sum over the
  operations of the orders below an order `l`.
* `MinimiserConstants.IsHistoryPlaquetteConstants`: the part (ii) holds with the numbers along the
  runs; `MinimiserConstants.IsHistoryInductionConstants`: the bound `eq:history-induction` does.
* `MinimiserConstants.IsHistoryStepIncrement`, `MinimiserConstants.IsHistoryBlockIncrement`: the
  steps, and the operations, keep the bound `eq:history-induction` along the runs
  (`HistoryNumbers.StepIncrement`, `HistoryNumbers.BlockIncrement`).

## Main statements

* `MinimiserConstants.eventually_exists_isHistoryPlaquetteConstants`:
  **`prop:history-regular`(ii)**, from
  `MinimiserConstants.eventually_exists_isHistoryInductionConstants`, the induction
  `eq:history-induction`, by
  `MinimiserConstants.IsHistoryInductionConstants.isHistoryPlaquetteConstants`, the bounds of its
  two sums (`historyStepSum_le`, `historyJoinSum_le`), with `lem:cascade-factor`(i) along the tube
  (`ParameterConstants.TubeSetting.couplingThreshold_ref_le_mul_sqrt`).
* `MinimiserConstants.eventually_exists_isHistoryInductionConstants`: the induction, from the two
  increments (`MinimiserConstants.isHistoryInductionConstants_of_increment`, by
  `HistoryNumbers.historyLayerPlaquettes_of_increment`):
  `MinimiserConstants.eventually_exists_isHistoryStepIncrement` and
  `MinimiserConstants.eventually_exists_isHistoryBlockIncrement` (`lem:join-plaquettes`).
* `MinimiserConstants.eventually_exists_isHistoryBlockIncrement`: the increment of an operation,
  from the bounds of its layers (`HistoryNumbers.blockIncrement_of_layers`):
  `MinimiserConstants.eventually_operationLayerBound` (the layers `h(n) ≤ j ≤ n`,
  `thm:minimiser`(i)) and `MinimiserConstants.eventually_exists_blockLayerIncrement` (the layers
  `j < h(n)`, `lem:join-plaquettes`), with the arithmetic of the bound
  (`IsHistoryPlaquetteNumbers.historyInductionBound_le_Kb`,
  `IsHistoryPlaquetteNumbers.mul_δ_le_historyInductionBound`,
  `IsHistoryPlaquetteNumbers.add_join_le_historyInductionBound`).  The three statements take the
  rate `O.δ₂` of `lem:old-tests` at most the rate `δ₂` of `thm:background-field`, the Core's single
  rate (see the docstring of `eventually_exists_isHistoryBlockIncrement`).
* `MinimiserConstants.eventually_exists_isHistoryStepIncrement`: the increment of a step, from the
  bounds of its layers (`HistoryNumbers.stepIncrement_of_layers`):
  `MinimiserConstants.eventually_exists_stepLayerIncrement` (the lower layers and the first step,
  `lem:step-plaquettes`: `DensityConstants.stepLayerIncrement` and
  `DensityConstants.firstStepLayer`) and `MinimiserConstants.eventually_stepTopLayer` (the top
  layer, `lem:old-tests`(ii), `DensityConstants.stepTopLayer`; for one `K` at which
  `thm:minimiser` holds, `MinimiserConstants.IsMinimalOrbit.stepTopLayer`).  `lem:step-plaquettes`
  is proved from `lem:two-minimisers`(ii)
  (`MinimiserConstants.TwoMinimisersComparison.stepPlaquettes`, `Core/StepPlaquettes.lean`).

## Implementation notes

* **The sums.**  The Core's `eq:history-induction` for a label of the order `m` has the sum over
  the steps up to the order `m - 1` and the sum over the operations of the formation.  The bound
  here at the order `m` (`historyInductionBound` at `m` and `m + 1`) has the same sum over the steps
  and the sum over all the orders `n ≤ m` with `h(n) = n - N(n) > j`, whether the formation has an
  operation of the order `n` or not; at the start of a block of operations of the order `m` the
  sum stops at `m - 1`.  The final bound (`IsHistoryInductionConstants`) is that of the order `k`.
* **Blocks of operations.**  A formation may have several consecutive operations of one order, which
  the Core's proof excludes (see `HistoryNumbers.BlockIncrement`); the bound counts a block as one
  operation, the increment of an operation being taken from the start of its block.

## References

* Core, `prop:history-regular`, `eq:history-induction`, `lem:step-plaquettes`,
  `eq:step-plaquettes-data`, `lem:join-plaquettes`, `eq:join-smallness`, `eq:join-room`,
  `lem:cascade-factor`, `lem:old-tests`, `thm:minimiser`, `eq:a-star`, `def:history`.
-/

@[expose] public section

open scoped ENNReal Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)

/-- **The bound of `eq:history-induction` along the run of a tube** (Core, the proof of
`prop:history-regular`(ii)), with the numbers `B₃` and `C₃₄`, at the layer `j`:

`B₃ ε̄_j + C₃₄ ∑_{n=j}^{m-1} L^{-16 max {n-j-2, 0}} ε_n
  + ∑_n L^{-16 max {h(n)-j-2, 0}} (1 + (h(n)-j)^{1/2}) ε_j / (2 N(n)²)`,

the last sum over the orders `n < l` with `h(n) = n - N(n) > j`, with the depths `N(n)` of the
operations of the run (`historyStepSum`, `historyJoinSum`).  For a label of the order `m` the bound
is that at `m` and `l = m + 1`, and `l = m` at the start of a block of operations of the order
`m`. -/
def historyInductionBound (B₃ C₃₄ : ℝ) (m l j : ℕ) : ℝ :=
  B₃ * PC.admissibleConstants.cascadeBackgroundThreshold L S.ref j +
    C₃₄ * historyStepSum L (fun n ↦ (𝔇.c.ε n).toReal) j m +
      historyJoinSum L (fun n ↦ (𝔇.op n).depth) j l * (𝔇.c.ε j).toReal

/-- The bound of `eq:history-induction` grows with the orders of its two sums, for `C₃₄ ≥ 0`. -/
theorem historyInductionBound_mono {B₃ C₃₄ : ℝ} (hC₃₄ : 0 ≤ C₃₄) {m m' l l' : ℕ} (hm : m ≤ m')
    (hl : l ≤ l') (j : ℕ) :
    S.historyInductionBound 𝔇 B₃ C₃₄ m l j ≤ S.historyInductionBound 𝔇 B₃ C₃₄ m' l' j := by
  have hε (n : ℕ) : 0 ≤ (𝔇.c.ε n).toReal := ENNReal.toReal_nonneg
  have h₁ := mul_le_mul_of_nonneg_left (historyStepSum_mono L hε j hm) hC₃₄
  have h₂ := mul_le_mul_of_nonneg_right (historyJoinSum_mono L (fun n ↦ (𝔇.op n).depth) j hl) (hε j)
  unfold historyInductionBound
  linarith

variable {S 𝔇}

/-- **`ε_j ≤ ε̄_j` along a tube** (Core `lem:cascade-factor`(i)): `ε_j ≤ δ̄_j ≤ ε̄_j`. -/
theorem IsRunData.toReal_ε_le_cascadeBackgroundThreshold (hR : S.IsRunData 𝔇) (j : ℕ) :
    (𝔇.c.ε j).toReal ≤ PC.admissibleConstants.cascadeBackgroundThreshold L S.ref j := by
  have hlog : 1 ≤ Real.log (S.ref j ^ (-2 : ℤ)) := one_le_two.trans (S.two_le_log_ref j)
  rw [hR.toReal_ε]
  exact (AdmissibleConstants.couplingThreshold_le_cascadeThreshold (a := PC.admissibleConstants)
    PC.odd_L.pos (S.ref_pos j) hlog).trans
      (AdmissibleConstants.cascadeThreshold_le_cascadeBackgroundThreshold PC.odd_L.pos
        (S.ref_pos j) hlog)

/-- **`2 ε_j ≤ ε̄_j` along a tube** (Core, the proof of `prop:history-regular`(ii), "the top
layer": `2 B₃ ε_{n+1} ≤ B₃ ε̄_{n+1}`): `ε̄_j = (log ĝ_j⁻²) δ̄_j` with `log ĝ_j⁻² ≥ 2` and
`ε_j ≤ δ̄_j`. -/
theorem IsRunData.two_mul_toReal_ε_le_cascadeBackgroundThreshold (hR : S.IsRunData 𝔇) (j : ℕ) :
    2 * (𝔇.c.ε j).toReal ≤ PC.admissibleConstants.cascadeBackgroundThreshold L S.ref j := by
  have hlog := S.two_le_log_ref j
  have hε : (𝔇.c.ε j).toReal ≤ PC.admissibleConstants.cascadeThreshold L S.ref j := by
    rw [hR.toReal_ε]
    exact AdmissibleConstants.couplingThreshold_le_cascadeThreshold (a := PC.admissibleConstants)
      PC.odd_L.pos (S.ref_pos j) (one_le_two.trans hlog)
  rw [AdmissibleConstants.cascadeBackgroundThreshold]
  have := (ENNReal.toReal_nonneg : 0 ≤ (𝔇.c.ε j).toReal)
  nlinarith

/-- **`δ̄_n ≤ ε̄_n ≤ c_h` along a tube** (Core, the proof of `prop:history-regular`:
`lem:cascade-factor`(i) and the first condition of `eq:join-room`). -/
theorem IsHistoryPlaquetteNumbers.δ_le_ch {Hc : HistoryPlaquetteConstants} (hR : S.IsRunData 𝔇)
    (hn : S.IsHistoryPlaquetteNumbers 𝔇 Hc) {n : ℕ} (hk : n ≤ S.k) : 𝔇.δ n ≤ Hc.ch := by
  rw [hR.δ_eq]
  exact (AdmissibleConstants.cascadeThreshold_le_cascadeBackgroundThreshold PC.odd_L.pos
    (S.ref_pos n) (one_le_two.trans (S.two_le_log_ref n))).trans (hn.join_room_one n hk)

/-- **The bound `eq:history-induction` of the order `k` is at most `B₃ ε̄_j + (5 C₃₄ + 5) ε_j`**
(Core, the proof of `prop:history-regular`(ii)): the sum over the steps is at most `5 ε_j`
(`historyStepSum_le`, by `lem:cascade-factor`(i), `ε_n ≤ (1 + β₀) (n - j)^{1/2} ε_j`, and
`1 + β₀ ≤ √2`), and the sum over the operations at most `5 ε_j` (`historyJoinSum_le`), for
`C₃₄ ≥ 0`. -/
theorem IsRunData.historyInductionBound_le (hR : S.IsRunData 𝔇) {B₃ C₃₄ : ℝ} (hC₃₄ : 0 ≤ C₃₄)
    (j : ℕ) :
    S.historyInductionBound 𝔇 B₃ C₃₄ S.k (S.k + 1) j ≤
      B₃ * PC.admissibleConstants.cascadeBackgroundThreshold L S.ref j +
        (5 * C₃₄ + 5) * (𝔇.c.ε j).toReal := by
  have hε (j : ℕ) : 0 ≤ (𝔇.c.ε j).toReal := ENNReal.toReal_nonneg
  have hstep : historyStepSum L (fun n ↦ (𝔇.c.ε n).toReal) j S.k ≤ 5 * (𝔇.c.ε j).toReal := by
    refine historyStepSum_le PC.three_le_L (hε j) (c := 1 + PC.β₀) (by linarith [PC.β₀_pos])
      (by linarith [PC.β₀_le]) fun n hjn hnk ↦ ?_
    simp only [hR.toReal_ε]
    exact S.couplingThreshold_ref_le_mul_sqrt PC.A₀_pos.le PC.p₀_nonneg hjn hnk.le
  have hjoin := historyJoinSum_le (by linarith [PC.three_le_L] : 2 ≤ L)
    (fun n ↦ (𝔇.op n).depth) j (S.k + 1)
  have h₁ := mul_le_mul_of_nonneg_left hstep hC₃₄
  have h₂ := mul_le_mul_of_nonneg_right hjoin (hε j)
  unfold historyInductionBound
  linarith

/-! ### The bounds at an operation -/

variable {Hc : HistoryPlaquetteConstants}

/-- **The bound at the start of a block of operations of the order `n` is at most `K_b ε̄_n`**
(Core, the proof of `prop:history-regular`(ii), "an operation of an order `n`: the background":
"by the hypothesis of the induction and `lem:cascade-factor`(i), ... `≤ K_b ε̄_n (a₀/a_i)²`"): the
bound `eq:history-induction` at the layer `j ≤ n` is at most
`B₃ ε̄_j + (5 C₃₄ + 5) ε_j ≤ K_b ε̄_j ≤ K_b ε̄_n`, for `B₃, C₃₄ ≥ 0`. -/
theorem IsHistoryPlaquetteNumbers.historyInductionBound_le_Kb (hR : S.IsRunData 𝔇)
    (hn : S.IsHistoryPlaquetteNumbers 𝔇 Hc) {B₃ : ℝ} (hB₃ : 0 ≤ B₃) (hC₃₄ : 0 ≤ Hc.C₃₄)
    {m l j n : ℕ} (hm : m ≤ S.k) (hl : l ≤ S.k + 1) (hjn : j ≤ n) :
    S.historyInductionBound 𝔇 B₃ Hc.C₃₄ m l j ≤
      Hc.Kb B₃ * PC.admissibleConstants.cascadeBackgroundThreshold L S.ref n := by
  have h₁ := (S.historyInductionBound_mono 𝔇 (B₃ := B₃) hC₃₄ hm hl j).trans
    (hR.historyInductionBound_le (B₃ := B₃) hC₃₄ j)
  have hεj := hR.toReal_ε_le_cascadeBackgroundThreshold j
  have hε₀ : 0 ≤ (𝔇.c.ε j).toReal := ENNReal.toReal_nonneg
  have hjn' := hn.cascadeBackgroundThreshold_le hjn
  have h₂ : 0 ≤ 5 * Hc.C₃₄ + 5 := by linarith
  rw [HistoryPlaquetteConstants.Kb]
  nlinarith [mul_le_mul_of_nonneg_left hεj h₂, mul_le_mul_of_nonneg_left hjn' hB₃,
    mul_le_mul_of_nonneg_left hjn' h₂, mul_nonneg hB₃ (hε₀.trans (hεj.trans hjn'))]

/-- **The new background in the layers `h(n) ≤ j ≤ n`** (Core, the proof of
`prop:history-regular`(ii), "an operation of an order `n`: the background": "`B₃ δ̄_n ≤ B₃ ε̄_l`,
by `eq:cascade-factor-bounds`, which is more than `eq:history-induction` asks for"): at an active
order `n ≤ k`, `B₃ δ̄_n` is at most the bound `eq:history-induction` at the layers
`n - N(n) ≤ j ≤ n`, for `B₃, C₃₄ ≥ 0`. -/
theorem IsHistoryPlaquetteNumbers.mul_δ_le_historyInductionBound (hR : S.IsRunData 𝔇)
    (hn : S.IsHistoryPlaquetteNumbers 𝔇 Hc) {B₃ : ℝ} (hB₃ : 0 ≤ B₃) (hC₃₄ : 0 ≤ Hc.C₃₄)
    {n j : ℕ} (hnk : n ≤ S.k) (hact : (𝔇.op n).IsActive S.cubeSystem n)
    (hj : n - (𝔇.op n).depth ≤ j) (hjn : j ≤ n) (m l : ℕ) :
    B₃ * 𝔇.δ n ≤ S.historyInductionBound 𝔇 B₃ Hc.C₃₄ m l j := by
  have hδ : 𝔇.δ n ≤ PC.admissibleConstants.cascadeBackgroundThreshold L S.ref j := by
    rw [hR.δ_eq]
    exact (hn.cascadeFactorBounds n hnk hact).cascadeThreshold_le j hj hjn
  have hstep := mul_nonneg hC₃₄
    (historyStepSum_nonneg L (fun n ↦ ENNReal.toReal_nonneg (a := 𝔇.c.ε n)) j m)
  have hjoin := mul_nonneg (historyJoinSum_nonneg L (fun n ↦ (𝔇.op n).depth) j l)
    (ENNReal.toReal_nonneg (a := 𝔇.c.ε j))
  have := mul_le_mul_of_nonneg_left hδ hB₃
  unfold historyInductionBound
  linarith

/-- **The increment of `lem:join-plaquettes` is at most the term of the operation** (Core, the
proof of `prop:history-regular`(ii), "an operation of an order `n`: the background": "the increase
is at most `L^{-16 max {h-l-2, 0}} θ_n ε_n` ... So the increase is at most the term of this
operation in `eq:history-induction`"): at an order `n ≤ k` and a layer `j < h(n) = n - N(n)`,

`C₃₅ (K_b + B₃) e^{-¼ δ₂ M R_n} L^{-16 max {n-j-2, 0}} ε̄_n`

added to the bound at the start of the block of operations of the order `n` is at most the bound
after it, for `C₃₄, C₃₅ ≥ 0` and a rate `δ₂` at least that of `lem:old-tests` in the third
condition of `eq:join-room`: `ε_n ≤ (1 + β₀) (n - j)^{1/2} ε_j` (`lem:cascade-factor`(i)) and
`4 C₃₅ (K_b + B₃) N(n)^{5/2} e^{-¼ δ₂ M R_n} ε̄_n ≤ ε_n`. -/
theorem IsHistoryPlaquetteNumbers.add_join_le_historyInductionBound (hR : S.IsRunData 𝔇)
    (hn : S.IsHistoryPlaquetteNumbers 𝔇 Hc) (hC₃₄ : 0 ≤ Hc.C₃₄) (hC₃₅ : 0 ≤ Hc.C₃₅) {δ₂ : ℝ}
    (hδ₂ : 𝔇.O.δ₂ ≤ δ₂) {n j : ℕ} (hnk : n ≤ S.k) (hj : j < n - (𝔇.op n).depth) :
    S.historyInductionBound 𝔇 𝔇.c.minimiser.B₃ Hc.C₃₄ n n j +
        Hc.C₃₅ * (Hc.Kb 𝔇.c.minimiser.B₃ + 𝔇.c.minimiser.B₃) *
          Real.exp (-(δ₂ * S.cubeSystem.M * S.cubeSystem.R n) / 4) * oldLayerDecay L n j *
            PC.admissibleConstants.cascadeBackgroundThreshold L S.ref n ≤
      S.historyInductionBound 𝔇 𝔇.c.minimiser.B₃ Hc.C₃₄ n (n + 1) j := by
  set B₃ := 𝔇.c.minimiser.B₃
  set N := (𝔇.op n).depth with hN
  set s := n - N - j
  have hN₁ : 1 ≤ N := (𝔇.op n).one_le_depth
  have hL : 1 ≤ L := PC.odd_L.pos
  have hε (i : ℕ) : 0 ≤ (𝔇.c.ε i).toReal := ENNReal.toReal_nonneg
  have hεbar : 0 ≤ PC.admissibleConstants.cascadeBackgroundThreshold L S.ref n :=
    (hε n).trans (hR.toReal_ε_le_cascadeBackgroundThreshold n)
  have hX : 0 ≤ Hc.C₃₅ * (Hc.Kb B₃ + B₃) := mul_nonneg hC₃₅ (by
    have := 𝔇.c.minimiser.one_le_B₃
    rw [HistoryPlaquetteConstants.Kb]
    linarith)
  -- the rate `δ₂` is at least that of `lem:old-tests`
  have hexp : Real.exp (-(δ₂ * S.cubeSystem.M * S.cubeSystem.R n) / 4) ≤
      Real.exp (-(𝔇.O.δ₂ * S.cubeSystem.M * S.cubeSystem.R n) / 4) :=
    Real.exp_le_exp.2 (by gcongr)
  -- the third condition of `eq:join-room`
  have hroom := hn.join_room_three n hnk
  have hP : 0 < ((N : ℕ) : ℝ) ^ ((5 : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hN₁) _
  have hθ : Hc.C₃₅ * (Hc.Kb B₃ + B₃) * Real.exp (-(δ₂ * S.cubeSystem.M * S.cubeSystem.R n) / 4) *
      PC.admissibleConstants.cascadeBackgroundThreshold L S.ref n ≤
        (𝔇.c.ε n).toReal / (4 * (N : ℝ) ^ ((5 : ℝ) / 2)) := by
    rw [le_div_iff₀ (by positivity)]
    calc _ ≤ Hc.C₃₅ * (Hc.Kb B₃ + B₃) *
          Real.exp (-(𝔇.O.δ₂ * S.cubeSystem.M * S.cubeSystem.R n) / 4) *
          PC.admissibleConstants.cascadeBackgroundThreshold L S.ref n *
            (4 * (N : ℝ) ^ ((5 : ℝ) / 2)) := by gcongr
      _ ≤ _ := le_of_eq_of_le (by ring) hroom
  -- `lem:cascade-factor`(i): `ε_n ≤ (1 + β₀) (n - j)^{1/2} ε_j`, with `n - j = s + N`
  have hεn : (𝔇.c.ε n).toReal ≤ (1 + PC.β₀) * √((s + N : ℕ) : ℝ) * (𝔇.c.ε j).toReal := by
    rw [show s + N = n - j by omega]
    simp only [hR.toReal_ε]
    exact S.couplingThreshold_ref_le_mul_sqrt PC.A₀_pos.le PC.p₀_nonneg (by omega) hnk
  -- `L^{-16 max {n-j-2, 0}} ≤ L^{-16 max {s-2, 0}}`
  have hdecay : oldLayerDecay L n j ≤ ((L : ℝ) ^ (16 * (s - 2)))⁻¹ :=
    oldLayerDecay_anti L j (by omega : n - N ≤ n)
  have hterm := mul_mul_sqrt_div_le_mul_one_add_sqrt_div (c := 1 + PC.β₀) (by linarith [PC.β₀_le])
    (s := s) hN₁ (A := ((L : ℝ) ^ (16 * (s - 2)))⁻¹) (by positivity)
  have hinc : Hc.C₃₅ * (Hc.Kb B₃ + B₃) *
      Real.exp (-(δ₂ * S.cubeSystem.M * S.cubeSystem.R n) / 4) * oldLayerDecay L n j *
        PC.admissibleConstants.cascadeBackgroundThreshold L S.ref n ≤
      historyJoinTerm L s / (2 * (N : ℝ) ^ 2) * (𝔇.c.ε j).toReal := by
    calc _ = oldLayerDecay L n j * (Hc.C₃₅ * (Hc.Kb B₃ + B₃) *
          Real.exp (-(δ₂ * S.cubeSystem.M * S.cubeSystem.R n) / 4) *
            PC.admissibleConstants.cascadeBackgroundThreshold L S.ref n) := by ring
      _ ≤ ((L : ℝ) ^ (16 * (s - 2)))⁻¹ *
          ((1 + PC.β₀) * √((s + N : ℕ) : ℝ) * (𝔇.c.ε j).toReal /
            (4 * (N : ℝ) ^ ((5 : ℝ) / 2))) :=
        mul_le_mul hdecay (hθ.trans (div_le_div_of_nonneg_right hεn (by positivity)))
          (mul_nonneg (mul_nonneg hX (Real.exp_pos _).le) hεbar) (by positivity)
      _ = ((L : ℝ) ^ (16 * (s - 2)))⁻¹ * ((1 + PC.β₀) * √((s + N : ℕ) : ℝ)) /
          (4 * (N : ℝ) ^ ((5 : ℝ) / 2)) * (𝔇.c.ε j).toReal := by ring
      _ ≤ ((L : ℝ) ^ (16 * (s - 2)))⁻¹ * (1 + √(s : ℝ)) / (2 * (N : ℝ) ^ 2) *
          (𝔇.c.ε j).toReal := mul_le_mul_of_nonneg_right hterm (hε j)
      _ = historyJoinTerm L s / (2 * (N : ℝ) ^ 2) * (𝔇.c.ε j).toReal := by
        rw [historyJoinTerm, mul_div_assoc]
  have hsum := historyJoinSum_succ L (fun n ↦ (𝔇.op n).depth) j n
  simp only [← hN, hj, ↓reduceIte] at hsum
  unfold historyInductionBound
  rw [hsum]
  linarith

end ParameterConstants.TubeSetting

/-- **The numbers of `prop:history-regular`(ii)** (Core, `eq:layer-plaquettes-all`) for the numbers
`K` of `thm:minimiser`, the block size `M_c = L^{eMc}` and the numbers `O` of `lem:old-tests`: for
all run data of the tubes with these numbers (`ForallRuns`) which satisfy the hypotheses of the
proposition with `Hc` (`TubeSetting.IsHistoryPlaquetteNumbers`), the minimal configuration `U`
on `W⁺` in the axial gauge for data of a label of an order `m ≥ 1` with a history at which
`χ_m(Ω_m)` does not vanish satisfies, for every `j ≤ m`,

`A_j(U) ≤ B₃ ε̄_j + (5 C₃₄ + 5) ε_j ≤ K_b ε̄_j`,  `K_b = 3 B₃ + 5 C₃₄ + 5`,

with the suprema `A_j(U)` over the plaquettes whose lowest layer is `j`
(`HistoryNumbers.HistoryLayerPlaquettes`). -/
def MinimiserConstants.IsHistoryPlaquetteConstants {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L)
    (eMc : ℕ) (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) : Prop :=
  K.ForallRuns eMc O fun {PC} S 𝔇 ↦ S.IsHistoryPlaquetteNumbers 𝔇 Hc →
    𝔇.c.historyNumbers.HistoryLayerPlaquettes (fun j ↦
      K.B₃ * PC.admissibleConstants.cascadeBackgroundThreshold L S.ref j +
        (5 * Hc.C₃₄ + 5) * (𝔇.c.ε j).toReal) ∧
    ∀ j ≤ S.k,
      K.B₃ * PC.admissibleConstants.cascadeBackgroundThreshold L S.ref j +
          (5 * Hc.C₃₄ + 5) * (𝔇.c.ε j).toReal ≤
        Hc.Kb K.B₃ * PC.admissibleConstants.cascadeBackgroundThreshold L S.ref j

/-- Numbers of `prop:history-regular`(ii) for `K`, `M_c` and `O` are numbers of the part (ii) for
the numbers of run data which have them (`RunData.HasPreCouplingNumbers`). -/
theorem RunData.HasPreCouplingNumbers.isHistoryPlaquetteConstants {C : CubeSystem}
    {𝔇 : RunData C G} {r : ℝ} {K : MinimiserConstants G r C.L} {eMc : ℕ} {O : OldTestsConstants}
    (h : 𝔇.HasPreCouplingNumbers K eMc O) {Hc : HistoryPlaquetteConstants}
    (hHc : K.IsHistoryPlaquetteConstants eMc O Hc) :
    𝔇.c.minimiser.IsHistoryPlaquetteConstants 𝔇.c.eMc 𝔇.O Hc :=
  h.transport (p := fun _ _ K eMc O ↦ K.IsHistoryPlaquetteConstants eMc O Hc)
    (hr := h.r_eq ▸ 𝔇.c.hr) hHc

/-- **The numbers of the induction of `prop:history-regular`(ii)** (Core, `eq:history-induction`),
for the numbers `K` of `thm:minimiser`, the block size `M_c = L^{eMc}` and the numbers `O` of
`lem:old-tests`: for all run data of the tubes with these numbers (`ForallRuns`) which satisfy the
hypotheses of the proposition with `Hc` (`TubeSetting.IsHistoryPlaquetteNumbers`), the minimal
configuration `U` on `W⁺` in the axial gauge for data of a label of an order `m ≥ 1` with a history
at which `χ_m(Ω_m)` does not vanish satisfies, for every `j ≤ m`,

`A_j(U) ≤ B₃ ε̄_j + C₃₄ ∑_{n=j}^{k-1} L^{-16 max {n-j-2, 0}} ε_n
  + ∑_n L^{-16 max {h(n)-j-2, 0}} (1 + (h(n)-j)^{1/2}) ε_j / (2 N(n)²)`,

the last sum over the orders `n ≤ k` with `h(n) = n - N(n) > j`, with the depths `N(n)` of the
operations of the run (`TubeSetting.historyInductionBound` at the order `k`).

The Core's `eq:history-induction` has the first sum up to the order `m - 1` of the label and the
second over the orders of the operations of its formation only; both sums here are at least
those (`historyStepSum_mono`, `historyJoinSum_mono`), and they are bounded in the same way
(`IsHistoryInductionConstants.isHistoryPlaquetteConstants`). -/
def MinimiserConstants.IsHistoryInductionConstants {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L)
    (eMc : ℕ) (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) : Prop :=
  K.ForallRuns eMc O fun S 𝔇 ↦ S.IsHistoryPlaquetteNumbers 𝔇 Hc →
    𝔇.c.historyNumbers.HistoryLayerPlaquettes
      (S.historyInductionBound 𝔇 K.B₃ Hc.C₃₄ S.k (S.k + 1))

/-- **`eq:history-induction` gives `eq:layer-plaquettes-all`** (Core, the proof of
`prop:history-regular`(ii)): the sum over the steps is at most `5 ε_j` (`historyStepSum_le`, by
`lem:cascade-factor`(i), `ε_n ≤ (1 + β₀) (n - j)^{1/2} ε_j`, and `1 + β₀ ≤ √2`), the sum over the
operations at most `5 ε_j` (`historyJoinSum_le`), and `B₃ ε̄_j + (5 C₃₄ + 5) ε_j ≤ K_b ε̄_j` since
`ε_j ≤ ε̄_j` (`lem:cascade-factor`(i)), for `C₃₄ ≥ 0`. -/
theorem MinimiserConstants.IsHistoryInductionConstants.isHistoryPlaquetteConstants {r : ℝ}
    {L : ℕ} {K : MinimiserConstants G r L} {eMc : ℕ} {O : OldTestsConstants}
    {Hc : HistoryPlaquetteConstants} (h : K.IsHistoryInductionConstants eMc O Hc)
    (hC₃₄ : 0 ≤ Hc.C₃₄) : K.IsHistoryPlaquetteConstants eMc O Hc := by
  intro PC S 𝔇 hK he hO hR hn
  refine ⟨(h S 𝔇 hK he hO hR hn).mono fun j _ ↦ hR.historyInductionBound_le hC₃₄ j,
    fun j _ ↦ ?_⟩
  -- `B₃ ε̄_j + (5 C₃₄ + 5) ε_j ≤ (3 B₃ + 5 C₃₄ + 5) ε̄_j`
  have hB₃ : 0 ≤ K.B₃ := zero_le_one.trans K.one_le_B₃
  have hεε := hR.toReal_ε_le_cascadeBackgroundThreshold j
  have hεbar := ENNReal.toReal_nonneg.trans hεε
  rw [HistoryPlaquetteConstants.Kb]
  linarith [mul_le_mul_of_nonneg_left hεε (by linarith : (0 : ℝ) ≤ 5 * Hc.C₃₄ + 5),
    mul_nonneg hB₃ hεbar]

/-- **A step keeps the bound `eq:history-induction` along the runs** (Core, the proof of
`prop:history-regular`(ii), "the first step" and "a step from an order `n ≥ 1`"), for the numbers
`K` of `thm:minimiser`, the block size `M_c = L^{eMc}` and the numbers `O` of `lem:old-tests`: for
all run data of the tubes with these numbers which satisfy the hypotheses of the proposition with
`Hc`, a step from a formation of a label of the order `n` whose data with a history have the bound
`eq:history-induction` of the order `n` gives data with the bound of the order `n + 1` at the start
of a block of operations (`HistoryNumbers.StepIncrement`, with `historyInductionBound` at `(m, m)`
and `(m, m + 1)`): it adds `C₃₄ L^{-16 max {n-j-2, 0}} ε_n` to `A_j` for `j ≤ n`
(`lem:step-plaquettes`), and `A_{n+1}(U) ≤ B₃ ε̄_{n+1}` (`lem:old-tests`(ii)). -/
def MinimiserConstants.IsHistoryStepIncrement {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L)
    (eMc : ℕ) (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) : Prop :=
  K.ForallRuns eMc O fun S 𝔇 ↦ S.IsHistoryPlaquetteNumbers 𝔇 Hc →
    𝔇.c.historyNumbers.StepIncrement (fun m ↦ S.historyInductionBound 𝔇 K.B₃ Hc.C₃₄ m m)
      (fun m ↦ S.historyInductionBound 𝔇 K.B₃ Hc.C₃₄ m (m + 1))

/-- **An operation keeps the bound `eq:history-induction` along the runs** (Core, the proof of
`prop:history-regular`(ii), "an operation of an order `n`: the background"), for the numbers `K` of
`thm:minimiser`, the block size `M_c = L^{eMc}` and the numbers `O` of `lem:old-tests`: for all run
data of the tubes with these numbers which satisfy the hypotheses of the proposition with `Hc`, an
operation of the order `n` gives data with the bound `eq:history-induction` of the order `n`, if
the data of the formation before it have that bound and those of the start of its block of
operations the bound without the term of the order `n` (`HistoryNumbers.BlockIncrement`, with
`historyInductionBound` at `(m, m)` and `(m, m + 1)`): `A_l(U) ≤ B₃ ε̄_l` for
`h(n) ≤ l ≤ n` (`thm:minimiser`(i)), and the operations of the block add at most
`L^{-16 max {h(n)-l-2, 0}} (1 + (h(n)-l)^{1/2}) ε_l / (2 N(n)²)` to `A_l` for `l < h(n)`
(`lem:join-plaquettes`). -/
def MinimiserConstants.IsHistoryBlockIncrement {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L)
    (eMc : ℕ) (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) : Prop :=
  K.ForallRuns eMc O fun S 𝔇 ↦ S.IsHistoryPlaquetteNumbers 𝔇 Hc →
    𝔇.c.historyNumbers.BlockIncrement (fun m ↦ S.historyInductionBound 𝔇 K.B₃ Hc.C₃₄ m m)
      (fun m ↦ S.historyInductionBound 𝔇 K.B₃ Hc.C₃₄ m (m + 1))

/-- **The two increments give the induction `eq:history-induction`** (Core, the proof of
`prop:history-regular`(ii)), by the induction on the formation
(`HistoryNumbers.historyLayerPlaquettes_of_increment`): the bound at the start of a block is at
most that after it, and the bound of an order `m ≤ k` at most that of the order `k`, for
`C₃₄ ≥ 0`. -/
theorem MinimiserConstants.isHistoryInductionConstants_of_increment {r : ℝ} {L : ℕ}
    {K : MinimiserConstants G r L} {eMc : ℕ} {O : OldTestsConstants}
    {Hc : HistoryPlaquetteConstants} (hs : K.IsHistoryStepIncrement eMc O Hc)
    (hb : K.IsHistoryBlockIncrement eMc O Hc) (hC₃₄ : 0 ≤ Hc.C₃₄) :
    K.IsHistoryInductionConstants eMc O Hc := by
  intro PC S 𝔇 hK he hO hR hn
  exact HistoryNumbers.historyLayerPlaquettes_of_increment (hs S 𝔇 hK he hO hR hn)
    (hb S 𝔇 hK he hO hR hn)
    (fun m j _ ↦ S.historyInductionBound_mono 𝔇 hC₃₄ le_rfl m.le_succ j)
    fun _ hm j _ ↦ S.historyInductionBound_mono 𝔇 hC₃₄ hm (Nat.succ_le_succ hm) j

/-- **The hypotheses of `lem:old-tests` along the steps of a run** (Core, the proof of
`prop:history-regular`(ii): "the hypotheses of `lem:old-tests` hold for `V_n` with `ε̂ = δ̄_n`"):
for run data whose numbers `K` satisfy `thm:minimiser`, whose data with a history are regular in
the layers with the constants `δ̄_j` (`IsHistoryRegularConstants`, the part (i)), and which satisfy
the hypotheses of the proposition with `c_h ≤ c₈`, the hypotheses of `lem:old-tests` hold at every
step with `ε̂ = δ̄_n` (`DensityConstants.OldTestsAlongSteps`): `ε_n ≤ δ̄_n` and `δ̄` increases
(`lem:cascade-factor`(i)), `δ̄_n ≤ ε̄_n ≤ c_h ≤ c₈` and the tail bound (`eq:join-room`). -/
theorem MinimiserConstants.IsMinimalOrbit.oldTestsAlongSteps {r : ℝ} {hr : G.IsLogRadius r}
    {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} (hK : K.IsMinimalOrbit hr hG)
    {Hc : HistoryPlaquetteConstants} {PC : ParameterConstants L} {S : PC.TubeSetting}
    {𝔇 : RunData S.cubeSystem G}
    (hK' : (⟨𝔇.c.r, 𝔇.c.minimiser⟩ : Σ r, MinimiserConstants G r L) = ⟨r, K⟩)
    (hHr : K.IsHistoryRegularConstants 𝔇.c.eMc 𝔇.O Hc.toHistoryRegularConstants)
    (hR : S.IsRunData 𝔇) (hn : S.IsHistoryPlaquetteNumbers 𝔇 Hc) (hc₈ : Hc.ch ≤ 𝔇.O.c₈) :
    𝔇.c.OldTestsAlongSteps 𝔇.O 𝔇.δ where
  isMinimalOrbit :=
    MinimiserConstants.of_sigma_eq (p := fun _ hr K ↦ K.IsMinimalOrbit hr hG) hK' hK _
  isOldTestsConstants := hR.isOldTestsConstants
  usesMeanTransports := hn.usesMeanTransports
  oldTestsNumbers := hn.oldTestsNumbers
  historyRegular := hHr S 𝔇 hK' rfl rfl hR hn.toIsHistoryRegularNumbers
  δ_mono _ _ _ hj := hn.δ_le hR hj
  ε_le n _ := by rw [hR.δ_eq]; exact hR.ε_le_ofReal_cascadeThreshold n
  le_c₈ n hk := (hn.δ_le_ch hR hk.le).trans hc₈
  tailBound_le n hk := hn.join_room_two n hk

/-- **The lower layers at a step and the first step, along the runs** (Core, the proof of
`prop:history-regular`(ii), "a step from an order `n ≥ 1`" and "the first step", with
`lem:step-plaquettes`): for a compact connected group and `L ≥ 28`, the numbers `K` of
`thm:minimiser` beyond some thresholds and every block size `M_c = L^{eMc}` which is large in terms
of `K`, and every numbers `O` of `lem:old-tests`, there is `C₃₄ ≥ 0` such that for all small
`c_h > 0`, every `C₃₅` and every numbers of the part (i) of the proposition
(`IsHistoryRegularConstants`), along the runs which satisfy the hypotheses of the proposition a step
from `n ≥ 1` adds at most `C₃₄ L^{-16 max {n-j-2, 0}} ε_n` to the plaquettes of the layers `j ≤ n`
whose old bound is at most `c_p` (`HistoryNumbers.StepLayerIncrement`), and the first step gives
`A_0(U) ≤ (1 + C₃₄) ε_0` (`HistoryNumbers.FirstStepLayer`).

The Core's `C₃₄ = 4 C_p C_c C₁₂ = 40 C_c C₁₂`, with the numbers `Q` of `lem:two-minimisers`
(`eventually_exists_twoMinimisersComparison`), chosen after `M_c`, and `C₁₂` of `lem:old-tests`.
A step from `n ≥ 1` is `DensityConstants.stepLayerIncrement` and the first step
`DensityConstants.firstStepLayer`, under the hypotheses of `lem:old-tests` along the steps
(`IsMinimalOrbit.oldTestsAlongSteps`), the rate `32 log L ≤ 27 δ₂ M_c` (for `M_c` large, the rate
`δ₂` of `thm:background-field` being fixed before `M_c`), and, for `c_h` small, as
`ε_n ≤ δ̄_n ≤ ε̄_n ≤ c_h` (`IsHistoryPlaquetteNumbers.δ_le_ch`): the regularity of the old data with
`ε_⋆`, the condition `ε_0 ≤ c_p` of the first step and `eq:step-plaquettes-data`'s smallness
`C₁₂ ε_n ≤ r_G`, `4 C₁₂ ε_n ≤ 8 C_s B₃ a_∘`, with `a_∘ = LocalisedBackgroundConstants.aCirc` of
`Q` and `C_s ≥ 1`.  The proof takes the Core's `C₃₄ = 40 C_c C₁₂`, which depends on `M_c` and `O`
only (through `Q` and `C₁₂`), and chooses `c_h` after it; the statement keeps `∃ C₃₄` after `K`,
`M_c` and `O` (ledger #3167). -/
theorem MinimiserConstants.eventually_exists_stepLayerIncrement
    [ConnectedSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ}
    (hL : 28 ≤ L) :
    ∀ᶠ K in orbitRegime L hr hG, ∀ᶠ eMc in Filter.atTop, ∀ O, K.IsOldTestsConstants hr hG eMc O →
      ∃ C₃₄ : ℝ, 0 ≤ C₃₄ ∧ ∀ᶠ ch in 𝓝[>] 0, ∀ (hch : 0 < ch) (C₃₅ : ℝ)
        (Hr : HistoryRegularConstants), K.IsHistoryRegularConstants eMc O Hr →
          K.ForallRuns eMc O fun S 𝔇 ↦ S.IsHistoryPlaquetteNumbers 𝔇
            { Hr with ch := ch, C₃₄ := C₃₄, C₃₅ := C₃₅, ch_pos := hch } →
              𝔇.c.historyNumbers.StepLayerIncrement (twoMinimisersThreshold N) C₃₄ ∧
                𝔇.c.historyNumbers.FirstStepLayer ((1 + C₃₄) * (𝔇.c.ε 0).toReal) := by
  filter_upwards [eventually_isMinimalOrbit, eventually_exists_twoMinimisersComparison hr hG]
    with K hK ⟨Kd, δ₂, h₂⟩
  -- the rate `δ₂` is fixed before `M_c`, and `32 log L ≤ 27 δ₂ M_c` for `M_c` large
  have hδ₂ : 0 < δ₂ := by
    obtain ⟨-, Q, hQ, -⟩ := h₂.exists
    rw [← hQ]
    exact Q.δ₂_pos
  have hrate : ∀ᶠ eMc : ℕ in Filter.atTop, 32 * Real.log L ≤ 27 * δ₂ * (L : ℝ) ^ eMc :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (by omega : 1 < L))).const_mul_atTop
      (by positivity)).eventually_ge_atTop _
  filter_upwards [h₂, hrate] with eMc hQ hrate O hO
  obtain ⟨Q, hQδ, -, hQ⟩ := hQ
  refine ⟨40 * Q.Cc * O.C₁₂, mul_nonneg (mul_nonneg (by norm_num) Q.Cc_nonneg) O.C₁₂_nonneg, ?_⟩
  -- `c_h` so small that the conditions of `lem:step-plaquettes` hold for `ε_n ≤ δ̄_n ≤ c_h`
  have hroom : 0 < 8 * Q.Cs * K.B₃ * Q.aCirc := by
    have := Q.Cs_pos; have := K.B₃_pos; have := Q.aCirc_pos; positivity
  have hsmall : ∀ᶠ ch in 𝓝[>] (0 : ℝ), ch ≤ O.c₈ ∧ ch ≤ K.εStar Kd eMc ∧
      ch ≤ twoMinimisersThreshold N ∧ O.C₁₂ * ch ≤ r ∧ 4 * O.C₁₂ * ch ≤ 8 * Q.Cs * K.B₃ * Q.aCirc :=
    nhdsWithin_le_nhds <| (eventually_le_nhds O.c₈_pos).and <|
      (eventually_le_nhds (K.εStar_pos Kd eMc)).and <|
        (eventually_le_nhds twoMinimisersThreshold_pos).and <|
          (eventually_const_mul_le_nhds_zero _ hr.pos).and
            (eventually_const_mul_le_nhds_zero _ hroom)
  filter_upwards [hsmall] with ch ⟨hc₈, hεStar, hcp, hC₁₂r, hC₁₂a⟩ hch C₃₅ Hr hHr
  intro PC S 𝔇 hK' he hO' hR hn
  subst he hO'
  have hA := hK.oldTestsAlongSteps hK' hHr hR hn hc₈
  -- the numbers of the run are `K`
  have hr' : 𝔇.c.r = r := congrArg Sigma.fst hK'
  have hB : 𝔇.c.minimiser.B₃ = K.B₃ :=
    of_sigma_eq (p := fun _ _ K' ↦ K'.B₃ = K.B₃) hK' (hr' := hr) rfl 𝔇.c.hr
  have hεS : 𝔇.c.minimiser.εStar Kd 𝔇.c.eMc = K.εStar Kd 𝔇.c.eMc :=
    of_sigma_eq (p := fun _ _ K' ↦ K'.εStar Kd 𝔇.c.eMc = K.εStar Kd 𝔇.c.eMc) hK' (hr' := hr) rfl
      𝔇.c.hr
  have h₂' : 𝔇.c.minimiser.TwoMinimisersComparison 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc Kd Q :=
    of_sigma_eq (p := fun _ hr K' ↦ K'.TwoMinimisersComparison hr hG 𝔇.c.eMc Kd Q) hK' hQ 𝔇.c.hr
  -- along the run `ε_n ≤ δ̄_n ≤ c_h`
  have hδ {n : ℕ} (hk : n < S.cubeSystem.k) : 𝔇.δ n ≤ ch := hn.δ_le_ch hR hk.le
  have hε {n : ℕ} (hk : n < S.cubeSystem.k) : (𝔇.c.ε n).toReal ≤ ch :=
    (ENNReal.toReal_le_of_le_ofReal (hA.δ_nonneg hk) (hA.ε_le n hk)).trans (hδ hk)
  have hC₁₂ := 𝔇.O.C₁₂_nonneg
  have hst {n : ℕ} (hk : n < S.cubeSystem.k) : 𝔇.δ n ≤ 𝔇.c.minimiser.εStar Kd 𝔇.c.eMc :=
    hεS ▸ (hδ hk).trans hεStar
  have hrG {n : ℕ} (hk : n < S.cubeSystem.k) : 𝔇.O.C₁₂ * (𝔇.c.ε n).toReal ≤ 𝔇.c.r :=
    hr' ▸ (mul_le_mul_of_nonneg_left (hε hk) hC₁₂).trans hC₁₂r
  have hsm {n : ℕ} (hk : n < S.cubeSystem.k) :
      4 * (𝔇.O.C₁₂ * (𝔇.c.ε n).toReal) ≤ 8 * Q.Cs * 𝔇.c.minimiser.B₃ * Q.aCirc := by
    rw [hB]
    nlinarith [mul_le_mul_of_nonneg_left (hε hk) hC₁₂]
  have hrate' : 32 * Real.log S.cubeSystem.L ≤ 27 * Q.δ₂ * (S.cubeSystem.L : ℝ) ^ 𝔇.c.eMc := by
    rw [S.cubeSystem_L, hQδ]
    exact hrate
  exact ⟨𝔇.c.stepLayerIncrement hA h₂' hrate' (fun _ hk _ ↦ hst hk) (fun _ hk _ ↦ hrG hk)
      (fun _ hk _ ↦ hsm hk),
    𝔇.c.firstStepLayer hA h₂' hrate' hst (fun hk ↦ (hε hk).trans hcp) hrG hsm⟩

/-- **The top layer after a step, along the runs, for numbers with the conclusion of
`thm:minimiser`** (Core, the proof of `prop:history-regular`(ii), "the top layer", from
`lem:old-tests`(ii)): for numbers `K` of `thm:minimiser` at which its conclusion holds
(`IsMinimalOrbit`), every block size `M_c = L^{eMc}`, every numbers `O` of `lem:old-tests` and every
numbers `Hc` of the proposition with `c_h ≤ c₈` whose part (i) holds for `K`, `M_c` and `O`
(`IsHistoryRegularConstants`), along the runs which satisfy the hypotheses of the proposition the
background after a step from `n` has `A_{n+1}(U) ≤ 2 B₃ ε_{n+1}` (`HistoryNumbers.StepTopLayer`).

The background of the new label agrees on `W⁺` with the minimal configuration `U_{n+1}` of the new
sequence on the support `W(Ω_{n+1}) ⊇ W⁺` (`Label.stepSupport`, `HistoryTests.stepMinimiser`), and
`lem:old-tests`(ii) bounds its plaquettes in `Ω_{n+1}` by `2 B₃ ε_{n+1} (a₀/a_{n+1})²`
(`DensityConstants.stepTopLayer`), the hypotheses of `lem:old-tests` holding with `ε̂ = δ̄_n` by the
part (i) and `δ̄_n ≤ ε̄_n ≤ c_h ≤ c₈`.  The numbers `O` of the runs are numbers of `lem:old-tests`
by the hypotheses of the runs (`TubeSetting.IsRunData.isOldTestsConstants`). -/
theorem MinimiserConstants.IsMinimalOrbit.stepTopLayer {r : ℝ} {hr : G.IsLogRadius r}
    {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} (hK : K.IsMinimalOrbit hr hG)
    (eMc : ℕ) (O : OldTestsConstants) {Hc : HistoryPlaquetteConstants} (hc₈ : Hc.ch ≤ O.c₈)
    (hHr : K.IsHistoryRegularConstants eMc O Hc.toHistoryRegularConstants) :
    K.ForallRuns eMc O fun S 𝔇 ↦ S.IsHistoryPlaquetteNumbers 𝔇 Hc →
      𝔇.c.historyNumbers.StepTopLayer fun m ↦ 2 * K.B₃ * (𝔇.c.ε m).toReal := by
  intro PC S 𝔇 hK' he hO hR hn
  have hB : 𝔇.c.minimiser.B₃ = K.B₃ :=
    MinimiserConstants.of_sigma_eq (p := fun _ _ K' ↦ K'.B₃ = K.B₃) hK' (hr' := hr) rfl 𝔇.c.hr
  subst he hO
  rw [← hB]
  exact 𝔇.c.stepTopLayer (hK.oldTestsAlongSteps hK' hHr hR hn hc₈)

/-- **The top layer after a step, along the runs** (Core, the proof of `prop:history-regular`(ii),
"the top layer", from `lem:old-tests`(ii)): for a compact group, the numbers `K` of
`thm:minimiser` beyond some thresholds (those at which the theorem holds), every block size
`M_c = L^{eMc}` and every numbers `O` of `lem:old-tests`, for all `0 < c_h ≤ c₈` and every numbers
`C₃₄`, `C₃₅` and numbers of the part (i) of the proposition (`IsHistoryRegularConstants`), along the
runs which satisfy the hypotheses of the proposition the background after a step from `n` has
`A_{n+1}(U) ≤ 2 B₃ ε_{n+1}` (`HistoryNumbers.StepTopLayer`): `IsMinimalOrbit.stepTopLayer` at the
numbers at which `thm:minimiser` holds (`eventually_isMinimalOrbit`). -/
theorem MinimiserConstants.eventually_stepTopLayer
    {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} :
    ∀ᶠ K in orbitRegime L hr hG, ∀ eMc O, K.IsOldTestsConstants hr hG eMc O →
      ∀ (ch : ℝ) (hch : 0 < ch), ch ≤ O.c₈ → ∀ (C₃₄ C₃₅ : ℝ) (Hr : HistoryRegularConstants),
        K.IsHistoryRegularConstants eMc O Hr →
          K.ForallRuns eMc O fun S 𝔇 ↦ S.IsHistoryPlaquetteNumbers 𝔇
            { Hr with ch := ch, C₃₄ := C₃₄, C₃₅ := C₃₅, ch_pos := hch } →
              𝔇.c.historyNumbers.StepTopLayer fun m ↦ 2 * K.B₃ * (𝔇.c.ε m).toReal := by
  filter_upwards [MinimiserConstants.eventually_isMinimalOrbit]
    with K hK eMc O _ ch hch hc₈ C₃₄ C₃₅ Hr hHr
  exact hK.stepTopLayer eMc O (Hc := { Hr with ch := ch, C₃₄ := C₃₄, C₃₅ := C₃₅, ch_pos := hch })
    hc₈ hHr

/-- **A step keeps the bound `eq:history-induction`** (Core, the proof of
`prop:history-regular`(ii), with `lem:step-plaquettes` and `lem:old-tests`(ii)): for a compact
connected group and `L ≥ 28`, the numbers `K` of `thm:minimiser` beyond some thresholds and every
block size `M_c = L^{eMc}` which is large in terms of `K`, and every numbers `O` of
`lem:old-tests`, there is `C₃₄ ≥ 0` such that for all small `c_h > 0`, every `C₃₅` and every numbers
`B₈`, `a_∘`, `c₁₀` of the part (i) of the proposition (`IsHistoryRegularConstants`), the steps keep
the bound along the runs which satisfy the hypotheses of the proposition
(`IsHistoryStepIncrement`).

The bounds of the layers (`HistoryNumbers.stepIncrement_of_layers`): the lower layers and the first
step (`eventually_exists_stepLayerIncrement`, `lem:step-plaquettes`, which rests on
`lem:two-minimisers`(ii)) and the top layer (`eventually_stepTopLayer`, `lem:old-tests`(ii)),
with `c_h` so small that `K_b c_h ≤ c_p`, so that the old bound of the order `n`, at most
`K_b ε̄_j ≤ K_b c_h` (`IsRunData.historyInductionBound_le`), is at most `c_p`.  The bound of the
order `n + 1` at the start of a block is that of the order `n` with the term of the step from `n`
(`historyStepSum_succ`); the top layer has `2 B₃ ε_{n+1} ≤ B₃ ε̄_{n+1}`, and the first step
`(1 + C₃₄) ε_0 ≤ B₃ ε̄_0 + C₃₄ ε_0`.

The second condition of `eq:step-plaquettes-data`, `4 C₁₂ ε ≤ 8 C_s B₃ a_∘`, reads the Core's
threshold `a_∘` of `eq:a-star` (a number of `L` and `G`), the field
`LocalisedBackgroundConstants.aCirc` of the numbers of `lem:two-minimisers` and
`lem:localised-background`, not the bound `HistoryRegularConstants.aCirc` of the constant `a_⋆` of
the operation.  As `c_h` is chosen before `Hr`, the condition reads this fixed number whichever way
`Hr.aCirc` compares with it. -/
theorem MinimiserConstants.eventually_exists_isHistoryStepIncrement
    [ConnectedSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ}
    (hL : 28 ≤ L) :
    ∀ᶠ K in orbitRegime L hr hG, ∀ᶠ eMc in Filter.atTop, ∀ O, K.IsOldTestsConstants hr hG eMc O →
      ∃ C₃₄ : ℝ, 0 ≤ C₃₄ ∧ ∀ᶠ ch in 𝓝[>] 0, ∀ (hch : 0 < ch) (C₃₅ : ℝ)
        (Hr : HistoryRegularConstants), K.IsHistoryRegularConstants eMc O Hr →
          K.IsHistoryStepIncrement eMc O
            { Hr with ch := ch, C₃₄ := C₃₄, C₃₅ := C₃₅, ch_pos := hch } := by
  filter_upwards [eventually_exists_stepLayerIncrement hr hG hL, eventually_stepTopLayer hr hG]
    with K h₁ h₂
  filter_upwards [h₁] with eMc h₁ O hO
  obtain ⟨C₃₄, hC₃₄, h₁⟩ := h₁ O hO
  refine ⟨C₃₄, hC₃₄, ?_⟩
  have hB₃ : 0 ≤ K.B₃ := zero_le_one.trans K.one_le_B₃
  have hsmall : ∀ᶠ ch in 𝓝[>] (0 : ℝ), (3 * K.B₃ + 5 * C₃₄ + 5) * ch ≤ twoMinimisersThreshold N :=
    nhdsWithin_le_nhds (eventually_const_mul_le_nhds_zero _ twoMinimisersThreshold_pos)
  filter_upwards [h₁, nhdsWithin_le_nhds (eventually_le_nhds O.c₈_pos), hsmall]
    with ch h₁ hc₈ hsmall hch C₃₅ Hr hHr
  intro PC S 𝔇 hK he hO' hR hn
  obtain ⟨hlow, hfirst⟩ := h₁ hch C₃₅ Hr hHr S 𝔇 hK he hO' hR hn
  have hε (j : ℕ) : 0 ≤ (𝔇.c.ε j).toReal := ENNReal.toReal_nonneg
  have hεε := hR.toReal_ε_le_cascadeBackgroundThreshold
  refine HistoryNumbers.stepIncrement_of_layers hlow
    (h₂ eMc O hO ch hch hc₈ C₃₄ C₃₅ Hr hHr S 𝔇 hK he hO' hR hn) hfirst
    (fun n hk _ j hj ↦ ?_) (fun n _ _ j hj ↦ ?_) (fun n _ ↦ ?_) ?_
  · -- the old bound is at most `K_b ε̄_j ≤ K_b c_h ≤ c_p`
    have hk : n ≤ S.k := hk.le
    have hεbar := (hε j).trans (hεε j)
    calc S.historyInductionBound 𝔇 K.B₃ C₃₄ n (n + 1) j
        ≤ S.historyInductionBound 𝔇 K.B₃ C₃₄ S.k (S.k + 1) j :=
          S.historyInductionBound_mono 𝔇 hC₃₄ hk (Nat.succ_le_succ hk) j
      _ ≤ K.B₃ * PC.admissibleConstants.cascadeBackgroundThreshold L S.ref j +
            (5 * C₃₄ + 5) * (𝔇.c.ε j).toReal := hR.historyInductionBound_le hC₃₄ j
      _ ≤ (3 * K.B₃ + 5 * C₃₄ + 5) *
            PC.admissibleConstants.cascadeBackgroundThreshold L S.ref j := by
          nlinarith [mul_le_mul_of_nonneg_left (hεε j) (by linarith : (0 : ℝ) ≤ 5 * C₃₄ + 5),
            mul_nonneg hB₃ hεbar]
      _ ≤ (3 * K.B₃ + 5 * C₃₄ + 5) * ch :=
          mul_le_mul_of_nonneg_left (hn.join_room_one j (hj.trans hk)) (by positivity)
      _ ≤ twoMinimisersThreshold N := hsmall
  · -- the step from `n` adds its term to the sum over the steps
    -- `historyNumbers.ε` is `c.ε` by definition
    have e₁ : (𝔇.c.historyNumbers.ε n).toReal = (𝔇.c.ε n).toReal := rfl
    rw [e₁, S.cubeSystem_L]
    simp only [ParameterConstants.TubeSetting.historyInductionBound, historyStepSum_succ _ _ hj]
    exact le_of_eq (by ring)
  · -- the top layer: `2 B₃ ε_{n+1} ≤ B₃ ε̄_{n+1}`
    have h₂ := hR.two_mul_toReal_ε_le_cascadeBackgroundThreshold (n + 1)
    have hjoin := mul_nonneg (historyJoinSum_nonneg L (fun n ↦ (𝔇.op n).depth) (n + 1) (n + 1))
      (hε (n + 1))
    simp only [ParameterConstants.TubeSetting.historyInductionBound, historyStepSum_self,
      mul_zero, add_zero]
    nlinarith
  · -- the first step: `(1 + C₃₄) ε_0 ≤ B₃ ε̄_0 + C₃₄ ε_0`
    have hjoin := mul_nonneg (historyJoinSum_nonneg L (fun n ↦ (𝔇.op n).depth) 0 1) (hε 0)
    have h₀ : historyStepSum L (fun n ↦ (𝔇.c.ε n).toReal) 0 1 = (𝔇.c.ε 0).toReal := by
      simp [historyStepSum, oldLayerDecay]
    simp only [ParameterConstants.TubeSetting.historyInductionBound, h₀]
    nlinarith [K.one_le_B₃, hεε 0, hε 0]

/-- **An operation keeps the bound `eq:history-induction`** (Core, the proof of
`prop:history-regular`(ii), with `lem:join-plaquettes`, `thm:minimiser`(i) and the part (i)): for a
compact connected group and `L ≥ 28`, the numbers `K` of `thm:minimiser` beyond some thresholds
have a rate `δ₂ > 0` (that of `thm:background-field`) such that for every block size
`M_c = L^{eMc}` which is large in terms of `K`, and every numbers `O` of `lem:old-tests` with the
rate `O.δ₂ ≤ δ₂`, there is `C₃₅ ≥ 0` such that for every `C₃₄ ≥ 0`, all small `c_h > 0` and every
numbers `B₈`, `a_∘`, `c₁₀` of the part (i) of the proposition (`IsHistoryRegularConstants`), the
operations keep the bound along the runs which satisfy the hypotheses of the proposition
(`IsHistoryBlockIncrement`).

The proof is the Core's: `C₃₅ = 2 C_p C_c C_s` (`lem:join-plaquettes`), and
`c_h` so small that the conditions of `lem:join-plaquettes` (`eq:join-smallness`) hold with
`α = K_b ε̄_n`, `σ = (K_b + B₃) ε̄_n`, and `K_b c_h ≤ c_p`.  For an operation of the order `n`, with
`h = n - N(n)`:
* the new data are regular with `δ̄_n` (the part (i)), and `thm:minimiser`(i) gives
  `A_l(U) ≤ B₃ δ̄_n ≤ B₃ ε̄_l` for `h ≤ l ≤ n` (`eq:cascade-factor-bounds`);
* for `l < h`, the sequence of the new label is a sequence of domains (`lem:chain-sequences`(i)),
  and `lem:join-plaquettes`, with `D = M R_n`, adds at most `L^{-16 max {h-l-2, 0}} θ_n ε_n` to
  `A_l`, `θ_n = C₃₅ (K_b + B₃) e^{-¼ δ₂ M R_n} ε̄_n / ε_n`, which `lem:cascade-factor`(i) and the
  third condition of `eq:join-room` bound by the term of the order `n` of `historyJoinSum`.

The two bounds of the layers are `eventually_operationLayerBound` and
`eventually_exists_blockLayerIncrement` (`sorry`), which `HistoryNumbers.blockIncrement_of_layers`
combines; the arithmetic is `IsHistoryPlaquetteNumbers.historyInductionBound_le_Kb`,
`IsHistoryPlaquetteNumbers.mul_δ_le_historyInductionBound` and
`IsHistoryPlaquetteNumbers.add_join_le_historyInductionBound`.  It rests on
`lem:two-minimisers`(ii), through `lem:join-plaquettes`.

**The rate `δ₂`.**  The Core has one rate `δ₂`, that of `thm:background-field`, in
`lem:join-plaquettes`, `lem:old-tests` and `eq:join-room`.  Here the numbers `O` of
`lem:old-tests` carry their own rate `O.δ₂`, which the third condition of `eq:join-room`
(`IsHistoryPlaquetteNumbers.join_room_three`) reads, while `lem:join-plaquettes` gives its increment
with the rate `δ₂` of `thm:background-field` (`eventually_exists_blockLayerIncrement`), fixed before
`M_c`.  The statement therefore asks `O.δ₂ ≤ δ₂`, the Core's single rate read as an inequality:
`C₃₅`, chosen after `O`, could not absorb `e^{¼ (O.δ₂ - δ₂) M R_n}` uniformly in the runs.  The
numbers of `lem:old-tests` hold at all smaller rates (`IsOldTestsConstants.mono`), so a caller may
shrink `O.δ₂`; for the numbers of the runs, `OldTestsConstants.eventually_δ₂_le` and
`IsMinimalOrbit.eventually_isOldTestsConstants` give numbers `O` with a rate at most a given one.

The second condition of `eq:join-smallness`, `σ ≤ 4 B₃ a_∘`, reads the Core's threshold `a_∘` of
`eq:a-star`, the field `LocalisedBackgroundConstants.aCirc`, not `HistoryRegularConstants.aCirc`;
as `c_h` is chosen before `Hr`, the condition reads this fixed number whichever way `Hr.aCirc`
compares with it.

**Blocks of operations (tentative).**  A formation (`Label.Formation`, Core `def:history`) may have
several consecutive operations of one order, while the Core's proof uses "for each order there is
at most one step from it and one operation of it".  The bound counts a block as one operation, so
the comparison of `lem:join-plaquettes` is made with the background at the start of the block
(`Label.Formation.blockStart`), with which the new label agrees outside the union of the regions
`𝒵` of the operations of the block.  The Core does not show that `lem:join-plaquettes` applies to
this union; it does, applied once to the union `𝒵 = ⋃ᵢ 𝒵ᵢ` of the regions of the operations of the
block:
* (a) `𝒵^{∼-1} ⊇ 𝒵ᵢ^{∼-1}`, so a point of `𝒵 \ 𝒵^{∼-1}` lies in some `𝒵ᵢ \ 𝒵ᵢ^{∼-1}`, which lies
  in the domain `Ω_n` of the label before the operation `i`, `Ω_n ∪ 𝒵₁ ∪ ⋯ ∪ 𝒵_{i-1}`; by induction
  on `i`, the closure of `𝒵 \ 𝒵^{∼-1}` lies in `Ω_n` of the label at the start of the block;
* (b) the new domains are `Ω̂_i = Ω_i ∪ 𝒵`;
* (c) the bound of the background at the start of the block is `α = K_b ε̄_n`;
* (d) the new data are regular by the part (i).
The increment does not depend on `𝒵`, and the operations of the order `n` share the depth `N(n)`,
so the block adds one term of the order `n`.  The proof of `eventually_exists_blockLayerIncrement`
will want two lemmas on the formations:
data with a history along `f.operation` give data `W₀` with a history along `blockStart`, with
`χ_n(W₀) ≠ 0` and agreeing with the new data off the union of the `𝒵ᵢ^{∼-2}`; and the closure of
`𝒵 \ 𝒵^{∼-1}` lies in `Ω_n`. -/
theorem MinimiserConstants.eventually_exists_isHistoryBlockIncrement
    [ConnectedSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ}
    (hL : 28 ≤ L) :
    ∀ᶠ K in orbitRegime L hr hG, ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∀ᶠ eMc in Filter.atTop,
      ∀ O, K.IsOldTestsConstants hr hG eMc O → O.δ₂ ≤ δ₂ →
        ∃ C₃₅ : ℝ, 0 ≤ C₃₅ ∧ ∀ C₃₄ : ℝ, 0 ≤ C₃₄ → ∀ᶠ ch in 𝓝[>] 0, ∀ (hch : 0 < ch)
          (Hr : HistoryRegularConstants), K.IsHistoryRegularConstants eMc O Hr →
            K.IsHistoryBlockIncrement eMc O
              { Hr with ch := ch, C₃₄ := C₃₄, C₃₅ := C₃₅, ch_pos := hch } := by
  filter_upwards [eventually_operationLayerBound hr hG (L := L),
    eventually_exists_blockLayerIncrement hr hG hL] with K hup hlow
  obtain ⟨δ₂, hδ₂, hlow⟩ := hlow
  refine ⟨δ₂, hδ₂, ?_⟩
  filter_upwards [hlow] with eMc hlow O hO hOδ
  obtain ⟨C₃₅, hC₃₅, hlow⟩ := hlow O hO
  refine ⟨C₃₅, hC₃₅, fun C₃₄ hC₃₄ ↦ ?_⟩
  filter_upwards [hup eMc O hO, hlow C₃₄ hC₃₄] with ch hup hlow hch Hr hHr
  intro PC S 𝔇 hK he hO' hR hn
  have hup := hup hch C₃₄ C₃₅ Hr hHr S 𝔇 hK he hO' hR hn
  have hlow := hlow hch Hr hHr S 𝔇 hK he hO' hR hn
  have hB : 𝔇.c.minimiser.B₃ = K.B₃ :=
    of_sigma_eq (p := fun _ _ K' ↦ K'.B₃ = K.B₃) hK (hr' := hr) rfl 𝔇.c.hr
  have hB₃ : 0 ≤ 𝔇.c.minimiser.B₃ := zero_le_one.trans 𝔇.c.minimiser.one_le_B₃
  have hδ₂ : 𝔇.O.δ₂ ≤ δ₂ := hO' ▸ hOδ
  rw [← hB] at hup hlow ⊢
  refine HistoryNumbers.blockIncrement_of_layers hup hlow (fun n hnk _ j hjn ↦ ?_)
    (fun n hnk hact j hjn hj ↦ ?_) fun n hnk _ j hj ↦ ?_
  · exact hn.historyInductionBound_le_Kb hR hB₃ hC₃₄ hnk (Nat.le_succ_of_le hnk) hjn
  · exact hn.mul_δ_le_historyInductionBound hR hB₃ hC₃₄ hnk hact hj hjn _ _
  · exact hn.add_join_le_historyInductionBound hR hC₃₄ hC₃₅ hδ₂ hnk hj

/-- **The induction of `prop:history-regular`(ii)** (Core, `eq:history-induction`): for a compact
connected group and `L ≥ 28`, the numbers `K` of `thm:minimiser` beyond some thresholds and every
block size `M_c = L^{eMc}` which is large in terms of `K`, and every numbers `O` of
`lem:old-tests` whose rate is at most the rate `δ₂` of `thm:background-field` (see
`eventually_exists_isHistoryBlockIncrement`), there are numbers `c_h > 0`, `C₃₄ ≥ 0` and `C₃₅ ≥ 0`
such that for every numbers
`B₈`, `a_∘`, `c₁₀` with which the part (i) of the proposition holds (`IsHistoryRegularConstants`),
the bound `eq:history-induction` of the backgrounds holds along the runs which satisfy the
hypotheses of the proposition (`IsHistoryInductionConstants`).

It is the induction on the formation of the label
(`isHistoryInductionConstants_of_increment`), from the increments of the steps
(`eventually_exists_isHistoryStepIncrement`, `lem:step-plaquettes`) and of the operations
(`eventually_exists_isHistoryBlockIncrement`, `lem:join-plaquettes`), with a common small `c_h`. -/
theorem MinimiserConstants.eventually_exists_isHistoryInductionConstants
    [ConnectedSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ}
    (hL : 28 ≤ L) :
    ∀ᶠ K in orbitRegime L hr hG, ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∀ᶠ eMc in Filter.atTop,
      ∀ O, K.IsOldTestsConstants hr hG eMc O → O.δ₂ ≤ δ₂ →
        ∃ (ch C₃₄ C₃₅ : ℝ) (hch : 0 < ch), 0 ≤ C₃₄ ∧ 0 ≤ C₃₅ ∧
          ∀ Hr : HistoryRegularConstants, K.IsHistoryRegularConstants eMc O Hr →
            K.IsHistoryInductionConstants eMc O
              { Hr with ch := ch, C₃₄ := C₃₄, C₃₅ := C₃₅, ch_pos := hch } := by
  filter_upwards [eventually_exists_isHistoryStepIncrement hr hG hL,
    eventually_exists_isHistoryBlockIncrement hr hG hL] with K hs hb
  obtain ⟨δ₂, hδ₂, hb⟩ := hb
  refine ⟨δ₂, hδ₂, ?_⟩
  filter_upwards [hs, hb] with eMc hs hb O hO hOδ
  obtain ⟨C₃₄, hC₃₄, hs⟩ := hs O hO
  obtain ⟨C₃₅, hC₃₅, hb⟩ := hb O hO hOδ
  obtain ⟨ch, ⟨hs, hb⟩, hch⟩ :=
    ((hs.and (hb C₃₄ hC₃₄)).and (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  exact ⟨ch, C₃₄, C₃₅, hch, hC₃₄, hC₃₅, fun Hr hHr ↦
    isHistoryInductionConstants_of_increment (hs hch C₃₅ Hr hHr) (hb hch Hr hHr) hC₃₄⟩

/-- **`prop:history-regular`(ii)** (Core, `eq:layer-plaquettes-all`), with the part (i) at the same
numbers: for a compact connected group and `L ≥ 28`, the numbers `K` of `thm:minimiser` beyond some
thresholds have a rate `δ₂ > 0` (that of `thm:background-field`) such that for every block size
`M_c = L^{eMc}` which is large in terms of `K` there is a bound `a_∘ > 0` independent of the numbers
`O` of `lem:old-tests`, and for every such `O` with the rate `O.δ₂ ≤ δ₂` (the Core's single rate
`δ₂`, see `eventually_exists_isHistoryBlockIncrement`) there are
numbers `c_h > 0`, `C₃₄`, `C₃₅`, `B₈` and `c₁₀(a) > 0` for `0 < a ≤ a_∘` with which both parts of
the proposition hold: the data are regular in the layers (`IsHistoryRegularConstants`, proved in
`eventually_hasHistoryRegularConstants`), and the plaquettes of their background satisfy
`A_j(U) ≤ B₃ ε̄_j + (5 C₃₄ + 5) ε_j ≤ K_b ε̄_j` (`IsHistoryPlaquetteConstants`).

The part (ii) follows from the induction `eq:history-induction`
(`eventually_exists_isHistoryInductionConstants`) by the bounds of its two sums
(`IsHistoryInductionConstants.isHistoryPlaquetteConstants`). -/
theorem MinimiserConstants.eventually_exists_isHistoryPlaquetteConstants
    [ConnectedSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ}
    (hL : 28 ≤ L) :
    ∀ᶠ K in orbitRegime L hr hG, ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∀ᶠ eMc in Filter.atTop,
      ∃ aCirc : ℝ, 0 < aCirc ∧ ∀ O, K.IsOldTestsConstants hr hG eMc O → O.δ₂ ≤ δ₂ →
        ∃ Hc : HistoryPlaquetteConstants, Hc.aCirc = aCirc ∧
          K.IsHistoryRegularConstants eMc O Hc.toHistoryRegularConstants ∧
            K.IsHistoryPlaquetteConstants eMc O Hc := by
  filter_upwards [eventually_hasHistoryRegularConstants hr hG hL,
    eventually_exists_isHistoryInductionConstants hr hG hL] with K hK hK'
  obtain ⟨δ₂, hδ₂, hK'⟩ := hK'
  refine ⟨δ₂, hδ₂, ?_⟩
  filter_upwards [hK, hK'] with eMc ⟨aCirc, haCirc, h⟩ h'
  refine ⟨aCirc, haCirc, fun O hO hOδ ↦ ?_⟩
  obtain ⟨Hr, rfl, hHr⟩ := h O hO
  obtain ⟨ch, C₃₄, C₃₅, hch, hC₃₄, -, hind⟩ := h' O hO hOδ
  exact ⟨_, rfl, hHr, IsHistoryInductionConstants.isHistoryPlaquetteConstants (hind Hr hHr) hC₃₄⟩

end WilsonLoop

end CoreLean
