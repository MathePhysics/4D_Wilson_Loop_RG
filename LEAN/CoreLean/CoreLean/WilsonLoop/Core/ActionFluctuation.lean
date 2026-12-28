module

public import CoreLean.SmallFieldBlocks
public import CoreLean.WilsonLoop.Core.RegularFieldsMove
public import CoreLean.WilsonLoop.Core.SequenceLevelMove
public import CoreLean.WilsonLoop.Core.SequenceSiteDistance
public import CoreLean.WilsonLoop.Core.OldSequenceMovedMinimal
public import CoreLean.WilsonLoop.Core.TorusBackground
public import CoreLean.WilsonLoop.GaugeGroup.LieComplexification

/-!
# The action in the fluctuation — `prop:action-fluctuation`

In the setting of a step (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:step-setting`) the
old sequence `Ω_1 ⊃ ⋯ ⊃ Ω_n` has the data `V_o` which are `V` on the layers `j < n` and
`V^{(n)} = M^n(U_{n+1})` on the layer `n`; `U_{n+1}` is a minimal configuration of the old sequence
for them (the remark after `def:step-setting`).  The step moves the field of the layer `n` to
`V_n = e^{iB'}V^{(n)}`.  `prop:action-fluctuation` identifies the minimal configuration of the old
sequence for the moved data: it is, up to a gauge transformation, `e^{ia₀𝓗(𝔟)}U_{n+1}`, with the
field `𝓗(𝔟)` of `thm:critical` of the old sequence at the pair `(U_{n+1}, J(U_{n+1}))` and the
constraint field `𝔟` of the moved data (`lem:nearby-critical`, `thm:minimiser`(ii)), so that
`A(U_n(V_n)) = A(e^{ia₀𝓗(𝔟)}U_{n+1})`.

This file states the proposition once, for every move `B'` of the field of the layer `n` (not only
for the coordinates of the fluctuation), as a holomorphic family `B' ↦ 𝓗(𝔟_{B'})` with the
properties which its users read: the minimality of the moved configuration at the real moves `B'`
of the layer `n` (`DomainSeq.IsLevelMove`: vanishing at the bonds whose first end lies outside
`Ω_n`), and the decay of `thm:background-field`(iv) away from the moved bonds.

## Main definitions

* `CoreLean.WilsonLoop.oldMovedData`: the data `V_o` of the old sequence with the moved
  field `e^{iB'}M^n(U)` on the layer `n`.
* `CoreLean.WilsonLoop.DomainSeq.IsStepMoveField`: a family `B' ↦ 𝓗(B')` with the conclusions of
  `prop:action-fluctuation` and of `thm:background-field`(iv) on the polydisc `‖B'‖_∞ < a₈`.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.IsStepMoveField.action_orderBackground_eq`: its first identity,
  `A(U_n(V_n)) = A(e^{ia₀𝓗(B')}U)` for the minimal configuration `U_n(V_n)` in the axial gauge
  (`DomainSeq.orderBackground`).
* `CoreLean.WilsonLoop.DomainSeq.IsStepMoveField.mono`: a field of the moves on a polydisc is one
  on every smaller polydisc.

The proposition itself, the existence of such a field in the setting of a step, is
`CoreLean.WilsonLoop.DomainSeq.exists_isStepMoveField` (`Core/ActionFluctuationField.lean`).

## Implementation notes

* **The parametrisation.**  The Core writes `𝓗(𝔟)` as a function of the constraint field
  `𝔟 = 𝖻(V_o', V_o)`, which on the layer `n` is `a_n⁻¹ B'` (the remark after the proposition).
  Here `𝓗` is a function of the move `B'` itself, on all the bonds of `T^{(n)}` (those without an
  end in `Ω_n` are not read by the old sequence), with values in `𝔤^c`; at real `B'` the
  minimiser of the old sequence is a `G`-valued gauge transform of `e^{ia₀𝓗(B')}U`
  (`GField.spacingMove`).
* **The moves of the minimality.**  The Core asks the minimality at the moves `B'` on the bonds
  `𝖻(𝒪)` meeting `Ω_{n+1}`, extended by `0`.  Here it is asked at the real moves of the layer `n`
  (`DomainSeq.IsLevelMove`), which vanish at the bonds of `T^{(n)}` whose first end lies outside
  `Ω_n`; they contain the Core's moves (`DomainSeq.isLevelMove_of_forall_notMem`).  At every real
  move it would be false for the critical solution of the chart when the old sequence is not full:
  at a bond of the layer `n` with its first end outside `Ω_n` and its second end in `Ω_n` the
  constraint field of the chart (its rows, `Lattices.LBond.IsLevelRow`) does not read the move,
  while the moved data do, and a loop of constrained bonds through it carries the holonomy of the
  move.  The holomorphy, the decay and the regularity are asked at every move.
* **The bounds.**  `thm:background-field`(iv) bounds the derivative of `𝓗` in a direction carried
  by one bond `c'` by `B₆ e^{-δ₂ d(y, c'_-)}` at the sites `x` of the block of `y ∈ Γ_j`, in the
  units `a_j`, `a_j²` of the layer of `x`.  Integrated along the segment from `0` to `B'`, one bond
  at a time, it gives
  `a_j ‖𝓗(B')(x)‖ + a_j² ‖(∇_U 𝓗(B'))(x)‖ ≤ B₆ Σ_{c'} ‖B'(c')‖ e^{-δ d(y, c'_-)}`,
  the form which is stated.  The layers, the blocks and the weighted distance are those of the old
  sequence, whose functions `𝓗` is made of.
* **The expansion.**  The expansion `eq:action-fluctuation` of the action in `𝔟`, at the base
  `U_{n+1}` of the mean rule, is stated for every field of the moves in
  `Core/ActionFluctuationExpansion.lean` (`DomainSeq.exists_action_expMul_moveField_expansion`),
  with the operators `H₁`, `(QG₁Q^*)⁻¹` of the model of the old sequence; with the first identity
  (`IsStepMoveField.action_orderBackground_eq`) it gives the expansion of the moved action
  (`DomainSeq.exists_stepMovedAction_expansion`).  Its last statement, that `⟨H₁𝔟, J(U_{n+1})⟩`
  vanishes to the second order along the coordinates of the fluctuation, is not stated: the proof
  of `lem:remainder-local`(i) reads the part of the first order off the local minimum
  (`DomainSeq.IsSmallStepData.fderiv_stepActionChange_zero`).
* **The constants.**  `M_c`, `B₆` and `δ` depend on `L` and `G` only, as in the Core; the radius
  `a₈` of the moves and the bound `ε₀` on the regularity of the data depend also on the numbers of
  `thm:minimiser`.  The Core takes `a₈` from `eq:coordinates-constant`.

## References

* Core, `prop:action-fluctuation`, `def:step-setting` and the remark after it, `thm:critical`,
  `lem:nearby-critical`, `thm:background-field`(ii)–(iv), `eq:background-derivative`,
  `thm:minimiser`(ii), `lem:action`(ii).
-/

@[expose] public section

open Finset CoreLean.SmallFieldBlocks

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

/-! ### The moved data of the old sequence -/

section OldMovedData

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) {S : Scales}
  (hG : G.LieInput)

/-- **The data of the old sequence with the moved field** (Core, `prop:action-fluctuation`): `V` on
the layers `j ≠ n` and `e^{iB'}M^n(U)` (`GField.expChart B' * M^n(U)`) on the layer `n`, for a
configuration `U` of the torus; for `U = U_{n+1}` and `B' = 0` the data `V_o` of the old sequence of
a step (the remark after `def:step-setting`). -/
def oldMovedData (n : ℕ) (hn : n ≤ S.k) (V : Data G S) (U : GField G S.size)
    (B : Fin 4 × Site (S.cellNum n) → LieSpace hG) : Data G S :=
  Function.update V n (GField.expChart B * fieldAverage S hr n hn U)

/-- **The moved data are the data `e^{iB}V_o`** (`Data.expMul`, Core `thm:background-field`) for
the move `B'` on the layer `n` only, `V_o` the data with `M^n(U)` on the layer `n`. -/
theorem oldMovedData_eq_expMul (n : ℕ) (hn : n ≤ S.k) (V : Data G S) (U : GField G S.size)
    (B : Fin 4 × Site (S.cellNum n) → LieSpace hG) :
    oldMovedData hr hG n hn V U B =
      Data.expMul hG (Pi.single n B) (Function.update V n (fieldAverage S hr n hn U)) := by
  funext j μ x
  rcases eq_or_ne j n with rfl | hj
  · simp [oldMovedData]
  · simp [oldMovedData, Function.update_of_ne hj, Pi.single_eq_of_ne hj, LieSpace.expChart_zero]

/-- The data moved by `0` are the data `V_o` with `M^n(U)` on the layer `n`. -/
@[simp]
theorem oldMovedData_zero (n : ℕ) (hn : n ≤ S.k) (V : Data G S) (U : GField G S.size) :
    oldMovedData hr hG n hn V U 0 = Function.update V n (fieldAverage S hr n hn U) := by
  rw [oldMovedData_eq_expMul, Pi.single_zero, Data.expMul_zero]

end OldMovedData

namespace DomainSeq

section MoveField

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)
  (hG : G.LieInput)

/-- **The field `𝓗(𝔟)` of the moves of a step** (Core, `prop:action-fluctuation` with
`thm:background-field`(ii), (iv)), at the base `U` of the old sequence `Ω_1 ⊃ ⋯ ⊃ Ω_n`
(`D.truncate n`) and the data `V`: on the polydisc `‖B'‖_∞ < a₈` of the moves `B'` of the field of
the layer `n`, with values in `𝔤^c`,
* `𝓗` is holomorphic and `𝓗(0) = 0`;
* at a site `x` of the block of the point `y` of the layer `j` of the old sequence,
  `a_j ‖𝓗(B')(x)‖ + a_j² ‖(∇_U 𝓗(B'))(x)‖ ≤ B₆ Σ_{c'} ‖B'(c')‖ e^{-δ d(y, c'_-)}`, `d` the weighted
  distance of the old sequence (`thm:background-field`(iv), integrated from `0` to `B'`);
* at real `B'`, the moved data `oldMovedData` are regular for the old sequence with the constant
  `a^v_1`;
* at a real move `B'` of the layer `n` (`IsLevelMove`: it vanishes at the bonds whose first end
  lies outside `Ω_n`, as the Core's moves on `𝖻(𝒪)` do), `(e^{ia₀𝓗(B')}U)^w` is a minimal
  configuration of the old sequence for the moved data, for a gauge transformation `w` with values
  in `G`, `𝓗(B')` taking its values in `𝔤`. -/
structure IsStepMoveField (a₀v a₁v : ℝ) (n : ℕ) (hn : n ≤ S.k) (V : Data G S)
    (U : GField G S.size) (a₈ B₆ δ : ℝ)
    (𝓗 : (Fin 4 × Site (S.cellNum n) → G.lieCSubmodule hG) → Form1 N S.size) : Prop where
  /-- `𝓗` is holomorphic on the polydisc (`thm:background-field`(ii)). -/
  analyticOnNhd : AnalyticOnNhd ℂ 𝓗 (Metric.ball 0 a₈)
  /-- `𝓗(0) = 0` (`thm:background-field`(ii)). -/
  map_zero : 𝓗 0 = 0
  /-- The decay away from the moved bonds (`thm:background-field`(iv), integrated). -/
  norm_le : ∀ B ∈ Metric.ball (0 : Fin 4 × Site (S.cellNum n) → G.lieCSubmodule hG) a₈,
    ∀ (μ ν : Fin 4) (x : Site S.size),
      S.spacing ((D.truncate n).toDomSeq.sc x) * ‖𝓗 B μ x‖ +
          S.spacing ((D.truncate n).toDomSeq.sc x) ^ 2 *
            ‖Dfw (S.spacing 0 : ℂ) U.toConfig ν (𝓗 B μ) x‖ ≤
        B₆ * ∑ c : Fin 4 × Site (S.cellNum n), ‖B c‖ *
          Real.exp (-(δ * (D.truncate n).siteDist (bc (D.truncate n).toDomSeq x)
            ((S.cells n hn).centre c.2)))
  /-- At real `B'` the moved data are regular for the old sequence (`prop:action-fluctuation`,
  "The data"). -/
  isRegularData : ∀ B : Fin 4 × Site (S.cellNum n) → LieSpace hG,
    (fun c ↦ LieSpace.toLieC hG (B c)) ∈ Metric.ball 0 a₈ →
      IsRegularData hr (D.truncate n) univ (oldMovedData hr hG n hn V U B) a₁v
  /-- At a real move `B'` of the layer `n` the moved configuration is minimal for the old sequence
  and the moved data (`prop:action-fluctuation`, "The minimiser"). -/
  isMinimal : ∀ B : Fin 4 × Site (S.cellNum n) → LieSpace hG,
    (fun c ↦ LieSpace.toLieC hG (B c)) ∈ Metric.ball 0 a₈ → D.IsLevelMove n hn B →
      ∃ (hH : ∀ μ x, 𝓗 (fun c ↦ LieSpace.toLieC hG (B c)) μ x ∈ G.lie)
        (w : Site S.size → G.carrier),
        IsMinimal hr (D.truncate n) univ hG a₀v (oldMovedData hr hG n hn V U B)
          (SupportField.restrict univ (U.spacingMove hH w))

end MoveField

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {S : Scales}
  {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {hG : G.LieInput}

/-- **A field of the moves on a polydisc is a field of the moves on every smaller polydisc**
(`IsStepMoveField`, Core `prop:action-fluctuation`). -/
theorem IsStepMoveField.mono {a₀v a₁v : ℝ} {n : ℕ} {hn : n ≤ S.k} {V : Data G S}
    {U : GField G S.size} {a₈ a₈' B₆ δ : ℝ}
    {𝓗 : (Fin 4 × Site (S.cellNum n) → G.lieCSubmodule hG) → Form1 N S.size}
    (h : D.IsStepMoveField hr hG a₀v a₁v n hn V U a₈ B₆ δ 𝓗) (ha : a₈' ≤ a₈) :
    D.IsStepMoveField hr hG a₀v a₁v n hn V U a₈' B₆ δ 𝓗 where
  analyticOnNhd := h.analyticOnNhd.mono (Metric.ball_subset_ball ha)
  map_zero := h.map_zero
  norm_le B hB := h.norm_le B (Metric.ball_subset_ball ha hB)
  isRegularData B hB := h.isRegularData B (Metric.ball_subset_ball ha hB)
  isMinimal B hB := h.isMinimal B (Metric.ball_subset_ball ha hB)

/-- **A field which agrees with a field of the moves on its polydisc is a field of the moves**
(`IsStepMoveField`, Core `prop:action-fluctuation`): every property of a field of the moves reads
it on the open polydisc `‖B'‖_∞ < a₈` only, which contains `0` when `a₈ > 0`. -/
theorem IsStepMoveField.congr {a₀v a₁v : ℝ} {n : ℕ} {hn : n ≤ S.k} {V : Data G S}
    {U : GField G S.size} {a₈ B₆ δ : ℝ}
    {𝓗 𝓗' : (Fin 4 × Site (S.cellNum n) → G.lieCSubmodule hG) → Form1 N S.size}
    (h : D.IsStepMoveField hr hG a₀v a₁v n hn V U a₈ B₆ δ 𝓗) (ha : 0 < a₈)
    (h𝓗 : Set.EqOn 𝓗 𝓗' (Metric.ball 0 a₈)) :
    D.IsStepMoveField hr hG a₀v a₁v n hn V U a₈ B₆ δ 𝓗' where
  analyticOnNhd := h.analyticOnNhd.congr Metric.isOpen_ball h𝓗
  map_zero := (h𝓗 (Metric.mem_ball_self ha)).symm.trans h.map_zero
  norm_le B hB := h𝓗 hB ▸ h.norm_le B hB
  isRegularData := h.isRegularData
  isMinimal B hB hBl := by
    obtain ⟨hH, w, hmin⟩ := h.isMinimal B hB hBl
    have e := h𝓗 hB
    exact ⟨e ▸ hH, w, by convert hmin using 4; exact e.symm⟩

/-- **`A(U_n(e^{iB'}V^{(n)})) = A(e^{ia₀𝓗(B')}U)`** (Core, `prop:action-fluctuation`, its first
identity): for a field `𝓗` of the moves (`IsStepMoveField`) and a real move `B'` of the layer `n`
(`IsLevelMove`) in its polydisc, the minimal configuration `U_n` of the old sequence in the axial
gauge of the rule `𝔱` (`orderBackground`), for the data with the field `e^{iB'}M^n(U)` on the layer
`n`, has the action of the configuration `e^{ia₀𝓗(B')}U` (`CoreLean.expMul`, the move of a
configuration by a `1`-form with values in `𝔤^c`): both are minimal
(`action_orderBackground_eq_of_isMinimal`), and the action is gauge invariant (`lem:action`(ii)). -/
theorem IsStepMoveField.action_orderBackground_eq {a₀v a₁v B₃ : ℝ} {n : ℕ} {hn : n ≤ S.k}
    {V : Data G S} {U : GField G S.size} {a₈ B₆ δ : ℝ}
    {𝓗 : (Fin 4 × Site (S.cellNum n) → G.lieCSubmodule hG) → Form1 N S.size}
    (h𝓗 : D.IsStepMoveField hr hG a₀v a₁v n hn V U a₈ B₆ δ 𝓗) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (H : MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃) (𝔱 : TransportRule G S)
    {B : Fin 4 × Site (S.cellNum n) → LieSpace hG}
    (hB : (fun c ↦ LieSpace.toLieC hG (B c)) ∈ Metric.ball 0 a₈) (hBl : D.IsLevelMove n hn B) :
    (CoreLean.action
        (D.orderBackground hr hG 𝔱 a₀v a₁v n (oldMovedData hr hG n hn V U B)).toConfig).re =
      (CoreLean.action (CoreLean.expMul (S.spacing 0 : ℂ) (𝓗 fun c ↦ LieSpace.toLieC hG (B c))
        U.toConfig)).re := by
  obtain ⟨hH, w, hmin⟩ := h𝓗.isMinimal B hB hBl
  rw [action_orderBackground_eq_of_isMinimal hRM H (h𝓗.isRegularData B hB) hmin 𝔱,
    GField.spacingMove, GField.toConfig_gauge, action_gauge, GField.toConfig_move_smul _ hH]

end DomainSeq

end CoreLean.WilsonLoop
