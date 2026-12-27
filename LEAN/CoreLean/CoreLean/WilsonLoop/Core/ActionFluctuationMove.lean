module

public import CoreLean.WilsonLoop.Core.ActionFluctuationChart
public import CoreLean.WilsonLoop.Core.ActionFluctuationField
public import CoreLean.WilsonLoop.Core.StepDataBridge
public import CoreLean.WilsonLoop.Core.StepOldBackground

/-!
# The moved configuration of a step is the moved configuration of the chart

In the proof of `prop:action-fluctuation` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
"The minimiser"), `lem:nearby-critical` is applied to the old sequence `Ω_1 ⊃ ⋯ ⊃ Ω_n` at the
background `U_{n+1}` and the data `V_o` moved by `e^{iB'}` on the layer `n`: the moved
configuration `e^{ia₀𝓗_d(𝔟)}U_{n+1}` of the chart `d`, `𝔟 = a_n⁻¹B'`, is critical, up to a gauge
transformation, for the moved data, so it has the action of the minimal configuration of the old
sequence for them (`thm:minimiser`(ii), `lem:action`(ii)).  The same holds for the moved
configuration `e^{ia₀𝓗(B')}U_{n+1}` of a field of the moves (`IsStepMoveField`), so the two have
one action.  Upstream's `RetainedUnit.step_min_at` carries out the first half on upstream's
sequences.

## Main statements

* `CoreLean.RetainedUnit.movedData_apply`: upstream's moved data `movedData S n U B'` are the
  averages of `U` for the old sequence, moved by `e^{iB'}` on the layer `n`.
* `CoreLean.WilsonLoop.DomainSeq.isCritical_spacingMove_of_eq`,
  `CoreLean.WilsonLoop.DomainSeq.action_spacingMove_of_eq`: upstream's critical moved
  configuration `(e^{ia₀𝓗}U)^w` of a sequence equal to `D.toSeqDom` is our critical field, with the
  action of `e^{ia₀𝓗}U`.
* `CoreLean.WilsonLoop.DomainSeq.oldSeq_reblockOf_toSeqDom`: upstream's old sequence of the
  reblocked sequence is the reblocked truncation.
* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.layerData_truncate_stepBackground`: the background
  of a step has the data `V_o` of the old sequence.
* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.movedData_stepLayerForm_apply`: upstream's moved
  data of the old sequence of a step, regarded with the block size `L^m`, at the move
  `stepLayerForm`, are our moved data `oldMovedData` at the move `stepFineMove`.
* `CoreLean.WilsonLoop.DomainSeq.eventually_action_expMul_eq_action_moveC`: the moved
  configuration of a field of the moves has the action of the moved configuration of the chart.

## Implementation notes

* **The old sequence.**  Upstream's old sequence `oldSeq (reblockOf D.toSeqDom m hm) n` is the
  sequence of `(D.truncate n).reblock m hm` only up to a propositional equality
  (`DomainSeq.oldSeq_toSeqDom`): the two define the emptied domains `Ω_j`, `j > n`, by different
  expressions.  The comparison of the critical fields is made for a sequence `T` equal to
  `D.toSeqDom` (`isCritical_spacingMove_of_eq`), by substitution; the data are compared bond by
  bond, the bonds of the two sequences having the same underlying triples.
* **No factor `L³`.**  Upstream's `RetainedUnit.step_min_at` asks the regularity constant times
  `L³` to be below `a^v_0`, since it carries the critical configuration to the new sequence
  (`regularField_new_of_old`).  Here the configuration is compared with the minimal configurations
  of the old sequence, for which `IsStepMoveField` is stated, so the Core's condition
  `(1 + C_J)(1 + 10B₅)s < a^v_0` suffices.

## References

* Core, `prop:action-fluctuation` and its proof ("The minimiser"), `lem:nearby-critical`,
  `thm:minimiser`(ii), `lem:action`(ii).
-/

@[expose] public section

open Filter Set
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational
  MultiscaleAverages WalkLocal PairConcrete

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Upstream's moved data -/

namespace RetainedUnit

/-- **The moved data are the moved averages** (upstream's `movedData`, Core
`prop:action-fluctuation`, "The data"): the data `V_o` of the old sequence `oldSeq S n` with the
field `e^{iB'}V^{(n)}` on the layer `n` are the averages of `U` for the old sequence
(`layerData_oldSeq`), multiplied by `e^{iB'}` on the layer `n`. -/
theorem movedData_apply (S : SeqDom) (n : ℕ) (U : Config N (SequenceAverages.N0 S))
    (B' : Form1 N (nn (hS S) S.mT S.k n)) (c : LBond (oldSeq S n)) :
    movedData S n U B' c =
      (if c.scale = n then expU (Complex.I • B' c.val.2.2 (crd S n c.val.2.1)) else 1) *
        layerData (oldSeq S n) U c := by
  rw [movedData, layerData_oldSeq]
  by_cases hc : c.scale < n
  · simp only [hc.ne, ↓reduceIte, one_mul, oldData_scale_lt S n _ _ c hc]
  · simp only [le_antisymm (scale_oldSeq_le S c) (not_lt.1 hc), ↓reduceIte,
      oldData_scale_n S n _ _ c hc]
    rfl

/-- Upstream's layer norm `n_b(b) = sup_c a_c ‖b(c)‖` of `lem:nearby-critical` is nonnegative. -/
theorem nearbyCriticalLayerNorm_nonneg (S : SeqDom) (b : LBond S → Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ nearbyCriticalLayerNorm S b :=
  Real.sSup_nonneg fun _ ⟨c, hc⟩ ↦ hc ▸ mul_nonneg (LBond.ac_pos c).le (norm_nonneg _)

end RetainedUnit

/-! ### Upstream's critical moved configurations on a sequence equal to ours -/

namespace SequenceIndex.LBond

/-- A bond of the layers carried along an equality of sequences has the same underlying triple. -/
theorem val_rec_heq {T T' : SeqDom} (h : T = T') (c : LBond T) :
    HEq (h ▸ c : LBond T').val c.val := by
  subst h
  rfl

end SequenceIndex.LBond

namespace WilsonLoop.DomainSeq

open RetainedUnit _root_.CoreLean.GaugeGroup

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}

/-- **Upstream's critical moved configuration on a sequence equal to ours is our critical field**
(Core, `eq:moved-minimiser`, `def:minimal`(i)): for a sequence `T` of upstream equal to
`D.toSeqDom` and data `V'` of `T` which are `V.toLayer D` along the equality, if upstream's
configuration `(e^{ia₀𝓗}U)^w` (`AverageHolo.moveC`, for a form `𝓗` with values in `𝔤` and `w` with
values in `G`) has the data `V'`, lies in `𝔘(γ)`, `0 ≤ γ ≤ c₂`, and is critical, then the gauge
field `(e^{ia₀𝓗}U)^w` is critical in our `𝔘(γ) ∩ 𝔙(V)` (`isCritical_restrict_univ_iff`,
`GField.cast_toConfig_gauge_spacing_move`). -/
theorem isCritical_spacingMove_of_eq (hRM : 2 * S.L ≤ R * S.L ^ e) (hG : G.LieInput)
    {V : Data G S} {γ : ℝ} (hγ : 0 ≤ γ) (hγc : γ ≤ regAvgSmallConst G r S.L)
    (U : GField G S.size) {T : SeqDom} (hT : T = D.toSeqDom)
    (hN : S.size = SequenceAverages.N0 T) {V' : LBond T → GLN}
    (hV' : ∀ c, V' c = V.toLayer D (hT ▸ c)) {Hf : Form1 N (SequenceAverages.N0 T)}
    (hHf : ∀ μ x, Hf μ x ∈ G.lie) {w : Site (SequenceAverages.N0 T) → GLN}
    (hw : ∀ x, w x ∈ G.carrier)
    (hfib : (AverageHolo.moveC (U.toConfig.cast hN) (aC T • Hf)).gauge w ∈ DataFibre T G V')
    (hreg : RegularField T hG ((AverageHolo.moveC (U.toConfig.cast hN) (aC T • Hf)).gauge w) γ)
    (hcrit : CriticalField T hG ((AverageHolo.moveC (U.toConfig.cast hN) (aC T • Hf)).gauge w)) :
    IsCritical hr D Finset.univ hG γ V (SupportField.restrict Finset.univ
      (U.spacingMove (Form1.cast_apply_mem hN.symm hHf) fun y ↦ ⟨w (y.cast hN), hw _⟩)) := by
  subst hT
  obtain rfl : V' = V.toLayer D := funext hV'
  have e := GField.cast_toConfig_gauge_spacing_move D U (Form1.cast_apply_mem hN.symm hHf) hw
  rw [Form1.cast_cast, Form1.cast_rfl] at e
  exact (isCritical_restrict_univ_iff hr hRM hG hγ hγc _).2 ⟨e ▸ hfib, e ▸ hreg, e ▸ hcrit⟩

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The action of upstream's moved configuration on a sequence equal to ours** (`lem:action`(ii)):
the gauge field `(e^{ia₀𝓗}U)^w` has the action of upstream's `e^{ia₀𝓗}U` (`AverageHolo.moveC`),
for a sequence `T` of upstream equal to `D.toSeqDom`. -/
theorem action_spacingMove_of_eq (U : GField G S.size) {T : SeqDom} (hT : T = D.toSeqDom)
    (hN : S.size = SequenceAverages.N0 T) {Hf : Form1 N (SequenceAverages.N0 T)}
    (hHf : ∀ μ x, Hf μ x ∈ G.lie) (w : Site S.size → G.carrier) :
    CoreLean.action (U.spacingMove (Form1.cast_apply_mem hN.symm hHf) w).toConfig =
      CoreLean.action (AverageHolo.moveC (U.toConfig.cast hN) (aC T • Hf)) := by
  subst hT
  have e := GField.cast_toConfig_gauge_spacing_move D U (Form1.cast_apply_mem hN.symm hHf)
    (w := fun y ↦ w (y.cast hN.symm)) fun y ↦ (w _).2
  rw [Form1.cast_cast, Form1.cast_rfl] at e
  have : NeZero (SequenceAverages.N0 D.toSeqDom) := ⟨hN ▸ NeZero.ne S.size⟩
  rw [← CoreLean.action_gauge _ fun y ↦ (w (y.cast hN.symm) : GLN), ← e, CoreLean.action_cast]
  congr 3
  funext y
  simp only [Site.cast_symm_cast]

omit [NeZero N] [CompactSpace G.carrier] [NeZero R] in
/-- The truncation of a reblocked sequence is the reblocked truncation. -/
theorem truncate_reblock (D : DomainSeq S e he R) (n : ℕ) {m : ℕ} (hm : m ≤ e) :
    (D.reblock m hm).truncate n = (D.truncate n).reblock m hm :=
  rfl

omit [NeZero N] [CompactSpace G.carrier] in
/-- **Upstream's old sequence of the reblocked sequence** (Core, `def:step-setting`): the old
sequence `oldSeq (reblockOf D.toSeqDom m hm) n` of upstream is the sequence of the truncation of `D`
after the order `n`, regarded with the block size `L^m` (`DomainSeq.oldSeq_toSeqDom`). -/
theorem oldSeq_reblockOf_toSeqDom (D : DomainSeq S e he R) (n : ℕ) {m : ℕ}
    (hm : m ≤ D.toSeqDom.mM) :
    oldSeq (reblockOf D.toSeqDom m hm) n = ((D.truncate n).reblock m hm).toSeqDom :=
  (D.reblock m hm).oldSeq_toSeqDom n

variable {hG : G.LieInput} {a₀v a₁v B₃ : ℝ} {Mc n : ℕ} {V : Data G S} {ε₁ : ℝ}

/-- **The background of a step has the data of the old sequence** (Core, the remark after
`def:step-setting`): in the setting of a step of the order `n` with `L ≤ M_c`, `ε₁ ≤ a^v_1` and
`max(B₃, 0) ε₁ ≤ c₂`, upstream's data `layerData` of the background `U_{n+1}` for the truncation
of `D` after the order `n` are the data `V_o`, `V` with `M^n(U_{n+1})` on the layer `n`
(`IsStepSetting.isCritical_truncate_update`, `isCritical_restrict_univ_iff`). -/
theorem IsStepSetting.layerData_truncate_stepBackground
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hn : n ≤ S.k)
    (hε₁ : ε₁ ≤ a₁v) (hc : max B₃ 0 * ε₁ ≤ regAvgSmallConst G r S.L) (𝔱 : TransportRule G S) :
    layerData (D.truncate n).toSeqDom
        ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast (D.truncate n).size_eq_N0) =
      Data.toLayer (D.truncate n) (Function.update V n
        (fieldAverage S hr n hn (stepBackgroundField hr D Finset.univ hG 𝔱 a₀v a₁v V))) :=
  ((isCritical_restrict_univ_iff hr (hset.two_mul_L_le hLMc) hG hset.max_mul_nonneg hc _).1
    (hset.isCritical_truncate_update (hset.two_mul_L_le hLMc) hn hε₁
      (hset.isMinimal_stepBackgroundField hLMc hε₁ 𝔱))).1.2

/-- **Upstream's moved data of a step are ours** (Core, `prop:action-fluctuation`, "The data"): in
the setting of a step of the order `n` with `L ≤ M_c`, `ε₁ ≤ a^v_1` and `max(B₃, 0) ε₁ ≤ c₂`, at a
bond of upstream's old sequence regarded with the block size `L^m`, upstream's moved data
`movedData` of the background `U_{n+1}` at the move `stepLayerForm B'` are our moved data
`oldMovedData` at the move `stepFineMove B'`, at the bond of the truncation with the same triple:
on the layers `j < n` both are `V_j`, the averages of `U_{n+1}`
(`layerData_truncate_stepBackground`), and on the layer `n` both are `e^{iB'}M^n(U_{n+1})`
(`RetainedUnit.movedData_apply`, `oldMovedData_eq_expMul`, `stepLayerForm_eq_cast_stepFineMove`). -/
theorem IsStepSetting.movedData_stepLayerForm_apply
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hn : n + 1 ≤ S.k)
    (hε₁ : ε₁ ≤ a₁v) (hc : max B₃ 0 * ε₁ ≤ regAvgSmallConst G r S.L) {m : ℕ}
    (hm : m ≤ D.toSeqDom.mM) (Y : (D.stepCoordinateSets n hn).fine → LieSpace hG)
    (c : LBond (oldSeq (reblockOf D.toSeqDom m hm) n))
    (c' : LBond ((D.truncate n).reblock m hm).toSeqDom) (hcc : c'.val = c.val) :
    movedData (reblockOf D.toSeqDom m hm) n
        ((D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V).cast D.size_eq_N0)
        (D.stepLayerForm hG hn Y) c =
      (oldMovedData hr hG n (by omega) V
        (stepBackgroundField hr D Finset.univ hG (TransportRule.mean S hr hG) a₀v a₁v V)
        (D.stepFineMove hG n hn Y)).toLayer ((D.truncate n).reblock m hm) c' := by
  have hbase := hset.layerData_truncate_stepBackground hLMc (by omega) hε₁ hc
    (TransportRule.mean S hr hG)
  obtain ⟨q, hq⟩ := c
  obtain ⟨q', hq'⟩ := c'
  dsimp only at hcc
  subst hcc
  have hR : Data.toLayer ((D.truncate n).reblock m hm) (oldMovedData hr hG n (by omega) V
        (stepBackgroundField hr D Finset.univ hG (TransportRule.mean S hr hG) a₀v a₁v V)
        (D.stepFineMove hG n hn Y)) ⟨q', hq'⟩ =
      expU (Complex.I • ((D.truncate n).reblock m hm).lieRows hG
          (Pi.single (M := fun i ↦ Fin 4 × Site (S.cellNum i) → LieSpace hG) n
            (D.stepFineMove hG n hn Y)) ⟨q', hq'⟩) *
        Data.toLayer ((D.truncate n).reblock m hm) (Function.update V n (fieldAverage S hr n
          (by omega) (stepBackgroundField hr D Finset.univ hG (TransportRule.mean S hr hG) a₀v a₁v
            V))) ⟨q', hq'⟩ := by
    rw [oldMovedData_eq_expMul, toLayer_expMul]
    rfl
  refine (RetainedUnit.movedData_apply _ n _ _ _).trans (Eq.trans ?_ hR.symm)
  congr 1
  · clear hR
    generalize (D.truncate n).reblock m hm = D'' at hq' ⊢
    obtain ⟨j, y, μ⟩ := q'
    change (if j = n then _ else 1) = expU (Complex.I • LieSpace.val
      (Pi.single (M := fun i ↦ Fin 4 × Site (S.cellNum i) → LieSpace hG) n
        (D.stepFineMove hG n hn Y) j (μ, D''.lbondSite ⟨(j, y, μ), hq'⟩)))
    by_cases hj : j = n
    · subst hj
      simp only [↓reduceIte, Pi.single_eq_same, stepLayerForm_eq_cast_stepFineMove]
      erw [Form1.cast_apply_eq]
      rfl
    · simp [hj]
  · exact congrFun hbase ⟨q', hq'⟩

end WilsonLoop.DomainSeq

/-! ### The minimiser -/

/-- **The class of the critical configurations of `lem:nearby-critical` contains the base class**:
for `C_pf ≥ 1`, `B₅, C_J ≥ 0` and `α ≥ 0`, `α ≤ (1 + C_J)(1 + 10B₅) C_pf α`, so a bound `c` on the
latter bounds `α`. -/
theorem WilsonLoop.le_of_nearbyRegularConst_lt {α Cpf B₅ CJ c : ℝ} (hα : 0 ≤ α) (hCpf : 1 ≤ Cpf)
    (hB₅ : 0 ≤ B₅) (hCJ : 0 ≤ CJ) (h : (1 + CJ) * (1 + 10 * B₅) * (Cpf * α) < c) : α ≤ c := by
  have h₁ : 1 ≤ (1 + CJ) * (1 + 10 * B₅) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  calc α ≤ Cpf * α := le_mul_of_one_le_left hα hCpf
    _ ≤ (1 + CJ) * (1 + 10 * B₅) * (Cpf * α) :=
      le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans hCpf) hα) h₁
    _ ≤ c := h.le

namespace WilsonLoop.DomainSeq

open RetainedUnit _root_.CoreLean.GaugeGroup

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] (hG : G.LieInput) {S : Scales}
  {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) {n : ℕ} (hn : n + 1 ≤ S.k)

/-- **The moved configuration of a field of the moves has the action of the moved configuration
of the chart** (Core, `prop:action-fluctuation`, "The minimiser": `lem:nearby-critical` at the old
sequence with `U₀ = U_{n+1}` and `α₀ = B₃ε₁`, and `thm:minimiser`(ii)): in the setting of a step of
the order `n` with `L ≤ M_c` and `ε₁ ≤ a^v_1`, where `thm:minimiser` holds for the old sequence,
let `𝓗` be a field of the moves at the background `U_{n+1}` of the mean rule
(`IsStepMoveField`), and `d` a chart of the old sequence regarded with the block size `L^m` at
`U_{n+1}` with the constant `α = max(B₃, 0) ε₁` of the base, with the conclusion of
`lem:nearby-critical` for its numbers (`NearbyClause`).  If `s = C_pf α` satisfies the conditions
of `lem:nearby-critical` strictly, and the constant `(1 + C_J)(1 + 10B₅) s` of the regularity of
the critical configurations it gives is below `a^v_0` and the threshold `regAvgSmallConst` of the
classes, then for real `B'` near `0`

`A(e^{ia₀𝓗(B')}U_{n+1}) = A(e^{ia₀𝓗_d(𝔟)}U_{n+1})`,

`𝔟 = a_n⁻¹ B'` the constraint field of the move (`stepChartRows`) and `𝓗_d` the critical solution
of the chart (`retainedCriticalSolution`).  The action is read through its real part.

The proof: for `B'` small, upstream's moved data of the old sequence are our moved data
(`IsStepSetting.movedData_stepLayerForm_apply`), and their constraint field is `𝔟`
(`RetainedUnit.row_moved`), of layer norm at most a bound `b₀` of `B'`
(`RetainedUnit.layerNorm_moved`), chosen so that the conditions hold at `s + b₀`.  So
`lem:nearby-critical` gives a gauge transform of `e^{ia₀𝓗_d(𝔟)}U_{n+1}` critical for the moved
data in `𝔘((1 + C_J)(1 + 10B₅)(s + n_b))` of the old sequence (`isCritical_spacingMove_of_eq`); it
has the action of the minimal configuration `U_n(e^{iB'}V^{(n)})` of the old sequence
(`action_orderBackground_eq_of_isCritical`), and so has `e^{ia₀𝓗(B')}U_{n+1}`
(`IsStepMoveField.action_orderBackground_eq`).  The critical configuration is compared with the
minimal configurations of the old sequence itself, so the factor `L³` of upstream's
`RetainedUnit.step_min_at`, which carries the regularity to the new sequence, does not enter.

The constants of the chart are those of the Core: `a₅ > 0` (`NearbyClause` assumes
`n_b(𝔟) ≤ a₅`, vacuous for `a₅ < 0`), `C_pf ≥ 1` and `B₅, C_J ≥ 0` (as in upstream's
`step_min_at`). -/
theorem eventually_action_expMul_eq_action_moveC [ConnectedSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) {a₀v a₁v B₃ ε₁ : ℝ} {Mc : ℕ} {V : Data G S}
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hε₁ : ε₁ ≤ a₁v)
    (hold : MinimalOrbit hr (D.truncate n) Finset.univ hG a₀v a₁v B₃) {a₈ B₆ δ : ℝ}
    {𝓗 : (Fin 4 × Site (S.cellNum n) → G.lieCSubmodule hG) → Form1 N S.size} (ha₈ : 0 < a₈)
    (h𝓗 : D.IsStepMoveField hr hG a₀v a₁v n (by omega) V
      (stepBackgroundField hr D Finset.univ hG (TransportRule.mean S hr hG) a₀v a₁v V) a₈ B₆ δ 𝓗)
    {m : ℕ} (hm : m ≤ D.toSeqDom.mM) {Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ : ℝ}
    {d : RetainedCriticalSolutionData (S := oldSeq (reblockOf D.toSeqDom m hm) n) hG
      ((D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V).cast D.size_eq_N0)
      (Cpf * (max B₃ 0 * ε₁)) a₄ B_H C₆}
    (hV : NearbyClause hG _ d (max B₃ 0 * ε₁) Cpf a₅ B₅ c₄ cb CJ) (ha₅ : 0 < a₅)
    (hCpf : 1 ≤ Cpf) (hB₅ : 0 ≤ B₅) (hCJ : 0 ≤ CJ)
    (hs₁ : (S.L : ℝ) * B₅ * (Cpf * (max B₃ 0 * ε₁)) < c₄)
    (hs₂ : (1 + 10 * B₅) * (Cpf * (max B₃ 0 * ε₁)) < cb)
    (hs₃ : 512 * (B₅ + Real.sqrt N * Cpf) * (Cpf * (max B₃ 0 * ε₁)) < 1)
    (hs₄ : (1 + CJ) * (1 + 10 * B₅) * (Cpf * (max B₃ 0 * ε₁)) < a₀v)
    (hs₅ : (1 + CJ) * (1 + 10 * B₅) * (Cpf * (max B₃ 0 * ε₁)) < regAvgSmallConst G r S.L) :
    ∀ᶠ Y in 𝓝 0,
      (CoreLean.action (CoreLean.expMul (S.spacing 0 : ℂ)
          (𝓗 fun c ↦ LieSpace.toLieC hG (D.stepFineMove hG n hn Y c))
          (D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V))).re =
        (CoreLean.action (AverageHolo.moveC
          ((D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V).cast D.size_eq_N0)
          (aC (oldSeq (reblockOf D.toSeqDom m hm) n) •
            retainedCriticalSolution d (D.stepChartRows hG hn hm Y)))).re := by
  have hα : 0 ≤ max B₃ 0 * ε₁ := hset.max_mul_nonneg
  have hc := le_of_nearbyRegularConst_lt hα hCpf hB₅ hCJ hs₅
  have hRM := hset.two_mul_L_le hLMc
  -- a bound `b₀ > 0` of the moves at which the conditions of `lem:nearby-critical` hold
  have hev : ∀ᶠ b : ℝ in 𝓝[>] 0, b < Real.log 2 ∧ b < a₅ ∧
      (S.L : ℝ) * B₅ * (Cpf * (max B₃ 0 * ε₁) + b) < c₄ ∧
      (1 + 10 * B₅) * (Cpf * (max B₃ 0 * ε₁) + b) < cb ∧
      512 * (B₅ + Real.sqrt N * Cpf) * (Cpf * (max B₃ 0 * ε₁) + b) < 1 ∧
      (1 + CJ) * (1 + 10 * B₅) * (Cpf * (max B₃ 0 * ε₁) + b) < a₀v ∧
      (1 + CJ) * (1 + 10 * B₅) * (Cpf * (max B₃ 0 * ε₁) + b) < regAvgSmallConst G r S.L := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    simp only [eventually_and]
    repeat' apply And.intro
    all_goals
      apply ContinuousAt.eventually_lt (by fun_prop) continuousAt_const
      try simp only [add_zero]
      first | exact Real.log_pos one_lt_two | assumption
  obtain ⟨b₀, hb₀, hb₀log, hb₀a₅, h₁, h₂, h₃, h₄, h₅⟩ :=
    (eventually_mem_nhdsWithin.and hev).exists
  -- the moves near `0` lie in the polydisc of `𝓗` and are bounded by `b₀`
  have hY₁ : ∀ᶠ Y in 𝓝 (0 : (D.stepCoordinateSets n hn).fine → LieSpace hG),
      (fun c ↦ LieSpace.toLieC hG (D.stepFineMove hG n hn Y c)) ∈ Metric.ball 0 a₈ := by
    have hcont : Continuous fun Y : (D.stepCoordinateSets n hn).fine → LieSpace hG ↦
        fun c ↦ LieSpace.toLieC hG (D.stepFineMove hG n hn Y c) :=
      continuous_pi fun c ↦ (LieSpace.toLieC hG).continuous.comp
        ((continuous_apply c).comp (D.stepFineMove hG n hn).continuous_of_finiteDimensional)
    refine hcont.continuousAt.preimage_mem_nhds ?_
    simpa [← Pi.zero_def] using Metric.ball_mem_nhds 0 ha₈
  have hY₂ : ∀ᶠ Y in 𝓝 (0 : (D.stepCoordinateSets n hn).fine → LieSpace hG),
      ∀ μ x, ‖D.stepLayerForm hG hn Y μ x‖ ≤ b₀ := by
    have h := ((D.stepLayerForm hG hn).continuous_of_finiteDimensional.tendsto 0).norm
    rw [map_zero, norm_zero] at h
    filter_upwards [h.eventually (gt_mem_nhds hb₀)] with Y hY μ x
    exact ((norm_le_pi_norm (D.stepLayerForm hG hn Y μ) x).trans
      (norm_le_pi_norm (D.stepLayerForm hG hn Y) μ)).trans hY.le
  filter_upwards [hY₁, hY₂] with Y hB hYb
  -- the conditions of `lem:nearby-critical` at every layer norm `t ≤ b₀`
  have hcond : ∀ t, 0 ≤ t → t ≤ b₀ → t ≤ a₅ ∧
      (S.L : ℝ) * B₅ * (Cpf * (max B₃ 0 * ε₁) + t) < c₄ ∧
      (1 + 10 * B₅) * (Cpf * (max B₃ 0 * ε₁) + t) ≤ cb ∧
      512 * (B₅ + Real.sqrt N * Cpf) * (Cpf * (max B₃ 0 * ε₁) + t) ≤ 1 ∧
      0 ≤ (1 + CJ) * (1 + 10 * B₅) * (Cpf * (max B₃ 0 * ε₁) + t) ∧
      (1 + CJ) * (1 + 10 * B₅) * (Cpf * (max B₃ 0 * ε₁) + t) ≤ a₀v ∧
      (1 + CJ) * (1 + 10 * B₅) * (Cpf * (max B₃ 0 * ε₁) + t) ≤ regAvgSmallConst G r S.L := by
    intro t ht htb
    have hst : Cpf * (max B₃ 0 * ε₁) + t ≤ Cpf * (max B₃ 0 * ε₁) + b₀ := by linarith
    have hCpf0 : 0 ≤ Cpf := zero_le_one.trans hCpf
    have hk : 0 ≤ (1 + CJ) * (1 + 10 * B₅) := by positivity
    exact ⟨htb.trans hb₀a₅.le,
      (mul_le_mul_of_nonneg_left hst (by positivity)).trans_lt h₁,
      ((mul_le_mul_of_nonneg_left hst (by positivity)).trans_lt h₂).le,
      ((mul_le_mul_of_nonneg_left hst (by positivity)).trans_lt h₃).le,
      by positivity, ((mul_le_mul_of_nonneg_left hst hk).trans_lt h₄).le,
      ((mul_le_mul_of_nonneg_left hst hk).trans_lt h₅).le⟩
  have hk : n ≤ (reblockOf D.toSeqDom m hm).k := show n ≤ D.toSeqDom.k by rw [toSeqDom_k]; omega
  have hBlog : ∀ μ x, ‖D.stepLayerForm hG hn Y μ x‖ < Real.log 2 :=
    fun μ x ↦ (hYb μ x).trans_lt hb₀log
  have hc' := hcond _ (nearbyCriticalLayerNorm_nonneg _ _)
    (layerNorm_moved (reblockOf D.toSeqDom m hm) hk
      ((D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V).cast D.size_eq_N0)
      (D.stepLayerForm hG hn Y) hBlog hb₀.le hYb)
  -- the moved data are ours
  have hT := oldSeq_reblockOf_toSeqDom D n hm
  have hdata := fun c ↦ hset.movedData_stepLayerForm_apply hLMc hn hε₁ hc hm Y c (hT ▸ c)
    (eq_of_heq (SequenceIndex.LBond.val_rec_heq hT c))
  obtain ⟨he, -, hconc⟩ := hV _
    (fun c ↦ (congrArg (· ∈ G.carrier) (hdata c)).mpr (Data.toLayer_mem _ _ _))
    (constraintDefined_moved _ _ _ hBlog) hc'.1 hc'.2.1 hc'.2.2.1 hc'.2.2.2.1
  obtain ⟨-, hlie, -, hu, -, hcrit, hfib, hreg⟩ := hconc
  -- the moved configuration of the chart is critical for the moved data of the old sequence
  have hRM' : 2 * S.L ≤ R * S.L ^ (e - m) * S.L ^ m := by
    rw [reblock_mul_pow S (e := e) hm R]; exact hRM
  have hcr := isCritical_spacingMove_of_eq (D := (D.truncate n).reblock m hm) (hr := hr) hRM' hG
    hc'.2.2.2.2.1 hc'.2.2.2.2.2.2
    (stepBackgroundField hr D Finset.univ hG (TransportRule.mean S hr hG) a₀v a₁v V) hT
    D.size_eq_N0 hdata hlie hu hfib hreg hcrit
  -- the two configurations have the action of the minimal configuration of the old sequence
  refine (h𝓗.action_orderBackground_eq hRM hold (TransportRule.mean S hr hG) hB).symm.trans ?_
  rw [action_orderBackground_eq_of_isCritical hRM hold le_rfl (h𝓗.isRegularData _ hB)
    (hcr.mono hc'.2.2.2.2.2.1) _, action_spacingMove_of_eq _ hT D.size_eq_N0 hlie]
  -- the constraint field of the moved data is `𝔟` (`row_moved`)
  beta_reduce
  congr 4
  rw [← he]
  exact congrArg (retainedCriticalSolution d) (row_moved _ hk _ _ hBlog)

end WilsonLoop.DomainSeq

end CoreLean
