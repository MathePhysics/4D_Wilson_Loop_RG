module

public import CoreLean.CubeRepCharts
public import CoreLean.RAF34
public import CoreLean.SeqDomExponents
public import CoreLean.WilsonLoop.Core.StepDataBridge

/-!
# The uniform chart of `thm:critical`, and the chart of the old sequence of a step

`thm:critical` and `lem:nearby-critical` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) give,
at a regular critical configuration `U` with a small constant `α`, the chart `𝓗`, `𝓗₁`, `H₁`, `𝒜₁`
of the critical configurations near `U`, with numbers which depend on `L` and `G` only.  This file
states that chart once, on every sequence with a fixed block exponent `m` and a large separation
(`CriticalChartNumbers.IsUniform`), and specialises it to the old sequence of a step.

In the proof of `prop:action-fluctuation` the functions of `sec:critical-point` are those of the old
sequence `𝕋 ⊃ Ω_1 ⊃ ⋯ ⊃ Ω_n`, regarded with a block size `M₁`, at the pair
`(U_{n+1}, J(U_{n+1}))`: `U_{n+1}` is critical for the old sequence and lies in `𝔘(B₃ε₁)` (the
remark after `def:step-setting`).

The chart is upstream's: a `RetainedCriticalSolutionData` `d`, with the facts of `thm:critical` at
`d` (`RetainedUnit.ChartFacts`: the conclusions of the theorem, the operators of the functional,
the symmetry of `Δ^{(2)}`, the criticality of the base) and the conclusion of
`lem:nearby-critical` for all nearby data (`NearbyClause`).

## Main definitions

* `CoreLean.WilsonLoop.CriticalChartNumbers`: the block exponent `m`, the separation `ρ`, the
  bound `a` on the constant of the base, and the numbers of `thm:critical` and
  `lem:nearby-critical`.
* `CoreLean.WilsonLoop.CriticalChartNumbers.ChartAt`: the chart at a configuration, at these
  numbers.
* `CoreLean.WilsonLoop.CriticalChartNumbers.IsUniform`: the chart at every regular critical
  configuration with `α ≤ a` of every sequence with the scale factor `L`, the block exponent `m`
  and the separations `ρ ≤ RM`, `21L ≤ R`.
* `CoreLean.WilsonLoop.CriticalChartNumbers.stepBlockSize`: the bound `M_c` on the block size of a
  step for which the old sequence, regarded with the block size `L^m`, has these separations.

## Main statements

* `CoreLean.WilsonLoop.le_of_nearbyRegularConst_lt`: the constant `(1 + C_J)(1 + 10B₅) C_pf α` of
  the critical configurations of `lem:nearby-critical` bounds `α`.
* `CoreLean.WilsonLoop.CriticalChartNumbers.exists_isUniform`: the numbers exist, with the block
  exponent above any given bound, and depend on `L`, `G` and that bound only (Core,
  `thm:critical`, `lem:nearby-critical`).
* `CoreLean.WilsonLoop.CriticalChartNumbers.IsUniform.exists_chartAt_oldSeq`: the chart of the old
  sequence of upstream's step, regarded with the block size `L^m`.
* `CoreLean.WilsonLoop.CriticalChartNumbers.IsUniform.exists_chartAt_of_isMinimal`,
  `CoreLean.WilsonLoop.CriticalChartNumbers.IsUniform.exists_chartAt_stepBackground`: the chart of
  the old sequence at a minimal configuration of our setting of a step (`DomainSeq.IsStepSetting`),
  and at its background `U_{n+1}`, with the constant `max(B₃, 0) ε₁`, for all numbers `a^v_0`,
  `a^v_1`, `B₃`.

## Implementation notes

* **The order of the choices.**  Upstream's `RetainedUnit.action_fluctuation` chooses the numbers
  of `thm:minimiser` together with the chart.  Here the numbers of the chart come first, and the
  smallness of the base enters only through `α ≤ a`; the numbers `a^v_0`, `a^v_1`, `B₃` of a step
  are arbitrary, and the condition is `max(B₃, 0) ε₁ ≤ a`.  The users of the chart (the expansion
  of the action in the fluctuation, `DomainSeq.exists_action_expMul_moveField_expansion`) choose
  their radii after it, with the positive numbers which `CriticalChartNumbers` records.
* **The block size.**  The chart lives on the old sequence regarded with the block size `L^m`, `m`
  the exponent of upstream's common charts (`retained_nearby_common_charts_at_least_F`), not the
  exponent `m₁` of `thm:minimiser` with which the Core regards the old sequence.  This suffices:
  the chart is a statement about the critical configurations near `U`, which do not depend on the
  block size, and the uniqueness in `thm:critical`(ii) identifies the two charts on the real data.
  The bound `M_c = max(L^{m+3}, ⌈ρ⌉)` gives `m ≤ m_M` (recorded in the conclusion), the separations
  of the reblocked sequence, and `10 L^m < L^{m_𝕋}` (`SeqDom.ten_mul_pow_lt_pow_mT`).
* **`CriticalBall`.**  `exists_criticalBall` (`Core/CriticalBall.lean`) builds its chart from the
  starting chart of upstream, which records `d.B = B_H` for the analyticity on a ball of complex
  rows.  Upstream's common charts `RetainedNearbyCriticalPairFAt` do not record it, so that
  `CriticalBall` is not derived from `IsUniform` here.

## References

* Core, `thm:critical`, `lem:nearby-critical`, `prop:action-fluctuation` and its proof ("The
  minimiser", "The functional"), the remark after `def:step-setting`, `thm:minimiser`(i).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology
open Filter

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational
  MultiscaleAverages WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The numbers of the uniform chart** (Core, `thm:critical`, `lem:nearby-critical`): the block
exponent `m`, the separation `ρ`, the bound `a > 0` on the constant of the base, and the numbers
`C_pf ≥ 1`, `a₄ > 0`, `B_H > 0`, `C₆ ≥ 1`, `a₅ > 0`, `B₅ ≥ 0`, `c₄ > 0`, `c_b > 0`, `C_J ≥ 0` of the
two statements. -/
structure CriticalChartNumbers where
  /-- The block exponent of the sequences of the chart. -/
  m : ℕ
  /-- The lower bound on the product `RM` of the separation and the block size. -/
  ρ : ℝ
  /-- The bound on the constant of the base. -/
  a : ℝ
  /-- The constant `C_pf` of the regularity of the base in the chart. -/
  Cpf : ℝ
  /-- The radius `a₄` of the lift. -/
  a₄ : ℝ
  /-- The bound `B_H` of the linear lift. -/
  B_H : ℝ
  /-- The constant `C₆` of the fixed points. -/
  C₆ : ℝ
  /-- The radius `a₅` of the constraint fields. -/
  a₅ : ℝ
  /-- The constant `B₅` of `lem:nearby-critical`. -/
  B₅ : ℝ
  /-- The bound `c₄` of `lem:nearby-critical`. -/
  c₄ : ℝ
  /-- The bound `c_b` of `lem:nearby-critical`. -/
  cb : ℝ
  /-- The constant `C_J` of `lem:nearby-critical`. -/
  CJ : ℝ
  a_pos : 0 < a
  one_le_Cpf : 1 ≤ Cpf
  a₄_pos : 0 < a₄
  B_H_pos : 0 < B_H
  one_le_C₆ : 1 ≤ C₆
  a₅_pos : 0 < a₅
  B₅_nonneg : 0 ≤ B₅
  c₄_pos : 0 < c₄
  cb_pos : 0 < cb
  CJ_nonneg : 0 ≤ CJ

/-- **The class of the critical configurations of `lem:nearby-critical` contains the base class**
(Core, proof of `lem:nearby-critical`, "The plaquettes": `α₀ ≤ C_pf α₀ ≤ s`): for `C_pf ≥ 1`,
`B₅, C_J ≥ 0` (`one_le_Cpf`, `B₅_nonneg`, `CJ_nonneg`) and `α ≥ 0`,
`α ≤ (1 + C_J)(1 + 10B₅) C_pf α`, so a bound `c` on the latter bounds `α`. -/
theorem le_of_nearbyRegularConst_lt {α Cpf B₅ CJ c : ℝ} (hα : 0 ≤ α) (hCpf : 1 ≤ Cpf)
    (hB₅ : 0 ≤ B₅) (hCJ : 0 ≤ CJ) (h : (1 + CJ) * (1 + 10 * B₅) * (Cpf * α) < c) : α ≤ c := by
  have h₁ : 1 ≤ (1 + CJ) * (1 + 10 * B₅) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  calc α ≤ Cpf * α := le_mul_of_one_le_left hα hCpf
    _ ≤ (1 + CJ) * (1 + 10 * B₅) * (Cpf * α) :=
      le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans hCpf) hα) h₁
    _ ≤ c := h.le

/-- **The conclusion of `lem:nearby-critical` for all nearby data, at the chart `d`** (Core,
`lem:nearby-critical`): for every field `V` near the layer data of `U` whose constraint field is
defined and small, the constraint field is that of the mean rule, has values in `𝔤`, and the
critical configuration of `d` at it has the properties of the lemma.  This is the clause of
upstream's former `RetainedUnit.NearbyClause`, at the Dirichlet domain `𝕋`. -/
def NearbyClause (hG : G.LieInput) (S : SeqDom) {U : Config N (SequenceAverages.N0 S)}
    {α₀ a₄ B_H C₆ : ℝ} (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆)
    (α Cpf a₅ B₅ c₄ cb CJ : ℝ) : Prop :=
  ∀ V : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ c, V c ∈ G.carrier) →
    RetainedNearbyConstraintDefined S V (layerData S U) →
    nearbyCriticalLayerNorm S (principalConstraintField S V (layerData S U)) ≤ a₅ →
    (S.L : ℝ) * B₅ * (Cpf * α + nearbyCriticalLayerNorm S
      (principalConstraintField S V (layerData S U))) < c₄ →
    (1 + 10 * B₅) * (Cpf * α + nearbyCriticalLayerNorm S
      (principalConstraintField S V (layerData S U))) ≤ cb →
    512 * (B₅ + Real.sqrt N * Cpf) *
      (Cpf * α + nearbyCriticalLayerNorm S (principalConstraintField S V (layerData S U))) ≤ 1 →
    principalConstraintField S V (layerData S U) = constraintField S .mean V (layerData S U) ∧
    (∀ c, principalConstraintField S V (layerData S U) c ∈ G.lie) ∧
    RetainedNearbyCriticalConclusion hG S U V
      (Cpf * α + nearbyCriticalLayerNorm S (principalConstraintField S V (layerData S U))) B₅ CJ
      (fun b => retainedCriticalSolution d (fun c => b c.val))
      (fun b => retainedCriticalSolutionOne d (fun c => b c.val))

namespace CriticalChartNumbers

variable (K : CriticalChartNumbers)

/-- **The chart at `U`** (Core, `thm:critical`, `lem:nearby-critical`): a chart `d` of
`thm:critical` of the sequence `T` at `(U, J(U))` with the constant `C_pf α` of the base, with the
facts of `thm:critical` at `d` (`RetainedUnit.ChartFacts`) and the conclusion of
`lem:nearby-critical` for all nearby data (`NearbyClause`). -/
def ChartAt (hG : G.LieInput) (T : SeqDom) (U : Config N (SequenceAverages.N0 T)) (α : ℝ) :
    Prop :=
  ∃ d : RetainedCriticalSolutionData (S := T) hG U (K.Cpf * α) K.a₄ K.B_H K.C₆,
    ChartFacts d K.a₅ K.B₅ ∧ NearbyClause hG T d α K.Cpf K.a₅ K.B₅ K.c₄ K.cb K.CJ

/-- **The uniform chart** (Core, `thm:critical`, `lem:nearby-critical`, with numbers depending on
`L` and `G` only): every sequence `T` with the scale factor `L`, the block exponent `m`, the
separations `ρ ≤ RM` and `21L ≤ R`, and `10M < L^{m_𝕋}`, has the chart (`ChartAt`) at every
critical configuration of `𝔘(α)`, `0 ≤ α ≤ a`. -/
def IsUniform (hG : G.LieInput) (L : ℕ) : Prop :=
  ∀ T : SeqDom, T.L = L → T.mM = K.m → K.ρ ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) → 21 * T.L ≤ T.R →
    10 * T.L ^ T.mM < T.L ^ T.mT →
    ∀ (U : Config N (SequenceAverages.N0 T)) (α : ℝ), 0 ≤ α → α ≤ K.a →
      RegularField T hG U α → CriticalField T hG U → K.ChartAt hG T U α

/-- **The uniform chart exists** (Core, `thm:critical`, `lem:nearby-critical`): for a compact
connected group, every `L` and every lower bound `w₀` on the block exponent there are numbers,
depending on `L`, `G` and `w₀` only, with `IsUniform` and `w₀ ≤ m`.

The proof was temporarily removed in the upstream merge of 28 Dec 2026: upstream's facts of a chart
(`RetainedUnit.ChartFacts`) are now those of the supported charts, which its common charts
(`retained_nearby_common_charts_at_least_F`) do not give.  To be derived from upstream's
`RetainedVariational.retained_critical_supported_uniform_with_chart_facts` (as in
`RetainedUnit.action_fluctuation`, `prop:action-fluctuation`). -/
theorem exists_isUniform [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hG : G.LieInput)
    (L w₀ : ℕ) : ∃ K : CriticalChartNumbers, w₀ ≤ K.m ∧ K.IsUniform hG L := by
  sorry

/-! ### The old sequence of a step -/

/-- **The block size of the steps** for the uniform chart: `M_c = max(L^{m+3}, ⌈ρ⌉)`.  A step with
the block size `M ≥ M_c` has `m + 3 ≤ m_M`, so that its old sequence regarded with the block size
`L^m` has the separations of `IsUniform` and `10 L^m < L^{m_𝕋}`. -/
def stepBlockSize (L : ℕ) : ℕ := max (L ^ (K.m + 3)) ⌈K.ρ⌉₊

/-- The block size of the steps is at least the scale factor: `L ≤ M_c`. -/
theorem le_stepBlockSize (L : ℕ) : L ≤ K.stepBlockSize L :=
  (Nat.le_self_pow (by omega) L).trans (le_max_left _ _)

variable {K} {hG : G.LieInput} {L : ℕ}

/-- **The chart of the old sequence of a step** (Core, the proof of `prop:action-fluctuation`, "The
minimiser" and "The functional", the remark after `def:step-setting`): at a uniform chart
(`IsUniform`), for every sequence `S` of upstream's step of the order `n` with the scale factor `L`
and the block size `M ≥ M_c` (`stepBlockSize`), every critical configuration `U` of `S` in `𝔘(α)`,
`0 ≤ α ≤ a`, has the chart of the old sequence regarded with the block size `L^m` (`reblockOf`,
`oldSeq`): `U` is critical (`critical_oldSeq`) and regular (`regularField_oldSeq`) there. -/
theorem IsUniform.exists_chartAt_oldSeq (hK : K.IsUniform hG L) {S : SeqDom} {n : ℕ}
    (hSL : S.L = L) (hstep : IsStepSequence S n (K.stepBlockSize L))
    {U : Config N (SequenceAverages.N0 S)} {α : ℝ} (hα0 : 0 ≤ α) (hαa : α ≤ K.a)
    (hU : RegularField S hG U α) (hC : CriticalField S hG U) :
    ∃ hm : K.m ≤ S.mM, K.ChartAt hG (oldSeq (reblockOf S K.m hm) n) U α := by
  have hL1 : 1 < S.L := by have := S.three_le_L; omega
  have hMpow : S.L ^ (K.m + 3) ≤ S.L ^ S.mM :=
    (congrArg (· ^ (K.m + 3)) hSL).trans_le ((le_max_left _ _).trans hstep.block)
  have hm3 : K.m + 3 ≤ S.mM := (Nat.pow_le_pow_iff_right hL1).1 hMpow
  have hm : K.m ≤ S.mM := by omega
  refine ⟨hm, ?_⟩
  have hRR := retainedBaseReblock_R_mul_pow_mM S hm (retained_base_cells hm)
  have hRM4 : 4 * S.L ≤ S.R * S.L ^ S.mM := hstep.four_mul_L_le (hSL ▸ K.le_stepBlockSize L)
  have h21 : 21 * S.L ≤ S.R * S.L ^ (S.mM - K.m) := by
    have h1 : S.L ≤ S.L ^ (S.mM - K.m) := Nat.le_self_pow (by omega) _
    nlinarith [hstep.sep]
  have hρ : K.ρ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h1 : ⌈K.ρ⌉₊ ≤ S.R * S.L ^ S.mM :=
      ((le_max_right _ _).trans hstep.block).trans (Nat.le_mul_of_pos_left _ S.one_le_R)
    exact (Nat.le_ceil K.ρ).trans (by exact_mod_cast h1)
  exact hK (oldSeq (reblockOf S K.m hm) n) hSL rfl (hρ.trans_eq (congrArg Nat.cast hRR.symm)) h21
    (S.ten_mul_pow_lt_pow_mT hMpow) U α hα0 hαa (regularField_oldSeq hG _ n hU)
    (critical_oldSeq hG _ hstep.lt_k (hstep.empty (n + 2) (by omega)) (by omega) hC)

/-! ### The chart at a minimal configuration of a step -/

variable [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
  {a₀v a₁v B₃ ε₁ : ℝ} {n : ℕ} {V : Data G S}

/-- **The chart at a minimal configuration of a step** (Core, the proof of
`prop:action-fluctuation`, "The minimiser": `lem:nearby-critical` at the old sequence, with
`U₀ = U_{n+1}` and `α₀ = B₃ε₁`): at a uniform chart, in our setting of a step of the order `n` with
the bound `stepBlockSize`, the scale factor `L`, `ε₁ ≤ a^v_1` and `max(B₃, 0) ε₁ ≤ a`, every
minimal configuration `U` of the torus for the data `V` has the chart of the old sequence regarded
with the block size `L^m`, with the constant `max(B₃, 0) ε₁` of the base.  The numbers `a^v_0`,
`a^v_1`, `B₃` are arbitrary.

`U` is regular with the constant `B₃ε₁` and critical (`thm:minimiser`(i),
`MinimalOrbit.mem_regularFields_of_isMinimal`, `MinimalOrbit.criticalField_of_isMinimal`), and
the sequence of the step is upstream's (`IsStepSetting.isStepSequence`). -/
theorem IsUniform.exists_chartAt_of_isMinimal (hK : K.IsUniform hG L) (hSL : S.L = L)
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ (K.stepBlockSize L) n V ε₁) (hn : n + 1 ≤ S.k)
    (hε₁ : ε₁ ≤ a₁v) (ha : max B₃ 0 * ε₁ ≤ K.a) {U : GField G S.size}
    (hU : IsMinimal hr D Finset.univ hG a₀v V (SupportField.restrict Finset.univ U)) :
    ∃ hm : K.m ≤ D.toSeqDom.mM, K.ChartAt hG (oldSeq (reblockOf D.toSeqDom K.m hm) n)
      (U.toConfig.cast D.size_eq_N0) (max B₃ 0 * ε₁) := by
  have hα : 0 ≤ max B₃ 0 * ε₁ := hset.max_mul_nonneg
  have hreg := (restrict_univ_mem_regularFields_iff hG hα U).1
    (regularFields_mono (mul_le_mul_of_nonneg_right (le_max_left _ _) hset.nonneg)
      (hset.minimalOrbit.mem_regularFields_of_isMinimal hset.nonneg hε₁ hset.isRegularData hU))
  exact hK.exists_chartAt_oldSeq hSL (hset.isStepSequence hn) hα ha hreg
    (hset.minimalOrbit.criticalField_of_isMinimal hset.nonneg hε₁ hset.isRegularData hU)

/-- **The chart at the background of a step** (Core, the proof of `prop:action-fluctuation`: the
functions of `sec:critical-point` are those of the old sequence at the pair
`(U_{n+1}, J(U_{n+1}))`): `exists_chartAt_of_isMinimal` at the background `U_{n+1}` of a transport
rule, which is minimal (`IsStepSetting.isMinimal_stepBackgroundField`). -/
theorem IsUniform.exists_chartAt_stepBackground (hK : K.IsUniform hG L) (hSL : S.L = L)
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ (K.stepBlockSize L) n V ε₁) (hn : n + 1 ≤ S.k)
    (hε₁ : ε₁ ≤ a₁v) (ha : max B₃ 0 * ε₁ ≤ K.a) (𝔱 : TransportRule G S) :
    ∃ hm : K.m ≤ D.toSeqDom.mM, K.ChartAt hG (oldSeq (reblockOf D.toSeqDom K.m hm) n)
      ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast D.size_eq_N0) (max B₃ 0 * ε₁) :=
  hK.exists_chartAt_of_isMinimal hSL hset hn hε₁ ha
    (hset.isMinimal_stepBackgroundField (hSL ▸ K.le_stepBlockSize L) hε₁ 𝔱)

end CriticalChartNumbers

end CoreLean.WilsonLoop
