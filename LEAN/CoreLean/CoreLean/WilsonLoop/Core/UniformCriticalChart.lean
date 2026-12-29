module

public import CoreLean.WilsonLoop.Core.NearbyClause
public import CoreLean.RetainedCriticalTorusConclusion
public import CoreLean.RetainedCriticalSupportedUniform
public import CoreLean.RetainedMinimalOrbitCover
public import CoreLean.RetainedNearbyCritical
public import CoreLean.RetainedNearbyCriticalDataChart
public import CoreLean.RetainedNearbyCriticalCommonGrid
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
`lem:nearby-critical` for all nearby data (`RetainedUnit.NearbyClause`).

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
  the exponent of upstream's charts (`retained_critical_supported_uniform_with_chart_facts`), not
  the exponent `m₁` of `thm:minimiser` with which the Core regards the old sequence.  This suffices:
  the chart is a statement about the critical configurations near `U`, which do not depend on the
  block size, and the uniqueness in `thm:critical`(ii) identifies the two charts on the real data.
  The bound `M_c = max(L^{m+3}, ⌈ρ⌉)` gives `m ≤ m_M` (recorded in the conclusion), the separations
  of the reblocked sequence, and `10 L^m < L^{m_𝕋}` (`SeqDom.ten_mul_pow_lt_pow_mT`).
* **`CriticalBall`.**  `exists_criticalBall` (`Core/CriticalBall.lean`) builds its chart from the
  starting chart of upstream and is not derived from `IsUniform` here; the equality `d.B = B_H`,
  which it needs, is recorded in the facts of the chart (`ChartFacts.lift`).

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

namespace CriticalChartNumbers

variable (K : CriticalChartNumbers)

/-- **The chart at `U`** (Core, `thm:critical`, `lem:nearby-critical`): a chart `d` of
`thm:critical` of the sequence `T` at `(U, J(U))` with the constant `C_pf α` of the base, with the
facts of `thm:critical` at `d` (`RetainedUnit.ChartFacts`) and the conclusion of
`lem:nearby-critical` for all nearby data (`RetainedUnit.NearbyClause`). -/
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

The proof: the charts of `thm:critical` on the Dirichlet domains, at the domain `𝕋`, with their
facts (`retained_critical_supported_uniform_with_chart_facts`); the conclusion on the torus at the
same chart (`retained_critical_conclusion_of_supported`); and `lem:nearby-critical` for a chart with
this conclusion (`retained_nearby_critical_of_critical_solution_data`). -/
theorem exists_isUniform [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hG : G.LieInput)
    (L w₀ : ℕ) : ∃ K : CriticalChartNumbers, w₀ ≤ K.m ∧ K.IsUniform hG L := by
  by_cases hT : ∃ T : SeqDom, T.L = L
  swap
  · refine ⟨
      { m := w₀, ρ := 0, a := 1, Cpf := 1, a₄ := 1, B_H := 1, C₆ := 1, a₅ := 1, B₅ := 0,
        c₄ := 1, cb := 1, CJ := 0, a_pos := one_pos, one_le_Cpf := le_rfl, a₄_pos := one_pos,
        B_H_pos := one_pos, one_le_C₆ := le_rfl, a₅_pos := one_pos, B₅_nonneg := le_rfl,
        c₄_pos := one_pos, cb_pos := one_pos, CJ_nonneg := le_rfl },
      le_rfl, fun T hTL ↦ (hT ⟨T, hTL⟩).elim⟩
  obtain ⟨T, rfl⟩ := hT
  have hGc := G.isClosed_mats
  have hconn := G.isConnected_carrier
  obtain ⟨-, m, R₁, ρ, -, -, -, -, -, -, -, -, hw, hm2, -, -, -, -, -, -, -, -, -, -, -, -,
    ⟨ρ', c, Cpf, a₄, B_H, C₆, a₅, B₅, hc, hCpf, ha₄, hBH, hC₆, ha₅, hB₅, hChart⟩, -⟩ :=
    retained_critical_supported_uniform_with_chart_facts T hG hGc hconn w₀
  obtain ⟨cMove, cb, CJ, hcMove, hcb, hCJ, hAssemble⟩ :=
    retained_nearby_critical_of_critical_solution_data G hGc hG hconn T.L T.three_le_L
  have hh : 1 ≤ hS T := by unfold hS; have := T.three_le_L; omega
  obtain ⟨cRef, rData, hcRef, hrData, hData⟩ := retained_nearby_critical_data_chart hG hGc (hS T) hh
  have ha₅' : 0 < min a₅ rData := lt_min ha₅ hrData
  have hc₄ : 0 < min cMove cRef := lt_min hcMove hcRef
  -- the bound `a` on the constant of the base
  have small : ∀ᶠ a : ℝ in 𝓝[>] 0,
      (((T.L ^ m : ℕ) : ℝ) + 1) * Cpf * a < min a₅ rData ∧
      (T.L : ℝ) ^ 2 * a < min cMove cRef ∧ a < c := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    simp only [eventually_and]
    repeat' apply And.intro
    all_goals
      apply ContinuousAt.eventually_lt (by fun_prop) continuousAt_const
      simp [ha₅', hc₄, hc]
  obtain ⟨a, ha, h5, h4, hac⟩ := (eventually_mem_nhdsWithin.and small).exists
  refine ⟨
    { m, ρ := max ρ' (4 * T.L), a, Cpf, a₄, B_H, C₆, a₅ := min a₅ rData, B₅, c₄ := min cMove cRef,
      cb, CJ, a_pos := ha, one_le_Cpf := hCpf, a₄_pos := ha₄, B_H_pos := hBH, one_le_C₆ := hC₆,
      a₅_pos := ha₅', B₅_nonneg := hB₅, c₄_pos := hc₄, cb_pos := hcb, CJ_nonneg := hCJ },
    hw, ?_⟩
  intro T' hTL hm hρ h21 hT10 U α hα0 hαa hU hC
  dsimp only at hm hρ hαa ⊢
  have hTL' : (T'.L : ℝ) = T.L := by exact_mod_cast hTL
  have hle : ∀ {c : ℝ}, 0 ≤ c → c * α ≤ c * a := fun hc ↦ mul_le_mul_of_nonneg_left hαa hc
  have h5' : (((T'.L ^ m : ℕ) : ℝ) + 1) * Cpf * α ≤ min a₅ rData := by
    rw [hTL]; exact (hle (by positivity)).trans h5.le
  have h4' : (T'.L : ℝ) ^ 2 * α ≤ min cMove cRef := by
    rw [hTL']; exact (hle (by positivity)).trans h4.le
  have hRM4 : 4 * T'.L ≤ T'.R * T'.L ^ T'.mM := by
    have h : 4 * (T.L : ℝ) ≤ _ := (le_max_right _ _).trans hρ
    rw [← hTL'] at h
    exact_mod_cast h
  have hRM2 : 2 * T'.L ≤ T'.R * T'.L ^ T'.mM := by omega
  have h16 : (16 : ℝ) ≤ ellT T'.L T'.mT := by
    have h1 : 1 ≤ T'.L ^ T'.mM := Nat.one_le_pow _ _ T'.Lpos
    have h2 : (8 : ℝ) ≤ (T'.L : ℝ) ^ T'.mT := by exact_mod_cast (by omega : 8 ≤ T'.L ^ T'.mT)
    unfold ellT
    linarith only [h2]
  -- the chart on the domain `𝕋`
  have hsM : 0 < sM T' 0 := mul_pos (by exact_mod_cast pow_pos T'.Lpos T'.mM)
      (Lattices.sp_pos T'.Lpos 0)
  have h := hChart T' hTL hm ((le_max_left _ _).trans hρ) h16 (hm ▸ hT10) Set.univ (.inl rfl)
    (fun _ _ _ _ ↦ Set.mem_univ _)
    ⟨_, subset_rfl, (Set.eq_univ_iff_forall.2 fun x ↦
      let ⟨z, hz, hxz⟩ := cells_cover hsM x
      Set.mem_iUnion₂.2 ⟨z, hz, hxz⟩).symm⟩
    Set.univ (fun _ _ _ _ _ _ _ _ ↦ Set.mem_univ _) U α hα0 (hαa.trans hac.le)
    (fun i x _ ↦ hU.1 i x) (retained_base_bounds_of_regular hG T' U hα0 hU)
  dsimp only at h
  rw [retainedBase_univ_extension] at h
  obtain ⟨⟨d, hf⟩, -⟩ := h (by
    refine le_trans (le_of_eq ?_) (h5'.trans (min_le_left _ _))
    rw [hTL]; push_cast; ring)
  have ha₅le : min a₅ rData ≤ a₅ := min_le_left _ _
  have hconf : RetainedPlaquetteCriticalSupportedConclusion hG Set.univ U d.D d.F₀ d.F₁ (Cpf * α)
      (min a₅ rData) B₅ :=
    ⟨fun b hb h5 ↦ hf.conf.1 b hb (h5.trans ha₅le),
      fun A h1 h2 h3 h5 ↦ hf.conf.2.1 A h1 h2 h3 (h5.trans ha₅le), hf.conf.2.2⟩
  refine ⟨d, ⟨{ hf with conf := hconf }, hC, .inl rfl, hRM2⟩, ?_⟩
  -- the nearby data
  have hMove := hAssemble T' hTL m 0 0 ((20 * (T'.L : ℝ) + 3 * (0 : ℕ)) * ((T'.L ^ m : ℕ) : ℝ) *
    (T'.L : ℝ) ^ 3 * α) Cpf a₄ B_H C₆ (min a₅ rData) B₅ hCpf hB₅ U α d
    (retained_critical_conclusion_of_supported hG U (fun i x ↦ AverageHolo.carrier_le_complexified G
        hGc hconn (hU.1 i x)) hRM2 d
      hconf)
  have hαRef : α ≤ cRef :=
    (le_mul_of_one_le_left hα0 (one_le_pow₀ (by exact_mod_cast T'.Lpos))).trans
      (h4'.trans (min_le_right _ _))
  intro V hV hDefined hb hSm hCB hBudget
  obtain ⟨hbEq, hExp, hbReal⟩ :=
    hData T' (by simp only [hS, hTL]) (nearby_level_size T' (hm ▸ hm2) hT10) hRM2 U α hα0 hαRef hU
      V hV hDefined (hb.trans (min_le_right _ _))
  refine ⟨hbEq, fun c ↦ hbEq ▸ hbReal c, ?_⟩
  rw [hbEq] at hb hSm hCB hBudget ⊢
  have hsep : max (0 : ℝ) (4 * (T'.L : ℝ)) ≤ ((T'.R * T'.L ^ m : ℕ) : ℝ) :=
    max_le (Nat.cast_nonneg _) (by rw [← hm]; exact_mod_cast hRM4)
  exact hMove V hm hsep hα0 hU le_rfl h5' (h4'.trans (min_le_left _ _)) hV hExp hbReal hb
    (hSm.trans_le (min_le_left _ _)) hCB hBudget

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
