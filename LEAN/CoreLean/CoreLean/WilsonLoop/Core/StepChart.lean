module

public import CoreLean.RAF34
public import CoreLean.SeqDomExponents
public import CoreLean.WilsonLoop.Core.MinimalBackgroundBase
public import CoreLean.WilsonLoop.Core.StepDataBridge
public import CoreLean.WilsonLoop.GaugeGroup.Connected

/-!
# The chart of the old sequence at the background of a step

In the proof of `prop:action-fluctuation` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) the
functions of `sec:critical-point` are those of the old sequence `𝕋 ⊃ Ω_1 ⊃ ⋯ ⊃ Ω_n`, regarded with
the block size `M₁` of `thm:minimiser`, at the pair `(U_{n+1}, J(U_{n+1}))`: `U_{n+1}` is critical
for the old sequence and lies in `𝔘(B₃ε₁)` (the remark after `def:step-setting`), and
`thm:critical` with `lem:nearby-critical` give there the chart `𝓗`, `𝓗₁`, `H₁`, `𝒜₁` of the
proof.  This file builds that chart once, at every regular critical configuration of the torus
with a small constant, with numbers which depend on `L` and `G` only.

The chart is upstream's: a `RetainedCriticalSolutionData` `d` of the old sequence regarded with
the block size `L^m` (`RetainedUnit.reblockOf`, `RetainedUnit.oldSeq`), with the facts of
`thm:critical` at `d` (`RetainedUnit.ChartFacts`: the conclusions of the theorem, the operators
of the functional, the symmetry of `Δ^{(2)}`, the criticality of the base) and the conclusion of
`lem:nearby-critical` for all nearby data (`RetainedUnit.NearbyClause`).

## Main definitions

* `CoreLean.WilsonLoop.HasStepCharts`: at every sequence of a step with the block size
  `M ≥ M_c` and every critical configuration of `𝔘(α)` with `α ≤ a`, the chart of the old
  sequence regarded with the block size `L^m`, at the given numbers.

## Main statements

* `CoreLean.WilsonLoop.exists_hasStepCharts`: the numbers exist, and depend on `L` and `G` only
  (Core, `thm:critical`, `lem:nearby-critical`, applied as in the proof of
  `prop:action-fluctuation`).
* `CoreLean.WilsonLoop.HasStepCharts.exists_of_isMinimal`: the chart at a minimal configuration
  of the torus in our setting of a step (`DomainSeq.IsStepSetting`), for instance the background
  `U_{n+1}`, with the constant `max(B₃, 0) ε₁`, for all numbers `a^v_0`, `a^v_1`, `B₃`.

## Implementation notes

* **The order of the choices.**  Upstream's `RetainedUnit.action_fluctuation` chooses the numbers
  of `thm:minimiser` together with the chart.  Here the numbers of the chart come first, and the
  smallness of the base enters only through `α ≤ a`; the numbers `a^v_0`, `a^v_1`, `B₃` of a step
  are arbitrary, and the condition is `max(B₃, 0) ε₁ ≤ a`.  The users of the chart (the expansion
  of the action in the fluctuation, `DomainSeq.exists_action_expMul_moveField_expansion`) choose
  their radii after it, with the positive numbers which the statement records.
* **The block size.**  The chart lives on the old sequence regarded with the block size `L^m`,
  as in the Core.  The bound `M_c` gives `L^{m+3} ≤ M`, which gives `m ≤ m_M`
  (recorded in the conclusion), the separation of the reblocked sequence, and `10 L^m < L^{m_𝕋}`
  (`SeqDom.ten_mul_pow_lt_pow_mT`).

## References

* Core, `prop:action-fluctuation` and its proof ("The minimiser", "The functional"), the remark
  after `def:step-setting`, `thm:critical`, `lem:nearby-critical`, `thm:minimiser`(i).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology
open Filter

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational
  MultiscaleAverages WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The charts of the old sequences of the steps** (Core, the proof of `prop:action-fluctuation`,
"The minimiser" and "The functional"; `thm:critical`, `lem:nearby-critical`): for every sequence
`S` of a step of the order `n` (`RetainedUnit.IsStepSequence`) with the scale factor `L` and the
block size `M ≥ M_c`, and every critical configuration `U` of `S` in `𝔘(α)`, `0 ≤ α ≤ a`, the old
sequence regarded with the block size `L^m` has a chart `d` of `thm:critical` at
`(U, J(U))` with the constant `C_pf α` of the base, with the facts of `thm:critical` at `d`
(`RetainedUnit.ChartFacts`) and the conclusion of `lem:nearby-critical` for all nearby data
(`RetainedUnit.NearbyClause`). -/
def HasStepCharts (hG : G.LieInput) (L Mc m : ℕ) (a Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ : ℝ) :
    Prop :=
  ∀ (S : SeqDom) (n : ℕ), S.L = L → IsStepSequence S n Mc →
  ∀ (U : Config N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → α ≤ a → RegularField S hG U α →
    CriticalField S hG U →
    ∃ (hm : m ≤ S.mM) (d : RetainedCriticalSolutionData (S := oldSeq (reblockOf S m hm) n) hG U
        (Cpf * α) a₄ B_H C₆),
      ChartFacts d a₅ B₅ ∧ NearbyClause hG (oldSeq (reblockOf S m hm) n) d α Cpf a₅ B₅ c₄ cb CJ

/-- **The charts of the old sequences of the steps exist** (Core, `thm:critical`,
`lem:nearby-critical`, applied in the proof of `prop:action-fluctuation`): for a closed connected
group and every `L` there are a block size `M_c ≥ L`, an exponent `m`, a bound `a > 0` on the
constant of the base and the numbers `C_pf ≥ 1`, `a₄ > 0`, `B_H > 0`, `C₆ ≥ 1`, `a₅ > 0`,
`B₅ ≥ 0`, `c₄ > 0`, `c_b > 0`, `C_J ≥ 0` of `thm:critical` and `lem:nearby-critical`, depending on
`L` and `G` only, with `HasStepCharts`.

The proof: upstream's common charts at the block exponent `m` (`thm:critical` and
`lem:nearby-critical` with uniform numbers, `retained_nearby_common_charts_at_least_F`) at the old
sequence regarded with the block size `L^m`, to which a critical field of the new sequence is
critical (`critical_oldSeq`, the remark after `def:step-setting`) and in which it is regular
(`regularField_oldSeq`), with the symmetry of `Δ^{(2)}` (`delta2_symm_side`).  The block size
`M_c = max(L^{m+3}, ⌈ρ⌉)` gives the separation `ρ ≤ RM` of the common charts and the
separation `21L ≤ R L^{m_M - m}` of the reblocked sequence from `R ≥ 27`. -/
theorem exists_hasStepCharts (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (L : ℕ) :
    ∃ (Mc m : ℕ) (a Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ : ℝ), L ≤ Mc ∧ 0 < a ∧ 1 ≤ Cpf ∧ 0 < a₄ ∧
      0 < B_H ∧ 1 ≤ C₆ ∧ 0 < a₅ ∧ 0 ≤ B₅ ∧ 0 < c₄ ∧ 0 < cb ∧ 0 ≤ CJ ∧
      HasStepCharts hG L Mc m a Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ := by
  by_cases hT : ∃ T : SeqDom, T.L = L
  swap
  · exact ⟨L, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, le_rfl, one_pos, le_rfl, one_pos, one_pos, le_rfl,
      one_pos, le_rfl, one_pos, one_pos, le_rfl, fun S _ hSL ↦ (hT ⟨S, hSL⟩).elim⟩
  obtain ⟨T, rfl⟩ := hT
  obtain ⟨a₃, m_ch, ha₃, hside⟩ := delta2_symm_side hG hGc hconn T.L T.three_le_L
  obtain ⟨m, R₁, ρs, cBox, Cpf, a₄, B_H, C₆, a₅, B₅, c₄, cb, CJ, -, -, hm₁, -, -, -, hcBox, hCpf,
    ha₄, hBH, hC₆, ha₅, hB₅, hc₄, hcb, hCJ, -, -, -, -, hNear⟩ :=
    retained_nearby_common_charts_at_least_F T hG (max m_ch 1) hGc hconn
  -- the bound `a` on the constant of the base
  have small : ∀ᶠ a : ℝ in 𝓝[>] 0,
      (20 * (T.L : ℝ) + 3 * R₁) * (T.L : ℝ) ^ m * (T.L : ℝ) ^ 3 * a < cBox ∧
      (((T.L ^ m : ℕ) : ℝ) + 1) * Cpf * a < a₅ ∧ (T.L : ℝ) ^ 2 * a < c₄ ∧
      (T.L : ℝ) ^ m * (Cpf * a) < a₃ := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    simp only [eventually_and]
    repeat' apply And.intro
    all_goals
      apply ContinuousAt.eventually_lt (by fun_prop) continuousAt_const
      simp [hcBox, ha₅, hc₄, ha₃]
  obtain ⟨a, ha, hbox, h5, h4, h3⟩ := (eventually_mem_nhdsWithin.and small).exists
  change 0 < a at ha
  have hLM : T.L ≤ max (T.L ^ (m + 3)) ⌈ρs⌉₊ :=
    (Nat.le_self_pow (by omega) T.L).trans (le_max_left _ _)
  refine ⟨max (T.L ^ (m + 3)) ⌈ρs⌉₊, m, a, Cpf, a₄, B_H, C₆, a₅, B₅, c₄, cb, CJ, hLM, ha, hCpf,
    ha₄, hBH, hC₆, ha₅, hB₅, hc₄, hcb, hCJ, ?_⟩
  intro S n hSL hstep U α hα0 hαa hU hC
  have hL1 : 1 < S.L := by have := S.three_le_L; omega
  have hMpow : S.L ^ (m + 3) ≤ S.L ^ S.mM :=
    (congrArg (· ^ (m + 3)) hSL).trans_le ((le_max_left _ _).trans hstep.block)
  have hm3 : m + 3 ≤ S.mM := (Nat.pow_le_pow_iff_right hL1).1 hMpow
  have hm : m ≤ S.mM := by omega
  refine ⟨hm, ?_⟩
  -- the old sequence regarded with the block size `L^m`
  set S₁ := reblockOf S m hm with hS₁
  set T' := oldSeq S₁ n with hT'
  have hRR : S₁.R * S₁.L ^ S₁.mM = S.R * S.L ^ S.mM := by
    change S.R * S.L ^ (S.mM - m) * S.L ^ m = S.R * S.L ^ S.mM
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hm]
  have hRM4 : 4 * S.L ≤ S.R * S.L ^ S.mM := hstep.four_mul_L_le (hSL ▸ hLM)
  have hρ : max ρs (4 * (T'.L : ℝ)) ≤ ((T'.R * T'.L ^ m : ℕ) : ℝ) := by
    have e : T'.R * T'.L ^ m = S.R * S.L ^ S.mM := hRR
    rw [e]
    refine max_le ?_ (by exact_mod_cast hRM4)
    have h1 : ⌈ρs⌉₊ ≤ S.R * S.L ^ S.mM :=
      ((le_max_right _ _).trans hstep.block).trans (Nat.le_mul_of_pos_left _ S.one_le_R)
    exact (Nat.le_ceil ρs).trans (by exact_mod_cast h1)
  have hT10 : 10 * T'.L ^ T'.mM < T'.L ^ T'.mT := S.ten_mul_pow_lt_pow_mT hMpow
  have hTL : (T'.L : ℝ) = T.L := by exact_mod_cast hSL
  have hbox' : (20 * (T'.L : ℝ) + 3 * R₁) * (T'.L : ℝ) ^ m * (T'.L : ℝ) ^ 3 * α ≤ cBox := by
    rw [hTL]; exact (mul_le_mul_of_nonneg_left hαa (by positivity)).trans hbox.le
  have h5' : (((T'.L ^ m : ℕ) : ℝ) + 1) * Cpf * α ≤ a₅ := by
    have e : (((T'.L ^ m : ℕ) : ℝ)) = ((T.L ^ m : ℕ) : ℝ) := by push_cast; rw [hTL]
    rw [e]
    exact (mul_le_mul_of_nonneg_left hαa (by positivity)).trans h5.le
  have h4' : (T'.L : ℝ) ^ 2 * α ≤ c₄ := by
    rw [hTL]; exact (mul_le_mul_of_nonneg_left hαa (by positivity)).trans h4.le
  obtain ⟨hRW, hPair⟩ := hNear T' hSL rfl hρ hT10 U α hα0 (regularField_oldSeq hG S₁ n hU) hbox'
    h5' h4'
  -- the base is critical for the old sequence
  have hRM2 : 2 * S₁.L ≤ S₁.R * S₁.L ^ S₁.mM := by
    rw [hRR]; change 2 * S.L ≤ _; omega
  have hCritT : CriticalField T' hG U :=
    critical_oldSeq hG S₁ hstep.lt_k (hstep.empty (n + 2) (by omega)) hRM2 hC
  -- the symmetry of `Δ^{(2)}`
  have h21T : 21 * T'.L ≤ T'.R := by
    change 21 * S.L ≤ S.R * S.L ^ (S.mM - m)
    have h1 : S.L ≤ S.L ^ (S.mM - m) := Nat.le_self_pow (by omega) _
    nlinarith [hstep.sep]
  have hnl : ∀ l, 4 * hS T' + 4 ≤ nn (hS T') T'.mT T'.k l := by
    intro l
    change 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l
    unfold nn
    rw [← SequenceAverages.L_eq]
    have hmT : 2 ≤ S.mT := by have := S.mM_le; omega
    have h2 : S.L ^ 2 ≤ S.L ^ (S.mT + (S.k - l)) := Nat.pow_le_pow_right (by omega) (by omega)
    have hLe := SequenceAverages.L_eq S
    have hL3S := S.three_le_L
    nlinarith only [h2, hLe, hL3S]
  have hRW' : T'.toDomSeq.RegWide G T'.mM U (Cpf * α) Set.univ := fun j hj c s hc hZ ↦ by
    obtain ⟨u, A, h1, h2, h3, -⟩ := hRW j hj c s hc hZ
    exact ⟨u, A, h1, h2, h3, fun h' ↦ by cases h'⟩
  have hDT : ∀ (hM' : 12 ≤ T'.L ^ T'.mM) (hR' : 12 * T'.L ≤ T'.R),
      WalkBridge.GridDirichlet T' hM' hR' (Set.univ : Set (Tor (ellT T'.L T'.mT))) :=
    fun hM' hR' ↦ gridDirichlet_reblock (oldSeq S n) m hm (retained_base_cells (S := oldSeq S n) hm)
      (Or.inl rfl) hM' hR'
  have hsm : (T'.L : ℝ) ^ T'.mM * (Cpf * α) ≤ a₃ := by
    change (T'.L : ℝ) ^ m * (Cpf * α) ≤ a₃
    rw [hTL]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hαa (by positivity))
      (by positivity)).trans h3.le
  have hΔ₂ := hside T' hSL hT10 (le_of_max_le_left hm₁) h21T hnl Set.univ (Or.inl rfl) hDT U
    (Cpf * α) (by positivity) hU.1 hRW' hsm
  obtain ⟨d, hconf, -, -, hFunc, hPot, hInv, hCur, hFine, hLay, -, hSol, hFl, hQc, hFA, hV⟩ := hPair
  exact ⟨d, ⟨hconf, hCritT, hFunc, hPot, hInv, hCur, hFine, hLay, hSol, hFl, hQc, hFA, hΔ₂⟩, hV⟩

/-! ### The chart at a minimal configuration of a step -/

namespace HasStepCharts

variable [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {hG : G.LieInput}
  {a₀v a₁v B₃ ε₁ : ℝ} {Mc n : ℕ} {V : Data G S} {L m : ℕ}
  {a Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ : ℝ}

/-- **The chart at a minimal configuration of a step** (Core, the proof of
`prop:action-fluctuation`, "The minimiser": `lem:nearby-critical` at the old sequence regarded with
the block size `M₁`, with `U₀ = U_{n+1}` and `α₀ = B₃ε₁`): at the numbers of `HasStepCharts`, in
our setting of a step of the order `n` with the bound `M_c`, the scale factor `L`, `ε₁ ≤ a^v_1` and
`max(B₃, 0) ε₁ ≤ a`, every minimal configuration `U` of the torus for the data `V` has the chart of
the old sequence regarded with the block size `L^m`, with the constant `max(B₃, 0) ε₁` of the
base.  The numbers `a^v_0`, `a^v_1`, `B₃` are arbitrary.

`U` is regular with the constant `B₃ε₁` and critical (`thm:minimiser`(i),
`MinimalOrbit.mem_regularFields_of_isMinimal`, `MinimalOrbit.criticalField_of_isMinimal`), and
the sequence of the step is upstream's (`IsStepSetting.isStepSequence`). -/
theorem exists_of_isMinimal (hch : HasStepCharts hG L Mc m a Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ)
    (hSL : S.L = L) (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hn : n + 1 ≤ S.k)
    (hε₁ : ε₁ ≤ a₁v) (ha : max B₃ 0 * ε₁ ≤ a) {U : GField G S.size}
    (hU : IsMinimal hr D Finset.univ hG a₀v V (SupportField.restrict Finset.univ U)) :
    ∃ (hm : m ≤ e) (d : RetainedCriticalSolutionData (S := oldSeq (reblockOf D.toSeqDom m hm) n)
        hG (U.toConfig.cast D.size_eq_N0) (Cpf * (max B₃ 0 * ε₁)) a₄ B_H C₆),
      ChartFacts d a₅ B₅ ∧ NearbyClause hG (oldSeq (reblockOf D.toSeqDom m hm) n) d
        (max B₃ 0 * ε₁) Cpf a₅ B₅ c₄ cb CJ := by
  have hα : 0 ≤ max B₃ 0 * ε₁ := hset.max_mul_nonneg
  have hreg := (restrict_univ_mem_regularFields_iff hG hα U).1
    (regularFields_mono (mul_le_mul_of_nonneg_right (le_max_left _ _) hset.nonneg)
      (hset.minimalOrbit.mem_regularFields_of_isMinimal hset.nonneg hε₁ hset.isRegularData hU))
  exact hch D.toSeqDom n hSL (hset.isStepSequence hn) _ _ hα ha hreg
    (hset.minimalOrbit.criticalField_of_isMinimal hset.nonneg hε₁ hset.isRegularData hU)

/-- **The chart at the background of a step** (Core, the proof of `prop:action-fluctuation`: the
functions of `sec:critical-point` are those of the old sequence at the pair
`(U_{n+1}, J(U_{n+1}))`): `exists_of_isMinimal` at the background `U_{n+1}` of a transport rule,
which is minimal (`IsStepSetting.isMinimal_stepBackgroundField`). -/
theorem exists_stepBackground (hch : HasStepCharts hG L Mc m a Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ)
    (hSL : S.L = L) (hLMc : L ≤ Mc) (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁)
    (hn : n + 1 ≤ S.k) (hε₁ : ε₁ ≤ a₁v) (ha : max B₃ 0 * ε₁ ≤ a) (𝔱 : TransportRule G S) :
    ∃ (hm : m ≤ e) (d : RetainedCriticalSolutionData (S := oldSeq (reblockOf D.toSeqDom m hm) n)
        hG ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast D.size_eq_N0) (Cpf * (max B₃ 0 * ε₁)) a₄
        B_H C₆),
      ChartFacts d a₅ B₅ ∧ NearbyClause hG (oldSeq (reblockOf D.toSeqDom m hm) n) d
        (max B₃ 0 * ε₁) Cpf a₅ B₅ c₄ cb CJ :=
  hch.exists_of_isMinimal hSL hset hn hε₁ ha
    (hset.isMinimal_stepBackgroundField (hSL ▸ hLMc) hε₁ 𝔱)

end HasStepCharts

end CoreLean.WilsonLoop
