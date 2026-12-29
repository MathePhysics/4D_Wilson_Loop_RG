module

public import CoreLean.RemEmb
public import CoreLean.RemQH
public import CoreLean.ReblockOps
public import CoreLean.WilsonLoop.Core.ActionFluctuationChart
public import CoreLean.WilsonLoop.Core.PairConeAverages
public import CoreLean.WilsonLoop.Core.PairDirichletAverages
public import CoreLean.WilsonLoop.Core.StepDataBridge
public import CoreLean.WilsonLoop.Core.StepUnitFormBridge
public import CoreLean.WilsonLoop.Core.UnitFormCurrentPairing

/-!
# The linear and the quadratic terms of the expansion at a chart are those of the unit lattice

In the proof of `prop:action-fluctuation` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) the
action of the moved configuration is expanded at a chart of `thm:critical` of the old sequence at
the pair `(U_{n+1}, J(U_{n+1}))`, in the constraint field `𝔟 = a_n⁻¹ B'` of the move
(`RetainedUnit.ChartFacts.action_moveC_eq`, `Core/ActionFluctuationChart.lean`):

`A(e^{ia₀𝓗(𝔟)}U) = A(U) + ⟨H₁𝔟, J⟩ + ½ ⟨H₁𝔟, ΓH₁𝔟⟩ + 𝖶(𝔟)`, `Γ = Δ(U) - Δ'_π - Δ^{(2)}_π`.

This file identifies the linear and the quadratic terms with the terms of the form of the unit
lattice (`def:unit-form`): `⟨H₁𝔟, J⟩` is the pairing with the current
(`UnitFormData.currentPairing`), and by `eq:unit-first-term`, with `RD^*H₁ = 0` at the background
(`thm:landau-operators`(iv)), `⟨H₁𝔟, ΓH₁𝔟⟩` is the first term
`⟨B', ((QG₁Q^*)⁻¹ - 𝖺) B'⟩` (`unitFormBlock`).

## Main statements

* `CoreLean.RetainedUnit.ChartFacts.pairLB_firstOp_embB_eq_two_mul_quadPart`: **`eq:unit-first-term`
  at a chart**: `⟨ΛB, ((QG₁Q^*)⁻¹ - 𝖺) ΛB⟩ = ⟨H₁ΛB, ΓH₁ΛB⟩` for a form `B` of `T^{(n)}` vanishing
  off `𝖻(𝒪)` with values in `𝔤^c`, from upstream's `firstForm_eq_gamma`, whose hypotheses are facts
  of the chart; `pairLB_firstOp_embB_eq_two_mul_quadPart_reblock`, the same at a chart of the old
  sequence regarded with the block size `L^m`.
* `CoreLean.RetainedUnit.linPart_constraintRowL_reblock`: the linear term at `ΛB` is the pairing
  of `H₁ embB(B)` with the current.
* `CoreLean.WilsonLoop.DomainSeq.embed_stepData_lieForm`, `unitFormBlock_stepData_lieForm`,
  `currentPairing_stepData_lieForm`: the embedding, the first term and the pairing with the
  current of the data of a step on the moves are upstream's (`embB`, `firstOp`, `dirichletH1`).
* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.stepBackgroundData_pair_agreesWithHolomorphic`: the
  averages of the pair of a step at the background agree with the holomorphic ones on the cones.
* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.linPart_stepChartRows_eq`: **the linear term is the
  pairing with the current of the unit lattice**.
* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.quadPart_stepChartRows_eq`: **the quadratic term is
  half the first term of the form of the unit lattice**, at a chart of the old sequence.

## Implementation notes

* **The block size.**  The chart regards the old sequence with the block size `L^m`
  (`RetainedUnit.reblockOf`), the form of the unit lattice the old sequence itself; the operators
  of the two agree (upstream's `ReblockOps.lean` and `RemWeight.lean`:
  `RetainedUnit.linPart_reblock`, `RetainedUnit.firstOp_reblock`), and the constraint field and
  the embedding of the forms do not read the block size.
* **The two embeddings.**  The Core's `𝔟 = a_n⁻¹ B'` on the bonds of the layers is upstream's
  `constraintRowL` (`stepChartRows`), the form of the unit lattice reads `B'` through our
  `layerEmbed`; on the forms vanishing off `𝖻(𝒪)` both are upstream's `embB`
  (`RetainedUnit.embB_eq_extend_univ`, `RetainedUnit.embB_eq_layerEmbed`).  This settles the
  normalisation: the constraint field of the move `B'` is `a_n⁻¹ B'` on `𝖻(𝒪)`.
* **The averages.**  The form of the unit lattice is built with the Core's averages (the logarithm
  on the ball of radius `r_G`), upstream's operators with the holomorphic ones; they agree at the
  background of a step (`PairConcrete.Data.AgreesWithHolomorphic`).

## References

* Core, `prop:action-fluctuation` and its proof, `def:unit-form`, `eq:unit-form`,
  `eq:unit-first-term`, `thm:landau-operators`(iv).
-/

@[expose] public section

open Filter Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge
  RetainedVariational MultiscaleAverages WalkLocal BlockFormDirichlet PairConcrete
  ConcretePairing

/-! ### The two embeddings on the torus -/

namespace RetainedUnit

variable {N : ℕ} [NeZero N]

/-- **`embB B = ΛB` on the torus** (`def:unit-form`, `prop:action-fluctuation`): for `B` vanishing
off `𝖻(𝒪)`, the embedding `embB B` is the constraint field `ΛB` on the bonds of the layers of the
torus, extended by zero.  Upstream's `embB_eq_extend` states this on a wide Dirichlet domain `Ω`
under the separation `2L ≤ R L^{m_M}`; on the torus every bond of the layers is retained, and the
separation is not needed. -/
theorem embB_eq_extend_univ (S : SeqDom) {n : ℕ} (hn : n ≤ S.k)
    (B : Form1 N (nn (hS S) S.mT S.k n)) (hB : ∀ μ x, (μ, x) ∉ bO S n → B μ x = 0) :
    embB S n B = WalkLocal.retainedLayerExtendL (S := oldSeq S n) Set.univ
      (constraintRowL S n B) := by
  classical
  funext c
  rw [WalkLocal.retainedLayerExtendL_eq]
  have hcL : c ∈ retainedLayerBonds (oldSeq S n) Set.univ := ⟨Set.mem_univ _, Set.mem_univ _⟩
  simp only [extendLayerData, dite_eq_left hcL]
  rw [constraintRowL_apply]
  have hTL : c.scale = n → c.1.2.1 ∈ S.TL n := fun h ↦ by
    have key : c.1.2.1 ∈ S.TL c.1.1 := c.property.2.1
    exact cast (congrArg (fun j ↦ c.1.2.1 ∈ S.TL j) h) key
  unfold embB
  by_cases hex : ∃ b ∈ bO S n,
      ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1
  · rw [dite_eq_left hex]
    obtain ⟨hb, he⟩ := hex.choose_spec
    have hsc : c.scale = n := (congrArg Prod.fst he).symm
    rw [ite_eq_left hsc]
    have h2 : c.1.2.2 = hex.choose.1 := (congrArg (fun p ↦ p.2.2) he).symm
    have h1 : crd S n c.1.2.1 = hex.choose.2 := by
      apply levelPoint_injective S hn
      rw [levelPoint_crd S hn (hTL hsc)]
      exact (congrArg (fun p ↦ p.2.1) he).symm
    change _ = (((c.ac : ℝ) : ℂ))⁻¹ • B c.1.2.2 (crd S n c.1.2.1)
    rw [h1, h2]
  · rw [dite_eq_right hex]
    split_ifs with hsc
    · have hnot : (c.1.2.2, crd S n c.1.2.1) ∉ bO S n := by
        intro hmem
        apply hex
        refine ⟨(c.1.2.2, crd S n c.1.2.1), hmem, ?_⟩
        change ((n, levelPoint S n (crd S n c.1.2.1), c.1.2.2) : ℕ × Tor (ellT S.L S.mT) × Fin 4) =
          c.1
        rw [levelPoint_crd S hn (hTL hsc)]
        ext
        · exact hsc.symm
        · rfl
        · rfl
      change (0 : Matrix (Fin N) (Fin N) ℂ) = (((c.ac : ℝ) : ℂ))⁻¹ • B c.1.2.2 (crd S n c.1.2.1)
      rw [hB _ _ hnot, smul_zero]
    · rfl

end RetainedUnit

/-! ### `eq:unit-first-term` at a chart -/

namespace RetainedUnit.ChartFacts

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {n : ℕ}
  {U : Config N (SequenceAverages.N0 (oldSeq S n))} {α₀ a₄ B_H C₆ a₅ B₅ : ℝ}
  {d : RetainedCriticalSolutionData (S := oldSeq S n) hG U α₀ a₄ B_H C₆}

/-- **`eq:unit-first-term` at a chart** (Core, `def:unit-form`, after the definition: "at
`𝐉 = J(𝐔)` [...] the last term vanishes, since `RD^*H₁ = 0` there"): at a chart `d` of
`thm:critical` of the old sequence at `(U, J(U))` with its facts, for a form `B` of `T^{(n)}`
vanishing off `𝖻(𝒪)` with values in `𝔤^c`,
`⟨ΛB, ((QG₁Q^*)⁻¹ - 𝖺) ΛB⟩ = ⟨H₁ΛB, ΓH₁ΛB⟩`, twice upstream's `quadPart` at the constraint field
`ΛB` (`constraintRowL`).  Upstream's `firstForm_eq_gamma`, whose hypotheses (`G₁` and the inverse
of the layer kernel exist, `RD^*H₁ = 0`, `QH₁ = 1` on `𝔤^c`) are facts of the chart
(`ChartFacts.fine`, `layer`, `cur`, `qlie`, `wideDom`, `size`; `RDs_H1_zero`, `QH1_self`). -/
theorem pairLB_firstOp_embB_eq_two_mul_quadPart (hd : ChartFacts d a₅ B₅) (hn : n ≤ S.k)
    {B : Form1 N (nn (hS S) S.mT S.k n)} (hB : ∀ μ x, (μ, x) ∉ bO S n → B μ x = 0)
    (hBl : ∀ μ x, B μ x ∈ G.lieC) :
    pairLB (oldSeq S n) N (embB S n B)
        (firstOp hG S n Set.univ U (current (aC (oldSeq S n)) hG U) (embB S n B)) =
      2 * quadPart (Ω := Set.univ) hG U (constraintRowL S n B) := by
  have hext := embB_eq_extend_univ S hn B hB
  have hQH : ∀ c, Qseq (oldSeq S n) (fun _ ↦ True) (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) U
      (dirichletH1 hG Set.univ U (current (aC (oldSeq S n)) hG U) (embB S n B)) c =
        embB S n B c := by
    refine QH1_self hG U _ hd.wideDom hd.size hd.layer hd.qlie (embB S n B) (fun c ↦ ?_)
      (fun c hc ↦ (hc ⟨Set.mem_univ _, Set.mem_univ _⟩).elim)
    · unfold embB
      split_ifs
      · exact (G.lieCSubmodule hG).smul_mem _ (hBl _ _)
      · exact (G.lieCSubmodule hG).zero_mem
  refine (firstForm_eq_gamma hG (oldSeq S n) U hd.fine hd.layer (RDs_H1_zero hG rfl hd.cur)
    (embB S n B) hQH).trans ?_
  rw [quadPart, hext, ← mul_assoc, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_mul]
  rfl

/-- **`eq:unit-first-term` at a chart of the old sequence regarded with the block size `L^m`**:
`pairLB_firstOp_embB_eq_two_mul_quadPart` at `reblockOf S m hm`, whose operator
`(QG₁Q^*)⁻¹ - 𝖺` is that of the old sequence (upstream's `RetainedUnit.firstOp_reblock`). -/
theorem pairLB_firstOp_embB_eq_two_mul_quadPart_reblock {m : ℕ} {hm : m ≤ S.mM}
    {d : RetainedCriticalSolutionData (S := oldSeq (reblockOf S m hm) n) hG U α₀ a₄ B_H C₆}
    (hd : ChartFacts d a₅ B₅) (hn : n ≤ S.k)
    {B : Form1 N (nn (hS S) S.mT S.k n)} (hB : ∀ μ x, (μ, x) ∉ bO S n → B μ x = 0)
    (hBl : ∀ μ x, B μ x ∈ G.lieC) :
    pairLB (oldSeq S n) N (embB S n B)
        (firstOp hG S n Set.univ U (current (aC (oldSeq S n)) hG U) (embB S n B)) =
      2 * quadPart (S := oldSeq (reblockOf S m hm) n) (Ω := Set.univ) hG U
        (constraintRowL (reblockOf S m hm) n B) := by
  rw [← firstOp_reblock hG S n m hm]
  exact hd.pairLB_firstOp_embB_eq_two_mul_quadPart (S := reblockOf S m hm) hn hB hBl

end RetainedUnit.ChartFacts

namespace RetainedUnit

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {n : ℕ}

/-- **The linear term at the constraint field of a form** (Core, `prop:action-fluctuation`): for a
form `B` of `T^{(n)}` vanishing off `𝖻(𝒪)`, upstream's `⟨H₁ΛB, J(U)⟩` of the old sequence regarded
with the block size `L^m` is the pairing of `H₁ embB(B)` of the old sequence on the torus with the
current (upstream's `RetainedUnit.linPart_reblock`, `RetainedUnit.embB_eq_extend_univ`). -/
theorem linPart_constraintRowL_reblock {m : ℕ} (hm : m ≤ S.mM) (hn : n ≤ S.k)
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) {B : Form1 N (nn (hS S) S.mT S.k n)}
    (hB : ∀ μ x, (μ, x) ∉ bO S n → B μ x = 0) :
    linPart (S := oldSeq (reblockOf S m hm) n) (Ω := Set.univ) hG U
        (constraintRowL (reblockOf S m hm) n B) =
      pairForm1 (aC (oldSeq S n))
        (dirichletH1 (S := oldSeq S n) hG Set.univ U (current (aC (oldSeq S n)) hG U) (embB S n B))
        (current (aC (oldSeq S n)) hG U) := by
  refine (linPart_reblock hG S n m hm U _).trans ?_
  rw [embB_eq_extend_univ S hn B hB]
  rfl

end RetainedUnit

/-! ### The linear and the quadratic terms at a step -/

namespace WilsonLoop.DomainSeq

open RetainedUnit _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) {n : ℕ} (hn : n + 1 ≤ S.k)

section Data

variable {hG D hn} {r : ℝ} {U : Config N S.size} {J : Form1 N S.size}

omit [NeZero N] in
/-- **The embedding of the data of a step is upstream's `embB`** on the moves: the form of the
unit lattice reads `B'` as `a_n⁻¹ B'` on the bonds of the layer `n` of the old sequence
(`embB_eq_layerEmbed`). -/
theorem embed_stepData_lieForm (Y : (D.stepCoordinateSets n hn).fine → LieSpace hG) :
    (D.stepData r n hn U J).embed (lieForm hG _ Y) =
      embB D.toSeqDom n (D.stepLayerForm hG hn Y) := by
  rw [embB_eq_layerEmbed (D.nn_toSeqDom_eq_L_mul_cellNum hn)
    fun _ hb ↦ D.stepLayerForm_apply_of_notMem hG hn Y hb, D.cast_stepLayerForm hG hn Y]
  rfl

/-- **The first term of the form of a step is upstream's** on the moves (`unitFormBlock_ofSeqDom`):
at a pair whose averages agree with the holomorphic ones, `⟨B, ((QG₁Q^*)⁻¹ - 𝖺) B'⟩` is upstream's
pairing of `embB` with `firstOp` of the old sequence on the torus. -/
theorem unitFormBlock_stepData_lieForm (h : (D.stepData r n hn U J).pair.AgreesWithHolomorphic)
    (Y Y' : (D.stepCoordinateSets n hn).fine → LieSpace hG) :
    unitFormBlock hG (D.stepData r n hn U J) (lieForm hG _ Y) (lieForm hG _ Y') =
      pairLB (oldSeq D.toSeqDom n) N (embB D.toSeqDom n (D.stepLayerForm hG hn Y))
        (firstOp hG D.toSeqDom n Set.univ (U.cast (D.size_eq_N0_oldSeq n))
          (Form1.cast (D.size_eq_N0_oldSeq n) J)
          (embB D.toSeqDom n (D.stepLayerForm hG hn Y'))) := by
  rw [unitFormBlock_apply, embed_stepData_lieForm, embed_stepData_lieForm, firstOp_univ]
  rw [← h.blockOperator_torus hG rfl rfl]
  rfl

/-- **The pairing with the current of a step is upstream's** on the moves: at a pair whose
averages agree with the holomorphic ones, `⟨H₁B, 𝐉⟩` is upstream's pairing of `H₁ embB` on the
torus with the current. -/
theorem currentPairing_stepData_lieForm (h : (D.stepData r n hn U J).pair.AgreesWithHolomorphic)
    (Y : (D.stepCoordinateSets n hn).fine → LieSpace hG) :
    (D.stepData r n hn U J).currentPairing hG (lieForm hG _ Y) =
      pairForm1 (aC (oldSeq D.toSeqDom n))
        (dirichletH1 (S := oldSeq D.toSeqDom n) hG Set.univ (U.cast (D.size_eq_N0_oldSeq n))
          (Form1.cast (D.size_eq_N0_oldSeq n) J) (embB D.toSeqDom n (D.stepLayerForm hG hn Y)))
        (Form1.cast (D.size_eq_N0_oldSeq n) J) := by
  rw [UnitFormData.currentPairing_apply, embed_stepData_lieForm]
  rw [← h.dirichletH1_univ hG rfl rfl]
  rfl

end Data

variable [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) {a₀v a₁v B₃ ε₁ : ℝ} {Mc : ℕ}
  {V : Data G S}

variable {hG D hr} in
/-- **At the background of a step the averages of the pair agree with the holomorphic ones on the
cones** (Core, `def:unit-form`, `lem:average-domain`(i), `prop:regular-averages`(ii)): in the
setting of a step with `L ≤ M_c` and `2 max(B₃, 0) ε₁` at most the constant `meanTransportConst`
of the regular averages, for every transport rule
(`stepData_pair_agreesWithHolomorphic_of_mem_regularFields` at the background, which lies in
`𝔘(max(B₃, 0) ε₁)`). -/
theorem IsStepSetting.stepBackgroundData_pair_agreesWithHolomorphic
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc)
    (hsmall : 2 * (max B₃ 0 * ε₁) ≤ meanTransportConst G r S.L) (𝔱 : TransportRule G S) :
    (D.stepBackgroundData hr hG 𝔱 a₀v a₁v n hn V).pair.AgreesWithHolomorphic :=
  D.stepData_pair_agreesWithHolomorphic_of_mem_regularFields hr (hset.two_mul_L_le hLMc) hG
    (mul_nonneg (le_max_right _ _) hset.nonneg) (le_regAvgSmallConst_of_two_mul_le hsmall)
    (hset.mem_regularFields_max_stepBackgroundField hLMc 𝔱) hn _

variable {hG D hn hr} in
/-- **The linear term is the pairing with the current of the unit lattice** (Core,
`prop:action-fluctuation`, `def:unit-form`, `eq:unit-form`): in the setting of a step of the order
`n` with `L ≤ M_c` and `2 max(B₃, 0) ε₁ ≤ meanTransportConst`, for every block exponent `m ≤ M` and
every function `B'` on the fine bonds `𝖻(𝒪)`,

`⟨H₁𝔟, J(U_{n+1})⟩ = ⟨H₁ embed(B'), 𝐉⟩`,

the left side with upstream's operator `H₁` of the old sequence regarded with the block size
`L^m` on the Dirichlet domain the torus (`linPart`), at the background `U_{n+1}` of the mean rule
and the constraint field `𝔟 = a_n⁻¹ B'` (`stepChartRows`), the right side the pairing with the
current of the data of the step at the background (`UnitFormData.currentPairing`).  The operators
of the two sides agree (`stepBackgroundData_pair_agreesWithHolomorphic`; the block size does not
enter, `RetainedUnit.linPart_reblock`), and `𝔟` is lifted to `embed(B')`
(`RetainedUnit.embB_eq_extend_univ`). -/
theorem IsStepSetting.linPart_stepChartRows_eq
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc)
    (hsmall : 2 * (max B₃ 0 * ε₁) ≤ meanTransportConst G r S.L) {m : ℕ}
    (hm : m ≤ D.toSeqDom.mM) (Y : (D.stepCoordinateSets n hn).fine → LieSpace hG) :
    linPart (S := oldSeq (reblockOf D.toSeqDom m hm) n) hG
        ((D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V).cast D.size_eq_N0)
        (D.stepChartRows hG hn hm Y) =
      (D.stepBackgroundData hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V).currentPairing
        hG (lieForm hG _ Y) := by
  have h := hset.stepBackgroundData_pair_agreesWithHolomorphic hn hLMc hsmall
    (TransportRule.mean S hr hG)
  rw [stepBackgroundData] at h ⊢
  rw [currentPairing_stepData_lieForm h, stepCurrent, D.cast_current_spacing_zero]
  exact linPart_constraintRowL_reblock hG hm (by rw [toSeqDom_k]; omega) _
    fun _ _ hb ↦ D.stepLayerForm_apply_of_notMem hG hn Y hb

variable {hG D hn hr} in
/-- **The quadratic term is half the first term of the form of the unit lattice** (Core,
`prop:action-fluctuation`, `eq:unit-first-term`, `thm:landau-operators`(iv)): in the setting of a
step of the order `n` with `L ≤ M_c` and `2 max(B₃, 0) ε₁ ≤ meanTransportConst`, at a chart `d` of
`thm:critical` of the old sequence regarded with the block size `L^m` at the background `U_{n+1}`
of the mean rule, with its facts, for every function `B'` on the fine bonds `𝖻(𝒪)`,

`½ ⟨H₁𝔟, (Δ(U_{n+1}) - Δ'_π - Δ^{(2)}_π) H₁𝔟⟩ = ½ ⟨embed(B'), ((QG₁Q^*)⁻¹ - 𝖺) embed(B')⟩`,

the left side upstream's `quadPart` at the constraint field `𝔟 = a_n⁻¹ B'` (`stepChartRows`), the
right side half the first term of the form of the unit lattice at the data of the step at the
background (`unitFormBlock`): `eq:unit-first-term` at the chart
(`RetainedUnit.ChartFacts.pairLB_firstOp_embB_eq_two_mul_quadPart`), the block size does not enter
(`RetainedUnit.firstOp_reblock`), and the operators agree with the Core's
(`stepBackgroundData_pair_agreesWithHolomorphic`). -/
theorem IsStepSetting.quadPart_stepChartRows_eq
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc)
    (hsmall : 2 * (max B₃ 0 * ε₁) ≤ meanTransportConst G r S.L) {m : ℕ}
    (hm : m ≤ D.toSeqDom.mM) {α₀ a₄ B_H C₆ a₅ B₅ : ℝ}
    {d : RetainedCriticalSolutionData (S := oldSeq (reblockOf D.toSeqDom m hm) n) hG
      ((D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V).cast D.size_eq_N0)
      α₀ a₄ B_H C₆}
    (hd : ChartFacts d a₅ B₅) (Y : (D.stepCoordinateSets n hn).fine → LieSpace hG) :
    quadPart (S := oldSeq (reblockOf D.toSeqDom m hm) n) hG
        ((D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V).cast D.size_eq_N0)
        (D.stepChartRows hG hn hm Y) =
      unitFormBlock hG (D.stepBackgroundData hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V)
        (lieForm hG _ Y) (lieForm hG _ Y) / 2 := by
  have h := hd.pairLB_firstOp_embB_eq_two_mul_quadPart_reblock
    (show n ≤ D.toSeqDom.k by rw [toSeqDom_k]; omega)
    (fun _ _ hb ↦ D.stepLayerForm_apply_of_notMem hG hn Y hb)
    (fun μ x ↦ G.lie_subset_lieC (D.stepLayerForm_apply_mem hG hn Y μ x))
  have hh := hset.stepBackgroundData_pair_agreesWithHolomorphic hn hLMc hsmall
    (TransportRule.mean S hr hG)
  rw [stepBackgroundData] at hh ⊢
  rw [eq_div_iff two_ne_zero, mul_comm, unitFormBlock_stepData_lieForm hh, stepCurrent,
    D.cast_current_spacing_zero]
  exact h.symm

end WilsonLoop.DomainSeq

end CoreLean
