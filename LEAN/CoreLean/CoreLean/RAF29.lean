module

public import CoreLean.RAF28

@[expose] public section

/-! # `prop:action-fluctuation`, RAF29: the minimum at one moved field

Proof of `prop:action-fluctuation`, *the last statement*, at one field `B'`: the critical configuration
`X = (e^{ia₀𝓗(𝔟)}U)^{u_*}` of `lem:nearby-critical` for the moved data lies in the fibre of the new sequence (RAF24)
and in its regular set (RAF25), so that the minimality of `U = U_{n+1}` gives `Re A(U) ≤ Re A(X) = Re A(e^{ia₀𝓗(𝔟)}U)`
(`lem:action`(ii)); both actions are real; the constraint field is `𝔟 = ΛB'` (RAF28), real and small.
* `NearbyClause`, `nearbyClause_of_pair`, `step_min_at`. -/

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational
open MultiscaleAverages LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete
open scoped Matrix.Norms.L2Operator

set_option quotPrecheck false

noncomputable section

variable {N : ℕ}
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "ΩT[" S "," n "]" => (Set.univ : Set (Tor (ellT (oldSeq S n).L (oldSeq S n).mT)))

/-- The clause of `lem:nearby-critical` for all data, at the chart `d`. -/
def NearbyClause {G : GaugeGroup N} [NeZero N] (hG : G.LieInput) (S : SeqDom) {U : Config N (SequenceAverages.N0 S)}
    {α₀ a₄ B_H C₆ : ℝ} (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆) (α Cpf a₅ B₅ c₄ cb CJ : ℝ) : Prop :=
  ∀ V : LBond S → Matˣ, (∀ c, V c ∈ G.carrier) →
    RetainedNearbyConstraintDefined S V (layerData S U) →
    nearbyCriticalLayerNorm S (principalConstraintField S V (layerData S U)) ≤ a₅ →
    (S.L : ℝ) * B₅ * (Cpf * α + nearbyCriticalLayerNorm S (principalConstraintField S V (layerData S U))) < c₄ →
    (1 + 10 * B₅) * (Cpf * α + nearbyCriticalLayerNorm S (principalConstraintField S V (layerData S U))) ≤ cb →
    512 * (B₅ + Real.sqrt N * Cpf) *
      (Cpf * α + nearbyCriticalLayerNorm S (principalConstraintField S V (layerData S U))) ≤ 1 →
    principalConstraintField S V (layerData S U) = constraintField S .mean V (layerData S U) ∧
    (∀ c, principalConstraintField S V (layerData S U) c ∈ G.lie) ∧
    RetainedNearbyCriticalConclusion hG S U V
      (Cpf * α + nearbyCriticalLayerNorm S (principalConstraintField S V (layerData S U))) B₅ CJ
      (fun b => retainedCriticalSolution d (fun c => b c.val))
      (fun b => retainedCriticalSolutionOne d (fun c => b c.val))

/-- The clause for all data from the chart clauses. -/
theorem nearbyClause_of_pair {G : GaugeGroup N} [NeZero N] {hG : G.LieInput} {S : SeqDom}
    {U : Config N (SequenceAverages.N0 S)} {α Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ : ℝ}
    (hPair : RetainedNearbyCriticalPairFAt hG S U α Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ) :
    ∃ d : RetainedCriticalSolutionData hG U (Cpf * α) a₄ B_H C₆, NearbyClause hG S d α Cpf a₅ B₅ c₄ cb CJ := by
  obtain ⟨d, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hV⟩ := hPair
  exact ⟨d, hV⟩

/-- **The minimum at one moved field.** -/
theorem step_min_at {G : GaugeGroup N} [NeZero N] {hG : G.LieInput} {S : SeqDom} {aV0 : ℝ} {U : Config N (SequenceAverages.N0 S)} {V : LBond S → GLN}
    (hVG0 : ∀ c, V c ∈ G.carrier) (hmin : MinimalField S hG aV0 V U) {n : ℕ} (hn : n < S.k) (hΩ2 : S.Ω (n + 2) = ∅)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) {α Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ : ℝ}
    (d : @RetainedCriticalSolutionData N _ G (oldSeq S n) hG U (Cpf * α) a₄ B_H C₆)
    (hV : NearbyClause hG (oldSeq S n) d α Cpf a₅ B₅ c₄ cb CJ)
    (B' : Form1 N (nn (hS S) S.mT S.k n)) {b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ μ x, ‖B' μ x‖ ≤ b)
    (hblog : b < Real.log 2) (hVG : ∀ c, movedData S n U B' c ∈ G.carrier)
    (hB0 : ∀ μ x, ¬ (levelPoint S n x ∈ S.Ω (n + 1) ∨ levelPoint S n (x + unit _ μ) ∈ S.Ω (n + 1)) → B' μ x = 0)
    (hAvg : ∀ (x : Site (nn (hS S) S.mT S.k (n + 1))) (μ : Fin 4),
      (levelPoint S (n + 1) x ∈ S.Ω (n + 1) ∨ levelPoint S (n + 1) (x + unit _ μ) ∈ S.Ω (n + 1)) →
      avgM (AverageHolo.moveC (averaged S U n) B') (up (hS S) S.mT S.k n x) μ (hS S) =
        avgM (averaged S U n) (up (hS S) S.mT S.k n x) μ (hS S))
    (hb5 : b ≤ a₅) (hb4 : B_H * b ≤ a₄) (hs1 : (S.L : ℝ) * B₅ * (Cpf * α + b) < c₄)
    (hs2 : (1 + 10 * B₅) * (Cpf * α + b) ≤ cb) (hs3 : 512 * (B₅ + Real.sqrt N * Cpf) * (Cpf * α + b) ≤ 1)
    (hCpf : 0 ≤ Cpf) (hα : 0 ≤ α) (hB₅ : 0 ≤ B₅) (hCJ : 0 ≤ CJ) (hBH : 0 ≤ B_H)
    (hreg : (S.L : ℝ) ^ 3 * ((1 + CJ) * (1 + 10 * B₅) * (Cpf * α + b)) ≤ aV0) :
    (∀ c, constraintRowL S n B' c ∈ G.lie) ∧
    retainedLinearisingLayerNorm ΩT[S, n] (fun _ => 1) (constraintRowL S n B') ≤ a₅ ∧
    B_H * retainedLinearisingLayerNorm ΩT[S, n] (fun _ => 1) (constraintRowL S n B') ≤ a₄ ∧
    (action U).re ≤ (action (AverageHolo.moveC U (aC (oldSeq S n) •
      retainedCriticalSolution d (constraintRowL S n B')))).re ∧
    (action (AverageHolo.moveC U (aC (oldSeq S n) •
      retainedCriticalSolution d (constraintRowL S n B')))).im = 0 ∧
    (action U).im = 0 := by
  have hBlog : ∀ μ x, ‖B' μ x‖ < Real.log 2 := fun μ x => (hb μ x).trans_lt hblog
  have hN : nearbyCriticalLayerNorm (oldSeq S n)
      (principalConstraintField (oldSeq S n) (movedData S n U B') (layerData (oldSeq S n) U)) ≤ b :=
    layerNorm_moved S hn.le U B' hBlog hb0 hb
  set nb := nearbyCriticalLayerNorm (oldSeq S n)
    (principalConstraintField (oldSeq S n) (movedData S n U B') (layerData (oldSeq S n) U)) with hnb
  have hnb0 : 0 ≤ nb := by
    rw [hnb]; unfold nearbyCriticalLayerNorm
    exact Real.sSup_nonneg fun t ⟨c, hc⟩ => hc ▸ mul_nonneg (LBond.ac_pos c).le (norm_nonneg _)
  have hss : Cpf * α + nb ≤ Cpf * α + b := by linarith
  have hBN : 0 ≤ B₅ + Real.sqrt N * Cpf := by positivity
  have hDef : RetainedNearbyConstraintDefined (oldSeq S n) (movedData S n U B') (layerData (oldSeq S n) U) :=
    constraintDefined_moved S U B' hBlog
  obtain ⟨he, hreal, hconc⟩ := hV (movedData S n U B') hVG hDef
    (hN.trans hb5) (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hss (by positivity)) hs1)
    ((mul_le_mul_of_nonneg_left hss (by positivity)).trans hs2)
    ((mul_le_mul_of_nonneg_left hss (by positivity)).trans hs3)
  -- the row
  have hrow := row_moved S hn.le U B' hBlog
  have hRowN : retainedLinearisingLayerNorm ΩT[S, n] (fun _ => 1) (constraintRowL S n B') = nb := by
    rw [← hrow]; exact retained_critical_torus_layer_norm _
  -- the critical configuration
  obtain ⟨-, -, -, -, -, hcrit, hfib, hregW⟩ := hconc
  set W := AverageHolo.moveC U (aC (oldSeq S n) • retainedCriticalSolution d
    (fun c => constraintField (oldSeq S n) .mean (movedData S n U B') (layerData (oldSeq S n) U) c.val)) with hW
  have hWeq : W = AverageHolo.moveC U (aC (oldSeq S n) • retainedCriticalSolution d (constraintRowL S n B')) := by
    rw [hW, ← hrow, he]
  set u := principalAdmissibleTransformation (oldSeq S n) .mean U W with hu
  -- the fibre and the regular set of the new sequence
  have hX : layerData S (W.gauge u) = layerData S U :=
    layerData_new_of_moved S hn hΩ2 hRM U (W.gauge u) B' hfib.2 hB0 hAvg
  have hXr : RegularField S hG (W.gauge u) aV0 := by
    refine regularField_new_of_old hG S hΩ2 (by positivity) ?_ hregW
    calc (S.L : ℝ) ^ 3 * ((1 + CJ) * (1 + 10 * B₅) * (Cpf * α + nb))
        ≤ (S.L : ℝ) ^ 3 * ((1 + CJ) * (1 + 10 * B₅) * (Cpf * α + b)) := by gcongr
      _ ≤ aV0 := hreg
  have hmn := hmin.2.2 (W.gauge u) ⟨hfib.1, hX.trans hmin.1.2⟩ hXr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c; rw [← hrow]; exact hreal c.val
  · rw [hRowN]; exact hN.trans hb5
  · rw [hRowN]; exact (mul_le_mul_of_nonneg_left hN hBH).trans hb4
  · rw [← hWeq]; exact hmn.trans_eq (congrArg Complex.re (action_gauge W u))
  · rw [← hWeq, ← action_gauge W u]; exact action_im_zero hfib.1
  · exact action_im_zero hmin.1.1

end

end RetainedUnit
end CoreLean
