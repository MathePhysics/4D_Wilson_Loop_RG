module

public import CoreLean.RAF32

@[expose] public section

/-! # `prop:action-fluctuation`, RAF33: (a)–(c) at the step

The instance of `action_fluctuation_chart_d` (RAF32) at the old sequence `oldSeq S n`, the background `U_{n+1}` of
the step and the data `V_o` with the moved field `e^{iB'}V^{(n)}` at scale `n`: one chart `d` for all `B'` with values in
`𝔤`, `‖B'‖_∞ ≤ b₀`, vanishing off `𝖻(𝒪)` (the core's `B'` on `𝖻(𝒪)`); the constraint field is `ΛB'` (RAF28).
* `action_fluctuation_step_abc`. -/

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational
open MultiscaleAverages LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete
open CompressedInverse SequenceOperators ConcretePairing SFBounds
open scoped Matrix.Norms.L2Operator

set_option quotPrecheck false

noncomputable section

variable {N : ℕ}
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "ΩT[" S "," n "]" => (Set.univ : Set (Tor (ellT (oldSeq S n).L (oldSeq S n).mT)))

/-- **`prop:action-fluctuation` (a)–(c) at the step**, at one chart of the old sequence for all moved fields. -/
theorem action_fluctuation_step_abc {G : GaugeGroup N} [NeZero N] {hG : G.LieInput}
    {S : SeqDom} {aV0 : ℝ} {U : Config N (SequenceAverages.N0 S)} {V : LBond S → GLN}
    (hVG0 : ∀ c, V c ∈ G.carrier) (hmin : MinimalField S hG aV0 V U) {n : ℕ} (hn : n < S.k)
    (hAvgG : ∀ μ x, levelPoint S n x ∈ S.Ω n ∨ levelPoint S n (x + unit _ μ) ∈ S.Ω n →
      averaged S U n μ x ∈ G.carrier)
    {α Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ : ℝ}
    (hPair : RetainedNearbyCriticalPairFAt hG (oldSeq S n) U α Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ)
    (hCritT : CriticalField (oldSeq S n) hG U)
    (hΔ₂ : ∀ A C : Form1 N (SequenceAverages.N0 (oldSeq S n)),
      pairForm1 (aC (oldSeq S n)) (dirichletDelta2 (S := oldSeq S n) hG ΩT[S, n] U
        (current (aC (oldSeq S n)) hG U) A) C =
      pairForm1 (aC (oldSeq S n)) A (dirichletDelta2 (S := oldSeq S n) hG ΩT[S, n] U
        (current (aC (oldSeq S n)) hG U) C))
    (ha₄ : 0 < a₄) {b₀ : ℝ} (hblog : b₀ < Real.log 2)
    (hb5 : b₀ ≤ a₅) (hb4 : B_H * b₀ ≤ a₄) (hs1 : (S.L : ℝ) * B₅ * (Cpf * α + b₀) < c₄)
    (hs2 : (1 + 10 * B₅) * (Cpf * α + b₀) ≤ cb) (hs3 : 512 * (B₅ + Real.sqrt N * Cpf) * (Cpf * α + b₀) ≤ 1)
    (hCpf : 0 ≤ Cpf) (hα : 0 ≤ α) (hB₅ : 0 ≤ B₅) (hCJ : 0 ≤ CJ) (hBH : 0 ≤ B_H)
    (hreg : (1 + CJ) * (1 + 10 * B₅) * (Cpf * α + b₀) ≤ aV0)
    {L m₁ R₂ : ℕ} {aV1 B₃ ε : ℝ} {CI : ℝ → ℝ}
    (hOrb : ∀ B' : Form1 N (nn (hS S) S.mT S.k n), (∀ μ x, B' μ x ∈ G.lie) → (∀ μ x, ‖B' μ x‖ ≤ b₀) →
      (∀ μ x, ¬ (levelPoint S n x ∈ S.Ω (n + 1) ∨ levelPoint S n (x + unit _ μ) ∈ S.Ω (n + 1)) → B' μ x = 0) →
      RetainedMinimalOrbitAt hG (oldSeq S n) L m₁ R₂ aV0 aV1 B₃ ε (movedData S n U B') CI) :
    ∃ d : @RetainedCriticalSolutionData N _ G (oldSeq S n) hG U (Cpf * α) a₄ B_H C₆,
      ∀ B' : Form1 N (nn (hS S) S.mT S.k n), (∀ μ x, B' μ x ∈ G.lie) → (∀ μ x, ‖B' μ x‖ ≤ b₀) →
      (∀ μ x, ¬ (levelPoint S n x ∈ S.Ω (n + 1) ∨ levelPoint S n (x + unit _ μ) ∈ S.Ω (n + 1)) → B' μ x = 0) →
      ∀ Un : Config N (SequenceAverages.N0 (oldSeq S n)),
        MinimalField (oldSeq S n) hG aV0 (movedData S n U B') Un →
        ActionFluctuationConclusion hG d Un (constraintRowL S n B') := by
  obtain ⟨d, hconf, -, -, hFunc, hPot, hInv, hCur, hFine, hLay, -, -, ⟨B₁, δ₁, hFl⟩, hQc, hFA, hV⟩ := hPair
  refine ⟨d, fun B' hBl hb hsupp Un hUn => ?_⟩
  have hb0 : 0 ≤ b₀ := (norm_nonneg _).trans (hb 0 0)
  have hBlog : ∀ μ x, ‖B' μ x‖ < Real.log 2 := fun μ x => (hb μ x).trans_lt hblog
  have hN : nearbyCriticalLayerNorm (oldSeq S n)
      (principalConstraintField (oldSeq S n) (movedData S n U B') (layerData (oldSeq S n) U)) ≤ b₀ :=
    layerNorm_moved S hn.le U B' hBlog hb0 hb
  have hnb0 : 0 ≤ nearbyCriticalLayerNorm (oldSeq S n)
      (principalConstraintField (oldSeq S n) (movedData S n U B') (layerData (oldSeq S n) U)) := by
    unfold nearbyCriticalLayerNorm
    exact Real.sSup_nonneg fun t ⟨c, hc⟩ => hc ▸ mul_nonneg (LBond.ac_pos c).le (norm_nonneg _)
  have hss : Cpf * α + nearbyCriticalLayerNorm (oldSeq S n)
      (principalConstraintField (oldSeq S n) (movedData S n U B') (layerData (oldSeq S n) U)) ≤
      Cpf * α + b₀ := by linarith
  have hBN : 0 ≤ B₅ + Real.sqrt N * Cpf := by positivity
  have hLD : ∀ c, layerData S U c ∈ G.carrier := fun c => by rw [hmin.1.2]; exact hVG0 c
  have hVG : ∀ c, movedData S n U B' c ∈ G.carrier := oldData_mem_G S hn.le U B' hBl hLD hAvgG
  have hDef : RetainedNearbyConstraintDefined (oldSeq S n) (movedData S n U B') (layerData (oldSeq S n) U) :=
    constraintDefined_moved S U B' hBlog
  have h := action_fluctuation_chart_d d hconf hCritT hFunc hPot hCur hInv hFine hLay hFl hQc hΔ₂ hFA ha₄ hV
    (movedData S n U B') hVG hDef (hN.trans hb5) ((mul_le_mul_of_nonneg_left hN hBH).trans hb4)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hss (by positivity)) hs1)
    ((mul_le_mul_of_nonneg_left hss (by positivity)).trans hs2)
    ((mul_le_mul_of_nonneg_left hss (by positivity)).trans hs3)
    (hOrb B' hBl hb hsupp) ((mul_le_mul_of_nonneg_left hss (by positivity)).trans hreg) hUn
  rw [row_moved S hn.le U B' hBlog] at h
  exact h

end

end RetainedUnit
end CoreLean
