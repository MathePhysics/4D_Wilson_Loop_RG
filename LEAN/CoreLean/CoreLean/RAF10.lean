module

public import CoreLean.RAF8
public import CoreLean.RAF9
public import CoreLean.RetainedUnitLatticeStageC

@[expose] public section

/-! # `prop:action-fluctuation`, RAF10: the minimiser

Proof of `prop:action-fluctuation`, *the minimiser*: `lem:nearby-critical` applies to the old sequence with
`U₀ = U_{n+1}`, `α₀ = B₃ε₁` and the data `V_o`, whose constraint field relative to the averages of `U_{n+1}` is `𝔟`
(RAF7, RAF8). It gives `𝓗(𝔟) = 𝓗₁(𝔟)` with values in `𝔤`, and a critical configuration `U'^{u_*}`,
`U' = e^{ia₀𝓗(𝔟)}U_{n+1}`, with the data `V_o`; by the orbit clause of `thm:minimiser` for `V_o`,
`A(U_n(V_n)) = A(U'^{u_*}) = A(U')` (`lem:action`(ii)).
* `oldData_mem_G`: the data `V_o` are `G`-valued.
* `action_fluctuation_nearby`: `lem:nearby-critical` at the old sequence for `V_o`.
* `action_fluctuation_minimiser`: `A(U_n(V_n)) = A(e^{ia₀𝓗(𝔟)}U_{n+1})`. -/

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational
open MultiscaleAverages LatticePaths RetainedInteriorStraddling WalkLocal
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The data `V_o` are `G`-valued.** -/
theorem oldData_mem_G {G : GaugeGroup N} (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) (U : Config N (SequenceAverages.N0 S))
    (B' : Form1 N (nn (hS S) S.mT S.k n)) (hBl : ∀ μ x, B' μ x ∈ G.lie)
    (hV : ∀ c, layerData S U c ∈ G.carrier)
    (hAvg : ∀ μ x, levelPoint S n x ∈ S.Ω n ∨ levelPoint S n (x + unit _ μ) ∈ S.Ω n →
      averaged S U n μ x ∈ G.carrier) (c : LBond (oldSeq S n)) :
    oldData S n (layerData S U) (AverageHolo.moveC (averaged S U n) B') c ∈ G.carrier := by
  by_cases hlt : c.scale < n
  · rw [oldData_scale_lt S n _ _ c hlt]
    exact hV _
  · rw [oldData_scale_n S n _ _ c hlt]
    have hsc : c.scale = n := le_antisymm (scale_oldSeq_le S c) (by omega)
    obtain ⟨⟨j, y, μ⟩, hc⟩ := c
    change j = n at hsc
    subst hsc
    have hyT : y ∈ S.TL j := hc.2.1
    have hy : levelPoint S j (crd S j y) = y := levelPoint_crd S hn hyT
    have hIn : levelPoint S j (crd S j y) ∈ S.Ω j ∨ levelPoint S j (crd S j y + unit _ μ) ∈ S.Ω j := by
      rw [levelPoint_step S hn, hy]
      have h3 := hc.2.2.1
      dsimp only at h3
      rw [oldSeq_Ω_le S le_rfl] at h3
      exact h3
    exact G.carrier.mul_mem (RelativeAverage.exp_mem_of_lie G (hBl _ _)) (hAvg μ _ hIn)

/-- **`lem:nearby-critical` at the old sequence for the moved data.** -/
theorem action_fluctuation_nearby {G : GaugeGroup N} [NeZero N] {hG : G.LieInput} {L m₁ R₁ : ℕ}
    {ρs cBox Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ : ℝ}
    (hNear : RetainedNearbyCriticalAtScale hG L m₁ R₁ ρs cBox Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ)
    (hCpf : 1 ≤ Cpf) (hB₅ : 0 ≤ B₅)
    (S : SeqDom) {n : ℕ} (hn : n < S.k) (hSL : S.L = L) (hSm : S.mM = m₁)
    (hρ : max ρs (4 * (S.L : ℝ)) ≤ ((S.R * S.L ^ m₁ : ℕ) : ℝ)) (hT : 10 * S.L ^ S.mM < S.L ^ S.mT)
    (U : Config N (SequenceAverages.N0 S)) {α : ℝ} (hα : 0 ≤ α) (hU : RegularField S hG U α)
    (hbox : (20 * (S.L : ℝ) + 3 * R₁) * (S.L : ℝ) ^ m₁ * (S.L : ℝ) ^ 3 * α ≤ cBox)
    (h5 : (((S.L ^ m₁ : ℕ) : ℝ) + 1) * Cpf * α ≤ a₅) (h4 : (S.L : ℝ) ^ 2 * α ≤ c₄)
    (B' : Form1 N (nn (hS S) S.mT S.k n)) {b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ μ x, ‖B' μ x‖ ≤ b)
    (hblog : b < Real.log 2)
    (hVG : ∀ c, oldData S n (layerData S U) (AverageHolo.moveC (averaged S U n) B') c ∈ G.carrier)
    (hb5 : b ≤ a₅) (hs1 : (S.L : ℝ) * B₅ * (Cpf * α + b) < c₄) (hs2 : (1 + 10 * B₅) * (Cpf * α + b) ≤ cb)
    (hs3 : 512 * (B₅ + Real.sqrt N * Cpf) * (Cpf * α + b) ≤ 1) :
    let T := oldSeq S n
    let Vo := oldData S n (layerData S U) (AverageHolo.moveC (averaged S U n) B')
    let 𝔟 := principalConstraintField T Vo (layerData T U)
    ∃ d : @RetainedCriticalSolutionData N _ G T hG U (Cpf * α) a₄ B_H C₆,
      RetainedCriticalConfigurationsConclusion d a₅ B₅ ∧ RetainedCriticalSliceMinimumAt d ∧
      RetainedCriticalComparisonAt d a₅ ∧
      ∃ s : ℝ, 0 ≤ s ∧ s ≤ Cpf * α + b ∧ 𝔟 = constraintField T .mean Vo (layerData T U) ∧ (∀ c, 𝔟 c ∈ G.lie) ∧
        RetainedNearbyCriticalConclusion hG T U Vo s B₅ CJ
          (fun b => retainedCriticalSolution d (fun c => b c.val))
          (fun b => retainedCriticalSolutionOne d (fun c => b c.val)) := by
  intro T Vo 𝔟
  have hBlog : ∀ μ x, ‖B' μ x‖ < Real.log 2 := fun μ x => (hb μ x).trans_lt hblog
  have hPair := hNear T hSL hSm hρ hT U α hα (regularField_oldSeq hG S n hU) hbox h5 h4
  obtain ⟨d, hconf, hslice, hcomp, hV⟩ := hPair
  refine ⟨d, hconf, hslice, hcomp, ?_⟩
  have hN := layerNorm_moved S hn.le U B' hBlog hb0 hb
  have hnn : 0 ≤ nearbyCriticalLayerNorm T 𝔟 := by
    unfold nearbyCriticalLayerNorm
    exact Real.sSup_nonneg fun t ⟨c, hc⟩ => hc ▸ mul_nonneg (LBond.ac_pos c).le (norm_nonneg _)
  set s := Cpf * α + nearbyCriticalLayerNorm T 𝔟 with hsdef
  have hs0 : 0 ≤ s := by rw [hsdef]; positivity
  have hss : s ≤ Cpf * α + b := by rw [hsdef]; linarith
  have hBN : 0 ≤ B₅ + Real.sqrt N * Cpf := by positivity
  obtain ⟨he, hreal, hconc⟩ := hV Vo hVG (constraintDefined_moved S U B' hBlog) (hN.trans hb5)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hss (by positivity)) hs1)
    ((mul_le_mul_of_nonneg_left hss (by positivity)).trans hs2)
    ((mul_le_mul_of_nonneg_left hss (by positivity)).trans hs3)
  exact ⟨s, hs0, hss, he, hreal, hconc⟩

/-- **`A(U_n(V_n)) = A(e^{ia₀𝓗(𝔟)}U_{n+1})`**, from the conclusion of `lem:nearby-critical`, the orbit clause of
`thm:minimiser` for `V_o`, and the minimality of `U_n(V_n)`. -/
theorem action_fluctuation_minimiser {G : GaugeGroup N} [NeZero N] {hG : G.LieInput} {T : SeqDom}
    {L m₁ R₂ : ℕ} {aV0 aV1 B₃ ε : ℝ} {Vo : LBond T → GLN} {CI : ℝ → ℝ}
    (hOrb : RetainedMinimalOrbitAt hG T L m₁ R₂ aV0 aV1 B₃ ε Vo CI) {U : Config N (SequenceAverages.N0 T)}
    {s B₅ CJ : ℝ} {H H₁ : (LBond T → Mat) → Form1 N (SequenceAverages.N0 T)}
    (hconc : RetainedNearbyCriticalConclusion hG T U Vo s B₅ CJ H H₁)
    (hreg : (1 + CJ) * (1 + 10 * B₅) * s ≤ aV0) {Un : Config N (SequenceAverages.N0 T)}
    (hUn : MinimalField T hG aV0 Vo Un) :
    action Un = action (AverageHolo.moveC U (PairConcrete.aC T • H (constraintField T .mean Vo (layerData T U)))) := by
  obtain ⟨-, -, -, -, -, hcrit, hfib, hregW⟩ := hconc
  rw [action_eq_of_orbit hOrb hfib (regularField_mono hregW hreg) hcrit hUn, action_gauge]

end

end RetainedUnit
end CoreLean
