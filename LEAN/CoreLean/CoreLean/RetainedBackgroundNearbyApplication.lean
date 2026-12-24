module

public import CoreLean.RetainedBackgroundFieldAssembly
public import CoreLean.RetainedBackgroundUniformBudgets

@[expose] public section

/-! The real nearby-data application at the common background chart. -/
namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge
  WalkLocal PairConcrete SFBounds RelativeAverage
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Rows" => (LBond S → Mat)
local notation "Cfg" => Config N (SequenceAverages.N0 S)

/-- Apply the two exact nearby critical charts to the physical moved
data, retaining the fixed-point data of the reference solution. -/
theorem retained_background_nearby_from_charts (hG : G.LieInput)
    {U : Cfg} {m₁ R₁ : ℕ} {α Cpf a₄ B_H C₆ a₅ B₅ cMove cb CJ ϱs cBox : ℝ}
    (d : RetainedCriticalSolutionData hG U (Cpf*α) a₄ B_H C₆)
    (V₀ : LBond S → Matˣ) (hVU : layerData S U = V₀)
    (hV₀ : ∀ c, V₀ c ∈ G.carrier)
    {r₀ Ccf rData sMax : ℝ} (hCcf : 0 ≤ Ccf) (hr₀ : 0 < r₀)
    (hChart : RetainedBackgroundConstraintAt V₀ r₀ Ccf)
    (hrData : Ccf * r₀ ≤ rData) (ha₅ : Ccf * r₀ ≤ a₅)
    (hSum : Cpf * α + Ccf * r₀ ≤ sMax)
    (hBudget : ∀ s ≤ sMax, (S.L : ℝ)*B₅*s < cMove ∧ (1+10*B₅)*s ≤ cb ∧
      512*(B₅+Real.sqrt N*Cpf)*s ≤ 1)
    (hData : ∀ V : LBond S → Matˣ, (∀ c, V c ∈ G.carrier) →
      RetainedNearbyConstraintDefined S V (layerData S U) →
      nearbyCriticalLayerNorm S (principalConstraintField S V (layerData S U)) ≤ rData →
      principalConstraintField S V (layerData S U) = constraintField S .mean V (layerData S U) ∧
      (∀ c, expU (LogM (constraintDataQuotient S V (layerData S U) c : Mat)) =
        constraintDataQuotient S V (layerData S U) c) ∧
      ∀ c, constraintField S .mean V (layerData S U) c ∈ G.lie)
    (hNear : ∀ V : LBond S → Matˣ, RetainedNearbyCriticalAt hG S m₁ R₁ ϱs cBox Cpf a₅ cMove B₅ cb CJ U V
      (fun z => retainedCriticalSolution d (fun c => z c.val))
      (fun z => retainedCriticalSolutionOne d (fun c => z c.val)) α)
    (hm : S.mM = m₁) (hSep : max ϱs (4 * (S.L : ℝ)) ≤ ((S.R * S.L ^ m₁ : ℕ) : ℝ))
    (hα : 0 ≤ α) (hU : RegularField S hG U α)
    (hBox : (20*(S.L : ℝ)+3*R₁)*((S.L ^ m₁ : ℕ) : ℝ)*(S.L : ℝ)^3*α ≤ cBox)
    (hCrit : (((S.L ^ m₁ : ℕ) : ℝ) + 1)*Cpf*α ≤ a₅)
    (hMove : (S.L : ℝ)^2*α ≤ cMove) :
    ∀ B : Rows, ‖B‖ < r₀ → (∀ c, B c ∈ G.lie) →
      let V := retainedBackgroundMovedData V₀ B
      let b := retainedBackgroundConstraint V₀ B
      let s := Cpf*α + nearbyCriticalLayerNorm S b
      b = constraintField S .mean V (layerData S U) ∧ (∀ c, b c ∈ G.lie) ∧
      RetainedNearbyCriticalConclusion hG S U V s B₅ CJ
        (fun z => retainedCriticalSolution d (fun c => z c.val))
        (fun z => retainedCriticalSolutionOne d (fun c => z c.val)) := by
  intro B hB hBL V b s
  have hV (c : LBond S) : V c ∈ G.carrier :=
    G.carrier.mul_mem (exp_mem_of_lie G (hBL c)) (hV₀ c)
  have hb : nearbyCriticalLayerNorm S b ≤ Ccf * r₀ :=
    (retained_background_nearby_layer_norm S V₀ hCcf hChart B hB.le).trans
      (mul_le_mul_of_nonneg_left hB.le hCcf)
  have hs : s ≤ sMax := (add_le_add le_rfl hb).trans hSum
  have hDef : RetainedNearbyConstraintDefined S V (layerData S U) := by
    rw [hVU]
    exact (hChart.2.1 B hB.le).1.1
  have hN : nearbyCriticalLayerNorm S (principalConstraintField S V (layerData S U)) ≤ rData := by
    rw [hVU]
    exact hb.trans hrData
  obtain ⟨hEq,hExp,hReal⟩ := hData V hV hDef hN
  have hEq' : b = constraintField S .mean V (layerData S U) := by
    rw [← hEq, hVU]
    rfl
  have hb' : nearbyCriticalLayerNorm S (constraintField S .mean V (layerData S U)) ≤ a₅ := by
    rw [←hEq']
    exact hb.trans ha₅
  obtain ⟨hSm,hCb,hBig⟩ := hBudget s hs
  have hS : Cpf*α + nearbyCriticalLayerNorm S (constraintField S .mean V (layerData S U)) = s := by
    rw [← hEq']
  refine ⟨hEq', ?_, ?_⟩
  · rw [hEq']
    exact hReal
  · have h := hNear V hm hSep hα hU hBox hCrit hMove hV hExp hReal hb'
    have hSm' : (S.L : ℝ)*B₅*(Cpf*α + nearbyCriticalLayerNorm S (constraintField S .mean V (layerData S U))) < cMove :=
      hS.symm ▸ hSm
    have hc' : (1+10*B₅)*(Cpf*α + nearbyCriticalLayerNorm S (constraintField S .mean V (layerData S U))) ≤ cb :=
      hS.symm ▸ hCb
    have hB' : 512*(B₅+Real.sqrt N*Cpf)*(Cpf*α + nearbyCriticalLayerNorm S (constraintField S .mean V (layerData S U))) ≤ 1 :=
      hS.symm ▸ hBig
    have he := h hSm' hc' hB'
    rw [← hS]
    exact he

end

end CoreLean.RetainedVariational
