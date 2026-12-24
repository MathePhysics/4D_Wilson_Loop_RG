module

public import CoreLean.RetainedMinimalOrbitAscent
public import CoreLean.RetainedMinimalOrbitConstraintData
public import CoreLean.RetainedMinimalOrbitComparison
public import CoreLean.RetainedPlaquetteFields

@[expose] public section

/-! The ascending induction on the actual truncated data fibres. -/
namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge WalkLocal
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)

/-- The physical information from the last ascent, on the exact
reference and datum used to construct the new candidate. -/
def MinimalOrbitLastMove (hG : G.LieInput) (S : SeqDom) (V : LBond S → Matˣ)
    (α Cpf a₄ B_H C₆ a₅ B₅ CJ δ : ℝ) (W : Cfg[S]) : Prop :=
  ∃ (U : Cfg[S]) (v : Fine[S] → Matˣ), RegularField S hG U α ∧ (∀ x, v x ∈ G.carrier) ∧
  ∃ d : RetainedCriticalSolutionData hG U (Cpf * α) a₄ B_H C₆,
    let V' := gaugeLayerData S V v
    let b := constraintField S .mean V' (layerData S U)
    let s := Cpf * α + nearbyCriticalLayerNorm S b
    RetainedCriticalSliceMinimumAt d ∧ RetainedCriticalComparisonAt d a₅ ∧
    (∀ c, ‖((V' c * (layerData S U c)⁻¹ : Matˣ) : Mat) - 1‖ ≤ δ) ∧
    (∀ c, b c ∈ G.lie) ∧ nearbyCriticalLayerNorm S b ≤ 480 * (S.L : ℝ) * δ ∧
    RetainedNearbyCriticalConclusion hG S U V' s B₅ CJ
      (fun b => retainedCriticalSolution d (fun c => b c.val))
      (fun b => retainedCriticalSolutionOne d (fun c => b c.val)) ∧
    W = retainedMinimalOrbitCandidate d V v

/-- The budgets of the actual nearby critical step. Each is linear in
the allowed discrepancy and reference regularity. -/
structure MinimalOrbitAscentBudget (L N : ℕ)
    (α Cpf a₅ B₅ c₄ cb CJ cData δ εOuter aV0 : ℝ) : Prop where
  initial : 6 * Real.sqrt N * εOuter ≤ aV0
  reference : (L : ℝ)^2 * α ≤ cData
  data_small : δ ≤ cData
  argument : 480 * (L : ℝ) * δ ≤ a₅
  move : (L : ℝ) * B₅ * (Cpf * α + 480 * (L : ℝ) * δ) < c₄
  current : (1 + 10 * B₅) * (Cpf * α + 480 * (L : ℝ) * δ) ≤ cb
  plaquette : 512 * (B₅ + Real.sqrt N * Cpf) * (Cpf * α + 480 * (L : ℝ) * δ) ≤ 1
  regularity : (1 + CJ) * (1 + 10 * B₅) * (Cpf * α + 480 * (L : ℝ) * δ) ≤ aV0

/-- Run the ascending induction on the real physical fields with the
point 29 improvement on each genuine data fibre. -/
theorem retained_minimal_orbit_induction (hG : G.LieInput)
    (hComplex : G.carrier ≤ G.complexified) (S : SeqDom)
    (V : LBond (S.truncate S.k) → Matˣ) {εOuter ε C₁ bLC : ℝ}
    (F : MinimalOrbitDataFamily G S S.k V εOuter ε C₁)
    {Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ cData aV0 : ℝ}
    (hεOuter : 0 ≤ εOuter) (hδ : 0 ≤ C₁ * ε) (hbLC : 0 ≤ bLC)
    (hCpf : 1 ≤ Cpf) (hB₅ : 0 ≤ B₅) (hCJ : 0 ≤ CJ)
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) :
    let α := (S.L : ℝ)^3 * (bLC * εOuter)
    let δ := C₁ * ε
    MinimalOrbitAscentBudget S.L N α Cpf a₅ B₅ c₄ cb CJ cData δ εOuter aV0 →
    (∀ m ≤ S.k, RetainedMinimalOrbitGaugeAt hG (S.truncate m) aV0) →
    (∀ m ≤ S.k, ∀ U : Cfg[S], RegularField (S.truncate m) hG U α →
      RetainedNearbyCriticalPairAt hG (S.truncate m) U α Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ) →
    (∀ m ≤ S.k, ∀ (U : Cfg[S]) (Z : LBond (S.truncate m) → Matˣ),
      (∀ c, Z c ∈ G.carrier) → 0 ≤ δ → δ ≤ cData → (S.L : ℝ)^2 * α ≤ cData →
      RegularField (S.truncate m) hG U α →
      (∀ c, ‖((layerData (S.truncate m) U c * (Z c)⁻¹ : Matˣ) : Mat) - 1‖ ≤ δ) →
      (∀ c, ‖((Z c * (layerData (S.truncate m) U c)⁻¹ : Matˣ) : Mat) - 1‖ ≤ δ) ∧
      RetainedNearbyConstraintDefined (S.truncate m) Z (layerData (S.truncate m) U) ∧
      nearbyCriticalLayerNorm (S.truncate m) (principalConstraintField (S.truncate m) Z
        (layerData (S.truncate m) U)) ≤ 480 * (S.L : ℝ) * δ) →
    (∀ m ≤ S.k, ∀ U : Cfg[S], U ∈ DataFibre (S.truncate m) G (F.data m) →
      RegularField (S.truncate m) hG U aV0 → CriticalField (S.truncate m) hG U →
      RegularField (S.truncate m) hG U (bLC * εOuter)) →
    ∀ m ≤ S.k, ∃ U : Cfg[S], U ∈ DataFibre (S.truncate m) G (F.data m) ∧
      CriticalField (S.truncate m) hG U ∧ RegularField (S.truncate m) hG U (bLC * εOuter) ∧
      (m = 0 ∨ MinimalOrbitLastMove hG (S.truncate m) (F.data m) α Cpf a₄ B_H C₆ a₅ B₅ CJ δ U) := by
  intro α δ hBudget hGauge hPair hChart hImprove m
  induction m with
  | zero =>
    intro hm
    obtain ⟨U, hMin, hCrit, _⟩ :=
      retained_minimal_orbit_initial hG S (F.data 0) (F.group 0 hm) hεOuter (F.regular 0 hm)
    have hReg := retained_regularField_mono hG (S.truncate 0) U hBudget.initial hMin.2.1
    exact ⟨U, hMin.1, hCrit, hImprove 0 hm U hMin.1 hReg hCrit, Or.inl rfl⟩
  | succ j ih =>
    intro hm
    have hj : j < S.k := Nat.lt_of_succ_le hm
    let T := S.truncate (j + 1)
    let Z := F.data (j + 1)
    obtain ⟨U, hUF, _, hUreg, _⟩ := ih hj.le
    have hReg : RegularField T hG U α :=
      minimalOrbit_regularField_next hG S j hj U (mul_nonneg hbLC hεOuter) hUreg
    obtain ⟨v, hv, _, hRatios⟩ := minimalOrbit_nearby_data S hj hRM U Z (F.data j) hδ hUF.2 (F.descent j hj)
    let Z' := gaugeLayerData T Z v
    have hZ' (c : LBond T) : Z' c ∈ G.carrier :=
      G.carrier.mul_mem (G.carrier.mul_mem (hv _) (F.group (j + 1) hm c)) (G.carrier.inv_mem (hv _))
    obtain ⟨hRatios', hDefined, hB⟩ := hChart (j + 1) hm U Z' hZ' hδ hBudget.data_small
      hBudget.reference hReg hRatios
    obtain ⟨d, _, hMin, hCompare, hMove⟩ := hPair (j + 1) hm U hReg
    let b := principalConstraintField T Z' (layerData T U)
    let s := Cpf * α + nearbyCriticalLayerNorm T b
    have hs : s ≤ Cpf * α + 480 * (S.L : ℝ) * δ := add_le_add_right hB _
    obtain ⟨hbEq, hbReal, hMoved⟩ :=
      hMove Z' hZ' hDefined (hB.trans hBudget.argument)
        ((mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (S.L : ℝ) * B₅)).trans_lt hBudget.move)
        ((mul_le_mul_of_nonneg_left hs (by positivity)).trans hBudget.current)
        ((mul_le_mul_of_nonneg_left hs (by positivity)).trans hBudget.plaquette)
    let W := retainedMinimalOrbitCandidate d Z v
    let Y := constraintChartMove T U (retainedCriticalSolution d
      (fun c => constraintField T .mean Z' (layerData T U) c.val))
    have hs' : Cpf * α + nearbyCriticalLayerNorm T (constraintField T .mean Z' (layerData T U)) = s := by
      dsimp only [s, b]
      rw [hbEq]
    have hMoved' :
        RetainedNearbyCriticalConclusion hG T U Z'
          (Cpf * α + nearbyCriticalLayerNorm T (constraintField T .mean Z' (layerData T U))) B₅ CJ
          (fun b => retainedCriticalSolution d (fun c => b c.val))
          (fun b => retainedCriticalSolutionOne d (fun c => b c.val)) := by rwa [hs']
    have hYF : Y ∈ DataFibre T G Z' := hMoved.2.2.2.2.2.2.1
    have hYC : CriticalField T hG Y := hMoved.2.2.2.2.2.1
    have hYR : RegularField T hG Y aV0 := retained_regularField_mono hG T Y
      ((mul_le_mul_of_nonneg_left hs (by positivity)).trans hBudget.regularity) hMoved.2.2.2.2.2.2.2
    have hv' (x : Fine[S]) : (v x)⁻¹ ∈ G.carrier := G.carrier.inv_mem (hv x)
    have hWF : W ∈ DataFibre T G Z := by
      change Y.gauge (fun x => (v x)⁻¹) ∈ DataFibre T G Z
      have he := DataFibre.gauge hYF hv'
      exact (gaugeLayerData_inv T Z (fun x => v x)) ▸ he
    have hWC : CriticalField T hG W := (hGauge (j + 1) hm).critical Y hYR hYC _ hv'
    have hWR : RegularField T hG W aV0 := hYR.gauge hComplex _ hv'
    refine ⟨W, hWF, hWC, hImprove (j + 1) hm W hWF hWR hWC, Or.inr ?_⟩
    refine ⟨U, v, hReg, hv, d, hMin, hCompare, hRatios', ?_, ?_, hMoved', rfl⟩
    · intro c
      exact (congrFun hbEq c) ▸ hbReal c
    · rw [← hbEq]
      exact hB

end

end CoreLean.RetainedVariational