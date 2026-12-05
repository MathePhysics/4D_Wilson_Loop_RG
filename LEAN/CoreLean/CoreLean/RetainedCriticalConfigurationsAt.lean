import CoreLean.RetainedCriticalConverseAt
import CoreLean.RetainedCriticalZero
import CoreLean.RetainedCriticalBounds

/-! The first physical solution, and the three critical-configuration
clauses obtained from the same two fixed points. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
  RetainedGauge RetainedVariational BlockFormDirichlet CompressedInverse Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "Ω" => (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "Rows" => (retainedLayerBonds S Ω → Mat)
local notation "𝑣[" A "]" => landauValueNorm (fun _ => 1) (-1) A
local notation "𝑛[" U ", " A "]" => landauFieldNorm U (fun _ => 1) A

set_option maxRecDepth 4096 in
/-- The first reconstructed field is real, carries the prescribed relative
average, and is critical for the actual data of the move. -/
theorem retained_critical_first_solution_at (hG : G.LieInput) (U : Cfg)
    {α₀ γ a₄ B_H C₆ ρ t β c_ap C_ap : ℝ} (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆)
    (hEst : RetainedCriticalSolutionEstimates d γ)
    (hCharts : RetainedCriticalChartsAt S G U t) (hNear : RetainedCriticalNearbyChartAt S G U t)
    (hH : ∀ ν : Rows, (∀ c, ν c ∈ G.lie) → ∀ i x,
      retainedLinearisingHpi hG Ω U (current (aC S) hG U) ν i x ∈ G.lie)
    (hH₁ : ∀ ν : Rows, (∀ c, ν c ∈ G.lie) → ∀ i x, retainedCriticalLiftOne hG U ν i x ∈ G.lie)
    (hKH : retainedFunctionalGauge hG Ω U ∘ₗ retainedLinearisingHpi hG Ω U (current (aC S) hG U) = 0)
    (hCorr : 0 < S.k →
      RetainedLandauCorrectionWithResidualAt S hG Ω U S.k c_ap C_ap
        (admissibilityRemainder (S.truncate S.k) U) (RetainedGauge.Admissible (S.truncate S.k) .mean U))
    (hβ : 0 ≤ β) (hβc : β ≤ c_ap) (hβs : (S.L : ℝ) * β ≤ (2 : ℝ)⁻¹ ^ 14)
    (hC₆ : 0 ≤ C₆)
    (hRealT : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) → 𝑣[A] < ρ →
      ∀ i x, retainedCriticalTransform d A i x ∈ G.lie)
    (hMin : RetainedCriticalSliceMinimumAt d) (b : Rows) (hb : ∀ c, b c ∈ G.lie)
    (hb₁ : B_H * retainedLinearisingLayerNorm Ω (fun _ => 1) b ≤ a₄)
    (hb₂ : d.B * retainedLinearisingLayerNorm Ω (fun _ => 1) b ≤ a₄) :
    let r := retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B
    let nb := retainedLinearisingLayerNorm Ω (fun _ => 1) b
    let A := retainedCriticalSolutionOne d b
    let W := constraintChartMove S U A
    C₆ * (γ + (B_H * nb)^2) < a₄ →
    C₆ * (γ + (B_H * nb)^2) + B_H * nb < min ρ r →
    C₆ * (γ + nb) < min β (min t (r / 4)) →
    ContinuousAt (retainedConstraintRemainder Ω U) A →
    ((∀ i x, A i x ∈ G.lie) →
      IsLocalMinOn (fun V : Cfg => (action V).re) (DataFibre S G (layerData S W)) W →
      CriticalField S hG (AverageHolo.moveC U (aC S • A))) →
    (∀ i x, A i x ∈ G.lie) ∧ retainedFunctionalGauge hG Ω U A = 0 ∧
    retainedLinearisingConstraint Ω U A = b ∧ CriticalField S hG (AverageHolo.moveC U (aC S • A)) := by
  intro r nb A W hFixedRadius hCentreRadius hSolRadius hCont hLocal
  let J := current (aC S) hG U
  let L := retainedCriticalLiftOne hG U b
  let Lₗ := retainedLieProjection hG L
  let B := retainedCriticalSliceCentre d b
  have hbC (c : retainedLayerBonds S Ω) : b c ∈ G.lieC := G.lie_subset_lieC (hb c)
  have hLL : L ∈ lieForms hG :=
    fun i x => G.lie_subset_lieC (hH₁ b hb i x)
  have hLval : Lₗ.val = L := congrArg Subtype.val (retainedLieProjection_self hG ⟨L, hLL⟩)
  have hLn : 𝑛[U, L] ≤ B_H * nb := (d.lift_bound b hbC).2
  have hLnₗ : 𝑛[U, Lₗ.val] ≤ a₄ := (congrArg (landauFieldNorm U (fun _ => 1)) hLval).trans_le (hLn.trans hb₁)
  have hFn : 𝑛[U, d.F₁ Lₗ] ≤ C₆ * (γ + (B_H * nb)^2) := by
    apply (hEst.fixed Lₗ hLnₗ).2.trans
    have h := (congrArg (landauFieldNorm U (fun _ => 1)) hLval).trans_le hLn
    exact mul_le_mul_of_nonneg_left (add_le_add_right
      (pow_le_pow_left₀ (landauFieldNorm_nonneg U _ (fun _ => zero_le_one) Lₗ.val) h 2) γ) hC₆
  have hCentreNorm : 𝑛[U, B] < min ρ r :=
    ((landauFieldNorm_add_le U _ (fun _ => zero_le_one) (d.F₁ Lₗ) L).trans (add_le_add hFn hLn)).trans_lt hCentreRadius
  have hBv : 𝑣[B] < min ρ r := (le_max_left _ _).trans_lt hCentreNorm
  have hBρ : 𝑣[B] < ρ := hBv.trans_le (min_le_left _ _)
  have hBr : 𝑣[B] ≤ r := hBv.le.trans (min_le_right _ _)
  have hInside : 𝑛[U, B - L] < a₄ := by
    change 𝑛[U, d.F₁ Lₗ + L - L] < a₄
    rw [add_sub_cancel_right]
    exact hFn.trans_lt hFixedRadius
  obtain ⟨⟨hBreal, hBq, hBgauge, _⟩, _⟩ := hMin b hb hb₁
  have hT : retainedCriticalTransform d B = A := rfl
  have hReal : ∀ i x, A i x ∈ G.lie := hRealT B hBreal hBρ
  have hGauge : retainedFunctionalGauge hG Ω U A = 0 := by
    change retainedFunctionalGauge hG Ω U
      (B - retainedLinearisingHpi hG Ω U J (d.D B)) = 0
    rw [map_sub, hBgauge]
    have hz : retainedFunctionalGauge hG Ω U (retainedLinearisingHpi hG Ω U J (d.D B)) = 0 :=
      DFunLike.congr_fun hKH (d.D B)
    rw [hz, sub_zero]
  have hConstraint : retainedLinearisingConstraint Ω U A = b := by
    have h := d.base_linearising.2.2.1
    dsimp only at h
    rw [retained_critical_moved_zero] at h
    have he := (h B (fun i x => G.lie_subset_lieC (hBreal i x)) hBr).1
    exact he.trans hBq
  have hSolNorm : 𝑛[U, A] < min β (min t (r / 4)) :=
    (hEst.reconstruction b hbC hb₂).2.trans_lt hSolRadius
  refine ⟨hReal, hGauge, hConstraint, ?_⟩
  by_cases hk : S.k = 0
  · exact retained_critical_zero_depth hG _ hk
  have hLift := retained_critical_slice_lift_of_nearby_chart d b hCharts hNear hH hKH
    (hCorr (Nat.pos_of_ne_zero hk)) hβ hβc hβs hBr hInside
    (hSolNorm.trans_le (min_le_left _ _))
    ((le_max_left _ _).trans_lt (hSolNorm.trans_le (min_le_right _ _))) hReal hGauge hConstraint hCont
  exact hLocal hReal (retained_critical_slice_local_minimum d b hb hb₁ hMin hLift)


/-- Once the first reconstruction is critical, the converse identifies it
with the second reconstruction. The bounds then apply to their common field. -/
theorem retained_critical_configurations_at (hG : G.LieInput) (U : Cfg)
    {α₀ a₄ B_H C₆ a a₅ B₅ : ℝ} (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆)
    (ha₅ : a₅ ≤ a)
    (hFirst : ∀ b : Rows, (∀ c, b c ∈ G.lie) →
      retainedLinearisingLayerNorm Ω (fun _ => 1) b ≤ a₅ →
      let A := retainedCriticalSolutionOne d b
      (∀ i x, A i x ∈ G.lie) ∧ retainedFunctionalGauge hG Ω U A = 0 ∧
      retainedLinearisingConstraint Ω U A = b ∧ CriticalField S hG (AverageHolo.moveC U (aC S • A)) ∧
      𝑛[U, A] ≤ a ∧
      𝑛[U, A] + landauValueNorm (fun _ => 1) (-3) (Ds2 (aC S) U (D1 (aC S) U A)) +
        landauValueNorm (fun _ => 1) (-3) (fun i => Lap (aC S) U (A i)) ≤
          B₅ * (α₀ + retainedLinearisingLayerNorm Ω (fun _ => 1) b))
    (hConverse : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) →
      retainedFunctionalGauge hG Ω U A = 0 → 𝑛[U, A] ≤ a →
      CriticalField S hG (AverageHolo.moveC U (aC S • A)) →
      A = retainedCriticalSolution d (retainedLinearisingConstraint Ω U A))
    (hZero : let J := current (aC S) hG U
      CriticalField S hG U → retainedFluctuationCovariance hG Ω U J J = 0 ∧
        retainedSecondProjectedGreen hG Ω U J J = 0 ∧ retainedCriticalSolution d 0 = 0) :
    RetainedCriticalConfigurationsConclusion d a₅ B₅ := by
  refine ⟨?_, ?_, hZero⟩
  · intro b hb hNb A
    let A₁ := retainedCriticalSolutionOne d b
    obtain ⟨hReal, hGauge, hQ, hCrit, hn, hBounds⟩ := hFirst b hb hNb
    have he : A₁ = A := (hConverse A₁ hReal hGauge hn hCrit).trans
      (congrArg (retainedCriticalSolution d) hQ)
    exact ⟨he.symm, he ▸ hReal, he ▸ hGauge, he ▸ hQ, he ▸ hCrit, he ▸ hBounds⟩
  · intro A hA hGauge hn hCrit
    exact hConverse A hA hGauge (hn.trans ha₅) hCrit

end

end CoreLean.WalkLocal
