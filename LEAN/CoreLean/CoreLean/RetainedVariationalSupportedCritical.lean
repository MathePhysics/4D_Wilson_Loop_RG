module

public import CoreLean.RetainedVariationalSupportedKernel
public import CoreLean.RetainedVariationalMinimum
public import CoreLean.RetainedCriticalCurrentBound
public import CoreLean.RetainedLandauOperatorsReal

@[expose] public section

/-! Criticality and the strict-margin minimum principle on the physical support. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex LatticePaths BlockFormDirichlet
  ConcretePairing PairConcrete RetainedGauge WalkLocal Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)

/-- Stationarity of the supported action along real curves in the physical data fibre. -/
def StationaryInSupportedDataFibre (S : SeqDom) (G : GaugeGroup N)
    (W : Set Fine[S]) (U : SupportedConfig S W N) : Prop :=
  ∀ (Γ : ℝ → SupportedConfig S W N), Γ 0 = U →
    (∀ b, ContDiffAt ℝ 1 (fun t => (Γ t b : Mat)) 0) →
    (∀ᶠ t in 𝓝 0, (∀ b, Γ t b ∈ G.carrier) ∧
      Γ t ∈ SupportedDataFibre S W (layerData S (supportedConfigValue S W U))) →
    deriv (fun t => supportAction S W (Γ t)) 0 = 0

/-- The supported criticality equivalence and minimum principle of Lemma
`lem:critical` for a uniform small-plaquette threshold. -/
def RetainedSupportedCriticalTheorem {G : GaugeGroup N} (hG : G.LieInput) (L : ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ (S : SeqDom), S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (W : Set Fine[S]), SupportCollar S W → ∀ (U : SupportedConfig S W N),
    (∀ b, U b ∈ G.carrier) → ∀ β : ℝ, 0 ≤ β → β ≤ δ → SupportedChartPlaquettes S W U β →
    (SupportedCriticalField S hG W U ↔ StationaryInSupportedDataFibre S G W U) ∧
    ∀ (α : ℝ) (V : LBond S → GLN), β < α → SupportedRegularField S hG W U β →
      SupportedMinimalField S hG W α V U → SupportedCriticalField S hG W U

omit [NeZero N] in
private theorem supported_kernel_variation {G : GaugeGroup N} {hG : G.LieInput}
    {S : SeqDom} {W : Set Fine[S]} {U : SupportedConfig S W N} {ε : ℝ}
    (hε : 0 < ε) (hChart : SupportedConstraintChart hG S W U ε)
    (hTangents : SupportedConstraintTangents hG S W U)
    (A : Forms[S]) (hA : IsSupportedRealForm S G W A)
    (hQ : ∀ c ∈ retainedLayerBonds S (S.ef '' W),
      Qseq S (fun _ => True) (fun V : GLN => LogM (V : Mat))
        (supportedConfigValue S W U) A c = 0) :
    ∃ Γ : ℝ → SupportedConfig S W N, Γ 0 = U ∧
      (∀ b, AnalyticAt ℝ (fun t => (Γ t b : Mat)) 0) ∧
      (∀ᶠ t in 𝓝 0, (∀ b, Γ t b ∈ G.carrier) ∧
        Γ t ∈ SupportedDataFibre S W (layerData S (supportedConfigValue S W U))) ∧
      HasDerivAt (fun t => supportAction S W (Γ t))
        (pairForm1 (aC S) A (supportCurrent S hG W (supportedConfigValue S W U))).re 0 := by
  obtain ⟨γ, hγ₀, hγ, _, _, hγF, hγD⟩ := hTangents.kernel_curve A hA hQ
  let Γ (t : ℝ) := restrictSupport S W (constraintChartMove S (supportedConfigValue S W U) (γ t))
  have hΓ₀ : Γ 0 = U := by
    dsimp only [Γ]
    rw [hγ₀]
    exact hChart.move_zero
  have hZero : IsSupportedRealForm S G W (0 : Forms[S]) :=
    ⟨fun _ _ => G.zero_mem_lie, fun _ _ _ => rfl⟩
  have hSize (μ : Fin 4) (x : Fine[S]) : vectorBlockSpacing S x * ‖(0 : Forms[S]) μ x‖ < ε := by
    simpa only [Pi.zero_apply, norm_zero, mul_zero] using hε
  have hMove := (hChart.representative 0 hZero hSize).2.2.2.2.2.1
  have hΓ (b : supportBondSet S W) : AnalyticAt ℝ (fun t => (Γ t b : Mat)) 0 := by
    have hb := (hMove b).restrictScalars (𝕜 := ℝ)
    rw [← hγ₀] at hb
    exact hb.comp hγ
  exact ⟨Γ, hΓ₀, hΓ, hγF, hγD⟩

private theorem support_pairing_im_zero {G : GaugeGroup N} (hG : G.LieInput)
    (S : SeqDom) (W : Set Fine[S]) (U : SupportedConfig S W N)
    (hU : ∀ b, U b ∈ G.carrier) (A : Forms[S]) (hA : IsSupportedRealForm S G W A) :
    (pairForm1 (aC S) A (supportCurrent S hG W (supportedConfigValue S W U))).im = 0 :=
  retained_pair_hermitian_im _ _ (fun μ x => (hA.1 μ x).1)
    (fun μ x => (supportCurrent_mem_lie hG W _ (supportedConfigValue_isGField S G W U hU) μ x).1)

private theorem supported_critical_of_chart {G : GaugeGroup N} (hG : G.LieInput)
    (S : SeqDom) (W : Set Fine[S]) (U : SupportedConfig S W N)
    (hU : ∀ b, U b ∈ G.carrier) {ε : ℝ} (hε : 0 < ε)
    (hChart : SupportedConstraintChart hG S W U ε)
    (hTangents : SupportedConstraintTangents hG S W U) :
    (SupportedCriticalField S hG W U ↔ StationaryInSupportedDataFibre S G W U) ∧
    ∀ (α β : ℝ) (V : LBond S → GLN), β < α → SupportedRegularField S hG W U β →
      SupportedMinimalField S hG W α V U → SupportedCriticalField S hG W U := by
  constructor
  · constructor
    · intro hCritical Γ hΓ₀ hΓ hΓF
      obtain ⟨A, hA, hQ, hD⟩ :=
        hChart.stationarity Γ hΓ₀ (fun b => (hΓ b).differentiableAt (by decide)) hΓF
      rw [hD.deriv, hCritical A hA.1 hA.2 hQ, Complex.zero_re]
    · intro hStationary A hAReal hASupport hQ
      have hA : IsSupportedRealForm S G W A := ⟨hAReal, hASupport⟩
      obtain ⟨Γ, hΓ₀, hΓ, hΓF, hD⟩ := supported_kernel_variation hε hChart hTangents A hA hQ
      have hRe := hD.deriv.symm.trans (hStationary Γ hΓ₀ (fun b => (hΓ b).contDiffAt) hΓF)
      exact Complex.ext hRe (support_pairing_im_zero hG S W U hU A hA)
  · intro α β V hβα hRegular hMin A hAReal hASupport hQ
    have hA : IsSupportedRealForm S G W A := ⟨hAReal, hASupport⟩
    obtain ⟨Γ, hΓ₀, hΓ, hΓF, hD⟩ := supported_kernel_variation hε hChart hTangents A hA hQ
    let Γ₀ (t : ℝ) := supportedConfigValue S W (Γ t)
    classical
    have hCont : ContinuousAt Γ₀ 0 := continuousAt_config_of_entries S Γ₀ fun μ x => by
      by_cases hb : (μ, x) ∈ supportBondSet S W
      · simpa only [Γ₀, supportedConfigValue, dite_eq_left hb] using (hΓ ⟨(μ, x), hb⟩).continuousAt
      · simp only [Γ₀, supportedConfigValue, dite_eq_right hb]
        exact continuousAt_const
    have hΓ₀U : Γ₀ 0 = supportedConfigValue S W U := congrArg (supportedConfigValue S W) hΓ₀
    have hR := eventually_baseFieldBounds_of_margin S hG W _ hRegular.2 hβα Γ₀ hΓ₀U hCont
    have hLocalMin : IsLocalMin (fun t => supportAction S W (Γ t)) 0 := by
      filter_upwards [hΓF, hR] with t ht hRt
      have hV : Γ t ∈ SupportedDataFibre S W V := fun c hc =>
        (ht.2 c hc).trans (hMin.1 c hc)
      change supportAction S W (Γ 0) ≤ supportAction S W (Γ t)
      rw [hΓ₀]
      exact hMin.2.2 (Γ t) hV ⟨ht.1, hRt⟩
    exact Complex.ext (hLocalMin.hasDerivAt_eq_zero hD)
      (support_pairing_im_zero hG S W U hU A hA)

/-- The support chart supplies the two first-variation directions and the strict-margin
minimum implication on the same small-plaquette neighbourhood. -/
theorem retained_critical_supported_of_constraint_chart {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (L : ℕ) (hL : 3 ≤ L)
    (hConstraintChart : RetainedSupportedConstraintChartTheorem hG hGc L hL) :
    RetainedSupportedCriticalTheorem hG L := by
  obtain ⟨ε, εb, hε, hεb, _, _, hChart⟩ := hConstraintChart
  have hLpos : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨min εb (ε / (L : ℝ)^2), lt_min hεb (div_pos hε (pow_pos hLpos 2)), ?_⟩
  intro S hSL hRM W hW U hU β hβ hβδ hP
  have hRM₂ : 2 * S.L ≤ S.R * S.L ^ S.mM :=
    (Nat.mul_le_mul_right S.L (by decide : 2 ≤ 4)).trans hRM
  have hSmall : (S.L : ℝ)^2 * β ≤ ε := by
    rw [hSL, mul_comm]
    exact (le_div_iff₀ (pow_pos hLpos 2)).mp (hβδ.trans (min_le_right _ _))
  obtain ⟨hC, hT⟩ := hChart S hSL hRM₂ W hW U hU β hβ hSmall hP
  have hFixed := supported_critical_of_chart hG S W U hU hε hC
    (hT hRM (hβδ.trans (min_le_left _ _)))
  exact ⟨hFixed.1, fun α V => hFixed.2 α β V⟩

/-- The supported criticality equivalence and strict-margin minimum implication
from the physical plaquette and support conditions. -/
theorem retained_critical_supported {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN)) (L : ℕ) (hL : 3 ≤ L) :
    RetainedSupportedCriticalTheorem hG L :=
  retained_critical_supported_of_constraint_chart hG hGc L hL
    (retained_supported_constraint_chart_theorem hG hGc hconn L hL)

end

end CoreLean.RetainedVariational
