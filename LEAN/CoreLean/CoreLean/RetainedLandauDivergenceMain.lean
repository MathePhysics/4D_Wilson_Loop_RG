module

public import CoreLean.RetainedLandauDivergenceConclusion
public import CoreLean.RetainedLandauDivergenceSetup
public import CoreLean.WalkBlockInvSum

@[expose] public section

/-! The divergence-form Landau proposition under the propagator hypotheses. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators SFBounds SmallFieldBlocks
  PairConcrete CompressedInverse Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
-- Compare uniform summability and separation constants before dispatching all three clauses.
/-- The supported divergence-form Landau correction contracts in every
manuscript weight, and its small inverse has the claimed series and
analytic dependence on the three current components. -/
theorem retained_landau_divergence {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    {L : ℕ} (hL : 3 ≤ L) {β r B₀ Bβ B'₀ B'β : ℝ}
    (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'₀ : 0 ≤ B'₀) :
    RetainedLandauDivergenceTheorem hG L β r B₀ Bβ B'₀ B'β := by
  intro hβ hβ₁ hr
  obtain ⟨a, ha, hSetup⟩ := retained_landau_divergence_setup_of_wide_regular G hG hGc hconn hL
  let c := 2 ^ 21 * (L : ℝ) ^ 8 * Real.exp (2 * (1 * (r / 4))) * (1 * (r / 4))⁻¹ ^ 4
  let Z := 2 ^ 15 * (L : ℝ)^2
  let Bg := (L : ℝ)^(4 : ℝ) * B₀ * c
  let Bh := (L : ℝ)^(4 : ℝ) * max (768 * Bβ * (1 + Z)) (2 * B'₀) * c * (2 * (1 + 2 * Z))
  let Bph := ((48 + 288 * (L : ℝ)) * ((L : ℝ)^2 * Real.exp ((r / 8) * (16 * L))) *
      ((L : ℝ)^(4 : ℝ) * Bβ * (1 + Z) * c)) / 4
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  refine ⟨a, ha, Bg, Bh, Bph, ?_, ?_, ?_, ?_⟩
  · dsimp only [Bg]; positivity
  · dsimp only [Bh, Z]; positivity
  · dsimp only [Bph, Z]; positivity
  intro EL LR Θ CV Cψ CK S hSL hR hM hRM ΩD hWide U α₀ hα₀ hU hRegU
    X hX α₁ hα₁ hαs hRegX hSmall hProp V D F hPlaq K ψ p γ hγ hAnti hKLie hψLie hpLie
    hK hψ hp J d
  subst L
  obtain ⟨hSize, hV, hTrans, hQ⟩ := hSetup S rfl hR hM ΩD hWide
    U α₀ hα₀ hU hRegU X hX α₁ hα₁ hαs hRegX hSmall
  let RM := ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  have hRate : 4 * Real.log S.L ≤ (r / 8) * RM := by
    have h := (max_le_iff.mp (max_le_iff.mp hRM).2).1
    calc
      _ = (r / 8) * (32 * r⁻¹ * Real.log S.L) := by field_simp [hr.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  have hR1 : S.toContSeq.r1 1 (r / 4) ≤ RM := by
    have he : S.toContSeq.r1 1 (r / 4) = S.toContSeq.r1 (1 / 2) (r / 2) := by
      unfold Summation.ContSeq.r1
      rw [show (1 : ℝ) * (r / 4) = (1 / 2) * (r / 2) by ring]
    exact he.le.trans (max_le_iff.mp hRM).1
  have hSum (y : Bp S) : (∑ p : Bp S, Real.exp (-((r / 2 - 2 * (r / 8)) * dB S y p))) ≤ c := by
    rw [show r / 2 - 2 * (r / 8) = r / 4 by ring]
    exact sum_dB_le S (by positivity) hR1 y
  exact retained_landau_divergence_of_physical_bounds hG X hU hr hα₁ hαs hβ.le hβ₁.le
    hγ hWide hRegX hRate hSize hB₀ hBβ hB'₀ hc hSum K ψ p hAnti hKLie hψLie hpLie
    hProp hV hTrans hQ hPlaq hK hψ hp

end

end CoreLean.WalkLocal
