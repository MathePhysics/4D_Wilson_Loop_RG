import CoreLean.PairDirichletG1

/-! Bounds on the correction coefficients independent of the domain sequence. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom

noncomputable section

/-- The first-order coefficient with the common upper bounds for the
weight rate, relative-field size and logarithmic change of spacing. -/
def retainedLandauFirstOrderMajorant (L : ℕ) (ρ C B₀ Bβ B'₀ c : ℝ) : ℝ :=
  let B := (L : ℝ)^ (4 : ℝ) * B₀ * c
  let D := 4 * C * (L : ℝ)^2 * Real.exp ((2 + ρ) * (L + 4))
  let F := 1 + B * (1 + B) * D
  let K := 24 * F
  let Z := 2 ^ 15 * (L : ℝ)^2
  let Bcut := (1 + C * Z) * (L : ℝ)^2 + 1 * C^2 * (L : ℝ)^3
  let H := (L : ℝ)^ (4 : ℝ) * (Bβ * (1 + Z)) * c
  let Kψ := (1 + 12 * (L : ℝ)) *
    (Real.exp (ρ * (8 * L + 2)) * Bcut * (B * K + B^2 * (K + K)) + H * K)
  let Kv := (L : ℝ)^ (4 : ℝ) * (768 * Bβ * (1 + Z)) * c
  let Kd := (L : ℝ)^ (4 : ℝ) * (2 * B'₀) * c
  (B * (6 * F) + max Kv Kd * Kψ) / 2

/-- The forward gauge-projection bound with the largest allowed weight rate. -/
def retainedLandauGaugeValueMajorant (L : ℕ) (ρ B C : ℝ) : ℝ :=
  1 + B * (1 + B) * (4 * C * (L : ℝ)^2 * Real.exp ((2 + ρ) * (L + 4)))

/-- The adjoint gauge-projection bound with the largest allowed weight rate. -/
def retainedLandauGaugeGreenMajorant (L : ℕ) (ρ B C Bβ B'₀ c : ℝ) : ℝ :=
  let Z := 2 ^ 15 * (L : ℝ)^2
  let Bcut := (1 + C * Z) * (L : ℝ)^2 + C^2 * (L : ℝ)^3
  let H := (L : ℝ)^ (4 : ℝ) * (Bβ * (1 + Z)) * c
  let Kψ := (1 + 12 * (L : ℝ)) * (Real.exp (ρ * (8 * L + 2)) * Bcut * B^2 + H)
  let Cg := (L : ℝ)^ (4 : ℝ) * max (768 * Bβ * (1 + Z)) (2 * B'₀) * c
  B + Cg * Kψ

set_option maxHeartbeats 1800000 in
-- Compare the positive factors in the checked first-order coefficient.
/-- The checked first-order coefficient is bounded uniformly over the allowed weights. -/
theorem dirichletFirstOrderCoefficient_le_landau_majorant (S : SeqDom)
    {σ ρ α C B₀ Bβ B'₀ c : ℝ} (hσρ : σ ≤ ρ) (hα : 0 ≤ α) (hα' : α ≤ 1)
    (hC : 0 ≤ C) (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'₀ : 0 ≤ B'₀) (hc : 0 ≤ c)
    (hE : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ 1) :
    dirichletFirstOrderCoefficient S σ α C B₀ Bβ B'₀ c ≤
      retainedLandauFirstOrderMajorant S.L ρ C B₀ Bβ B'₀ c := by
  unfold dirichletFirstOrderCoefficient retainedLandauFirstOrderMajorant
  dsimp only
  conv_rhs => rw [← mul_one (12 * (S.L : ℝ))]
  gcongr <;> first | linarith | positivity

set_option maxHeartbeats 1800000 in
-- The full coefficient has one copy of each projected quadratic order.
/-- A uniform upper bound for the full correction coefficient when the
transposed current bound is a fixed multiple of the original current bound. -/
theorem dirichletG1ContractionCoefficient_le_landau_majorant (S : SeqDom) (N : ℕ)
    {σ ρ α C B₀ Bβ B'₀ c K γ γ₂ H : ℝ} (hσρ : σ ≤ ρ) (hα : 0 ≤ α) (hα' : α ≤ 1)
    (hC : 0 ≤ C) (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'₀ : 0 ≤ B'₀) (hc : 0 ≤ c)
    (hK : 0 ≤ K) (hγ : 0 ≤ γ) (hγ₂ : 0 ≤ γ₂) (hH : 0 ≤ H) (hγH : γ₂ ≤ H * γ)
    (hE : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ 1) :
    let B := (S.L : ℝ)^ (4 : ℝ) * B₀ * c
    let Aπ := retainedLandauFirstOrderMajorant S.L ρ C B₀ Bβ B'₀ c
    let AP := retainedLandauGaugeValueMajorant S.L ρ B C
    let AT := retainedLandauGaugeGreenMajorant S.L ρ B C Bβ B'₀ c
    dirichletG1ContractionCoefficient S N σ α C B₀ Bβ B'₀ c K γ γ₂ ≤
      (Aπ + AT * (Real.sqrt N * (48 * (N : ℝ) * K * averagingWeightLoss S ρ ^ 2 * H) * AP)) * γ := by
  intro B Aπ AP AT
  let Z := 2 ^ 15 * (S.L : ℝ)^2
  let Bcut := (1 + C * Z) * (S.L : ℝ)^2 + C^2 * (S.L : ℝ)^3
  let Hβ := (S.L : ℝ)^ (4 : ℝ) * (Bβ * (1 + Z)) * c
  let Gβ := (S.L : ℝ)^ (4 : ℝ) * max (768 * Bβ * (1 + Z)) (2 * B'₀) * c
  let CP := 1 + B * (1 + B) * (4 * C * (S.L : ℝ)^2 *
    Real.exp ((2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) + σ) * (S.L + 4)))
  let CT := B + Gβ * ((1 + 12 * (S.L : ℝ) * α) * (Real.exp (σ * (8 * S.L + 2)) * Bcut * B^2 + Hβ))
  have hP : CP ≤ AP := by
    dsimp only [CP, AP, retainedLandauGaugeValueMajorant]
    gcongr <;> first | linarith | positivity
  have hT : CT ≤ AT := by
    dsimp only [CT, AT, retainedLandauGaugeGreenMajorant, Gβ, Hβ, Bcut, Z]
    conv_rhs => rw [← mul_one (12 * (S.L : ℝ))]
    gcongr <;> positivity
  have hLoss : averagingWeightLoss S σ ≤ averagingWeightLoss S ρ := by
    unfold averagingWeightLoss
    gcongr <;> positivity
  have hπ := dirichletFirstOrderCoefficient_le_landau_majorant S hσρ hα hα' hC hB₀ hBβ hB'₀ hc hE
  have hAT : 0 ≤ AT := by dsimp only [AT, retainedLandauGaugeGreenMajorant, B]; positivity
  have hLoss₀ : 0 ≤ averagingWeightLoss S σ := by unfold averagingWeightLoss; positivity
  change dirichletFirstOrderCoefficient S σ α C B₀ Bβ B'₀ c * γ +
    CT * (Real.sqrt N * (48 * (N : ℝ) * K * averagingWeightLoss S σ ^ 2 * γ₂) * CP) ≤ _
  calc
    _ ≤ Aπ * γ + AT * (Real.sqrt N * (48 * (N : ℝ) * K * averagingWeightLoss S ρ ^ 2 * (H * γ)) * AP) := by
      gcongr <;> first | assumption | positivity
    _ = _ := by ring

end

end CoreLean.WalkLocal
