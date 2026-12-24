module

public import CoreLean.RetainedLandauGaugeSource
public import CoreLean.RetainedLandauGaugeGreen

@[expose] public section

/-! The first-order improvement in the a priori Landau bound. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
open Blocks SFBounds WalkLocal WalkBridge
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logUnit" => (fun W : Matˣ => LogM (W : Mat))

/-- The constants in the two groups of terms of the a priori source bound. -/
def aprioriSourceCoefficients (S : SeqDom) (N : ℕ) (C_Q C_R : ℝ) : ℝ × ℝ :=
  (3 + 16 * N * C_Q * (480 * S.L),
    4 * (512 * N) + 252 * ((N : ℝ) * Real.sqrt N) + 16 * N * C_Q * C_R)

omit [NeZero N] in
/-- The nonlinear part of the order-three source stays within the
original quadratic threshold for the a priori argument. -/
theorem apriori_source_balance {α₀ α₁ α₂ C_Q C_R d : ℝ}
    (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hSmall₂ : α₂ ≤ 1)
    (hC_Q : 0 ≤ C_Q) (hC_R : 0 ≤ C_R)
    (hQuadratic : (aprioriSourceCoefficients S N C_Q C_R).2 * (α₀ + α₂) * α₂ ≤ α₀ + α₁) :
    (S.L : ℝ)^3 * (2 * α₀ + 512 * N * (3 * α₂ * d + 3 * α₂ * α₀ + α₂^3) +
        252 * ((N : ℝ) * Real.sqrt N) * α₀ * α₂ + 16 * N * C_Q * (480 * S.L * α₁ + C_R * α₂^2)) ≤
      (S.L : ℝ)^3 * (aprioriSourceCoefficients S N C_Q C_R).1 * (α₀ + α₁) +
        ((S.L : ℝ)^3 * (512 * N) * (3 * α₂)) * d := by
  let L := (S.L : ℝ)
  let C₈ := (512 : ℝ) * N
  let CΔ := 252 * ((N : ℝ) * Real.sqrt N)
  let Kq := 16 * (N : ℝ) * C_Q
  have hL : 0 ≤ L := Nat.cast_nonneg _
  have hKq : 0 ≤ Kq := by dsimp only [Kq]; positivity
  have h₈ : 0 ≤ C₈ := by dsimp only [C₈]; positivity
  have hΔ : 0 ≤ CΔ := by dsimp only [CΔ]; positivity
  have hRest :
      3 * C₈ * α₀ * α₂ + C₈ * α₂^3 + CΔ * α₀ * α₂ + Kq * (C_R * α₂^2) ≤ α₀ + α₁ := by
    have hCube : α₂^3 ≤ α₂^2 := by
      simpa only [← pow_succ,mul_one] using mul_le_mul_of_nonneg_left hSmall₂ (sq_nonneg α₂)
    have hE : (4 * C₈ + CΔ + Kq * C_R) * (α₀ + α₂) * α₂ ≤ α₀ + α₁ := hQuadratic
    have hc₁ := mul_le_mul_of_nonneg_left hCube h₈
    have hc₂ := mul_nonneg (add_nonneg h₈ (mul_nonneg hKq hC_R)) (mul_nonneg hα₀ hα₂)
    have hc₃ := mul_nonneg (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) h₈) hΔ) (sq_nonneg α₂)
    linarith only [hE,hc₁,hc₂,hc₃]
  have hst := mul_le_mul_of_nonneg_left hRest (pow_nonneg hL 3)
  have hExtras : 0 ≤ L^3 * (2 * α₁ + Kq * (480 * L) * α₀) := by positivity
  dsimp only [aprioriSourceCoefficients,Prod.fst]
  change L^3 * (2 * α₀ + C₈ * (3 * α₂ * d + 3 * α₂ * α₀ + α₂^3) +
      CΔ * α₀ * α₂ + Kq * (480 * L * α₁ + C_R * α₂^2)) ≤ _
  nlinarith only [hst,hExtras]

/-- The first-order source, with its quadratic part controlled by the input size. -/
theorem gauge_apriori_source_of_remainder_bound {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Cfg) (A : Forms)
    {α₀ α₁ α₂ C_Q C_R : ℝ} (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hSmall₀ : α₀ ≤ 1 / (48 * Real.sqrt N))
    (hSmall₂ : α₂ ≤ min 1 (1 / (48 * Real.sqrt N)))
    (hC_R : 0 ≤ C_R)
    (hQuadratic : (aprioriSourceCoefficients S N C_Q C_R).2 * (α₀ + α₂) * α₂ ≤ α₀ + α₁)
    (hA : ∀ μ x, A μ x ∈ G.lieC)
    (hU₀ : RegularField S hG U₀ α₀)
    (hMoved : RegularField S hG (AverageHolo.moveC U₀ (aC S • A)) α₀)
    (hGauge : InLandauGauge S hG ΩD U₀ A)
    (hVal : ∀ j ≤ S.k, ∀ μ x, S.ef x ∈ S.Ω j → sp S.L S.k j * ‖A μ x‖ ≤ α₂)
    (hLocal : RetainedAverageLocalBounds S U₀ C_Q)
    (hAverage : ∀ c : LBond S, c.ac * ‖relativeAverage S U₀ A c‖ ≤ 480 * S.L * α₁)
    (hRemainder : ∀ c : LBond S,
      ‖RemainderLink.Cseq S (fun _ => True) logUnit U₀ c A‖ ≤ C_R * α₂ ^ 2) :
    landauValueNorm (fun _ => 1) (-3)
        (DeltaAD S hG (fun _ => True) logUnit U₀ 1 (S.ef ⁻¹' ΩD) (aC_ne S) A) ≤
      (S.L : ℝ) ^ 3 * (aprioriSourceCoefficients S N C_Q C_R).1 * (α₀ + α₁) +
        ((S.L : ℝ) ^ 3 * (512 * N) * (3 * α₂)) * landauFieldNorm U₀ (fun _ => 1) A := by
  classical
  let w : Bp S → ℝ := fun _ => 1
  let d := landauFieldNorm U₀ w A
  have hd := landauFieldNorm_nonneg U₀ w (fun _ => zero_le_one) A
  have hDiff (j : ℕ) (hj : j ≤ S.k) (κ μ : Fin 4)
      (x : Site (SequenceAverages.N0 S)) (hx : S.ef x ∈ S.Ω j) :
      sp S.L S.k j ^ 2 * ‖Dfw (aC S) U₀ κ (A μ) x‖ ≤ d := by
    have hSpacing := regional_spacing_le hj hx
    have hSample := (gauge_field_norm_pointwise U₀ A (le_refl d) μ x).2 κ
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Lattices.sp_pos S.Lpos _).le hSpacing 2)
      (norm_nonneg _)).trans hSample
  apply landauValueNorm_le
  intro μ x
  simp only [landauSiteWeight, one_mul, neg_neg, Real.rpow_ofNat]
  refine (gauge_apriori_source_at hG hGc hconn hRM ΩD U₀ A hA hα₀ hα₂ hd
    (by positivity : 0 ≤ (480 : ℝ) * S.L * α₁) (by positivity : 0 ≤ C_R * α₂ ^ 2)
    hSmall₀ (hSmall₂.trans (min_le_right _ _)) hU₀ hMoved hGauge hVal hDiff hLocal
    hAverage hRemainder μ x).trans ?_
  exact apriori_source_balance hα₀ hα₁ hα₂ (hSmall₂.trans (min_le_left _ _))
    hLocal.nonneg hC_R hQuadratic

/-- Apply the supported inverse to the first-order source. -/
theorem gauge_apriori_first_order_of_remainder_bound {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Cfg) (A : Forms)
    {α₀ α₁ α₂ C_Q C_R δ B : ℝ} (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hSmall₀ : α₀ ≤ 1 / (48 * Real.sqrt N))
    (hSmall₂ : α₂ ≤ min 1 (1 / (48 * Real.sqrt N)))
    (hC_R : 0 ≤ C_R) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hAbsorb : B * ((S.L : ℝ) ^ 3 * (512 * N) * (3 * α₂)) ≤ 1 / 4)
    (hQuadratic : (aprioriSourceCoefficients S N C_Q C_R).2 * (α₀ + α₂) * α₂ ≤ α₀ + α₁)
    (hA : ∀ μ x, A μ x ∈ G.lieC)
    (hSupport : piF1 hG (S.ef ⁻¹' ΩD) A = A)
    (hU₀ : RegularField S hG U₀ α₀)
    (hMoved : RegularField S hG (AverageHolo.moveC U₀ (aC S • A)) α₀)
    (hGauge : InLandauGauge S hG ΩD U₀ A)
    (hVal : ∀ j ≤ S.k, ∀ μ x, S.ef x ∈ S.Ω j → sp S.L S.k j * ‖A μ x‖ ≤ α₂)
    (hLocal : RetainedAverageLocalBounds S U₀ C_Q)
    (hAverage : ∀ c : LBond S, c.ac * ‖relativeAverage S U₀ A c‖ ≤ 480 * S.L * α₁)
    (hRemainder : ∀ c : LBond S,
      ‖RemainderLink.Cseq S (fun _ => True) logUnit U₀ c A‖ ≤ C_R * α₂ ^ 2)
    (hInv : RetainedPropagatorInvertible hG ΩD U₀)
    (hGreen : RetainedGlobalGreenClaims hG ΩD U₀ δ B) :
    landauFieldNorm U₀ (fun _ => 1) A ≤
      2 * B * ((S.L : ℝ) ^ 3 * (aprioriSourceCoefficients S N C_Q C_R).1 * (α₀ + α₁)) := by
  let M := (S.L : ℝ) ^ 3 * (aprioriSourceCoefficients S N C_Q C_R).1 * (α₀ + α₁)
  have hSource := gauge_apriori_source_of_remainder_bound hG hGc hconn hRM ΩD U₀ A
    hα₀ hα₁ hα₂ hSmall₀ hSmall₂ hC_R hQuadratic hA hU₀ hMoved hGauge hVal hLocal hAverage hRemainder
  have hM : 0 ≤ M := by
    dsimp only [M, aprioriSourceCoefficients, Prod.fst]
    positivity [hLocal.nonneg]
  exact gauge_field_norm_of_source hG hGreen hInv hδ hB hM hAbsorb A hSupport hSource

end

end CoreLean.RetainedGauge
