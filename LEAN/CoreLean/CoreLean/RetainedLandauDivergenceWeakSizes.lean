import CoreLean.RetainedLandauDivergenceVertexBounds

/-! Weighted normalization of the two quantitative weak vertex estimates. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators SFBounds PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "TwoForms" => Form2 N (SequenceAverages.N0 S)
local notation "spacing[" x "]" => vectorBlockSpacing S x

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2900000 in
-- The scalar Green operator reads the value source only after its support compression.
/-- Convert the local weak-vertex estimates to the two quantitative
weighted source bounds used by the scalar response. The order-minus-four
source only uses its envelope on the retained domain. -/
theorem retained_landau_weak_source_sizes_of_envelopes {G : GaugeGroup N} (hG : G.LieInput)
    (D : Set Fine) (V : Config N (SequenceAverages.N0 S)) (A : Forms)
    (K : TwoForms) (ψ : Scalars) (p : Forms) (lam : Scalars) (w : Bp S → ℝ)
    (hw : ∀ y, 0 < w y) {EL Bg LR γ n : ℝ}
    (hEL : 1 ≤ EL) (hBg : 0 ≤ Bg) (hLR : 0 ≤ LR) (hγ : 0 ≤ γ) (hn : 0 ≤ n) :
    let P (x : Fine) := EL * γ * spacing[x]⁻¹^3
    let Kb (x : Fine) := EL * γ * spacing[x]⁻¹^2
    let Ψ (x : Fine) := Kb x
    let Z (x : Fine) := n / landauSiteWeight w x
    let ΛA (x : Fine) := EL * Z x * spacing[x]⁻¹
    let Λ₀ (x : Fine) := EL * Bg * LR * Z x
    let Λ₁ (x : Fine) := Λ₀ x * spacing[x]⁻¹
    let ΛdA (x : Fine) := EL * Z x * spacing[x]⁻¹^2
    let ΛR (x : Fine) := EL * LR * Z x * spacing[x]⁻¹^2
    let Φ (x : Fine) := EL * spacing[x]⁻¹^2
    let W (x : Fine) (gradSize lapSize φ : ℝ) :=
      VWHyp (aC S) V A lam K ψ p x (P x) (Kb x) (Ψ x) (ΛA x) (Λ₀ x) (Λ₁ x) gradSize lapSize φ
    let Θ := EL^3 * (1 + Bg) * (1 + LR)
    (∀ x, ∃ gradSize lapSize φ, W x gradSize lapSize φ) →
    (∀ x ∈ D, W x (ΛdA x) (ΛR x) (Φ x)) →
    (∀ x ∈ D, k0V (aC S) V A lam K ψ p x ∈ G.lieC) →
    landauValueNorm w (-3) (kV (aC S) V A lam K ψ p) ≤ 3 * 400 * Θ * γ * n ∧
    landauValueNorm w (-4) (fun (_ : Unit) => piF0 hG D (k0V (aC S) V A lam K ψ p)) ≤
      3 * 400 * Θ * γ * n := by
  intro P Kb Ψ Z ΛA Λ₀ Λ₁ ΛdA ΛR Φ W Θ hGrad hValue hLie
  have hEL' : 0 ≤ EL := le_trans zero_le_one hEL
  have hΘ : 0 ≤ Θ := by dsimp only [Θ]; positivity
  have hZ (x : Fine) : 0 ≤ Z x := div_nonneg hn (hw _).le
  have hη : ‖aC S‖ = a0 S := by
    change ‖(a0 S : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_of_nonneg (a0_pos S).le]
  have hFact (x : Fine) : a0 S ≤ spacing[x] := by
    unfold vectorBlockSpacing
    have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    exact le_mul_of_one_le_right (a0_pos S).le (one_le_pow₀ hL)
  have hOne (x : Fine) : spacing[x]^3 *
      (P x * (a0 S * ΛA x + Λ₀ x) + (Kb x + Ψ x) * (ΛA x + Λ₁ x)) ≤
        3 * Θ * γ * Z x := by
    have hx := (vectorBlockSpacing_pos S x).le
    have hz := hZ x
    have h := LandauConstants.vertex_sizes_one (EL := EL) (Bg := Bg) (LR := LR)
      (γ := γ) (n := Z x) (a := spacing[x]) (a₀ := a0 S)
      (pS := P x) (KS := Kb x) (ψS := Ψ x) (AS := ΛA x) (lS := Λ₀ x) (dlS := Λ₁ x)
      hEL hBg hLR hγ (hZ x) (vectorBlockSpacing_pos S x) (a0_pos S).le (hFact x)
      le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    exact h (by dsimp only [P]; positivity) (by dsimp only [Kb]; positivity)
      (by dsimp only [Ψ, Kb]; positivity) (by dsimp only [ΛA]; positivity)
      (by dsimp only [Λ₀]; positivity) (by dsimp only [Λ₁, Λ₀]; positivity)
  have hZero (x : Fine) : spacing[x]^4 *
      (P x * (ΛA x + Λ₁ x) + (Kb x + Ψ x) * (ΛdA x + ΛR x + Φ x * Λ₀ x)) ≤
        3 * Θ * γ * Z x := by
    have hx := (vectorBlockSpacing_pos S x).le
    have hz := hZ x
    have h := LandauConstants.vertex_sizes_zero (EL := EL) (Bg := Bg) (LR := LR)
      (γ := γ) (n := Z x) (a := spacing[x]) (pS := P x) (KS := Kb x) (ψS := Ψ x)
      (AS := ΛA x) (dAS := ΛdA x) (RS := ΛR x) (lS := Λ₀ x) (dlS := Λ₁ x) (FS := Φ x)
      hEL hBg hLR hγ (hZ x) (vectorBlockSpacing_pos S x)
      le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    exact h (by dsimp only [P]; positivity) (by dsimp only [Kb]; positivity)
      (by dsimp only [Ψ, Kb]; positivity) (by dsimp only [ΛA]; positivity)
      (by dsimp only [ΛdA]; positivity) (by dsimp only [ΛR]; positivity)
      (by dsimp only [Λ₀]; positivity) (by dsimp only [Λ₁, Λ₀]; positivity)
      (by dsimp only [Φ]; positivity)
  have hScale (x : Fine) : landauSiteWeight w x * Z x = n := by
    dsimp only [Z]
    rw [mul_comm, div_mul_cancel₀ _ (show landauSiteWeight w x ≠ 0 from (hw _).ne')]
  constructor
  · apply landauValueNorm_le
    intro i x
    obtain ⟨gradSize, lapSize, φ, hW⟩ := hGrad x
    have h := kV_bound hW i
    have hwx : 0 ≤ landauSiteWeight w x := (hw _).le
    have hax := (vectorBlockSpacing_pos S x).le
    rw [hη] at h
    rw [show -(-3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    calc
      _ ≤ landauSiteWeight w x * spacing[x]^3 *
          (400 * (P x * (a0 S * ΛA x + Λ₀ x) + (Kb x + Ψ x) * (ΛA x + Λ₁ x))) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ landauSiteWeight w x * (400 * (3 * Θ * γ * Z x)) := by
        have hb := mul_le_mul_of_nonneg_left (hOne x) (by norm_num : (0 : ℝ) ≤ 400)
        have hc := mul_le_mul_of_nonneg_left hb hwx
        convert hc using 1 <;> ring
      _ = _ := by rw [show landauSiteWeight w x * (400 * (3 * Θ * γ * Z x)) =
        3 * 400 * Θ * γ * (landauSiteWeight w x * Z x) by ring, hScale]
  · apply landauValueNorm_le
    intro i x
    have hwx : 0 ≤ landauSiteWeight w x := (hw _).le
    have hax := (vectorBlockSpacing_pos S x).le
    rw [show -(-4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
    by_cases hx : x ∈ D
    · have h := k0V_bound (hValue x hx) (by dsimp only [Φ]; positivity)
      have he : piF0 hG D (k0V (aC S) V A lam K ψ p) x =
          k0V (aC S) V A lam K ψ p x := by
        simp only [piF0, LinearMap.coe_mk, AddHom.coe_mk, Set.indicator_of_mem hx]
        exact RelativeAverage.piProj_self hG (hLie x hx)
      rw [he]
      calc
        _ ≤ landauSiteWeight w x * spacing[x]^4 *
            (400 * (P x * (ΛA x + Λ₁ x) + (Kb x + Ψ x) * (ΛdA x + ΛR x + Φ x * Λ₀ x))) :=
          mul_le_mul_of_nonneg_left h (by positivity)
        _ ≤ landauSiteWeight w x * (400 * (3 * Θ * γ * Z x)) := by
          have hb := mul_le_mul_of_nonneg_left (hZero x) (by norm_num : (0 : ℝ) ≤ 400)
          have hc := mul_le_mul_of_nonneg_left hb hwx
          convert hc using 1 <;> ring
        _ = _ := by rw [show landauSiteWeight w x * (400 * (3 * Θ * γ * Z x)) =
          3 * 400 * Θ * γ * (landauSiteWeight w x * Z x) by ring, hScale]
    · have he : piF0 hG D (k0V (aC S) V A lam K ψ p) x = 0 := by simp [piF0, hx]
      rw [he, norm_zero, mul_zero]
      positivity

end

end CoreLean.WalkLocal
