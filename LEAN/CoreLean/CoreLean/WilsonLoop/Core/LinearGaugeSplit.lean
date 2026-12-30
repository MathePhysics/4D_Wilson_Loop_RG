module

public import CoreLean.WilsonLoop.Core.LinearGaugeField
public import CoreLean.WilsonLoop.Core.NearPairExpansion

/-!
# A gradient, an affine field, and a remainder

Core (`BALABAN_CORE.tex`), the proof of `lem:cell-smooth`, "The affine part": a field `B` on a ball about `x₀` which vanishes at `x₀`, and whose first differences at a site and at `x₀` are close, is the sum of a gradient `∂λ`, of the affine field `L^{F̂}` of the constant curvature `F̂_{κν} = ∇_κB_ν(x₀) - ∇_νB_κ(x₀)`, and of a remainder which is small of a higher order.

* `quadraticForm`, `flatGradient_quadraticForm`: the function `λ` and its gradient.
* `curvatureAt`: the curvature `F̂`; `affineRemainder`: the remainder on a set of bonds; `sum_affine_eq`: the decomposition.
* `affineDefect_step`, `norm_affineDefect_le`: the differences of the remainder and its bound.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedSmallField Blocks LatticePaths Transports _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The difference `∇_κB_ν(x₀)`. -/
def slopeAt (a : ℝ) (x₀ : Site n) (B : Form1 N n) (κ ν : Fin 4) : Mat := (a : ℂ)⁻¹ • (B ν (x₀ + unit n κ) - B ν x₀)

/-- **The constant curvature** `F̂_{κν} = ∇_κB_ν(x₀) - ∇_νB_κ(x₀)`. -/
def curvatureAt (a : ℝ) (x₀ : Site n) (B : Form1 N n) (κ ν : Fin 4) : Mat := slopeAt a x₀ B κ ν - slopeAt a x₀ B ν κ

/-- **The function `λ`** whose gradient is the symmetric part of the affine field with the slopes `S`: `λ(x) = ½ Σ_{κν} S_{κν}ξ_κξ_ν - ½ a Σ_ν S_{νν}ξ_ν`, `ξ = x - x₀`. -/
def quadraticForm (a : ℝ) (x₀ : Site n) (S : Fin 4 → Fin 4 → Mat) : Form0 N n := fun x ↦
  (∑ κ, ∑ ν, ((a ^ 2 * crdAt x₀ x κ * crdAt x₀ x ν / 2 : ℝ) : ℂ) • S κ ν) - ∑ ν, ((a ^ 2 * crdAt x₀ x ν / 2 : ℝ) : ℂ) • S ν ν

variable {a : ℝ} {x₀ x : Site n} {D : ℕ} {B : Form1 N n}

/-- **The gradient of `λ`** for symmetric slopes. -/
theorem flatGradient_quadraticForm (ha : 0 < a) (hD : 2 * (D + 1) < n) {T : Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ} (hT : ∀ κ ν, T κ ν = T ν κ) {μ : Fin 4} (hx : d1 x₀ x ≤ D) (hx' : d1 x₀ (x + unit n μ) ≤ D) :
    flatGradient (a : ℂ) (quadraticForm a x₀ T) μ x = ∑ κ, ((a * crdAt x₀ x κ : ℝ) : ℂ) • T κ μ := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hstep : ∀ κ, (crdAt x₀ (x + unit n μ) κ : ℝ) = crdAt x₀ x κ + if κ = μ then 1 else 0 := fun κ ↦ by
    rw [(linChart_crdAt (W := {x | d1 x₀ x ≤ D}) hD fun _ h ↦ h).step μ x ⟨hx, hx'⟩, Pi.add_apply, Pi.single_apply]
    push_cast
    rfl
  obtain ⟨c, hc⟩ : ∃ c : Fin 4 → ℝ, c = fun κ ↦ (crdAt x₀ x κ : ℝ) := ⟨_, rfl⟩
  have hc' : ∀ κ, (crdAt x₀ x κ : ℝ) = c κ := fun κ ↦ by rw [hc]
  unfold flatGradient quadraticForm
  simp only [hstep, hc']
  have e1 : ∀ κ ν, ((a ^ 2 * (c κ + if κ = μ then 1 else 0) * (c ν + if ν = μ then 1 else 0) / 2 : ℝ) : ℂ) • T κ ν =
      ((a ^ 2 * c κ * c ν / 2 : ℝ) : ℂ) • T κ ν + (if ν = μ then ((a ^ 2 * c κ / 2 : ℝ) : ℂ) • T κ ν else 0) + (if κ = μ then ((a ^ 2 * c ν / 2 : ℝ) : ℂ) • T κ ν else 0) + (if κ = μ then (if ν = μ then ((a ^ 2 / 2 : ℝ) : ℂ) • T κ ν else 0) else 0) := fun κ ν ↦ by
    split_ifs <;> simp only [add_zero, ← add_smul] <;> congr 1 <;> push_cast <;> ring
  have e2 : ∀ ν, ((a ^ 2 * (c ν + if ν = μ then 1 else 0) / 2 : ℝ) : ℂ) • T ν ν = ((a ^ 2 * c ν / 2 : ℝ) : ℂ) • T ν ν + (if ν = μ then ((a ^ 2 / 2 : ℝ) : ℂ) • T ν ν else 0) := fun ν ↦ by
    split_ifs <;> simp only [add_zero, ← add_smul] <;> congr 1 <;> push_cast <;> ring
  have e3 : ∑ κ, ∑ ν, (if κ = μ then ((a ^ 2 * c ν / 2 : ℝ) : ℂ) • T κ ν else 0) = ∑ ν, ((a ^ 2 * c ν / 2 : ℝ) : ℂ) • T ν μ := by
    rw [sum_comm]
    exact sum_congr rfl fun ν _ ↦ by rw [sum_ite_eq' univ μ, ite_eq_left (mem_univ μ), hT μ ν]
  have e4 : ∑ κ, ∑ ν, (if κ = μ then (if ν = μ then ((a ^ 2 / 2 : ℝ) : ℂ) • T κ ν else 0) else 0) = ((a ^ 2 / 2 : ℝ) : ℂ) • T μ μ := by
    simp
  simp only [e1, e2, sum_add_distrib, sum_ite_eq', mem_univ, if_true, e3, e4]
  have e5 : ∀ (P Q R W : Mat), P + Q + Q + R - (W + R) - (P - W) = (2 : ℂ) • Q := fun P Q R W ↦ by rw [two_smul]; abel
  rw [e5, smul_smul, smul_sum]
  refine sum_congr rfl fun κ _ ↦ ?_
  rw [smul_smul]
  congr 1
  push_cast
  field_simp

theorem quadraticForm_mem (hG : G.LieInput) {T : Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ} (hT : ∀ κ ν, T κ ν ∈ G.lieC) (x : Site n) : quadraticForm a x₀ T x ∈ G.lieC :=
  (G.lieCSubmodule hG).sub_mem ((G.lieCSubmodule hG).sum_mem fun κ _ ↦ (G.lieCSubmodule hG).sum_mem fun ν _ ↦ (G.lieCSubmodule hG).smul_mem _ (hT κ ν)) ((G.lieCSubmodule hG).sum_mem fun ν _ ↦ (G.lieCSubmodule hG).smul_mem _ (hT ν ν))

/-- The symmetric part of the slopes. -/
def symmetricSlope (a : ℝ) (x₀ : Site n) (B : Form1 N n) (κ ν : Fin 4) : Mat := (2 : ℂ)⁻¹ • (slopeAt a x₀ B κ ν + slopeAt a x₀ B ν κ)

/-- The field less its affine part at `x₀`. -/
def affineDefect (a : ℝ) (x₀ : Site n) (B : Form1 N n) : Form1 N n := fun ν x ↦ B ν x - ∑ κ, ((a * crdAt x₀ x κ : ℝ) : ℂ) • slopeAt a x₀ B κ ν

/-- **The remainder** on the bonds of a set. -/
def affineRemainder (a : ℝ) (x₀ : Site n) (B : Form1 N n) (X : Finset (Site n)) : Form1 N n := fun ν x ↦ if (ν, x) ∈ bondsIn X then affineDefect a x₀ B ν x else 0

/-- **The decomposition** `B = ∂λ + L^{F̂} + R` on the bonds of a set in the ball. -/
theorem sum_affine_eq (ha : 0 < a) (hD : 2 * (D + 1) < n) {X : Finset (Site n)} (hX : ∀ x ∈ X, d1 x₀ x ≤ D) {b : Fin 4 × Site n} (hb : b ∈ bondsIn X) :
    (flatGradient (a : ℂ) (quadraticForm a x₀ (symmetricSlope a x₀ B)) + constCurvatureForm a x₀ (curvatureAt a x₀ B) + affineRemainder a x₀ B X) b.1 b.2 = B b.1 b.2 := by
  obtain ⟨h1, h2⟩ := mem_bondsIn.1 hb
  have hb' : (b.1, b.2) ∈ bondsIn X := hb
  simp only [Pi.add_apply]
  rw [flatGradient_quadraticForm ha hD (fun κ ν ↦ by unfold symmetricSlope; rw [add_comm]) (hX _ h1) (hX _ h2), constCurvatureForm_apply, affineRemainder, ite_eq_left hb', affineDefect, smul_sum]
  have e : (∑ κ, ((a * crdAt x₀ b.2 κ : ℝ) : ℂ) • symmetricSlope a x₀ B κ b.1) + (∑ κ, (2 : ℂ)⁻¹ • ((a * ((b.2 κ - x₀ κ).valMinAbs : ℝ) : ℝ) : ℂ) • curvatureAt a x₀ B κ b.1) = ∑ κ, ((a * crdAt x₀ b.2 κ : ℝ) : ℂ) • slopeAt a x₀ B κ b.1 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun κ _ ↦ ?_
    unfold symmetricSlope curvatureAt crdAt
    rw [smul_comm (2 : ℂ)⁻¹, ← smul_add, ← smul_add]
    congr 1
    rw [add_add_sub_cancel, ← two_smul ℂ, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [e]
  abel

theorem slopeAt_mem (hG : G.LieInput) {κ ν : Fin 4} (h : B ν (x₀ + unit n κ) ∈ G.lieC) (h' : B ν x₀ ∈ G.lieC) : slopeAt a x₀ B κ ν ∈ G.lieC :=
  (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sub_mem h h')

theorem curvatureAt_antisymm (κ ν : Fin 4) : curvatureAt a x₀ B ν κ = -curvatureAt a x₀ B κ ν := by
  unfold curvatureAt
  rw [neg_sub]

/-- The difference of the remainder on a bond is that of the field at the bond and at `x₀`. -/
theorem affineDefect_step (ha : 0 < a) (hD : 2 * (D + 1) < n) (κ ν : Fin 4) (hx : d1 x₀ x ≤ D) (hx' : d1 x₀ (x + unit n κ) ≤ D) :
    affineDefect a x₀ B ν (x + unit n κ) - affineDefect a x₀ B ν x = (B ν (x + unit n κ) - B ν x) - (B ν (x₀ + unit n κ) - B ν x₀) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hstep : ∀ ρ, ((a * crdAt x₀ (x + unit n κ) ρ : ℝ) : ℂ) • slopeAt a x₀ B ρ ν = ((a * crdAt x₀ x ρ : ℝ) : ℂ) • slopeAt a x₀ B ρ ν + if ρ = κ then (a : ℂ) • slopeAt a x₀ B ρ ν else 0 := fun ρ ↦ by
    rw [(linChart_crdAt (W := {x | d1 x₀ x ≤ D}) hD fun _ h ↦ h).step κ x ⟨hx, hx'⟩, Pi.add_apply, Pi.single_apply]
    split_ifs
    · rw [← add_smul]
      congr 1
      push_cast
      ring
    · simp
  unfold affineDefect
  simp only [hstep, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
  have e : (a : ℂ) • slopeAt a x₀ B κ ν = B ν (x₀ + unit n κ) - B ν x₀ := by
    unfold slopeAt
    rw [smul_smul, mul_inv_cancel₀ ha', one_smul]
  rw [e]
  abel

/-- **The bound of the remainder** from the differences, for a field which vanishes at `x₀`. -/
theorem norm_affineDefect_le (ha : 0 < a) (hD : 2 * (D + 1) < n) (hD1 : 1 ≤ D) {ν : Fin 4} {E : ℝ} (h0 : B ν x₀ = 0)
    (hE : ∀ κ x, d1 x₀ x ≤ D → d1 x₀ (x + unit n κ) ≤ D → a * ‖((B ν (x + unit n κ) - B ν x) - (B ν (x₀ + unit n κ) - B ν x₀) : Mat)‖ ≤ E) (hx : d1 x₀ x ≤ D) : a * ‖affineDefect a x₀ B ν x‖ ≤ D * E := by
  have hE0 : 0 ≤ E := (mul_nonneg ha.le (norm_nonneg _)).trans (hE 0 x₀ (by rw [d1_self]; exact Nat.zero_le _) ((WalkLocal.d1_add_unit_le x₀ 0).trans hD1))
  have h1 := norm_sub_le_of_ball (f := affineDefect a x₀ B ν) (K := E / a) (fun x κ hx hx' ↦ by
    rw [affineDefect_step ha hD κ ν hx hx', le_div_iff₀' ha]
    exact hE κ x hx hx') hx
  have h2 : affineDefect a x₀ B ν x₀ = 0 := by
    unfold affineDefect
    rw [h0, zero_sub, neg_eq_zero]
    exact sum_eq_zero fun κ _ ↦ by simp [crdAt]
  rw [h2, sub_zero] at h1
  calc _ ≤ a * (d1 x₀ x * (E / a)) := mul_le_mul_of_nonneg_left h1 ha.le
    _ = d1 x₀ x * E := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hx) hE0

end CoreLean.WilsonLoop

end
