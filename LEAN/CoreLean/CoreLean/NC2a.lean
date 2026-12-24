module

public import CoreLean.RetainedNearWeighted
public import CoreLean.NearCancellationR

@[expose] public section

/-! # `lem:near-cancellation`, Step 2 (part 1): the gauge of a bond

Proof of `lem:near-cancellation`, "Step 2: the gauge of a bond": "Let `b = ⟨x, x + e_μ⟩` with `x ∈ Q₂`, `ξ ≔ δB(b)`,
`Y_κ ≔ B(⟨x, x + e_κ⟩)`, so that `‖Y_κ‖ ≤ hα`, and let `λ(w) ≔ Σ_κ(w − x)_κY_κ` for the vertices `w` and `v ≔ e^{iλ}`.
Then `‖λ‖_∞ ≤ 64Rhα ≤ r/64`." The bonds `⟨x, x + e_κ⟩` are bonds of `Q` (`bond_x_inCube`), so `Y_κ = B_z(x, κ)` with
`‖Y_κ‖ ≤ hα` (`DataBounds.first`); the vertices lie in the cube of the side `16R` and `x ∈ Q₂`, so
`|(w − x)_κ| ≤ 9R` and `‖λ(w)‖ ≤ 36Rhα` (`lamB_norm`); `λ(x) = 0` and `λ(x + e_μ) = Y_μ` (`lamB_x`, `lamB_xe`).
`T_vB(c) = Ψ(Ψ(λ(c₋), B(c)), −λ(c₊))` (`Tv_eq_psi`: `e^{iL}e^{iY} = e^{iΨ(L, Y)}`, `exp_I_psi`, and
`Ψ(X, Y) = i⁻¹Log(e^{iX}e^{iY})`, `psi_eq_Log`), the form in which `T_vB = B − dλ + N`, `N = 𝗋(λ(c₋), B(c), λ(c₊))`
(`Tv_eq_r`, Step 4).
* `Bz_mem`, `bond_x_inCube`, `lamB`, `lamB_norm`, `lamB_x`, `lamB_xe`, `Tv_eq_psi`, `Tv_eq_r`. -/

open Metric NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedNear

open VanishingMoments NearCancellationR

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {q : P} {R : ℝ} {Ed : Type*}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

theorem Bz_mem (Γ : NCGraph q R Ed) (B : V hG Ed) (y : Z4) (ν : Fin 4) : Bz Γ B y ν ∈ G.lieC := by
  classical
  unfold Bz
  split_ifs
  · exact (B _).2
  · exact (G.lieCSubmodule hG).zero_mem

/-- The bonds `⟨x, x + e_κ⟩` of a point `x ∈ Q₂` are bonds of `Q`. -/
theorem bond_x_inCube (hR : 2 ≤ R) {x : Z4} (hx : lpt x ∈ cube q R) (κ : Fin 4) : InCube q (4 * R) (x, κ) := by
  refine ⟨cube_mono (by linarith) hx, fun i => ?_⟩
  have h1 := hx i
  have h2 : |((x + ev κ) i : ℝ) - x i| ≤ 1 := by
    simp only [Pi.add_apply, Int.cast_add, add_sub_cancel_left, ev]
    by_cases h : i = κ
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  show |(x + ev κ) i - q i| ≤ 4 * R
  rw [lpt_apply] at h1
  calc |((x + ev κ) i : ℝ) - q i| = |(((x + ev κ) i : ℝ) - x i) + ((x i : ℝ) - q i)| := by ring_nf
    _ ≤ |((x + ev κ) i : ℝ) - x i| + |(x i : ℝ) - q i| := abs_add_le _ _
    _ ≤ 4 * R := by linarith only [h1, h2, hR]

variable (Γ : NCGraph q R Ed)

/-- **`λ(w) = Σ_κ(w − x)_κY_κ`**, `Y_κ = B(⟨x, x + e_κ⟩)`. -/
def lamB (B : V hG Ed) (x : Z4) (w : P) : gc hG :=
  ⟨∑ κ, (((w κ - x κ : ℝ)) : ℂ) • Bz Γ B x κ,
    Submodule.sum_mem _ fun κ _ => (G.lieCSubmodule hG).smul_mem _ (Bz_mem Γ B x κ)⟩

theorem lamB_coe (B : V hG Ed) (x : Z4) (w : P) :
    ((lamB Γ B x w : gc hG) : Mat) = ∑ κ, (((w κ - x κ : ℝ)) : ℂ) • Bz Γ B x κ := rfl

/-- `λ(x) = 0`. -/
theorem lamB_x (B : V hG Ed) (x : Z4) : lamB Γ B x (lpt x) = 0 := by
  apply Subtype.ext
  simp [lamB_coe]

/-- `λ(x + e_μ) = Y_μ`. -/
theorem lamB_xe (B : V hG Ed) (x : Z4) (μ : Fin 4) : ((lamB Γ B x (lpt (x + ev μ)) : gc hG) : Mat) = Bz Γ B x μ := by
  rw [lamB_coe]
  have h : ∀ κ, (((lpt (x + ev μ)) κ - x κ : ℝ) : ℂ) = if κ = μ then 1 else 0 := fun κ => by
    simp only [lpt_apply, Pi.add_apply, Int.cast_add, add_sub_cancel_left, ev]
    by_cases hk : κ = μ
    · subst hk; simp
    · simp [hk]
  simp only [h, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **`‖λ(w)‖ ≤ 36Rhα`** at the vertices. -/
theorem lamB_norm (hR : 2 ≤ R) {h α β : ℝ} {B : V hG Ed} (hB : DataBounds Γ h α β B) {x : Z4}
    (hx : lpt x ∈ cube q R) {w : P} (hw : w ∈ cube q (8 * R)) : ‖(lamB Γ B x w : Mat)‖ ≤ 36 * R * (h * α) := by
  have hY : ∀ κ, ‖Bz Γ B x κ‖ ≤ h * α := fun κ => hB.first x κ (bond_x_inCube hR hx κ)
  have hd : ∀ κ, |(w κ - x κ : ℝ)| ≤ 9 * R := fun κ => by
    have h1 := hw κ
    have h2 := hx κ
    rw [lpt_apply] at h2
    calc |(w κ - x κ : ℝ)| = |(w κ - q κ) + (q κ - x κ)| := by ring_nf
      _ ≤ |w κ - q κ| + |q κ - x κ| := abs_add_le _ _
      _ ≤ 9 * R := by rw [abs_sub_comm (q κ)]; linarith only [h1, h2]
  rw [lamB_coe]
  refine (norm_sum_le _ _).trans ?_
  have hha : 0 ≤ h * α := (norm_nonneg _).trans (hY 0)
  calc ∑ κ, ‖(((w κ - x κ : ℝ)) : ℂ) • Bz Γ B x κ‖ ≤ ∑ _κ : Fin 4, 9 * R * (h * α) := by
        refine Finset.sum_le_sum fun κ _ => ?_
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hd κ) (hY κ) (norm_nonneg _) (by linarith only [hR])
    _ = 36 * R * (h * α) := by simp; ring

/-- **`T_vB(c) = Ψ(Ψ(λ(c₋), B(c)), −λ(c₊))`** for small arguments. -/
theorem Tv_eq_psi (lam : P → gc hG) (B : V hG Ed) (c : Ed) (hL : ‖(lam (Γ.src c) : Mat)‖ ≤ 1 / 16)
    (hY : ‖(B c : Mat)‖ ≤ 1 / 16) :
    Tv Γ lam B c = psi (psi (lam (Γ.src c)) (B c)) (-(lam (Γ.tgt c) : Mat)) := by
  have hlog := log_two_gt_eighth
  have h1 : exp (Complex.I • psi (lam (Γ.src c)) (B c)) =
      exp (Complex.I • (lam (Γ.src c) : Mat)) * exp (Complex.I • (B c : Mat)) :=
    exp_I_psi (by linarith only [hL, hY, hlog])
  rw [psi_eq_Log, h1, smul_neg]
  rfl

/-- **`T_vB = B − dλ + 𝗋(λ(c₋), B(c), λ(c₊))`**. -/
theorem Tv_eq_r (lam : P → gc hG) (B : V hG Ed) (c : Ed) (hL : ‖(lam (Γ.src c) : Mat)‖ ≤ 1 / 16)
    (hY : ‖(B c : Mat)‖ ≤ 1 / 16) :
    Tv Γ lam B c = (B c : Mat) - (dl Γ lam c : Mat) + rfun (lam (Γ.src c)) (B c) (lam (Γ.tgt c)) := by
  rw [Tv_eq_psi Γ lam B c hL hY, rfun]
  simp only [dl, Submodule.coe_sub]
  abel

end RetainedNear
end CoreLean

end
