module

public import CoreLean.JC2

@[expose] public section

/-! # `lem:jet-cancellation` (part 3): the homogeneity of the data and the function of the factor

Proof of `lem:jet-cancellation`: "For `0 < ε ≤ ε₀` the functions `εB` and `δB` satisfy the hypotheses of
Lemma `lem:near-cancellation` with `εα ∈ (0, 1]` in the place of `α`: the bounds `eq:near-cancellation-data` are
homogeneous in `B`" (`DataBounds.smul`, with `Bz_smul`); "`g(ε) ≔ D𝔚(εB)[δB]`, a holomorphic function on the disc
`|ε| < 2ε₁`", differentiable on the closed disc of the radius `ρ` with `ρ‖B‖ ≤ r` (`g_diff`), and `g(0) = 0` by (a)
(`g_zero`).
* `Bz_smul`, `DataBounds.smul`, `g_diff`, `g_zero`. -/

open Metric Finset
open scoped Matrix.Norms.L2Operator NNReal

noncomputable section

namespace CoreLean
namespace RetainedNear

open NearCancellationR VanishingMoments

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {q : P} {R : ℝ} {Ed : Type*}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (Γ : NCGraph q R Ed)

lemma Bz_smul (t : ℂ) (B : V hG Ed) (y : Z4) (ν : Fin 4) : Bz Γ (t • B) y ν = t • Bz Γ B y ν := by
  classical
  unfold Bz
  split_ifs
  · rfl
  · rw [smul_zero]

/-- **The data bounds are homogeneous.** -/
theorem DataBounds.smul {h α β : ℝ} {B : V hG Ed} (hB : DataBounds Γ h α β B) {t : ℝ} (ht : 0 ≤ t) :
    DataBounds Γ h (t * α) β ((t : ℂ) • B) := by
  have hn : ∀ X : Mat, ‖(t : ℂ) • X‖ = t * ‖X‖ := fun X => by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  refine ⟨fun c hc => by rw [Pi.smul_apply, hB.out c hc, smul_zero], fun y ν hy => ?_,
    fun y ν e h1 h2 => ?_, fun y ν e e' h1 h2 h3 h4 => ?_⟩
  · rw [Bz_smul, hn]
    have := mul_le_mul_of_nonneg_left (hB.first y ν hy) ht
    linarith only [this]
  · rw [Bz_smul, Bz_smul, ← smul_sub, hn]
    have := mul_le_mul_of_nonneg_left (hB.diff1 y ν e h1 h2) ht
    linarith only [this]
  · rw [Bz_smul, Bz_smul, Bz_smul, Bz_smul, ← smul_sub, ← smul_sub, ← smul_add, hn]
    have := mul_le_mul_of_nonneg_left (hB.diff2 y ν e e' h1 h2 h3 h4) ht
    linarith only [this]

/-- **`g` is differentiable on the closed disc of the radius `ρ`**, `ρ‖B‖ ≤ r`. -/
theorem g_diff [Fintype Ed] [DecidableEq Ed] {ι : Type*} [Fintype ι] {δ r CΦ Φ0 ϑ : ℝ} {Xs : ι → Set P}
    {Wf : ι → V hG Ed → ℂ} {Φx : ι → ℝ} (H : NCHyp hG Γ δ r CΦ Φ0 ϑ Xs Wf Φx) (hr : 0 < r) (B δB : V hG Ed) {ρ : ℝ≥0}
    (hρB : (ρ : ℝ) * ‖B‖ ≤ r) :
    DifferentiableOn ℂ (fun ε : ℂ => fderiv ℂ (Wsum Wf) (ε • B) δB) (Metric.closedBall 0 ρ) := by
  have hW := Wsum_analyticOnNhd Γ H
  intro ε hε
  have hεB : ε • B ∈ ball (0 : V hG Ed) (2 * r) := by
    rw [mem_ball_zero_iff, norm_smul]
    rw [mem_closedBall_zero_iff] at hε
    have := mul_le_mul_of_nonneg_right hε (norm_nonneg B)
    linarith only [this, hρB, hr]
  have h1 : DifferentiableAt ℂ (fun x => fderiv ℂ (Wsum Wf) x δB) (ε • B) :=
    (hW.fderiv _ hεB).differentiableAt.clm_apply (differentiableAt_const δB)
  have h2 : DifferentiableAt ℂ (fun t : ℂ => t • B) ε := (differentiableAt_id.smul_const B)
  exact (h1.comp ε h2).differentiableWithinAt

/-- **`g(0) = 0`**, by (a). -/
theorem g_zero {ι : Type*} [Fintype ι] {δ r CΦ Φ0 ϑ : ℝ} {Xs : ι → Set P} {Wf : ι → V hG Ed → ℂ} {Φx : ι → ℝ}
    [Fintype Ed] [DecidableEq Ed] (H : NCHyp hG Γ δ r CΦ Φ0 ϑ Xs Wf Φx) (B δB : V hG Ed) :
    (fun ε : ℂ => fderiv ℂ (Wsum Wf) (ε • B) δB) 0 = 0 := by
  simp [H.d1]

end RetainedNear
end CoreLean

end
