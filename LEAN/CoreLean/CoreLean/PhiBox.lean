module

public import CoreLean.PlaqLip
public import CoreLean.StepCubes

@[expose] public section

/-! # `lem:remainder-local`, RL4b: the action of a cube of the step

The proof of `lem:remainder-local`, "The action as a sum over the cubes": for a cube `□` of the step and a `1`-form `𝐀`,
`Φ_□(𝐀) = Σ_p ζ_□(x_p)(a(e^{ia₀𝐀}𝐔(∂p)) − a(𝐔(∂p)))`, the sum over the plaquettes with the first corner `x_p`, so that
`Σ_□Φ_□(𝐀) = A(e^{ia₀𝐀}𝐔) − A(𝐔)` by `eq:cube-partition`.
* `phiBox`: `Φ_□` for a weight `ζ` (`actionW`), `phiBox_sum`: the sum over the cubes of the step;
* `phiBox_lipschitz`: `|Φ_□(𝐀₀ + Δ) − Φ_□(𝐀₀)| ≤ Σ_x ζ(x)·6·42d(x)(√Nα(x) + 10ρ)(a₀/a(x))⁴`, for weights in `[0, 1]`,
  where at every site `x` with `ζ(x) ≠ 0` the plaquettes with the first corner `x` satisfy the hypotheses of
  `plaquette_lipschitz` with the unit `a(x)`, the numbers `α(x)`, `ρ`, and the size `d(x)` of `Δ`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace DirectAction

open MovedPlaquette LatticePaths RegularAverages

variable {N n : ℕ} [NeZero N] [NeZero n]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **`Φ_□(𝐀)`** for the weight `ζ`: `A(ζ, e^{iη𝐀}𝐔) − A(ζ, 𝐔)`. -/
def phiBox (ζ : Site n → ℝ) (U : Config N n) (η : ℝ) (A : Form1 N n) : ℂ :=
  actionW ζ (expMul (η : ℂ) A U) - actionW ζ U

omit [NeZero N] in
lemma actionW_sum {ι : Type*} (s : Finset ι) (ζ : ι → Site n → ℝ) (U : Config N n) :
    ∑ k ∈ s, actionW (ζ k) U = actionW (fun x => ∑ k ∈ s, ζ k x) U := by
  simp only [actionW]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => ?_
  split_ifs
  · push_cast
    rw [Finset.sum_mul]
  · simp

omit [NeZero N] in
lemma actionW_one (U : Config N n) : actionW (fun _ => (1 : ℝ)) U = action U := by
  simp [actionW, action]

omit [NeZero N] in
/-- **`Σ_□Φ_□(𝐀) = A(e^{iη𝐀}𝐔) − A(𝐔)`** for weights summing to `1`. -/
lemma phiBox_sum {ι : Type*} (s : Finset ι) (ζ : ι → Site n → ℝ) (hζ : ∀ x, ∑ k ∈ s, ζ k x = 1)
    (U : Config N n) (η : ℝ) (A : Form1 N n) :
    ∑ k ∈ s, phiBox (ζ k) U η A = action (expMul (η : ℂ) A U) - action U := by
  simp only [phiBox, Finset.sum_sub_distrib, actionW_sum]
  have h : (fun x => ∑ k ∈ s, ζ k x) = fun _ => (1 : ℝ) := funext hζ
  rw [h, actionW_one, actionW_one]

/-- **The action of a cube is Lipschitz in the moving field** (see the module documentation). -/
theorem phiBox_lipschitz (hN : 1 ≤ N) (U : Config N n) (A₀ Δ : Form1 N n) (ζ : Site n → ℝ)
    (hζ0 : ∀ x, 0 ≤ ζ x) {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ) (hρs : ρ ≤ 1 / 512)
    (a α d : Site n → ℝ)
    (hx : ∀ x, ζ x ≠ 0 → η ≤ a x ∧ 0 ≤ α x ∧ 0 < d x ∧ 4 * d x ≤ ρ ∧ Real.sqrt N * α x ≤ 1 / 512 ∧
      ∀ μ ν : Fin 4, μ < ν → (Δ μ x = 0 ∧ Δ ν (x + unit n μ) = 0 ∧ Δ μ (x + unit n ν) = 0 ∧ Δ ν x = 0) ∨
        (∀ Z : Mat, ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖) ∧ (∀ Z : Mat, ‖Ad (U ν x) Z‖ ≤ 2 * ‖Z‖) ∧
        hs (((plaq U μ ν x : GLN) : Mat) - 1) ≤ α x * (η / a x) ^ 2 ∧
        (a x * ‖A₀ μ x‖ ≤ ρ / 2 ∧ a x * ‖A₀ ν (x + unit n μ)‖ ≤ ρ / 2 ∧ a x * ‖A₀ μ (x + unit n ν)‖ ≤ ρ / 2 ∧
          a x * ‖A₀ ν x‖ ≤ ρ / 2 ∧ a x ^ 2 * ‖Dcov U A₀ η μ ν x‖ ≤ ρ ∧ a x ^ 2 * ‖Dcov U A₀ η ν μ x‖ ≤ ρ) ∧
        (a x * ‖Δ μ x‖ ≤ d x ∧ a x * ‖Δ ν (x + unit n μ)‖ ≤ d x ∧ a x * ‖Δ μ (x + unit n ν)‖ ≤ d x ∧
          a x * ‖Δ ν x‖ ≤ d x ∧ a x ^ 2 * ‖Dcov U Δ η μ ν x‖ ≤ 2 * d x ∧ a x ^ 2 * ‖Dcov U Δ η ν μ x‖ ≤ 2 * d x)) :
    ‖phiBox ζ U η (A₀ + Δ) - phiBox ζ U η A₀‖ ≤
      ∑ x, ζ x * (6 * (42 * d x * (Real.sqrt N * α x + 10 * ρ) * (η / a x) ^ 4)) := by
  have e : phiBox ζ U η (A₀ + Δ) - phiBox ζ U η A₀ = ∑ x : Site n, ∑ μ : Fin 4, ∑ ν : Fin 4,
      if μ < ν then (ζ x : ℂ) * (actionTerm (expMul (η : ℂ) (A₀ + Δ) U) μ ν x -
        actionTerm (expMul (η : ℂ) A₀ U) μ ν x) else 0 := by
    simp only [phiBox, actionW]
    rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    split_ifs <;> ring
  rw [e]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  by_cases hζx : ζ x = 0
  · simp [hζx]
  obtain ⟨hax, hαx, hdx, h4d, hsm, hpl⟩ := hx x hζx
  -- each of the six plaquettes
  have hp : ∀ μ ν : Fin 4, ‖(if μ < ν then (ζ x : ℂ) * (actionTerm (expMul (η : ℂ) (A₀ + Δ) U) μ ν x -
      actionTerm (expMul (η : ℂ) A₀ U) μ ν x) else 0)‖ ≤
      if μ < ν then ζ x * (42 * d x * (Real.sqrt N * α x + 10 * ρ) * (η / a x) ^ 4) else 0 := by
    intro μ ν
    split_ifs with hμν
    · obtain ⟨z1, z2, z3, z4⟩ | ⟨h1, h2, h3, h4, h5⟩ := hpl μ ν hμν
      · -- the increment vanishes on the bonds of the plaquette
        have hb : ∀ κ z, Δ κ z = 0 → expMul (η : ℂ) (A₀ + Δ) U κ z = expMul (η : ℂ) A₀ U κ z := fun κ z h => by
          simp only [expMul, Pi.add_apply, h, add_zero]
        have hp : plaq (expMul (η : ℂ) (A₀ + Δ) U) μ ν x = plaq (expMul (η : ℂ) A₀ U) μ ν x := by
          rw [plaq_eq, plaq_eq, hb μ x z1, hb ν _ z2, hb μ _ z3, hb ν x z4]
        unfold actionTerm
        rw [hp, sub_self, mul_zero, norm_zero]
        exact mul_nonneg (hζ0 x) (by have := hdx.le; have : 0 ≤ η / a x := div_nonneg hη.le (hη.le.trans hax); positivity)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hζ0 x)]
      exact mul_le_mul_of_nonneg_left
        (plaquette_lipschitz hN U A₀ Δ μ ν x hη hax hαx hρ hdx h4d h1 h2 h3 hsm hρs h4 h5) (hζ0 x)
    · simp
  have hsum : ∀ μ : Fin 4, ‖∑ ν : Fin 4, (if μ < ν then (ζ x : ℂ) * (actionTerm (expMul (η : ℂ) (A₀ + Δ) U) μ ν x -
      actionTerm (expMul (η : ℂ) A₀ U) μ ν x) else 0)‖ ≤
      ∑ ν : Fin 4, if μ < ν then ζ x * (42 * d x * (Real.sqrt N * α x + 10 * ρ) * (η / a x) ^ 4) else 0 :=
    fun μ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ => hp μ ν)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun μ _ => hsum μ).trans (le_of_eq ?_))
  simp only [Fin.sum_univ_four, Fin.isValue]
  norm_num
  ring

end DirectAction
end CoreLean
