/-
`lem:global-bounds` of BALABAN_CORE.tex, the last two statements: the forms which do not vanish outside the Dirichlet
domain. "With the indicator `χ` of the Dirichlet domain, at its sites `D^*_μλ = D^*_μ(χλ) + b_μ`, where
`b_μ(x) ≔ a₀^{-1}Ad_{𝐔(x, x')}λ(x')` if the neighbour `x' ≔ x - a₀e_μ` of `x` lies outside the domain and `b_μ(x) ≔ 0`
otherwise, and `‖ϖb_μ‖_{∞,(σ-1)} ≤ 2e^{δ₀}‖ϖλ‖_{∞,(σ)}`."

* `bDir`, `Dbw_split` (the identity on the fine model);
* `b_weighted` (the weighted bound at one site: `ϖ(x) ≤ e^{δ₀/8}ϖ(x')`, the transport changes the norm by at most `2`,
  `a₀^{-(σ-1)}a₀^{-1} = a₀^{-σ}`);
* `dir_constant` (the two parts give the constant `(1 + 2e^{δ₀})B_g⁰ = B_g`).
-/
module

public import CoreLean.Differences
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open Set

noncomputable section

namespace CoreLean
namespace GlobalBounds

variable {N n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open scoped Classical in
/-- `b_μ(x) = a₀^{-1}Ad_{U(x, x - e_μ)}λ(x - e_μ)` if `x - e_μ` lies outside `Ω_D`, and `0` otherwise. -/
def bDir (a : ℂ) (U : Config N n) (μ : Fin 4) (ΩD : Set (Site n)) (l : Form0 N n) : Form0 N n := fun x =>
  if x - unit n μ ∈ ΩD then 0 else a⁻¹ • Ad (U.val ⟨x, μ, false⟩) (l (x - unit n μ))

open scoped Classical in
/-- **`D^*_μλ = D^*_μ(χλ) + b_μ` at the sites of `Ω_D`.** -/
theorem Dbw_split (a : ℂ) (U : Config N n) (μ : Fin 4) (ΩD : Set (Site n)) (l : Form0 N n) {x : Site n}
    (hx : x ∈ ΩD) : Dbw a U μ l x = Dbw a U μ (ΩD.indicator l) x + bDir a U μ ΩD l x := by
  unfold Dbw bDir
  rw [Set.indicator_of_mem hx]
  by_cases h : x - unit n μ ∈ ΩD
  · rw [Set.indicator_of_mem h, if_pos h, add_zero]
  · rw [Set.indicator_of_notMem h, if_neg h]
    have hA : Ad (U.val ⟨x, μ, false⟩) (0 : Mat) = 0 := by simp [Ad]
    rw [hA, zero_sub, smul_neg, smul_sub]
    abel

/-- **The weighted bound of `b_μ` at one site**: `ϖ(x)a₀^{-(σ-1)}‖b(x)‖ ≤ 2e^{δ₀}m` from `ϖ(x) ≤ e^θϖ(x')`, `θ ≤ δ₀`,
`‖b(x)‖ ≤ 2a₀^{-1}‖λ(x')‖`, and `ϖ(x')a₀^{-σ}‖λ(x')‖ ≤ m`. -/
theorem b_weighted {a σ θ δ₀ ϖx ϖx' nb nl m : ℝ} (ha : 0 < a) (hθ : θ ≤ δ₀) (hϖ : ϖx ≤ Real.exp θ * ϖx')
    (hϖx : 0 ≤ ϖx) (hϖ' : 0 ≤ ϖx') (hnb : 0 ≤ nb) (hnl : 0 ≤ nl) (hb : nb ≤ 2 * a⁻¹ * nl)
    (hm : ϖx' * a ^ (-σ) * nl ≤ m) :
    ϖx * a ^ (-(σ - 1)) * nb ≤ 2 * Real.exp δ₀ * m := by
  have hap : 0 < a ^ (-(σ - 1)) := Real.rpow_pos_of_pos ha _
  have e : a ^ (-(σ - 1)) * a⁻¹ = a ^ (-σ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add ha]; ring_nf
  have hm0 : 0 ≤ m := le_trans (by positivity) hm
  calc ϖx * a ^ (-(σ - 1)) * nb ≤ (Real.exp θ * ϖx') * a ^ (-(σ - 1)) * (2 * a⁻¹ * nl) := by gcongr
    _ = 2 * Real.exp θ * (ϖx' * (a ^ (-(σ - 1)) * a⁻¹) * nl) := by ring
    _ = 2 * Real.exp θ * (ϖx' * a ^ (-σ) * nl) := by rw [e]
    _ ≤ 2 * Real.exp δ₀ * m := by gcongr

/-- **The constant of the forms on `T^{(0)}`**: `B_g⁰M + B_g⁰·2e^{δ₀}M = (1 + 2e^{δ₀})B_g⁰M`. -/
theorem dir_constant {v₁ v₂ Bg0 M δ₀ : ℝ} (h₁ : v₁ ≤ Bg0 * M) (h₂ : v₂ ≤ Bg0 * (2 * Real.exp δ₀ * M)) :
    v₁ + v₂ ≤ (1 + 2 * Real.exp δ₀) * Bg0 * M := by
  nlinarith

end GlobalBounds
end CoreLean

end
