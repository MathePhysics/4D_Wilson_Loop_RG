module

public import CoreLean.Hessian
public import CoreLean.ProductExp

@[expose] public section

/-! # `prop:near-pairs`, NP16: plaquettes and currents of a transform

Proof of `prop:near-pairs`, "The plaquettes and the current at `τ = 1`": "the plaquettes `P₁(p) = e^{ia₀𝐡₁}(∂p) − id =
Ad_θ(𝐔₀(∂p) − id)` and the current `J(e^{ia₀𝐡₁}) = Ad_θJ(𝐔₀)` satisfy … the Hilbert–Schmidt norm satisfying
`|gYg^{−1}| ⩽ ‖g‖‖g^{−1}‖|Y|`."

For a configuration `U` and a transformation `θ` with `‖θ(x)‖‖θ(x)^{−1}‖ ⩽ K` at `x`:
`|U^θ(∂p) − id| ⩽ K|U(∂p) − id|` at the plaquettes of the corner `x` (`plaq_gauge`, `hs_mul_mul_le`), and, for `θ` with
values in `G^c`, `‖J(U^θ)(μ, x)‖ ⩽ K‖J(U)(μ, x)‖` (`current_gauge`).
* `hs_plaq_gauge_le`, `norm_current_gauge_le`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ} [NeZero n]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- **`|U^θ(∂p) − id| ⩽ ‖θ(x)‖‖θ(x)^{−1}‖|U(∂p) − id|`.** -/
theorem hs_plaq_gauge_le (U : Config N n) (θ : Site n → GLN) (μ ν : Fin 4) (x : Site n) :
    hs ((plaq (U.gauge θ) μ ν x : Mat) - 1) ≤
      ‖((θ x : GLN) : Mat)‖ * ‖(((θ x)⁻¹ : GLN) : Mat)‖ * hs ((plaq U μ ν x : Mat) - 1) := by
  rw [plaq_gauge]
  have e : (((θ x * plaq U μ ν x * (θ x)⁻¹ : GLN)) : Mat) - 1 =
      ((θ x : GLN) : Mat) * ((plaq U μ ν x : Mat) - 1) * (((θ x)⁻¹ : GLN) : Mat) := by
    rw [Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]
  rw [e]
  calc hs (((θ x : GLN) : Mat) * ((plaq U μ ν x : Mat) - 1) * (((θ x)⁻¹ : GLN) : Mat))
      ≤ ‖((θ x : GLN) : Mat)‖ * hs ((plaq U μ ν x : Mat) - 1) * ‖(((θ x)⁻¹ : GLN) : Mat)‖ := hs_mul_mul_le _ _ _
    _ = _ := by ring

/-- **`‖J(U^θ)(μ, x)‖ ⩽ ‖θ(x)‖‖θ(x)^{−1}‖‖J(U)(μ, x)‖`** for `θ` with values in `G^c`. -/
theorem norm_current_gauge_le {G : GaugeGroup N} (a : ℂ) (hG : G.LieInput) (U : Config N n) {θ : Site n → GLN}
    (hθ : ∀ x, θ x ∈ G.complexified) (μ : Fin 4) (x : Site n) :
    ‖current a hG (U.gauge θ) μ x‖ ≤
      ‖((θ x : GLN) : Mat)‖ * ‖(((θ x)⁻¹ : GLN) : Mat)‖ * ‖current a hG U μ x‖ := by
  rw [current_gauge a hG U hθ]
  show ‖Ad (θ x) (current a hG U μ x)‖ ≤ _
  unfold Ad
  calc ‖((θ x : GLN) : Mat) * current a hG U μ x * (((θ x)⁻¹ : GLN) : Mat)‖
      ≤ ‖((θ x : GLN) : Mat)‖ * ‖current a hG U μ x‖ * ‖(((θ x)⁻¹ : GLN) : Mat)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = _ := by ring

end CoreLean

end
