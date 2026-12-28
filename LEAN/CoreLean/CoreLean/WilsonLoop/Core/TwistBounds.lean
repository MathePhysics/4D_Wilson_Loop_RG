module

public import CoreLean.Differences
public import CoreLean.WilsonLoop.Core.RegularFields

/-!
# The bounds of a `0`-form with its first and second covariant differences

Core (`BALABAN_CORE.tex`) `eq:twist-interpolation` and `eq:twist-size`: the three bounds of the
logarithm `λ` of a complex gauge transformation, of `‖λ(x)‖`, of `s ‖(D_U λ)(b)‖` and of
`s² ‖(∇_U D_U λ)(x)‖`, at the sites of a set `Y` and at the bonds and the plaquettes of the
domain `X` of the gauge field which begin at the sites of `Y`.

* `HasTwistBoundsOn a s U X Y c₀ c lam`: the bounds, `c₀` for `λ` and `c` for the differences.
* `HasTwistBoundsOn.mono`, `HasTwistBoundsOn.mono_const`.

`lem:twist-interpolation` gives them with `c₀ = ‖σ(y)‖` and `c = 2⁷ ‖σ(y)‖` near a point `y`
(`Scales.hasTwistBoundsOn_twistInterpolation`); `lem:membership-twist` assumes them with
`c₀ = c = μ_i` near the layer `i`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticePaths

variable {N n : ℕ} [NeZero n]

/-- **The bounds of a `0`-form with its differences** (Core `eq:twist-interpolation`,
`eq:twist-size`), with the fine spacing `a` and the unit `s`: `‖λ(x)‖ ≤ c₀` at the sites of `Y`, and
`s ‖(D_U λ)(b)‖ ≤ c` and `s² ‖(∇_U D_U λ)(x)‖ ≤ c` at the bonds and the plaquettes of `X` which
begin at the sites of `Y`.  The plaquettes include those with two equal directions. -/
structure HasTwistBoundsOn (a s : ℝ) (U : Config N n) (X : Finset (Site n)) (Y : Set (Site n))
    (c₀ c : ℝ) (lam : Form0 N n) : Prop where
  /-- `‖λ(x)‖ ≤ c₀`. -/
  norm_le : ∀ x ∈ Y, ‖lam x‖ ≤ c₀
  /-- `s ‖(D_U λ)(b)‖ ≤ c`. -/
  mul_norm_D0_le : ∀ b ∈ bondsIn X, b.2 ∈ Y → s * ‖D0 (a : ℂ) U lam b.1 b.2‖ ≤ c
  /-- `s² ‖(∇_U D_U λ)(x)‖ ≤ c`. -/
  mul_norm_grad_le : ∀ x ∈ Y, ∀ μ ν, plaqCorners x μ ν ⊆ X →
    s ^ 2 * ‖Dfw (a : ℂ) U μ (D0 (a : ℂ) U lam ν) x‖ ≤ c

namespace HasTwistBoundsOn

variable {a s : ℝ} {U : Config N n} {X X' : Finset (Site n)} {Y Y' : Set (Site n)} {c₀ c₀' c c' : ℝ}
  {lam : Form0 N n}

/-- The bounds hold on smaller sets. -/
theorem mono (h : HasTwistBoundsOn a s U X Y c₀ c lam) (hX : X' ⊆ X) (hY : Y' ⊆ Y) :
    HasTwistBoundsOn a s U X' Y' c₀ c lam :=
  ⟨fun x hx ↦ h.norm_le x (hY hx), fun b hb hx ↦ h.mul_norm_D0_le b (bondsIn_mono hX hb) (hY hx),
    fun x hx μ ν hp ↦ h.mul_norm_grad_le x (hY hx) μ ν (hp.trans hX)⟩

/-- The bounds weaken with the constants. -/
theorem mono_const (h : HasTwistBoundsOn a s U X Y c₀ c lam) (h₀ : c₀ ≤ c₀') (hc : c ≤ c') :
    HasTwistBoundsOn a s U X Y c₀' c' lam :=
  ⟨fun x hx ↦ (h.norm_le x hx).trans h₀, fun b hb hx ↦ (h.mul_norm_D0_le b hb hx).trans hc,
    fun x hx μ ν hp ↦ (h.mul_norm_grad_le x hx μ ν hp).trans hc⟩

end HasTwistBoundsOn

end CoreLean.WilsonLoop
