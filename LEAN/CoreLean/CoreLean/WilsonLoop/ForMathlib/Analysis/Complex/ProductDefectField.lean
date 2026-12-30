module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.ProductDefect
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.CovariantDiff

/-!
# The defect of a product at a spacing

On a lattice of spacing `a` a product `Ψ` of fields, with the unit `0`, gives the field
`a⁻¹ Ψ(aA₁, aA₂) = A₁ + A₂ + a⁻¹ Φ(aA₁, aA₂)`, where `Φ(x, y) = Ψ(x, y) - x - y` is its defect. For
a function `Φ` with `Complex.IsProductDefect Φ s B` this file bounds the last term, its covariant
differences and their Hölder quotients at a scale `c ≥ a`: if `c ‖A_k‖ ≤ ϱ_k` and the differences of
`A_k` are at most `ϱ_k / c²`, then all three are of the order `(a / c) ϱ₁ ϱ₂`, with a loss of
`(c / a)^β` for the Hölder quotient of exponent `β`.

This is the analytic part of `lem:product-field` of the Supplement, for an abstract defect `Φ`. Not
proved here are the parts which concern the product `e^{iX} e^{iY}` of matrices: the instance
`Φ(X, Y) = -i log(e^{iX} e^{iY}) - X - Y`, its values in `𝔤ᶜ`, and the bound `B < 8/5` at `s = 1/4`,
which the numerical constants of the Supplement need.

## Main definitions

* `Complex.scaledDefect Φ a x y`: `a⁻¹ Φ(a x, a y)`.
* `Complex.productField Φ a A₁ A₂`: the field `a⁻¹ Φ(aA₁, aA₂)` on a set of bonds.

## Main statements

* `Complex.add_add_scaledDefect`: `a⁻¹ Ψ(aX, aY) = X + Y + a⁻¹ Φ(aX, aY)` for the defect `Φ` of `Ψ`.
* `Complex.IsProductDefect.scale_mul_norm_productField_le`: the bound of the field.
* `Complex.IsProductDefect.scale_sq_mul_norm_bondDiff_productField_le`: the bound of its covariant
  differences.
* `Complex.IsProductDefect.scale_sq_mul_norm_bondDiff_productField_sub_le`: the bound of their
  Hölder quotients.

## Implementation notes

The fields are functions on an arbitrary set of bonds, and the differences are
`LinearIsometry.bondDiff`, with isometric transports which commute with `Φ`. The constants are
`B / s²`, `4B / s²` and `8B / s²`.

A Mathlib candidate, for `Mathlib/Analysis/Complex/Schwarz.lean`, as an application of
`Complex.IsProductDefect`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`), `lem:product-field`, `eq:product-field`.
-/

public section

open Metric Set

open LinearIsometry (bondDiff)

namespace Complex

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The function `Φ` at the spacing `a`: `a⁻¹ Φ(a x, a y)`. -/
@[expose] noncomputable def scaledDefect (Φ : E × E' → F) (a : ℝ) (x : E) (y : E') : F :=
  (a : ℂ)⁻¹ • Φ ((a : ℂ) • x, (a : ℂ) • y)

/-- The field `a⁻¹ Φ(aA₁, aA₂)` on a set `ι` of bonds. If `Φ` is the defect of a product, it is the
field of the product minus `A₁ + A₂` (`Complex.add_add_scaledDefect`). -/
@[expose] noncomputable def productField {ι : Type*} (Φ : E × E' → F) (a : ℝ) (A₁ : ι → E)
    (A₂ : ι → E') (b : ι) : F :=
  scaledDefect Φ a (A₁ b) (A₂ b)

/-- The value of the field `a⁻¹ Φ(aA₁, aA₂)` at the bond `b`. -/
theorem productField_apply {ι : Type*} (Φ : E × E' → F) (a : ℝ) (A₁ : ι → E) (A₂ : ι → E')
    (b : ι) : productField Φ a A₁ A₂ b = scaledDefect Φ a (A₁ b) (A₂ b) := rfl

variable {a : ℝ}

/-- `‖a x‖ = a ‖x‖` for a real `a ≥ 0` acting as a complex scalar. -/
theorem norm_ofReal_smul_of_nonneg (ha : 0 ≤ a) (x : E) : ‖(a : ℂ) • x‖ = a * ‖x‖ := by
  rw [norm_smul, norm_real, Real.norm_of_nonneg ha]

/-- `a x` lies in the ball of radius `s` about zero iff `a ‖x‖ < s`, for `a ≥ 0`. -/
theorem ofReal_smul_mem_ball_zero_iff (ha : 0 ≤ a) {s : ℝ} {x : E} :
    (a : ℂ) • x ∈ ball (0 : E) s ↔ a * ‖x‖ < s := by
  rw [mem_ball_zero_iff, norm_ofReal_smul_of_nonneg ha]

/-- The field `a⁻¹ Ψ(aX, aY)` of a product is `X + Y` plus the scaled defect of the product. -/
theorem add_add_scaledDefect (ha : a ≠ 0) (Ψ : E × E → E) (x y : E) :
    x + y + scaledDefect (fun w ↦ Ψ w - w.1 - w.2) a x y =
      (a : ℂ)⁻¹ • Ψ ((a : ℂ) • x, (a : ℂ) • y) := by
  rw [scaledDefect, smul_sub, smul_sub, inv_smul_smul₀ (ofReal_ne_zero.2 ha),
    inv_smul_smul₀ (ofReal_ne_zero.2 ha)]
  abel

/-- `a⁻¹ Φ(aX, aY)` is holomorphic in the fields. -/
theorem IsProductDefect.differentiableOn_scaledDefect {Φ : E × E' → F} {s B : ℝ}
    (h : IsProductDefect Φ s B) (ha : 0 ≤ a) :
    DifferentiableOn ℂ (fun w : E × E' ↦ scaledDefect Φ a w.1 w.2)
      {w | a * ‖w.1‖ < s ∧ a * ‖w.2‖ < s} := by
  have hmaps : MapsTo (fun w : E × E' ↦ ((a : ℂ) • w.1, (a : ℂ) • w.2))
      {w | a * ‖w.1‖ < s ∧ a * ‖w.2‖ < s} (ball 0 s ×ˢ ball 0 s) := fun w hw ↦
    ⟨(ofReal_smul_mem_ball_zero_iff ha).2 hw.1, (ofReal_smul_mem_ball_zero_iff ha).2 hw.2⟩
  exact (h.differentiableOn.comp ((differentiable_fst.const_smul (a : ℂ)).prodMk
    (differentiable_snd.const_smul (a : ℂ))).differentiableOn hmaps).const_smul (a : ℂ)⁻¹

namespace IsProductDefect

variable {s B c ϱ₁ ϱ₂ : ℝ}

section Bound

variable {Φ : E × E' → F}

/-- `‖a⁻¹ Φ(aX, aY)‖ ≤ (B / s²) a ‖X‖ ‖Y‖`. -/
theorem norm_scaledDefect_le (h : IsProductDefect Φ s B) (ha : 0 < a) {x : E} {y : E'}
    (hx : a * ‖x‖ < s) (hy : a * ‖y‖ < s) :
    ‖scaledDefect Φ a x y‖ ≤ B / s ^ 2 * a * (‖x‖ * ‖y‖) := by
  rw [scaledDefect, ← ofReal_inv, norm_ofReal_smul_of_nonneg (inv_nonneg.2 ha.le),
    inv_mul_le_iff₀ ha]
  refine (h.norm_le_mul ?_ ?_).trans_eq ?_ <;> simp only [norm_ofReal_smul_of_nonneg ha.le]
  exacts [hx, hy, by ring]

/-- `‖a⁻¹ Φ(aX', aY') - a⁻¹ Φ(aX, aY)‖ ≤ (2B / s²) a (‖Y'‖ ‖X' - X‖ + ‖X‖ ‖Y' - Y‖)`. -/
theorem norm_scaledDefect_sub_le (h : IsProductDefect Φ s B) (hs : 0 < s) (ha : 0 < a)
    {x x' : E} {y y' : E'} (hx : a * ‖x‖ ≤ s / 2) (hx' : a * ‖x'‖ ≤ s / 2)
    (hy : a * ‖y‖ ≤ s / 2) (hy' : a * ‖y'‖ ≤ s / 2) :
    ‖scaledDefect Φ a x' y' - scaledDefect Φ a x y‖ ≤
      2 * B / s ^ 2 * a * (‖y'‖ * ‖x' - x‖ + ‖x‖ * ‖y' - y‖) := by
  rw [scaledDefect, scaledDefect, ← smul_sub, ← ofReal_inv,
    norm_ofReal_smul_of_nonneg (inv_nonneg.2 ha.le), inv_mul_le_iff₀ ha]
  refine (norm_sub_le (R := s / 2) (r := s / 2) (by rwa [add_halves]) (half_pos hs)
    ?_ ?_ ?_ ?_).trans_eq ?_ <;>
    simp only [← smul_sub, norm_ofReal_smul_of_nonneg ha.le]
  exacts [hx, hx', hy, hy', by field_simp; ring]

omit [NormedSpace ℂ E] in
/-- The size of the argument `aX` of `Φ` for `c ‖X‖ ≤ ϱ` at a scale `c ≥ a`. -/
private theorem mul_norm_le_half {ϱ : ℝ} (hac : a ≤ c) (hϱ : ϱ ≤ s / 2) {x : E}
    (hx : c * ‖x‖ ≤ ϱ) : a * ‖x‖ ≤ s / 2 :=
  (mul_le_mul_of_nonneg_right hac (norm_nonneg x)).trans (hx.trans hϱ)

/-- **`eq:product-field`, the first bound**: `c ‖a⁻¹ Φ(aX, aY)‖ ≤ (B / s²) (a / c) ϱ₁ ϱ₂` for
`c ‖X‖ ≤ ϱ₁` and `c ‖Y‖ ≤ ϱ₂`. -/
theorem scale_mul_norm_scaledDefect_le (h : IsProductDefect Φ s B) (hs : 0 < s) (ha : 0 < a)
    (hac : a ≤ c) (hϱ₁ : ϱ₁ ≤ s / 2) (hϱ₂ : ϱ₂ ≤ s / 2) {x : E} {y : E'} (hx : c * ‖x‖ ≤ ϱ₁)
    (hy : c * ‖y‖ ≤ ϱ₂) :
    c * ‖scaledDefect Φ a x y‖ ≤ B / s ^ 2 * (a / c) * (ϱ₁ * ϱ₂) := by
  have hc : 0 < c := ha.trans_le hac
  have hB := h.nonneg hs
  have h₁ := h.norm_scaledDefect_le ha ((mul_norm_le_half hac hϱ₁ hx).trans_lt (half_lt_self hs))
    ((mul_norm_le_half hac hϱ₂ hy).trans_lt (half_lt_self hs))
  calc c * ‖scaledDefect Φ a x y‖ ≤ c * (B / s ^ 2 * a * (‖x‖ * ‖y‖)) := by gcongr
    _ = B / s ^ 2 * (a / c) * ((c * ‖x‖) * (c * ‖y‖)) := by field_simp
    _ ≤ B / s ^ 2 * (a / c) * (ϱ₁ * ϱ₂) := by
        have : 0 ≤ ϱ₁ := (by positivity : 0 ≤ c * ‖x‖).trans hx
        gcongr

end Bound

variable {Φ : E × E → E}

/-- `a⁻¹ Φ(aX, aY)` commutes with a transport with which `Φ` commutes on the ball. -/
theorem map_scaledDefect (ha : 0 ≤ a) {T : E →ₗᵢ[ℂ] E}
    (hT : ∀ x ∈ ball (0 : E) s, ∀ y ∈ ball (0 : E) s, Φ (T x, T y) = T (Φ (x, y))) {x y : E}
    (hx : a * ‖x‖ < s) (hy : a * ‖y‖ < s) :
    T (scaledDefect Φ a x y) = scaledDefect Φ a (T x) (T y) := by
  simp only [scaledDefect, map_smul]
  rw [← hT _ ((ofReal_smul_mem_ball_zero_iff ha).2 hx) _
    ((ofReal_smul_mem_ball_zero_iff ha).2 hy), map_smul, map_smul]

/-- **`eq:product-field`, the second bound**: the covariant differences of `a⁻¹ Φ(aX, aY)` are at
most `(4B / s²) (a / c) ϱ₁ ϱ₂ / c²`, if those of `X` and `Y` are at most `ϱ₁ / c²` and
`ϱ₂ / c²`. -/
theorem scale_sq_mul_norm_covDiff_scaledDefect_le (h : IsProductDefect Φ s B) (hs : 0 < s)
    (ha : 0 < a) (hac : a ≤ c) (hϱ₁ : ϱ₁ ≤ s / 2) (hϱ₂ : ϱ₂ ≤ s / 2) {T : E →ₗᵢ[ℂ] E}
    (hT : ∀ x ∈ ball (0 : E) s, ∀ y ∈ ball (0 : E) s, Φ (T x, T y) = T (Φ (x, y)))
    {x x' y y' : E} (hx : c * ‖x‖ ≤ ϱ₁) (hx' : c * ‖x'‖ ≤ ϱ₁) (hy : c * ‖y‖ ≤ ϱ₂)
    (hy' : c * ‖y'‖ ≤ ϱ₂) (hdx : c ^ 2 * ‖T.covDiff (a : ℂ) x x'‖ ≤ ϱ₁)
    (hdy : c ^ 2 * ‖T.covDiff (a : ℂ) y y'‖ ≤ ϱ₂) :
    c ^ 2 * ‖T.covDiff (a : ℂ) (scaledDefect Φ a x y) (scaledDefect Φ a x' y')‖ ≤
      4 * B / s ^ 2 * (a / c) * (ϱ₁ * ϱ₂) := by
  have hc : 0 < c := ha.trans_le hac
  have hB := h.nonneg hs
  have hϱ₁' : 0 ≤ ϱ₁ := (by positivity : 0 ≤ c * ‖x‖).trans hx
  have hϱ₂' : 0 ≤ ϱ₂ := (by positivity : 0 ≤ c * ‖y‖).trans hy
  have hlip := h.norm_scaledDefect_sub_le hs ha (x := x) (x' := T x') (y := y) (y' := T y')
    (mul_norm_le_half hac hϱ₁ hx) (by simpa using mul_norm_le_half hac hϱ₁ hx')
    (mul_norm_le_half hac hϱ₂ hy)
    (by simpa using mul_norm_le_half hac hϱ₂ hy')
  rw [← map_scaledDefect ha.le hT ((mul_norm_le_half hac hϱ₁ hx').trans_lt (half_lt_self hs))
    ((mul_norm_le_half hac hϱ₂ hy').trans_lt (half_lt_self hs)), T.norm_map] at hlip
  rw [LinearIsometry.norm_covDiff, norm_real, Real.norm_of_nonneg ha.le] at hdx hdy ⊢
  calc c ^ 2 * (a⁻¹ * ‖T (scaledDefect Φ a x' y') - scaledDefect Φ a x y‖)
      ≤ c ^ 2 * (a⁻¹ * (2 * B / s ^ 2 * a * (‖y'‖ * ‖T x' - x‖ + ‖x‖ * ‖T y' - y‖))) := by gcongr
    _ = 2 * B / s ^ 2 * (a / c) * ((c * ‖y'‖) * (c ^ 2 * (a⁻¹ * ‖T x' - x‖)) +
          (c * ‖x‖) * (c ^ 2 * (a⁻¹ * ‖T y' - y‖))) := by field_simp
    _ ≤ 2 * B / s ^ 2 * (a / c) * (ϱ₂ * ϱ₁ + ϱ₁ * ϱ₂) := by gcongr
    _ = _ := by ring

section Field

variable {ι δ : Type*} {A₁ A₂ : ι → E} {src tgt : δ → ι} {T : δ → E →ₗᵢ[ℂ] E}

/-- **The field, the first bound of `eq:product-field`** for an abstract defect `Φ`: `g = a⁻¹ Φ(aA₁,
aA₂)` satisfies `c ‖g‖ ≤ (B / s²) (a / c) ϱ₁ ϱ₂`, if `c ‖A_k‖ ≤ ϱ_k ≤ s / 2` at a scale `c ≥ a`. -/
theorem scale_mul_norm_productField_le (h : IsProductDefect Φ s B) (hs : 0 < s) (ha : 0 < a)
    (hac : a ≤ c) (hϱ₁ : ϱ₁ ≤ s / 2) (hϱ₂ : ϱ₂ ≤ s / 2) (h₁ : ∀ b, c * ‖A₁ b‖ ≤ ϱ₁)
    (h₂ : ∀ b, c * ‖A₂ b‖ ≤ ϱ₂) (b : ι) :
    c * ‖productField Φ a A₁ A₂ b‖ ≤ B / s ^ 2 * (a / c) * (ϱ₁ * ϱ₂) :=
  h.scale_mul_norm_scaledDefect_le hs ha hac hϱ₁ hϱ₂ (h₁ b) (h₂ b)

/-- **The differences, the second bound of `eq:product-field`** for an abstract defect `Φ`: if also
the covariant differences of `A_k` are at most `ϱ_k / c²`, those of `g = a⁻¹ Φ(aA₁, aA₂)` satisfy
`c² ‖∇g‖ ≤ (4B / s²) (a / c) ϱ₁ ϱ₂`. -/
theorem scale_sq_mul_norm_bondDiff_productField_le (h : IsProductDefect Φ s B) (hs : 0 < s)
    (ha : 0 < a) (hac : a ≤ c) (hϱ₁ : ϱ₁ ≤ s / 2) (hϱ₂ : ϱ₂ ≤ s / 2)
    (hT : ∀ p, ∀ x ∈ ball (0 : E) s, ∀ y ∈ ball (0 : E) s, Φ (T p x, T p y) = T p (Φ (x, y)))
    (h₁ : ∀ b, c * ‖A₁ b‖ ≤ ϱ₁) (h₂ : ∀ b, c * ‖A₂ b‖ ≤ ϱ₂)
    (hd₁ : ∀ p, c ^ 2 * ‖bondDiff T (a : ℂ) src tgt A₁ p‖ ≤ ϱ₁)
    (hd₂ : ∀ p, c ^ 2 * ‖bondDiff T (a : ℂ) src tgt A₂ p‖ ≤ ϱ₂) (p : δ) :
    c ^ 2 * ‖bondDiff T (a : ℂ) src tgt (productField Φ a A₁ A₂) p‖ ≤
      4 * B / s ^ 2 * (a / c) * (ϱ₁ * ϱ₂) :=
  h.scale_sq_mul_norm_covDiff_scaledDefect_le hs ha hac hϱ₁ hϱ₂ (hT p) (h₁ (src p)) (h₁ (tgt p))
    (h₂ (src p)) (h₂ (tgt p)) (hd₁ p) (hd₂ p)

/-- **The Hölder quotients of the differences** (Supplement, `lem:product-field`, the third bound)
for an abstract defect `Φ`: the quotient of exponent `β` of `c² ∇g` at the scale `c`, for two
differences at a distance `d ≥ a` compared through an isometry `S`, is at most
`(8B / s²) (a / c)^(1 - β) ϱ₁ ϱ₂`. -/
theorem scale_sq_mul_norm_bondDiff_productField_sub_le (h : IsProductDefect Φ s B) (hs : 0 < s)
    (ha : 0 < a) (hac : a ≤ c) (hϱ₁ : ϱ₁ ≤ s / 2) (hϱ₂ : ϱ₂ ≤ s / 2)
    (hT : ∀ p, ∀ x ∈ ball (0 : E) s, ∀ y ∈ ball (0 : E) s, Φ (T p x, T p y) = T p (Φ (x, y)))
    (h₁ : ∀ b, c * ‖A₁ b‖ ≤ ϱ₁) (h₂ : ∀ b, c * ‖A₂ b‖ ≤ ϱ₂)
    (hd₁ : ∀ p, c ^ 2 * ‖bondDiff T (a : ℂ) src tgt A₁ p‖ ≤ ϱ₁)
    (hd₂ : ∀ p, c ^ 2 * ‖bondDiff T (a : ℂ) src tgt A₂ p‖ ≤ ϱ₂) {β d : ℝ} (hβ : 0 ≤ β)
    (hd : a ≤ d) (S : E →ₗᵢ[ℂ] E) (p q : δ) :
    c ^ 2 * ‖S (bondDiff T (a : ℂ) src tgt (productField Φ a A₁ A₂) q) -
        bondDiff T (a : ℂ) src tgt (productField Φ a A₁ A₂) p‖ ≤
      8 * B / s ^ 2 * (a / c) ^ (1 - β) * (ϱ₁ * ϱ₂) * (d / c) ^ β := by
  have hc : 0 < c := ha.trans_le hac
  have hdiff := h.scale_sq_mul_norm_bondDiff_productField_le hs ha hac hϱ₁ hϱ₂ hT h₁ h₂ hd₁ hd₂
  have hpow : (c / a) ^ β * (a / c) = (a / c) ^ (1 - β) := by
    rw [Real.rpow_sub (by positivity), Real.rpow_one, ← inv_div a c,
      Real.inv_rpow (by positivity), div_eq_mul_inv (a / c) ((a / c) ^ β), mul_comm]
  refine (S.mul_norm_map_sub_le_rpow ha hc hd (sq_nonneg c) hβ (hdiff p) (hdiff q)).trans_eq ?_
  rw [← hpow]
  ring

end Field

end IsProductDefect

end Complex
