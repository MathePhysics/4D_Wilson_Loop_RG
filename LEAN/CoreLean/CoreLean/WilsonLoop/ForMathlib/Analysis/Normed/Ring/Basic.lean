module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Tactic.NoncommRing

/-!
# Products in a normed ring: differences and deviations from `1`

Two products of factors of norm at most `1` in a seminormed commutative ring differ by at most
the sum of the differences of their factors: `‖∏ a - ∏ b‖ ≤ ∑ ‖a i - b i‖`; so do ordered
products along a list in a noncommutative seminormed ring with `‖1‖ = 1`.  In any seminormed
ring, commutative or not, a product deviates from `1` by at most
`∏ (1 + ‖W_l - 1‖) - 1` ([WL] `eq:product-deviation`).

## Main results

* `Finset.norm_prod_sub_prod_le`: `‖∏_{i ∈ s} a i - ∏_{i ∈ s} b i‖ ≤ ∑_{i ∈ s} ‖a i - b i‖` if
  `‖a i‖, ‖b i‖ ≤ 1` on `s`.
* `List.norm_prod_sub_one_le`: `‖W₁ ⋯ W_m - 1‖ ≤ ∏_l (1 + ‖W_l - 1‖) - 1`
  ([WL] `eq:product-deviation`), and `List.norm_prod_map_one_add_sub_one_le`, the same for
  `W_l = 1 + a_l`.
* `List.norm_prod_sub_one_le_pow`: `‖W₁ ⋯ W_m - 1‖ ≤ (1 + t)^m - 1` if `‖W_l - 1‖ ≤ t`.
* `List.norm_prod_map_sub_prod_map_le`: `‖∏_l f l - ∏_l g l‖ ≤ ∑_l ‖f l - g l‖` along a list, if
  `‖f l‖, ‖g l‖ ≤ 1`, in a seminormed ring with `‖1‖ = 1`; `List.norm_prod_le_one`.
* `Units.norm_mul_inv_sub_one_le`, `Units.norm_inv_mul_sub_one_le`: `‖x u⁻¹ - 1‖` and
  `‖u⁻¹ x - 1‖` are at most `(δ₁ + δ₂)/(1 - δ₂)` if `‖x - 1‖ ≤ δ₁` and `‖u - 1‖ ≤ δ₂ < 1`;
  `Units.norm_inv_sub_one_le`, the case `x = 1`.

## Implementation notes

The ordered version, with absolute values, is `Finset.abs_prod_sub_prod_le`
(`CoreLean.WilsonLoop.ForMathlib.Algebra.Order.BigOperators.Ring.Finset`).

The product deviation is stated for lists, whose products need not commute, and with the
factor `‖W_l - 1‖ + 1` rather than `‖1‖`-dependent bounds, so that it holds in every seminormed
ring (also when `‖1‖ ≠ 1`, as for the matrices of size `0`).  Mathlib's
`Finset.norm_prod_one_add_sub_one_le` is the weaker bound `exp (∑ ‖a_i‖) - 1` in a normed
commutative ring.

A Mathlib candidate, for `Mathlib/Analysis/Normed/Ring/Basic.lean`.

## References

* [WL] `Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `eq:product-deviation`.
-/

@[expose] public section

namespace List

variable {R : Type*} [SeminormedRing R]

/-- A product of factors of norm at most `1` has norm at most `1`. -/
theorem norm_prod_le_one [NormOneClass R] {l : List R} (h : ∀ W ∈ l, ‖W‖ ≤ 1) :
    ‖l.prod‖ ≤ 1 := by
  induction l with
  | nil => simp
  | cons W l ih =>
    simp only [mem_cons, forall_eq_or_imp] at h
    rw [prod_cons]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (ih h.2)).trans h.1)

/-- **Two products of factors of norm at most `1` along the same list differ by at most the sum of
the differences of the factors**, in every seminormed ring with `‖1‖ = 1`: the noncommutative form
of `Finset.norm_prod_sub_prod_le`.  Upstream's `CoreLean.DataExtensionArith.norm_list_prod_sub_le`
is the case of a list of pairs in a normed ring, and `CoreLean.DataExtensionArith.plaquette_four`
its case of four factors, the bound `4t` for the plaquettes. -/
theorem norm_prod_map_sub_prod_map_le [NormOneClass R] {β : Type*} (l : List β) {f g : β → R}
    (hf : ∀ b ∈ l, ‖f b‖ ≤ 1) (hg : ∀ b ∈ l, ‖g b‖ ≤ 1) :
    ‖(l.map f).prod - (l.map g).prod‖ ≤ (l.map fun b ↦ ‖f b - g b‖).sum := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [mem_cons, forall_eq_or_imp] at hf hg
    have hG : ‖(l.map g).prod‖ ≤ 1 :=
      norm_prod_le_one fun W hW ↦ by obtain ⟨c, hc, rfl⟩ := mem_map.1 hW; exact hg.2 c hc
    rw [map_cons, map_cons, map_cons, prod_cons, prod_cons, sum_cons]
    calc ‖f b * (l.map f).prod - g b * (l.map g).prod‖
        = ‖(f b - g b) * (l.map g).prod + f b * ((l.map f).prod - (l.map g).prod)‖ := by
          congr 1
          noncomm_ring
      _ ≤ ‖f b - g b‖ * ‖(l.map g).prod‖ + ‖f b‖ * ‖(l.map f).prod - (l.map g).prod‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ ‖f b - g b‖ + (l.map fun b ↦ ‖f b - g b‖).sum :=
          add_le_add (mul_le_of_le_one_right (norm_nonneg _) hG)
            ((mul_le_of_le_one_left (norm_nonneg _) hf.1).trans (ih hf.2 hg.2))

end List

namespace Finset

variable {ι R : Type*} [SeminormedCommRing R] [NormOneClass R]

/-- The difference of two products of factors of norm at most `1` is at most the sum of the
differences of the factors: `List.norm_prod_map_sub_prod_map_le` along `s.toList`. -/
theorem norm_prod_sub_prod_le (s : Finset ι) {a b : ι → R} (ha : ∀ i ∈ s, ‖a i‖ ≤ 1)
    (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  simpa only [Finset.prod_map_toList, Finset.sum_map_toList] using
    List.norm_prod_map_sub_prod_map_le s.toList (fun i hi ↦ ha i (Finset.mem_toList.1 hi))
      (fun i hi ↦ hb i (Finset.mem_toList.1 hi))

end Finset

namespace List

variable {R : Type*} [SeminormedRing R]

/-- [WL] `eq:product-deviation`: a product deviates from `1` by at most
`∏_l (1 + ‖W_l - 1‖) - 1`. -/
theorem norm_prod_sub_one_le (l : List R) :
    ‖l.prod - 1‖ ≤ (l.map fun W ↦ 1 + ‖W - 1‖).prod - 1 := by
  induction l with
  | nil => simp
  | cons W l ih =>
    rw [prod_cons, map_cons, prod_cons]
    calc ‖W * l.prod - 1‖ = ‖(W - 1) * (l.prod - 1) + (W - 1) + (l.prod - 1)‖ := by
          congr 1
          noncomm_ring
      _ ≤ ‖W - 1‖ * ‖l.prod - 1‖ + ‖W - 1‖ + ‖l.prod - 1‖ :=
          (norm_add₃_le).trans (by gcongr; exact norm_mul_le _ _)
      _ = (1 + ‖W - 1‖) * (1 + ‖l.prod - 1‖) - 1 := by ring
      _ ≤ (1 + ‖W - 1‖) * (l.map fun W ↦ 1 + ‖W - 1‖).prod - 1 := by
          gcongr
          linarith

/-- [WL] `eq:product-deviation` in the form `‖∏_l (1 + a_l) - 1‖ ≤ ∏_l (1 + ‖a_l‖) - 1`. -/
theorem norm_prod_map_one_add_sub_one_le (l : List R) :
    ‖(l.map (1 + ·)).prod - 1‖ ≤ (l.map fun a ↦ 1 + ‖a‖).prod - 1 := by
  have h := norm_prod_sub_one_le (l.map (1 + ·))
  rw [map_map] at h
  convert h using 4
  funext a
  simp

/-- A product of `m` factors within `t` of `1` is within `(1 + t)^m - 1` of `1`. -/
theorem norm_prod_sub_one_le_pow {l : List R} {t : ℝ} (h : ∀ W ∈ l, ‖W - 1‖ ≤ t) :
    ‖l.prod - 1‖ ≤ (1 + t) ^ l.length - 1 := by
  refine (norm_prod_sub_one_le l).trans (sub_le_sub_right ?_ 1)
  induction l with
  | nil => simp
  | cons W l ih =>
    simp only [mem_cons, forall_eq_or_imp] at h
    rw [map_cons, prod_cons, length_cons, pow_succ']
    exact mul_le_mul (by linarith [h.1]) (ih h.2)
      (prod_nonneg fun x hx ↦ by obtain ⟨V, -, rfl⟩ := mem_map.1 hx; positivity)
      (by linarith [h.1, norm_nonneg (W - 1)])
end List

namespace Units

variable {R : Type*} [SeminormedRing R]

/-- **The quotient of two elements near `1`**: if `‖x - 1‖ ≤ δ₁` and the unit `u` has
`‖u - 1‖ ≤ δ₂ < 1`, then `‖x u⁻¹ - 1‖ ≤ (δ₁ + δ₂)/(1 - δ₂)`.  The bound uses no norm of `1`:
`e = x u⁻¹ - 1` solves `e = (x - u) - e (u - 1)`. -/
theorem norm_mul_inv_sub_one_le (x : R) (u : Rˣ) {δ₁ δ₂ : ℝ} (hx : ‖x - 1‖ ≤ δ₁)
    (hu : ‖(u : R) - 1‖ ≤ δ₂) (hδ₂ : δ₂ < 1) :
    ‖x * ↑u⁻¹ - 1‖ ≤ (δ₁ + δ₂) / (1 - δ₂) := by
  set e := x * ↑u⁻¹ - 1
  have he : e = (x - 1) - (u - 1) - e * (u - 1) := by
    have h1 : (↑u⁻¹ : R) * u = 1 := u.inv_mul
    have : e * u = x - u := by
      simp only [e, sub_mul, mul_assoc, h1, mul_one, one_mul]
    calc e = e * u - e * (u - 1) := by noncomm_ring
      _ = (x - 1) - (u - 1) - e * (u - 1) := by rw [this]; abel
  have hle : ‖e‖ ≤ δ₁ + δ₂ + ‖e‖ * δ₂ := by
    calc ‖e‖ = ‖(x - 1) - (u - 1) - e * (u - 1)‖ := by rw [← he]
      _ ≤ ‖x - 1‖ + ‖(u : R) - 1‖ + ‖e‖ * ‖(u : R) - 1‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_mul_le _ _))
      _ ≤ δ₁ + δ₂ + ‖e‖ * δ₂ := by gcongr
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- **The left quotient of two elements near `1`**: if `‖x - 1‖ ≤ δ₁` and the unit `u` has
`‖u - 1‖ ≤ δ₂ < 1`, then `‖u⁻¹ x - 1‖ ≤ (δ₁ + δ₂)/(1 - δ₂)`; `e = u⁻¹ x - 1` solves
`e = (x - u) - (u - 1) e`. -/
theorem norm_inv_mul_sub_one_le (x : R) (u : Rˣ) {δ₁ δ₂ : ℝ} (hx : ‖x - 1‖ ≤ δ₁)
    (hu : ‖(u : R) - 1‖ ≤ δ₂) (hδ₂ : δ₂ < 1) :
    ‖↑u⁻¹ * x - 1‖ ≤ (δ₁ + δ₂) / (1 - δ₂) := by
  set e := ↑u⁻¹ * x - 1
  have he : e = (x - 1) - (u - 1) - (u - 1) * e := by
    have h1 : (u : R) * ↑u⁻¹ = 1 := u.mul_inv
    have : (u : R) * e = x - u := by
      simp only [e, mul_sub, ← mul_assoc, h1, one_mul, mul_one]
    calc e = u * e - (u - 1) * e := by noncomm_ring
      _ = (x - 1) - (u - 1) - (u - 1) * e := by rw [this]; abel
  have hle : ‖e‖ ≤ δ₁ + δ₂ + δ₂ * ‖e‖ := by
    calc ‖e‖ = ‖(x - 1) - (u - 1) - (u - 1) * e‖ := by rw [← he]
      _ ≤ ‖x - 1‖ + ‖(u : R) - 1‖ + ‖(u : R) - 1‖ * ‖e‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_mul_le _ _))
      _ ≤ δ₁ + δ₂ + δ₂ * ‖e‖ := by gcongr
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- **The inverse of a unit near `1`**: if `‖u - 1‖ ≤ δ < 1`, then
`‖u⁻¹ - 1‖ ≤ δ/(1 - δ)`.  For `δ ≤ 1/2` this gives `‖u⁻¹ - 1‖ ≤ 2δ`, the bound of upstream's
`CoreLean.CubeGaugeArith.norm_inv_sub_one_le` (which proves, in a complete normed ring with
`‖1‖ = 1`, that `u` is invertible as well). -/
theorem norm_inv_sub_one_le (u : Rˣ) {δ : ℝ} (hu : ‖(u : R) - 1‖ ≤ δ) (hδ : δ < 1) :
    ‖(↑u⁻¹ : R) - 1‖ ≤ δ / (1 - δ) := by
  simpa using norm_mul_inv_sub_one_le 1 u (δ₁ := 0) (by simp) hu hδ

end Units
