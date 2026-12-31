module

public import CoreLean.WilsonLoop.Core.BoxFreeBonds
public import CoreLean.WilsonLoop.Core.FreeDataGradient
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.PiLpSingle

/-!
# Critical points of two gradients on the free bonds — Supplement `lem:two-run-free-data`

The least actions of two runs at the same outer data have gradients `A` and `B` on the fields of the
free bonds of a box, with zeros `x` and `y`. At one field the two gradients are compared by
`lem:two-run-multipliers` bond by bond: the difference, tested with a field carried by one bond, is
the pairing of that field with the difference of the multipliers. The strong monotonicity of `A`
alone turns this into a bound of `y - x`, linear in the difference of the gradients.

## Main statements

* `norm_sub_le_of_single_gradient_tests`: `‖y - x‖ ≤ √#I c / m`, if `A` is strongly monotone with
  the constant `m` and `A y - B y` is at most `c` on the fields carried by one point.
* `le_mul_pow_six_of_card_le`: the powers of `ℓ` for at most `k ℓ⁴` bonds and `m = (8 ℓ⁴)⁻¹ / 2`.
* `GaugeGroup.LieSpace.norm_val_sub_le_of_card_le`: the bound in the operator norm at each bond.
* `CubeSystem.IsFreeDataRegion.norm_val_sub_le_of_single_gradient_tests`: `eq:two-run-free-data`
  from the bound of the gradients at single bonds, on the free bonds of Core `prop:free-data`.

## Implementation notes

* The monotonicity is a hypothesis on a set `s`, which need not be convex. For the ball of Core
  `prop:free-data` it is `Convex.le_inner_sub_of_norm_fderiv_sub_le`, with `m = κ / 2`.
* The Supplement counts at most `5 ℓ⁴` bonds, and `Scales.card_bondsMeeting_le` gives `8 ℓ⁴`. The
  number `k` in `k ℓ⁴` is a parameter, and `√k` enters the constant of the lemma.
* The fields are real, with values in `𝔤`, so the operator norm costs `√N`, as in the Supplement.

## References

* Supplement `lem:two-run-free-data`, `eq:two-run-free-data`, `lem:two-run-multipliers`.
* Core `prop:free-data`, "The second derivative" and "The contraction".
-/

@[expose] public section

open Finset
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

namespace PiLp

variable {I : Type*} [Fintype I] [DecidableEq I] {E : I → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)]

/-- A vector of a finite `ℓ²` product whose inner products with the vectors `t` carried by one
point are at most `c ‖t‖` has norm at most `√#I c`. -/
theorem norm_le_sqrt_card_mul_of_inner_single {d : PiLp 2 E} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, ∀ t : E i, |⟪d, PiLp.single 2 i t⟫| ≤ c * ‖t‖) :
    ‖d‖ ≤ Real.sqrt (Fintype.card I) * c := by
  have hd (i : I) : ‖d i‖ ≤ c := by
    have hi := (le_abs_self _).trans (h i (d i))
    rw [inner_single_right, real_inner_self_eq_norm_mul_norm] at hi
    rcases (norm_nonneg (d i)).eq_or_lt with h0 | h0
    · exact h0 ▸ hc
    · exact le_of_mul_le_mul_right hi h0
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), PiLp.norm_sq_eq_of_L2, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hd i) 2

end PiLp

namespace CoreLean

namespace WilsonLoop

/-- **Zeros of two gradients** (Supplement `lem:two-run-free-data`, the first display of the proof).
Let `x` and `y` be zeros of `A` and `B`, with `A` strongly monotone on a set which contains both.
If `A y - B y` is at most `c` on the vectors carried by one point, then `‖y - x‖ ≤ √#I c / m`.
Nothing is assumed on `B` away from `y`. -/
theorem norm_sub_le_of_single_gradient_tests {I : Type*} {E : I → Type*} [Fintype I]
    [DecidableEq I] [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    {A B : PiLp 2 E → PiLp 2 E} {s : Set (PiLp 2 E)} {x y : PiLp 2 E} {m c : ℝ}
    (hm : 0 < m) (hc : 0 ≤ c) (hx : x ∈ s) (hy : y ∈ s) (hAx : A x = 0) (hBy : B y = 0)
    (hA : ∀ u ∈ s, ∀ v ∈ s, m * ‖u - v‖ ^ 2 ≤ ⟪A u - A v, u - v⟫)
    (hAB : ∀ i, ∀ t : E i, |⟪A y - B y, PiLp.single 2 i t⟫| ≤ c * ‖t‖) :
    ‖y - x‖ ≤ Real.sqrt (Fintype.card I) * c / m := by
  have hgrad := PiLp.norm_le_sqrt_card_mul_of_inner_single hc hAB
  have hmono := (hA y hy x hx).trans (real_inner_le_norm _ _)
  rw [hBy, sub_zero] at hgrad
  rw [hAx, sub_zero] at hmono
  rw [le_div_iff₀' hm]
  refine le_trans ?_ hgrad
  rcases (norm_nonneg (y - x)).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_right (by linarith only [hmono]) h0

/-- **The powers of the side of the box** (Supplement `lem:two-run-free-data`, the end of the
proof): `√n ≤ √k ℓ²` and the inverse of `κ_𝒮 / 2 = (8 ℓ⁴)⁻¹ / 2` give `16 √k ℓ⁶`. The Supplement
has `k = 5`. -/
theorem le_mul_pow_six_of_card_le {k ℓ D ε δ X : ℝ} {n : ℕ} (hD : 0 ≤ D) (hε : 0 ≤ ε)
    (hδ : 0 ≤ δ) (hn : (n : ℝ) ≤ k * ℓ ^ 4)
    (hX : X ≤ Real.sqrt n * (D * ε * δ) / ((8 * ℓ ^ 4)⁻¹ / 2)) :
    X ≤ 16 * (Real.sqrt k * D) * ℓ ^ 6 * ε * δ := by
  have hsqrt : Real.sqrt n ≤ Real.sqrt k * ℓ ^ 2 := by
    refine (Real.sqrt_le_sqrt hn).trans_eq ?_
    rw [Real.sqrt_mul' _ (by positivity), show ℓ ^ 4 = (ℓ ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg ℓ)]
  calc X ≤ Real.sqrt n * (D * ε * δ) * (16 * ℓ ^ 4) := by
        refine hX.trans_eq ?_
        rw [div_div_eq_mul_div, div_inv_eq_mul]
        ring
    _ ≤ Real.sqrt k * ℓ ^ 2 * (D * ε * δ) * (16 * ℓ ^ 4) := by gcongr
    _ = _ := by ring

end WilsonLoop

namespace GaugeGroup.LieSpace

open WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}

/-- **From the `ℓ²` norm to the operator norm at each bond** (Supplement `lem:two-run-free-data`,
`‖·‖_∞ ≤ √N ‖·‖₂`), for real fields on a set of at most `k ℓ⁴` bonds. -/
theorem norm_val_sub_le_of_card_le {ι : Type*} {S : Finset ι} {x y : L2 hG S} {k ℓ D ε δ : ℝ}
    (hD : 0 ≤ D) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hS : (#S : ℝ) ≤ k * ℓ ^ 4)
    (h : ‖y - x‖ ≤ Real.sqrt #S * (D * ε * δ) / ((8 * ℓ ^ 4)⁻¹ / 2)) (i : S) :
    ‖val (y i) - val (x i)‖ ≤
      Real.sqrt N * (16 * (Real.sqrt k * D) * ℓ ^ 6 * ε * δ) := by
  rw [← map_sub]
  refine (norm_val_le _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  exact (PiLp.norm_apply_le (y - x) i).trans (le_mul_pow_six_of_card_le hD hε hδ hS h)

end GaugeGroup.LieSpace

namespace WilsonLoop

open GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {C : CubeSystem} {n : ℕ}
  {hn : n ≤ C.k} {Z Λ : Finset (Site C.size)}

/-- **The critical fields with free data of two runs** (Supplement `eq:two-run-free-data`), from the
comparison of the gradients at single bonds. On the free bonds of a box of Core `prop:free-data`,
of side at most `ℓ = 100 M`, let `x` and `y` be zeros of the gradients `A` and `B`, with `A`
strongly monotone with the constant `κ_𝒮 / 2`, `κ_𝒮 = (8 ℓ⁴)⁻¹`. If `A y - B y` is at most `D ε δ`
on the fields carried by one bond (`lem:two-run-multipliers`, with `δ = (a₀ / a_n)^κ`), then `y - x`
is at most a constant times `D ℓ⁶ ε δ` at every bond. -/
theorem CubeSystem.IsFreeDataRegion.norm_val_sub_le_of_single_gradient_tests
    (h : C.IsFreeDataRegion n hn Z Λ)
    {A B : LieSpace.L2 hG (C.freeBonds n hn Λ) → LieSpace.L2 hG (C.freeBonds n hn Λ)}
    {s : Set (LieSpace.L2 hG (C.freeBonds n hn Λ))}
    {x y : LieSpace.L2 hG (C.freeBonds n hn Λ)} {D ε δ : ℝ}
    (hD : 0 ≤ D) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hx : x ∈ s) (hy : y ∈ s) (hAx : A x = 0)
    (hBy : B y = 0)
    (hA : ∀ u ∈ s, ∀ v ∈ s,
      (8 * (100 * (C.M : ℝ)) ^ 4)⁻¹ / 2 * ‖u - v‖ ^ 2 ≤ ⟪A u - A v, u - v⟫)
    (hAB : ∀ b, ∀ t : LieSpace hG, |⟪A y - B y, PiLp.single 2 b t⟫| ≤ D * ε * δ * ‖t‖)
    (b : C.freeBonds n hn Λ) :
    ‖val (y b) - val (x b)‖ ≤
      Real.sqrt N * (16 * (Real.sqrt 8 * D) * (100 * (C.M : ℝ)) ^ 6 * ε * δ) := by
  have hM : (0 : ℝ) < C.M := mod_cast (pow_pos C.L_pos _ : 0 < C.M)
  have hcard : (#(C.freeBonds n hn Λ) : ℝ) ≤ 8 * (100 * (C.M : ℝ)) ^ 4 :=
    mod_cast (card_le_card sdiff_subset).trans h.card_bondsMeeting_le
  refine norm_val_sub_le_of_card_le hD hε hδ hcard ?_ b
  simpa only [Fintype.card_coe] using
    norm_sub_le_of_single_gradient_tests (by positivity) (by positivity) hx hy hAx hBy hA hAB

end WilsonLoop

end CoreLean
