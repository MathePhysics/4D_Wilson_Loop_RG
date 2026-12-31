module

public import CoreLean.SequenceAverages
public import CoreLean.WilsonLoop.GaugeGroup.LieSpace
import CoreLean.WilsonLoop.GaugeGroup.LieL2Pairing
import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.PolydiscBounds

/-!
# The multipliers of two runs through test fields — Supplement `lem:two-run-multipliers`

The multipliers `μ^A`, `μ^B` of two critical configurations are functions on the bonds of the
layers. They are compared by duality (BALABAN_SUPPLEMENT.tex, `lem:two-run-multipliers`): for a
family of test fields which is linear in a function `u` on the bonds, the tested currents are
`p(u) = Σ_c a_c⁴ ⟪μ^A(c), (A u)(c)⟫` and `q(u) = Σ_c a_c⁴ ⟪μ^B(c), (B u)(c)⟫`. With the notation of
the source, `B = K_B = Q^B(U^B) ℱ^B` and `A = K_A = Q^A(U^A) Q₁ ℱ^B`.

## Main statements

* `mul_norm_le_of_single_tests`: the duality. If `u ↦ Σ_i w_i ⟪z_i, (B u)_i⟫` is at most
  `K η_i ‖v‖` at the functions supported at one index, and these functions have preimages under `B`
  with the weighted `ℓ¹` bound `C η_i ‖v‖`, then `w_i ‖z_i‖ ≤ C K η_i`.
* `abs_sum_inner_sub_single_le_of_layer_tests`: the bracket
  `(q - p)(u) - Σ_i a_i⁴ ⟪x_i, ((B - A) u)_i⟫` at one bond.
* `mul_norm_sub_le_of_layer_tests`: `a_i³ ‖y_i - x_i‖ ≤ C (D + J H) δ_i`.
* `SequenceIndex.re_pairLB_val`: the pairing of the layers with a `𝔤`-valued function is the
  weighted sum of the scalar products of `𝔤`.
* `mul_norm_multiplier_sub_le_of_layer_tests`: the comparison for functions on the bonds of the
  layers with values in `𝔤`, with the factor `(a₀/a_c)^κ` of `eq:two-run-multipliers`.

## Implementation notes

* The source writes the difference of the multipliers with the inverses of both `K_A` and `K_B`.
  Here the difference `K_B - K_A` is tested against `μ^A`, so that only preimages under `K_B` enter.
  They need not be unique.
* The preimage bound is a bound of the weighted *column* sums of an inverse of `B`. A bound of the
  rows, that is of the operator norm for a weighted sup norm, does not give it.
* The weights are those of the bond at hand. One reference scale for all bonds would lose the
  power `a_c^{-3}` in the conclusion.
* The bounds of the tests are hypotheses here. For the two runs they are the estimates of the
  bump functions, of the tested curvature and of the averages in the proof of
  `lem:two-run-multipliers`. The bound `J` is one of the multiplier `μ^A` itself: a multiplier is
  only determined by its current up to the kernel of the transposed average, so that a bound of the
  current alone does not give it for every choice.

## References

* BALABAN_SUPPLEMENT.tex, `lem:two-run-multipliers`, `eq:two-run-multipliers`.
* BALABAN_CORE.tex, `lem:critical-current`, `lem:function-field`.
-/

@[expose] public section

open Finset
open scoped RealInnerProductSpace

namespace CoreLean.WilsonLoop

section Duality

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **A function is bounded by its tests at one index** (the duality of Supplement
`lem:two-run-multipliers`). Let `Σ_j w_j ⟪z_j, (B u)_j⟫` be at most `K η_i ‖v‖` in absolute value at
the function `u` with the value `v` at `i` and zero elsewhere. If each of these functions has a
preimage `u` under `B` with `Σ_j η_j ‖u_j‖ ≤ C η_i ‖v‖`, then `w_i ‖z_i‖ ≤ C K η_i`. -/
theorem mul_norm_le_of_single_tests {E F : I → Type*}
    [∀ i, SeminormedAddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    {w η : I → ℝ} {B : (∀ i, E i) →ₗ[ℝ] (∀ i, F i)} {z : ∀ i, F i} {K C : ℝ}
    (hη : ∀ i, 0 ≤ η i) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (htest : ∀ i v, |∑ j, w j * ⟪z j, B (Pi.single i v) j⟫| ≤ K * η i * ‖v‖)
    (hinv : ∀ i v, ∃ u, B u = Pi.single i v ∧ ∑ j, η j * ‖u j‖ ≤ C * η i * ‖v‖) (i : I) :
    w i * ‖z i‖ ≤ C * K * η i := by
  rcases (norm_nonneg (z i)).eq_or_lt with hz | hz
  · rw [← hz, mul_zero]
    exact mul_nonneg (mul_nonneg hC hK) (hη i)
  obtain ⟨u, hu, hub⟩ := hinv i (z i)
  let φ : (∀ i, E i) →ₗ[ℝ] ℝ := ∑ j, w j • innerₛₗ ℝ (z j) ∘ₗ LinearMap.proj j ∘ₗ B
  have hφ (u : ∀ i, E i) : φ u = ∑ j, w j * ⟪z j, B u j⟫ := by simp [φ]
  have hval : φ u = w i * ‖z i‖ * ‖z i‖ := by
    rw [hφ, hu, sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp),
      Pi.single_eq_same, real_inner_self_eq_norm_sq]
    ring
  refine le_of_mul_le_mul_right ?_ hz
  calc w i * ‖z i‖ * ‖z i‖ ≤ ‖φ u‖ := hval ▸ Real.le_norm_self _
    _ ≤ ∑ j, K * η j * ‖u j‖ := φ.norm_apply_le_sum_of_single fun j ↦ by
        rw [hφ]; exact htest j (u j)
    _ = K * ∑ j, η j * ‖u j‖ := by simp only [mul_sum, mul_assoc]
    _ ≤ K * (C * η i * ‖z i‖) := mul_le_mul_of_nonneg_left hub hK
    _ = C * K * η i * ‖z i‖ := by ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {a δ : I → ℝ} {A B : (I → E) →ₗ[ℝ] (I → E)} {x y : I → E} {p q : (I → E) →ₗ[ℝ] ℝ} {J D H : ℝ}

/-- **The bracket of Supplement `lem:two-run-multipliers` at one bond.** Let the tested currents of
the two runs differ by at most `D a_i δ_i ‖v‖` at the function with the value `v` at the bond `i`,
and the operators `A` and `B` by at most `H a_i δ_i ‖v‖` in the weighted `ℓ¹` norm, and let
`a_i³ ‖x_i‖ ≤ J`. Then `Σ_j a_j⁴ ⟪y_j - x_j, (B u)_j⟫` is at most `(D + J H) a_i δ_i ‖v‖` there. -/
theorem abs_sum_inner_sub_single_le_of_layer_tests (ha : ∀ i, 0 ≤ a i) (hJ : 0 ≤ J)
    (hp : ∀ u, p u = ∑ i, a i ^ 4 * ⟪x i, A u i⟫)
    (hq : ∀ u, q u = ∑ i, a i ^ 4 * ⟪y i, B u i⟫)
    (hx : ∀ i, a i ^ 3 * ‖x i‖ ≤ J)
    (hpq : ∀ i v, |(q - p) (Pi.single i v)| ≤ D * a i * δ i * ‖v‖)
    (hAB : ∀ i v, ∑ j, a j * ‖(B - A) (Pi.single i v) j‖ ≤ H * a i * δ i * ‖v‖) (i : I) (v : E) :
    |∑ j, a j ^ 4 * ⟪y j - x j, B (Pi.single i v) j⟫| ≤ (D + J * H) * (a i * δ i) * ‖v‖ := by
  set u : I → E := Pi.single i v with hu
  have hsplit : ∑ j, a j ^ 4 * ⟪y j - x j, B u j⟫ =
      (q - p) u - ∑ j, a j ^ 4 * ⟪x j, (B - A) u j⟫ := by
    simp only [LinearMap.sub_apply, hp, hq, Pi.sub_apply, inner_sub_left, inner_sub_right, mul_sub,
      sum_sub_distrib]
    ring
  have hterm (j : I) : |a j ^ 4 * ⟪x j, (B - A) u j⟫| ≤ J * (a j * ‖(B - A) u j‖) := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg (ha j) 4)]
    calc a j ^ 4 * |⟪x j, (B - A) u j⟫| ≤ a j ^ 4 * (‖x j‖ * ‖(B - A) u j‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (pow_nonneg (ha j) 4)
      _ = a j ^ 3 * ‖x j‖ * (a j * ‖(B - A) u j‖) := by ring
      _ ≤ J * (a j * ‖(B - A) u j‖) :=
          mul_le_mul_of_nonneg_right (hx j) (mul_nonneg (ha j) (norm_nonneg _))
  have hsum : |∑ j, a j ^ 4 * ⟪x j, (B - A) u j⟫| ≤ J * (H * a i * δ i * ‖v‖) :=
    calc _ ≤ ∑ j, J * (a j * ‖(B - A) u j‖) :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ hterm j)
      _ = J * ∑ j, a j * ‖(B - A) u j‖ := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hAB i v) hJ
  calc |∑ j, a j ^ 4 * ⟪y j - x j, B u j⟫|
      ≤ |(q - p) u| + |∑ j, a j ^ 4 * ⟪x j, (B - A) u j⟫| := hsplit ▸ abs_sub _ _
    _ ≤ D * a i * δ i * ‖v‖ + J * (H * a i * δ i * ‖v‖) := add_le_add (hpq i v) hsum
    _ = (D + J * H) * (a i * δ i) * ‖v‖ := by ring

/-- **The multipliers of two runs through tests at one bond** (the conclusion of the proof of
Supplement `lem:two-run-multipliers`). The functions `x`, `y` on the bonds are the multipliers of
the runs A and B, and `p`, `q` are the currents tested with the two families of fields. `A` and `B`
are the averages of these families. The bounds of the tests at a bond `i` carry the weights
`a_i δ_i`, and the functions at one bond have preimages under `B` with a weighted `ℓ¹` bound. Then
`a_i³ ‖y_i - x_i‖ ≤ C (D + J H) δ_i`. In `eq:two-run-multipliers` the factor `δ_i` is
`(a₀/a_i)^κ`. -/
theorem mul_norm_sub_le_of_layer_tests
    (a δ : I → ℝ) (A B : (I → E) →ₗ[ℝ] (I → E)) (x y : I → E) (p q : (I → E) →ₗ[ℝ] ℝ)
    (J D H C : ℝ) (ha : ∀ i, 0 < a i) (hδ : ∀ i, 0 ≤ δ i)
    (hJ : 0 ≤ J) (hD : 0 ≤ D) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hp : ∀ u, p u = ∑ i, a i ^ 4 * ⟪x i, A u i⟫)
    (hq : ∀ u, q u = ∑ i, a i ^ 4 * ⟪y i, B u i⟫)
    (hx : ∀ i, a i ^ 3 * ‖x i‖ ≤ J)
    (hpq : ∀ i v, |(q - p) (Pi.single i v)| ≤ D * a i * δ i * ‖v‖)
    (hAB : ∀ i v, (∑ j, a j * ‖(B - A) (Pi.single i v) j‖) ≤ H * a i * δ i * ‖v‖)
    (hB : ∀ i v, ∃ u, B u = Pi.single i v ∧
      (∑ j, a j * δ j * ‖u j‖) ≤ C * a i * δ i * ‖v‖) (i : I) :
    a i ^ 3 * ‖y i - x i‖ ≤ C * (D + J * H) * δ i := by
  have hmain : a i ^ 4 * ‖y i - x i‖ ≤ C * (D + J * H) * (a i * δ i) :=
    mul_norm_le_of_single_tests (B := B) (z := fun j ↦ y j - x j) (w := fun j ↦ a j ^ 4)
      (η := fun j ↦ a j * δ j)
      (fun j ↦ mul_nonneg (ha j).le (hδ j)) (by positivity) hC
      (abs_sum_inner_sub_single_le_of_layer_tests (fun j ↦ (ha j).le) hJ hp hq hx hpq hAB)
      (fun j v ↦ by simpa only [mul_assoc] using hB j v) i
  refine le_of_mul_le_mul_left ?_ (ha i)
  calc a i * (a i ^ 3 * ‖y i - x i‖) = a i ^ 4 * ‖y i - x i‖ := by ring
    _ ≤ C * (D + J * H) * (a i * δ i) := hmain
    _ = a i * (C * (D + J * H) * δ i) := by ring

end Duality

section Layers

open GaugeGroup Lattices SequenceAverages SequenceIndex

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom}

/-- **The pairing of the layers with a `𝔤`-valued function**: the real part of
`(μ, A)_w = Σ_c a_c⁴ tr μ(c) A(c)` is `Σ_c a_c⁴ ⟪μ(c), proj A(c)⟫`, with the scalar product of `𝔤`
and the projection to `𝔤` (Core, `def:group`(ii)). -/
theorem _root_.CoreLean.SequenceIndex.re_pairLB_val (μ : LBond S → LieSpace hG)
    (A : LBond S → Matrix (Fin N) (Fin N) ℂ) :
    (pairLB S N (fun c ↦ LieSpace.val (μ c)) A).re =
      ∑ c, c.ac ^ 4 * ⟪μ c, LieSpace.proj hG (A c)⟫ := by
  simp only [pairLB, CriticalConcrete.pairF, ConcretePairing.wpair_apply, Complex.re_sum,
    Complex.re_ofReal_mul, LieSpace.re_ntr_val_mul]

/-- **The multipliers of two runs on the bonds of the layers** (the conclusion of the proof of
Supplement `lem:two-run-multipliers`). The multipliers `μA`, `μB` have values in `𝔤`, and the
currents tested with the two families of fields are given by the pairing of the layers. If the tests
at one bond satisfy the bounds of the proof, then
`a_c³ ‖μB(c) - μA(c)‖ ≤ C (D + J H) (a₀/a_c)^κ`. This is `eq:two-run-multipliers` when `D` and
`J H` are at most a multiple of `ε₁`. The norm is the Hilbert–Schmidt norm of `𝔤`
(`GaugeGroup.LieSpace.norm_eq_hs`). -/
theorem mul_norm_multiplier_sub_le_of_layer_tests [DecidableEq (LBond S)] {κ : ℝ}
    {A B : (LBond S → LieSpace hG) →ₗ[ℝ] (LBond S → LieSpace hG)} {μA μB : LBond S → LieSpace hG}
    {p q : (LBond S → LieSpace hG) →ₗ[ℝ] ℝ} {J D H C : ℝ}
    (hJ : 0 ≤ J) (hD : 0 ≤ D) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hp : ∀ u, p u = (pairLB S N (fun c ↦ LieSpace.val (μA c)) fun c ↦ LieSpace.val (A u c)).re)
    (hq : ∀ u, q u = (pairLB S N (fun c ↦ LieSpace.val (μB c)) fun c ↦ LieSpace.val (B u c)).re)
    (hμA : ∀ c, c.ac ^ 3 * ‖μA c‖ ≤ J)
    (hpq : ∀ c v, |(q - p) (Pi.single c v)| ≤ D * c.ac * (a0 S / c.ac) ^ κ * ‖v‖)
    (hAB : ∀ c v, ∑ d, d.ac * ‖(B - A) (Pi.single c v) d‖ ≤
      H * c.ac * (a0 S / c.ac) ^ κ * ‖v‖)
    (hB : ∀ c v, ∃ u, B u = Pi.single c v ∧
      ∑ d, d.ac * (a0 S / d.ac) ^ κ * ‖u d‖ ≤ C * c.ac * (a0 S / c.ac) ^ κ * ‖v‖) (c : LBond S) :
    c.ac ^ 3 * ‖μB c - μA c‖ ≤ C * (D + J * H) * (a0 S / c.ac) ^ κ :=
  mul_norm_sub_le_of_layer_tests (fun c : LBond S ↦ c.ac) (fun c ↦ (a0 S / c.ac) ^ κ) A B μA μB
    p q J D H C LBond.ac_pos (fun c ↦ Real.rpow_nonneg (div_nonneg (a0_pos S).le c.ac_pos.le) κ)
    hJ hD hH hC (fun u ↦ (hp u).trans (by simp only [re_pairLB_val, LieSpace.proj_val]))
    (fun u ↦ (hq u).trans (by simp only [re_pairLB_val, LieSpace.proj_val])) hμA hpq hAB hB c

end Layers

end CoreLean.WilsonLoop
