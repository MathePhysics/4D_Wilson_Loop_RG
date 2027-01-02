module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Pow.ShellComposition

/-!
# Shell weights for the Galerkin defect

## Main definitions

* `shellWeight L β n` is the factor ϖ in the source bound on shell `n`.
* `IsShellExponent` records the two choices of exponent and constant for the ratio
  of the spacings in [WL] `lem:shell-reduction`.

## Main statements

* `shellWeight_mul_max_le` controls the product of the weight and the spacing loss
  on arbitrary shells. `shellWeight_mul_max_le_of_le_add_one` uses exponent `β` when
  the intermediate shell is at most one above the output.
* `IsShellDist.sum_mul_defect_le` sums the contributions from the two legs of the defect.

## Implementation notes

After cancellation of the intermediate spacing, the cost grows with the shell
separation. Applying `IsShellDist.sum_le` once over all blocks absorbs this growth
and replaces the geometric series in the paper by a single power of `L`.

## References

* [WL] `lem:shell-reduction`, `eq:defect-sources`, `eq:shell-reduction`,
  `eq:shell-reduction-general`.
* Core `lem:summation` and Supplement `lem:shell-composition`.
-/

public section

namespace CoreLean.WilsonLoop

open Real

section Weight

variable {L β : ℝ} {n j : ℤ}

/-- The weight ϖ of [WL] `eq:defect-sources`, extended by one to all negative shells. -/
@[expose] noncomputable def shellWeight (L β : ℝ) (n : ℤ) : ℝ :=
  L ^ (-β * max (n : ℝ) 0)

/-- The weight of [WL] `eq:defect-sources` is positive for positive block size. -/
theorem shellWeight_pos (hL : 0 < L) : 0 < shellWeight L β n :=
  rpow_pos_of_pos hL _

/-- Nonnegativity of the weight of [WL] `eq:defect-sources`. -/
theorem shellWeight_nonneg (hL : 0 ≤ L) : 0 ≤ shellWeight L β n :=
  rpow_nonneg hL _

/-- The extra shell and shell zero have unit weight in [WL] `eq:defect-sources`. -/
@[simp] theorem shellWeight_of_nonpos (hn : n ≤ 0) : shellWeight L β n = 1 := by
  rw [shellWeight, max_eq_right (show (n : ℝ) ≤ 0 by exact_mod_cast hn), mul_zero, rpow_zero]

/-- The weight on the shared shells of [WL] `eq:defect-sources`. -/
theorem shellWeight_of_nonneg (hn : 0 ≤ n) : shellWeight L β n = L ^ (-β * n) := by
  rw [shellWeight, max_eq_left (show (0 : ℝ) ≤ n by exact_mod_cast hn)]

/-- The power law of [WL] `eq:defect-sources` bounds the weight even on negative shells. -/
theorem shellWeight_le_rpow (hL : 1 ≤ L) (hβ : 0 ≤ β) (n : ℤ) :
    shellWeight L β n ≤ L ^ (-β * n) := by
  rcases le_total n 0 with hn | hn
  · rw [shellWeight_of_nonpos hn]
    apply one_le_rpow hL
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hβ) (by exact_mod_cast hn)
  · exact (shellWeight_of_nonneg hn).le

/-- Transport the weight of [WL] `eq:defect-sources` to the output shell. -/
theorem shellWeight_le (hL : 1 ≤ L) (hβ : 0 ≤ β) (n j : ℤ) :
    shellWeight L β n ≤ L ^ (-β * j) * L ^ (β * |(j : ℝ) - n|) := by
  refine (shellWeight_le_rpow hL hβ n).trans ?_
  rw [← rpow_add (zero_lt_one.trans_le hL)]
  apply rpow_le_rpow_of_exponent_le hL
  linarith only [mul_le_mul_of_nonneg_left (le_abs_self ((j : ℝ) - n)) hβ]

/-- One shell down costs at most the factor `L` in the weight of [WL] `eq:defect-sources`. -/
theorem shellWeight_le_mul_of_le_add_one (hL : 1 ≤ L) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (hn : j ≤ n + 1) : shellWeight L β n ≤ L * shellWeight L β j := by
  have h : 0 < L := by linarith
  rw [shellWeight, shellWeight]
  nth_rewrite 2 [← rpow_one L]
  rw [← rpow_add h]
  refine rpow_le_rpow_of_exponent_le hL ?_
  have hm : max (j : ℝ) 0 ≤ max (n : ℝ) 0 + 1 :=
    max_le ((show (j : ℝ) ≤ n + 1 by exact_mod_cast hn).trans
      (add_le_add_left (le_max_left _ _) 1)) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hm hβ]

/-- Arbitrary shells in [WL] `eq:shell-reduction-general`. The loss above the output
shell costs exponent `1 - β`, the loss below costs `β`. -/
theorem shellWeight_mul_max_le (hL : 1 ≤ L) (hβ : 0 ≤ β) (hβ' : β ≤ 1) (n j : ℤ) :
    shellWeight L β n * max 1 (L ^ ((n : ℝ) - j)) ≤
      L ^ (-β * j) * L ^ (max β (1 - β) * |(j : ℝ) - n|) := by
  have h : 0 < L := by linarith
  rw [mul_max_of_nonneg _ _ (shellWeight_pos h).le, mul_one, max_le_iff]
  constructor
  · refine (shellWeight_le hL hβ n j).trans ?_
    gcongr
    exact le_max_left _ _
  · refine (mul_le_mul_of_nonneg_right (shellWeight_le_rpow hL hβ n) (by positivity)).trans ?_
    rw [← rpow_add h, ← rpow_add h]
    apply rpow_le_rpow_of_exponent_le hL
    have h₁ := mul_le_mul_of_nonneg_left (neg_le_abs ((j : ℝ) - n)) (sub_nonneg.mpr hβ')
    have h₂ := mul_le_mul_of_nonneg_right (le_max_right β (1 - β)) (abs_nonneg ((j : ℝ) - n))
    linarith only [h₁, h₂]

/-- In [WL] `eq:shell-reduction`, the ratio of the spacings is at most `L`. -/
theorem shellWeight_mul_max_le_of_le_add_one (hL : 1 ≤ L) (hβ : 0 ≤ β) (hn : n ≤ j + 1) :
    shellWeight L β n * max 1 (L ^ ((n : ℝ) - j)) ≤
      L * (L ^ (-β * j) * L ^ (β * |(j : ℝ) - n|)) := by
  have h : L ^ ((n : ℝ) - j) ≤ L := by
    conv_rhs => rw [← rpow_one L]
    apply rpow_le_rpow_of_exponent_le hL
    have : (n : ℝ) ≤ j + 1 := by exact_mod_cast hn
    linarith
  rw [mul_comm]
  exact mul_le_mul (max_le hL h) (shellWeight_le hL hβ n j)
    (shellWeight_nonneg (zero_le_one.trans hL)) (by positivity)

end Weight

variable {X : Type*} {d : X → X → ℝ} {m : X → ℤ} {s : Finset X} {y : X}
  {L β p K W η A B r c : ℝ}

/-- Choices of exponent `p` and constant `K` for the spacing ratio in [WL]
`lem:shell-reduction`. Both apply to either type of lift. -/
inductive IsShellExponent (m : X → ℤ) (s : Finset X) (y : X) (L β : ℝ) : ℝ → ℝ → Prop
  /-- [WL] `eq:shell-reduction-general`, with no restriction on the intermediate shells. -/
  | general : IsShellExponent m s y L β (max β (1 - β)) 1
  /-- [WL] `eq:shell-reduction`, at most one shell above the output. -/
  | bounded (h : ∀ w ∈ s, m w ≤ m y + 1) : IsShellExponent m s y L β β L

/-- The spacing factor after cancellation in [WL] `lem:shell-reduction`. -/
theorem IsShellExponent.weight_mul_one_add_le (hp : IsShellExponent m s y L β p K)
    (hL : 1 ≤ L) (hβ : 0 ≤ β) (hβ' : β ≤ 1) {w : X} (hw : w ∈ s) :
    shellWeight L β (m w) * (1 + L ^ ((m w : ℝ) - m y)) ≤
      (1 + K) * (L ^ (-β * m y) * L ^ (p * |(m y : ℝ) - m w|)) := by
  have h : 0 ≤ shellWeight L β (m w) := shellWeight_nonneg (zero_le_one.trans hL)
  rw [mul_add, mul_one, add_mul, one_mul]
  refine add_le_add ((shellWeight_le hL hβ (m w) (m y)).trans ?_) ?_
  · have : β ≤ p := by cases hp <;> simp
    gcongr
  · refine (mul_le_mul_of_nonneg_left (le_max_right 1 _) h).trans ?_
    cases hp with
    | general => rw [one_mul]; exact shellWeight_mul_max_le hL hβ hβ' _ _
    | bounded hn => exact shellWeight_mul_max_le_of_le_add_one hL hβ (hn w hw)

/-- **The two legs of [WL] `lem:shell-reduction`**. The count is Core `lem:summation`.
For general shells, `⅔ r R₀ M₀ ≥ (2 + β) log L` implies the width hypothesis already at
`W = R₀ M₀`. For the bounded shells of the first estimate, `4 r R₀ M₀ ≥ 3 (1 + β) log L`
suffices at the paper's `W = 2 R₀ M₀`, but at `W = R₀ M₀` guarantees it only for `β ≤ ⅓`. -/
theorem IsShellDist.sum_mul_defect_le (hd : IsShellDist d m W)
    (hp : IsShellExponent m s y L β p K) (hL : 1 ≤ L) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (hη : 0 < η) {ℓ : X → ℝ} (hℓ : ∀ w, ℓ w = L ^ (m w : ℝ) * η)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 < r) (hW : p * log L ≤ 1 / 3 * r * W)
    (hsum : ∑ w ∈ s, exp (-(1 / 3 * r * d y w)) ≤ c) (y' : X) :
    ∑ w ∈ s, A * (ℓ y + ℓ y ^ 2 / ℓ w) * exp (-(r * d y w)) *
        (B * shellWeight L β (m w) * ℓ w * exp (-(r * d w y'))) ≤
      L ^ p * c * (A * B * (1 + K) * L ^ (-β * m y) * ℓ y ^ 2) *
        exp (-(1 / 3 * r * d y y')) := by
  have h : 0 < L := by linarith
  have hp₀ : 0 ≤ p := by cases hp <;> positivity
  have hK : 0 ≤ K := by cases hp <;> positivity
  refine hd.sum_le (k := fun w ↦ |(m y : ℝ) - m w|) hL hp₀ hr (by positivity) hW hsum
    (fun _ _ ↦ le_max_left _ _) fun w hw ↦ ?_
  have hw₀ : 0 < ℓ w := by rw [hℓ]; positivity
  have hratio : ℓ y * L ^ ((m w : ℝ) - m y) = ℓ w := by
    rw [hℓ, hℓ, rpow_sub h]
    field_simp
  have hscale : (ℓ y + ℓ y ^ 2 / ℓ w) * ℓ w =
      ℓ y ^ 2 * (1 + L ^ ((m w : ℝ) - m y)) := by
    rw [add_mul, div_mul_cancel₀ _ hw₀.ne', mul_add, mul_one, sq, mul_assoc, hratio, add_comm]
  calc
    _ = A * B * shellWeight L β (m w) * ((ℓ y + ℓ y ^ 2 / ℓ w) * ℓ w) *
        exp (-(r * (d y w + d w y'))) := by rw [mul_add r, neg_add, exp_add]; ring
    _ = A * B * ℓ y ^ 2 * (shellWeight L β (m w) * (1 + L ^ ((m w : ℝ) - m y))) *
        exp (-(r * (d y w + d w y'))) := by rw [hscale]; ring
    _ ≤ A * B * ℓ y ^ 2 * ((1 + K) * (L ^ (-β * m y) * L ^ (p * |(m y : ℝ) - m w|))) *
        exp (-(r * (d y w + d w y'))) := by
      gcongr _ * ?_ * _
      exact hp.weight_mul_one_add_le hL hβ hβ' hw
    _ = _ := by ring

end CoreLean.WilsonLoop
