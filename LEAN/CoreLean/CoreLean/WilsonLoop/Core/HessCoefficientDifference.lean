module

public import CoreLean.WilsonLoop.Core.GradientProducts
import CoreLean.JacF

/-!
# The commutator coefficients of two runs at matching plaquettes

## Main statements

* `norm_commAtCorner_sub_le` compares the coefficients of two configurations at two
  plaquettes, given by their first corners.
* `norm_hessCommCoeff_sub_le` is the same comparison for the coefficients at two bonds.
* `hessCommCoeff_eq_commAtCorner` gives the first corner for the triples `GradientIndex.shift`.
* `norm_hessCommCoeff_apply_sub_le` puts it in the form of the comparison hypothesis of
  `exists_localFormProduct_tensor`, for the same triples.

## Implementation notes

The two lattices may have different sizes. Each coefficient is compared with the one of the
trivial configuration at the same fields, `commAtCorner 1 A`, at the cost `5 ε M`. The latter
is linear in the three field values read at the plaquette, so that two of them differ by at
most `3 d`. Only the two transports and the three field values read at each plaquette enter.

## References

Supplement `prop:two-run-gradients`, `eq:gradient-products`, `lem:two-lattice-products`,
`eq:local-form-product`. Core `eq:product-exponents`, `lem:hessian`.
-/

public section

open scoped Matrix.Norms.L2Operator
open BakerCampbellHausdorff

namespace CoreLean.WilsonLoop

open LatticePaths RelativeAverage

variable {N n m : ℕ} {U : Config N n} {V : Config N m} {A : Form1 N n} {B : Form1 N m}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

private theorem norm_Ad_sub_self_le {W : GLN} {X : Mat} {ε M : ℝ} (hW : ‖AdL W - 1‖ ≤ ε)
    (hX : ‖X‖ ≤ M) : ‖Ad W X - X‖ ≤ ε * M :=
  (AdL W - 1).le_of_opNorm_le_of_le hW hX

private theorem ad_sub (X Y : Mat) : ad ℂ (X - Y) = ad ℂ X - ad ℂ Y := by
  ext1 Z
  simp only [ad_apply, sub_apply]
  noncomm_ring

/-- The factor `1/2` of the coefficient cancels the `2` in `‖ad X‖ ≤ 2 ‖X‖`. -/
private theorem norm_half_ad_le {X : Mat} {r : ℝ} (hX : ‖X‖ ≤ r) :
    ‖-(Complex.I / 2) • ad ℂ X‖ ≤ r := by
  rw [norm_smul, norm_neg, norm_div, Complex.norm_I, Complex.norm_ofNat]
  linarith only [(norm_ad_le (𝕂 := ℂ) X).trans (mul_le_mul_of_nonneg_left hX zero_le_two)]

private theorem commAtCorner_one (A : Form1 N n) (μ ν : Fin 4) (y : Site n) (b : Bool) :
    commAtCorner 1 A μ ν y b = -(Complex.I / 2) • ad ℂ (hessSignedSum 1 A μ ν y b) := by
  cases b <;> simp [commAtCorner, JacF.AdL_one]

private theorem norm_hessSignedSum_one_le (μ ν : Fin 4) (y : Site n) (b : Bool) {M : ℝ}
    (h₁ : ‖A ν y‖ ≤ M) (h₂ : ‖A ν (y + unit n μ)‖ ≤ M)
    (h₃ : ‖A μ (if b then y else y + unit n ν)‖ ≤ M) :
    ‖hessSignedSum 1 A μ ν y b‖ ≤ 3 * M := by
  cases b
  · simp only [hessSignedSum, Pi.one_apply, Ad_one, Bool.false_eq_true, ↓reduceIte] at h₃ ⊢
    exact (norm_add_le_of_le (norm_add_le_of_le h₂ h₁) h₃).trans_eq (by ring)
  · simp only [hessSignedSum, Pi.one_apply, Ad_one, ↓reduceIte] at h₃ ⊢
    exact (norm_sub_le_of_le (norm_sub_le_of_le h₁ h₂) h₃).trans_eq (by ring)

private theorem norm_hessSignedSum_sub_one_le (μ ν : Fin 4) (y : Site n) (b : Bool) {M ε : ℝ}
    (eμ : ‖AdL (U μ y) - 1‖ ≤ ε) (eν : ‖AdL (U ν y) - 1‖ ≤ ε)
    (h₂ : ‖A ν (y + unit n μ)‖ ≤ M) (h₃ : ‖A μ (if b then y else y + unit n ν)‖ ≤ M) :
    ‖hessSignedSum U A μ ν y b - hessSignedSum 1 A μ ν y b‖ ≤ 2 * (ε * M) := by
  have hT := norm_Ad_sub_self_le eμ h₂
  cases b
  · simp only [hessSignedSum, Pi.one_apply, Ad_one, Bool.false_eq_true, ↓reduceIte] at h₃ ⊢
    rw [add_sub_add_comm, add_sub_add_right_eq_sub, two_mul]
    exact norm_add_le_of_le hT (norm_Ad_sub_self_le eν h₃)
  · simp only [hessSignedSum, Pi.one_apply, Ad_one, ↓reduceIte]
    rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_left, norm_sub_rev]
    linarith only [hT, (norm_nonneg _).trans hT]

/-- Freezing the transports at a plaquette. Two summands of the signed sum and the outer
inverse adjoint action are transported. -/
private theorem norm_commAtCorner_sub_one_le (μ ν : Fin 4) (y : Site n) (b : Bool) {M ε : ℝ}
    (hν : IsU (U ν y)) (eμ : ‖AdL (U μ y) - 1‖ ≤ ε) (eν : ‖AdL (U ν y) - 1‖ ≤ ε)
    (h₁ : ‖A ν y‖ ≤ M) (h₂ : ‖A ν (y + unit n μ)‖ ≤ M)
    (h₃ : ‖A μ (if b then y else y + unit n ν)‖ ≤ M) :
    ‖commAtCorner U A μ ν y b - commAtCorner 1 A μ ν y b‖ ≤ 5 * (ε * M) := by
  set P := if b then AdL (U ν y)⁻¹ else 1
  set s := hessSignedSum U A μ ν y b
  set t := hessSignedSum 1 A μ ν y b
  have hε := (norm_nonneg _).trans eν
  have hM := (norm_nonneg _).trans h₁
  have hP : ‖P‖ ≤ 1 := by
    unfold P
    split
    · exact norm_AdL_le_one hν.inv
    · exact ContinuousLinearMap.norm_id_le
  have hP' : ‖P - 1‖ ≤ ε := by
    unfold P
    split
    · exact (norm_AdL_inv_sub_one_le hν).trans eν
    · simpa using hε
  have e : commAtCorner U A μ ν y b - commAtCorner 1 A μ ν y b =
      P * (-(Complex.I / 2) • ad ℂ (s - t)) + (P - 1) * (-(Complex.I / 2) • ad ℂ t) := by
    rw [commAtCorner_one, commAtCorner, ad_sub, smul_sub, mul_sub, sub_mul, one_mul,
      mul_smul_comm, mul_smul_comm]
    abel
  rw [e]
  refine (norm_add_le_of_le
    (norm_mul_le_of_le hP (norm_half_ad_le (norm_hessSignedSum_sub_one_le μ ν y b eμ eν h₂ h₃)))
    (norm_mul_le_of_le hP' (norm_half_ad_le (norm_hessSignedSum_one_le μ ν y b h₁ h₂ h₃)))).trans_eq
      (by ring)

private theorem hessSignedSum_one_sub (μ ν : Fin 4) (y : Site n) (z : Site m) (b : Bool) {d : ℝ}
    (d₁ : ‖B ν z - A ν y‖ ≤ d) (d₂ : ‖B ν (z + unit m μ) - A ν (y + unit n μ)‖ ≤ d)
    (d₃ : ‖B μ (if b then z else z + unit m ν) - A μ (if b then y else y + unit n ν)‖ ≤ d) :
    ‖hessSignedSum 1 B μ ν z b - hessSignedSum 1 A μ ν y b‖ ≤ 3 * d := by
  cases b
  · simp only [hessSignedSum, Pi.one_apply, Ad_one, Bool.false_eq_true, ↓reduceIte] at d₃ ⊢
    rw [add_sub_add_comm, add_sub_add_comm]
    exact (norm_add_le_of_le (norm_add_le_of_le d₂ d₁) d₃).trans_eq (by ring)
  · simp only [hessSignedSum, Pi.one_apply, Ad_one, ↓reduceIte] at d₃ ⊢
    rw [sub_sub_sub_comm, sub_sub_sub_comm (B ν z)]
    exact (norm_sub_le_of_le (norm_sub_le_of_le d₁ d₂) d₃).trans_eq (by ring)

/-- Supplement `prop:two-run-gradients`: the commutator coefficients of two configurations,
possibly on lattices of different sizes, at plaquettes with the first corners `y` and `z`.
The closeness `ε` of the transports to the identity (a flat gauge), the bound `M` of the fields
and their distance `d` are assumed here, at the bonds which the two coefficients read. -/
theorem norm_commAtCorner_sub_le (μ ν : Fin 4) (y : Site n) (z : Site m) (b : Bool) {M ε d : ℝ}
    (hU : IsU (U ν y)) (hV : IsU (V ν z))
    (uμ : ‖AdL (U μ y) - 1‖ ≤ ε) (uν : ‖AdL (U ν y) - 1‖ ≤ ε)
    (vμ : ‖AdL (V μ z) - 1‖ ≤ ε) (vν : ‖AdL (V ν z) - 1‖ ≤ ε)
    (a₁ : ‖A ν y‖ ≤ M) (a₂ : ‖A ν (y + unit n μ)‖ ≤ M)
    (a₃ : ‖A μ (if b then y else y + unit n ν)‖ ≤ M)
    (b₁ : ‖B ν z‖ ≤ M) (b₂ : ‖B ν (z + unit m μ)‖ ≤ M)
    (b₃ : ‖B μ (if b then z else z + unit m ν)‖ ≤ M)
    (d₁ : ‖B ν z - A ν y‖ ≤ d) (d₂ : ‖B ν (z + unit m μ) - A ν (y + unit n μ)‖ ≤ d)
    (d₃ : ‖B μ (if b then z else z + unit m ν) - A μ (if b then y else y + unit n ν)‖ ≤ d) :
    ‖commAtCorner V B μ ν z b - commAtCorner U A μ ν y b‖ ≤ 10 * ε * M + 3 * d := by
  have hB := norm_commAtCorner_sub_one_le μ ν z b hV vμ vν b₁ b₂ b₃
  have hA := norm_commAtCorner_sub_one_le μ ν y b hU uμ uν a₁ a₂ a₃
  have hd : ‖commAtCorner 1 B μ ν z b - commAtCorner 1 A μ ν y b‖ ≤ 3 * d := by
    rw [commAtCorner_one, commAtCorner_one, ← smul_sub, ← ad_sub]
    exact norm_half_ad_le (hessSignedSum_one_sub μ ν y z b d₁ d₂ d₃)
  rw [norm_sub_rev] at hA
  have h := norm_add_le_of_le (norm_add_le_of_le hB hd) hA
  rw [sub_add_sub_cancel, sub_add_sub_cancel] at h
  exact h.trans_eq (by ring)

/-- Supplement `prop:two-run-gradients`, the last hypothesis of `lem:two-lattice-products` for
the commutator part: the coefficients at the bonds `(x, μ)` and `(z, μ)` of two configurations.
The transports and fields are those of the plaquettes `νμ` with the first corners
`x - e_ν`, `z - e_ν` (`b = true`) or `x`, `z` (`b = false`). Their closeness to the identity,
bounds and distance are assumed here. -/
theorem norm_hessCommCoeff_sub_le (μ ν : Fin 4) (x : Site n) (z : Site m) (b : Bool) {M ε d : ℝ}
    (hU : IsU (U ν (if b then x - unit n ν else x)))
    (hV : IsU (V ν (if b then z - unit m ν else z)))
    (uμ : ‖AdL (U μ (if b then x - unit n ν else x)) - 1‖ ≤ ε)
    (uν : ‖AdL (U ν (if b then x - unit n ν else x)) - 1‖ ≤ ε)
    (vμ : ‖AdL (V μ (if b then z - unit m ν else z)) - 1‖ ≤ ε)
    (vν : ‖AdL (V ν (if b then z - unit m ν else z)) - 1‖ ≤ ε)
    (a₁ : ‖A ν (if b then x - unit n ν else x)‖ ≤ M)
    (a₂ : ‖A ν ((if b then x - unit n ν else x) + unit n μ)‖ ≤ M)
    (a₃ : ‖A μ (if b then x - unit n ν else x + unit n ν)‖ ≤ M)
    (b₁ : ‖B ν (if b then z - unit m ν else z)‖ ≤ M)
    (b₂ : ‖B ν ((if b then z - unit m ν else z) + unit m μ)‖ ≤ M)
    (b₃ : ‖B μ (if b then z - unit m ν else z + unit m ν)‖ ≤ M)
    (d₁ : ‖B ν (if b then z - unit m ν else z) - A ν (if b then x - unit n ν else x)‖ ≤ d)
    (d₂ : ‖B ν ((if b then z - unit m ν else z) + unit m μ) -
      A ν ((if b then x - unit n ν else x) + unit n μ)‖ ≤ d)
    (d₃ : ‖B μ (if b then z - unit m ν else z + unit m ν) -
      A μ (if b then x - unit n ν else x + unit n ν)‖ ≤ d) :
    ‖hessCommCoeff V B μ ν z b - hessCommCoeff U A μ ν x b‖ ≤ 10 * ε * M + 3 * d := by
  cases b <;> exact norm_commAtCorner_sub_le μ ν _ _ _ hU hV uμ uν vμ vν a₁ a₂ a₃ b₁ b₂ b₃ d₁ d₂ d₃

/-- The first corner of the plaquette at the triple `i` of `eq:local-form-product` is the
site of the coefficient moved by the offset of `i`. -/
theorem hessCommCoeff_eq_commAtCorner [NeZero n] (U : Config N n) (A : Form1 N n)
    (i : GradientIndex) (x : Site n) :
    hessCommCoeff U A i.1 i.2.1.1 x i.2.2 =
      commAtCorner U A i.1 i.2.1.1 (ofs x i.shift.d) i.2.2 := by
  obtain ⟨μ, ν, b⟩ := i
  cases b <;>
    simp [hessCommCoeff, GradientIndex.shift, GradientIndex.offset, ofs_zero,
      GridMaps.sub_unit_eq_ofs]

/-- The comparison of coefficients assumed in `exists_localFormProduct_tensor` (Supplement
`lem:two-lattice-products`), at one triple `i`, one coarse bond with the site `x` and one fine
plaquette with the first corner `z`, for the commutator part of `prop:two-run-gradients`.
The product `η C` may be any number at least the bound of `norm_commAtCorner_sub_le`, whose
hypotheses are assumed here at the two plaquettes. -/
theorem norm_hessCommCoeff_apply_sub_le [NeZero n] [NeZero m] (i : GradientIndex)
    {y : Site n} (x : Site n) (hy : ofs x i.shift.d = y) (z : Site m) {M ε d η C : ℝ}
    (hU : IsU (U i.2.1 y)) (hV : IsU (V i.2.1 z))
    (uμ : ‖AdL (U i.1 y) - 1‖ ≤ ε) (uν : ‖AdL (U i.2.1 y) - 1‖ ≤ ε)
    (vμ : ‖AdL (V i.1 z) - 1‖ ≤ ε) (vν : ‖AdL (V i.2.1 z) - 1‖ ≤ ε)
    (a₁ : ‖A i.2.1 y‖ ≤ M) (a₂ : ‖A i.2.1 (y + unit n i.1)‖ ≤ M)
    (a₃ : ‖A i.1 (if i.2.2 then y else y + unit n i.2.1)‖ ≤ M)
    (b₁ : ‖B i.2.1 z‖ ≤ M) (b₂ : ‖B i.2.1 (z + unit m i.1)‖ ≤ M)
    (b₃ : ‖B i.1 (if i.2.2 then z else z + unit m i.2.1)‖ ≤ M)
    (d₁ : ‖B i.2.1 z - A i.2.1 y‖ ≤ d)
    (d₂ : ‖B i.2.1 (z + unit m i.1) - A i.2.1 (y + unit n i.1)‖ ≤ d)
    (d₃ : ‖B i.1 (if i.2.2 then z else z + unit m i.2.1) -
      A i.1 (if i.2.2 then y else y + unit n i.2.1)‖ ≤ d)
    (hη : 10 * ε * M + 3 * d ≤ η * C) (Z : Mat) :
    ‖(hessCommCoeff V B i.1 i.2.1 (ofs z (-i.shift.d)) i.2.2).toLinearMap.restrictScalars ℝ Z -
      (hessCommCoeff U A i.1 i.2.1 x i.2.2).toLinearMap.restrictScalars ℝ Z‖ ≤ η * C * ‖Z‖ := by
  subst hy
  rw [hessCommCoeff_eq_commAtCorner, hessCommCoeff_eq_commAtCorner, ofs_ofs, neg_add_cancel,
    ofs_zero]
  exact ContinuousLinearMap.le_of_opNorm_le _ ((norm_commAtCorner_sub_le i.1 i.2.1 _ z i.2.2
    hU hV uμ uν vμ vν a₁ a₂ a₃ b₁ b₂ b₃ d₁ d₂ d₃).trans hη) Z

end CoreLean.WilsonLoop
