module

public import CoreLean.NearDataPsi
public import CoreLean.NearDataLattice

@[expose] public section

/-! # `lem:near-data-differences`: the field `A = a₀^{−1}Ψ(a₀𝐀, a₀𝔥)` along straight paths

Proof of `lem:near-data-differences`, "The field" and "Translations": "the first differences of `Ψ(a₀𝐀, a₀𝔥)` at a site
are sums of the first differences of the two arguments multiplied by derivatives of `Ψ`" and "the difference
`(τ_eA − A)(b)` … is the sum, along the straight path of the `a_j/a_0` steps from `b` to `b + e`, of the differences of
`A` between parallel bonds", and the second difference "is the sum, along the straight path from `b` to `b + e'`, of
the differences between the points `x` and `x + e` of `a_0` times a component of `∇_{id}A`".

Abstractly, on an additive group, for a component of the two forms `𝐀`, `𝔥` (functions `A`, `h` of the sites) and
`f = a^{−1}Ψ(aA, ah)`:
* `field_norm_le`: `‖f‖ ⩽ 9‖A‖ + ‖h‖`;
* `field_first_diff`: if `a‖A‖, a‖h‖ ⩽ 1/32` on the straight path of `m` steps `u` from `z` and the step differences of
  `A` and `h` are at most `aG` there, then `‖f(z + mu) − f(z)‖ ⩽ m·18aG` (`psi_lip9`, `norm_trans_sub_le`);
* `field_second_diff`: if `a‖A‖, a‖h‖ ⩽ 1/128` on the rectangle `z + iu + i'u'` (`i ⩽ m`, `i' ⩽ m'`), the step
  differences of `A`, `h` along its rows and its two vertical sides are at most `aG`, and the differences of the
  `u'`-steps between the points `y` and `y + mu` of its left side are at most `aH`, then the second difference
  `f(z + mu + m'u') − f(z + mu) − f(z + m'u') + f(z)` is at most `m'(2560a·(maG)(aG) + 20aH)`
  (`psi_scaled_second_diff` at the four corners of each cell of the left column, `norm_second_trans_le`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace NearDataPsi

variable {N : ℕ} {X : Type*} [AddCommGroup X]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `f = a^{−1}Ψ(aA, ah)`. -/
def fieldF (a : ℝ) (A h : X → Mat) (y : X) : Mat := ((a : ℂ))⁻¹ • psiP ((a : ℂ) • (A y, h y))

omit [AddCommGroup X] in
theorem fieldF_eq (a : ℝ) (A h : X → Mat) (y : X) :
    fieldF a A h y = ((a : ℂ))⁻¹ • psi ((a : ℂ) • A y) ((a : ℂ) • h y) := rfl

omit [AddCommGroup X] in
/-- One step: `‖f(y') − f(y)‖ ⩽ 9(‖A(y') − A(y)‖ + ‖h(y') − h(y)‖)` for `a‖A‖, a‖h‖ ⩽ 1/32` at `y`, `y'`. -/
theorem field_step {a : ℝ} (ha : 0 < a) (A h : X → Mat) {y y' : X} (hA : a * ‖A y‖ ≤ 1 / 32)
    (hh : a * ‖h y‖ ≤ 1 / 32) (hA' : a * ‖A y'‖ ≤ 1 / 32) (hh' : a * ‖h y'‖ ≤ 1 / 32) :
    ‖fieldF a A h y' - fieldF a A h y‖ ≤ 9 * (‖A y' - A y‖ + ‖h y' - h y‖) := by
  have hn : ∀ M : Mat, ‖(a : ℂ) • M‖ = a * ‖M‖ := fun M => by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have key := CubeSmallField.psi_lip9 (X := (a : ℂ) • A y) (Y := (a : ℂ) • h y) (X' := (a : ℂ) • A y')
    (Y' := (a : ℂ) • h y') (by rw [hn]; exact hA) (by rw [hn]; exact hh) (by rw [hn]; exact hA')
    (by rw [hn]; exact hh')
  rw [← smul_sub, ← smul_sub, hn, hn] at key
  rw [fieldF_eq, fieldF_eq, ← smul_sub, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
  calc a⁻¹ * ‖psi ((a : ℂ) • A y') ((a : ℂ) • h y') - psi ((a : ℂ) • A y) ((a : ℂ) • h y)‖
      ≤ a⁻¹ * (9 * (a * ‖A y' - A y‖ + a * ‖h y' - h y‖)) := mul_le_mul_of_nonneg_left key (inv_nonneg.2 ha.le)
    _ = 9 * (‖A y' - A y‖ + ‖h y' - h y‖) := by field_simp

omit [AddCommGroup X] in
/-- `‖f(y)‖ ⩽ 9‖A(y)‖ + ‖h(y)‖` for `a‖A(y)‖, a‖h(y)‖ ⩽ 1/32` (`norm_psi_le9`). -/
theorem field_norm_le {a : ℝ} (ha : 0 < a) (A h : X → Mat) {y : X} (hA : a * ‖A y‖ ≤ 1 / 32)
    (hh : a * ‖h y‖ ≤ 1 / 32) : ‖fieldF a A h y‖ ≤ 9 * ‖A y‖ + ‖h y‖ := by
  have hn : ∀ M : Mat, ‖(a : ℂ) • M‖ = a * ‖M‖ := fun M => by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have key := CubeSmallField.norm_psi_le9 (X' := (a : ℂ) • A y) (Y' := (a : ℂ) • h y) (by rw [hn]; exact hA)
    (by rw [hn]; exact hh)
  rw [hn, hn] at key
  rw [fieldF_eq, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
  calc a⁻¹ * ‖psi ((a : ℂ) • A y) ((a : ℂ) • h y)‖ ≤ a⁻¹ * (9 * (a * ‖A y‖) + a * ‖h y‖) :=
        mul_le_mul_of_nonneg_left key (inv_nonneg.2 ha.le)
    _ = 9 * ‖A y‖ + ‖h y‖ := by field_simp

/-- **The first difference along a straight path** (see the module documentation). -/
theorem field_first_diff {a G : ℝ} (ha : 0 < a) (A h : X → Mat) (z u : X) (m : ℕ)
    (hs : ∀ i ≤ m, a * ‖A (z + i • u)‖ ≤ 1 / 32 ∧ a * ‖h (z + i • u)‖ ≤ 1 / 32)
    (hG : ∀ i < m, ‖A (z + (i + 1) • u) - A (z + i • u)‖ ≤ a * G ∧ ‖h (z + (i + 1) • u) - h (z + i • u)‖ ≤ a * G) :
    ‖fieldF a A h (z + m • u) - fieldF a A h z‖ ≤ m * (18 * a * G) := by
  refine NearDataLattice.norm_trans_sub_le (fieldF a A h) z u m fun i hi => ?_
  obtain ⟨h1, h2⟩ := hs i hi.le
  obtain ⟨h3, h4⟩ := hs (i + 1) hi
  obtain ⟨g1, g2⟩ := hG i hi
  refine (field_step ha A h h1 h2 h3 h4).trans ?_
  linarith only [g1, g2]

/-- **The second difference over a rectangle** (see the module documentation). -/
theorem field_second_diff {a G H : ℝ} (ha : 0 < a) (A h : X → Mat) (z u u' : X) (m m' : ℕ)
    (hs : ∀ i ≤ m, ∀ i' ≤ m', a * ‖A (z + i' • u' + i • u)‖ ≤ 1 / 128 ∧ a * ‖h (z + i' • u' + i • u)‖ ≤ 1 / 128)
    (hrow : ∀ i < m, ∀ i' ≤ m', ‖A (z + i' • u' + (i + 1) • u) - A (z + i' • u' + i • u)‖ ≤ a * G ∧
      ‖h (z + i' • u' + (i + 1) • u) - h (z + i' • u' + i • u)‖ ≤ a * G)
    (hcol : ∀ i' < m', ‖A (z + i' • u' + m • u + u') - A (z + i' • u' + m • u)‖ ≤ a * G ∧
      ‖h (z + i' • u' + m • u + u') - h (z + i' • u' + m • u)‖ ≤ a * G)
    (hH : ∀ i' < m', ‖(A (z + i' • u' + m • u + u') - A (z + i' • u' + m • u)) -
        (A (z + i' • u' + u') - A (z + i' • u'))‖ ≤ a * H ∧
      ‖(h (z + i' • u' + m • u + u') - h (z + i' • u' + m • u)) - (h (z + i' • u' + u') - h (z + i' • u'))‖ ≤ a * H) :
    ‖fieldF a A h (z + m • u + m' • u') - fieldF a A h (z + m • u) - fieldF a A h (z + m' • u') + fieldF a A h z‖ ≤
      m' * (2560 * a * (m * (a * G)) * (a * G) + 20 * (a * H)) := by
  refine NearDataLattice.norm_second_trans_le (fieldF a A h) z u u' m m' fun i' hi' => ?_
  -- the four corners of the cell `i'` of the left column, as pairs `w = (A, h)`
  set w : X → Mat × Mat := fun y => (A y, h y) with hw
  have hpt : ∀ y, a * ‖A y‖ ≤ 1 / 128 → a * ‖h y‖ ≤ 1 / 128 → a * ‖w y‖ ≤ 1 / 128 := fun y h1 h2 => by
    have : ‖w y‖ ≤ max ‖A y‖ ‖h y‖ := by rw [Prod.norm_def]
    calc a * ‖w y‖ ≤ a * max ‖A y‖ ‖h y‖ := mul_le_mul_of_nonneg_left this ha.le
      _ = max (a * ‖A y‖) (a * ‖h y‖) := mul_max_of_nonneg _ _ ha.le
      _ ≤ 1 / 128 := max_le h1 h2
  have hsub : ∀ y y', ‖w y' - w y‖ = max ‖A y' - A y‖ ‖h y' - h y‖ := fun y y' => by
    rw [Prod.norm_def]; rfl
  have e1 : z + i' • u' + 0 • u = z + i' • u' := by rw [zero_smul, add_zero]
  have e3 : z + (i' + 1) • u' + 0 • u = z + i' • u' + u' := by rw [zero_smul, add_zero, add_smul, one_smul, add_assoc]
  have e4 : z + (i' + 1) • u' + m • u = z + i' • u' + m • u + u' := by rw [add_smul, one_smul]; abel
  -- `‖w₂ − w₁‖, ‖w₄ − w₃‖ ⩽ maG` (the rows `i'` and `i' + 1`), `‖w₄ − w₂‖ ⩽ aG`, `‖w₄ − w₂ − w₃ + w₁‖ ⩽ aH`
  have hrowA : ∀ r ≤ m', ‖A (z + r • u' + m • u) - A (z + r • u')‖ ≤ m * (a * G) := fun r hr => by
    have := NearDataLattice.norm_trans_sub_le A (z + r • u') u m (G := a * G) fun i hi => (hrow i hi r hr).1
    simpa using this
  have hrowh : ∀ r ≤ m', ‖h (z + r • u' + m • u) - h (z + r • u')‖ ≤ m * (a * G) := fun r hr => by
    have := NearDataLattice.norm_trans_sub_le h (z + r • u') u m (G := a * G) fun i hi => (hrow i hi r hr).2
    simpa using this
  have h21 : ‖w (z + i' • u' + m • u) - w (z + i' • u')‖ ≤ m * (a * G) := by
    rw [hsub]; exact max_le (hrowA i' hi'.le) (hrowh i' hi'.le)
  have h43 : ‖w (z + i' • u' + m • u + u') - w (z + i' • u' + u')‖ ≤ m * (a * G) := by
    have hA := hrowA (i' + 1) hi'
    have hh := hrowh (i' + 1) hi'
    rw [e4, show z + ((i' : ℕ) + 1 : ℕ) • u' = z + i' • u' + u' by rw [add_smul, one_smul, add_assoc]] at hA hh
    rw [hsub]; exact max_le hA hh
  have h42 : ‖w (z + i' • u' + m • u + u') - w (z + i' • u' + m • u)‖ ≤ a * G := by
    rw [hsub]; exact max_le (hcol i' hi').1 (hcol i' hi').2
  have hsec : ‖w (z + i' • u' + m • u + u') - w (z + i' • u' + m • u) - w (z + i' • u' + u') + w (z + i' • u')‖ ≤
      a * H := by
    have e : w (z + i' • u' + m • u + u') - w (z + i' • u' + m • u) - w (z + i' • u' + u') + w (z + i' • u') =
        ((A (z + i' • u' + m • u + u') - A (z + i' • u' + m • u)) - (A (z + i' • u' + u') - A (z + i' • u')),
          (h (z + i' • u' + m • u + u') - h (z + i' • u' + m • u)) - (h (z + i' • u' + u') - h (z + i' • u'))) := by
      simp only [hw, Prod.mk_sub_mk, Prod.mk_add_mk]
      congr 1 <;> abel
    rw [e, Prod.norm_def]
    exact max_le (hH i' hi').1 (hH i' hi').2
  -- the smallness at the four corners
  have s1 := hs 0 (Nat.zero_le _) i' hi'.le
  have s2 := hs m le_rfl i' hi'.le
  have s3 := hs 0 (Nat.zero_le _) (i' + 1) hi'
  have s4 := hs m le_rfl (i' + 1) hi'
  rw [e1] at s1
  rw [show z + ((i' : ℕ) + 1 : ℕ) • u' + 0 • u = z + i' • u' + u' by
    rw [zero_smul, add_zero, add_smul, one_smul, add_assoc]] at s3
  rw [show z + ((i' : ℕ) + 1 : ℕ) • u' + m • u = z + i' • u' + m • u + u' by rw [add_smul, one_smul]; abel] at s4
  have key := psi_scaled_second_diff ha (w₁ := w (z + i' • u')) (w₂ := w (z + i' • u' + m • u))
    (w₃ := w (z + i' • u' + u')) (w₄ := w (z + i' • u' + m • u + u')) (hpt _ s1.1 s1.2) (hpt _ s2.1 s2.2)
    (hpt _ s3.1 s3.2) (hpt _ s4.1 s4.2)
  have ecomb : (fieldF a A h (z + i' • u' + m • u + u') - fieldF a A h (z + i' • u' + m • u)) -
      (fieldF a A h (z + i' • u' + u') - fieldF a A h (z + i' • u')) =
      ((a : ℂ))⁻¹ • (psiP ((a : ℂ) • w (z + i' • u' + m • u + u')) - psiP ((a : ℂ) • w (z + i' • u' + m • u)) -
        psiP ((a : ℂ) • w (z + i' • u' + u')) + psiP ((a : ℂ) • w (z + i' • u'))) := by
    simp only [fieldF, smul_sub, smul_add]
    abel
  rw [ecomb]
  refine key.trans ?_
  have hmx : max ‖w (z + i' • u' + m • u) - w (z + i' • u')‖ ‖w (z + i' • u' + m • u + u') - w (z + i' • u' + u')‖ ≤
      m * (a * G) := max_le h21 h43
  have hG0 : 0 ≤ a * G := (norm_nonneg _).trans (hcol i' hi').1
  gcongr

end NearDataPsi
end CoreLean

end
