module

public import CoreLean.ConcretePairing
public import CoreLean.Norms
public import CoreLean.WilsonLoop.Lattice.Form1CutOff
import CoreLean.OpNorm
import CoreLean.RetainedUnitCurrent
import CoreLean.SchurII

/-!
# The sum of the norms of a one-form — duality for the trace pairings

The sum `Σ_{μ,x} ‖A_μ(x)‖` of the operator norms of the values of a one-form is, up to the factor
`N`, dual to the supremum of the values for the trace pairing.  A bound of a transposed operator in
suprema is therefore the same as a bound of the operator in these sums.  The chain rule is applied
to the operators, and not to their transposes, in Supplement `prop:two-run-gradients`.

## Main definitions

* `Form1.mass`: the sum of the norms of the values of a one-form.
* `Form1.cutOffL`: the cut-off of a form to a set of bonds, as a continuous linear map.

## Main statements

* `exists_sum_norm_le_wpair`, `Form1.exists_mass_le_pairForm1`: a function with values of norm at
  most `1` which tests the sum of the norms.
* `norm_wpair_le_sum`, `Form1.norm_pairForm1_le_mass`: the converse bounds.
* `Form1.mass_cutOff_le`, `Form1.norm_le_mass`: the cut-off, and the supremum of the values.

## References

* Supplement `prop:two-run-gradients`; Core `eq:linearising-transposes`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Matrix
open Finset CoreLean.ConcretePairing

noncomputable section

namespace CoreLean

variable {N : ℕ} {ι : Type*} [Fintype ι]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### Functions on a finite set -/

/-- **A test function for the sum of the norms** (Core `eq:linearising-transposes`): a multiple of
the adjoint at each point. -/
theorem exists_sum_norm_le_wpair [NeZero N] {w : ℝ} (hw : 0 ≤ w) (f : ι → Mat) :
    ∃ g : ι → Mat, (∀ i, ‖g i‖ ≤ 1) ∧
      w * ∑ i, ‖f i‖ ≤ N * ‖wpair (fun _ ↦ (w : ℂ)) f g‖ := by
  refine ⟨fun i ↦ ((‖f i‖⁻¹ : ℝ) : ℂ) • (f i)ᴴ, fun i ↦ ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, Matrix.l2_opNorm_conjTranspose]
    exact inv_mul_le_one
  have hntr (i) : ntr (f i * (((‖f i‖⁻¹ : ℝ) : ℂ) • (f i)ᴴ)) =
      ((‖f i‖⁻¹ * hs (f i) ^ 2 : ℝ) : ℂ) := by
    rw [mul_smul_comm, ntr, Matrix.trace_smul, Matrix.trace_mul_comm, smul_eq_mul, mul_left_comm,
      Complex.ofReal_mul, ← Schur.ntr_conj_self, ntr]
  have hval (i) : ‖f i‖ ≤ N * (‖f i‖⁻¹ * hs (f i) ^ 2) := by
    rcases (norm_nonneg (f i)).eq_or_lt with h | h
    · rw [← h]; simp
    rw [mul_left_comm, le_inv_mul_iff₀ h, ← sq]
    refine (pow_le_pow_left₀ h.le (opNorm_le_sqrt_mul_hs (f i)) 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  have hsum : wpair (fun _ ↦ (w : ℂ)) f (fun i ↦ ((‖f i‖⁻¹ : ℝ) : ℂ) • (f i)ᴴ) =
      ((w * ∑ i, ‖f i‖⁻¹ * hs (f i) ^ 2 : ℝ) : ℂ) := by
    simp only [wpair_apply, hntr, Complex.ofReal_mul, Complex.ofReal_sum, mul_sum]
  rw [hsum, Complex.norm_real, Real.norm_of_nonneg
    (mul_nonneg hw (sum_nonneg fun i _ ↦ by positivity)), mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hw
  rw [mul_sum]
  exact sum_le_sum fun i _ ↦ hval i

/-- The pairing with a bounded function is at most the sum of the norms. -/
theorem norm_wpair_le_sum [NeZero N] {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) (f : ι → Mat)
    {g : ι → Mat} {M : ℝ} (hg : ∀ i, r i * ‖g i‖ ≤ M) :
    ‖wpair (fun i ↦ (r i : ℂ)) f g‖ ≤ M * ∑ i, ‖f i‖ := by
  rw [wpair_apply, mul_sum]
  refine norm_sum_le_of_le _ fun i _ ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr i)]
  calc r i * ‖ntr (f i * g i)‖ ≤ r i * (‖f i‖ * ‖g i‖) :=
        mul_le_mul_of_nonneg_left (RetainedUnit.norm_ntr_le_mul _ _) (hr i)
    _ = r i * ‖g i‖ * ‖f i‖ := by ring
    _ ≤ M * ‖f i‖ := mul_le_mul_of_nonneg_right (hg i) (norm_nonneg _)

/-! ### One-forms -/

namespace Form1

variable {n : ℕ} [NeZero n]

/-- The sum of the norms of the values of a one-form. -/
def mass (A : Form1 N n) : ℝ := ∑ μ, ∑ x, ‖A μ x‖

theorem mass_nonneg (A : Form1 N n) : 0 ≤ mass A :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _

theorem mass_mono {A B : Form1 N n} (h : ∀ μ x, ‖A μ x‖ ≤ ‖B μ x‖) : mass A ≤ mass B :=
  sum_le_sum fun μ _ ↦ sum_le_sum fun x _ ↦ h μ x

@[simp]
theorem mass_neg (A : Form1 N n) : mass (-A) = mass A := by simp [mass]

theorem mass_add_le (A B : Form1 N n) : mass (A + B) ≤ mass A + mass B := by
  simp only [mass, ← sum_add_distrib]
  exact sum_le_sum fun μ _ ↦ sum_le_sum fun x _ ↦ norm_add_le _ _

theorem mass_sub_le (A B : Form1 N n) : mass (A - B) ≤ mass A + mass B := by
  simpa only [sub_eq_add_neg, mass_neg] using mass_add_le A (-B)

/-- Multiplying a one-form by `c : ℂ` scales the unweighted sum of its operator norms by
`‖c‖` (Core `def:norms`(iv) with unit spacing and `p = 1`). -/
theorem mass_smul (c : ℂ) (A : Form1 N n) : mass (c • A) = ‖c‖ * mass A := by
  simp only [mass, Pi.smul_apply, norm_smul, mul_sum]

/-- The unweighted sum of the operator norms is continuous in the one-form
(Core `def:norms`(iv) with unit spacing and `p = 1`). -/
theorem continuous_mass : Continuous (mass : Form1 N n → ℝ) := by
  unfold mass
  fun_prop

/-- The supremum of the values is at most the sum of their norms. -/
theorem norm_le_mass (A : Form1 N n) : ‖A‖ ≤ mass A := by
  refine (pi_norm_le_iff_of_nonneg (mass_nonneg A)).2 fun μ ↦
    (pi_norm_le_iff_of_nonneg (mass_nonneg A)).2 fun x ↦ ?_
  exact (single_le_sum (f := fun x ↦ ‖A μ x‖) (fun _ _ ↦ norm_nonneg _) (mem_univ x)).trans
    (single_le_sum (f := fun μ ↦ ∑ x, ‖A μ x‖) (fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _)
      (mem_univ μ))

/-- The cut-off of a form to a set of bonds, as a continuous linear map (Core `def:norms`(i)). -/
def cutOffL (P : Fin 4 → Site n → Prop) : Form1 N n →L[ℂ] Form1 N n :=
  LinearMap.toContinuousLinearMap
    { toFun := cutOff P
      map_add' := fun A B ↦ by
        funext μ x
        by_cases h : P μ x
        · simp only [Pi.add_apply, cutOff_apply_of_mem h]
        · simp only [Pi.add_apply, cutOff_apply_of_notMem h, add_zero]
      map_smul' := fun c A ↦ by
        funext μ x
        by_cases h : P μ x
        · simp only [Pi.smul_apply, cutOff_apply_of_mem h, RingHom.id_apply]
        · simp only [Pi.smul_apply, cutOff_apply_of_notMem h, smul_zero] }

@[simp]
theorem cutOffL_apply (P : Fin 4 → Site n → Prop) (A : Form1 N n) :
    cutOffL P A = cutOff P A := rfl

/-- The cut-off does not increase the sum of the norms. -/
theorem mass_cutOff_le (P : Fin 4 → Site n → Prop) (A : Form1 N n) :
    mass (cutOff P A) ≤ mass A :=
  mass_mono fun μ x ↦ by
    by_cases h : P μ x
    · rw [cutOff_apply_of_mem h]
    · rw [cutOff_apply_of_notMem h, norm_zero]
      exact norm_nonneg _

/-- **A test form for the sum of the norms** (Core `eq:linearising-transposes`). -/
theorem exists_mass_le_pairForm1 [NeZero N] {a : ℝ} (ha : 0 ≤ a) (A : Form1 N n) :
    ∃ g : Form1 N n, (∀ μ x, ‖g μ x‖ ≤ 1) ∧
      a ^ 4 * mass A ≤ N * ‖pairForm1 (a : ℂ) A g‖ := by
  obtain ⟨g, hg, h⟩ := exists_sum_norm_le_wpair (pow_nonneg ha 4)
    (fun b : Fin 4 × Site n ↦ A b.1 b.2)
  refine ⟨fun μ x ↦ g (μ, x), fun μ x ↦ hg _, ?_⟩
  rw [mass, pairForm1_apply', ← Fintype.sum_prod_type' fun μ x ↦ ‖A μ x‖]
  simpa only [wpair_apply, Fintype.sum_prod_type, Complex.ofReal_pow] using h

/-- The pairing with a bounded form is at most the sum of the norms. -/
theorem norm_pairForm1_le_mass [NeZero N] {a : ℝ} (ha : 0 ≤ a) (A : Form1 N n)
    {g : Form1 N n} {M : ℝ} (hg : ∀ μ x, a ^ 4 * ‖g μ x‖ ≤ M) :
    ‖pairForm1 (a : ℂ) A g‖ ≤ M * mass A := by
  have h := norm_wpair_le_sum (r := fun _ : Fin 4 × Site n ↦ a ^ 4) (fun _ ↦ pow_nonneg ha 4)
    (fun b ↦ A b.1 b.2) (g := fun b ↦ g b.1 b.2) fun b ↦ hg b.1 b.2
  rw [mass, pairForm1_apply', ← Fintype.sum_prod_type' fun μ x ↦ ‖A μ x‖]
  simpa only [wpair_apply, Fintype.sum_prod_type, Complex.ofReal_pow] using h

end Form1

end CoreLean
