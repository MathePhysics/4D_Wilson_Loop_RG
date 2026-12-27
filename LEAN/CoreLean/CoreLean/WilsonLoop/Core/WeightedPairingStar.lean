module

public import CoreLean.ConcretePairing
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The weighted trace pairings are positive on `(f̄, f)`

Upstream's weighted pairing `wpair w (f, g) = Σ_i w_i tr(f(i)g(i))` of matrix-valued functions on
a finite set (`CoreLean.ConcretePairing.wpair`, the pairings `⟨·,·⟩` of Core `eq:pairing` and
`(·,·)_w` of `def:operators`(iii)) is bilinear; with the pointwise conjugate transpose `f ↦ f^*`
(the `star` of the functions) it gives the Hilbert structure `(f, g) ↦ ⟨f^*, g⟩`, and for weights
`w_i ≥ 0` it is positive: `⟨f^*, f⟩ = Σ_i w_i tr(f(i)^*f(i)) ≥ 0`, with equality only for `f = 0`
when the weights are positive.  The order on `ℂ` is `ComplexOrder`: `0 ≤ z` means that `z` is a
nonnegative real number.

Upstream proves the nondegeneracy of the pairings (`wpair_nondegenerate`) with this computation;
the statements here are the positivity itself, which the invertibility of the Core's operators at
the trivial configuration uses.

## Main statements

* `CoreLean.ConcretePairing.ntr_star_mul_self_nonneg`, `ntr_star_mul_self_eq_zero_iff`:
  `tr(X^*X) ≥ 0`, with equality only for `X = 0`.
* `CoreLean.ConcretePairing.wpair_star_self_nonneg`, `wpair_star_self_eq_zero_iff`:
  `⟨f^*, f⟩_w ≥ 0` for `w ≥ 0`, with equality only for `f = 0` when `w > 0`.
* `CoreLean.ConcretePairing.pairForm1_star_self_nonneg`, `pairForm1_star_self_eq_zero_iff`:
  the same for the pairing of `1`-forms, `a > 0`.
* `CoreLean.ConcretePairing.pair2_star_self_nonneg`, `pair2_star_self_eq_zero_iff`: the same for
  the pairing of `2`-forms, which is definite on the components `F_{μν}`, `μ < ν`.
* `CoreLean.ConcretePairing.transpose_map_of_symm`: the transpose of a map intertwining two
  symmetric maps intertwines them.
* `CoreLean.ConcretePairing.wpair_star_star`, `transpose_star`: for real weights the pairing is
  real, `⟨f^*, g^*⟩ = \overline{⟨f, g⟩}`, so that transposes of maps commuting with the conjugate
  transpose commute with it.

## References

* Core `eq:pairing`, `def:operators`(iii).
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

noncomputable section

namespace CoreLean

namespace ConcretePairing

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`tr(X^*X) ≥ 0`**, for the normalised trace `tr = N⁻¹Tr`. -/
theorem ntr_star_mul_self_nonneg (X : Mat) : 0 ≤ ntr (star X * X) := by
  rw [ntr]
  refine mul_nonneg ?_ (posSemidef_conjTranspose_mul_self X).trace_nonneg
  exact inv_nonneg.2 (by exact_mod_cast N.cast_nonneg)

/-- **`tr(X^*X) = 0` only for `X = 0`**. -/
theorem ntr_star_mul_self_eq_zero_iff {X : Mat} : ntr (star X * X) = 0 ↔ X = 0 := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    exact ⟨fun _ ↦ Subsingleton.elim _ _, fun h ↦ by simp [h, ntr]⟩
  have hN' : (N : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hN.ne')
  rw [ntr, mul_eq_zero, or_iff_right hN', star_eq_conjTranspose,
    trace_conjTranspose_mul_self_eq_zero_iff]

variable {ι : Type*} [Fintype ι]

/-- **The weighted pairing is positive on `(f^*, f)`** for nonnegative weights:
`⟨f^*, f⟩_w = Σ_i w_i tr(f(i)^*f(i)) ≥ 0`. -/
theorem wpair_star_self_nonneg {w : ι → ℂ} (hw : ∀ i, 0 ≤ w i) (f : ι → Mat) :
    0 ≤ wpair w (star f) f := by
  rw [wpair_apply]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (ntr_star_mul_self_nonneg (f i))

/-- **The weighted pairing is definite on `(f^*, f)`** for positive weights:
`⟨f^*, f⟩_w = 0` only for `f = 0`. -/
theorem wpair_star_self_eq_zero_iff {w : ι → ℂ} (hw : ∀ i, 0 < w i) {f : ι → Mat} :
    wpair w (star f) f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by simp [h]⟩
  rw [wpair_apply] at h
  simp only [Pi.star_apply] at h
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (hw i).le (ntr_star_mul_self_nonneg (f i))] at h
  exact ntr_star_mul_self_eq_zero_iff.1
    ((mul_eq_zero.1 (h i (Finset.mem_univ i))).resolve_left (hw i).ne')

/-- **The weighted pairing is real for real weights**: `⟨f^*, g^*⟩_w = \overline{⟨f, g⟩_w}`. -/
theorem wpair_star_star {w : ι → ℂ} (hw : ∀ i, star (w i) = w i) (f g : ι → Mat) :
    wpair w (star f) (star g) = star (wpair w f g) := by
  simp only [wpair_apply, star_sum, star_mul', hw, Pi.star_apply, ntr, star_inv₀, star_natCast,
    ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.trace_mul_comm (f i)ᴴ, mul_comm (w i)]

section Transpose

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

/-- **The transpose of a map intertwining two symmetric maps intertwines them**: if `P_E`, `P_F`
are symmetric for `B_E`, `B_F` and `T P_E = P_F T`, then `T^T P_F = P_E T^T`. -/
theorem transpose_map_of_symm {BE : LinearMap.BilinForm ℂ E} {BF : LinearMap.BilinForm ℂ F}
    (hE : BE.Nondegenerate) {PE : Module.End ℂ E} {PF : Module.End ℂ F}
    (hPE : ∀ x y, BE (PE x) y = BE x (PE y)) (hPF : ∀ x y, BF (PF x) y = BF x (PF y))
    {T : E →ₗ[ℂ] F} (hT : ∀ x, T (PE x) = PF (T x)) (μ : F) :
    transpose BE BF hE T (PF μ) = PE (transpose BE BF hE T μ) := by
  rw [← sub_eq_zero]
  refine hE.1 _ fun y ↦ ?_
  rw [map_sub, LinearMap.sub_apply, transpose_spec, hPF, ← hT, ← transpose_spec BE BF hE, hPE,
    sub_self]

variable [InvolutiveStar E] [InvolutiveStar F]

/-- **The transpose of a map commuting with the conjugations commutes with them**, for forms which
are real for the conjugations (`B(x^*, y^*) = \overline{B(x, y)}`). -/
theorem transpose_star {BE : LinearMap.BilinForm ℂ E} {BF : LinearMap.BilinForm ℂ F}
    (hE : BE.Nondegenerate) (hBE : ∀ x y, BE (star x) (star y) = star (BE x y))
    (hBF : ∀ x y, BF (star x) (star y) = star (BF x y)) {T : E →ₗ[ℂ] F}
    (hT : ∀ x, T (star x) = star (T x)) (μ : F) :
    transpose BE BF hE T (star μ) = star (transpose BE BF hE T μ) := by
  rw [← sub_eq_zero]
  refine hE.1 _ fun y ↦ ?_
  rw [map_sub, LinearMap.sub_apply, transpose_spec, ← star_star y, hBE, transpose_spec, hT,
    ← hBF, sub_self]

end Transpose

variable {n : ℕ} [NeZero n]

/-- **The pairing of `1`-forms is positive on `(A^*, A)`**: `⟨A^*, A⟩ = Σ_μ⟨A_μ^*, A_μ⟩ ≥ 0`
(`eq:pairing`), for `a` real. -/
theorem pairForm1_star_self_nonneg (a : ℝ) (A : Form1 N n) :
    0 ≤ pairForm1 (a : ℂ) (star A) A := by
  rw [pairForm1_apply']
  refine Finset.sum_nonneg fun μ _ ↦ wpair_star_self_nonneg (fun _ ↦ ?_) (A μ)
  exact_mod_cast (by positivity : (0 : ℝ) ≤ a ^ 4)

/-- **The pairing of `1`-forms is definite on `(A^*, A)`** for `a > 0`. -/
theorem pairForm1_star_self_eq_zero_iff {a : ℝ} (ha : 0 < a) {A : Form1 N n} :
    pairForm1 (a : ℂ) (star A) A = 0 ↔ A = 0 := by
  have hw : ∀ _ : Site n, (0 : ℂ) < (a : ℂ) ^ 4 := fun _ ↦ by exact_mod_cast pow_pos ha 4
  refine ⟨fun h ↦ funext fun μ ↦ ?_, fun h ↦ by simp [h]⟩
  rw [pairForm1_apply'] at h
  simp only [Pi.star_apply] at h
  rw [Finset.sum_eq_zero_iff_of_nonneg fun μ _ ↦
    wpair_star_self_nonneg (fun x ↦ (hw x).le) (A μ)] at h
  exact (wpair_star_self_eq_zero_iff hw).1 (h μ (Finset.mem_univ μ))

/-- **The pairing of `2`-forms is positive on `(F^*, F)`**:
`⟨F^*, F⟩ = Σ_{μ<ν}⟨F_{μν}^*, F_{μν}⟩ ≥ 0` (`eq:pairing`), for `a` real. -/
theorem pair2_star_self_nonneg (a : ℝ) (F : Form2 N n) : 0 ≤ pair2 (a : ℂ) (star F) F := by
  refine Finset.sum_nonneg fun μ _ ↦ Finset.sum_nonneg fun ν _ ↦ ?_
  split_ifs
  · rw [← wpair_form0]
    exact wpair_star_self_nonneg (fun _ ↦ by exact_mod_cast (by positivity : (0 : ℝ) ≤ a ^ 4)) _
  · exact le_rfl

/-- **The pairing of `2`-forms is definite on `(F^*, F)`** for `a > 0`: `⟨F^*, F⟩ = 0` only when
the components `F_{μν}`, `μ < ν`, vanish. -/
theorem pair2_star_self_eq_zero_iff {a : ℝ} (ha : 0 < a) {F : Form2 N n} :
    pair2 (a : ℂ) (star F) F = 0 ↔ ∀ μ ν, μ < ν → F μ ν = 0 := by
  have hw : ∀ _ : Site n, (0 : ℂ) < (a : ℂ) ^ 4 := fun _ ↦ by exact_mod_cast pow_pos ha 4
  have hnn (μ ν : Fin 4) :
      0 ≤ if μ < ν then pair0 (a : ℂ) ((star F) μ ν) (F μ ν) else 0 := by
    split_ifs
    · exact wpair_star_self_nonneg (fun x ↦ (hw x).le) _
    · exact le_rfl
  refine ⟨fun h μ ν hμν ↦ ?_, fun h ↦ ?_⟩
  · rw [pair2, Finset.sum_eq_zero_iff_of_nonneg fun μ _ ↦ Finset.sum_nonneg fun ν _ ↦ hnn μ ν]
      at h
    have h' := (Finset.sum_eq_zero_iff_of_nonneg fun ν _ ↦ hnn μ ν).1 (h μ (Finset.mem_univ _)) ν
      (Finset.mem_univ _)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hμν h, ← wpair_form0] at h'
    exact (wpair_star_self_eq_zero_iff hw).1 h'
  · refine Finset.sum_eq_zero fun μ _ ↦ Finset.sum_eq_zero fun ν _ ↦ ?_
    split_ifs with hμν
    · rw [← wpair_form0, Pi.star_apply, Pi.star_apply, h μ ν hμν, star_zero, map_zero]
    · rfl

end ConcretePairing

end CoreLean
