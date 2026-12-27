module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Interpolation at the centre of a square

## Main statement

* `Complex.norm_le_at_center_of_square` interpolates bounds on one side and on the
  remaining three sides of a square for a holomorphic map into a complex normed space.

## Implementation notes

Translate the centre to zero and evaluate a norming functional on the map. The product
over the four quarter turns is rotation invariant, so the bottom side suffices to bound
it on the boundary. Taking a fourth root also covers a zero bound on any side.

## References

* Core, `lem:holomorphic-estimates`(v).
-/

public section

open Set Metric

namespace Complex

/-- **Interpolation at the centre of a square** (Core, `lem:holomorphic-estimates`(v)).
In coordinates relative to `c`, assume a bound `ε` on the lower side and `M` on the upper
and vertical sides. The map need only be continuous up to the boundary. -/
theorem norm_le_at_center_of_square {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {φ : ℂ → E} {c : ℂ} {a M ε : ℝ} (ha : 0 < a)
    (hφ : DiffContOnCl ℂ (fun z ↦ φ (c + z)) (Ioo (-a) a ×ℂ Ioo (-a) a))
    (hε : ∀ z : ℂ, |z.re| ≤ a → z.im = -a → ‖φ (c + z)‖ ≤ ε)
    (hM : ∀ z : ℂ, (|z.re| ≤ a ∧ z.im = a) ∨ (|z.re| = a ∧ |z.im| ≤ a) →
      ‖φ (c + z)‖ ≤ M) :
    ‖φ c‖ ≤ M ^ (3 / 4 : ℝ) * ε ^ (1 / 4 : ℝ) := by
  let Q := Ioo (-a) a ×ℂ Ioo (-a) a
  obtain ⟨L, hL, hLc⟩ := exists_dual_vector'' ℂ (φ c)
  let f (z : ℂ) := L (φ (c + z))
  have hf : DiffContOnCl ℂ f Q := L.differentiable.comp_diffContOnCl hφ
  have hf_le (z : ℂ) : ‖f z‖ ≤ ‖φ (c + z)‖ :=
    (L.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hL)
  let F (z : ℂ) := f z * f (-z)
  let P (z : ℂ) := F z * F (z * I)
  have mem (z : ℂ) : z ∈ Q ↔ |z.re| < a ∧ |z.im| < a := by
    simp only [Q, mem_reProdIm, mem_Ioo, abs_lt]
  have hF : DiffContOnCl ℂ F Q :=
    hf.smul (hf.comp differentiable_id.neg.diffContOnCl fun z hz ↦ by
      simpa [mem] using hz)
  have hP : DiffContOnCl ℂ P Q :=
    hF.smul (hF.comp (differentiable_id.mul_const I).diffContOnCl fun z hz ↦ by
      simpa [mem, mul_I_re, mul_I_im] using ((mem z).mp hz).symm)
  have turn (z : ℂ) : P (z * I) = P z := by
    simp only [P, F, mul_assoc z I I, I_mul_I, mul_neg_one, neg_neg]
    rw [mul_comm (f (-z)), mul_comm]
  have hε₀ : 0 ≤ ε := (norm_nonneg _).trans (hε ⟨0, -a⟩ (by simpa using ha.le) rfl)
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans
    (hM ⟨0, a⟩ (.inl ⟨by simpa using ha.le, rfl⟩))
  have bottom (z : ℂ) (hx : |z.re| ≤ a) (hy : z.im = -a) : ‖P z‖ ≤ M ^ 3 * ε := by
    have hv : |(z * I).re| = a := by simp [hy, ha.le]
    have hw : |(z * I).im| ≤ a := by rwa [mul_I_im]
    simp only [P, F, norm_mul]
    calc
      _ ≤ (ε * M) * (M * M) := by
        gcongr
        · exact (hf_le z).trans (hε z hx hy)
        · exact (hf_le _).trans (hM _ (.inl ⟨by simpa, by simp [hy]⟩))
        · exact (hf_le _).trans (hM _ (.inr ⟨hv, hw⟩))
        · exact (hf_le _).trans (hM _ (.inr ⟨by simpa using hv, by simpa using hw⟩))
      _ = _ := by ring
  have horizontal (z : ℂ) (hx : |z.re| ≤ a) (hy : z.im = -a ∨ z.im = a) :
      ‖P z‖ ≤ M ^ 3 * ε := by
    rcases hy with hy | hy
    · exact bottom z hx hy
    rw [← turn z, ← turn (z * I), mul_assoc, I_mul_I, mul_neg_one]
    exact bottom _ (by simpa) (by simp [hy])
  have hbd (z : ℂ) (hz : z ∈ frontier Q) : ‖P z‖ ≤ M ^ 3 * ε := by
    have h := neg_lt_self ha
    unfold Q at hz
    rw [frontier_reProdIm, closure_Ioo h.ne, frontier_Ioo h] at hz
    rcases hz with hz | hz
    · exact horizontal z (abs_le.mpr hz.1) hz.2
    rw [← turn z]
    exact horizontal _ (by simpa using abs_le.mpr hz.2) (by rw [mul_I_im]; exact hz.1)
  have hz : (0 : ℂ) ∈ Q := by simp [mem, ha]
  have bound := norm_le_of_forall_mem_frontier_norm_le
    ((isBounded_Ioo _ _).reProdIm (isBounded_Ioo _ _)) hP hbd (subset_closure hz)
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
  rw [mul_pow, ← Real.rpow_mul_natCast hM₀, ← Real.rpow_mul_natCast hε₀]
  norm_num
  simpa [P, F, f, norm_mul, hLc, pow_succ, mul_assoc] using bound

end Complex
