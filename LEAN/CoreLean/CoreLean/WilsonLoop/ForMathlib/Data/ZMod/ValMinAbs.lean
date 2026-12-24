module

public import Mathlib.Data.ZMod.ValMinAbs

@[expose] public section

/-!
# The signed representative in `ZMod`: steps towards `0` and sums

The signed representative `a.valMinAbs ∈ (-n/2, n/2]` of `a : ZMod n` moves by one when `a` moves
by one towards `0`: `(a - 1).valMinAbs = a.valMinAbs - 1` if `a.valMinAbs > 0`, and
`(a + 1).valMinAbs = a.valMinAbs + 1` if `a.valMinAbs < 0`.  This is the step of the descent which
shows that the boxes of sites of the torus are connected
(`CoreLean.WilsonLoop.isConn_valMinAbs_box`).

A small integer `k`, `2|k| < n`, is its own representative, so a sum over `(ℤ/n)^ι` of a function
of the representatives supported on small points is a sum over `ℤ^ι`, independent of `n`.

## Main results

* `ZMod.valMinAbs_sub_one_of_pos`, `ZMod.valMinAbs_add_one_of_neg`.
* `ZMod.intCast_eq_intCast_iff_of_abs_sub_lt`: integers closer than `n` are congruent modulo `n`
  only if they are equal.
* `ZMod.valMinAbs_intCast_of_two_mul_abs_lt`: `(k : ZMod n).valMinAbs = k` if `2|k| < n`.
* `ZMod.sum_comp_valMinAbs_eq_sum`: a sum over `(ℤ/n)^ι` of a function of the signed
  representatives, supported in a finite set of small points, is the sum over that set (the
  Bloch fibres of local operators, `CoreLean.WilsonLoop.HasLimitKernel.hasFibreSymbol`).

## Implementation notes

These are candidates for `Mathlib/Data/ZMod/ValMinAbs.lean`, next to `ZMod.valMinAbs_spec`.
-/

namespace ZMod

variable {n : ℕ} [NeZero n] {a : ZMod n}

/-- **A residue with a positive signed representative, moved by `-1`**: the representative
moves by `-1`. -/
theorem valMinAbs_sub_one_of_pos (ha : 0 < a.valMinAbs) :
    (a - 1).valMinAbs = a.valMinAbs - 1 := by
  have hI := valMinAbs_mem_Ioc a
  rw [valMinAbs_spec]
  refine ⟨by simp, ?_⟩
  simp only [Set.mem_Ioc] at hI ⊢
  omega

/-- **A residue with a negative signed representative, moved by `+1`**: the representative
moves by `+1`. -/
theorem valMinAbs_add_one_of_neg (ha : a.valMinAbs < 0) :
    (a + 1).valMinAbs = a.valMinAbs + 1 := by
  have hn : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hI := valMinAbs_mem_Ioc a
  rw [valMinAbs_spec]
  refine ⟨by simp, ?_⟩
  simp only [Set.mem_Ioc] at hI ⊢
  omega

omit [NeZero n] in
/-- **Integers closer than `n` are congruent modulo `n` only if they are equal.** -/
theorem intCast_eq_intCast_iff_of_abs_sub_lt {a b : ℤ} (h : |a - b| < n) :
    (a : ZMod n) = b ↔ a = b := by
  refine ⟨fun e ↦ ?_, fun e ↦ e ▸ rfl⟩
  have := Int.eq_zero_of_abs_lt_dvd ((intCast_eq_intCast_iff_dvd_sub a b n).1 e)
    (by rwa [abs_sub_comm])
  omega

/-- **A small integer is its own signed representative**: `(k : ZMod n).valMinAbs = k` if
`2|k| < n`. -/
theorem valMinAbs_intCast_of_two_mul_abs_lt {k : ℤ} (hk : 2 * |k| < n) :
    (k : ZMod n).valMinAbs = k := by
  have h := abs_lt.1 (show |k * 2| < n by rwa [abs_mul, abs_two, mul_comm])
  exact (valMinAbs_spec _ _).2 ⟨rfl, h.1, h.2.le⟩

/-- **A sum over `(ℤ/n)^ι` of a function of the signed representatives**
`h̃ = (valMinAbs (h i))_i ∈ (-n/2, n/2]^ι`: if `f` vanishes off a finite set `S` of points with
`2|k_i| < n`, then `Σ_{h ∈ (ℤ/n)^ι} f(h̃) = Σ_{k ∈ S} f(k)`. -/
theorem sum_comp_valMinAbs_eq_sum {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    {S : Finset (ι → ℤ)} (hS : ∀ k ∈ S, ∀ i, 2 * |k i| < n) {f : (ι → ℤ) → M}
    (hf : ∀ k ∉ S, f k = 0) :
    ∑ h : ι → ZMod n, f (fun i ↦ (h i).valMinAbs) = ∑ k ∈ S, f k := by
  classical
  have hrep (k : ι → ℤ) (hk : k ∈ S) : (fun i ↦ (k i : ZMod n).valMinAbs) = k :=
    funext fun i ↦ valMinAbs_intCast_of_two_mul_abs_lt (hS k hk i)
  symm
  calc ∑ k ∈ S, f k = ∑ k ∈ S, f (fun i ↦ (k i : ZMod n).valMinAbs) :=
        Finset.sum_congr rfl fun k hk ↦ by rw [hrep k hk]
    _ = ∑ h ∈ S.image (fun k i ↦ (k i : ZMod n)), f (fun i ↦ (h i).valMinAbs) := by
        rw [Finset.sum_image]
        intro k hk k' hk' e
        rw [← hrep k hk, ← hrep k' hk']
        exact funext fun i ↦ by rw [show (k i : ZMod n) = k' i from congrFun e i]
    _ = ∑ h : ι → ZMod n, f (fun i ↦ (h i).valMinAbs) :=
        Finset.sum_subset (Finset.subset_univ _) fun h _ hh ↦ hf _ fun hmem ↦
          hh (Finset.mem_image.2 ⟨_, hmem, funext fun i ↦ coe_valMinAbs (h i)⟩)

end ZMod
