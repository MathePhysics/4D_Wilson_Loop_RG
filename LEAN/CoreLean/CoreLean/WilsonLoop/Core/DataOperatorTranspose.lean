module

public import CoreLean.CriticalConcrete
public import CoreLean.WilsonLoop.Core.ShellReduction
import CoreLean.WalkBlockInterp

/-!
# Weighted transposition on data points

## Main statements

* `HasBlockKernelBound.transpose_pairF` transfers a singleton block estimate across
  the data pairing, including its volume ratio.
* `HasBlockKernelBound.add_transpose_add` bounds the three terms of the compressed square defect.

## Implementation notes

The estimate uses the operator norm on matrices. The pairing `CriticalConcrete.pairF`
specialises to `SequenceIndex.pairB` at the spacings of the determining points.

## References

* Supplement `prop:data-operators`(iii), `eq:delta-k-core`, `eq:delta-k-core-bound`.
-/

public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.HasBlockKernelBound

open Matrix CriticalConcrete ConcretePairing

variable {X : Type*} [Fintype X] {N : ℕ} [NeZero N] {ℓ : X → ℝ}
  {T Tt R : Module.End ℂ (X → Matrix (Fin N) (Fin N) ℂ)} {k : X → X → ℝ}

/-- Supplement `prop:data-operators`(iii). Transposition costs the ratio of the
source and target volumes and the comparison factor `N` of Core `lem:block-interpolation`. -/
theorem transpose_pairF (h : HasBlockKernelBound singleton singleton T k)
    (hℓ : ∀ z, 0 < ℓ z) (ht : ∀ f g, pairF ℓ (T f) g = pairF ℓ f (Tt g)) :
    HasBlockKernelBound singleton singleton Tt
      (fun z u ↦ N * (ℓ u / ℓ z) ^ 4 * k u z) := by
  classical
  intro z u x hx g hg M hM hgM
  have hx' : x = z := hx
  subst x
  let W := Tt g z
  let f : X → Matrix (Fin N) (Fin N) ℂ := Pi.single z Wᴴ
  have hf : Function.support f ⊆ ({z} : Set X) :=
    fun i hi ↦ of_not_not fun hne ↦ hi (Pi.single_eq_of_ne hne _)
  have hb : ‖T f u‖ ≤ k u z * ‖W‖ := by
    apply h (y := u) rfl hf (norm_nonneg _)
    rintro i (rfl : i = z)
    simp [f, Matrix.l2_opNorm_conjTranspose]
  have hk : 0 ≤ k u z := by
    simpa using h (y := u) (x := u) (w := z) rfl (f := 0) (by simp) zero_le_one
      (fun i _ ↦ by simp)
  have e := ht f g
  simp only [pairF, wpair_apply] at e
  rw [Finset.sum_eq_single u (fun i _ hi ↦ by
        rw [not_ne_iff.mp (fun hne ↦ hi (hg hne)), mul_zero]; simp [ntr]) (by simp),
      Finset.sum_eq_single z (fun i _ hi ↦ by simp [f, Pi.single_eq_of_ne hi, ntr]) (by simp),
      show f z = Wᴴ from Pi.single_eq_same _ _, BlockInterp.ntr_conj_mul_self W] at e
  have hz := hℓ z
  have hn : ℓ z ^ 4 * hs2 W ≤ ℓ u ^ 4 * (k u z * ‖W‖ * M) := by
    have he := congrArg norm e
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (hs2_nonneg W)] at he
    rw [← he]
    exact mul_le_mul_of_nonneg_left ((norm_ntr_mul_le _ _).trans
      (mul_le_mul ((hs_le_opNorm (NeZero.pos N) _).trans hb)
        ((hs_le_opNorm (NeZero.pos N) _).trans (hgM u rfl)) (hs_nonneg _)
          ((norm_nonneg _).trans hb))) (by positivity)
  change ‖W‖ ≤ N * (ℓ u / ℓ z) ^ 4 * k u z * M
  rcases (norm_nonneg W).eq_or_lt with h0 | hw
  · rw [← h0]; positivity
  apply le_of_mul_le_mul_left _ (mul_pos (pow_pos hz 4) hw)
  have hs := pow_le_pow_left₀ (norm_nonneg _) (opNorm_le_sqrt_mul_hs W) 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hs_sq] at hs
  calc
    _ = ℓ z ^ 4 * ‖W‖ ^ 2 := by ring
    _ ≤ ℓ z ^ 4 * (N * hs2 W) := by gcongr
    _ = N * (ℓ z ^ 4 * hs2 W) := by ring
    _ ≤ N * (ℓ u ^ 4 * (k u z * ‖W‖ * M)) := by gcongr
    _ = _ := by field_simp

/-- The middle term of Supplement `eq:delta-k-core` is the data transpose of the
first. The majorant here has the orientation of `DataShell.delta_le`. -/
theorem add_transpose_add {l : X → X → ℝ} (h : HasBlockKernelBound singleton singleton T k)
    (hℓ : ∀ z, 0 < ℓ z) (ht : ∀ f g, pairF ℓ (T f) g = pairF ℓ f (Tt g))
    (hr : HasBlockKernelBound singleton singleton R l) :
    HasBlockKernelBound singleton singleton (T + Tt + R)
      (fun z u ↦ k z u + N * (ℓ u ^ 2 / ℓ z ^ 2) ^ 2 * k u z + l z u) := by
  intro z u x hx f hf M hM hM'
  simp only [LinearMap.add_apply, Pi.add_apply, ← div_pow, ← pow_mul, add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (h hx hf hM hM')
      (h.transpose_pairF hℓ ht hx hf hM hM'))) (hr hx hf hM hM'))

/-- Supplement `eq:delta-k-core`. See `HasBlockKernelBound.add_transpose_add`. -/
@[deprecated (since := "2026-12-31")]
alias delta := add_transpose_add

end CoreLean.WilsonLoop.HasBlockKernelBound
