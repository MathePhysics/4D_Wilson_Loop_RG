import CoreLean.Distance
import CoreLean.WilsonLoop.Core.LinfDist
import CoreLean.WilsonLoop.Geometry

/-!
# The periodic distance of the torus `ℝ⁴ / N ℤ⁴`

[WL] (`def:torus-lengths`) measures the chord of a loop on the torus by the periodic
distance `|x - y|_N`: the least `ℓ^∞`-distance between a preimage of `x` and a preimage of `y`.
The statement files define it as `CoreLean.WilsonLoop.torusDist`, coordinate by coordinate the
distance of `x μ - y μ` to the nearest multiple of `N`.  This file shows that it is the
distance of the sup metric of upstream's torus `CoreLean.Tor N = (ℝ / N ℤ)⁴`
(`CoreLean/Distance.lean`) between the projections `CoreLean.projT`, and derives from this its
metric API; on the points of the lattice it is upstream's discrete distance
`CoreLean.Blocks.dinf`.

## Main results

* `CoreLean.WilsonLoop.torusDist_eq_dist_projT`: `|x - y|_N = dist (π x) (π y)` in
  `CoreLean.Tor N`.
* `CoreLean.WilsonLoop.torusDist_comm`, `CoreLean.WilsonLoop.torusDist_self`,
  `CoreLean.WilsonLoop.torusDist_triangle`: `torusDist N` is a pseudometric on `ℝ⁴`.
* `CoreLean.WilsonLoop.torusDist_le_dist`, `CoreLean.WilsonLoop.torusDist_eq_dist`: it is at most
  the `ℓ^∞`-distance, with equality for points less than `N / 2` apart.
* `CoreLean.WilsonLoop.torusDist_add_periodShift`: it is invariant under the periods, and
  `CoreLean.WilsonLoop.exists_dist_le_torusDist`: it is attained by a translate by a period.
* `CoreLean.WilsonLoop.torusDist_smul`: it scales with the lattice.
* `CoreLean.WilsonLoop.torusDist_intCast_eq_dinf`, `CoreLean.WilsonLoop.torusDist_val_eq_dinf`:
  on integer points it is the distance `CoreLean.Blocks.dinf` of their classes in `(ℤ / N ℤ)⁴`.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks

variable {n : ℕ}

/-! ### The distance to the nearest multiple of `N` -/

/-- The nearest multiple of `N` is at least as near as any other one. -/
theorem abs_sub_mul_round_div_le (N : ℕ) (d : ℝ) (z : ℤ) :
    |d - N * round (d / N)| ≤ |d - N * z| := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    have key : ∀ z : ℤ, |d - N * z| = N * |d / N - z| := fun z ↦ by
      rw [show d - N * z = N * (d / N - z) by field_simp, abs_mul, abs_of_pos hNR]
    rw [key, key]
    exact mul_le_mul_of_nonneg_left (round_le _ _) hNR.le

/-- A number of absolute value at most `N / 2` is a representative of least absolute value of
its class modulo `N`. -/
theorem abs_le_abs_sub_mul_of_abs_le_half {N d : ℝ} (hd : |d| ≤ N / 2) (z : ℤ) :
    |d| ≤ |d - N * z| := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
    have hN : 0 ≤ N := by linarith [abs_nonneg d]
    have h2 : |N * z| - |d| ≤ |d - N * z| := by
      have := abs_sub_abs_le_abs_sub (N * z) d
      rwa [abs_sub_comm (N * z) d] at this
    rw [abs_mul, abs_of_nonneg hN] at h2
    nlinarith

/-- The distance of two points of the circle `ℝ / N ℤ` is the distance of the difference of
representatives to the nearest multiple of `N`. -/
theorem dist_coe_addCircle (N : ℕ) (a b : ℝ) :
    dist (a : AddCircle (N : ℝ)) (b : AddCircle (N : ℝ)) = |(a - b) - N * round ((a - b) / N)| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq, inv_mul_eq_div, mul_comm]

/-- The distance to the nearest multiple of `N` of an integer is the distance `cd` of its
class in `ℤ / N ℤ`. -/
theorem abs_sub_mul_round_div_intCast (N : ℕ) (d : ℤ) :
    |(d : ℝ) - N * round ((d : ℝ) / N)| = cd (d : ZMod N) := by
  set r := round ((d : ℝ) / N)
  have hr : (d : ℝ) - N * r = ((d - N * r : ℤ) : ℝ) := by push_cast; ring
  refine le_antisymm ?_ ?_
  · -- `valMinAbs` is a representative `d - N k`, no nearer to `0` than `d - N r`
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).1
      (ZMod.coe_valMinAbs (d : ZMod N))
    refine (abs_sub_mul_round_div_le N d k).trans_eq ?_
    rw [cd, Nat.cast_natAbs, Int.cast_abs, show (d : ZMod N).valMinAbs = d - N * k by linarith]
    push_cast
    rfl
  · rw [hr, ← Int.cast_abs, ← Nat.cast_natAbs, Nat.cast_le]
    rcases eq_or_ne N 0 with rfl | hN
    · simp only [Nat.cast_zero, zero_mul, sub_zero]
      exact Nat.le_refl _
    · have : NeZero N := ⟨hN⟩
      have hd : ((d - N * r : ℤ) : ZMod N) = d := by push_cast; simp
      rw [← hd]
      exact cd_intCast_le _

/-! ### The periodic distance as a distance of the torus -/

/-- The periodic distance is the distance of the sup metric of the torus `(ℝ / N ℤ)⁴` between
the projections of the points. -/
theorem torusDist_eq_dist_projT (N : ℕ) (x y : Fin 4 → ℝ) :
    torusDist N x y = dist (projT N x) (projT N y) := by
  have h0 : 0 ≤ torusDist N x y := (abs_nonneg _).trans
    (Finset.le_sup' (fun μ ↦ |(x μ - y μ) - N * round ((x μ - y μ) / N)|) (Finset.mem_univ 0))
  refine le_antisymm (Finset.sup'_le _ _ fun μ _ ↦ ?_) ((dist_pi_le_iff h0).2 fun μ ↦ ?_)
  · rw [← dist_coe_addCircle]
    exact dist_le_pi_dist (projT N x) (projT N y) μ
  · rw [projT, projT, dist_coe_addCircle]
    exact Finset.le_sup' (fun μ ↦ |(x μ - y μ) - N * round ((x μ - y μ) / N)|) (Finset.mem_univ μ)

/-- The periodic distance is symmetric. -/
theorem torusDist_comm (N : ℕ) (x y : Fin 4 → ℝ) : torusDist N x y = torusDist N y x := by
  simp only [torusDist_eq_dist_projT, dist_comm]

/-- The periodic distance of a point to itself vanishes. -/
@[simp]
theorem torusDist_self (N : ℕ) (x : Fin 4 → ℝ) : torusDist N x x = 0 := by
  simp [torusDist_eq_dist_projT]

/-- The triangle inequality for the periodic distance. -/
theorem torusDist_triangle (N : ℕ) (x y z : Fin 4 → ℝ) :
    torusDist N x z ≤ torusDist N x y + torusDist N y z := by
  simp only [torusDist_eq_dist_projT]
  exact dist_triangle _ _ _

/-- The periodic distance is at most the `ℓ^∞`-distance. -/
theorem torusDist_le_of_forall {x y : Fin 4 → ℝ} {d : ℝ} (h : ∀ μ, |x μ - y μ| ≤ d) :
    torusDist n x y ≤ d := by
  rw [torusDist_eq_dist_projT]
  refine (dist_pi_le_iff ((abs_nonneg _).trans (h 0))).2 fun μ ↦ ?_
  rw [dist_eq_norm]
  exact (norm_coe_sub_le _ _).trans (h μ)

/-- The periodic distance is at most the `ℓ^∞`-distance. -/
theorem torusDist_le_dist (N : ℕ) (x y : Fin 4 → ℝ) : torusDist N x y ≤ dist x y :=
  torusDist_le_of_forall fun μ ↦ by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist x y μ

/-- The periodic distance of two points at `ℓ^∞`-distance at most `N / 2` is their
`ℓ^∞`-distance. -/
theorem torusDist_eq_dist {N : ℕ} {x y : Fin 4 → ℝ} (h : dist x y ≤ N / 2) :
    torusDist N x y = dist x y := by
  refine le_antisymm (torusDist_le_dist N x y)
    ((dist_pi_le_iff (by rw [torusDist_eq_dist_projT]; exact dist_nonneg)).2 fun μ ↦ ?_)
  rw [Real.dist_eq]
  have hμ := dist_le_pi_dist x y μ
  rw [Real.dist_eq] at hμ
  exact (abs_le_abs_sub_mul_of_abs_le_half (hμ.trans h) _).trans
    (Finset.le_sup' (fun μ ↦ |(x μ - y μ) - N * round ((x μ - y μ) / N)|) (Finset.mem_univ μ))

/-! ### Periods -/

/-- The translate by the zero period. -/
@[simp]
theorem periodShift_zero (n : ℕ) : periodShift n 0 = 0 := by
  funext μ
  simp [periodShift]

/-- The period vector of a sum. -/
theorem periodShift_add (n : ℕ) (k k' : Fin 4 → ℤ) :
    periodShift n (k + k') = periodShift n k + periodShift n k' := by
  funext μ
  simp only [periodShift, Pi.add_apply]
  push_cast
  ring

/-- The period vectors of a lattice with `r` times as many sites per side, in its own units. -/
theorem periodShift_mul (r n : ℕ) (k : Fin 4 → ℤ) :
    periodShift (r * n) k = (r : ℝ) • periodShift n k := by
  funext μ
  simp only [periodShift, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- A period projects to `0` on the torus. -/
@[simp]
theorem projT_add_periodShift (x : Fin 4 → ℝ) (k : Fin 4 → ℤ) :
    projT n (x + periodShift n k) = projT n x := by
  funext μ
  simp only [projT, periodShift, Pi.add_apply, AddCircle.coe_add, add_eq_left]
  rw [mul_comm, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]

/-- The periodic distance does not change when the first point is translated by a period. -/
@[simp]
theorem torusDist_add_periodShift (x y : Fin 4 → ℝ) (k : Fin 4 → ℤ) :
    torusDist n (x + periodShift n k) y = torusDist n x y := by
  simp [torusDist_eq_dist_projT]

/-- The periodic distance does not change when the second point is translated by a period. -/
@[simp]
theorem torusDist_add_periodShift_right (x y : Fin 4 → ℝ) (k : Fin 4 → ℤ) :
    torusDist n x (y + periodShift n k) = torusDist n x y := by
  simp [torusDist_eq_dist_projT]

/-- The periodic distance of two points is the distance of the first from a translate of the
second by a period. -/
theorem exists_dist_le_torusDist (x y : Fin 4 → ℝ) :
    ∃ k : Fin 4 → ℤ, dist x (y + periodShift n k) ≤ torusDist n x y := by
  have h0 : 0 ≤ torusDist n x y := by rw [torusDist_eq_dist_projT]; exact dist_nonneg
  refine ⟨fun μ ↦ round ((x μ - y μ) / n), (dist_pi_le_iff h0).2 fun μ ↦ ?_⟩
  rw [Real.dist_eq]
  have h := Finset.le_sup' (fun μ ↦ |(x μ - y μ) - n * round ((x μ - y μ) / n)|)
    (Finset.mem_univ μ)
  simp only [Pi.add_apply, periodShift]
  rw [show x μ - (y μ + n * (round ((x μ - y μ) / n) : ℝ)) =
    x μ - y μ - n * round ((x μ - y μ) / n) by ring]
  exact h

/-- **The periodic distance scales with the lattice**: on the torus with `r` times as many sites
per side, in units of its own bonds, the distance is `r` times as large. -/
theorem torusDist_smul {r : ℕ} (hr : 0 < r) (N : ℕ) (x y : Fin 4 → ℝ) :
    torusDist (r * N) ((r : ℝ) • x) ((r : ℝ) • y) = r * torusDist N x y := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  unfold torusDist
  rw [Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty (fun d : ℝ ↦ (r : ℝ) * d)
    fun a b ↦ mul_max_of_nonneg a b hrR.le]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, Nat.cast_mul]
  rw [← mul_sub, mul_div_mul_left _ _ hrR.ne', mul_assoc, ← mul_sub, abs_mul, abs_of_pos hrR]

/-! ### Points of the lattice -/

/-- On integer points the periodic distance is the distance `CoreLean.Blocks.dinf` of their
classes in `(ℤ / N ℤ)⁴`. -/
theorem torusDist_intCast_eq_dinf (N : ℕ) (z w : Fin 4 → ℤ) :
    torusDist N (fun μ ↦ (z μ : ℝ)) (fun μ ↦ (w μ : ℝ)) =
      dinf (fun μ ↦ (z μ : ZMod N)) (fun μ ↦ (w μ : ZMod N)) := by
  have hμ : ∀ μ, |((z μ : ℝ) - w μ) - N * round (((z μ : ℝ) - w μ) / N)| =
      cd ((z μ : ZMod N) - (w μ : ZMod N)) := fun μ ↦ by
    rw [← Int.cast_sub, abs_sub_mul_round_div_intCast, Int.cast_sub]
  refine le_antisymm (Finset.sup'_le _ _ fun μ _ ↦ ?_) ?_
  · rw [hμ]
    exact Nat.cast_le.2 (dinf_le_iff.1
      (le_refl (dinf (fun μ ↦ (z μ : ZMod N)) fun μ ↦ (w μ : ZMod N))) μ)
  · obtain ⟨μ, -, hμ'⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun μ ↦ cd ((z μ : ZMod N) - (w μ : ZMod N))
    rw [dinf, hμ', ← hμ]
    exact Finset.le_sup' (fun μ ↦ |((z μ : ℝ) - w μ) - N * round (((z μ : ℝ) - w μ) / N)|)
      (Finset.mem_univ μ)

/-- On the sites of the lattice `(ℤ / N ℤ)⁴`, represented by their coordinates in
`{0, …, N - 1}`, the periodic distance is `CoreLean.Blocks.dinf`. -/
theorem torusDist_val_eq_dinf [NeZero n] (x y : Site n) :
    torusDist n (fun μ ↦ ((x μ).val : ℝ)) (fun μ ↦ ((y μ).val : ℝ)) = dinf x y := by
  simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using
    torusDist_intCast_eq_dinf n (fun μ ↦ (x μ).val) (fun μ ↦ (y μ).val)

end WilsonLoop

end CoreLean
