module

public import CoreLean.WilsonLoop.Core.CurrentDataOscillation
public import CoreLean.WilsonLoop.Core.FirstAverageRows
public import CoreLean.WilsonLoop.Core.FirstRemainderLocal
public import CoreLean.WilsonLoop.Core.TwoLatticeCurrentSteps

/-!
# The data of the first average and of the field at a nearby bond

Supplement `S-lem:two-lattice-current`, the proof of (iii), Step 3, at the trivial gauge field.  The
average `Q₁𝐀` at a site `y` of `T^{(0)}` is a mean of values of `𝐀` at sites of `T^{(-1)}` within
`3a₀` of `Ly`, and its first differences are means of first differences of `𝐀` at such sites.  So
they differ from the data of `𝐀` at any site `b` within `3a₀` of `Ly` by at most the oscillation of
`𝐀` and of `∇𝐀` there.

## Main statements

* `IsFieldOfSize.firstQ_one_sub_le`: the two bounds, in the spacings of the grid of run A.
* `IsFieldOfSize.firstMovedField_one_sub_le`: the same for the moved field `Y(𝐀) = Q₁𝐀 + r₁(𝐀)`,
  from the bounds of the remainder `r₁(𝐀)` at `y`.

## Implementation notes

The neighbourhood `S⁺` is written `siteNbhd (S.image (up h m (k + 1) 0)) (6L)`, which is
`liftNbhd S (6L)` by definition, so that this file lies below `Core/TwoLatticeCurrent.lean`.

## References

* Supplement `S-lem:two-lattice-current`, the proof of (iii), Step 3.
* Core `eq:holder`.
-/

public section

open Finset

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Blocks LatticePaths MultiscaleAverages Transports

variable {N h m k : ℕ}

/-- **A mean of translates about `o` is as close to a value as its terms**: for weights `w ≥ 0` of
the sum one which vanish off the ball of radius `r`, if `t ‖f x - v‖ ≤ K` for `|x - o|_∞ ≤ r`, then
`t ‖Σ_s w_s f(o + s) - v‖ ≤ K` (Supplement `S-lem:two-lattice-current`(iii), Step 3). -/
theorem mul_norm_sum_smul_translate_sub_le {n r : ℕ} [NeZero n] {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {w : Site n → ℝ} (hw : ∀ s, 0 ≤ w s)
    (hsum : ∑ s, w s = 1) (hr : ∀ s, w s ≠ 0 → dinf s 0 ≤ r) {f : Site n → E} {o : Site n} {v : E}
    {t K : ℝ} (ht : 0 < t) (hf : ∀ x, dinf x o ≤ r → t * ‖f x - v‖ ≤ K) :
    t * ‖∑ s, w s • f (o + s) - v‖ ≤ K := by
  have H := norm_sum_smul_sub_le_of_sum_eq_one (𝕜 := ℝ) (f := fun s ↦ f (o + s)) (v := v)
    (K := K / t) hsum fun s _ hs ↦ by
      rw [le_div_iff₀' ht]
      exact hf _ (by simpa only [add_zero] using (dinf_add_left s 0 o).trans_le (hr s hs))
  simp only [abs_of_nonneg (hw _), hsum, one_mul, RCLike.ofReal_real_eq_id, id_eq] at H
  rwa [le_div_iff₀' ht] at H

/-- **The data of `Q₁𝐀` at `y` and of `𝐀` at a nearby bond** (Supplement
`S-lem:two-lattice-current`, the proof of (iii), Step 3): if `a_j‖𝐀‖` and `a_j²‖∇𝐀‖` are at most `ϱ`
on `S⁺` and the Hölder bound of `∇𝐀` on `S⁺` is `ϱ / a_j²`, then for `y ∈ S` and a site `b` of
`T^{(-1)}` within the distance `3a₀` of `Ly`, `a_j ‖(Q₁𝐀)_ν(y) - 𝐀_ν(b)‖ ≤ 24 (a₀/a_j) ϱ` and
`a_j² ‖(∇_κ Q₁𝐀)_ν(y) - (∇_κ 𝐀)_ν(b)‖ ≤ 48 (a₀/a_j)^β ϱ`. -/
theorem IsFieldOfSize.firstQ_one_sub_le [NeZero h] [NeZero m]
    {S : Finset (Site (nn h m (k + 1) 1))} {j : ℕ} {ϱ β : ℝ} {A : Form1 N (nn h m (k + 1) 0)}
    (hβ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hA : IsFieldOfSize (ChangeOfBase.grid h m (k + 1)) 1
      (siteNbhd (S.image (up h m (k + 1) 0)) (6 * (2 * h + 1))) (j + 1) ϱ A)
    (hhol : HolderBoundOn 1 (siteNbhd (S.image (up h m (k + 1) 0)) (6 * (2 * h + 1)))
      (siteNbhd (S.image (up h m (k + 1) 0)) (6 * (2 * h + 1))) ((2 * h + 1) ^ (j + 1))
      (fun q : Fin 4 × Fin 4 ↦ plaqCell q.1 q.2)
      (gradU ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) 1 A)
      (ϱ / (ChangeOfBase.grid h m (k + 1)).spacing (j + 1) ^ 2) β)
    {y : Site (nn h m (k + 1) 1)} (hy : y ∈ S) {b : Site (nn h m (k + 1) 0)}
    (hb : dinf b (up h m (k + 1) 0 y) ≤ 3 * (2 * h + 1)) (κ ν : Fin 4) :
    (ChangeOfBase.grid h m k).spacing j *
        ‖firstQ 1 A ν (y.cast (nn_succ_succ h m k 0)) - A ν b‖ ≤
        24 * ((ChangeOfBase.grid h m k).spacing 0 / (ChangeOfBase.grid h m k).spacing j) * ϱ ∧
      (ChangeOfBase.grid h m k).spacing j ^ 2 *
          ‖Dfw ((ChangeOfBase.grid h m k).spacing 0 : ℂ) 1 κ (firstQ 1 A ν)
              (y.cast (nn_succ_succ h m k 0)) -
            Dfw ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) 1 κ (A ν) b‖ ≤
        48 * ((ChangeOfBase.grid h m k).spacing 0 / (ChangeOfBase.grid h m k).spacing j) ^ β *
          ϱ := by
  have hosc (x) (hx : dinf x (up h m (k + 1) 0 y) ≤ 3 * (2 * h + 1)) :=
    hA.current_data_oscillation_le hβ hβ₁ hhol hy hx hb κ ν
  have hs := (ChangeOfBase.isShift_grid h m k).spacing_succ
  rw [show (ChangeOfBase.grid h m (k + 1)).spacing 1 = _ from hs 0, hs j] at hosc
  have ht := (ChangeOfBase.grid h m k).spacing_pos j
  obtain ⟨w, hw, hsum, hr, hQ⟩ := exists_firstQ_one_rows (h := h) (m := m) (k := k) (N := N) ν
  obtain ⟨w', hw', hsum', hr', hD⟩ :=
    exists_firstQ_one_differences (h := h) (m := m) (k := k) (N := N) κ ν
  constructor
  · rw [hQ]
    exact mul_norm_sum_smul_translate_sub_le hw hsum hr ht
      fun x hx ↦ (hosc x (by omega)).1
  · have ha : ((ChangeOfBase.grid h m k).spacing 0 : ℂ) =
        ((2 * h + 1 : ℕ) : ℂ) * ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) := by
      rw [ChangeOfBase.spacing_zero_grid, Complex.ofReal_mul, Complex.ofReal_natCast]
    rw [ha, hD]
    exact mul_norm_sum_smul_translate_sub_le hw' hsum' hr' (pow_pos ht 2)
      fun x hx ↦ (hosc x (by omega)).2

/-- **The data of `Y(𝐀)` at `y` and of `𝐀` at a nearby bond** (Supplement
`S-lem:two-lattice-current`, the proof of (iii), Step 3): the bounds of `firstQ_one_sub_le` for
`Y(𝐀) = Q₁𝐀 + r₁(𝐀)`, with the constant `48 + C`, if `ϱ ≤ 1` and the remainder and its first
difference at `y` are at most `C (a₀/a_j) ϱ²` in the units of `a_j`. -/
theorem IsFieldOfSize.firstMovedField_one_sub_le [NeZero h] [NeZero m]
    {S : Finset (Site (nn h m (k + 1) 1))} {j : ℕ} {ϱ β C : ℝ} {A : Form1 N (nn h m (k + 1) 0)}
    (hβ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hA : IsFieldOfSize (ChangeOfBase.grid h m (k + 1)) 1
      (siteNbhd (S.image (up h m (k + 1) 0)) (6 * (2 * h + 1))) (j + 1) ϱ A)
    (hhol : HolderBoundOn 1 (siteNbhd (S.image (up h m (k + 1) 0)) (6 * (2 * h + 1)))
      (siteNbhd (S.image (up h m (k + 1) 0)) (6 * (2 * h + 1))) ((2 * h + 1) ^ (j + 1))
      (fun q : Fin 4 × Fin 4 ↦ plaqCell q.1 q.2)
      (gradU ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) 1 A)
      (ϱ / (ChangeOfBase.grid h m (k + 1)).spacing (j + 1) ^ 2) β)
    {y : Site (nn h m (k + 1) 1)} (hy : y ∈ S) {b : Site (nn h m (k + 1) 0)}
    (hb : dinf b (up h m (k + 1) 0 y) ≤ 3 * (2 * h + 1)) (hϱ₁ : ϱ ≤ 1) (hC : 0 ≤ C) {κ ν : Fin 4}
    (hr : (ChangeOfBase.grid h m k).spacing j *
        ‖firstRemainder 1 ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) A κ
          (y.cast (nn_succ_succ h m k 0))‖ ≤
      C * ((ChangeOfBase.grid h m k).spacing 0 / (ChangeOfBase.grid h m k).spacing j) * ϱ ^ 2)
    (hdr : (ChangeOfBase.grid h m k).spacing j ^ 2 *
        ‖Dfw ((ChangeOfBase.grid h m k).spacing 0 : ℂ) 1 κ
          (firstRemainder 1 ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) A ν)
          (y.cast (nn_succ_succ h m k 0))‖ ≤
      C * ((ChangeOfBase.grid h m k).spacing 0 / (ChangeOfBase.grid h m k).spacing j) * ϱ ^ 2) :
    (ChangeOfBase.grid h m k).spacing j *
        ‖firstMovedField 1 ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) A κ
          (y.cast (nn_succ_succ h m k 0)) - A κ b‖ ≤
        (48 + C) * ((ChangeOfBase.grid h m k).spacing 0 / (ChangeOfBase.grid h m k).spacing j) *
          ϱ ∧
      (ChangeOfBase.grid h m k).spacing j ^ 2 *
          ‖Dfw ((ChangeOfBase.grid h m k).spacing 0 : ℂ) 1 κ
              (firstMovedField 1 ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) A ν)
              (y.cast (nn_succ_succ h m k 0)) -
            Dfw ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) 1 κ (A ν) b‖ ≤
        (48 + C) * ((ChangeOfBase.grid h m k).spacing 0 / (ChangeOfBase.grid h m k).spacing j) ^ β *
          ϱ := by
  have hX : siteBox (up h m (k + 1) 0 y) 1 ⊆
      siteNbhd (S.image (up h m (k + 1) 0)) (6 * (2 * h + 1)) := fun z hz ↦
    mem_siteNbhd.2 ⟨_, mem_image_of_mem _ hy, (mem_siteBox.1 hz).trans (by omega)⟩
  have hϱ₀ := hA.nonneg_of_siteBox_subset hX
  have hϱ₂ : ϱ ^ 2 ≤ ϱ := by nlinarith
  have hQ := (hA.firstQ_one_sub_le hβ hβ₁ hhol hy hb κ κ).1
  have hdQ := (hA.firstQ_one_sub_le hβ hβ₁ hhol hy hb κ ν).2
  have hq₀ := (ChangeOfBase.grid h m k).spacing_zero_div_nonneg j
  have hqβ := Real.rpow_le_rpow_of_exponent_ge' hq₀
    ((ChangeOfBase.grid h m k).spacing_zero_div_le_one j) hβ hβ₁
  rw [Real.rpow_one] at hqβ
  have ht := (ChangeOfBase.grid h m k).spacing_pos j
  rw [firstMovedField_eq 1 _ A (Complex.ofReal_ne_zero.2
    ((ChangeOfBase.grid h m (k + 1)).spacing_pos 0).ne')]
  constructor
  · rw [Pi.add_apply, Pi.add_apply, add_sub_right_comm]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) ht.le).trans ?_
    rw [mul_add]
    refine (add_le_add hQ (hr.trans (mul_le_mul_of_nonneg_left hϱ₂ (by positivity)))).trans ?_
    nlinarith [mul_nonneg hq₀ hϱ₀]
  · rw [Pi.add_apply, show Dfw ((ChangeOfBase.grid h m k).spacing 0 : ℂ) 1 κ
      (firstQ 1 A ν + firstRemainder 1 ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) A ν) = _
      from map_add (DfwLinearMap ((ChangeOfBase.grid h m k).spacing 0 : ℂ) 1 κ) _ _,
      Pi.add_apply, add_sub_right_comm]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg _)).trans ?_
    rw [mul_add, add_mul, add_mul]
    exact add_le_add hdQ (hdr.trans (by gcongr))

end CoreLean.WilsonLoop
