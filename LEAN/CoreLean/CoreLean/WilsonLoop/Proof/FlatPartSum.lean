module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecificLimits.IntGeometricTail
public import CoreLean.WilsonLoop.Proof.StepFactor

/-!
# The flat part of a closed path

* `norm_tsum_sub_sum_Ico_le` bounds the two tails omitted at a corner.
* `StepReferenceGases.norm_sum_density_sub_line_le` treats a closed straight line.
* `StepReferenceGases.norm_sum_density_sub_flat_le` sums the comparison errors over
  a cycle of segments. Its corollaries give the contribution of an 𝐑-step and the
  logarithm of the ordinary step factor.

Subtract the periodic line density before splitting each segment. The first half
goes to the preceding corner and the second half, read backwards, to the next.
The estimates start with the allocated densities of [WL] `eq:allocation`.
The local comparisons of `eq:density-comparison` are assumed here.

## References

[WL] `lem:coefficients`, `thm:flat-part`, `eq:corner-tail-sum`, `def:step-factor`,
`prop:r-flat-part`.
-/

public section

open Finset

namespace CoreLean.WilsonLoop

@[deprecated (since := "2027-01-01")]
private alias sum_Ico_eq_sum_rays := Finset.sum_Ico_int_eq_sum_rays

/-- [WL] `eq:corner-tail-sum` with a common lower bound `s` on the distances
`q` and `p + 1` of the first omitted indices from the corner. -/
theorem norm_tsum_sub_sum_Ico_le {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℤ → E} {B y : ℝ} (hy₀ : 0 ≤ y) (hy : y < 1)
    (hf : ∀ b, ‖f b‖ ≤ B * y ^ b.natAbs) {p q s : ℕ} (hp : s ≤ p + 1) (hq : s ≤ q) :
    ‖∑' b, f b - ∑ b ∈ Ico (-(p : ℤ)) q, f b‖ ≤ 2 * B * y ^ s / (1 - y) := by
  have hB : 0 ≤ B := by simpa using (norm_nonneg _).trans (hf 0)
  refine (norm_tsum_sub_sum_Ico_le_of_geometric hy₀ hy hf p q).trans ?_
  refine div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr hy.le)
  rw [mul_comm 2 B, mul_assoc, two_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (pow_le_pow_of_le_one hy₀ hy.le hq) (pow_le_pow_of_le_one hy₀ hy.le hp)) hB

/-- Sum the pointwise errors in [WL] `eq:density-comparison` along a finite interval. -/
private theorem norm_sum_range_sub_sum_le {E : Type*} [SeminormedAddCommGroup E]
    {f g : ℕ → E} {n : ℕ} {δ : ℝ} (h : ∀ b < n, ‖f b - g b‖ ≤ δ) :
    ‖∑ b ∈ range n, f b - ∑ b ∈ range n, g b‖ ≤ n * δ := by
  rw [← sum_sub_distrib]
  simpa using norm_sum_le_of_le (range n) (fun b hb ↦ h b (mem_range.mp hb))

/-- [WL] `eq:corner-tail-sum` with errors on each of the two rays of the window. -/
private theorem norm_sum_rays_sub_tsum_le {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℤ → E} {g h : ℕ → E} {B y δ : ℝ} (hy₀ : 0 ≤ y) (hy : y < 1)
    (hf : ∀ b, ‖f b‖ ≤ B * y ^ b.natAbs) {p q s : ℕ} (hp : s ≤ p + 1) (hq : s ≤ q)
    (hg : ∀ b < q, ‖g b - f b‖ ≤ δ) (hh : ∀ b < p, ‖h b - f (-(b + 1))‖ ≤ δ) :
    ‖(∑ b ∈ range q, g b) + (∑ b ∈ range p, h b) - ∑' b, f b‖ ≤
      q * δ + p * δ + 2 * B * y ^ s / (1 - y) := by
  have ht := norm_tsum_sub_sum_Ico_le hy₀ hy hf hp hq
  rw [norm_sub_rev, sum_Ico_int_eq_sum_rays] at ht
  rw [← sub_add_sub_cancel _ ((∑ b ∈ range q, f b) + ∑ b ∈ range p, f (-(b + 1)))]
  refine (norm_add_le _ _).trans (add_le_add ?_ ht)
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_sum_range_sub_sum_le hg) (norm_sum_range_sub_sum_le hh))

/-- The allocation in [WL] `thm:flat-part` by outgoing and incoming half-segments.
The corner indexed by `i` joins segment `i` to segment `i + 1`. -/
private theorem sum_segments_eq_sum_rays {E : Type*} [AddCommMonoid E] {m : ℕ} [NeZero m]
    (ℓ : ZMod m → ℕ) (r : ZMod m → ℕ → E) :
    ∑ i, ∑ b ∈ range (ℓ i), r i b =
      ∑ i, ((∑ b ∈ range ((ℓ (i + 1) + 1) / 2), r (i + 1) b) +
        ∑ b ∈ range (ℓ i / 2), r i (ℓ i - 1 - b)) := by
  have hshift := Equiv.sum_comp (Equiv.addRight (1 : ZMod m))
    (fun i ↦ ∑ b ∈ range ((ℓ i + 1) / 2), r i b)
  simp only [Equiv.coe_addRight] at hshift
  rw [sum_add_distrib, hshift, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_range_add_sum_Ico _ (show (ℓ i + 1) / 2 ≤ ℓ i by omega)]
  congr 1
  symm
  refine sum_bij' (fun b _ ↦ ℓ i - 1 - b) (fun b _ ↦ ℓ i - 1 - b)
    ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  all_goals simp only [mem_range, mem_Ico]; intros; omega

namespace StepReferenceGases

universe u v w

variable {V : Type*} {K : Type v} {K' : Type w} (S : StepReferenceGases.{u} V K K')

/-- The segment sum in [WL] `thm:flat-part`, assuming divisibility (`lem:period-points`)
and periodicity (`lem:coefficients`). For period zero, divisibility forces length zero. -/
theorem sum_line_density_eq_of_dvd (v : V) {ℓ : ℕ} (hdvd : S.period ∣ ℓ)
    (hper : Function.Periodic (S.line v).limitGas.density (S.period : ℤ)) :
    ∑ b ∈ range ℓ, (S.line v).limitGas.density b =
      (ℓ / S.period : ℂ) * S.lineCoefficient v := by
  by_cases hp₀ : S.period = 0
  · rw [hp₀, zero_dvd_iff] at hdvd
    simp [hdvd]
  obtain ⟨n, rfl⟩ := hdvd
  rw [Nat.mul_comm, Nat.cast_mul, mul_div_cancel_right₀ _ (by exact_mod_cast hp₀)]
  exact (hper.sum_range_mul n).trans (nsmul_eq_mul _ _)

/-- A closed straight line in [WL] `thm:flat-part`. Assume periodicity and divisibility
as in `lem:coefficients` and `lem:period-points`, and the straight-line comparison
of `eq:density-comparison` with error `δ`. There is no corner error. -/
theorem norm_sum_density_sub_line_le_of_dvd (v : V) (α : ℕ → ℂ) {ℓ : ℕ}
    (hdvd : S.period ∣ ℓ)
    (hper : Function.Periodic (S.line v).limitGas.density (S.period : ℤ))
    {δ : ℝ} (hα : ∀ b < ℓ, ‖α b - (S.line v).limitGas.density b‖ ≤ δ) :
    ‖∑ b ∈ range ℓ, α b - (ℓ / S.period : ℂ) * S.lineCoefficient v‖ ≤ ℓ * δ := by
  rw [← S.sum_line_density_eq_of_dvd v hdvd hper]
  exact norm_sum_range_sub_sum_le hα

-- Retain the named hypothesis `hp₀` for callers of the positive-period estimates.
/-- The segment sum of [WL] `thm:flat-part` for a nonzero period. -/
theorem sum_line_density_eq (v : V) {ℓ : ℕ} (hp₀ : S.period ≠ 0) (hdvd : S.period ∣ ℓ)
    (hper : Function.Periodic (S.line v).limitGas.density (S.period : ℤ)) :
    ∑ b ∈ range ℓ, (S.line v).limitGas.density b =
      (ℓ / S.period : ℂ) * S.lineCoefficient v :=
  have _ := hp₀
  S.sum_line_density_eq_of_dvd v hdvd hper

/-- The straight-line estimate of [WL] `thm:flat-part` for a nonzero period. -/
theorem norm_sum_density_sub_line_le (v : V) (α : ℕ → ℂ) {ℓ : ℕ}
    (hp₀ : S.period ≠ 0) (hdvd : S.period ∣ ℓ)
    (hper : Function.Periodic (S.line v).limitGas.density (S.period : ℤ))
    {δ : ℝ} (hα : ∀ b < ℓ, ‖α b - (S.line v).limitGas.density b‖ ≤ δ) :
    ‖∑ b ∈ range ℓ, α b - (ℓ / S.period : ℂ) * S.lineCoefficient v‖ ≤ ℓ * δ :=
  have _ := hp₀
  S.norm_sum_density_sub_line_le_of_dvd v α hdvd hper hα

variable [Fintype V] [DecidableEq V]
  {m : ℕ} [NeZero m] (ℓ : ZMod m → ℕ) (o : ZMod m → V) (α : ZMod m → ℕ → ℂ)
  (hp₀ : S.period ≠ 0) (hdvd : ∀ i, S.period ∣ ℓ i)
  (hper : ∀ i, Function.Periodic (S.line (o i)).limitGas.density (S.period : ℤ))
  {B y δ : ℝ} (hy₀ : 0 ≤ y) (hy : y < 1)
  (hexc : ∀ i b, ‖S.cornerExcess (o i) (o (i + 1)) b‖ ≤ B * y ^ b.natAbs)
  (hout : ∀ i b, b < (ℓ (i + 1) + 1) / 2 →
    ‖α (i + 1) b - (S.bent (o i) (o (i + 1))).limitGas.density b‖ ≤ δ)
  (hin : ∀ i b, (ℓ i + 1) / 2 ≤ b → b < ℓ i →
    ‖α i b - (S.bent (o i) (o (i + 1))).limitGas.density (b - ℓ i)‖ ≤ δ)
  {s : ℕ} (hs : ∀ i, s ≤ ℓ i)

include hdvd hper hy₀ hy hexc hout hin hs

omit [Fintype V] [DecidableEq V] in
/-- The segment and corner sums of [WL] `eq:flat-part` for a cycle of segments of length
at least `s`. Assume divisibility by the period (`lem:period-points`), periodicity
and excess decay (`lem:coefficients`), and the two half-segment comparisons
(`eq:density-comparison`). The error is per traversal plus two tails per corner. -/
theorem norm_sum_density_sub_flat_le_of_dvd :
    ‖∑ i, ∑ b ∈ range (ℓ i), α i b -
        (∑ i, (ℓ i / S.period : ℂ) * S.lineCoefficient (o i) +
          ∑ i, S.cornerCoefficient (o i) (o (i + 1)))‖ ≤
      (∑ i, ℓ i : ℕ) * δ + m * (2 * B * y ^ ((s + 1) / 2) / (1 - y)) := by
  let r (i : ZMod m) (b : ℕ) := α i b - (S.line (o i)).limitGas.density b
  have hline (i : ZMod m) := S.sum_line_density_eq_of_dvd (o i) (hdvd i) (hper i)
  have hcost := sum_segments_eq_sum_rays ℓ (fun _ _ ↦ δ)
  simp only [sum_const, card_range, nsmul_eq_mul, ← sum_mul, ← Nat.cast_sum] at hcost
  have htail (c : ℝ) : (m : ℝ) * c = ∑ _ : ZMod m, c := by simp [ZMod.card]
  have hr (i : ZMod m) :
      (∑ b ∈ range (ℓ i), α i b) - (ℓ i / S.period : ℂ) * S.lineCoefficient (o i) =
        ∑ b ∈ range (ℓ i), r i b := by rw [← hline, ← sum_sub_distrib]
  rw [← sub_sub, ← sum_sub_distrib]
  simp_rw [hr]
  rw [sum_segments_eq_sum_rays ℓ r, ← sum_sub_distrib, hcost, htail, ← sum_add_distrib]
  refine norm_sum_le_of_le _ fun i _ ↦ ?_
  rw [cornerCoefficient_eq_tsum]
  refine norm_sum_rays_sub_tsum_le hy₀ hy (hexc i) (by have := hs i; omega)
    (by have := hs (i + 1); omega) ?_ ?_
  · intro b hb
    simpa only [r, cornerExcess, ClusterGas.cornerExcess,
      ite_eq_right (Int.natCast_nonneg b).not_gt, sub_sub_sub_cancel_right] using hout i b hb
  · intro b hb
    have hperiod : Function.Periodic (S.line (o i)).limitGas.density (ℓ i : ℤ) := by
      obtain ⟨n, hn⟩ := hdvd i
      rw [hn, Nat.mul_comm, Nat.cast_mul]
      exact (hper i).nat_mul n
    have he : -((b : ℤ) + 1) = ((ℓ i - 1 - b : ℕ) : ℤ) - ℓ i := by omega
    rw [cornerExcess, ClusterGas.cornerExcess, ite_eq_left (by omega), he, hperiod.sub_eq]
    dsimp only [r]
    rw [sub_sub_sub_cancel_right]
    exact hin i _ (by omega) (by omega)

/-- The single-loop contribution of the 𝐑-gases in [WL] `prop:r-flat-part`, with the
same assumptions as `norm_sum_density_sub_flat_le_of_dvd`. Count traversals by orientation
and use the mean per traversal of `def:r-coefficients`. -/
theorem norm_sum_density_sub_mean_flat_le_of_dvd :
    ‖∑ i, ∑ b ∈ range (ℓ i), α i b -
        (∑ v, (∑ i with o i = v, (ℓ i : ℂ)) * S.meanLineCoefficient v +
          ∑ i, S.cornerCoefficient (o i) (o (i + 1)))‖ ≤
      (∑ i, ℓ i : ℕ) * δ + m * (2 * B * y ^ ((s + 1) / 2) / (1 - y)) := by
  have hline :
      (∑ v, (∑ i with o i = v, (ℓ i : ℂ)) * S.meanLineCoefficient v) =
        ∑ i, (ℓ i / S.period : ℂ) * S.lineCoefficient (o i) := by
    rw [← sum_fiberwise univ o (fun i ↦ (ℓ i / S.period : ℂ) * S.lineCoefficient (o i))]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [sum_mul]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [(mem_filter.mp hi).2, ← S.lineCoefficient_div_period, div_mul_eq_mul_div,
      mul_div_assoc]
  rw [hline]
  exact S.norm_sum_density_sub_flat_le_of_dvd ℓ o α hdvd hper hy₀ hy hexc hout hin hs

/-- The ordinary contribution in [WL] `def:step-factor`, with the same assumptions
as `norm_sum_density_sub_flat_le_of_dvd`. The corner list has one entry per segment,
preserving multiplicities even when the ordered pair of orientations repeats. -/
theorem norm_sum_density_sub_logStepFactor_le_of_dvd :
    ‖∑ i, ∑ b ∈ range (ℓ i), α i b -
        (StepCoefficients.ofGases S (none : Option (StepReferenceGases.{u} V K K'))).logStepFactor
          (fun v ↦ ∑ i with o i = v, (ℓ i : ℂ))
          (univ.toList.map fun i ↦ (o i, o (i + 1)))‖ ≤
      (∑ i, ℓ i : ℕ) * δ + m * (2 * B * y ^ ((s + 1) / 2) / (1 - y)) := by
  simp only [StepCoefficients.logStepFactor_eq, StepCoefficients.stepMass_ofGases_none,
    StepCoefficients.stepCorner_ofGases_none, List.map_map, Function.comp_def, sum_map_toList]
  exact S.norm_sum_density_sub_mean_flat_le_of_dvd ℓ o α hdvd hper hy₀ hy hexc hout hin hs

-- The original estimates take the orientation instances after the comparison hypotheses.
omit [Fintype V] [DecidableEq V]
include hp₀

/-- The segment and corner estimate of [WL] `eq:flat-part` for a nonzero period. -/
theorem norm_sum_density_sub_flat_le :
    ‖∑ i, ∑ b ∈ range (ℓ i), α i b -
        (∑ i, (ℓ i / S.period : ℂ) * S.lineCoefficient (o i) +
          ∑ i, S.cornerCoefficient (o i) (o (i + 1)))‖ ≤
      (∑ i, ℓ i : ℕ) * δ + m * (2 * B * y ^ ((s + 1) / 2) / (1 - y)) :=
  have _ := hp₀
  S.norm_sum_density_sub_flat_le_of_dvd ℓ o α hdvd hper hy₀ hy hexc hout hin hs

variable [Fintype V] [DecidableEq V]

/-- The single-loop estimate of [WL] `prop:r-flat-part` for a nonzero period. -/
theorem norm_sum_density_sub_mean_flat_le :
    ‖∑ i, ∑ b ∈ range (ℓ i), α i b -
        (∑ v, (∑ i with o i = v, (ℓ i : ℂ)) * S.meanLineCoefficient v +
          ∑ i, S.cornerCoefficient (o i) (o (i + 1)))‖ ≤
      (∑ i, ℓ i : ℕ) * δ + m * (2 * B * y ^ ((s + 1) / 2) / (1 - y)) :=
  have _ := hp₀
  S.norm_sum_density_sub_mean_flat_le_of_dvd ℓ o α hdvd hper hy₀ hy hexc hout hin hs

/-- The ordinary step factor estimate of [WL] `thm:flat-part` for a nonzero period. -/
theorem norm_sum_density_sub_logStepFactor_le :
    ‖∑ i, ∑ b ∈ range (ℓ i), α i b -
        (StepCoefficients.ofGases S (none : Option (StepReferenceGases.{u} V K K'))).logStepFactor
          (fun v ↦ ∑ i with o i = v, (ℓ i : ℂ))
          (univ.toList.map fun i ↦ (o i, o (i + 1)))‖ ≤
      (∑ i, ℓ i : ℕ) * δ + m * (2 * B * y ^ ((s + 1) / 2) / (1 - y)) :=
  have _ := hp₀
  S.norm_sum_density_sub_logStepFactor_le_of_dvd ℓ o α hdvd hper hy₀ hy hexc hout hin hs

end StepReferenceGases

end CoreLean.WilsonLoop
