module

public import CoreLean.WilsonLoop.Proof.ElementaryLoops
public import CoreLean.WilsonLoop.Proof.FlatPartSum
public import CoreLean.WilsonLoop.Proof.LoopSegmentCycle

/-!
# The flat part of a loop

The flat-part bound for a cycle of segments (`StepReferenceGases.norm_sum_density_sub_flat_le`),
read on a `Loop`: the main term is the logarithm of the step factor with the counts and the
corners of the loop.

## Main statements

* `Loop.numTraversals_eq_sum_segmentLength`: `N^{(j)}_v(C)` by the segments of the loop.
* `StepReferenceGases.norm_sum_loop_density_sub_logStepFactor_le`: the flat part of a loop, with or
  without corners.
* `StepReferenceGases.norm_sum_loop_density_sub_logStepFactor_numTraversals_le`: the same for a loop
  at level `q`, read at the step `j` of the run at the cutoff `K`.
* `StepReferenceGases.norm_sum_loop_density_sub_logStepFactor_numTraversals_le_of_period_dvd`: the
  same when the period divides the refinement `L^{K-q-j}` of the loops (`lem:period-points`).

## Implementation notes

The density of a loop is a function of the indices `0, …, P - 1` of its traversals. The place `b`
of the segment from the corner `i` to the corner `j` of the lift is the traversal `i + b` modulo
`P`. The local comparisons of `eq:density-comparison` and the divisibility of the segments by the
period (`lem:period-points`, whose arithmetic is in `PeriodPoints.lean`) are assumed.

## References

[WL] `thm:flat-part`, `eq:allocation`, `eq:density-comparison`, `def:step-factor`,
`prop:normalisation-structure`, `eq:lengths-at-step`.
-/

public section

open Finset

namespace CoreLean.WilsonLoop

variable {n : ℕ}

/-- **The number of traversals at a step, by the segments of the loop** ([WL] `thm:flat-part`, the
segment sums): `N^{(j)}_v(C) = L^{K-q-j} Σ_{σ of orientation v} ℓ_σ` for `j ≤ K - q`. -/
theorem Loop.numTraversals_eq_sum_segmentLength {L K q j : ℕ} (hL : L ≠ 0) (h : j ≤ K - q)
    (C : Loop n) [NeZero C.corners.length] (v : Fin 4 × Bool) :
    C.numTraversals L K q j v =
      (L : ℂ) ^ (K - q - j) * ∑ i with C.segmentOrient i = v, (C.segmentLength i : ℂ) := by
  rw [Loop.numTraversals_eq_natCast hL h, C.count_orients_eq_sum_segmentLength]
  push_cast
  rfl

namespace StepReferenceGases

universe u v w

variable {I : Type v} {I' : Type w} (S : StepReferenceGases.{u} (Fin 4 × Bool) I I')

/-- **The flat part of a loop** ([WL] `thm:flat-part`). The density `α` of a loop, summed over its
traversals, is the logarithm of the ordinary step factor with the counts and the corners of the
loop, up to an error `δ` per traversal and two tails per corner.

Assumed here: the divisibility of the segments by the period (expected from `lem:period-points`),
the periodicity of the line densities and the decay of the corner excess (`lem:coefficients`), and
the comparison `eq:density-comparison` of `α` with the bent path of the preceding corner on the
first half of every segment (`hout`), with that of the following corner on the second half
(`hin`), and with the straight line on a loop without corner (`hline`). -/
theorem norm_sum_loop_density_sub_logStepFactor_le (C : Loop n) (α : ℕ → ℂ)
    (hdvd : ∀ l ∈ C.segmentLengths, S.period ∣ l)
    (hper : ∀ v ∈ C.orients, Function.Periodic (S.line v).limitGas.density (S.period : ℤ))
    {B y δ : ℝ} (hy₀ : 0 ≤ y) (hy : y < 1)
    (hexc : ∀ p ∈ C.corners, ∀ b, ‖S.cornerExcess p.1 p.2 b‖ ≤ B * y ^ b.natAbs)
    (hout : ∀ i j, C.IsSegment i j → ∀ b < (j - i + 1) / 2,
      ‖α ((i + b) % C.perimeter) -
        (S.bent (C.orientAt (i - 1)) (C.orientAt i)).limitGas.density b‖ ≤ δ)
    (hin : ∀ i j, C.IsSegment i j → ∀ b, (j - i + 1) / 2 ≤ b → b < j - i →
      ‖α ((i + b) % C.perimeter) -
        (S.bent (C.orientAt i) (C.orientAt j)).limitGas.density (b - (j - i : ℕ))‖ ≤ δ)
    (hline : (¬ ∃ i, C.IsCornerAt i) → ∀ b < C.perimeter,
      ‖α b - (S.line (C.orientAt 0)).limitGas.density b‖ ≤ δ) :
    ‖∑ b ∈ range C.perimeter, α b -
        (StepCoefficients.ofGases S (none : Option
          (StepReferenceGases.{u} (Fin 4 × Bool) I I'))).logStepFactor
            (fun v ↦ (C.orients.count v : ℂ)) C.corners‖ ≤
      C.perimeter * δ +
        C.corners.length * (2 * B * y ^ ((C.shortestSegment + 1) / 2) / (1 - y)) := by
  have hmem (i : ℕ) : C.orientAt i ∈ C.orients := by
    rw [← C.orientAt_mod_perimeter, C.orients_eq_map_range]
    exact List.mem_map_of_mem (List.mem_range.2 (Nat.mod_lt _ C.perimeter_pos))
  by_cases hc : C.corners = []
  · have hno := C.corners_eq_nil_iff.1 hc
    have h := S.norm_sum_density_sub_line_le (C.orientAt 0) α
      (hdvd _ (Or.inr ⟨hno, rfl⟩)) (hper _ (hmem 0)) (hline hno)
    simpa [StepCoefficients.logStepFactor_eq, StepCoefficients.stepMass_ofGases_none, hc,
      C.count_orients_of_corners_eq_nil hc, ← S.lineCoefficient_div_period, div_mul_eq_mul_div,
      mul_div_assoc] using h
  · have : NeZero C.corners.length := ⟨fun h ↦ hc (List.length_eq_zero_iff.1 h)⟩
    have hperm := C.corners_perm_segmentOrient
    have h := S.norm_sum_density_sub_logStepFactor_le C.segmentLength C.segmentOrient
      (fun i b ↦ α ((C.segmentStart i + b) % C.perimeter))
      (fun i ↦ hdvd _ (C.segmentLength_mem i)) (fun i ↦ hper _ (hmem _)) hy₀ hy
      (fun i ↦ hexc (_, _) (hperm.mem_iff.2
        (List.mem_map_of_mem (f := fun i ↦ (C.segmentOrient i, C.segmentOrient (i + 1)))
          (mem_toList.2 (mem_univ i)))))
      (fun i b hb ↦ by
        have := hout _ _ (C.isSegment_segmentStart (i + 1)) b (by rwa [Nat.add_sub_cancel_left])
        rwa [C.orientAt_segmentStart_add_one_sub_one] at this)
      (fun i b hb hb' ↦ by
        have := hin _ _ (C.isSegment_segmentStart i) b (by rwa [Nat.add_sub_cancel_left])
          (by rwa [Nat.add_sub_cancel_left])
        rwa [C.orientAt_segmentStart_add_segmentLength, Nat.add_sub_cancel_left] at this)
      C.shortestSegment_le_segmentLength
    rw [← C.sum_range_perimeter_eq_sum_segments, C.sum_segmentLength] at h
    simp only [StepCoefficients.logStepFactor_eq, C.count_orients_eq_sum_segmentLength,
      Nat.cast_sum, (hperm.map _).sum_eq] at h ⊢
    exact h

/-- **The flat part of a loop at a step** ([WL] `thm:flat-part`, `def:step-factor`). A loop `C` at
level `q`, read at the step `j ≤ K - q` of the run at the cutoff `K`, has `L^{K-q-j} P(C)`
traversals, its segments have `L^{K-q-j} ℓ` traversals, and the place `b` of the segment from the
corner `i` is the traversal `L^{K-q-j} i + b`. The sum of its density `α` is the logarithm of the
ordinary step factor with the counts `N^{(j)}_v(C)` and the corners of `C`, up to an error `δ` per
traversal and two tails per corner. The assumptions are those of
`norm_sum_loop_density_sub_logStepFactor_le`, at this step. -/
theorem norm_sum_loop_density_sub_logStepFactor_numTraversals_le [NeZero n] {L K q j : ℕ}
    (hL : 0 < L) (hj : j ≤ K - q) (C : Loop n) (α : ℕ → ℂ)
    (hdvd : ∀ l ∈ C.segmentLengths, S.period ∣ L ^ (K - q - j) * l)
    (hper : ∀ v ∈ C.orients, Function.Periodic (S.line v).limitGas.density (S.period : ℤ))
    {B y δ : ℝ} (hy₀ : 0 ≤ y) (hy : y < 1)
    (hexc : ∀ p ∈ C.corners, ∀ b, ‖S.cornerExcess p.1 p.2 b‖ ≤ B * y ^ b.natAbs)
    (hout : ∀ i i', C.IsSegment i i' → ∀ b < (L ^ (K - q - j) * (i' - i) + 1) / 2,
      ‖α ((L ^ (K - q - j) * i + b) % (L ^ (K - q - j) * C.perimeter)) -
        (S.bent (C.orientAt (i - 1)) (C.orientAt i)).limitGas.density b‖ ≤ δ)
    (hin : ∀ i i', C.IsSegment i i' → ∀ b, (L ^ (K - q - j) * (i' - i) + 1) / 2 ≤ b →
      b < L ^ (K - q - j) * (i' - i) →
      ‖α ((L ^ (K - q - j) * i + b) % (L ^ (K - q - j) * C.perimeter)) -
        (S.bent (C.orientAt i) (C.orientAt i')).limitGas.density
          (b - (L ^ (K - q - j) * (i' - i) : ℕ))‖ ≤ δ)
    (hline : (¬ ∃ i, C.IsCornerAt i) → ∀ b < L ^ (K - q - j) * C.perimeter,
      ‖α b - (S.line (C.orientAt 0)).limitGas.density b‖ ≤ δ) :
    ‖∑ b ∈ range (L ^ (K - q - j) * C.perimeter), α b -
        (StepCoefficients.ofGases S (none : Option
          (StepReferenceGases.{u} (Fin 4 × Bool) I I'))).logStepFactor
            (C.numTraversals L K q j) C.corners‖ ≤
      (L ^ (K - q - j) * C.perimeter : ℕ) * δ +
        C.corners.length *
          (2 * B * y ^ ((L ^ (K - q - j) * C.shortestSegment + 1) / 2) / (1 - y)) := by
  have hr : 0 < L ^ (K - q - j) := Nat.pow_pos hL
  have hcount := funext (Loop.numTraversals_eq_natCast hL.ne' hj C)
  generalize L ^ (K - q - j) = r at *
  have horient (i : ℕ) : (C.refine r hr).orientAt (r * i) = C.orientAt i := by
    rw [C.orientAt_refine, Nat.mul_div_cancel_left i hr]
  have horient' {i : ℕ} (hi : 1 ≤ i) :
      (C.refine r hr).orientAt (r * i - 1) = C.orientAt (i - 1) := by
    rw [C.orientAt_refine]
    congr 1
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
    have h : (r - 1) / r = 0 := Nat.div_eq_of_lt (by omega)
    rw [Nat.mul_add_one, Nat.add_sub_assoc hr, Nat.mul_add_div hr, h, Nat.add_zero,
      Nat.add_sub_cancel]
  have h := S.norm_sum_loop_density_sub_logStepFactor_le (C.refine r hr) α
    (B := B) (y := y) (δ := δ) ?_ ?_ hy₀ hy ?_ ?_ ?_ ?_
  · simp only [C.count_orients_refine] at h
    rwa [C.perimeter_refine, C.corners_refine, C.shortestSegment_refine, ← hcount] at h
  · rw [C.segmentLengths_refine]
    rintro _ ⟨l, hl, rfl⟩
    exact hdvd l hl
  · intro v hv
    refine hper v (List.count_pos_iff.1 ?_)
    have := List.count_pos_iff.2 hv
    rw [C.count_orients_refine] at this
    exact Nat.pos_of_mul_pos_left this
  · rwa [C.corners_refine]
  · intro I J hs b hb
    obtain ⟨i, i', rfl, rfl, hs'⟩ := (C.isSegment_refine_iff r hr).1 hs
    rw [← Nat.mul_sub] at hb
    rw [C.perimeter_refine, horient, horient' hs'.one_le]
    exact hout i i' hs' b hb
  · intro I J hs b hb hb'
    obtain ⟨i, i', rfl, rfl, hs'⟩ := (C.isSegment_refine_iff r hr).1 hs
    rw [← Nat.mul_sub] at hb hb' ⊢
    rw [C.perimeter_refine, horient, horient]
    exact hin i i' hs' b hb hb'
  · intro hno b hb
    rw [C.perimeter_refine] at hb
    have := horient 0
    rw [Nat.mul_zero] at this
    rw [this]
    exact hline (fun h ↦ hno ((C.exists_isCornerAt_refine_iff r hr).2 h)) b hb

/-- **The flat part of a loop at a step, with the period dividing the refinement** ([WL]
`thm:flat-part`, `lem:period-points`): `norm_sum_loop_density_sub_logStepFactor_numTraversals_le`
with the divisibility of the segments `L^{K-q-j} ℓ` by the period replaced by the divisibility of
the refinement `L^{K-q-j}` of the loops at level `q`, the form in which `lem:period-points` gives
it (`StoppingData.pow_dvd_pow_sub_of_le_sq_mul_cubeSize`, for a period which is a power of `L` at
most `L² M R^{[K-j]}`). Assumed here: that divisibility, and the other hypotheses of
`norm_sum_loop_density_sub_logStepFactor_numTraversals_le`. -/
theorem norm_sum_loop_density_sub_logStepFactor_numTraversals_le_of_period_dvd [NeZero n]
    {L K q j : ℕ} (hL : 0 < L) (hj : j ≤ K - q) (C : Loop n) (α : ℕ → ℂ)
    (hperiod : S.period ∣ L ^ (K - q - j))
    (hper : ∀ v ∈ C.orients, Function.Periodic (S.line v).limitGas.density (S.period : ℤ))
    {B y δ : ℝ} (hy₀ : 0 ≤ y) (hy : y < 1)
    (hexc : ∀ p ∈ C.corners, ∀ b, ‖S.cornerExcess p.1 p.2 b‖ ≤ B * y ^ b.natAbs)
    (hout : ∀ i i', C.IsSegment i i' → ∀ b < (L ^ (K - q - j) * (i' - i) + 1) / 2,
      ‖α ((L ^ (K - q - j) * i + b) % (L ^ (K - q - j) * C.perimeter)) -
        (S.bent (C.orientAt (i - 1)) (C.orientAt i)).limitGas.density b‖ ≤ δ)
    (hin : ∀ i i', C.IsSegment i i' → ∀ b, (L ^ (K - q - j) * (i' - i) + 1) / 2 ≤ b →
      b < L ^ (K - q - j) * (i' - i) →
      ‖α ((L ^ (K - q - j) * i + b) % (L ^ (K - q - j) * C.perimeter)) -
        (S.bent (C.orientAt i) (C.orientAt i')).limitGas.density
          (b - (L ^ (K - q - j) * (i' - i) : ℕ))‖ ≤ δ)
    (hline : (¬ ∃ i, C.IsCornerAt i) → ∀ b < L ^ (K - q - j) * C.perimeter,
      ‖α b - (S.line (C.orientAt 0)).limitGas.density b‖ ≤ δ) :
    ‖∑ b ∈ range (L ^ (K - q - j) * C.perimeter), α b -
        (StepCoefficients.ofGases S (none : Option
          (StepReferenceGases.{u} (Fin 4 × Bool) I I'))).logStepFactor
            (C.numTraversals L K q j) C.corners‖ ≤
      (L ^ (K - q - j) * C.perimeter : ℕ) * δ +
        C.corners.length *
          (2 * B * y ^ ((L ^ (K - q - j) * C.shortestSegment + 1) / 2) / (1 - y)) :=
  S.norm_sum_loop_density_sub_logStepFactor_numTraversals_le hL hj C α
    (fun l _ ↦ hperiod.mul_right l) hper hy₀ hy hexc hout hin hline

end StepReferenceGases

end CoreLean.WilsonLoop
