module

public import CoreLean.SFBox
public import CoreLean.WilsonLoop.ForMathlib.Analysis.LatticeBoxMean
import CoreLean.MW2e2
import CoreLean.WilsonLoop.Core.LinfDist
import CoreLean.WilsonLoop.ForMathlib.Analysis.HolderInterpolation

/-!
# The double mean of a function on the torus

## Main definitions

* `doubleMean k X`: the mean `X_ρ = M_ρ M_ρ X` of a function on the fine torus, in lattice units.

## Main statements

* `norm_doubleMean_le`, `norm_sub_doubleMean_le`, `norm_doubleMean_sub_le`,
  `norm_doubleMean_add_unit_sub_le`, `norm_doubleMean_second_diff_le`: the double mean is controlled
  by the values and the oscillation within `2k + 2` of a site.
* `norm_sub_doubleMean_sub_le_of_holder`: a Hölder function minus its double mean has a small
  Hölder quotient of a smaller exponent.

## Implementation notes

The estimates are those of `latticeBoxMean` for the pull-back `v ↦ X (x + v)` to `ℤ⁴`. No lift of
the torus is chosen, and no bound of `k` against the size of the torus is needed.

## References

Supplement `lem:two-run-one-cube`(ii), `eq:split-scale`, `eq:split-means`, `eq:split-bounds`.
-/

@[expose] public section

open CoreLean

namespace CoreLean.WilsonLoop

/-! ### The double mean -/

section DoubleMean

variable {n k : ℕ} {E : Type*}

section Algebra

variable [AddCommGroup E] [Module ℝ E]

/-- **The double mean `X_ρ = M_ρ M_ρ X`** on the torus (Supplement `eq:split-means`), `ρ = k` in
lattice units. -/
noncomputable def doubleMean (k : ℕ) (X : Site n → E) (x : Site n) : E :=
  latticeBoxMean k (latticeBoxMean k fun v ↦ X (x + SFBox.castS v)) 0

/-- The double mean at a translate of `x` is that of the pull-back along `v ↦ x + v`. -/
theorem doubleMean_add_castS (X : Site n → E) (x : Site n) (p : Fin 4 → ℤ) :
    doubleMean k X (x + SFBox.castS p) =
      latticeBoxMean k (latticeBoxMean k fun v ↦ X (x + SFBox.castS v)) p := by
  have h : (fun v ↦ X (x + SFBox.castS p + SFBox.castS v)) =
      fun v ↦ (fun w ↦ X (x + SFBox.castS w)) (v + p) := by
    funext v
    refine congrArg X ?_
    rw [add_assoc]
    refine congrArg (x + ·) (funext fun i ↦ ?_)
    simp only [SFBox.castS, Pi.add_apply, Int.cast_add, add_comm]
  rw [doubleMean, h, funext (latticeBoxMean_comp_add k (fun w ↦ X (x + SFBox.castS w)) p),
    latticeBoxMean_comp_add, zero_add]

/-- The double mean commutes with the change of the sign. -/
theorem doubleMean_neg (X : Site n → E) (x : Site n) :
    doubleMean k (fun z ↦ -X z) x = -doubleMean k X x := by
  simp only [doubleMean, latticeBoxMean, Finset.sum_neg_distrib, smul_neg]

end Algebra

variable [NeZero n] [SeminormedAddCommGroup E] [NormedSpace ℝ E] {X : Site n → E} {x x' : Site n}
  {ε : ℝ}

/-- The translates in the box of radius `r` are the sites within the distance `r`. -/
theorem dinf_add_castS_le {r : ℕ} {v : Fin 4 → ℤ} (hv : v ∈ latticeBox 4 r) :
    Blocks.dinf (x + SFBox.castS v) x ≤ r :=
  WalkFamilies.dinf_cast_le x v r fun i ↦ by have := mem_latticeBox.1 hv i; omega

/-- The double mean is bounded by the values within `2k`. -/
theorem norm_doubleMean_le (h : ∀ z, Blocks.dinf z x ≤ 2 * k → ‖X z‖ ≤ ε) :
    ‖doubleMean k X x‖ ≤ ε := by
  rw [← sub_zero (doubleMean k X x)]
  refine norm_latticeBoxMean_sub_le fun v hv ↦ norm_latticeBoxMean_sub_le fun w hw ↦ ?_
  rw [sub_zero, zero_add]
  exact h _ (dinf_add_castS_le (add_mem_latticeBox hv hw (by omega)))

/-- **The error of the double mean** (Supplement `eq:split-means`) is at most the oscillation within
`2k`. -/
theorem norm_sub_doubleMean_le (h : ∀ z, Blocks.dinf z x ≤ 2 * k → ‖X z - X x‖ ≤ ε) :
    ‖X x - doubleMean k X x‖ ≤ ε := by
  have h0 : x + SFBox.castS 0 = x := by
    funext i; simp [SFBox.castS]
  have := norm_sub_latticeBoxMean_latticeBoxMean_le (k := k) (p := 0) (ε := ε)
    (X := fun v ↦ X (x + SFBox.castS v)) fun v hv ↦ by
      rw [zero_add, h0]
      exact h _ (dinf_add_castS_le hv)
  rwa [h0] at this

omit [NeZero n] in
/-- **The difference of two values of the double mean** is a mean of the differences at
corresponding translates (Supplement `eq:split-means`). -/
theorem norm_doubleMean_sub_le
    (h : ∀ v ∈ latticeBox 4 (2 * k), ‖X (x + SFBox.castS v) - X (x' + SFBox.castS v)‖ ≤ ε) :
    ‖doubleMean k X x - doubleMean k X x'‖ ≤ ε := by
  have h1 : doubleMean k X x - doubleMean k X x' = latticeBoxMean k (latticeBoxMean k fun v ↦
      X (x + SFBox.castS v) - X (x' + SFBox.castS v)) 0 := by
    rw [doubleMean, doubleMean, ← latticeBoxMean_sub]
    exact congrArg (latticeBoxMean k · 0) (funext fun p ↦ (latticeBoxMean_sub k _ _ p).symm)
  rw [h1, ← sub_zero (latticeBoxMean _ _ _)]
  refine norm_latticeBoxMean_sub_le fun v hv ↦ norm_latticeBoxMean_sub_le fun w hw ↦ ?_
  rw [sub_zero, zero_add]
  exact h _ (add_mem_latticeBox hv hw (by omega))

omit [NeZero n] in
private theorem add_unit_eq (x : Site n) (μ : Fin 4) :
    x + unit n μ = x + SFBox.castS (Pi.single μ 1) := by
  refine congrArg (x + ·) (funext fun i ↦ ?_)
  by_cases h : i = μ
  · subst h; simp [SFBox.castS, unit]
  · simp [SFBox.castS, unit, Pi.single_eq_of_ne h]

/-- **The first differences of the double mean** (Supplement `eq:split-means`): at most `ρ⁻¹` times
the oscillation. -/
theorem norm_doubleMean_add_unit_sub_le (μ : Fin 4)
    (h : ∀ z, Blocks.dinf z x ≤ 2 * k + 1 → ‖X z - X x‖ ≤ ε) :
    ‖doubleMean k X (x + unit n μ) - doubleMean k X x‖ ≤ 2 / (2 * k + 1) * ε := by
  have h0 : x + SFBox.castS 0 = x := by
    funext i; simp [SFBox.castS]
  have := norm_fwdDiff_latticeBoxMean_latticeBoxMean_le (k := k) (p := 0) (ε := ε)
    (X := fun v ↦ X (x + SFBox.castS v)) μ fun v hv ↦ by
      rw [zero_add, h0]
      exact h _ (dinf_add_castS_le hv)
  rwa [fwdDiff, zero_add, ← doubleMean_add_castS, ← add_unit_eq] at this

/-- **The second differences of the double mean** (Supplement `eq:split-means`): at most `ρ⁻²` times
the oscillation. -/
theorem norm_doubleMean_second_diff_le (μ ν : Fin 4)
    (h : ∀ z, Blocks.dinf z x ≤ 2 * k + 2 → ‖X z - X x‖ ≤ ε) :
    ‖(doubleMean k X (x + unit n ν + unit n μ) - doubleMean k X (x + unit n ν)) -
      (doubleMean k X (x + unit n μ) - doubleMean k X x)‖ ≤ (2 / (2 * k + 1)) ^ 2 * ε := by
  have h0 : x + SFBox.castS 0 = x := by
    funext i; simp [SFBox.castS]
  have h2 : x + unit n ν + unit n μ = x + SFBox.castS (Pi.single ν 1 + Pi.single μ 1) := by
    rw [add_unit_eq, add_unit_eq, add_assoc]
    refine congrArg (x + ·) (funext fun i ↦ ?_)
    simp only [SFBox.castS, Pi.add_apply, Int.cast_add]
  have := norm_fwdDiff_fwdDiff_latticeBoxMean_latticeBoxMean_le (k := k) (p := 0) (ε := ε)
    (X := fun v ↦ X (x + SFBox.castS v)) μ ν fun v hv ↦ by
      rw [zero_add, h0]
      exact h _ (dinf_add_castS_le hv)
  rwa [fwdDiff, fwdDiff, fwdDiff, zero_add, zero_add, ← doubleMean_add_castS,
    ← doubleMean_add_castS, ← doubleMean_add_castS, ← h2, ← add_unit_eq, ← add_unit_eq] at this

/-- **A Hölder function minus its double mean** (Supplement `lem:two-run-one-cube`(ii), the part
below the scale `ρ`): on `P` its Hölder quotient of a smaller exponent `β` gains the factor
`(ρ/a)^{b - β}`. The Hölder bound of `X` is used within `2k` of `P`. -/
theorem norm_sub_doubleMean_sub_le_of_holder {P R : Set (Site n)} {H Λ b β : ℝ} (hΛ : 0 < Λ)
    (hH : 0 ≤ H) (hβ : 0 ≤ β) (hβb : β ≤ b) (hb : b ≤ 1)
    (hX : ∀ z ∈ R, ∀ z' ∈ R, ‖X z - X z'‖ ≤ H * (Blocks.dinf z z' / Λ) ^ b)
    (hP : ∀ x ∈ P, ∀ z, Blocks.dinf z x ≤ 2 * k → z ∈ R) (hx : x ∈ P) (hx' : x' ∈ P) :
    ‖(X x - doubleMean k X x) - (X x' - doubleMean k X x')‖ ≤
      4 * H * (Blocks.dinf x x' / Λ) ^ β * (k / Λ) ^ (b - β) := by
  have hmem {x : Site n} (hx : x ∈ P) : x ∈ R := hP x hx x (by rw [Blocks.dinf_self]; omega)
  let _ : PseudoMetricSpace P :=
    { dist := fun z z' ↦ Blocks.dinf z.1 z'.1
      dist_self := fun z ↦ by rw [Blocks.dinf_self, Nat.cast_zero]
      dist_comm := fun z z' ↦ by rw [Blocks.dinf_comm]
      dist_triangle := fun z z' z'' ↦ by exact_mod_cast Blocks.dinf_triangle z.1 z'.1 z''.1 }
  have hdist (z z' : P) : dist z z' = Blocks.dinf z.1 z'.1 := rfl
  have key := norm_sub_le_of_holder_below_scale (X := P) (B := 2 * H) (a := Λ) (ρ := k) (β := β)
    (β₀ := b) (g := fun z ↦ X z.1 - doubleMean k X z.1) hΛ (Nat.cast_nonneg k) (by positivity) hβ
    hβb (fun z z' _ ↦ ?_) (fun z ↦ ?_) ⟨x, hx⟩ ⟨x', hx'⟩
  · rw [hdist] at key
    exact key.trans_eq (by ring)
  · rw [sub_sub_sub_comm, hdist, mul_assoc, two_mul]
    refine (norm_sub_le _ _).trans (add_le_add (hX _ (hmem z.2) _ (hmem z'.2)) ?_)
    refine norm_doubleMean_sub_le fun v hv ↦ ?_
    have := hX _ (hP z.1 z.2 _ (dinf_add_castS_le hv)) _ (hP z'.1 z'.2 _ (dinf_add_castS_le hv))
    rwa [Blocks.dinf_add_right] at this
  · refine norm_sub_doubleMean_le fun w hw ↦ (hX _ (hP z.1 z.2 w hw) _ (hmem z.2)).trans ?_
    have h1 : ((Blocks.dinf w z.1 : ℝ) / Λ) ^ b ≤ 2 * (k / Λ) ^ b := by
      have hw' : (Blocks.dinf w z.1 : ℝ) ≤ 2 * k := by exact_mod_cast hw
      calc ((Blocks.dinf w z.1 : ℝ) / Λ) ^ b ≤ (2 * (k / Λ)) ^ b := by
            rw [← mul_div_assoc]
            exact Real.rpow_le_rpow (by positivity) (by gcongr) (hβ.trans hβb)
        _ = 2 ^ b * (k / Λ) ^ b := Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ _ := by
            gcongr
            exact (Real.rpow_le_rpow_of_exponent_le one_le_two hb).trans_eq (Real.rpow_one 2)
    nlinarith

end DoubleMean

end CoreLean.WilsonLoop
