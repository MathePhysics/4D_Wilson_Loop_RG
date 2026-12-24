module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

@[expose] public section

/-! # `def:step-cubes`: the function `ζ₀`

`def:step-cubes`: "Let `ζ₀` be a `C^∞` function on `ℝ` with values in `[0, 1]`, with `ζ₀(s) = 1` for `|s| ≤ ⅓`,
`ζ₀(s) = 0` for `|s| ≥ ⅔`, `Σ_{m ∈ ℤ} ζ₀(s − m) = 1`, and derivatives of the first and the second order bounded by `5`,
fixed once and for all." The second-order bound `5` is impossible (`|ζ₀''| ≤ K` forces `K ≥ 36`, `FINDINGS.md`); the
function is fixed here with derivative bounds `K₁`, `K₂` which are numbers fixed with it.

`ζ₀ = σ(· + ½) − σ(· − ½)` with the smooth step `σ(t) = smoothTransition(3t + ½)` (`= 0` for `t ≤ −⅙`, `= 1` for
`t ≥ ⅙`, nondecreasing). Then `ζ₀ ∈ [0, 1]`, `ζ₀ = 1` on `|s| ≤ ⅓`, `ζ₀ = 0` on `|s| ≥ ⅔`, and
`Σ_m ζ₀(s − m) = 1` by telescoping (`zeta0_hasSum`); the derivatives are continuous and vanish for `|s| ≥ ⅔`, hence
bounded (`zeta0_deriv_bound`, `zeta0_deriv2_bound`).
* `stepSigma`, `zeta0`, `zeta0_contDiff`, `zeta0_nonneg`, `zeta0_le_one`, `zeta0_eq_one`, `zeta0_eq_zero`,
  `zeta0_telescope`, `zeta0_hasSum`, `bounded_of_support`, `zeta0_local_eq_zero`, `zeta0_deriv_contDiff`,
  `zeta0_deriv_bound`, `zeta0_deriv2_bound`. -/

noncomputable section

namespace CoreLean
namespace StepCubes

open Real

/-- The smooth step `σ(t) = smoothTransition(3t + ½)`: `0` for `t ≤ −⅙`, `1` for `t ≥ ⅙`. -/
def stepSigma (t : ℝ) : ℝ := smoothTransition (3 * t + 1 / 2)

/-- **`ζ₀ = σ(· + ½) − σ(· − ½)`.** -/
def zeta0 (s : ℝ) : ℝ := stepSigma (s + 1 / 2) - stepSigma (s - 1 / 2)

theorem stepSigma_contDiff {n : ℕ∞} : ContDiff ℝ n stepSigma :=
  smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)

theorem zeta0_contDiff {n : ℕ∞} : ContDiff ℝ n zeta0 :=
  (stepSigma_contDiff.comp (contDiff_id.add contDiff_const)).sub
    (stepSigma_contDiff.comp (contDiff_id.sub contDiff_const))

theorem stepSigma_monotone : Monotone stepSigma := fun _ _ h =>
  smoothTransition.monotone (by linarith only [h])

theorem stepSigma_eq_zero {t : ℝ} (h : t ≤ -1 / 6) : stepSigma t = 0 :=
  smoothTransition.zero_of_nonpos (by linarith only [h])

theorem stepSigma_eq_one {t : ℝ} (h : 1 / 6 ≤ t) : stepSigma t = 1 :=
  smoothTransition.one_of_one_le (by linarith only [h])

theorem zeta0_nonneg (s : ℝ) : 0 ≤ zeta0 s :=
  sub_nonneg.2 (stepSigma_monotone (by linarith))

theorem zeta0_le_one (s : ℝ) : zeta0 s ≤ 1 := by
  have h1 := smoothTransition.le_one (3 * (s + 1 / 2) + 1 / 2)
  have h2 := smoothTransition.nonneg (3 * (s - 1 / 2) + 1 / 2)
  unfold zeta0 stepSigma
  linarith only [h1, h2]

theorem zeta0_eq_one {s : ℝ} (h : |s| ≤ 1 / 3) : zeta0 s = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  unfold zeta0
  rw [stepSigma_eq_one (by linarith only [h1]), stepSigma_eq_zero (by linarith only [h2]), sub_zero]

theorem zeta0_eq_zero {s : ℝ} (h : 2 / 3 ≤ |s|) : zeta0 s = 0 := by
  unfold zeta0
  rcases le_abs'.1 h with h' | h'
  · rw [stepSigma_eq_zero (by linarith only [h']), stepSigma_eq_zero (by linarith only [h']), sub_zero]
  · rw [stepSigma_eq_one (by linarith only [h']), stepSigma_eq_one (by linarith only [h']), sub_self]

/-- **The telescoping sum**: `Σ_{k < 2N+1} ζ₀(s − (k − N)) = σ(s + N + ½) − σ(s − N − ½)`. -/
theorem zeta0_telescope (s : ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range (2 * N + 1), zeta0 (s - ((k : ℝ) - N)) =
      stepSigma (s + N + 1 / 2) - stepSigma (s - N - 1 / 2) := by
  have e : ∀ k : ℕ, zeta0 (s - ((k : ℝ) - N)) =
      stepSigma (s - (k : ℝ) + N + 1 / 2) - stepSigma (s - ((k + 1 : ℕ) : ℝ) + N + 1 / 2) := fun k => by
    unfold zeta0
    push_cast
    ring_nf
  rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_range_sub']
  push_cast
  ring_nf

/-- **`Σ_{m ∈ ℤ} ζ₀(s − m) = 1`.** -/
theorem zeta0_hasSum (s : ℝ) : HasSum (fun m : ℤ => zeta0 (s - m)) 1 := by
  obtain ⟨N, hN⟩ := exists_nat_ge (|s| + 1)
  obtain ⟨h1, h2⟩ := abs_le.1 (le_refl |s|)
  let F : Finset ℤ := (Finset.range (2 * N + 1)).image fun k : ℕ => (k : ℤ) - N
  have hinj : Set.InjOn (fun k : ℕ => (k : ℤ) - N) (Finset.range (2 * N + 1) : Set ℕ) := fun a _ b _ hab => by
    simpa using hab
  have hsum : ∑ m ∈ F, zeta0 (s - m) = 1 := by
    rw [Finset.sum_image hinj]
    have e : ∀ k ∈ Finset.range (2 * N + 1), zeta0 (s - (((k : ℤ) - N : ℤ) : ℝ)) = zeta0 (s - ((k : ℝ) - N)) :=
      fun k _ => by push_cast; rfl
    rw [Finset.sum_congr rfl e, zeta0_telescope, stepSigma_eq_one (by linarith), stepSigma_eq_zero (by linarith),
      sub_zero]
  rw [← hsum]
  refine hasSum_sum_of_ne_finset_zero fun m hm => zeta0_eq_zero ?_
  -- an index outside `[−N, N]` is at a distance of at least `1` from `s`
  by_contra hlt
  push Not at hlt
  apply hm
  have hm' := abs_lt.1 hlt
  have hlo : -(N : ℤ) ≤ m := by
    have : (-(N : ℝ)) < (m : ℝ) + 1 := by linarith
    have : -(N : ℤ) < m + 1 := by exact_mod_cast this
    omega
  have hhi : m ≤ N := by
    have : (m : ℝ) < N + 1 := by linarith
    have : m < (N : ℤ) + 1 := by exact_mod_cast this
    omega
  refine Finset.mem_image.2 ⟨(m + N).toNat, Finset.mem_range.2 (by omega), by omega⟩

/-- A continuous function which vanishes for `|s| ≥ 1` is bounded. -/
theorem bounded_of_support {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ s, 1 ≤ |s| → f s = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s, |f s| ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max K 0, le_max_right _ _, fun s => ?_⟩
  by_cases hs : |s| ≤ 1
  · rw [← Real.norm_eq_abs]
    exact (hK s (Set.mem_Icc.2 (abs_le.1 hs))).trans (le_max_left _ _)
  · rw [h0 s (le_of_lt (not_le.1 hs)), abs_zero]
    exact le_max_right _ _

/-- `ζ₀` vanishes near every point with `|s| > ⅔`, so a local operation such as a derivative vanishes there. -/
theorem zeta0_local_eq_zero {s : ℝ} (h : 2 / 3 < |s|) (f : (ℝ → ℝ) → ℝ → ℝ)
    (hf : ∀ g₁ g₂ : ℝ → ℝ, ∀ x, g₁ =ᶠ[nhds x] g₂ → f g₁ x = f g₂ x) (hf0 : ∀ x, f (fun _ => 0) x = 0) :
    f zeta0 s = 0 := by
  have hev : zeta0 =ᶠ[nhds s] fun _ => 0 := by
    have hopen : IsOpen {x : ℝ | 2 / 3 < |x|} := isOpen_lt continuous_const continuous_abs
    exact Filter.eventually_of_mem (hopen.mem_nhds h) fun x hx => zeta0_eq_zero (le_of_lt hx)
  rw [hf _ _ s hev, hf0]

theorem zeta0_deriv_contDiff : ContDiff ℝ 1 (deriv zeta0) :=
  (contDiff_succ_iff_deriv.1 (zeta0_contDiff (n := 2))).2.2

/-- **The bound `K₁` of the first derivative.** -/
theorem zeta0_deriv_bound : ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ s, |deriv zeta0 s| ≤ K₁ :=
  bounded_of_support zeta0_deriv_contDiff.continuous fun s hs =>
    zeta0_local_eq_zero (by linarith only [hs]) deriv (fun _ _ _ h => h.deriv_eq) fun x => deriv_const x 0

/-- **The bound `K₂` of the second derivative.** -/
theorem zeta0_deriv2_bound : ∃ K₂ : ℝ, 0 ≤ K₂ ∧ ∀ s, |deriv (deriv zeta0) s| ≤ K₂ :=
  bounded_of_support (zeta0_deriv_contDiff.continuous_deriv le_rfl) fun s hs =>
    zeta0_local_eq_zero (by linarith only [hs]) (fun g x => deriv (deriv g) x)
      (fun _ _ _ h => h.deriv.deriv_eq) fun x => by simp

end StepCubes
end CoreLean

end
