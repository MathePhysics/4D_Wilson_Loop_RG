module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Functions vanishing to higher order at a point

A function of class `C^n` whose derivatives of order less than `n` vanish at `x₀` is
`O(‖x - x₀‖ ^ n)` near `x₀`, and its derivative of order `j ≤ n` is `O(‖x - x₀‖ ^ (n - j))`;
conversely the derivatives of order `0`, `1` and `2` of a function which is `O(‖x - x₀‖ ^ n)`,
`n > 2`, vanish at `x₀`.

## Main definitions

* `VanishesToOrder 𝕜 f x₀ d`: the derivatives of order less than `d` of `f` vanish at `x₀`.

## Main statements

* `vanishesToOrder_one_iff`, `vanishesToOrder_two_iff`: the orders `1` and `2` are `f x₀ = 0`,
  and `f x₀ = 0` with `Df(x₀) = 0`; `VanishesToOrder.mono`.
* `Asymptotics.IsBigO.vanishesToOrder_two`: a function which is `O(‖x - x₀‖ ^ n)`, `n ≥ 2`,
  vanishes to the order `2` at `x₀`.
* `Asymptotics.IsBigO.fderiv_fderiv_eq_zero`: the second derivative at `x₀` of a function of
  class `C²` which is `O(‖x - x₀‖ ^ n)`, `n > 2`, vanishes.  The orders `0` and `1` are Mathlib's
  `Asymptotics.IsBigO.eq_zero_of_norm_pow` and `Asymptotics.IsBigO.hasFDerivAt`.
* `norm_iteratedFDeriv_le_mul_norm_sub_pow`: if the derivatives of order less than `n` of `f`
  vanish at `x₀` and `‖D^n f‖ ≤ M` on a ball around `x₀`, then `‖D^j f(x)‖ ≤ M ‖x - x₀‖ ^ (n - j)`
  on that ball, for `j ≤ n`, by the mean value theorem;
  `exists_norm_iteratedFDeriv_le_mul_norm_sub_pow`: in a proper space such an `M` exists for
  every ball.
* `ContDiffAt.isBigO_norm_sub_sq`: a function of class `C²` at `x₀` whose value and derivative
  vanish at `x₀` is `O(‖x - x₀‖ ²)`, from `Convex.isBigO_pow_succ`, the big-`O` form of Mathlib's
  `Convex.isLittleO_pow_succ`.
* `norm_iteratedFDeriv_two`: `‖D² f(x)‖ = ‖D (D f)(x)‖`.

## References

* Balaban supplement, proof of `lem:infrared`, "Bounds on `N`": "The mean value theorem, applied
  to `DN`, `N`, `D²N_r`, `DN_r`, and `N_r`, each of which vanishes at `0`, gives
  `|DN(q)| ≤ M_N |q|`, `|N(q)| ≤ M_N |q|²`, and `|D^t N_r(q)| ≤ M_N |q|^{3-t}` for `t = 0, 1, 2`".
-/

@[expose] public section

open Set Metric Filter Asymptotics
open scoped Topology

section Predicate

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {x₀ : E} {d d' : ℕ}

/-- The norm of the second iterated derivative is that of the derivative of the derivative. -/
theorem norm_iteratedFDeriv_two (f : E → F) (x : E) :
    ‖iteratedFDeriv 𝕜 2 f x‖ = ‖fderiv 𝕜 (fderiv 𝕜 f) x‖ := by
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]

variable (𝕜) in
/-- **A function vanishes to the order `d` at `x₀`**: its derivatives of order less than `d`
vanish at `x₀`.  No smoothness is assumed: the statements which use the predicate assume it. -/
def VanishesToOrder (f : E → F) (x₀ : E) (d : ℕ) : Prop :=
  ∀ j < d, iteratedFDeriv 𝕜 j f x₀ = 0

/-- Every function vanishes to the order `0`. -/
@[simp]
theorem vanishesToOrder_zero : VanishesToOrder 𝕜 f x₀ 0 :=
  fun _ hj ↦ absurd hj (Nat.not_lt_zero _)

namespace VanishesToOrder

/-- The derivatives of order less than `d` of a function vanishing to the order `d` vanish. -/
theorem iteratedFDeriv_eq_zero (h : VanishesToOrder 𝕜 f x₀ d) {j : ℕ} (hj : j < d) :
    iteratedFDeriv 𝕜 j f x₀ = 0 :=
  h j hj

/-- A function vanishing to the order `d` vanishes to every lower order. -/
theorem mono (h : VanishesToOrder 𝕜 f x₀ d) (hd : d' ≤ d) : VanishesToOrder 𝕜 f x₀ d' :=
  fun j hj ↦ h j (hj.trans_le hd)

/-- A function vanishing to a positive order vanishes. -/
theorem eq_zero (h : VanishesToOrder 𝕜 f x₀ d) (hd : d ≠ 0) : f x₀ = 0 := by
  rw [← norm_eq_zero, ← norm_iteratedFDeriv_zero (𝕜 := 𝕜), h 0 (Nat.pos_of_ne_zero hd),
    norm_zero]

/-- The derivative of a function vanishing to an order at least `2` vanishes. -/
theorem fderiv_eq_zero (h : VanishesToOrder 𝕜 f x₀ d) (hd : 2 ≤ d) : fderiv 𝕜 f x₀ = 0 := by
  rw [← norm_eq_zero, ← norm_iteratedFDeriv_one, h 1 hd, norm_zero]

end VanishesToOrder

/-- A function vanishes to the order `1` at `x₀` if and only if it vanishes at `x₀`. -/
theorem vanishesToOrder_one_iff : VanishesToOrder 𝕜 f x₀ 1 ↔ f x₀ = 0 := by
  refine ⟨fun h ↦ h.eq_zero one_ne_zero, fun h j hj ↦ ?_⟩
  obtain rfl : j = 0 := by omega
  rw [← norm_eq_zero, norm_iteratedFDeriv_zero, h, norm_zero]

/-- A function vanishes to the order `2` at `x₀` if and only if it and its derivative vanish at
`x₀`. -/
theorem vanishesToOrder_two_iff :
    VanishesToOrder 𝕜 f x₀ 2 ↔ f x₀ = 0 ∧ fderiv 𝕜 f x₀ = 0 := by
  refine ⟨fun h ↦ ⟨h.eq_zero two_ne_zero, h.fderiv_eq_zero le_rfl⟩, fun h j hj ↦ ?_⟩
  rw [← norm_eq_zero]
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · rw [norm_iteratedFDeriv_zero, h.1, norm_zero]
  · rw [norm_iteratedFDeriv_one, h.2, norm_zero]

/-- **A function which is `O(‖x - x₀‖ ^ n)`, `n ≥ 2`, vanishes to the order `2` at `x₀`**
(`Asymptotics.IsBigO.eq_zero_of_norm_pow`, `Asymptotics.IsBigO.hasFDerivAt`). -/
theorem Asymptotics.IsBigO.vanishesToOrder_two {n : ℕ} (h : f =O[𝓝 x₀] fun x ↦ ‖x - x₀‖ ^ n)
    (hn : 2 ≤ n) : VanishesToOrder 𝕜 f x₀ 2 :=
  vanishesToOrder_two_iff.2 ⟨h.eq_zero_of_norm_pow (by omega), (h.hasFDerivAt (by omega)).fderiv⟩

end Predicate

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **The second derivative of a function vanishing to order `n > 2` vanishes**: if `f` is of
class `C²` at `x₀` and `f = O(‖x - x₀‖ ^ n)` near `x₀`, `n > 2`, then `D²f(x₀) = 0`.  The value and
the first derivative are `Asymptotics.IsBigO.eq_zero_of_norm_pow` and
`Asymptotics.IsBigO.hasFDerivAt`. -/
theorem Asymptotics.IsBigO.fderiv_fderiv_eq_zero {f : E → F} {x₀ : E} {n : ℕ}
    (h : f =O[𝓝 x₀] fun x ↦ ‖x - x₀‖ ^ n) (hn : 2 < n) (hf : ContDiffAt ℝ 2 f x₀) :
    fderiv ℝ (fderiv ℝ f) x₀ = 0 := by
  set A := fderiv ℝ (fderiv ℝ f) x₀
  have hf₀ : f x₀ = 0 := h.eq_zero_of_norm_pow (by omega)
  have hf₁ : fderiv ℝ f x₀ = 0 := (h.hasFDerivAt (by omega)).fderiv
  -- `f` is differentiable on a ball around `x₀`
  obtain ⟨δ, hδ, hδf⟩ : ∃ δ > 0, ∀ y ∈ ball x₀ δ, DifferentiableAt ℝ f y := by
    have : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ f y :=
      (hf.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
    exact Metric.eventually_nhds_iff_ball.1 this
  have hA : HasFDerivWithinAt (fderiv ℝ f) A (interior (ball x₀ δ)) x₀ :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
      |>.hasFDerivWithinAt
  -- on the diagonal, for small `w`, by the Taylor expansion of order two along `x₀ + h w`
  have hdiag_small (w : E) (hw : ‖w‖ < δ) : A w w = 0 := by
    have hw' : x₀ + 0 + w ∈ interior (ball x₀ δ) := by
      rw [isOpen_ball.interior_eq]
      simpa using hw
    have hT := (convex_ball x₀ δ).taylor_approx_two_segment
      (fun y hy ↦ (hδf y (interior_subset hy)).hasFDerivAt) (mem_ball_self hδ) hA (v := 0)
      (w := w) (by rw [isOpen_ball.interior_eq]; simpa using hδ) hw'
    simp only [smul_zero, add_zero, hf₀, hf₁, sub_zero, zero_apply, map_zero] at hT
    -- `f (x₀ + h w) = O(h ^ n) = o(h ^ 2)`
    have hk : Tendsto (fun t : ℝ ↦ x₀ + t • w) (𝓝[>] 0) (𝓝 x₀) := by
      have : Tendsto (fun t : ℝ ↦ x₀ + t • w) (𝓝 0) (𝓝 (x₀ + (0 : ℝ) • w)) :=
        (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
      rw [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hO : (fun t : ℝ ↦ f (x₀ + t • w)) =o[𝓝[>] 0] fun t ↦ t ^ 2 := by
      refine (h.comp_tendsto hk).trans_isLittleO ?_
      have hpow : (fun t : ℝ ↦ t ^ n) =o[𝓝 0] fun t ↦ t ^ 2 := isLittleO_pow_pow hn
      refine ((hpow.mono nhdsWithin_le_nhds).const_mul_left (‖w‖ ^ n)).norm_left.congr_left
        fun t ↦ ?_
      simp only [Function.comp_apply, add_sub_cancel_left, norm_smul, mul_pow, Real.norm_eq_abs,
        abs_mul, abs_pow, abs_norm]
      ring
    have hq : (fun t : ℝ ↦ (t ^ 2 / 2) • A w w) =o[𝓝[>] 0] fun t ↦ t ^ 2 :=
      (hO.sub hT).congr_left fun t ↦ by abel
    by_contra hne
    have hself : (fun t : ℝ ↦ t ^ 2) =o[𝓝[>] 0] fun t ↦ t ^ 2 := by
      refine ((hq.norm_left.const_mul_left (2 / ‖A w w‖)).congr_left fun t ↦ ?_).of_norm_left
      rw [norm_smul, norm_div, norm_pow, Real.norm_two, Real.norm_eq_abs, sq_abs]
      have := norm_ne_zero_iff.2 hne
      field_simp
    exact isLittleO_irrefl (Eventually.frequently <| eventually_nhdsWithin_of_forall
      fun t (ht : 0 < t) ↦ (pow_pos ht 2).ne') hself
  -- on the diagonal, by homogeneity
  have hdiag (w : E) : A w w = 0 := by
    set c : ℝ := δ / (2 * (‖w‖ + 1))
    have hc : 0 < c := by positivity
    have hcw : ‖c • w‖ < δ := by
      rw [norm_smul, Real.norm_of_nonneg hc.le, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg w]
    have := hdiag_small (c • w) hcw
    rwa [map_smul, map_smul, smul_apply, smul_smul,
      smul_eq_zero_iff_right (mul_pos hc hc).ne'] at this
  -- by polarisation, `A` being symmetric
  have hsymm : ∀ u v, A u v = A v u := hf.isSymmSndFDerivAt (by simp)
  ext u v
  have := hdiag (u + v)
  simp only [map_add, add_apply, hdiag u, hdiag v, hsymm v u, zero_add, add_zero] at this
  rw [← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero] at this
  simpa using this

/-- **Bounds on the derivatives of a function vanishing to order `n`**, by the mean value
theorem: if `f` is of class `C^n`, its derivatives of order less than `n` vanish at `x₀`, and
`‖D^n f‖ ≤ M` on the closed ball of radius `r` around `x₀`, then
`‖D^j f(x)‖ ≤ M ‖x - x₀‖ ^ (n - j)` on that ball, for every `j ≤ n`. -/
theorem norm_iteratedFDeriv_le_mul_norm_sub_pow {f : E → F} {n : ℕ} {x₀ : E} {r M : ℝ}
    (hf : ContDiff ℝ n f) (h₀ : VanishesToOrder ℝ f x₀ n)
    (hM : ∀ x ∈ closedBall x₀ r, ‖iteratedFDeriv ℝ n f x‖ ≤ M) {j : ℕ} (hj : j ≤ n) {x : E}
    (hx : x ∈ closedBall x₀ r) : ‖iteratedFDeriv ℝ j f x‖ ≤ M * ‖x - x₀‖ ^ (n - j) := by
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM x hx)
  obtain ⟨i, rfl⟩ : ∃ i, j = n - i := ⟨n - j, by omega⟩
  clear hj
  induction i generalizing x with
  | zero => simpa using hM x hx
  | succ i ih =>
    rcases Nat.lt_or_ge i n with hi | hi
    swap
    · rw [Nat.sub_eq_zero_of_le (by omega)]
      rw [Nat.sub_eq_zero_of_le hi] at ih
      exact ih hx
    have hsucc : n - (i + 1) + 1 = n - i := by omega
    have hsub : closedBall x₀ ‖x - x₀‖ ⊆ closedBall x₀ r := closedBall_subset_closedBall <| by
      simpa [dist_eq_norm] using hx
    have hD (y : E) (hy : y ∈ closedBall x₀ ‖x - x₀‖) :
        ‖fderiv ℝ (iteratedFDeriv ℝ (n - (i + 1)) f) y‖ ≤ M * ‖x - x₀‖ ^ (n - (n - i)) := by
      rw [norm_fderiv_iteratedFDeriv, hsucc]
      refine (ih (hsub hy)).trans ?_
      gcongr
      simpa [dist_eq_norm] using hy
    have := (convex_closedBall x₀ ‖x - x₀‖).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ (hf.differentiable_iteratedFDeriv (m := n - (i + 1))
        (by exact_mod_cast (by omega : n - (i + 1) < n))).differentiableAt) hD
      (mem_closedBall_self (norm_nonneg _)) (by simp [dist_eq_norm] : x ∈ closedBall x₀ ‖x - x₀‖)
    rw [h₀ _ (by omega), sub_zero] at this
    refine this.trans_eq ?_
    rw [mul_assoc, ← pow_succ]
    congr 2
    omega

/-- **Bounds on the derivatives of a function vanishing to order `n`**, in a proper space: if
`f` is of class `C^n` and its derivatives of order less than `n` vanish at `x₀`, then on every
ball around `x₀` there is `M` with `‖D^j f(x)‖ ≤ M ‖x - x₀‖ ^ (n - j)` for every `j ≤ n`
(`norm_iteratedFDeriv_le_mul_norm_sub_pow`). -/
theorem exists_norm_iteratedFDeriv_le_mul_norm_sub_pow [ProperSpace E] {f : E → F} {n : ℕ}
    {x₀ : E} (hf : ContDiff ℝ n f) (h₀ : VanishesToOrder ℝ f x₀ n) (r : ℝ) :
    ∃ M, ∀ j ≤ n, ∀ x ∈ closedBall x₀ r, ‖iteratedFDeriv ℝ j f x‖ ≤ M * ‖x - x₀‖ ^ (n - j) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn
    (hf.continuous_iteratedFDeriv le_rfl).continuousOn
  exact ⟨M, fun j hj x hx ↦ norm_iteratedFDeriv_le_mul_norm_sub_pow hf h₀ hM hj hx⟩

/-- **A function whose derivative is `O(‖x - x₀‖ ^ n)` is `O(‖x - x₀‖ ^ (n + 1))` up to its value
at `x₀`**, on a convex set: the big-`O` form of Mathlib's `Convex.isLittleO_pow_succ`, by the mean
value theorem on the segments from `x₀`. -/
theorem Convex.isBigO_pow_succ {f : E → F} {f' : E → E →L[ℝ] F} {s : Set E} {x₀ : E} {n : ℕ}
    (hs : Convex ℝ s) (hx₀s : x₀ ∈ s) (hff' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hf' : f' =O[𝓝[s] x₀] fun x ↦ ‖x - x₀‖ ^ n) :
    (fun x ↦ f x - f x₀) =O[𝓝[s] x₀] fun x ↦ ‖x - x₀‖ ^ (n + 1) := by
  obtain ⟨c, hc₀, hc⟩ := hf'.exists_nonneg
  replace hc := hc.bound
  refine IsBigO.of_bound c ?_
  simp_rw [norm_pow, pow_succ, ← mul_assoc, norm_norm]
  simp_rw [norm_pow, norm_norm] at hc
  have : ∀ᶠ x in 𝓝[s] x₀, segment ℝ x₀ x ⊆ s ∧ ∀ y ∈ segment ℝ x₀ x, ‖f' y‖ ≤ c * ‖x - x₀‖ ^ n := by
    have h1 : ∀ᶠ x in 𝓝[s] x₀, x ∈ s := eventually_mem_nhdsWithin
    filter_upwards [h1, hs.eventually_nhdsWithin_segment hx₀s hc] with x hxs h
    refine ⟨hs.segment_subset hx₀s hxs, fun y hy ↦ (h y hy).trans ?_⟩
    gcongr
    exact norm_sub_le_of_mem_segment hy
  filter_upwards [this] with x ⟨h_segment, h⟩
  convert (convex_segment x₀ x).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun x ↦ f x - f x₀) (y := x) (x := x₀) (s := segment ℝ x₀ x) ?_ h
      (left_mem_segment ℝ x₀ x) (right_mem_segment ℝ x₀ x) using 1
  · simp
  · simp only [hasFDerivWithinAt_sub_const_iff]
    exact fun x hx ↦ (hff' x (h_segment hx)).mono h_segment

/-- **A function of class `C²` at `x₀` whose value and derivative vanish at `x₀` is
`O(‖x - x₀‖ ²)` near `x₀`**: its derivative, differentiable at `x₀` and vanishing there, is
`O(‖x - x₀‖)` (`Convex.isBigO_pow_succ`).  The local converse of
`Asymptotics.IsBigO.eq_zero_of_norm_pow` and `Asymptotics.IsBigO.hasFDerivAt`. -/
theorem ContDiffAt.isBigO_norm_sub_sq {f : E → F} {x₀ : E} (hf : ContDiffAt ℝ 2 f x₀)
    (h₀ : f x₀ = 0) (h₁ : fderiv ℝ f x₀ = 0) : f =O[𝓝 x₀] fun x ↦ ‖x - x₀‖ ^ 2 := by
  obtain ⟨δ, hδ, hδf⟩ : ∃ δ > 0, ∀ y ∈ ball x₀ δ, DifferentiableAt ℝ f y := by
    have : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ f y :=
      (hf.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
    exact Metric.eventually_nhds_iff_ball.1 this
  have hD : fderiv ℝ f =O[𝓝 x₀] fun x ↦ ‖x - x₀‖ ^ 1 := by
    have := (((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).isBigO_sub)
    simpa only [h₁, sub_zero, pow_one] using this.norm_right
  have hnhds : 𝓝[ball x₀ δ] x₀ = 𝓝 x₀ := isOpen_ball.nhdsWithin_eq (mem_ball_self hδ)
  have := (convex_ball x₀ δ).isBigO_pow_succ (f' := fderiv ℝ f) (mem_ball_self hδ)
    (fun y hy ↦ (hδf y hy).hasFDerivAt.hasFDerivWithinAt) (hnhds ▸ hD)
  simpa only [hnhds, h₀, sub_zero] using this
