module

public import CoreLean.WilsonLoop.Proof.SquareRemainder

/-!
# The two flat remainders on the squares used to recover the step factor

## Main definitions and statements

* `Loop.flatRemainderBound` combines the two local estimates in units of the preceding step.
* `exists_square_remainder_bound` separates the decay in the side from that in the clearance.
* `LoopFunctional.exists_tendsto_squareValue_of_bound` applies this estimate to the square
  limits given factorisation and convergence of each fixed-square remainder.

## Implementation notes

Measure the side `(m + 1) d` and the initial period `p` in units of the preceding step.
On every cover the perimeter is four times the side. When the period exceeds three times
the side, the corner isolation is half the side. At the new step both lengths are divided by `L`
and there are still four corners. Only the terms involving the margin `L ^ c * p / (4 * L)`
have to vanish in `c`.

## References

[WL] `eq:flat-remainder`, `eq:r-flat-remainder`, `eq:torus-margin` and the square comparison
before `eq:recover-step`.
-/

public section

open CoreLean Filter
open scoped Topology

namespace CoreLean.WilsonLoop

/-- The two terms involving the margin in [WL] `eq:flat-remainder` and `eq:r-flat-remainder`
tend to zero along the covers for each fixed perimeter `P`, with arbitrary real coefficients. -/
private theorem tendsto_square_clearance {L p : ℕ} (hL : 2 ≤ L) (hp : 0 < p)
    {P B H M v w : ℝ}
    (hM : 0 < M) (hv : 0 < v) (hw : 0 < w) :
    Tendsto (fun c : ℕ ↦
      B * P * Real.exp (-(v * ((L : ℝ) ^ c * p / (4 * L)))) +
      H * (P / L * Real.exp (-(w * ((L : ℝ) ^ c * p / (4 * L)) / M))))
      atTop (𝓝 0) := by
  have hpow : Tendsto (fun c : ℕ ↦ (L : ℝ) ^ c) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (show 1 < L from hL))
  have hmargin : Tendsto (fun c : ℕ ↦ (L : ℝ) ^ c * p / (4 * L)) atTop atTop :=
    (hpow.atTop_mul_const (by positivity : (0 : ℝ) < p)).atTop_div_const (by positivity)
  have hflat := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hmargin.const_mul_atTop hv)
  have hR := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((hmargin.const_mul_atTop hw).atTop_div_const hM)
  simpa only [Function.comp_apply, mul_zero, add_zero] using
    (hflat.const_mul (B * P)).add ((hR.const_mul (P / L)).const_mul H)

/-- At any common nonnegative rate `r` below the two side rates, the remaining terms of
[WL] `eq:flat-remainder` and `eq:r-flat-remainder` have a single affine prefactor. -/
private theorem square_side_bound {L d : ℕ} {A H M u w r : ℝ}
    (hA : 0 ≤ A) (hH : 0 ≤ H) (hr : 0 ≤ r)
    (hu : r ≤ u * d) (hw : r ≤ w * d / (2 * L * M)) (m : ℕ) :
    A * (4 * ((m : ℝ) + 1) * d + 4) * Real.exp (-(u * (m + 1) * d)) +
      H * ((4 * ((m : ℝ) + 1) * d / L + 4) * Real.exp (-(w * (m + 1) * d / (2 * L * M)))) ≤
    (4 * d * (A + H / L) * m + (4 * d * (A + H / L) + 4 * (A + H))) *
      Real.exp (-(r * m)) := by
  have decay {a : ℝ} (ha : r ≤ a) :
      Real.exp (-(a * (m + 1))) ≤ Real.exp (-(r * m)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul ha (le_add_of_nonneg_right zero_le_one)
      (Nat.cast_nonneg m) (hr.trans ha)))
  have hflat := decay hu
  have hR := decay hw
  rw [mul_right_comm u] at hflat
  rw [div_mul_eq_mul_div, mul_right_comm w] at hR
  refine (add_le_add (mul_le_mul_of_nonneg_left hflat (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR (by positivity)) hH)).trans_eq ?_
  ring

/-- The sum of the bounds in [WL] `eq:flat-remainder` and `eq:r-flat-remainder` on a loop
read in units of step `j - 1`. The margin at step `j` is `n / (4 L)` (`eq:torus-margin`).
The coefficients are `A = C^𝒦_E 𝔞_j`, `B = 3 C̄_Z 𝔞_j` and `H = C^R_E M R_j ē(g_j)`
(with `H = 0` outside an `𝐑`-step). The parameter `M` represents the product `M R_j` of
the source, and the decay constants are `u = c^T_E`, `v = c^Z` and `w = c^R_E`. -/
@[expose] noncomputable def Loop.flatRemainderBound {n : ℕ} (C : Loop n) (L : ℕ)
    (A B H M u v w : ℝ) : ℝ :=
  A * (C.perimeter + (C.corners.length : ℝ)) * Real.exp (-(2 * u * C.cornerIsolation)) +
  B * C.perimeter * Real.exp (-(v * (n / (4 * (L : ℝ))))) +
  H * (((C.perimeter : ℝ) / L + C.corners.length) *
    Real.exp (-(w * C.cornerIsolation / (L * M))) +
    (C.perimeter : ℝ) / L * Real.exp (-(w * (n / (4 * (L : ℝ))) / M)))

/-- On large covers the bound before [WL] `eq:recover-step` depends only on the side and
the period. The isolation is half the side by `eq:corner-isolation`. -/
theorem Loop.flatRemainderBound_square {μ ν : Fin 4} (h : μ ≠ ν) {s n : ℕ}
    (hs : 0 < s) (hsn : s < n) (hwide : 3 * s < n) (L : ℕ) (A B H M u v w : ℝ) :
    (square μ ν h s hs hsn).flatRemainderBound L A B H M u v w =
      A * (4 * (s : ℝ) + 4) * Real.exp (-(u * s)) +
      B * (4 * (s : ℝ)) * Real.exp (-(v * (n / (4 * (L : ℝ))))) +
      H * ((4 * (s : ℝ) / L + 4) * Real.exp (-(w * s / (2 * L * M))) +
        4 * (s : ℝ) / L * Real.exp (-(w * (n / (4 * (L : ℝ))) / M))) := by
  rw [flatRemainderBound, perimeter_square, corners_square, cornerIsolation_square h hs hsn hwide]
  simp only [List.length_cons, List.length_nil, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_succ]
  ring_nf

/-- The numerical estimate for the squares before [WL] `eq:recover-step`. Only the side
terms need nonnegative upper bounds on their amplitudes. -/
private theorem exists_square_remainder_bound_of_le
    {L d p : ℕ} (hL : 2 ≤ L) (hd : 0 < d) (hp : 0 < p)
    {A B H M u v w : ℝ}
    (hM : 0 < M) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (E : ℕ → ℕ → ℂ)
    (hb : ∀ᶠ m : ℕ in atTop, ∀ᶠ c : ℕ in atTop,
      ‖E m c‖ ≤
        A * (4 * ((m : ℝ) + 1) * d + 4) * Real.exp (-(u * (m + 1) * d)) +
        B * (4 * ((m : ℝ) + 1) * d) * Real.exp (-(v * ((L : ℝ) ^ c * p / (4 * L)))) +
        H * ((4 * ((m : ℝ) + 1) * d / L + 4) *
          Real.exp (-(w * (m + 1) * d / (2 * L * M))) +
          4 * ((m : ℝ) + 1) * d / L * Real.exp (-(w * ((L : ℝ) ^ c * p / (4 * L)) / M)))) :
    ∃ r : ℝ, 0 < r ∧ ∃ U V : ℝ, ∀ᶠ m : ℕ in atTop,
      ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧
        ∀ᶠ c in atTop, ‖E m c‖ ≤ (U * (m : ℝ) + V) * Real.exp (-(r * m)) + t c := by
  let r := min (u * d) (w * d / (2 * L * M))
  let U := 4 * d * (max A 0 + max H 0 / L)
  have hr : 0 < r := by
    have hL' : 0 < L := by omega
    exact lt_min (by positivity) (by positivity)
  refine ⟨r, hr, U, U + 4 * (max A 0 + max H 0), ?_⟩
  filter_upwards [hb] with m hm
  refine ⟨_, tendsto_square_clearance hL hp (P := 4 * ((m : ℝ) + 1) * d)
    (B := B) (H := H) hM hv hw, ?_⟩
  filter_upwards [hm] with c hc
  apply hc.trans
  rw [mul_add H, add_add_add_comm]
  refine add_le_add ?_ le_rfl
  refine le_trans ?_ (square_side_bound (L := L) (le_max_right A 0) (le_max_right H 0)
    hr.le (min_le_left _ _) (min_le_right _ _) m)
  gcongr <;> exact le_max_left _ _

/-- Numerical version of the square estimate before [WL] `eq:recover-step`, retaining the
original arguments for callers with nonnegative amplitudes. The combined bound is assumed
here (expected from `eq:flat-remainder` and `eq:r-flat-remainder`). -/
@[deprecated "Use `WilsonLoop.exists_square_remainder_bound`." (since := "2027-01-01")]
theorem LoopFunctional.exists_square_remainder_bound
    {L d p : ℕ} (hL : 2 ≤ L) (hd : 0 < d) (hp : 0 < p)
    {A B H M u v w : ℝ} (_hA : 0 ≤ A) (_hB : 0 ≤ B) (_hH : 0 ≤ H)
    (hM : 0 < M) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (E : ℕ → ℕ → ℂ)
    (hb : ∀ᶠ m : ℕ in atTop, ∀ᶠ c : ℕ in atTop,
      ‖E m c‖ ≤
        A * (4 * ((m : ℝ) + 1) * d + 4) * Real.exp (-(u * (m + 1) * d)) +
        B * (4 * ((m : ℝ) + 1) * d) * Real.exp (-(v * ((L : ℝ) ^ c * p / (4 * L)))) +
        H * ((4 * ((m : ℝ) + 1) * d / L + 4) *
          Real.exp (-(w * (m + 1) * d / (2 * L * M))) +
          4 * ((m : ℝ) + 1) * d / L * Real.exp (-(w * ((L : ℝ) ^ c * p / (4 * L)) / M)))) :
    ∃ r : ℝ, 0 < r ∧ ∃ U V : ℝ, ∀ᶠ m : ℕ in atTop,
      ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧
        ∀ᶠ c in atTop, ‖E m c‖ ≤ (U * (m : ℝ) + V) * Real.exp (-(r * m)) + t c :=
  exists_square_remainder_bound_of_le hL hd hp hM hu hv hw E hb

/-- For [WL] `eq:recover-step`, the combined estimate on the squares is assumed here
(expected from `eq:flat-remainder` and `eq:r-flat-remainder` by the triangle inequality).
The decay rate and affine prefactor are independent of the side. The clearance error
and the threshold for the covers may depend on `m`. -/
theorem exists_square_remainder_bound
    {L d p : ℕ} (hL : 2 ≤ L) (hd : 0 < d) (hp : 0 < p) {μ ν : Fin 4} (h : μ ≠ ν)
    {A B H M u v w : ℝ} (hM : 0 < M) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (E : ℕ → ℕ → ℂ)
    (hb : ∀ᶠ m : ℕ in atTop, ∀ᶠ c : ℕ in atTop, ∀ hfit : (m + 1) * d < L ^ c * p,
      ‖E m c‖ ≤ (Loop.square μ ν h ((m + 1) * d) (Nat.mul_pos (Nat.succ_pos m) hd)
        hfit).flatRemainderBound L A B H M u v w) :
    ∃ r : ℝ, 0 < r ∧ ∃ U V : ℝ, ∀ᶠ m : ℕ in atTop,
      ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧
        ∀ᶠ c in atTop, ‖E m c‖ ≤ (U * (m : ℝ) + V) * Real.exp (-(r * m)) + t c := by
  apply exists_square_remainder_bound_of_le hL hd hp (A := A) (B := B) (H := H) hM hu hv hw E
  filter_upwards [hb] with m hm
  filter_upwards [hm, eventually_ge_atTop (3 * ((m + 1) * d))] with c hc hmc
  have hwide : 3 * ((m + 1) * d) < L ^ c * p :=
    (hmc.trans_lt (Nat.lt_pow_self hL)).trans_le (Nat.le_mul_of_pos_right _ hp)
  specialize hc (by omega)
  rw [Loop.flatRemainderBound_square _ _ _ hwide] at hc
  push_cast at hc
  simpa only [mul_assoc] using hc

/-- The square limits of [WL] `eq:recover-step` from the two local estimates. The limit on
each fixed square, factorisation and combined bound are assumed here for large squares
(expected from `prop:torus-consistency`(ii), `eq:exact-factorisation`, `thm:flat-part`,
`prop:r-flat-part`, `eq:flat-remainder` and `eq:r-flat-remainder`). -/
theorem LoopFunctional.exists_tendsto_squareValue_of_bound (D : LoopFunctional)
    {L d p : ℕ} (hL : 2 ≤ L) (hd : 0 < d) (hp : 0 < p) {μ ν : Fin 4} (h : μ ≠ ν)
    {A B H M u v w : ℝ} (hM : 0 < M) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (a b : ℂ) (E : ℕ → ℕ → ℂ)
    (hlim : ∀ᶠ m in atTop, ∃ z, Tendsto (E m) atTop (𝓝 z))
    (heq : ∀ᶠ m in atTop, ∀ᶠ c in atTop, D.squareValue μ ν ((m + 1) * d) (L ^ c * p) =
      Complex.exp (↑((m + 1) * d) * a + b + E m c))
    (hb : ∀ᶠ m : ℕ in atTop, ∀ᶠ c : ℕ in atTop, ∀ hfit : (m + 1) * d < L ^ c * p,
      ‖E m c‖ ≤ (Loop.square μ ν h ((m + 1) * d) (Nat.mul_pos (Nat.succ_pos m) hd)
        hfit).flatRemainderBound L A B H M u v w) :
    ∃ e : ℕ → ℂ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ m : ℕ in atTop, Tendsto (fun c : ℕ ↦ D.squareValue μ ν ((m + 1) * d) (L ^ c * p))
        atTop (𝓝 (Complex.exp (↑((m + 1) * d) * a + b + e m))) := by
  obtain ⟨r, hr, U, V, hbound⟩ :=
    WilsonLoop.exists_square_remainder_bound hL hd hp h hM hu hv hw E hb
  exact D.exists_tendsto_squareValue L d p μ ν a b E hr U V hlim heq hbound

end CoreLean.WilsonLoop
