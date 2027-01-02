module

public import CoreLean.WilsonLoop.Proof.DilationRemainder
public import CoreLean.WilsonLoop.Proof.RecoveryLogBounds
public import CoreLean.WilsonLoop.Proof.RecoverySquareBound

/-!
# The hypotheses of the recovery of the step factor from the two flat remainders

The recovery of the step factor ([WL] `eq:recover-step`) takes the factorisation of the word
ratios on the sampled squares and the winding circuits (`LoopFunctional.IsFlatOnGrid`) and along
the dilations of the loop (`LoopFunctional.IsFlatOnDilations`).  This file constructs both from
exponential identities whose remainders satisfy the sum `Loop.flatRemainderBound` of
`eq:flat-remainder` and `eq:r-flat-remainder`.

## Main definition

`LoopFunctional.HasGridRemainders` records the exponential identities and bounds on the winding
circuits and sampled squares, together with convergence along the covers of each large square.

## Main statements

* `Loop.flatRemainderBound_le_sum`: the combined bound is at most a sum of four exponentials in the
  corner isolation.
* `Loop.flatRemainderBound_axis`: the combined bound on a winding circuit.
* `LoopFunctional.isFlatOnDilations_of_flatRemainder`: the factorisation along dilations.
* `LoopFunctional.isFlatOnGrid_of_gases`: the factorisation on the grid, with the coefficients per
  traversal of the gases of a step, and of its `𝐑`-operation if there is one.

## Implementation notes

The identities, the bounds, the limit on each fixed square and the smallness conditions are
hypotheses.  The limit on a fixed square is separate from the bound: a remainder which is small
for a large side need not converge along the covers.  The limits are taken in the order of the
source's sampling: first the clearance at a fixed side, then the side.

## References

[WL] `eq:exact-factorisation`, `eq:step-factor`, `thm:flat-part`, `eq:flat-remainder`,
`prop:r-flat-part`, `eq:r-flat-remainder`, `lem:coefficients`, `lem:root-bound`,
`eq:operation-root`, `prop:loops-on-torus`,
`prop:torus-consistency` and the paragraph before `eq:recover-step`.
-/

public section

open Filter Finset
open scoped Topology

namespace CoreLean.WilsonLoop

namespace Loop

/-- The sum of the bounds of [WL] `eq:flat-remainder` and `eq:r-flat-remainder` is at most a sum of
four exponentials in the corner isolation `r(C)`.  The terms in the torus margin `n / (4 L)` are
compared with `r(C)` by `r(C) ≤ n / 3` (`prop:loops-on-torus`(iii)).  The coefficients `A`, `B`, `H`
may have any sign. -/
theorem flatRemainderBound_le_sum {n : ℕ} [NeZero n] (C : Loop n) (L : ℕ) (A B H : ℝ)
    {M u v w : ℝ} (hM : 0 ≤ M) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    C.flatRemainderBound L A B H M u v w ≤
      ∑ i : Fin 4, (![|A|, |B|, |H| / L, |H| / L] i * C.perimeter +
        ![|A|, 0, |H|, 0] i * C.corners.length) *
        Real.exp (-(![2 * u, 3 * v / (4 * L), w / (L * M), 3 * w / (4 * L * M)] i *
          C.cornerIsolation)) := by
  have hr := C.cornerIsolation_le_div_three
  have hflat : 3 * v / (4 * L) * C.cornerIsolation ≤ v * (n / (4 * (L : ℝ))) :=
    (mul_le_mul_of_nonneg_left hr (by positivity)).trans_eq (by ring)
  have hR : 3 * w / (4 * L * M) * C.cornerIsolation ≤ w * (n / (4 * (L : ℝ))) / M :=
    (mul_le_mul_of_nonneg_left hr (by positivity)).trans_eq (by ring)
  have hlocal : w * C.cornerIsolation / (L * M) = w / (L * M) * C.cornerIsolation := by ring
  calc C.flatRemainderBound L A B H M u v w
      ≤ |A| * (C.perimeter + (C.corners.length : ℝ)) * Real.exp (-(2 * u * C.cornerIsolation)) +
        |B| * C.perimeter * Real.exp (-(3 * v / (4 * L) * C.cornerIsolation)) +
        |H| * (((C.perimeter : ℝ) / L + C.corners.length) *
          Real.exp (-(w / (L * M) * C.cornerIsolation)) +
          (C.perimeter : ℝ) / L * Real.exp (-(3 * w / (4 * L * M) * C.cornerIsolation))) := by
        rw [flatRemainderBound, hlocal]
        gcongr <;> exact le_abs_self _
    _ = _ := by
        simp only [Fin.sum_univ_four, Matrix.cons_val]
        ring

/-- The sum of the bounds of [WL] `eq:flat-remainder` and `eq:r-flat-remainder` on the axis circuit
of the torus with `n` sites per side, which has the perimeter `n` and no corner. -/
theorem flatRemainderBound_axis (μ : Fin 4) {n : ℕ} (hn : 3 ≤ n) (L : ℕ) (A B H M u v w : ℝ) :
    (axis μ n hn).flatRemainderBound L A B H M u v w =
      A * n * Real.exp (-(2 * u * (axis μ n hn).cornerIsolation)) +
      B * n * Real.exp (-(v * (n / (4 * (L : ℝ))))) +
      H * ((n : ℝ) / L * Real.exp (-(w * ((axis μ n hn).cornerIsolation / L) / M)) +
        (n : ℝ) / L * Real.exp (-(w * (n / (4 * (L : ℝ))) / M))) := by
  have hlocal : w * ((axis μ n hn).cornerIsolation / L) / M =
      w * (axis μ n hn).cornerIsolation / (L * M) := by ring
  rw [flatRemainderBound, perimeter_axis, corners_axis, hlocal, List.length_nil, Nat.cast_zero,
    add_zero, add_zero]

end Loop

namespace LoopFunctional

/-- **The factorisation along the dilations of a loop from the two flat remainders** ([WL], the
paragraph before `eq:recover-step`: "Dilation of both loop and torus multiplies `A` by `L^m`, leaves
`B` unchanged and sends the remainder to zero").  The exponential identity on the large dilations is
assumed here (expected from `eq:exact-factorisation`, `thm:flat-part` and `prop:r-flat-part`), and
so is the bound (expected from `eq:flat-remainder` and `eq:r-flat-remainder`).  The coefficients
`A`, `B`, `H` may have any sign. -/
theorem isFlatOnDilations_of_flatRemainder {L p : ℕ} [NeZero L] [NeZero p] (hL : 2 ≤ L)
    (D E : LoopFunctional) (C : Loop p) (a : Fin 4 × Bool → ℂ)
    (ζ : Fin 4 × Bool → Fin 4 × Bool → ℂ)
    {A B H M u v w : ℝ} (hM : 0 < M) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (heq : ∀ᶠ m in atTop, ∀ h : 0 < L ^ m,
      D (L ^ m * p) (C.refine (L ^ m) h) = Complex.exp
        (flatExponent a ζ (C.refine (L ^ m) h) + E (L ^ m * p) (C.refine (L ^ m) h)))
    (hb : ∀ᶠ m in atTop, ∀ h : 0 < L ^ m, ‖E (L ^ m * p) (C.refine (L ^ m) h)‖ ≤
      (C.refine (L ^ m) h).flatRemainderBound L A B H M u v w) :
    D.IsFlatOnDilations L p a ζ E C := by
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  refine isFlatOnDilations_of_bound hL D E C a ζ heq univ
    ![|A|, |B|, |H| / L, |H| / L] ![|A|, 0, |H|, 0]
    ![2 * u, 3 * v / (4 * L), w / (L * M), 3 * w / (4 * L * M)] ?_ ?_
  · rintro i -
    match i with | 0 | 1 | 2 | 3 => simp only [Matrix.cons_val]; positivity
  · filter_upwards [hb] with m hm h
    exact (hm h).trans (Loop.flatRemainderBound_le_sum _ L A B H hM.le hv.le hw.le)

/-- The circuit and square data assumed for the grid factorisation before [WL] `eq:recover-step`.
Here `t = 𝔞_j`, `M` denotes the product `M R_j` of the block size and the cube size, and
`e = 𝔢̄(g_j)` (`e = 0` outside an `𝐑`-step).

* On the winding circuits of period `L ^ m * p ≥ 3` we assume the exponential identity with
  remainder `E` and the sum of the two flat remainder bounds.
* On the squares of side `(m + 1) d` for large `m` we assume the same identity and bound for
  remainders `F m n` on sufficiently large covers, with `n` large depending on `m`. We separately
  assume a limit in `n` at each such `m`. The source uses the restriction of `E` to the squares
  for `F`, but any such remainders suffice here. -/
structure HasGridRemainders (D E : LoopFunctional) (L d p : ℕ) (a : Fin 4 × Bool → ℂ)
    (ζ : Fin 4 × Bool → Fin 4 × Bool → ℂ) (c : StepRemainderConstants) (t M e : ℝ) : Prop where
  /-- The circuit identity is assumed here (expected from `eq:exact-factorisation`,
  `thm:flat-part` and `prop:r-flat-part`). -/
  eq_exp_axis : ∀ μ m, ∀ h : 3 ≤ L ^ m * p, D (L ^ m * p) (Loop.axis μ _ h) =
    Complex.exp (flatExponent a ζ (Loop.axis μ _ h) + E (L ^ m * p) (Loop.axis μ _ h))
  /-- The circuit bound is assumed here (expected from `eq:flat-remainder` and
  `eq:r-flat-remainder`). -/
  norm_axis_le : ∀ μ m, ∀ h : 3 ≤ L ^ m * p, ‖E (L ^ m * p) (Loop.axis μ _ h)‖ ≤
    (Loop.axis μ _ h).flatRemainderBound L (c.CEK * t) (3 * c.CZ * t) (c.CER * M * e)
      M c.cET c.cZ c.cER
  /-- The corresponding square identity and bound are assumed here, as is convergence along
  covers (expected from `prop:torus-consistency`(ii) and the proof of `prop:r-flat-part`). -/
  square : ∀ μ ν : Fin 4, ∀ h : μ ≠ ν, ∃ F : ℕ → ℕ → ℂ,
    (∀ᶠ m in atTop, ∃ z, Tendsto (F m) atTop (𝓝 z)) ∧
    (∀ᶠ m in atTop, ∀ᶠ n in atTop, D.squareValue μ ν ((m + 1) * d) (L ^ n * p) =
      Complex.exp (↑((m + 1) * d) * (axisSum a μ + axisSum a ν) + squareCorner ζ μ ν + F m n)) ∧
    (∀ᶠ m in atTop, ∀ᶠ n in atTop, ∀ (hs : 0 < (m + 1) * d) (hfit : (m + 1) * d < L ^ n * p),
      ‖F m n‖ ≤ (Loop.square μ ν h ((m + 1) * d) hs hfit).flatRemainderBound L
        (c.CEK * t) (3 * c.CZ * t) (c.CER * M * e) M c.cET c.cZ c.cER)

/-- **The factorisation on the grid from the gases of a step** ([WL], the paragraph before
`eq:recover-step`), for the coefficients `a` per traversal of the line gases of the step and, if
there is one, of its `𝐑`-operation.

In addition to `HasGridRemainders` we assume torus consistency and the root bounds `hs`, `hR` of
the line gases (expected from `prop:torus-consistency`, `lem:root-bound`, and `eq:operation-root`
with `prop:r-flat-part` at an `𝐑`-step), and the smallness conditions `hπ` for the square ratios
and `hc` for the circuits. -/
theorem isFlatOnGrid_of_gases {L d p : ℕ} (hL : 2 ≤ L) (hd : 0 < d) (hp : 0 < p)
    {K K' KR KR' : Type*} (S : StepReferenceGases (Fin 4 × Bool) K K')
    {R : Option (StepReferenceGases (Fin 4 × Bool) KR KR')} {ε ε' : Fin 4 × Bool → ℕ → ℝ}
    {C C' : ℝ} (hs : ∀ v, (S.line v).Controlled (ε v) 0 C)
    (hR : ∀ SR ∈ R, ∀ v, (SR.line v).Controlled (ε' v) 0 C')
    (hπ : d * (4 * (C + if R.isSome then C' else 0)) < Real.pi)
    {D E : LoopFunctional} {a : Fin 4 × Bool → ℂ} {ζ : Fin 4 × Bool → Fin 4 × Bool → ℂ}
    (ha : a = (StepCoefficients.ofGases S R).stepMass)
    {c : StepRemainderConstants} {t M e : ℝ} (ht : 0 ≤ t) (hM : 0 < M) (he : 0 ≤ e)
    (hc : 4 * c.CEK * t / c.cET + 12 * L * c.CZ * t / c.cZ + 12 * c.CER * M ^ 2 * e / c.cER <
      Real.pi / (L + 1))
    (h : D.HasGridRemainders E L d p a ζ c t M e) :
    D.IsFlatOnGrid L d p a ζ E where
  eq_exp_axis := h.eq_exp_axis
  norm_circuitValue_lt := by
    refine norm_circuitValue_lt_of_flatRemainder E p (by omega) c ht hM he hc fun μ m hm ↦ ?_
    refine (h.norm_axis_le μ m hm).trans_eq ?_
    rw [Loop.flatRemainderBound_axis]
    ring
  square μ ν hμν := by
    obtain ⟨F, hlim, heq, hbound⟩ := h.square μ ν hμν
    exact D.exists_tendsto_squareValue_of_bound hL hd hp hμν hM c.cET_pos c.cZ_pos c.cER_pos
      _ _ F hlim heq (hbound.mono fun _ hm ↦ hm.mono fun _ hn hfit ↦ hn _ hfit)
  abs_im_lt μ ν _ := by
    subst ha
    exact abs_im_axisSum_stepMass_lt_of_controlled S hs hR hπ μ ν

end LoopFunctional

end CoreLean.WilsonLoop
