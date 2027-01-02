module

public import CoreLean.WilsonLoop.Proof.LoopsOnTorus
public import CoreLean.WilsonLoop.Proof.RecoveredStepFactor
public import CoreLean.WilsonLoop.Proof.StepRemainder
import CoreLean.WilsonLoop.Proof.ChordArcBound

/-!
# The principal logarithms on winding circuits and squares — [WL] `eq:recover-step`

The recovery of the step factor takes two principal logarithms ([WL], the paragraph before
`eq:recover-step`).  On the circuits `D_{m+1} / D_m^L` has the logarithm `E_{m+1} - L E_m` if the
remainders satisfy `|E_m| < π / (L + 1)`.  On the squares `exp (d (S_μ + S_ν))` has the logarithm
`d (S_μ + S_ν)` if its imaginary part lies in `(-π, π)`.  This file derives the two conditions, the
fields `norm_circuitValue_lt` and `abs_im_lt` of `LoopFunctional.IsFlatFactorisation`, from bounds
of the form of `eq:flat-remainder`, `eq:r-flat-remainder` and `lem:coefficients`(i), under explicit
smallness conditions.

## Main statements

* `Loop.cornerIsolation_of_no_corner`, `Loop.cornerIsolation_axis`: the corner isolation of a loop
  without corners, in particular of an axis circuit, is one eighth of its length.
* `Loop.chordArcLE_of_no_corner`, `Loop.chordArcLE_axis`: the chord–arc constant of these loops is
  at most `2`.
* `LoopFunctional.norm_circuitValue_lt_of_bound`: a sum of terms `A n e^{-r n / 8}` on the circuits
  of length `n` is at most `Σ 8 A / r`, uniformly in `n`.
* `LoopFunctional.norm_circuitValue_lt_of_flatRemainder`: the same for the terms of
  `eq:flat-remainder` and `eq:r-flat-remainder`.
* `LoopFunctional.abs_im_axisSum_lt_of_bound`,
  `LoopFunctional.abs_im_axisSum_stepMass_lt_of_controlled`: the exponent of the square ratios.

## Implementation notes

The smallness conditions are hypotheses.  That they hold at small coupling, where the side `d` of
the squares and the cubes of the `𝐑`-operation vary with the coupling, is not proved here.

## References

* [WL] `eq:corner-isolation`, `lem:chord-arc`, `prop:loops-on-torus`, `lem:coefficients`,
  `eq:flat-remainder`, `eq:r-flat-remainder`, `eq:torus-margin`, `eq:recover-step`.
-/

public section

open Finset

namespace CoreLean.WilsonLoop

/-! ### The corner isolation and the chord–arc constant of a loop without corners -/

namespace Loop

variable {n : ℕ}

/-- A loop without corners is its own single segment: `s(C) = P(C)` ([WL] `def:lengths`). -/
theorem shortestSegment_of_no_corner (C : Loop n) (hno : ¬ ∃ i, C.IsCornerAt i) :
    C.shortestSegment = C.perimeter := by
  have hset : C.segmentLengths = {C.perimeter} := by
    ext l
    simp only [segmentLengths, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.elim (fun ⟨i, _, hs, _⟩ ↦ (hno ⟨i, hs.isCornerAt_left⟩).elim) (·.2),
      fun h ↦ .inr ⟨hno, h⟩⟩
  rw [shortestSegment, hset, csInf_singleton]

/-- **The corner isolation of a loop without corners** is `N / 8`, one eighth of its length `N`
([WL] `eq:corner-isolation`, `prop:loops-on-torus`(ii) and (iv)). -/
theorem cornerIsolation_of_no_corner [NeZero n] (C : Loop n) (hno : ¬ ∃ i, C.IsCornerAt i) :
    C.cornerIsolation = (n : ℝ) / 8 := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  rw [cornerIsolation, C.shortestSegment_of_no_corner hno, separation_eq_of_no_corner hno,
    C.perimeter_eq_of_no_corner hno, min_eq_right (by linarith : (n : ℝ) / 8 ≤ n),
    min_eq_right (by linarith)]

/-- The axis circuit of the torus with `n` sites per side has `n` bonds. -/
theorem perimeter_axis (μ : Fin 4) (n : ℕ) (hn : 3 ≤ n) : (axis μ n hn).perimeter = n := by
  rw [← length_orients, orients_axis, List.length_replicate]

/-- All bonds of the axis circuit have the orientation `+μ`. -/
theorem orientAt_axis (μ : Fin 4) (n : ℕ) (hn : 3 ≤ n) (i : ℕ) :
    (axis μ n hn).orientAt i = (μ, true) := by
  have hi : i % n < n := Nat.mod_lt _ (by omega)
  simp [orientAt, perimeter_axis, orients_axis, List.getD_eq_getElem?_getD, hi]

/-- The axis circuit has no corner. -/
theorem not_exists_isCornerAt_axis (μ : Fin 4) (n : ℕ) (hn : 3 ≤ n) :
    ¬ ∃ i, (axis μ n hn).IsCornerAt i :=
  fun ⟨_, h⟩ ↦ h.orientAt_ne (by rw [orientAt_axis, orientAt_axis])

/-- **The corner isolation of the axis circuit** of the torus with `n` sites per side is `n / 8`
([WL] `eq:corner-isolation`; the paragraph before `eq:recover-step`: "Its isolation is one eighth
of its length"). -/
theorem cornerIsolation_axis (μ : Fin 4) (n : ℕ) (hn : 3 ≤ n) :
    (Loop.axis μ n hn).cornerIsolation = (n : ℝ) / 8 :=
  haveI : NeZero n := ⟨by omega⟩
  cornerIsolation_of_no_corner _ (not_exists_isCornerAt_axis μ n hn)

/-- **The chord–arc constant of a loop without corners** is at most `2`: `P(C) = δ(C) = N`
([WL] `lem:chord-arc`, `prop:loops-on-torus`(ii), (iv) and (v)). -/
theorem chordArcLE_of_no_corner [NeZero n] (C : Loop n) (hno : ¬ ∃ i, C.IsCornerAt i) :
    C.ChordArcLE 2 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  refine C.chordArcLE_max.mono (max_le le_rfl ?_)
  rw [separation_eq_of_no_corner hno, C.perimeter_eq_of_no_corner hno, div_le_iff₀ (by positivity)]
  linarith

/-- **The chord–arc constant of the axis circuit** is at most `2` ([WL] `lem:chord-arc`; the
straight winding loops of the paragraph before `eq:recover-step`). -/
theorem chordArcLE_axis (μ : Fin 4) (n : ℕ) (hn : 3 ≤ n) : (axis μ n hn).ChordArcLE 2 :=
  haveI : NeZero n := ⟨by omega⟩
  chordArcLE_of_no_corner _ (not_exists_isCornerAt_axis μ n hn)

end Loop

namespace LoopFunctional

/-! ### The circuits -/

/-- **The remainders of the circuits are below `π / (L + 1)`** ([WL], the paragraph before
`eq:recover-step`): if on the circuit of length `n = L^m p` the remainder is at most
`Σ_i A_i n e^{-r_i r(C)}` with the corner isolation `r(C) = n / 8`, it is at most `Σ_i 8 A_i / r_i`,
uniformly in `m`.  The bound `hE` is assumed here (expected from `eq:flat-remainder` and
`eq:r-flat-remainder`), and the smallness `hπ` is explicit. -/
theorem norm_circuitValue_lt_of_bound
    (E : LoopFunctional) (L p : ℕ) {I : Type*} (s : Finset I) (A r : I → ℝ)
    (hA : ∀ i ∈ s, 0 ≤ A i) (hr : ∀ i ∈ s, 0 < r i)
    (hπ : (∑ i ∈ s, 8 * A i / r i) < Real.pi / (L + 1))
    (hE : ∀ μ m, ∀ h : 3 ≤ L ^ m * p, ‖E (L ^ m * p) (Loop.axis μ _ h)‖ ≤
      ∑ i ∈ s, A i * (↑(L ^ m * p) : ℝ) *
        Real.exp (-(r i * (Loop.axis μ _ h).cornerIsolation))) (μ : Fin 4) (m : ℕ) :
    ‖E.circuitValue L p μ m‖ < Real.pi / (L + 1) := by
  by_cases h : 3 ≤ L ^ m * p
  · rw [circuitValue_of _ _ _ _ h]
    refine ((hE μ m h).trans (sum_le_sum fun i hi ↦ ?_)).trans_lt hπ
    rw [Loop.cornerIsolation_axis]
    set x : ℝ := r i * ((↑(L ^ m * p) : ℝ) / 8) with hx
    have hri := hr i hi
    -- `x e^{-x} ≤ 1` at `x = r_i n / 8`
    have hexp : x * Real.exp (-x) ≤ 1 :=
      (Real.mul_exp_neg_le_exp_neg_one x).trans (Real.exp_le_one_iff.2 (by norm_num))
    calc A i * (↑(L ^ m * p) : ℝ) * Real.exp (-x)
        = 8 * A i / r i * (x * Real.exp (-x)) := by rw [hx]; field_simp
      _ ≤ 8 * A i / r i :=
          mul_le_of_le_one_right (div_nonneg (mul_nonneg (by norm_num) (hA i hi)) hri.le) hexp
  · rw [circuitValue, dite_eq_right h, norm_zero]
    positivity

/-- **The remainders of the circuits from the bounds of the flat part** ([WL], the paragraph before
`eq:recover-step`: `|E_m| ≤ C (𝔞_j + (M R_j)² 𝔢̄(g_j)) < π / (L + 1)`).  The circuit of length
`n` in bonds of the step `j - 1` has no corner and the length `n / L` in bonds of the step `j`, and
the torus margin is `ι_{T,j} = n / (4 L)` (`eq:torus-margin`).  The hypothesis `hE` is the sum of
`eq:flat-remainder` and `eq:r-flat-remainder` at these numbers, assumed here (expected from
`thm:flat-part` and `prop:r-flat-part`), with `a = 𝔞_j`, `B = M R_j`, and `e = 𝔢̄(g_j)` at an
`𝐑`-step and `e = 0` otherwise.  The smallness `hπ` is explicit. -/
theorem norm_circuitValue_lt_of_flatRemainder (E : LoopFunctional) {L : ℕ} (p : ℕ) (hL : 0 < L)
    (c : StepRemainderConstants) {a B e : ℝ} (ha : 0 ≤ a) (hB : 0 < B) (he : 0 ≤ e)
    (hπ : 4 * c.CEK * a / c.cET + 12 * L * c.CZ * a / c.cZ + 12 * c.CER * B ^ 2 * e / c.cER <
      Real.pi / (L + 1))
    (hE : ∀ μ m, ∀ h : 3 ≤ L ^ m * p, ‖E (L ^ m * p) (Loop.axis μ _ h)‖ ≤
      a * (c.CEK * (↑(L ^ m * p) : ℝ) *
          Real.exp (-(2 * c.cET * (Loop.axis μ _ h).cornerIsolation)) +
        3 * c.CZ * (↑(L ^ m * p) : ℝ) * Real.exp (-(c.cZ * ((↑(L ^ m * p) : ℝ) / (4 * L))))) +
      c.CER * B * e * ((↑(L ^ m * p) : ℝ) / L *
          Real.exp (-(c.cER * ((Loop.axis μ _ h).cornerIsolation / L) / B)) +
        (↑(L ^ m * p) : ℝ) / L * Real.exp (-(c.cER * ((↑(L ^ m * p) : ℝ) / (4 * L)) / B))))
    (μ : Fin 4) (m : ℕ) : ‖E.circuitValue L p μ m‖ < Real.pi / (L + 1) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hCEK := c.CEK_nonneg
  have hCZ := c.CZ_nonneg
  have hCER := c.CER_nonneg
  have hcET := c.cET_pos
  have hcZ := c.cZ_pos
  have hcER := c.cER_pos
  -- the amplitudes and the rates in units of the corner isolation `n / 8`
  refine norm_circuitValue_lt_of_bound E L p univ
    ![c.CEK * a, 3 * c.CZ * a, c.CER * B * e / L, c.CER * B * e / L]
    ![2 * c.cET, 2 * c.cZ / L, c.cER / (L * B), 2 * c.cER / (L * B)] ?_ ?_ ?_ ?_ μ m
  · rintro i -
    match i with | 0 | 1 | 2 | 3 => simp only [Matrix.cons_val]; positivity
  · rintro i -
    match i with | 0 | 1 | 2 | 3 => simp only [Matrix.cons_val]; positivity
  · refine lt_of_eq_of_lt ?_ hπ
    simp only [Fin.sum_univ_four, Matrix.cons_val]
    field_simp
    ring
  · intro μ m h
    refine (hE μ m h).trans_eq ?_
    simp only [Fin.sum_univ_four, Matrix.cons_val, Loop.cornerIsolation_axis]
    have h₂ : c.cZ * ((↑(L ^ m * p) : ℝ) / (4 * L)) =
        2 * c.cZ / L * ((↑(L ^ m * p) : ℝ) / 8) := by field_simp; ring
    have h₃ : c.cER * ((↑(L ^ m * p) : ℝ) / 8 / L) / B =
        c.cER / (L * B) * ((↑(L ^ m * p) : ℝ) / 8) := by field_simp
    have h₄ : c.cER * ((↑(L ^ m * p) : ℝ) / (4 * L)) / B =
        2 * c.cER / (L * B) * ((↑(L ^ m * p) : ℝ) / 8) := by field_simp; ring
    rw [h₂, h₃, h₄]
    ring

/-! ### The squares -/

/-- **The exponent of the square ratios is below `π`** ([WL], the paragraph before
`eq:recover-step`: "the exponent has modulus less than `π` at small coupling"): if the four
coefficients per traversal are at most `U` and `4 d U < π`, then `d (S_μ + S_ν)` has imaginary part
in `(-π, π)`.  The source takes `μ ≠ ν`, which is not needed. -/
theorem abs_im_axisSum_lt_of_bound
    {a : Fin 4 × Bool → ℂ} {d : ℕ} {U : ℝ} (ha : ∀ v, ‖a v‖ ≤ U)
    (hπ : d * (4 * U) < Real.pi) (μ ν : Fin 4) :
    |((d : ℂ) * (LoopFunctional.axisSum a μ + LoopFunctional.axisSum a ν)).im| < Real.pi := by
  have hS (κ : Fin 4) : ‖axisSum a κ‖ ≤ U + U := norm_add_le_of_le (ha _) (ha _)
  refine (Complex.abs_im_le_norm _).trans_lt (lt_of_le_of_lt ?_ hπ)
  rw [norm_mul, Complex.norm_natCast]
  gcongr
  linarith [norm_add_le_of_le (hS μ) (hS ν)]

/-- **The exponent of the square ratios for the step coefficients of the gases of a step** ([WL]
`lem:coefficients`(i), `prop:r-flat-part`, `eq:recover-step`): if the line gases satisfy the root
bound `C`, and the `𝐑`-line gases at an `𝐑`-step the root bound `C'`, and
`4 d (C + 𝟏_𝐑 C') < π`, then `d (S_μ + S_ν)` has imaginary part in `(-π, π)`. -/
theorem abs_im_axisSum_stepMass_lt_of_controlled {K K' KR KR' : Type*}
    (S : StepReferenceGases (Fin 4 × Bool) K K')
    {R : Option (StepReferenceGases (Fin 4 × Bool) KR KR')} {ε ε' : Fin 4 × Bool → ℕ → ℝ}
    {C C' : ℝ} (h : ∀ v, (S.line v).Controlled (ε v) 0 C)
    (hR : ∀ SR ∈ R, ∀ v, (SR.line v).Controlled (ε' v) 0 C') {d : ℕ}
    (hπ : d * (4 * (C + if R.isSome then C' else 0)) < Real.pi) (μ ν : Fin 4) :
    |((d : ℂ) * (axisSum (StepCoefficients.ofGases S R).stepMass μ +
      axisSum (StepCoefficients.ofGases S R).stepMass ν)).im| < Real.pi :=
  abs_im_axisSum_lt_of_bound
    (fun v ↦ StepCoefficients.norm_stepMass_ofGases_le S (h v) fun SR hSR ↦ hR SR hSR v) hπ μ ν

end LoopFunctional

end CoreLean.WilsonLoop
