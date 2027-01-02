module

public import CoreLean.WilsonLoop.Proof.RecoveredStepFactor

/-!
# The loops sampled by the recovery of the step factor — [WL] `eq:recover-step`

The recovery of the step factor in [WL] (the paragraph "Recovery of the step factor" before
`eq:recover-step`, `LoopFunctional.recoveredStepFactor`) reads the ratios `D` of consecutive words
on three kinds of test loops only: the squares of sides `(m + 1) d` in the coordinate planes of the
covers `L^c T`, the straight circuits of the dilated tori `L^m T`, and the dilations `L^m C` of the
loop.  The proof of [WL] `prop:reflection-normalisation` applies `eq:flat-value-symmetries` to
these loops and to no others.

## Main definitions

* `LoopFunctional.IsRecoveryLoop`: the test loops of the recovery of the step factor of `C`.

## Main statements

* `LoopFunctional.recoveredStepFactor_congr`: two functions of the loops which agree on the test
  loops of the recovery of the step factor of `C` recover the same step factor of `C`.

## Implementation notes

The congruence holds for every `d`, also for `d = 0`: the values on squares which do not fit in
the torus, or which have a non-positive side or two equal axes, are `0` for every function
(`LoopFunctional.squareValue`), and similarly for the circuits of tori with fewer than three sites
per side (`LoopFunctional.circuitValue`).

## References

* [WL] `eq:recover-step` and the paragraph before it, `prop:reflection-normalisation` (its proof),
  `eq:flat-value-symmetries`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop.LoopFunctional

/-- **The loops sampled by the recovery of the step factor of `C`** ([WL] `eq:recover-step` and
the paragraph before it), for the dilation factor `L` and the unit side `d` of the squares, `C`
being a loop on the torus `T` with `p` sites per side:
* `square`: the squares of sides `(m + 1) d` in the plane of two distinct axes, on the cover `L^c T`
  (`Loop.square`), for every `m` and `c` for which they fit in that torus;
* `axis`: the straight circuits of orientation `+μ` of the dilated tori `L^m T` (`Loop.axis`), with
  at least three sites per side;
* `dilate`: the dilations `L^m C` of the loop and its torus (`Loop.refine`).

These are the "required squares … and straight circuits" and the "dilation of a loop and its
torus" of the proof of `prop:reflection-normalisation`. -/
inductive IsRecoveryLoop (L d : ℕ) [NeZero L] {p : ℕ} [NeZero p] (C : Loop p) :
    (n : ℕ) → Loop n → Prop
  | square (μ ν : Fin 4) (h : μ ≠ ν) (m c : ℕ) (hs : 0 < (m + 1) * d)
      (hsn : (m + 1) * d < L ^ c * p) :
      IsRecoveryLoop L d C (L ^ c * p) (Loop.square μ ν h ((m + 1) * d) hs hsn)
  | axis (μ : Fin 4) (m : ℕ) (h : 3 ≤ L ^ m * p) :
      IsRecoveryLoop L d C (L ^ m * p) (Loop.axis μ (L ^ m * p) h)
  | dilate (m : ℕ) :
      IsRecoveryLoop L d C (L ^ m * p)
        (C.refine (L ^ m) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) m))

variable {D D' : LoopFunctional} {L d p : ℕ} [NeZero L] [NeZero p] {C : Loop p}

/-! ### Congruence -/

section Congruence

variable (h : ∀ n (C' : Loop n), IsRecoveryLoop L d C n C' → D n C' = D' n C')
include h

/-- The values on the squares of sides `(m + 1) d` of the covers `L^c T` agree. -/
private theorem squareValue_congr (μ ν : Fin 4) (m c : ℕ) :
    D.squareValue μ ν ((m + 1) * d) (L ^ c * p) = D'.squareValue μ ν ((m + 1) * d) (L ^ c * p) := by
  by_cases hs : μ ≠ ν ∧ 0 < (m + 1) * d ∧ (m + 1) * d < L ^ c * p
  · rw [squareValue_of _ hs.1 hs.2.1 hs.2.2, squareValue_of _ hs.1 hs.2.1 hs.2.2]
    exact h _ _ (.square μ ν hs.1 m c hs.2.1 hs.2.2)
  · rw [squareValue, squareValue, dite_eq_right hs, dite_eq_right hs]

/-- The recovered `S_μ + S_ν` agree. -/
private theorem planeExponent_congr (μ ν : Fin 4) :
    D.planeExponent L d p μ ν = D'.planeExponent L d p μ ν := by
  have hr (m c : ℕ) : D.squareRatio L d p μ ν m c = D'.squareRatio L d p μ ν m c :=
    congrArg₂ (· / ·) (squareValue_congr h μ ν (m + 1) c) (squareValue_congr h μ ν m c)
  simp only [planeExponent, hr]

/-- The values on the circuits of the dilated tori agree. -/
private theorem circuitValue_congr (μ : Fin 4) (m : ℕ) :
    D.circuitValue L p μ m = D'.circuitValue L p μ m := by
  by_cases hm : 3 ≤ L ^ m * p
  · rw [circuitValue_of _ _ _ μ hm, circuitValue_of _ _ _ μ hm]
    exact h _ _ (.axis μ m hm)
  · rw [circuitValue, circuitValue, dite_eq_right hm, dite_eq_right hm]

/-- The recovered `e^{A(C)}` agree. -/
private theorem lineFactor_congr : D.lineFactor L d p C = D'.lineFactor L d p C := by
  simp only [lineFactor, axisExponent, circuitFactor, planeExponent_congr h,
    circuitValue_congr h]

/-- **The recovered step factor sees only the recovery's test loops** ([WL] `eq:recover-step`):
two functions of the loops which agree on the squares, circuits and dilations sampled by the
recovery of the step factor of `C` (`IsRecoveryLoop`) recover the same step factor of `C`. -/
theorem recoveredStepFactor_congr :
    D.recoveredStepFactor L d p C = D'.recoveredStepFactor L d p C := by
  simp only [recoveredStepFactor, lineFactor_congr h, h _ _ (.dilate _)]

end Congruence

end CoreLean.WilsonLoop.LoopFunctional
