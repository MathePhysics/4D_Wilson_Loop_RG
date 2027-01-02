module

public import CoreLean.WilsonLoop.Proof.RecoveryOfGases

/-!
# Recovery of the step factor from samples of one remainder

## Main definition

`LoopFunctional.HasFlatSamples` records the flat identities and bounds on the three families
of loops used in [WL] before `eq:recover-step`. The circuits, the squares and the refinements
of the given loop all use the same coefficients and the same remainder.

## Main statements

* `LoopFunctional.eventually_squareValue_eq_exp` passes from a factorisation on a fixed square
  to a formula for its value as the periods tend to infinity.
* `LoopFunctional.HasFlatSamples.exists_isFlatOnGrid_and_isFlatOnDilations` supplies both
  hypotheses of the recovery for a single ratio.

## Implementation notes

The square test first fixes the side and varies the cover. The Cauchy condition at that side
gives the inner limit by completeness. The remainder bound controls the decay of these limits
as the side tends to infinity. It alone would allow oscillation on the covers of a fixed square.

The square unit `d` and the torus period `p` are measured in traversals of the preceding step.
The square of side `(m + 1) d` stays fixed on tori of period `L ^ n * p`. On those same tori
the dilation test reads `X` at refinement factor `L ^ n`.

## References

[WL] `eq:exact-factorisation`, `lem:coefficients`, `def:step-factor`, `thm:flat-part`,
`eq:flat-remainder`, `prop:r-flat-part`, `eq:r-flat-remainder` and `eq:recover-step`.
-/

public section

open Filter

namespace CoreLean.WilsonLoop.LoopFunctional

/-- The samples of a ratio `D` used in [WL] `eq:recover-step` for a loop `X` of period `p`.
The following data for a ratio of the construction are assumed here.

* The mass and corner coefficients are those of some gases, which are not identified with the
  gases of the step (`def:step-factor`). Only the resulting bound of the masses is used: every
  `ζ` is of this form. The control of the ordinary and optional operation line gases is
  expected from `prop:torus-consistency`, `lem:root-bound` and `eq:operation-root`. The two
  strict bounds for the principal logarithms are the smallness conditions before
  `eq:recover-step`.
* The exponential identities are expected from `eq:exact-factorisation`, `thm:flat-part` and
  `prop:r-flat-part`, and the estimates from `eq:flat-remainder` and `eq:r-flat-remainder`.
  Here `t` is the step amplitude, `M` represents the product `M R_j` and `e` is the operation
  amplitude. Only the winding circuits, sufficiently large squares of side `(m + 1) d` on
  sufficiently large covers, and sufficiently fine refinements of `X` are tested.
* The Cauchy condition on each such square is a separate assumption, expected from
  `prop:torus-consistency`(ii) and the comparison in the proof of `prop:r-flat-part`.

The group and cluster types range over `Type`, allowing in particular countably many
clusters. Both coefficients are specified before choosing the gases and the remainder. -/
@[expose]
def HasFlatSamples (D : LoopFunctional) (L d p : ℕ) [NeZero p]
    (a : Fin 4 × Bool → ℂ) (ζ : Fin 4 × Bool → Fin 4 × Bool → ℂ) (X : Loop p) : Prop :=
  ∃ (I I' J J' : Type) (S : StepReferenceGases.{0} (Fin 4 × Bool) I I')
    (R : Option (StepReferenceGases.{0} (Fin 4 × Bool) J J'))
    (ε ε' : Fin 4 × Bool → ℕ → ℝ) (C C' : ℝ)
    (E : LoopFunctional) (c : StepRemainderConstants) (t M e : ℝ),
    a = (StepCoefficients.ofGases S R).stepMass ∧
    ζ = (StepCoefficients.ofGases S R).stepCorner ∧
    (∀ v, (S.line v).Controlled (ε v) 0 C) ∧
    (∀ SR ∈ R, ∀ v, (SR.line v).Controlled (ε' v) 0 C') ∧
    d * (4 * (C + if R.isSome then C' else 0)) < Real.pi ∧
    0 ≤ t ∧ 0 < M ∧ 0 ≤ e ∧
    4 * c.CEK * t / c.cET + 12 * L * c.CZ * t / c.cZ + 12 * c.CER * M ^ 2 * e / c.cER <
      Real.pi / (L + 1) ∧
    (∀ μ m, ∀ h : 3 ≤ L ^ m * p, D (L ^ m * p) (Loop.axis μ _ h) =
      Complex.exp (flatExponent a ζ (Loop.axis μ _ h) + E (L ^ m * p) (Loop.axis μ _ h)) ∧
      ‖E (L ^ m * p) (Loop.axis μ _ h)‖ ≤
        (Loop.axis μ _ h).flatRemainderBound L (c.CEK * t) (3 * c.CZ * t) (c.CER * M * e)
          M c.cET c.cZ c.cER) ∧
    (∀ μ ν : Fin 4, ∀ h : μ ≠ ν, ∀ᶠ m : ℕ in atTop,
      CauchySeq (fun n : ℕ ↦ E.squareValue μ ν ((m + 1) * d) (L ^ n * p)) ∧
      ∀ᶠ n : ℕ in atTop, ∀ hs : 0 < (m + 1) * d, ∀ hf : (m + 1) * d < L ^ n * p,
        D (L ^ n * p) (Loop.square μ ν h _ hs hf) = Complex.exp
          (flatExponent a ζ (Loop.square μ ν h _ hs hf) +
            E (L ^ n * p) (Loop.square μ ν h _ hs hf)) ∧
        ‖E (L ^ n * p) (Loop.square μ ν h _ hs hf)‖ ≤
          (Loop.square μ ν h _ hs hf).flatRemainderBound L (c.CEK * t) (3 * c.CZ * t)
            (c.CER * M * e) M c.cET c.cZ c.cER) ∧
    ∀ᶠ n : ℕ in atTop, ∀ h : 0 < L ^ n,
      D (L ^ n * p) (X.refine (L ^ n) h) = Complex.exp
        (flatExponent a ζ (X.refine (L ^ n) h) + E (L ^ n * p) (X.refine (L ^ n) h)) ∧
      ‖E (L ^ n * p) (X.refine (L ^ n) h)‖ ≤
        (X.refine (L ^ n) h).flatRemainderBound L (c.CEK * t) (3 * c.CZ * t) (c.CER * M * e)
          M c.cET c.cZ c.cER

/-- For the square comparison in [WL] `eq:recover-step`, a fixed positive side fits eventually
along any sequence of periods tending to infinity. The exponential identity on the squares
that fit is assumed here (expected from `eq:exact-factorisation`, `thm:flat-part` and
`prop:r-flat-part`). The exponent then contains the four corner terms and the side times the
sum of the two axis coefficients, in addition to the remainder. -/
theorem eventually_squareValue_eq_exp {D E : LoopFunctional} {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) {μ ν : Fin 4} (h : μ ≠ ν) {s : ℕ} (hs : 0 < s)
    {a : Fin 4 × Bool → ℂ} {ζ : Fin 4 × Bool → Fin 4 × Bool → ℂ}
    (heq : ∀ᶠ n in atTop, ∀ hf : s < N n, D (N n) (Loop.square μ ν h s hs hf) =
      Complex.exp (flatExponent a ζ (Loop.square μ ν h s hs hf) +
        E (N n) (Loop.square μ ν h s hs hf))) :
    ∀ᶠ n in atTop, D.squareValue μ ν s (N n) = Complex.exp
      (s * (axisSum a μ + axisSum a ν) + squareCorner ζ μ ν + E.squareValue μ ν s (N n)) := by
  filter_upwards [hN.eventually_gt_atTop s, heq] with n hf hn
  rw [squareValue_of D h hs hf, squareValue_of E h hs hf, hn hf, flatExponent_square]

/-- **The two recovery hypotheses from one remainder** ([WL] `eq:recover-step`).
Assuming `HasFlatSamples` for the ratio, the grid and the dilations of `X` admit a common
remainder. The grid estimate uses the gas representation of the mass. The corner coefficient
already occurs in the sampled exponents, so its gas representation is retained in the data
without entering the estimate. -/
theorem HasFlatSamples.exists_isFlatOnGrid_and_isFlatOnDilations {D : LoopFunctional}
    {L d p : ℕ} [NeZero L] [NeZero p] {a : Fin 4 × Bool → ℂ}
    {ζ : Fin 4 × Bool → Fin 4 × Bool → ℂ} {X : Loop p}
    (h : D.HasFlatSamples L d p a ζ X) (hL : 2 ≤ L) (hd : 0 < d) :
    ∃ E : LoopFunctional, D.IsFlatOnGrid L d p a ζ E ∧ D.IsFlatOnDilations L p a ζ E X := by
  obtain ⟨I, I', J, J', S, R, h⟩ := h
  obtain ⟨ε, ε', C, C', E, c, t, M, e, h⟩ := h
  obtain ⟨ha, _, hs, hR, hπ, h⟩ := h
  obtain ⟨ht, hM, he, hc, haxis, hsq, hrefine⟩ := h
  refine ⟨E, ?_, ?_⟩
  · refine isFlatOnGrid_of_gases hL hd (NeZero.pos p) S hs hR hπ ha ht hM he hc
      ⟨fun μ m h ↦ (haxis μ m h).1, fun μ m h ↦ (haxis μ m h).2, ?_⟩
    intro μ ν hμν
    specialize hsq μ ν hμν
    refine ⟨fun m n ↦ E.squareValue μ ν ((m + 1) * d) (L ^ n * p), ?_, ?_, ?_⟩
    · filter_upwards [hsq] with m hm using cauchySeq_tendsto_of_complete hm.1
    · have hcover : Tendsto (fun n : ℕ ↦ L ^ n * p) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt hL).atTop_mul_const' (NeZero.pos p)
      filter_upwards [hsq] with m hm
      have hside := Nat.mul_pos (Nat.succ_pos m) hd
      apply eventually_squareValue_eq_exp hcover hμν hside
      filter_upwards [hm.2] with n hn hf using (hn hside hf).1
    · filter_upwards [hsq] with m hm
      filter_upwards [hm.2] with n hn hs hf
      rw [squareValue_of E hμν hs hf]
      exact (hn hs hf).2
  · exact isFlatOnDilations_of_flatRemainder hL D E X a ζ hM c.cET_pos c.cZ_pos c.cER_pos
      (hrefine.mono fun _ hn h ↦ (hn h).1) (hrefine.mono fun _ hn h ↦ (hn h).2)

end CoreLean.WilsonLoop.LoopFunctional
