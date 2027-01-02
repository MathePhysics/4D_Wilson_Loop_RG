module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecificLimits.Telescoping
public import CoreLean.WilsonLoop.Proof.ElementaryLoops
public import CoreLean.WilsonLoop.Proof.StepFactor

/-!
# The recovery of the step factor from the words — [WL] `eq:recover-step`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, the paragraph "Recovery of
the step factor" before `eq:recover-step`) shows that the step factor `κ_j(C, χ)` of
`def:step-factor` is determined by the conditional words of the construction.  For one loop `C` on
a torus `T` let `D(C, T)` be the ratio of the conditional words of the orders `j` and `j - 1` on
the flat trivial label.  By `eq:exact-factorisation`, `thm:flat-part` and `prop:r-flat-part`,

`D(C, T) = exp (A(C) + B(C) + E(C, T))`,  `A(C) = Σ_v N_v(C) a_v`,
`B(C) = Σ_{c ∈ 𝒦(C)} ζ_{v_c,w_c}`,

with the coefficient `a_v` per traversal, the coefficient `ζ_{v,w}` per corner and a remainder `E`.
The recovery reads `exp (A + B)` off the ratios:

1. **Squares.**  For perpendicular axes `μ, ν` the ratio of the ratios on the squares of sides
   `(m + 1) d` and `m d` tends, as the clearance and `m` tend to infinity, to `exp (d (S_μ + S_ν))`
   with `S_μ = a_{+μ} + a_{-μ}`; its principal logarithm is `d (S_μ + S_ν)`, because the exponent
   has modulus less than `π` at small coupling.  Three axes determine each `S_μ`.
2. **Circuits.**  On the straight loop of orientation `+μ` winding once around the torus dilated
   by `L^m`, with the ratio `D_m`,
   `e^{p a_{+μ}} = D_0 exp (Σ_{m ≥ 0} L^{-m-1} log (D_{m+1} / D_m^L))`.
3. **The line factor.**  Since `N_{+μ}(C) - N_{-μ}(C) = p w_μ(C)` (the winding), the `S_μ` and the
   `e^{p a_{+μ}}` determine `e^{A(C)}`.
4. **Dilation.**  `κ_j(C, χ) = e^{A(C)} lim_m D(L^m C, L^m T) (e^{A(C)})^{-L^m}`
   (`eq:recover-step`).

This file formalises the recovery for an arbitrary function `D` of the loops on every torus
(`LoopFunctional`): the objects of the four steps are defined with `limUnder` and the principal
`Complex.log` (`LoopFunctional.recoveredStepFactor`), and the recovery is **proved**: if `D` has the
exact factorisation with coefficients `a`, `ζ` and remainders with the properties used in [WL], on
the circuits of the torus and, in the limit of the covers, on the squares whose sides are large
multiples of `d` (`LoopFunctional.IsFlatOnGrid`), and along the dilations of the loop
(`LoopFunctional.IsFlatOnDilations`), then the recovered factor is `exp (A(C) + B(C))`
(`LoopFunctional.IsFlatOnGrid.recoveredStepFactor_eq`).  The factorisation on the squares of every
side (`LoopFunctional.IsFlatFactorisation`) is a special case.  For an RG
construction, `RGConstruction.HasRecoveredStepFactorsAt` says that its step factors on a loop are
those recovered from given word ratios `D`; it holds for the RG construction of step coefficients
whose word ratios factorise with them (`FlowData.hasRecoveredStepFactorsAt_rgConstructionOfSteps`).

## Main definitions

* `LoopFunctional`: a complex number `D(C, T)` for every loop `C` on every torus `T`;
  `LoopFunctional.consecutive w j`: the ratio of the words of the orders `j + 1` and `j`.
* `LoopFunctional.squareRatio`, `LoopFunctional.planeExponent`, `LoopFunctional.axisExponent`:
  the square ratios, `S_μ + S_ν` and `S_μ`.
* `LoopFunctional.circuitValue`, `LoopFunctional.circuitFactor`: `D_m` and `e^{p a_{+μ}}`.
* `LoopFunctional.lineFactor`, `LoopFunctional.recoveredStepFactor`: `e^{A(C)}` and `κ_j(C, χ)` of
  `eq:recover-step`.
* `LoopFunctional.flatExponent`, `LoopFunctional.flat`: `A(C) + B(C)` and the ratios `exp (A + B)`.
* `LoopFunctional.IsFlatFactorisation`, `LoopFunctional.IsFlatOnDilations`: the exact
  factorisation of the ratios on the squares and circuits of a torus and along the dilations of a
  loop, with the properties of the remainders which the recovery uses.
* `LoopFunctional.IsFlatOnGrid`: the weaker condition on the squares of sides `(m + 1) d`, `m`
  large, which the recovery samples; `LoopFunctional.IsFlatOnCircuits`: its part on the circuits.
* `RGConstruction.HasRecoveredStepFactorsAt`: the step factors of an RG construction on a loop are
  those recovered from given word ratios.

## Main statements

* `LoopFunctional.IsFlatOnGrid.tendsto_squareRatio`: the iterated limit of the square ratios is
  `exp (d (S_μ + S_ν))`; `LoopFunctional.IsFlatOnGrid.planeExponent_eq`,
  `LoopFunctional.IsFlatOnGrid.axisExponent_eq`: the recovered `S_μ + S_ν` and `S_μ`.
* `LoopFunctional.IsFlatOnCircuits.circuitFactor_eq`: the recovered `e^{p a_{+μ}}`.
* `LoopFunctional.IsFlatOnGrid.lineFactor_eq`: the recovered `e^{A(C)}`.
* `LoopFunctional.IsFlatOnGrid.recoveredStepFactor_eq`: **[WL] `eq:recover-step`**.
* `LoopFunctional.IsFlatFactorisation.isFlatOnGrid`: the factorisation on the squares of all sides
  gives that on the sampled squares; the recovery from it is
  `LoopFunctional.IsFlatFactorisation.recoveredStepFactor_eq`.
* `FlowData.hasRecoveredStepFactorsAt_of_isFlatOnGrid` recovers the step factors from sampled
  squares, circuits and dilations. `FlowData.hasRecoveredStepFactorsAt_rgConstructionOfSteps`
  is the special case of factorisation on squares of all sides.
* `LoopFunctional.isFlatFactorisation_flat`, `LoopFunctional.isFlatOnDilations_flat`: the
  predicates are not vacuous.

## Implementation notes

* **The ratios are an argument.**  [WL] takes `D` from the conditional words of the run on the
  flat trivial label `ℓ₀` at its reference data.  The recovery here holds for any `D`;
  `ParameterConstants.ChainRun.wordRatio` (`Proof/ConditionalWord.lean`) is the ratio of the run,
  and `RGConstruction.HasRunRecoveredStepFactorsAt` the predicate with the ratios and the units
  pinned to the run's.
* **What the recovery determines.**  It determines `κ_j(C, χ)` loop by loop, not the coefficients:
  `a_{+μ}` is determined only modulo `2πi / p` by the ratios on the torus of period `p`, and adding
  `φ(w) - φ(v)` to `ζ_{v,w}` does not change `B(C)` on any closed loop (the corners of a closed loop
  telescope).  So `RGConstruction.HasRecoveredStepFactorsAt` constrains an RG construction through
  its step factors, loop by loop: [WL] asserts the factorisation, hence the recovery, for the loops
  of the ensembles of `thm:main`.  It constrains the run only once the words and the units are
  pinned to those of [WL].
* **What the source defines.**  [WL] defines the coefficients explicitly, from the line and
  bent-path gases of the trivial term (`eq:line-coefficient`, `eq:corner-coefficient`, and
  `eq:r-coefficients` at an `𝐑`-step); `eq:recover-step` is a consequence of that definition, not
  the definition.  The recovery fixes the step factor `κ_j(C, χ)` exactly, which is all that the
  normalisation (`RGConstruction.normalisation`) uses, but it fixes the coefficients only up to
  `a_{±μ} ↦ a_{±μ} ± 2πik/p` and `ζ_{v,w} ↦ ζ_{v,w} + φ(w) - φ(v)`.
* **The limits.**  "Let `m` and the clearance tend to infinity" is taken as an iterated limit:
  first the clearance, along the covers `L^c T` of `T`, then `m`.  The squares have the sides
  `(m + 2) d` and `(m + 1) d`, so that both are loops for every `m ≥ 0`.  The three axes for `S_μ`
  are `μ`, `μ + 1`, `μ + 2`.  Outside the range of a definition (a square which does not fit in the
  torus, a circuit on a torus with fewer than three sites per side) the value is `0`.

## References

* [WL] `eq:exact-factorisation`, `thm:flat-part`, `prop:r-flat-part`, `def:step-factor`,
  `eq:step-factor`, `lem:coefficients`, `eq:recover-step` and the paragraph before it.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace CoreLean

namespace WilsonLoop

/-- **A function of the loops on every torus**: a complex number `D(C, T)` for every loop `C` on
the torus `T` with `n` sites per side.  The words of the construction and their ratios ([WL], the
paragraph before `eq:recover-step`) are such functions, the sites being those of the lattice of the
preceding step. -/
abbrev LoopFunctional : Type := (n : ℕ) → Loop n → ℂ

namespace LoopFunctional

/-- **The ratio of consecutive words**: `w_{j+1}(C, T) / w_j(C, T)`, for the words `w_j` of the
orders `j` ([WL], the paragraph before `eq:recover-step`, where the ratio of the orders `j` and
`j - 1` serves the step `j`; here the ratio `consecutive w j` serves the step `j + 1`). -/
def consecutive (w : ℕ → LoopFunctional) (j : ℕ) : LoopFunctional :=
  fun n C ↦ w (j + 1) n C / w j n C

variable (D : LoopFunctional) (L d p : ℕ)

/-! ### Squares -/

/-- The value of `D` on the square of side `s` in the plane of `μ, ν` on the torus with `n` sites
per side (`Loop.square`), and `0` if there is no such square. -/
def squareValue (μ ν : Fin 4) (s n : ℕ) : ℂ :=
  if h : μ ≠ ν ∧ 0 < s ∧ s < n then D n (Loop.square μ ν h.1 s h.2.1 h.2.2) else 0

/-- The value on a square which fits in the torus is the value of `D` on it. -/
theorem squareValue_of {μ ν : Fin 4} (h : μ ≠ ν) {s n : ℕ} (hs : 0 < s) (hsn : s < n) :
    D.squareValue μ ν s n = D n (Loop.square μ ν h s hs hsn) :=
  dite_eq_left (⟨h, hs, hsn⟩ : μ ≠ ν ∧ 0 < s ∧ s < n)

/-- **The square ratio** `D(C_{(m+2)d}) / D(C_{(m+1)d})` of the squares of sides `(m + 2) d` and
`(m + 1) d` in the plane of `μ, ν`, on the cover `L^c T` of the torus `T` with `p` sites per side
([WL], the paragraph before `eq:recover-step`). -/
def squareRatio (μ ν : Fin 4) (m c : ℕ) : ℂ :=
  D.squareValue μ ν ((m + 2) * d) (L ^ c * p) / D.squareValue μ ν ((m + 1) * d) (L ^ c * p)

/-- **The recovered `S_μ + S_ν`**: the principal logarithm of the limit of the square ratios, first
as the clearance and then as `m` tends to infinity, divided by `d`. -/
def planeExponent (μ ν : Fin 4) : ℂ :=
  Complex.log (limUnder atTop fun m ↦ limUnder atTop fun c ↦ D.squareRatio L d p μ ν m c) / d

/-- **The recovered `S_μ = a_{+μ} + a_{-μ}`**, from the three axes `μ, μ + 1, μ + 2`:
`((S_μ + S_{μ+1}) + (S_μ + S_{μ+2}) - (S_{μ+1} + S_{μ+2})) / 2`. -/
def axisExponent (μ : Fin 4) : ℂ :=
  (D.planeExponent L d p μ (μ + 1) + D.planeExponent L d p μ (μ + 2) -
    D.planeExponent L d p (μ + 1) (μ + 2)) / 2

/-! ### Circuits -/

/-- **The circuit ratio** `D_m`: the value of `D` on the straight loop of orientation `+μ` winding
once around the torus `L^m T` (`Loop.axis`), and `0` if that torus has fewer than three sites per
side. -/
def circuitValue (μ : Fin 4) (m : ℕ) : ℂ :=
  if h : 3 ≤ L ^ m * p then D (L ^ m * p) (Loop.axis μ (L ^ m * p) h) else 0

/-- The value on a circuit of a torus with at least three sites per side is the value of `D` on
it. -/
theorem circuitValue_of (μ : Fin 4) {m : ℕ} (h : 3 ≤ L ^ m * p) :
    D.circuitValue L p μ m = D (L ^ m * p) (Loop.axis μ (L ^ m * p) h) :=
  dite_eq_left h

/-- **The recovered `e^{p a_{+μ}}`**:
`D_0 exp (Σ_{m ≥ 0} L^{-m-1} log (D_{m+1} / D_m^L))`. -/
def circuitFactor (μ : Fin 4) : ℂ :=
  D.circuitValue L p μ 0 * Complex.exp (∑' m : ℕ, ((L : ℂ) ^ (m + 1))⁻¹ *
    Complex.log (D.circuitValue L p μ (m + 1) / D.circuitValue L p μ m ^ L))

/-! ### The step factor -/

/-- **The recovered `e^{A(C)}`** of a loop on the torus with `p` sites per side:
`∏_μ exp (N_{-μ}(C) S_μ) (e^{p a_{+μ}})^{w_μ(C)}`, with the winding `w(C)`, since
`N_{+μ}(C) - N_{-μ}(C) = p w_μ(C)`. -/
def lineFactor (C : Loop p) : ℂ :=
  ∏ μ : Fin 4, Complex.exp (C.orients.count (μ, false) * D.axisExponent L d p μ) *
    D.circuitFactor L p μ ^ C.winding μ

/-- **The recovered step factor** ([WL] `eq:recover-step`):
`κ(C) = e^{A(C)} lim_m D(L^m C, L^m T) (e^{A(C)})^{-L^m}`, the loop and the torus dilated by `L^m`
(`Loop.refine`). -/
def recoveredStepFactor [NeZero L] [NeZero p] (C : Loop p) : ℂ :=
  D.lineFactor L d p C * limUnder atTop fun m ↦
    D (L ^ m * p) (C.refine (L ^ m) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) m)) *
      D.lineFactor L d p C ^ (-(L ^ m : ℤ))

/-! ### The exact factorisation -/

/-- **The flat exponent** `A(C) + B(C) = Σ_v N_v(C) a_v + Σ_{c ∈ 𝒦(C)} ζ_{v_c,w_c}` of a loop for
the coefficients `a` per traversal and `ζ` per corner ([WL] `eq:step-factor`,
`eq:exact-factorisation`). -/
def flatExponent (a : Fin 4 × Bool → ℂ) (ζ : Fin 4 × Bool → Fin 4 × Bool → ℂ) {n : ℕ}
    (C : Loop n) : ℂ :=
  (C.orients.map a).sum + (C.corners.map fun c ↦ ζ c.1 c.2).sum

/-- **The flat ratios** `exp (A(C) + B(C))`, without remainder. -/
def flat (a : Fin 4 × Bool → ℂ) (ζ : Fin 4 × Bool → Fin 4 × Bool → ℂ) : LoopFunctional :=
  fun _ C ↦ Complex.exp (flatExponent a ζ C)

/-- `S_μ = a_{+μ} + a_{-μ}`: the coefficient per traversal summed over the two orientations of
the axis `μ`. -/
def axisSum (a : Fin 4 × Bool → ℂ) (μ : Fin 4) : ℂ := a (μ, true) + a (μ, false)

/-- The corner exponent of the square in the plane of `μ, ν`:
`ζ_{+μ,+ν} + ζ_{+ν,-μ} + ζ_{-μ,-ν} + ζ_{-ν,+μ}`. -/
def squareCorner (ζ : Fin 4 × Bool → Fin 4 × Bool → ℂ) (μ ν : Fin 4) : ℂ :=
  ζ (μ, true) (ν, true) + ζ (ν, true) (μ, false) + ζ (μ, false) (ν, false) +
    ζ (ν, false) (μ, true)

/-- The flat exponent of the square of side `s`: `s (S_μ + S_ν)` and its four corners. -/
theorem flatExponent_square (a : Fin 4 × Bool → ℂ) (ζ : Fin 4 × Bool → Fin 4 × Bool → ℂ)
    {μ ν : Fin 4} (h : μ ≠ ν) {s n : ℕ} (hs : 0 < s) (hsn : s < n) :
    flatExponent a ζ (Loop.square μ ν h s hs hsn) =
      s * (axisSum a μ + axisSum a ν) + squareCorner ζ μ ν := by
  rw [flatExponent, Loop.sum_map_orients_square, Loop.corners_square, nsmul_eq_mul]
  simp only [axisSum, squareCorner, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- The flat exponent of the axis circuit on the torus with `n` sites per side: `n a_{+μ}`. -/
theorem flatExponent_axis (a : Fin 4 × Bool → ℂ) (ζ : Fin 4 × Bool → Fin 4 × Bool → ℂ)
    (μ : Fin 4) {n : ℕ} (hn : 3 ≤ n) : flatExponent a ζ (Loop.axis μ n hn) = n * a (μ, true) := by
  simp [flatExponent, Loop.sum_map_orients_axis, Loop.corners_axis]

/-- The flat exponent of a loop read on a finer lattice: `r A(C) + B(C)`. -/
theorem flatExponent_refine (a : Fin 4 × Bool → ℂ) (ζ : Fin 4 × Bool → Fin 4 × Bool → ℂ) {n : ℕ}
    [NeZero n] (C : Loop n) {r : ℕ} (hr : 0 < r) :
    flatExponent a ζ (C.refine r hr) =
      r * (C.orients.map a).sum + (C.corners.map fun c ↦ ζ c.1 c.2).sum := by
  rw [flatExponent, Loop.sum_map_orients_refine, Loop.corners_refine, nsmul_eq_mul]

/-- **The factorisation on the circuits of the dilated tori** ([WL] `eq:exact-factorisation`,
`thm:flat-part`, and the paragraph before `eq:recover-step`): the two conditions on the straight
winding loops which the recovery of `e^{p a_{+μ}}` uses, with the coefficients `a` per traversal
and `ζ` per corner and the remainders `E`.  They do not involve the unit of the squares.  Both are
assumed here and shared by `IsFlatFactorisation` and `IsFlatOnGrid`. -/
structure IsFlatOnCircuits (a : Fin 4 × Bool → ℂ) (ζ : Fin 4 × Bool → Fin 4 × Bool → ℂ)
    (E : LoopFunctional) : Prop where
  /-- `D = exp (A + E)` on the circuits of the dilated tori. -/
  eq_exp_axis : ∀ (μ : Fin 4) (m : ℕ) (h : 3 ≤ L ^ m * p), D (L ^ m * p) (Loop.axis μ _ h) =
    Complex.exp (flatExponent a ζ (Loop.axis μ _ h) + E (L ^ m * p) (Loop.axis μ _ h))
  /-- The remainders of the circuits are below `π / (L + 1)`. -/
  norm_circuitValue_lt : ∀ μ m, ‖E.circuitValue L p μ m‖ < Real.pi / (L + 1)

/-- **The exact factorisation of the word ratios on the squares and circuits of a torus** ([WL]
`eq:exact-factorisation`, `thm:flat-part`, `prop:r-flat-part`, `lem:coefficients`, and the
paragraph before `eq:recover-step`), with the properties of the remainders which the recovery uses,
for the torus `T` with `p` sites per side, the blocking factor `L` and the unit `d` of the squares:
with the coefficients `a` per traversal and `ζ` per corner and the remainders `E`,

* `D(C, T') = exp (A(C) + B(C) + E(C, T'))` on the squares of the covers `T' = L^c T` with `c`
  large, the torus conditions comparing the square with the periods, and on the circuits of the
  dilated tori `L^m T`;
* on the square of side `s` in a coordinate plane the remainder has a limit along the covers
  `L^c T` (the clearance tends to infinity), and this limit tends to `0` with `s`.  The limit
  exists by `prop:torus-consistency`(ii) (the weights of the gas converge along the covers,
  `eq:torus-limit`); its decay in `s` is the bound `eq:flat-remainder`,
  `|E| ≤ C 𝔞 (P + |𝒦|) e^{-2 c r(C)} + 3 C̄_Z 𝔞 P e^{-c^Z ι_T}`, which by itself gives only a
  bound, not the limit;
* the exponent `d (S_μ + S_ν)` of the square ratios has imaginary part in `(-π, π)` ("the exponent
  has modulus less than `π` at small coupling");
* the remainders `E_m` of the circuits satisfy `|E_m| < π / (L + 1)`.

The fields are assumed hypotheses: for the words of the construction they are to be discharged
from `thm:flat-part`, `prop:r-flat-part`, `prop:torus-consistency`(ii) and `lem:coefficients`
(the square and circuit limits exist and the principal logarithms are well defined at small
coupling).  The factorisation along the dilations of a loop is
`LoopFunctional.IsFlatOnDilations`. -/
structure IsFlatFactorisation (a : Fin 4 × Bool → ℂ) (ζ : Fin 4 × Bool → Fin 4 × Bool → ℂ)
    (E : LoopFunctional) : Prop extends D.IsFlatOnCircuits L p a ζ E where
  /-- `D = exp (A + B + E)` on the squares of the large covers. -/
  eventually_eq_exp_square : ∀ (μ ν : Fin 4) (h : μ ≠ ν) (s : ℕ) (hs : 0 < s),
    ∀ᶠ c in atTop, ∀ hsn : s < L ^ c * p, D (L ^ c * p) (Loop.square μ ν h s hs hsn) =
      Complex.exp (flatExponent a ζ (Loop.square μ ν h s hs hsn) +
        E (L ^ c * p) (Loop.square μ ν h s hs hsn))
  /-- The remainders of the squares tend to a limit with the clearance (`prop:torus-consistency`
  (ii), `eq:torus-limit`), which tends to `0` with the side (`eq:flat-remainder`).  An assumed
  hypothesis, to be discharged for the words of the construction. -/
  tendsto_square : ∀ μ ν : Fin 4, μ ≠ ν → ∃ e : ℕ → ℂ,
    (∀ s, 0 < s → Tendsto (fun c ↦ E.squareValue μ ν s (L ^ c * p)) atTop (𝓝 (e s))) ∧
      Tendsto e atTop (𝓝 0)
  /-- The exponent of the square ratios is below `π` in modulus of its imaginary part. -/
  abs_im_lt : ∀ μ ν : Fin 4, μ ≠ ν → |((d : ℂ) * (axisSum a μ + axisSum a ν)).im| < Real.pi

/-- **The factorisation on the squares which the recovery samples** ([WL], the paragraph before
`eq:recover-step`): the recovery compares "squares of sides `(m+1)d` and `md` on a common large
cover", so only the squares whose sides are positive multiples of the unit `d` enter, and only for
large multiples.  For the torus with `p` sites per side, the blocking factor `L`, the coefficients
`a` per traversal and `ζ` per corner and the remainders `E` of the circuits,

* in every coordinate plane there are errors `e m`, tending to `0`, such that for `m` large the
  value of `D` on the square of side `(m + 1) d` tends along the covers `L^c T` to
  `exp ((m + 1) d (S_μ + S_ν) + B + e m)`, with the corners `B` of the square;
* the conditions on the circuits and on the exponent `d (S_μ + S_ν)` are those of
  `LoopFunctional.IsFlatFactorisation`.

The first condition concerns the limits of `D` alone: the errors `e` are not related to `E`.  It
follows from the factorisation on the squares of all positive sides
(`LoopFunctional.IsFlatFactorisation.isFlatOnGrid`).  The fields are assumed hypotheses, expected
for the words of the construction from `thm:flat-part`, `prop:r-flat-part`,
`prop:torus-consistency`(ii) and `lem:coefficients`. -/
structure IsFlatOnGrid (a : Fin 4 × Bool → ℂ) (ζ : Fin 4 × Bool → Fin 4 × Bool → ℂ)
    (E : LoopFunctional) : Prop extends D.IsFlatOnCircuits L p a ζ E where
  /-- The values on the squares of sides `(m + 1) d`, `m` large, converge along the covers to
  `exp ((m + 1) d (S_μ + S_ν) + B + e m)`, with errors `e m` which tend to `0`. -/
  square : ∀ μ ν : Fin 4, μ ≠ ν → ∃ e : ℕ → ℂ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ m : ℕ in atTop, Tendsto (fun c : ℕ ↦ D.squareValue μ ν ((m + 1) * d) (L ^ c * p)) atTop
      (𝓝 (Complex.exp (↑((m + 1) * d) * (axisSum a μ + axisSum a ν) + squareCorner ζ μ ν + e m)))
  /-- The exponent of the square ratios is below `π` in modulus of its imaginary part. -/
  abs_im_lt : ∀ μ ν : Fin 4, μ ≠ ν → |((d : ℂ) * (axisSum a μ + axisSum a ν)).im| < Real.pi

/-- **The exact factorisation along the dilations of a loop** ([WL] `eq:exact-factorisation`,
`thm:flat-part`, `prop:r-flat-part`; the paragraph before `eq:recover-step`: "Dilation of both loop
and torus multiplies `A` by `L^m`, leaves `B` unchanged and sends the remainder to zero"): for `m`
large, `D(L^m C, L^m T) = exp (A(L^m C) + B(L^m C) + E(L^m C, L^m T))`, and the remainder tends to
`0`. -/
structure IsFlatOnDilations [NeZero L] [NeZero p] (a : Fin 4 × Bool → ℂ)
    (ζ : Fin 4 × Bool → Fin 4 × Bool → ℂ) (E : LoopFunctional) (C : Loop p) : Prop where
  /-- `D = exp (A + B + E)` on the dilated loops. -/
  eventually_eq_exp : ∀ᶠ m in atTop,
    D (L ^ m * p) (C.refine (L ^ m) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) m)) =
      Complex.exp
        (flatExponent a ζ (C.refine (L ^ m) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) m)) +
          E (L ^ m * p) (C.refine (L ^ m) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) m)))
  /-- The remainder of the dilated loops tends to `0`. -/
  tendsto : Tendsto
    (fun m ↦ E (L ^ m * p) (C.refine (L ^ m) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) m)))
      atTop (𝓝 0)

/-- **Non-vacuity of `IsFlatFactorisation`**: the flat ratios of coefficients whose square
exponents `d (S_μ + S_ν)` have imaginary parts in `(-π, π)` have the exact factorisation with the
remainder `0`. -/
theorem isFlatFactorisation_flat {a : Fin 4 × Bool → ℂ} {ζ : Fin 4 × Bool → Fin 4 × Bool → ℂ}
    (ha : ∀ μ ν : Fin 4, μ ≠ ν → |((d : ℂ) * (axisSum a μ + axisSum a ν)).im| < Real.pi) :
    (flat a ζ).IsFlatFactorisation L d p a ζ 0 where
  eventually_eq_exp_square _ _ _ _ _ := Eventually.of_forall fun _ _ ↦ by simp [flat]
  eq_exp_axis _ _ _ := by simp [flat]
  tendsto_square _ _ _ := ⟨0, fun _ _ ↦ by simp [squareValue], tendsto_const_nhds⟩
  abs_im_lt := ha
  norm_circuitValue_lt _ _ := by
    simp only [circuitValue]
    split_ifs <;> simp only [Pi.zero_apply, norm_zero] <;> positivity

/-- **Non-vacuity of `IsFlatOnDilations`**: the flat ratios factorise along the dilations of every
loop with the remainder `0`. -/
theorem isFlatOnDilations_flat [NeZero L] [NeZero p] (a : Fin 4 × Bool → ℂ)
    (ζ : Fin 4 × Bool → Fin 4 × Bool → ℂ) (C : Loop p) :
    (flat a ζ).IsFlatOnDilations L p a ζ 0 C where
  eventually_eq_exp := Eventually.of_forall fun _ ↦ by simp [flat]
  tendsto := tendsto_const_nhds

section Recovery

variable {D L d p} {a : Fin 4 × Bool → ℂ} {ζ : Fin 4 × Bool → Fin 4 × Bool → ℂ} {E : LoopFunctional}

/-- **The limit of a square ratio along the covers**: if the values of `D` on the squares of sides
`(m + 2) d` and `(m + 1) d` tend along the covers to `exp ((m + 2) d S + B + x₂)` and
`exp ((m + 1) d S + B + x₁)`, their ratio tends to `exp (d S + x₂ - x₁)`: the common term `B` (the
corners) cancels. -/
theorem tendsto_squareRatio_of_tendsto_squareValue {μ ν : Fin 4} {m : ℕ} {S B x₁ x₂ : ℂ}
    (h₂ : Tendsto (fun c : ℕ ↦ D.squareValue μ ν ((m + 2) * d) (L ^ c * p)) atTop
      (𝓝 (Complex.exp (↑((m + 2) * d) * S + B + x₂))))
    (h₁ : Tendsto (fun c : ℕ ↦ D.squareValue μ ν ((m + 1) * d) (L ^ c * p)) atTop
      (𝓝 (Complex.exp (↑((m + 1) * d) * S + B + x₁)))) :
    Tendsto (fun c ↦ D.squareRatio L d p μ ν m c) atTop (𝓝 (Complex.exp (d * S + x₂ - x₁))) := by
  have hx : (↑((m + 2) * d) * S + B + x₂) - (↑((m + 1) * d) * S + B + x₁) = d * S + x₂ - x₁ := by
    push_cast
    ring
  rw [← hx, Complex.exp_sub]
  exact h₂.div h₁ (Complex.exp_ne_zero _)

namespace IsFlatOnCircuits

variable (h : D.IsFlatOnCircuits L p a ζ E)
include h

/-- **The ratio on a circuit**: `D_m = exp (L^m p a_{+μ} + E_m)`. -/
theorem circuitValue_eq (hp : 3 ≤ p) (hL : 1 ≤ L) (μ : Fin 4) (m : ℕ) :
    D.circuitValue L p μ m =
      Complex.exp ((L : ℂ) ^ m * p * a (μ, true) + E.circuitValue L p μ m) := by
  have hc : 3 ≤ L ^ m * p := hp.trans (Nat.le_mul_of_pos_left _ (pow_pos hL m))
  rw [circuitValue_of _ _ _ _ hc, circuitValue_of _ _ _ _ hc, h.eq_exp_axis,
    flatExponent_axis]
  push_cast
  ring

/-- **The logarithms of the circuits**: `log (D_{m+1} / D_m^L) = E_{m+1} - L E_m`, because
`|E_{m+1} - L E_m| < π`. -/
theorem log_circuitValue_div (hp : 3 ≤ p) (hL : 1 ≤ L) (μ : Fin 4) (m : ℕ) :
    Complex.log (D.circuitValue L p μ (m + 1) / D.circuitValue L p μ m ^ L) =
      E.circuitValue L p μ (m + 1) - L * E.circuitValue L p μ m := by
  rw [h.circuitValue_eq hp hL, h.circuitValue_eq hp hL, ← Complex.exp_nat_mul, ← Complex.exp_sub]
  have hx : (L : ℂ) ^ (m + 1) * p * a (μ, true) + E.circuitValue L p μ (m + 1) -
      L * ((L : ℂ) ^ m * p * a (μ, true) + E.circuitValue L p μ m) =
      E.circuitValue L p μ (m + 1) - L * E.circuitValue L p μ m := by ring
  rw [hx]
  have hL' : (0 : ℝ) < L + 1 := by positivity
  have hn : ‖E.circuitValue L p μ (m + 1) - L * E.circuitValue L p μ m‖ < Real.pi := by
    calc _ ≤ ‖E.circuitValue L p μ (m + 1)‖ + L * ‖E.circuitValue L p μ m‖ := by
            refine (norm_sub_le _ _).trans_eq ?_
            rw [norm_mul, Complex.norm_natCast]
      _ < Real.pi / (L + 1) + L * (Real.pi / (L + 1)) := by
            gcongr
            · exact h.norm_circuitValue_lt μ (m + 1)
            · exact h.norm_circuitValue_lt μ m
      _ = Real.pi := by field_simp; ring
  have him := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt hn)
  exact Complex.log_exp him.1 him.2.le

/-- **[WL], the circuits**: the recovered `e^{p a_{+μ}}` is `exp (p a_{+μ})`: the series
`Σ_m L^{-m-1} (E_{m+1} - L E_m)` telescopes to `-E_0`. -/
theorem circuitFactor_eq (hp : 3 ≤ p) (hL : 2 ≤ L) (μ : Fin 4) :
    D.circuitFactor L p μ = Complex.exp (p * a (μ, true)) := by
  set e := E.circuitValue L p μ
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  have hterm : ∀ m : ℕ, ((L : ℂ) ^ (m + 1))⁻¹ *
      Complex.log (D.circuitValue L p μ (m + 1) / D.circuitValue L p μ m ^ L) =
      ((L : ℂ) ^ (m + 1))⁻¹ * e (m + 1) - ((L : ℂ) ^ m)⁻¹ * e m := by
    intro m
    rw [h.log_circuitValue_div hp (by omega), pow_succ, mul_sub, mul_inv,
      mul_assoc _ _ ((L : ℂ) * _), inv_mul_cancel_left₀ hL0]
  have hsum : HasSum (fun m : ℕ ↦ ((L : ℂ) ^ (m + 1))⁻¹ * e (m + 1) - ((L : ℂ) ^ m)⁻¹ * e m)
      (-(((L : ℂ) ^ 0)⁻¹ * e 0)) := by
    refine hasSum_sub_of_norm_le_geometric (g := fun m ↦ ((L : ℂ) ^ m)⁻¹ * e m) (C := Real.pi)
      (r := (L : ℝ)⁻¹) (by positivity) (inv_lt_one_of_one_lt₀ (by exact_mod_cast hL)) fun m ↦ ?_
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, inv_pow, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine (h.norm_circuitValue_lt μ m).le.trans (div_le_self Real.pi_pos.le ?_)
    linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  rw [circuitFactor, funext hterm, hsum.tsum_eq, h.circuitValue_eq hp (by omega),
    ← Complex.exp_add]
  congr 1
  simp only [pow_zero, one_mul, inv_one, e]
  ring

end IsFlatOnCircuits

namespace IsFlatOnGrid

-- Keep the qualified projection names as well as the inherited field notation.
@[inherit_doc IsFlatOnCircuits.eq_exp_axis]
theorem Projections.eq_exp_axis (self : D.IsFlatOnGrid L d p a ζ E) :
    type_of% self.toIsFlatOnCircuits.eq_exp_axis := self.toIsFlatOnCircuits.eq_exp_axis

@[inherit_doc IsFlatOnCircuits.norm_circuitValue_lt]
theorem Projections.norm_circuitValue_lt (self : D.IsFlatOnGrid L d p a ζ E) :
    type_of% self.toIsFlatOnCircuits.norm_circuitValue_lt :=
  self.toIsFlatOnCircuits.norm_circuitValue_lt

export Projections (eq_exp_axis norm_circuitValue_lt)

attribute [deprecated IsFlatOnCircuits.eq_exp_axis +typeChanged (since := "2027-01-01")]
  Projections.eq_exp_axis
attribute [deprecated IsFlatOnCircuits.norm_circuitValue_lt +typeChanged (since := "2027-01-01")]
  Projections.norm_circuitValue_lt

variable (h : D.IsFlatOnGrid L d p a ζ E)
include h

/-- The conditions on the circuits among those on the grid. -/
theorem isFlatOnCircuits : D.IsFlatOnCircuits L p a ζ E := h.toIsFlatOnCircuits

/-- **[WL], the square ratios**: the limit of the square ratios, first as the clearance and then as
`m` tends to infinity, is `exp (d (S_μ + S_ν))`.  For `m` large the squares of sides `(m + 2) d` and
`(m + 1) d` are compared on a common cover. -/
theorem tendsto_squareRatio {μ ν : Fin 4} (hμν : μ ≠ ν) :
    Tendsto (fun m ↦ limUnder atTop fun c ↦ D.squareRatio L d p μ ν m c) atTop
      (𝓝 (Complex.exp (d * (axisSum a μ + axisSum a ν)))) := by
  obtain ⟨e, he0, he⟩ := h.square μ ν hμν
  have hlim : ∀ᶠ m in atTop, Complex.exp (d * (axisSum a μ + axisSum a ν) + e (m + 1) - e m) =
      limUnder atTop fun c ↦ D.squareRatio L d p μ ν m c := by
    filter_upwards [he, (tendsto_add_atTop_nat 1).eventually he] with m h₁ h₂
    exact (tendsto_squareRatio_of_tendsto_squareValue h₂ h₁).limUnder_eq.symm
  refine Tendsto.congr' hlim ((Complex.continuous_exp.tendsto _).comp ?_)
  simpa using (((tendsto_const_nhds (x := (d : ℂ) * (axisSum a μ + axisSum a ν))).add
    (he0.comp (tendsto_add_atTop_nat 1))).sub he0)

/-- **The recovered `S_μ + S_ν`** is `S_μ + S_ν`: the principal logarithm of `exp (d (S_μ + S_ν))`
is `d (S_μ + S_ν)` because its imaginary part lies in `(-π, π)`. -/
theorem planeExponent_eq {μ ν : Fin 4} (hμν : μ ≠ ν) (hd : 0 < d) :
    D.planeExponent L d p μ ν = axisSum a μ + axisSum a ν := by
  have him := abs_lt.1 (h.abs_im_lt μ ν hμν)
  rw [planeExponent, (h.tendsto_squareRatio hμν).limUnder_eq,
    Complex.log_exp him.1 him.2.le, mul_div_cancel_left₀ _ (by exact_mod_cast hd.ne')]

/-- **Three axes determine each `S_μ`**: the recovered `S_μ` is `a_{+μ} + a_{-μ}`. -/
theorem axisExponent_eq (hd : 0 < d) (μ : Fin 4) :
    D.axisExponent L d p μ = axisSum a μ := by
  have h₁ : μ ≠ μ + 1 := by fin_cases μ <;> decide
  have h₂ : μ ≠ μ + 2 := by fin_cases μ <;> decide
  have h₃ : μ + 1 ≠ μ + 2 := by fin_cases μ <;> decide
  rw [axisExponent, h.planeExponent_eq h₁ hd, h.planeExponent_eq h₂ hd,
    h.planeExponent_eq h₃ hd]
  ring

/-- **[WL], the line factor**: the recovered `e^{A(C)}` is `exp (Σ_v N_v(C) a_v)`, since
`N_{+μ}(C) - N_{-μ}(C) = p w_μ(C)`. -/
theorem lineFactor_eq [NeZero p] (hp : 3 ≤ p) (hL : 2 ≤ L) (hd : 0 < d) (C : Loop p) :
    D.lineFactor L d p C = Complex.exp (C.orients.map a).sum := by
  simp only [lineFactor, h.axisExponent_eq hd, h.isFlatOnCircuits.circuitFactor_eq hp hL,
    ← Complex.exp_int_mul, ← Complex.exp_add, ← Complex.exp_sum]
  congr 1
  rw [Loop.sum_map_orients_eq_sum_count]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hw : (C.orients.count (μ, true) : ℂ) =
      C.orients.count (μ, false) + p * C.winding μ := by
    have := C.count_orients_sub_count μ
    rw [sub_eq_iff_eq_add'] at this
    exact_mod_cast this
  rw [nsmul_eq_mul, nsmul_eq_mul, hw, axisSum]
  ring

/-- **The dilated loops**: `D(L^m C, L^m T) (e^{A(C)})^{-L^m} = exp (B(C) + E(L^m C, L^m T))`
for `m` large, which tends to `exp B(C)`. -/
theorem tendsto_dilate_mul_lineFactor_zpow [NeZero L] [NeZero p] (hp : 3 ≤ p) (hL : 2 ≤ L)
    (hd : 0 < d) {C : Loop p} (hC : D.IsFlatOnDilations L p a ζ E C) :
    Tendsto (fun m ↦
      D (L ^ m * p) (C.refine (L ^ m) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) m)) *
        D.lineFactor L d p C ^ (-(L ^ m : ℤ))) atTop
      (𝓝 (Complex.exp (C.corners.map fun c ↦ ζ c.1 c.2).sum)) := by
  have heq : ∀ᶠ m in atTop,
      Complex.exp ((C.corners.map fun c ↦ ζ c.1 c.2).sum +
        E (L ^ m * p) (C.refine (L ^ m) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) m))) =
      D (L ^ m * p) (C.refine (L ^ m) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) m)) *
        D.lineFactor L d p C ^ (-(L ^ m : ℤ)) := by
    filter_upwards [hC.eventually_eq_exp] with m hm
    rw [hm, h.lineFactor_eq hp hL hd, ← Complex.exp_int_mul, ← Complex.exp_add,
      flatExponent_refine]
    congr 1
    push_cast
    ring
  refine Tendsto.congr' heq ?_
  have := (Complex.continuous_exp.tendsto _).comp
    ((tendsto_const_nhds (x := (C.corners.map fun c ↦ ζ c.1 c.2).sum)).add hC.tendsto)
  rw [add_zero] at this
  exact this

/-- **[WL] `eq:recover-step`**: if the word ratios factorise with the coefficients `a` per traversal
and `ζ` per corner on the circuits of the torus with `p ≥ 3` sites per side, in the limit of the
covers on its squares of sides `(m + 1) d` with `m` large (`LoopFunctional.IsFlatOnGrid`), and along
the dilations of a loop `C` of that torus, the step factor recovered from them is
`exp (A(C) + B(C)) = exp (Σ_v N_v(C) a_v + Σ_{c ∈ 𝒦(C)} ζ_{v_c,w_c})`. -/
theorem recoveredStepFactor_eq [NeZero L] [NeZero p] (hp : 3 ≤ p) (hL : 2 ≤ L) (hd : 0 < d)
    {C : Loop p} (hC : D.IsFlatOnDilations L p a ζ E C) :
    D.recoveredStepFactor L d p C = Complex.exp (flatExponent a ζ C) := by
  rw [recoveredStepFactor, (h.tendsto_dilate_mul_lineFactor_zpow hp hL hd hC).limUnder_eq,
    h.lineFactor_eq hp hL hd, ← Complex.exp_add, flatExponent]

end IsFlatOnGrid

namespace IsFlatFactorisation

-- Keep the qualified projection names as well as the inherited field notation.
@[inherit_doc IsFlatOnCircuits.eq_exp_axis]
theorem Projections.eq_exp_axis (self : D.IsFlatFactorisation L d p a ζ E) :
    type_of% self.toIsFlatOnCircuits.eq_exp_axis := self.toIsFlatOnCircuits.eq_exp_axis

@[inherit_doc IsFlatOnCircuits.norm_circuitValue_lt]
theorem Projections.norm_circuitValue_lt (self : D.IsFlatFactorisation L d p a ζ E) :
    type_of% self.toIsFlatOnCircuits.norm_circuitValue_lt :=
  self.toIsFlatOnCircuits.norm_circuitValue_lt

export Projections (eq_exp_axis norm_circuitValue_lt)

attribute [deprecated IsFlatOnCircuits.eq_exp_axis +typeChanged (since := "2027-01-01")]
  Projections.eq_exp_axis
attribute [deprecated IsFlatOnCircuits.norm_circuitValue_lt +typeChanged (since := "2027-01-01")]
  Projections.norm_circuitValue_lt

variable (h : D.IsFlatFactorisation L d p a ζ E)
include h

/-- **The ratio on a square** of side `s` on the large covers: `exp (s (S_μ + S_ν) + B + E)`, the
corners `B` not depending on `s`. -/
theorem eventually_squareValue_eq {μ ν : Fin 4} (hμν : μ ≠ ν) {s : ℕ} (hs : 0 < s) :
    ∀ᶠ c in atTop, s < L ^ c * p → D.squareValue μ ν s (L ^ c * p) = Complex.exp
      (s * (axisSum a μ + axisSum a ν) + squareCorner ζ μ ν + E.squareValue μ ν s (L ^ c * p)) := by
  filter_upwards [h.eventually_eq_exp_square μ ν hμν s hs] with c hc hsn
  rw [squareValue_of _ hμν hs hsn, squareValue_of _ hμν hs hsn, hc hsn,
    flatExponent_square _ _ hμν hs hsn]

/-- **The limit on a square along the covers**: the ratio on the square of side `s` tends to
`exp (s (S_μ + S_ν) + B + e)`, with the limit `e` of the remainders. -/
theorem tendsto_squareValue [NeZero p] {μ ν : Fin 4} (hμν : μ ≠ ν) (hL : 2 ≤ L) {s : ℕ}
    (hs : 0 < s) {e : ℂ}
    (he : Tendsto (fun c ↦ E.squareValue μ ν s (L ^ c * p)) atTop (𝓝 e)) :
    Tendsto (fun c ↦ D.squareValue μ ν s (L ^ c * p)) atTop
      (𝓝 (Complex.exp (s * (axisSum a μ + axisSum a ν) + squareCorner ζ μ ν + e))) := by
  have hfit : ∀ᶠ c in atTop, s < L ^ c * p := by
    filter_upwards [eventually_ge_atTop s] with c hc
    exact (hc.trans_lt (Nat.lt_pow_self (by omega))).trans_le
      (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne p)))
  refine Tendsto.congr' ?_ ((Complex.continuous_exp.tendsto _).comp (tendsto_const_nhds.add he))
  filter_upwards [hfit, h.eventually_squareValue_eq hμν hs] with c hc hD using (hD hc).symm

/-- **The factorisation on the squares of all sides gives that on the sampled squares**: the
errors are the limits of the remainders at the sides `(m + 1) d`. -/
theorem isFlatOnGrid [NeZero p] (hL : 2 ≤ L) (hd : 0 < d) : D.IsFlatOnGrid L d p a ζ E where
  square μ ν hμν := by
    obtain ⟨e, he, he0⟩ := h.tendsto_square μ ν hμν
    refine ⟨fun m ↦ e ((m + 1) * d), he0.comp (tendsto_atTop_mono (fun m ↦ ?_) tendsto_id),
      Eventually.of_forall fun m ↦ ?_⟩
    · exact (Nat.le_succ m).trans (Nat.le_mul_of_pos_right _ hd)
    · have hs : 0 < (m + 1) * d := by positivity
      exact h.tendsto_squareValue hμν hL hs (he _ hs)
  toIsFlatOnCircuits := h.toIsFlatOnCircuits
  abs_im_lt := h.abs_im_lt

/-- The conditions on the circuits among those of the factorisation. -/
theorem isFlatOnCircuits : D.IsFlatOnCircuits L p a ζ E := h.toIsFlatOnCircuits

/-- **The limit of the square ratios along the covers**: for fixed `m`, as the clearance tends to
infinity, the square ratio tends to `exp (d (S_μ + S_ν) + e((m+2)d) - e((m+1)d))`, with the limits
`e` of the remainders. -/
theorem tendsto_squareRatio_cover [NeZero p] {μ ν : Fin 4} (hμν : μ ≠ ν) (hL : 2 ≤ L)
    (hd : 0 < d) {e : ℕ → ℂ}
    (he : ∀ s, 0 < s → Tendsto (fun c ↦ E.squareValue μ ν s (L ^ c * p)) atTop (𝓝 (e s)))
    (m : ℕ) :
    Tendsto (fun c ↦ D.squareRatio L d p μ ν m c) atTop
      (𝓝 (Complex.exp (d * (axisSum a μ + axisSum a ν) + e ((m + 2) * d) - e ((m + 1) * d)))) :=
  tendsto_squareRatio_of_tendsto_squareValue
    (h.tendsto_squareValue hμν hL (by positivity) (he _ (by positivity)))
    (h.tendsto_squareValue hμν hL (by positivity) (he _ (by positivity)))

/-- **[WL], the square ratios**: the limit of the square ratios, first as the clearance and then as
`m` tends to infinity, is `exp (d (S_μ + S_ν))`. -/
theorem tendsto_squareRatio [NeZero p] {μ ν : Fin 4} (hμν : μ ≠ ν) (hL : 2 ≤ L) (hd : 0 < d) :
    Tendsto (fun m ↦ limUnder atTop fun c ↦ D.squareRatio L d p μ ν m c) atTop
      (𝓝 (Complex.exp (d * (axisSum a μ + axisSum a ν)))) :=
  (h.isFlatOnGrid hL hd).tendsto_squareRatio hμν

/-- **The recovered `S_μ + S_ν`** is `S_μ + S_ν`: the principal logarithm of `exp (d (S_μ + S_ν))`
is `d (S_μ + S_ν)` because its imaginary part lies in `(-π, π)`. -/
theorem planeExponent_eq [NeZero p] {μ ν : Fin 4} (hμν : μ ≠ ν) (hL : 2 ≤ L) (hd : 0 < d) :
    D.planeExponent L d p μ ν = axisSum a μ + axisSum a ν :=
  (h.isFlatOnGrid hL hd).planeExponent_eq hμν hd

/-- **Three axes determine each `S_μ`**: the recovered `S_μ` is `a_{+μ} + a_{-μ}`. -/
theorem axisExponent_eq [NeZero p] (hL : 2 ≤ L) (hd : 0 < d) (μ : Fin 4) :
    D.axisExponent L d p μ = axisSum a μ :=
  (h.isFlatOnGrid hL hd).axisExponent_eq hd μ

/-- **The ratio on a circuit**: `D_m = exp (L^m p a_{+μ} + E_m)`. -/
theorem circuitValue_eq (hp : 3 ≤ p) (hL : 1 ≤ L) (μ : Fin 4) (m : ℕ) :
    D.circuitValue L p μ m =
      Complex.exp ((L : ℂ) ^ m * p * a (μ, true) + E.circuitValue L p μ m) :=
  h.isFlatOnCircuits.circuitValue_eq hp hL μ m

/-- **The logarithms of the circuits**: `log (D_{m+1} / D_m^L) = E_{m+1} - L E_m`, because
`|E_{m+1} - L E_m| < π`. -/
theorem log_circuitValue_div (hp : 3 ≤ p) (hL : 1 ≤ L) (μ : Fin 4) (m : ℕ) :
    Complex.log (D.circuitValue L p μ (m + 1) / D.circuitValue L p μ m ^ L) =
      E.circuitValue L p μ (m + 1) - L * E.circuitValue L p μ m :=
  h.isFlatOnCircuits.log_circuitValue_div hp hL μ m

/-- **[WL], the circuits**: the recovered `e^{p a_{+μ}}` is `exp (p a_{+μ})`: the series
`Σ_m L^{-m-1} (E_{m+1} - L E_m)` telescopes to `-E_0`. -/
theorem circuitFactor_eq (hp : 3 ≤ p) (hL : 2 ≤ L) (μ : Fin 4) :
    D.circuitFactor L p μ = Complex.exp (p * a (μ, true)) :=
  h.isFlatOnCircuits.circuitFactor_eq hp hL μ

/-- **[WL], the line factor**: the recovered `e^{A(C)}` is `exp (Σ_v N_v(C) a_v)`, since
`N_{+μ}(C) - N_{-μ}(C) = p w_μ(C)`. -/
theorem lineFactor_eq [NeZero p] (hp : 3 ≤ p) (hL : 2 ≤ L) (hd : 0 < d) (C : Loop p) :
    D.lineFactor L d p C = Complex.exp (C.orients.map a).sum :=
  (h.isFlatOnGrid hL hd).lineFactor_eq hp hL hd C

/-- **The dilated loops**: `D(L^m C, L^m T) (e^{A(C)})^{-L^m} = exp (B(C) + E(L^m C, L^m T))`
for `m` large, which tends to `exp B(C)`. -/
theorem tendsto_dilate_mul_lineFactor_zpow [NeZero L] [NeZero p] (hp : 3 ≤ p) (hL : 2 ≤ L)
    (hd : 0 < d) {C : Loop p} (hC : D.IsFlatOnDilations L p a ζ E C) :
    Tendsto (fun m ↦
      D (L ^ m * p) (C.refine (L ^ m) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) m)) *
        D.lineFactor L d p C ^ (-(L ^ m : ℤ))) atTop
      (𝓝 (Complex.exp (C.corners.map fun c ↦ ζ c.1 c.2).sum)) :=
  (h.isFlatOnGrid hL hd).tendsto_dilate_mul_lineFactor_zpow hp hL hd hC

/-- **[WL] `eq:recover-step`**: if the word ratios have the exact factorisation with the
coefficients `a` per traversal and `ζ` per corner on the squares and circuits of the torus with
`p ≥ 3` sites per side and along the dilations of a loop `C` of that torus, the step factor
recovered from them is `exp (A(C) + B(C)) = exp (Σ_v N_v(C) a_v + Σ_{c ∈ 𝒦(C)} ζ_{v_c,w_c})`. -/
theorem recoveredStepFactor_eq [NeZero L] [NeZero p] (hp : 3 ≤ p) (hL : 2 ≤ L) (hd : 0 < d)
    {C : Loop p} (hC : D.IsFlatOnDilations L p a ζ E C) :
    D.recoveredStepFactor L d p C = Complex.exp (flatExponent a ζ C) :=
  (h.isFlatOnGrid hL hd).recoveredStepFactor_eq hp hL hd hC

end IsFlatFactorisation

end Recovery

end LoopFunctional

/-! ### The step factors of an RG construction -/

namespace RGConstruction

/-- The factor of step `j + 1` in [WL] `def:step-factor`, `eq:step-factor`, expressed on the
lattice of order `j`. Refining the level-`q` loop multiplies its traversal counts by
`L ^ (K - q - j)` and preserves its corners. -/
theorem stepFactor_eq_exp_flatExponent
    {N L : ℕ} [NeZero L] {G : GaugeGroup N} (rg : RGConstruction G L)
    {K q j : ℕ} (hj : j ≤ K - q) (g : ℝ) {n : ℕ} [NeZero n] (C : Loop n) (π : Irrep G) :
    rg.stepFactor K q g j C π = Complex.exp
      (LoopFunctional.flatExponent (rg.stepMass K g (j + 1) π.character)
        (rg.stepCorner K g (j + 1) π.character)
        (C.refine (L ^ (K - q - j)) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _))) := by
  have hL : (L : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have hpow : (L : ℂ) ^ (K - q) = (L : ℂ) ^ (K - q - j) * (L : ℂ) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  rw [stepFactor, LoopFunctional.flatExponent_refine, ← List.sum_map_mul_left]
  simp only [fineStepMass, Nat.cast_pow, hpow, mul_assoc, mul_inv_cancel_left₀ (pow_ne_zero j hL)]

variable {N : ℕ} {G : GaugeGroup N} {L : ℕ} [NeZero L]

/-- **The step factors of an RG construction on a loop are recovered from the word ratios** ([WL]
`eq:recover-step`, `def:step-factor`): for the ratios `D K ḡ π j` of the conditional words of the
orders `j + 1` and `j` of the run at the cutoff `K` for the coupling `ḡ` and the representation
`π` (`D K ḡ π j T C` for the single loop `C` on the torus `T`, read on the lattice of the step `j`;
for instance `LoopFunctional.consecutive w j` for words `w`) and the units `d K ḡ j` of the
squares, the factor of every step `j + 1` with `1 ≤ j + 1 ≤ K' = K - j_q` (the steps of
`RGConstruction.normalisation`) of the loop `C` with the representation `π` at the level `q` is the
step factor recovered from `D K ḡ π j` (`LoopFunctional.recoveredStepFactor`), the loop being read
on the lattice of the step `j`, `L^{K-q-j}` times finer (`Loop.refine`).  The predicate is stated
for one representation, because [WL] asserts the recovery for the loops and representations of
the ensembles of `thm:main`, at the levels `q ≥ q_♯(c_π, ḡ)`.

The ratios `D` and the units `d` are arguments; `RGConstruction.HasRunRecoveredStepFactorsAt`
(`Proof/ConditionalWord.lean`) pins them to those of [WL]: the ratios of the conditional words of
the run on the flat trivial label `ℓ₀` at the reference data ([WL], the paragraph before
`eq:recover-step`), and `d K ḡ j = L⁴ M R_{j-1}` in traversals of the order `j - 1`.  [WL] defines
the coefficients `μ`, `ζ` explicitly from the gases (`eq:line-coefficient`,
`eq:corner-coefficient`, `eq:r-coefficients`) and asserts the recovery for the loops of the
ensembles of `thm:main`.  The recovery fixes `κ_j(C, χ)` exactly, which is all that the
normalisation uses, but it fixes `μ` and `ζ` only up to `a_{±μ} ↦ a_{±μ} ± 2πik/p` and
`ζ_{v,w} ↦ ζ_{v,w} + φ(w) - φ(v)` (see the module docstring).  The predicate holds for the step
coefficients with which the ratios factorise
(`FlowData.hasRecoveredStepFactorsAt_rgConstructionOfSteps`). -/
def HasRecoveredStepFactorsAt (rg : RGConstruction G L)
    (D : ℕ → ℝ → Irrep G → ℕ → LoopFunctional) (d : ℕ → ℝ → ℕ → ℕ) (K q : ℕ) (gbar : ℝ)
    {n : ℕ} [NeZero n] (C : Loop n) (π : Irrep G) : Prop :=
  ∀ j < K - rg.stoppingIndex gbar q, rg.stepFactor K q gbar j C π =
    (D K gbar π j).recoveredStepFactor L (d K gbar (j + 1)) (L ^ (K - q - j) * n)
      (C.refine (L ^ (K - q - j)) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _))

end RGConstruction

namespace FlowData

variable {c₁ : ℝ} {L : ℕ} [NeZero L] {b : ℕ → ℝ} (F : FlowData c₁ L b) {N : ℕ} (G : GaugeGroup N)
  (γs : StoppingCouplingBound)

/-- **Recovery of the step factors on the grid** ([WL] `def:step-factor`, `eq:recover-step`).
Assume `2 ≤ L`, `hq : q ≤ j_q` and `hd : ∀ K ḡ j, 0 < d K ḡ j`. At each step before stopping
we assume the circuit identity and `‖E_m‖ < π/(L+1)`, the limits on squares of sides `(m+1)d`
for large `m`, the bound `|Im d(S_μ+S_ν)| < π` for distinct axes and the factorisation along
dilations of the refined loop. For the conditional words these conditions are expected from
`eq:exact-factorisation`, `thm:flat-part`, `prop:r-flat-part`, `prop:torus-consistency` and
`lem:coefficients`. -/
theorem hasRecoveredStepFactorsAt_of_isFlatOnGrid
    (c : ℕ → ℝ → ℕ → (G.carrier → ℂ) → StepCoefficients (Fin 4 × Bool))
    (D : ℕ → ℝ → Irrep G → ℕ → LoopFunctional) (d : ℕ → ℝ → ℕ → ℕ) (hL : 2 ≤ L)
    (hd : ∀ K gbar j, 0 < d K gbar j) {K q : ℕ} {gbar : ℝ}
    (hq : q ≤ (F.rgConstructionOfSteps G γs c).stoppingIndex gbar q) {n : ℕ} [NeZero n] (C : Loop n)
    (π : Irrep G) (hD : ∀ j < K - (F.rgConstructionOfSteps G γs c).stoppingIndex gbar q,
      ∃ E : LoopFunctional,
        (D K gbar π j).IsFlatOnGrid L (d K gbar (j + 1)) (L ^ (K - q - j) * n)
          (c K gbar (j + 1) π.character).stepMass (c K gbar (j + 1) π.character).stepCorner E ∧
        (D K gbar π j).IsFlatOnDilations L (L ^ (K - q - j) * n)
          (c K gbar (j + 1) π.character).stepMass (c K gbar (j + 1) π.character).stepCorner E
          (C.refine (L ^ (K - q - j)) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _))) :
    (F.rgConstructionOfSteps G γs c).HasRecoveredStepFactorsAt D d K q gbar C π := by
  intro j hj
  have hjq : j < K - q := hj.trans_le (by omega)
  have hp : 3 ≤ L ^ (K - q - j) * n := by
    have h₁ : L ≤ L ^ (K - q - j) := Nat.le_self_pow (by omega) L
    nlinarith [C.two_le_size]
  obtain ⟨E, hE, hC⟩ := hD j hj
  rw [hE.recoveredStepFactor_eq hp hL (hd _ _ _) hC,
    RGConstruction.stepFactor_eq_exp_flatExponent _ hjq.le,
    rgConstructionOfSteps_stepMass, rgConstructionOfSteps_stepCorner]

/-- **The step factors are recovered from word ratios which factorise on all square sides** ([WL]
`eq:recover-step`): if, at every step `j + 1` with `1 ≤ j + 1 ≤ K - j_q` and for a
representation `π`, the ratios of the words of the orders `j + 1` and `j` have the exact
factorisation with the coefficients per traversal and per corner of the step coefficients
`c K ḡ (j + 1) χ` of the character `χ` of `π` on the squares and circuits of the torus of the
step `j` (`LoopFunctional.IsFlatFactorisation`) and along the dilations of the loop `C` read on
that torus (`LoopFunctional.IsFlatOnDilations`), then the RG construction of these step
coefficients has the step factors recovered from the word ratios on `C` with `π`.  So
`RGConstruction.HasRecoveredStepFactorsAt` is not vacuous once [WL] `thm:flat-part` and
`prop:r-flat-part` hold for the words of the construction.

The hypothesis `q ≤ j_q` holds for `ḡ ∈ (0, γ₀]` (`RGConstruction.level_le_stoppingIndex`), the
range of [WL]; it makes the steps `j + 1 ≤ K - j_q` steps above the level `q`, on which the loop
read at the level `q` is a loop of the lattice of the step `j`. -/
theorem hasRecoveredStepFactorsAt_rgConstructionOfSteps
    (c : ℕ → ℝ → ℕ → (G.carrier → ℂ) → StepCoefficients (Fin 4 × Bool))
    (D : ℕ → ℝ → Irrep G → ℕ → LoopFunctional) (d : ℕ → ℝ → ℕ → ℕ) (hL : 2 ≤ L)
    (hd : ∀ K gbar j, 0 < d K gbar j) {K q : ℕ} {gbar : ℝ}
    (hq : q ≤ (F.rgConstructionOfSteps G γs c).stoppingIndex gbar q) {n : ℕ} [NeZero n] (C : Loop n)
    (π : Irrep G) (hD : ∀ j < K - (F.rgConstructionOfSteps G γs c).stoppingIndex gbar q,
      ∃ E : LoopFunctional,
        (D K gbar π j).IsFlatFactorisation L (d K gbar (j + 1)) (L ^ (K - q - j) * n)
          (c K gbar (j + 1) π.character).stepMass (c K gbar (j + 1) π.character).stepCorner E ∧
        (D K gbar π j).IsFlatOnDilations L (L ^ (K - q - j) * n)
          (c K gbar (j + 1) π.character).stepMass (c K gbar (j + 1) π.character).stepCorner E
          (C.refine (L ^ (K - q - j)) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _))) :
    (F.rgConstructionOfSteps G γs c).HasRecoveredStepFactorsAt D d K q gbar C π := by
  refine F.hasRecoveredStepFactorsAt_of_isFlatOnGrid G γs c D d hL hd hq C π ?_
  intro j hj
  obtain ⟨E, hE, hC⟩ := hD j hj
  exact ⟨E, hE.isFlatOnGrid hL (hd _ _ _), hC⟩

end FlowData

end WilsonLoop

end CoreLean
