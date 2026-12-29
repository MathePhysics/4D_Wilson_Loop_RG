module

public import CoreLean.WilsonLoop.ForMathlib.Algebra.BigOperators.List
public import CoreLean.WilsonLoop.Proof.FlowData
public import CoreLean.WilsonLoop.Proof.ReferenceGas

/-!
# The step factor and the normalisation

In [WL] `sec:flat-part` each step `j ≤ K'` of the run contributes to a loop `C` with the character
`χ` the factor `κ_j(C, χ) = exp log κ_j(C, χ)` of `def:step-factor`,

`log κ_j(C, χ) = Σ_v N^{(j-1)}_v(C) κ^{(j)}_v / Π_j + Σ_{c ∈ 𝒦(C)} ζ^{(j)}_{v_c,w_c}`
`  + 𝟏_𝐑(j) [Σ_v N^{(j-1)}_v(C) μ^𝐑_{j,v} + Σ_{c ∈ 𝒦(C)} ζ^𝐑_{j,v_c,w_c}]`

(`eq:step-factor`), and the normalisation is the product of these factors over the steps
(`eq:normalisation-product`, `def:normalisation`), whose logarithm has the perimeter and corner
coefficients `m_{v,K}`, `z_{v,w,K}` of `eq:mass-and-corner` (`prop:normalisation-structure`).

This file defines the coefficients of one step as a structure, `StepCoefficients`, with the step
factor of `eq:step-factor` and the combined coefficients per traversal and per corner which enter
`RGConstruction.stepMass` and `RGConstruction.stepCorner`, and proves that the product of the step
factors of `def:step-factor` is the normalisation `Coefficients.kappa` with the coefficients
`eq:mass-and-corner` of an `RGConstruction` built from step coefficients.

## Main definitions

* `StepCoefficients V`: the period `Π_j`, the coefficients `κ^{(j)}_v`, `ζ^{(j)}_{v,w}` of the step,
  the `𝐑`-step indicator `𝟏_𝐑(j)`, and the coefficients `μ^𝐑_{j,v}`, `ζ^𝐑_{j,v,w}` of an `𝐑`-step
  (`sec:coefficients`, `def:r-coefficients`).
* `StepCoefficients.stepMass`, `StepCoefficients.stepCorner`: `κ_v / Π + 𝟏_𝐑 μ^𝐑_v` and
  `ζ_{v,w} + 𝟏_𝐑 ζ^𝐑_{v,w}`, the summands of `eq:mass-and-corner`.
* `StepCoefficients.logStepFactor`: `log κ_j` of `eq:step-factor`, for given counts of traversals
  and corners.
* `StepCoefficients.ofGases`: the step coefficients of the line and bent-path gases of a step and,
  at an `𝐑`-step, of its `𝐑`-gases (`StepReferenceGases`).
* `Loop.numTraversals`: the number `N^{(j)}_v(C) = L^{-j} N^{(0)}_v(C)` of the traversals of
  orientation `v` of a loop at the step `j`.
* `DepthConstants.IsRStep`: the step `j` is an `𝐑`-step, `j > N_j` (before `def:r-coefficients`).
* `RGConstruction.HasStepCoefficients rg c`: the coefficients per traversal and per corner of `rg`
  are those of the step coefficients `c`.
* `FlowData.rgConstructionOfSteps`: the RG construction of a `FlowData` whose step coefficients are
  given by `eq:step-factor` from a family of `StepCoefficients`.

## Main statements

* `StepCoefficients.logStepFactor_eq`:
  `log κ_j = Σ_v N_v (κ_v / Π + 𝟏_𝐑 μ^𝐑_v) + Σ_c (ζ + 𝟏_𝐑 ζ^𝐑)`.
* `RGConstruction.HasStepCoefficients.sum_logStepFactor_eq_logKappa`: the sum of the logarithms
  of the step factors of `def:step-factor` over the steps `1, …, K - j_q` is
  `Σ_v N^{(0)}_v(C) m_{v,K} + Σ_c z_{v_c,w_c,K}` (`prop:normalisation-structure`,
  `eq:normalisation-structure`), with the coefficients of `eq:mass-and-corner`
  (`HasStepCoefficients.coefficients_m_eq`, `HasStepCoefficients.coefficients_z_eq`);
  `HasStepCoefficients.normalisation_eq_prod_exp_logStepFactor` and
  `HasStepCoefficients.prod_exp_logStepFactor_eq_kappa`: the normalisation is the product of the
  step factors (`def:normalisation`), and that product is `Coefficients.kappa`.
* `RGConstruction.norm_coefficients_m_le`, `RGConstruction.norm_coefficients_z_le`, with
  `StepCoefficients.norm_stepMass_le` and `StepCoefficients.norm_stepCorner_le`: the bounds of
  `prop:normalisation-structure` from bounds on the coefficients of the steps.
* `FlowData.hasStepCoefficients_rgConstructionOfSteps`: the RG construction of step coefficients
  has them.
* `Loop.numTraversals_eq_natCast`: `N^{(j)}_v(C)` is the natural number `L^{K-q-j}` times the
  number of bonds of orientation `v`, for `j ≤ K - q`.
* `FlowData.exists_rgConstructionOfSteps_eq`: every RG construction of a `FlowData` is one of
  step coefficients.

## Implementation notes

* **The API does not pin the coefficients.** The step coefficients are free data here: the
  coefficients `κ^{(j)}_v` alone realise every coefficient per traversal
  (`StepCoefficients.ofMassCorner`, `FlowData.exists_rgConstructionOfSteps_eq`), so a statement
  "there are step coefficients such that …" says exactly what "there are `μ`, `ζ` such that …"
  says. The coefficients become determined only through `StepCoefficients.ofGases`, once the line
  and bent-path gases of the trivial term of every step are defined ([WL] `sec:reference-gas`).
* **The period.** [WL] defines `Π_j` as the largest side of the cubes of the partitions used at the
  steps `1, …, j` (`sec:reference-gas`, before `lem:period-points`); some of these sides (`M₂`,
  the walk cubes) are not yet parameters in Lean, and `Π_j` is a field. Only the line term
  `κ_v / Π_j`, the mean of the periodic density `a_v` over one period, enters the step factor,
  and it is the same for every multiple of a period of `a_v` (`ClusterGas.meanLineCoeff_mul`), so
  the value of `Π_j` matters only through the periodicity of `lem:coefficients`(i). For the
  period `0`, `κ_v / 0 = 0`, as for `ClusterGas.meanLineCoeff`.
* **The indicator.** `𝟏_𝐑(j)` is a field, so that a `StepCoefficients` describes one step without
  the depth of the `𝐑`-operation. For the construction of [WL] it is `decide (IsRStep …)`
  (`DepthConstants.IsRStep`); in `ofGases` it records whether the `𝐑`-gases are given.
* **The counts.** `N^{(j)}_v(C)` is a complex number, `L^{K-q} L^{-j}` times the number of bonds of
  orientation `v` of `C` in `𝕋_q`, the form in which `RGConstruction.stepFactor` reads the loop.
  It is the number of traversals of the step `j` for `j ≤ K - q`, which holds at every step
  `j < K - j_q` of the normalisation.

## References

* [WL] `Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`: `sec:reference-gas`,
  `lem:period-points`, `sec:coefficients`, `eq:line-coefficient`, `eq:corner-coefficient`,
  `lem:coefficients`, `def:r-coefficients`, `def:step-factor`, `eq:step-factor`,
  `def:normalisation`, `eq:normalisation-product`, `prop:normalisation-structure`,
  `eq:mass-and-corner`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean.WilsonLoop

/-! ### The coefficients of a step -/

/-- **The coefficients of one step** `j` for one character ([WL] `sec:coefficients`,
`def:r-coefficients`, `def:step-factor`), indexed by the orientations `V`: the period `Π_j`, the
line coefficients `κ^{(j)}_v` (`eq:line-coefficient`), the corner coefficients `ζ^{(j)}_{v,w}`
(`eq:corner-coefficient`), the indicator `𝟏_𝐑(j)` of an `𝐑`-step, and the coefficients of an
`𝐑`-step, `μ^𝐑_{j,v}` per traversal and `ζ^𝐑_{j,v,w}` (`eq:r-coefficients`), which enter only at an
`𝐑`-step.

The fields are free data: a `StepCoefficients` is determined by the construction only through
`StepCoefficients.ofGases`, from the gases of the step. -/
structure StepCoefficients (V : Type*) where
  /-- The period `Π_j` of the partitions of the steps `1, …, j` (`lem:period-points`). -/
  period : ℕ
  /-- The line coefficient `κ^{(j)}_v`, the sum of the density of the line gas over a period. -/
  line : V → ℂ
  /-- The corner coefficient `ζ^{(j)}_{v,w}` of the incoming orientation `v` and the outgoing
  orientation `w`. -/
  corner : V → V → ℂ
  /-- The indicator `𝟏_𝐑(j)`: the step is an `𝐑`-step. -/
  rStep : Bool
  /-- The line coefficient `μ^𝐑_{j,v}` of an `𝐑`-step, per traversal. -/
  rLine : V → ℂ
  /-- The corner coefficient `ζ^𝐑_{j,v,w}` of an `𝐑`-step. -/
  rCorner : V → V → ℂ

namespace StepCoefficients

variable {V : Type*} (c : StepCoefficients V)

/-- **The coefficient per traversal** of the step ([WL] `eq:mass-and-corner`):
`κ^{(j)}_v / Π_j + 𝟏_𝐑(j) μ^𝐑_{j,v}`, the coefficient of `N^{(j-1)}_v(C)` in `eq:step-factor`. It is
the field `RGConstruction.stepMass`. -/
def stepMass (v : V) : ℂ := c.line v / c.period + if c.rStep then c.rLine v else 0

/-- **The coefficient per corner** of the step ([WL] `eq:mass-and-corner`):
`ζ^{(j)}_{v,w} + 𝟏_𝐑(j) ζ^𝐑_{j,v,w}`. It is the field `RGConstruction.stepCorner`. -/
def stepCorner (v w : V) : ℂ := c.corner v w + if c.rStep then c.rCorner v w else 0

/-- **The logarithm of the step factor** ([WL] `def:step-factor`, `eq:step-factor`) of a loop with
`N v` traversals of orientation `v` at the preceding step and the corners `corners`, each given by
its incoming and its outgoing orientation:

`Σ_v N_v κ_v / Π + Σ_c ζ_{v_c,w_c} + 𝟏_𝐑 [Σ_v N_v μ^𝐑_v + Σ_c ζ^𝐑_{v_c,w_c}]`. -/
def logStepFactor [Fintype V] (N : V → ℂ) (corners : List (V × V)) : ℂ :=
  ∑ v, N v / c.period * c.line v + (corners.map fun p ↦ c.corner p.1 p.2).sum +
    if c.rStep then ∑ v, N v * c.rLine v + (corners.map fun p ↦ c.rCorner p.1 p.2).sum else 0

/-- **The step factor is linear in the counts** ([WL] `def:step-factor`, the remark after it):
`log κ_j = Σ_v N_v (κ_v / Π + 𝟏_𝐑 μ^𝐑_v) + Σ_c (ζ_{v_c,w_c} + 𝟏_𝐑 ζ^𝐑_{v_c,w_c})`. -/
theorem logStepFactor_eq [Fintype V] (N : V → ℂ) (corners : List (V × V)) :
    c.logStepFactor N corners =
      ∑ v, N v * c.stepMass v + (corners.map fun p ↦ c.stepCorner p.1 p.2).sum := by
  unfold logStepFactor stepMass stepCorner
  cases c.rStep <;>
    simp [mul_add, sum_add_distrib, List.sum_map_add, mul_div_assoc', div_mul_eq_mul_div,
      add_assoc, add_left_comm]

/-- The step coefficients of a non-`𝐑`-step of period `1` with the line coefficients `μ` and the
corner coefficients `ζ`: their coefficients per traversal and per corner are `μ` and `ζ`
(`stepMass_ofMassCorner`), so that every coefficient per traversal and per corner is one of step
coefficients. -/
def ofMassCorner (μ : V → ℂ) (ζ : V → V → ℂ) : StepCoefficients V where
  period := 1
  line := μ
  corner := ζ
  rStep := false
  rLine := 0
  rCorner := 0

@[simp] theorem stepMass_ofMassCorner (μ : V → ℂ) (ζ : V → V → ℂ) :
    (ofMassCorner μ ζ).stepMass = μ := by
  ext v
  simp [ofMassCorner, stepMass]

@[simp] theorem stepCorner_ofMassCorner (μ : V → ℂ) (ζ : V → V → ℂ) :
    (ofMassCorner μ ζ).stepCorner = ζ := by
  ext v w
  simp [ofMassCorner, stepCorner]

/-- **The bound on the coefficient per traversal** ([WL] `lem:coefficients`(i),
`prop:normalisation-structure`): if `|κ_v| ≤ Π C` with `C ≥ 0` and, at an `𝐑`-step,
`|μ^𝐑_v| ≤ C'`, then `|κ_v / Π + 𝟏_𝐑 μ^𝐑_v| ≤ C + 𝟏_𝐑 C'`. -/
theorem norm_stepMass_le {v : V} {C C' : ℝ} (hC : 0 ≤ C) (hκ : ‖c.line v‖ ≤ c.period * C)
    (hμ : c.rStep → ‖c.rLine v‖ ≤ C') :
    ‖c.stepMass v‖ ≤ C + if c.rStep then C' else 0 := by
  have h₁ : ‖c.line v / c.period‖ ≤ C := by
    rw [norm_div, Complex.norm_natCast]
    rcases Nat.eq_zero_or_pos c.period with h | h
    · simpa [h] using hC
    · rwa [div_le_iff₀ (by exact_mod_cast h), mul_comm]
  refine (norm_add_le _ _).trans (add_le_add h₁ ?_)
  cases hr : c.rStep
  · simp
  · simpa using hμ hr

/-- **The bound on the coefficient per corner** ([WL] `lem:coefficients`(ii),
`prop:normalisation-structure`): if `|ζ_{v,w}| ≤ C` and, at an `𝐑`-step, `|ζ^𝐑_{v,w}| ≤ C'`, then
`|ζ_{v,w} + 𝟏_𝐑 ζ^𝐑_{v,w}| ≤ C + 𝟏_𝐑 C'`. -/
theorem norm_stepCorner_le {v w : V} {C C' : ℝ} (hζ : ‖c.corner v w‖ ≤ C)
    (hζR : c.rStep → ‖c.rCorner v w‖ ≤ C') :
    ‖c.stepCorner v w‖ ≤ C + if c.rStep then C' else 0 := by
  refine (norm_add_le _ _).trans (add_le_add hζ ?_)
  cases hr : c.rStep
  · simp
  · simpa using hζR hr

end StepCoefficients

/-! ### The step coefficients of the gases of a step -/

namespace StepReferenceGases

variable {V : Type*} {K : Type*} {K' : Type*} (S : StepReferenceGases V K K')

/-- The line term of the step factor is the mean line coefficient: `κ_v / Π = μ_v`, the mean of
the density of the line gas of `ℓ_v` over one period ([WL] `eq:step-factor`,
`eq:r-coefficients`). -/
theorem lineCoefficient_div_period (v : V) :
    S.lineCoefficient v / S.period = S.meanLineCoefficient v := by
  rw [meanLineCoefficient, ClusterGas.meanLineCoeff, lineCoefficient, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_inv_mul]

end StepReferenceGases

namespace StepCoefficients

variable {V : Type*} {K K' KR KR' : Type*}

/-- **The step coefficients of the gases of a step** ([WL] `sec:coefficients`,
`def:r-coefficients`): the period, the line coefficients `κ_v` and the corner coefficients
`ζ_{v,w}` of the line and bent-path gases `S` of the step, and at an `𝐑`-step, where the `𝐑`-line
and `𝐑`-bent-path gases `R = some SR` of period `Π^𝐑` are given, the coefficients `μ^𝐑_v` and
`ζ^𝐑_{v,w}` of these. The indicator `𝟏_𝐑` records whether `R` is given. -/
def ofGases (S : StepReferenceGases V K K') (R : Option (StepReferenceGases V KR KR')) :
    StepCoefficients V where
  period := S.period
  line := S.lineCoefficient
  corner := S.cornerCoefficient
  rStep := R.isSome
  rLine v := R.elim 0 fun SR ↦ SR.meanLineCoefficient v
  rCorner v w := R.elim 0 fun SR ↦ SR.cornerCoefficient v w

variable (S : StepReferenceGases V K K')

@[simp] theorem stepMass_ofGases_none (v : V) :
    (ofGases S (none : Option (StepReferenceGases V KR KR'))).stepMass v =
      S.meanLineCoefficient v := by
  simp [ofGases, stepMass, S.lineCoefficient_div_period]

@[simp] theorem stepMass_ofGases_some (SR : StepReferenceGases V KR KR') (v : V) :
    (ofGases S (some SR)).stepMass v = S.meanLineCoefficient v + SR.meanLineCoefficient v := by
  simp [ofGases, stepMass, S.lineCoefficient_div_period]

@[simp] theorem stepCorner_ofGases_none (v w : V) :
    (ofGases S (none : Option (StepReferenceGases V KR KR'))).stepCorner v w =
      S.cornerCoefficient v w := by
  simp [ofGases, stepCorner]

@[simp] theorem stepCorner_ofGases_some (SR : StepReferenceGases V KR KR') (v w : V) :
    (ofGases S (some SR)).stepCorner v w = S.cornerCoefficient v w + SR.cornerCoefficient v w := by
  simp [ofGases, stepCorner]

/-- **The bound on the coefficient per traversal of the gases of a step** ([WL]
`lem:coefficients`(i), `prop:r-flat-part`, `prop:normalisation-structure`): under torus
consistency and the root bound `C` on every torus for the line gas of `ℓ_v`, and `C'` for the
`𝐑`-line gas at an `𝐑`-step, `|κ_v / Π + 𝟏_𝐑 μ^𝐑_v| ≤ C + 𝟏_𝐑 C'`. -/
theorem norm_stepMass_ofGases_le {R : Option (StepReferenceGases V KR KR')} {v : V}
    {ε ε' : ℕ → ℝ} {C C' : ℝ} (h : (S.line v).Controlled ε 0 C)
    (hR : ∀ SR ∈ R, (SR.line v).Controlled ε' 0 C') :
    ‖(ofGases S R).stepMass v‖ ≤ C + if R.isSome then C' else 0 := by
  cases R with
  | none => simpa using S.norm_meanLineCoefficient_le h
  | some SR =>
    simpa using (norm_add_le _ _).trans (add_le_add (S.norm_meanLineCoefficient_le h)
      (SR.norm_meanLineCoefficient_le (hR SR rfl)))

end StepCoefficients

/-! ### The traversals of a loop at a step -/

/-- **The number of traversals of a loop at a step** ([WL] `def:step-factor`): for a loop `C` at
level `q`, read at the cutoff `K`, the number `N^{(j)}_v(C) = L^{-j} N^{(0)}_v(C)` of its traversals
of orientation `v` at the step `j`, where `N^{(0)}_v(C) = L^{K-q} · #{bonds of C of orientation v}`
counts the bonds of `𝕋_K` (`prop:normalisation-structure`, the remark before it). It is a natural
number for `j ≤ K - q`. -/
def Loop.numTraversals (L K q j : ℕ) {n : ℕ} (C : Loop n) (v : Fin 4 × Bool) : ℂ :=
  (L : ℂ) ^ (K - q) * ((L : ℂ) ^ j)⁻¹ * C.orients.count v

/-- A sum over the bonds of a loop, with the weight `L^{K-q} L^{-j} f(v)` for a bond of
orientation `v`, is `Σ_v N^{(j)}_v(C) f(v)`. -/
theorem Loop.sum_orients_map_eq_sum_numTraversals (L K q j : ℕ) {n : ℕ} (C : Loop n)
    (f : Fin 4 × Bool → ℂ) :
    (C.orients.map fun v ↦ (L ^ (K - q) : ℂ) * (((L : ℂ) ^ j)⁻¹ * f v)).sum =
      ∑ v, C.numTraversals L K q j v * f v := by
  rw [Finset.sum_list_map_count]
  refine (Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_).trans
    (Finset.sum_congr rfl fun v _ ↦ ?_)
  · rw [List.count_eq_zero_of_not_mem (mt List.mem_toFinset.2 hv), zero_smul]
  · rw [Loop.numTraversals, nsmul_eq_mul]
    ring

/-- `N^{(j)}_v(C)` is a natural number for `j ≤ K - q`: `L^{K-q-j}` times the number of bonds of
`C` of orientation `v` in `𝕋_q`. -/
theorem Loop.numTraversals_eq_natCast {L K q j : ℕ} (hL : L ≠ 0) (h : j ≤ K - q) {n : ℕ}
    (C : Loop n) (v : Fin 4 × Bool) :
    C.numTraversals L K q j v = ((L ^ (K - q - j) * C.orients.count v : ℕ) : ℂ) := by
  have hL' : (L : ℂ) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hL)
  rw [Loop.numTraversals, show K - q = K - q - j + j by omega, pow_add, Nat.add_sub_cancel]
  push_cast
  field_simp

/-! ### The normalisation of step coefficients -/

namespace RGConstruction

variable {N : ℕ} {G : GaugeGroup N} {L : ℕ} (rg : RGConstruction G L)

/-- **An RG construction has the step coefficients `c`** ([WL] `eq:step-factor`,
`eq:mass-and-corner`): its coefficient per traversal and per corner of the step `j` of the run
at the cutoff `K` for `ḡ` and the character `χ` are `(c K ḡ j χ).stepMass` and
`(c K ḡ j χ).stepCorner`. The RG construction of step coefficients of a `FlowData` has them
(`FlowData.hasStepCoefficients_rgConstructionOfSteps`). -/
structure HasStepCoefficients
    (c : ℕ → ℝ → ℕ → (G.carrier → ℂ) → StepCoefficients (Fin 4 × Bool)) : Prop where
  /-- The coefficients per traversal are those of `c`. -/
  stepMass_eq : rg.stepMass = fun K gbar j χ ↦ (c K gbar j χ).stepMass
  /-- The coefficients per corner are those of `c`. -/
  stepCorner_eq : rg.stepCorner = fun K gbar j χ ↦ (c K gbar j χ).stepCorner

namespace HasStepCoefficients

variable {rg} {c : ℕ → ℝ → ℕ → (G.carrier → ℂ) → StepCoefficients (Fin 4 × Bool)}
  (h : rg.HasStepCoefficients c)
include h

/-- **The step factor of step coefficients** ([WL] `def:step-factor`): if the coefficients of an
RG construction are those of the step coefficients `c`, then its factor of the step `j + 1` is
`exp log κ_{j+1}(C, χ)` of `eq:step-factor`, with the counts `N^{(j)}_v(C)`. -/
theorem stepFactor_eq_exp_logStepFactor (K q : ℕ) (gbar : ℝ) (j : ℕ) {n : ℕ} (C : Loop n)
    (π : Irrep G) :
    rg.stepFactor K q gbar j C π =
      Complex.exp ((c K gbar (j + 1) π.character).logStepFactor (C.numTraversals L K q j)
        C.corners) := by
  simp only [StepCoefficients.logStepFactor_eq, stepFactor, fineStepMass, h.stepMass_eq,
    h.stepCorner_eq, Loop.sum_orients_map_eq_sum_numTraversals]

/-- **The normalisation is the product of the step factors** of [WL] `def:step-factor` over the
steps `1, …, K - j_q` (`def:normalisation`, `eq:normalisation-product`). -/
theorem normalisation_eq_prod_exp_logStepFactor (K q : ℕ) (gbar : ℝ) {n : ℕ} (C : Loop n)
    (π : Irrep G) :
    rg.normalisation K q gbar C π =
      ∏ j ∈ range (K - rg.stoppingIndex gbar q),
        Complex.exp ((c K gbar (j + 1) π.character).logStepFactor (C.numTraversals L K q j)
          C.corners) :=
  prod_congr rfl fun j _ ↦ h.stepFactor_eq_exp_logStepFactor K q gbar j C π

/-- **The structure of the normalisation** ([WL] `prop:normalisation-structure`,
`eq:normalisation-structure`): the sum over the steps `1, …, K - j_q` of the logarithms of the step
factors of `def:step-factor` is `Σ_v N^{(0)}_v(C) m_{v,K} + Σ_{c ∈ 𝒦(C)} z_{v_c,w_c,K}`, with the
coefficients `m_{v,K}`, `z_{v,w,K}` of `eq:mass-and-corner`
(`HasStepCoefficients.coefficients_m_eq`, `HasStepCoefficients.coefficients_z_eq`). -/
theorem sum_logStepFactor_eq_logKappa (K q : ℕ) (gbar : ℝ) {n : ℕ} (C : Loop n)
    (χ : G.carrier → ℂ) :
    ∑ j ∈ range (K - rg.stoppingIndex gbar q),
        (c K gbar (j + 1) χ).logStepFactor (C.numTraversals L K q j) C.corners =
      (rg.coefficients gbar).logKappa L K q C χ := by
  simp only [StepCoefficients.logStepFactor_eq, ← Loop.sum_orients_map_eq_sum_numTraversals,
    sum_add_distrib, ← List.sum_map_finset_sum, Coefficients.logKappa, coefficients,
    Coefficients.ofSteps, h.stepMass_eq, h.stepCorner_eq, Finset.mul_sum]

/-- **The product of the step factors is the normalisation of the perimeter and corner
coefficients** ([WL] `prop:normalisation-structure`): the product over the steps `1, …, K - j_q`
of the step factors of `def:step-factor` is `exp (Σ_v N^{(0)}_v(C) m_{v,K} + Σ_c z_{v_c,w_c,K})`,
the exponential of `HasStepCoefficients.sum_logStepFactor_eq_logKappa`. -/
theorem prod_exp_logStepFactor_eq_kappa (K q : ℕ) (gbar : ℝ) {n : ℕ} (C : Loop n)
    (χ : G.carrier → ℂ) :
    ∏ j ∈ range (K - rg.stoppingIndex gbar q),
        Complex.exp ((c K gbar (j + 1) χ).logStepFactor (C.numTraversals L K q j) C.corners) =
      (rg.coefficients gbar).kappa L K q C χ := by
  rw [← Complex.exp_sum, h.sum_logStepFactor_eq_logKappa, Coefficients.kappa]

/-- **The perimeter coefficient** ([WL] `eq:mass-and-corner`):
`m_{v,K} = Σ_{j=1}^{K'} L^{-(j-1)} (κ^{(j)}_v / Π_j + 𝟏_𝐑(j) μ^𝐑_{j,v})`, `K' = K - j_q`. -/
theorem coefficients_m_eq (gbar : ℝ) (K q : ℕ) (χ : G.carrier → ℂ) (v : Fin 4 × Bool) :
    (rg.coefficients gbar).m K q χ v =
      ∑ j ∈ range (K - rg.stoppingIndex gbar q), ((L : ℂ) ^ j)⁻¹ *
        ((c K gbar (j + 1) χ).line v / (c K gbar (j + 1) χ).period +
          if (c K gbar (j + 1) χ).rStep then (c K gbar (j + 1) χ).rLine v else 0) := by
  simp [coefficients, Coefficients.ofSteps, h.stepMass_eq, StepCoefficients.stepMass]

/-- **The corner coefficient** ([WL] `eq:mass-and-corner`):
`z_{v,w,K} = Σ_{j=1}^{K'} (ζ^{(j)}_{v,w} + 𝟏_𝐑(j) ζ^𝐑_{j,v,w})`, `K' = K - j_q`. -/
theorem coefficients_z_eq (gbar : ℝ) (K q : ℕ) (χ : G.carrier → ℂ) (v w : Fin 4 × Bool) :
    (rg.coefficients gbar).z K q χ v w =
      ∑ j ∈ range (K - rg.stoppingIndex gbar q),
        ((c K gbar (j + 1) χ).corner v w +
          if (c K gbar (j + 1) χ).rStep then (c K gbar (j + 1) χ).rCorner v w else 0) := by
  simp [coefficients, Coefficients.ofSteps, h.stepCorner_eq, StepCoefficients.stepCorner]

end HasStepCoefficients

/-- **The bound on the perimeter coefficient** ([WL] `prop:normalisation-structure`): if the
coefficient per traversal of the step `j + 1` is at most `B j` for `j < K - j_q`, then
`|m_{v,K}| ≤ Σ_{j < K - j_q} L^{-j} B j`. -/
theorem norm_coefficients_m_le {gbar : ℝ} {K q : ℕ} {χ : G.carrier → ℂ} {v : Fin 4 × Bool}
    {B : ℕ → ℝ} (hB : ∀ j < K - rg.stoppingIndex gbar q, ‖rg.stepMass K gbar (j + 1) χ v‖ ≤ B j) :
    ‖(rg.coefficients gbar).m K q χ v‖ ≤
      ∑ j ∈ range (K - rg.stoppingIndex gbar q), ((L : ℝ) ^ j)⁻¹ * B j := by
  change ‖∑ j ∈ range (K - rg.stoppingIndex gbar q), ((L : ℂ) ^ j)⁻¹ *
    rg.stepMass K gbar (j + 1) χ v‖ ≤ _
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj ↦ ?_)
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (hB j (mem_range.1 hj)) (by positivity)

/-- **The bound on the corner coefficient** ([WL] `prop:normalisation-structure`): if the
coefficient per corner of the step `j + 1` is at most `B j` for `j < K - j_q`, then
`|z_{v,w,K}| ≤ Σ_{j < K - j_q} B j`. -/
theorem norm_coefficients_z_le {gbar : ℝ} {K q : ℕ} {χ : G.carrier → ℂ} {v w : Fin 4 × Bool}
    {B : ℕ → ℝ}
    (hB : ∀ j < K - rg.stoppingIndex gbar q, ‖rg.stepCorner K gbar (j + 1) χ v w‖ ≤ B j) :
    ‖(rg.coefficients gbar).z K q χ v w‖ ≤ ∑ j ∈ range (K - rg.stoppingIndex gbar q), B j :=
  (norm_sum_le _ _).trans (sum_le_sum fun j hj ↦ hB j (mem_range.1 hj))

end RGConstruction

/-! ### `𝐑`-steps -/

namespace DepthConstants

variable {L : ℕ} (C : DepthConstants L)

/-- **`𝐑`-steps** ([WL], before `def:r-coefficients`): the step `j` of the run at the cutoff `K`
for the coupling `ḡ` is an `𝐑`-step if `j > N_j`, where `N_j` is the depth of the `𝐑`-operation
(`def:depth`) at the scale `n = K - j` steps below the unit scale (`DepthConstants.depth`). At such
a step the `𝐑`-operation acts on the numerator, and the indicator `𝟏_𝐑(j)` of `eq:step-factor` is
`decide (C.IsRStep gbar K j)`. -/
def IsRStep (gbar : ℝ) (K j : ℕ) : Prop := C.depth gbar (K - j) < j

instance (gbar : ℝ) (K j : ℕ) : Decidable (C.IsRStep gbar K j) :=
  inferInstanceAs (Decidable (_ < _))

theorem isRStep_iff {gbar : ℝ} {K j : ℕ} : C.IsRStep gbar K j ↔ C.depth gbar (K - j) < j :=
  Iff.rfl

end DepthConstants

/-! ### The RG construction of step coefficients -/

namespace FlowData

variable {c₁ : ℝ} {L : ℕ} {b : ℕ → ℝ} (F : FlowData c₁ L b) {N : ℕ} (G : GaugeGroup N)
  (γs : StoppingCouplingBound)

/-- **The RG construction of step coefficients**: the RG construction of the `FlowData` `F`
(`FlowData.rgConstruction`) whose coefficients per traversal and per corner are those of the step
coefficients `c K ḡ j χ` of the step `j` of the run at the cutoff `K` for the coupling `ḡ` and the
character `χ` ([WL] `eq:step-factor`, `eq:mass-and-corner`). Its normalisation is the product of
the step factors of `def:step-factor`
(`RGConstruction.HasStepCoefficients.normalisation_eq_prod_exp_logStepFactor`). -/
def rgConstructionOfSteps (c : ℕ → ℝ → ℕ → (G.carrier → ℂ) → StepCoefficients (Fin 4 × Bool)) :
    RGConstruction G L :=
  F.rgConstruction G γs (fun K gbar j χ ↦ (c K gbar j χ).stepMass)
    (fun K gbar j χ ↦ (c K gbar j χ).stepCorner)

@[simp] theorem rgConstructionOfSteps_stepMass
    (c : ℕ → ℝ → ℕ → (G.carrier → ℂ) → StepCoefficients (Fin 4 × Bool)) :
    (F.rgConstructionOfSteps G γs c).stepMass = fun K gbar j χ ↦ (c K gbar j χ).stepMass :=
  rfl

@[simp] theorem rgConstructionOfSteps_stepCorner
    (c : ℕ → ℝ → ℕ → (G.carrier → ℂ) → StepCoefficients (Fin 4 × Bool)) :
    (F.rgConstructionOfSteps G γs c).stepCorner = fun K gbar j χ ↦ (c K gbar j χ).stepCorner :=
  rfl

/-- The RG construction of step coefficients has them (`RGConstruction.HasStepCoefficients`), so
its normalisation is the product of the step factors of [WL] `def:step-factor`
(`RGConstruction.HasStepCoefficients.normalisation_eq_prod_exp_logStepFactor`), whose logarithm
has the coefficients of `eq:mass-and-corner`
(`RGConstruction.HasStepCoefficients.sum_logStepFactor_eq_logKappa`). -/
theorem hasStepCoefficients_rgConstructionOfSteps
    (c : ℕ → ℝ → ℕ → (G.carrier → ℂ) → StepCoefficients (Fin 4 × Bool)) :
    (F.rgConstructionOfSteps G γs c).HasStepCoefficients c :=
  ⟨rfl, rfl⟩

/-- **Step coefficients do not restrict the RG construction**: every RG construction of a
`FlowData`, with any coefficients `μ` per traversal and `ζ` per corner, is that of step
coefficients (`StepCoefficients.ofMassCorner`). So a statement about the RG constructions of step
coefficients of `F` says no more than the same statement about those of arbitrary coefficients. -/
theorem exists_rgConstructionOfSteps_eq
    (μ : ℕ → ℝ → ℕ → (G.carrier → ℂ) → Fin 4 × Bool → ℂ)
    (ζ : ℕ → ℝ → ℕ → (G.carrier → ℂ) → Fin 4 × Bool → Fin 4 × Bool → ℂ) :
    ∃ c, F.rgConstructionOfSteps G γs c = F.rgConstruction G γs μ ζ :=
  ⟨fun K gbar j χ ↦ .ofMassCorner (μ K gbar j χ) (ζ K gbar j χ), by
    simp [rgConstructionOfSteps]⟩

end FlowData

end CoreLean.WilsonLoop
