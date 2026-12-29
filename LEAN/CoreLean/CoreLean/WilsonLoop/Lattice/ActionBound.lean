module

public import CoreLean.WilsonLoop.GaugeGroup.Trace
public import CoreLean.WilsonLoop.Lattice.WeightedAction

/-!
# The action of a gauge field is bounded

The summand `1 - tr Re U(∂p)` of the action (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`eq:action`) at a unitary plaquette is the real number `1 - re tr U(∂p)`, and the normalised trace
of a unitary matrix has modulus at most one (`CoreLean.norm_ntr_le_one`); so it lies in `[0, 2]`.
Hence the action of a gauge field on the finite torus, weighted by any function of the plaquettes,
is bounded by twice the total weight, independently of the configuration: the action of a
configuration on the finite torus is bounded (Core, the proof of `lem:step-term`, "The identity of
the step").

## Main statements

* `CoreLean.WilsonLoop.norm_actionTerm_le_two`: `|1 - tr Re U(∂p)| ≤ 2` at a unitary plaquette.
* `CoreLean.WilsonLoop.norm_plaquetteAction_le`: `|A(ζ, U)| ≤ 2 ∑_{p positive} |ζ(p)|` for a gauge
  field `U`.
* `CoreLean.WilsonLoop.norm_weightedAction_le`: `|A(w, U)| ≤ 12 ∑_x |w(x)|` for a gauge field `U`,
  the six positive plaquettes at `x` carrying the weight `w(x)`; so `|A(U)| ≤ 12 |𝕋|`
  (`CoreLean.WilsonLoop.norm_action_le`).

## References

* Core, `def:action`, `eq:action`, `lem:action`; the proof of `lem:step-term`.
-/

@[expose] public section

open Finset Matrix

namespace CoreLean

namespace WilsonLoop

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The summand of the action at a unitary plaquette has modulus at most two**: it is the real
number `1 - re tr U(∂p)` (`ntr_reW_of_unitary`) and `|tr U(∂p)| ≤ 1` (`norm_ntr_le_one`). -/
theorem norm_actionTerm_le_two {U : Config N n} {μ ν : Fin 4} {x : Site n}
    (hp : ((plaq U μ ν x : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ) :
    ‖actionTerm U μ ν x‖ ≤ 2 := by
  rw [actionTerm, ntr_reW_of_unitary _ hp]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, Complex.norm_real, Real.norm_eq_abs]
  linarith [(Complex.abs_re_le_norm (ntr ((plaq U μ ν x : GLN) : Mat))).trans (norm_ntr_le_one hp)]

variable [NeZero n]

/-- **The plaquette-weighted action of a gauge field is bounded by twice the total weight**:
`|A(ζ, U)| ≤ 2 ∑_{p positive} |ζ(p)|`, independently of the gauge field `U`
(`norm_actionTerm_le_two`). -/
theorem norm_plaquetteAction_le (ζ : Site n × Fin 4 × Fin 4 → ℝ) {U : Config N n}
    (hU : U.IsGaugeField) :
    ‖plaquetteAction ζ U‖ ≤
      2 * ∑ x : Site n, ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then |ζ (x, μ, ν)| else 0 := by
  simp only [plaquetteAction, mul_sum]
  refine (norm_sum_le _ _).trans <| sum_le_sum fun x _ ↦ (norm_sum_le _ _).trans <|
    sum_le_sum fun μ _ ↦ (norm_sum_le _ _).trans <| sum_le_sum fun ν _ ↦ ?_
  split_ifs
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_actionTerm_le_two (plaq_mem_unitary hU μ ν x))
      (abs_nonneg _)
  · simp

/-- **The weighted action of a gauge field is bounded**: `|A(w, U)| ≤ 12 ∑_x |w(x)|`,
independently of the gauge field `U`, the six positive plaquettes at the site `x` carrying the
weight `w(x)` (`norm_plaquetteAction_le`). -/
theorem norm_weightedAction_le (w : Site n → ℝ) {U : Config N n} (hU : U.IsGaugeField) :
    ‖weightedAction w U‖ ≤ 12 * ∑ x : Site n, |w x| := by
  refine (norm_plaquetteAction_le _ hU).trans_eq ?_
  simp only [Fin.sum_univ_four, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  norm_num
  ring

/-- **The action of a gauge field is bounded**: `|A(U)| ≤ 12 |𝕋|`, the six positive plaquettes
at each site of the torus contributing at most two each (`norm_weightedAction_le`). -/
theorem norm_action_le {U : Config N n} (hU : U.IsGaugeField) :
    ‖action U‖ ≤ 12 * Fintype.card (Site n) := by
  simpa using norm_weightedAction_le 1 hU

end WilsonLoop

end CoreLean
