module

public import CoreLean.Lattice
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Instances.Matrix

/-!
# The weighted actions and the position-dependent coupling

The densities of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:density`) and of [WL]
(`eq:effective-action`, `eq:regular-part`) carry the action with the plaquette at `x` weighted by a
function of `x`: the position-dependent coupling `g_j(x)⁻²` ([WL] `eq:position-coupling`; Core
`def:density`(i)) and the cut-off functions `φ_j`; the weight of the box of the operation `𝐑`
(Core `sec:normalised-weight`, `def:box-weight`) carries the action `A(ζ, U)` with the plaquette `p`
weighted by `ζ(p)`.  This file defines the action weighted by plaquettes on upstream's lattice
(`CoreLean.Lattice`), with its linearity in the weight, its gauge invariance and its reality, the
action weighted by sites as its specialisation, and the position-dependent coupling with its
closed form (Core `eq:coupling-function`).

## Main definitions

* `CoreLean.WilsonLoop.plaquetteAction ζ U`: `A(ζ, U) = ∑_p ζ(p) (1 - tr Re U(∂p))`.
* `CoreLean.WilsonLoop.weightedAction w U`: `A(w, U) = ∑_p w(x_p) (1 - tr Re U(∂p))`, the
  plaquette-weighted action for the weight `p ↦ w(x_p)`.
* `CoreLean.WilsonLoop.invCouplingSq g φ j x`: `g_j(x)⁻²`.

## Main results

* `CoreLean.continuous_actionTerm`, `CoreLean.continuous_action`,
  `CoreLean.WilsonLoop.continuous_plaquetteAction`: continuity in the configuration.
* `CoreLean.WilsonLoop.plaquetteAction_one`: `A(1, U) = A(U)`; `plaquetteAction_add`, `_smul`,
  `_sub`: linearity in the weight.
* `CoreLean.WilsonLoop.plaquetteAction_gauge`: gauge invariance under complex gauge
  transformations (Core `lem:action`(ii)); `CoreLean.WilsonLoop.actionTerm_gauge`, the same for
  each summand.
* `CoreLean.WilsonLoop.im_plaquetteAction_eq_zero`: the weighted action of a gauge field is real
  (Core `lem:action`(i)).
* The same statements for `weightedAction`, as specialisations.
* `CoreLean.WilsonLoop.invCouplingSq_eq`: Core `eq:coupling-function`.

## Implementation notes

The action is upstream's `CoreLean.action`, with the normalised trace; `plaquetteAction` weights
its summands `CoreLean.actionTerm`.  A plaquette `p_{μν}(x)` is the triple `(x, μ, ν)`, as in
`plaquettesIn` and `plaqDev`; only the positive plaquettes, `μ < ν`, enter.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

section Continuity

variable {N n : ℕ}

/-- The summand of the action for a plaquette is a continuous function of the configuration. -/
@[fun_prop]
theorem continuous_actionTerm [NeZero n] (μ ν : Fin 4) (x : Site n) :
    Continuous fun U : Config N n ↦ actionTerm U μ ν x := by
  unfold actionTerm ntr reW
  simp only [plaq_eq]
  fun_prop

end Continuity

namespace WilsonLoop

variable {N n : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The weighted action -/

section WeightedAction

variable [NeZero n]

/-- **The action with the plaquette `p` weighted by `ζ(p)`** (Core, `sec:normalised-weight`: the
action `A(ζ, U)` of `eq:action` with the plaquette `p` weighted by `ζ(p)`):
`A(ζ, U) = ∑_{p positive} ζ(p) (1 - tr Re U(∂p))`, the positive plaquette `p = p_{μν}(x)`,
`μ < ν`, written `(x, μ, ν)` as in `plaquettesIn`. -/
def plaquetteAction (ζ : Site n × Fin 4 × Fin 4 → ℝ) (U : Config N n) : ℂ :=
  ∑ x : Site n, ∑ μ : Fin 4, ∑ ν : Fin 4,
    if μ < ν then (ζ (x, μ, ν) : ℂ) * actionTerm U μ ν x else 0

/-- **The action with the plaquette at `x` weighted by `w(x)`** (Core, `def:density`(i), the
action `A(g(·)⁻², U)`; `A(φ_j, U)` in `def:density`(ii); [WL] `eq:effective-action`,
`eq:regular-part`): `A(w, U) = ∑_{p positive} w(x_p) (1 - tr Re U(∂p))`, `x_p` the base point of
the plaquette `p`; the plaquette-weighted action for the weight `p ↦ w(x_p)`. -/
def weightedAction (w : Site n → ℝ) (U : Config N n) : ℂ :=
  plaquetteAction (fun p ↦ w p.1) U

theorem weightedAction_eq_plaquetteAction (w : Site n → ℝ) (U : Config N n) :
    weightedAction w U = plaquetteAction (fun p ↦ w p.1) U := rfl

/-- The plaquette-weighted action is a continuous function of the configuration. -/
@[fun_prop]
theorem continuous_plaquetteAction (ζ : Site n × Fin 4 × Fin 4 → ℝ) :
    Continuous (plaquetteAction (N := N) ζ) := by
  unfold plaquetteAction
  refine continuous_finsetSum _ fun x _ ↦ continuous_finsetSum _ fun μ _ ↦
    continuous_finsetSum _ fun ν _ ↦ ?_
  split_ifs
  · exact continuous_const.mul (continuous_actionTerm μ ν x)
  · exact continuous_const

/-- The weighted action is a continuous function of the configuration. -/
@[fun_prop]
theorem continuous_weightedAction (w : Site n → ℝ) :
    Continuous (weightedAction (N := N) w) :=
  continuous_plaquetteAction (N := N) fun p ↦ w p.1

/-- The action with the weight one is the action. -/
@[simp]
theorem plaquetteAction_one (U : Config N n) : plaquetteAction 1 U = action U := by
  simp [plaquetteAction, action]

/-- The action with the weight one is the action. -/
@[simp]
theorem weightedAction_one (U : Config N n) : weightedAction 1 U = action U :=
  plaquetteAction_one U

/-- The action is a continuous function of the configuration: `A = A(1, ·)`. -/
@[fun_prop]
theorem _root_.CoreLean.continuous_action : Continuous (action : Config N n → ℂ) := by
  simpa [funext plaquetteAction_one] using
    continuous_plaquetteAction (N := N) (1 : Site n × Fin 4 × Fin 4 → ℝ)

theorem plaquetteAction_add (ζ ζ' : Site n × Fin 4 × Fin 4 → ℝ) (U : Config N n) :
    plaquetteAction (ζ + ζ') U = plaquetteAction ζ U + plaquetteAction ζ' U := by
  simp only [plaquetteAction, ← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ ?_
  split_ifs <;> simp [add_mul]

theorem plaquetteAction_smul (c : ℝ) (ζ : Site n × Fin 4 × Fin 4 → ℝ) (U : Config N n) :
    plaquetteAction (c • ζ) U = c * plaquetteAction ζ U := by
  simp only [plaquetteAction, mul_sum]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ ?_
  split_ifs <;> simp [mul_assoc]

theorem plaquetteAction_sub (ζ ζ' : Site n × Fin 4 × Fin 4 → ℝ) (U : Config N n) :
    plaquetteAction (ζ - ζ') U = plaquetteAction ζ U - plaquetteAction ζ' U := by
  rw [sub_eq_add_neg, plaquetteAction_add, show -ζ' = (-1 : ℝ) • ζ' by simp,
    plaquetteAction_smul]
  push_cast
  ring

theorem weightedAction_add (w w' : Site n → ℝ) (U : Config N n) :
    weightedAction (w + w') U = weightedAction w U + weightedAction w' U :=
  plaquetteAction_add _ _ U

theorem weightedAction_smul (c : ℝ) (w : Site n → ℝ) (U : Config N n) :
    weightedAction (c • w) U = c * weightedAction w U :=
  plaquetteAction_smul c _ U

theorem weightedAction_sub (w w' : Site n → ℝ) (U : Config N n) :
    weightedAction (w - w') U = weightedAction w U - weightedAction w' U :=
  plaquetteAction_sub _ _ U

/-- The summands of the action are invariant under the complex gauge transformations. -/
theorem actionTerm_gauge (U : Config N n) (u : Site n → GLN) (μ ν : Fin 4) (x : Site n) :
    actionTerm (U.gauge u) μ ν x = actionTerm U μ ν x := by
  rw [actionTerm, actionTerm, plaq_gauge, reW_conj, ntr, trace_conj, ← ntr]

/-- `A(ζ, U^u) = A(ζ, U)` for every complex gauge transformation `u` (Core, `lem:action`(ii)). -/
theorem plaquetteAction_gauge (ζ : Site n × Fin 4 × Fin 4 → ℝ) (U : Config N n)
    (u : Site n → GLN) : plaquetteAction ζ (U.gauge u) = plaquetteAction ζ U := by
  simp only [plaquetteAction, actionTerm_gauge]

/-- `A(w, U^u) = A(w, U)` for every complex gauge transformation `u` (Core, `lem:action`(ii)). -/
theorem weightedAction_gauge (w : Site n → ℝ) (U : Config N n) (u : Site n → GLN) :
    weightedAction w (U.gauge u) = weightedAction w U :=
  plaquetteAction_gauge _ U u

omit [NeZero n] in
/-- The summand of the action at a unitary plaquette is real (Core, `lem:action`(i)); this holds in
particular at a gauge field (`plaq_mem_unitary`). -/
theorem im_actionTerm_eq_zero {U : Config N n} {μ ν : Fin 4} {x : Site n}
    (hp : ((plaq U μ ν x : GLN) : Matrix (Fin N) (Fin N) ℂ) ∈
      Matrix.unitaryGroup (Fin N) ℂ) :
    (actionTerm U μ ν x).im = 0 := by
  rw [actionTerm, ntr_reW_of_unitary _ hp]
  simp

/-- The plaquette-weighted action of a gauge field is real. -/
theorem im_plaquetteAction_eq_zero (ζ : Site n × Fin 4 × Fin 4 → ℝ) {U : Config N n}
    (hU : U.IsGaugeField) : (plaquetteAction ζ U).im = 0 := by
  simp only [plaquetteAction, Complex.im_sum]
  refine sum_eq_zero fun x _ ↦ sum_eq_zero fun μ _ ↦ sum_eq_zero fun ν _ ↦ ?_
  split_ifs
  · simp [Complex.mul_im, im_actionTerm_eq_zero (plaq_mem_unitary hU μ ν x)]
  · rfl

/-- The weighted action of a gauge field is real. -/
theorem im_weightedAction_eq_zero (w : Site n → ℝ) {U : Config N n} (hU : U.IsGaugeField) :
    (weightedAction w U).im = 0 :=
  im_plaquetteAction_eq_zero _ hU

end WeightedAction

/-! ### The position-dependent coupling -/

/-- **The position-dependent coupling** `g_j(x)⁻²` ([WL] `eq:position-coupling`; Core,
`def:density`(i)): `g_0(x)⁻² = g_0⁻²` and
`g_j(x)⁻² = g_{j-1}(x)⁻² - (g_{j-1}⁻² - g_j⁻²) φ_j(x)` for `j ≥ 1`, with the couplings `g_j` and
the cut-off functions `φ_j`. -/
def invCouplingSq (g : ℕ → ℝ) (φ : ℕ → Site n → ℝ) : ℕ → Site n → ℝ
  | 0 => fun _ ↦ (g 0 ^ 2)⁻¹
  | j + 1 => fun x ↦ invCouplingSq g φ j x - ((g j ^ 2)⁻¹ - (g (j + 1) ^ 2)⁻¹) * φ (j + 1) x

@[simp]
theorem invCouplingSq_zero (g : ℕ → ℝ) (φ : ℕ → Site n → ℝ) (x : Site n) :
    invCouplingSq g φ 0 x = (g 0 ^ 2)⁻¹ := rfl

theorem invCouplingSq_succ (g : ℕ → ℝ) (φ : ℕ → Site n → ℝ) (j : ℕ) (x : Site n) :
    invCouplingSq g φ (j + 1) x =
      invCouplingSq g φ j x - ((g j ^ 2)⁻¹ - (g (j + 1) ^ 2)⁻¹) * φ (j + 1) x := rfl

/-- **The closed form of the position-dependent coupling** (Core, `eq:coupling-function`):
`g_n(x)⁻² = g_n⁻² + ∑_{j=1}^{n} (g_{j-1}⁻² - g_j⁻²)(1 - φ_j(x))`. -/
theorem invCouplingSq_eq (g : ℕ → ℝ) (φ : ℕ → Site n → ℝ) (m : ℕ) (x : Site n) :
    invCouplingSq g φ m x =
      (g m ^ 2)⁻¹ + ∑ j ∈ range m, ((g j ^ 2)⁻¹ - (g (j + 1) ^ 2)⁻¹) * (1 - φ (j + 1) x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [invCouplingSq_succ, ih, sum_range_succ]
    ring

/-- Where every cut-off function equals one, the position-dependent coupling is the coupling
`g_n` (Core, after `eq:coupling-function`: "which is `g_n⁻²` on the intersection of the sets
`Λ_j^{∼-1}`"). -/
theorem invCouplingSq_of_forall_eq_one (g : ℕ → ℝ) (φ : ℕ → Site n → ℝ) (m : ℕ) {x : Site n}
    (h : ∀ j ∈ range m, φ (j + 1) x = 1) : invCouplingSq g φ m x = (g m ^ 2)⁻¹ := by
  rw [invCouplingSq_eq, sum_eq_zero fun j hj ↦ by rw [h j hj, sub_self, mul_zero], add_zero]

end WilsonLoop

end CoreLean
