module

public import CoreLean.WilsonLoop.Core.CarriedStep

/-!
# The factor of a history — `exp(c A(φ_n, U_n))` times the function under the operation

Core `thm:step-density` (`Continuum Limit Drafts/BALABAN_CORE.tex`) multiplies, in each term of
the density `Tϱ_n` after the step, the function under the operation by
`exp(c_{n+1} A(φ_{n+1}, U_{n+1}))`, with the coefficient `c_{n+1} = g_n⁻² − g_{n+1}⁻² − β_{n+1} −
β^c_{n+1}` (`eq:coupling-defect`) and the background `U_{n+1}` and the cut-off function `φ_{n+1}`
of the new term; the result `F_{n+1}Tϱ_n` is a density of the order `n + 1`.  [WL]
(`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, §4.1, "Histories which are not
flows") uses this for all the histories `h = (x_0, …, x_k)`: `ϱ^h_{j+1} = 𝐑 F_{j+1} T ϱ^h_j`, with
the factor

`exp[(x_j − x_{j+1} − β_{j+1} − β^c_{j+1}) A(φ_{j+1}, U_{j+1})]`   ([WL] `eq:history-factor`).

The factor is `1` when the coefficient vanishes (the history is a flow).  This file defines the
factor of a term of a density of the order `n` for an arbitrary real coefficient `c`, and the term
and the density multiplied by it.

## Main definitions

* `CoreLean.WilsonLoop.CoreTerm.historyFactor t c`: the function `exp(c A(φ_n, U_n))` of the fields
  of a term.
* `CoreLean.WilsonLoop.CoreTerm.mulFactor t c`: the term whose integrand is that of `t` times the
  factor (`CoreTerm.mulIntegrand`).
* `CoreLean.WilsonLoop.Density.mulFactor ϱ c`: the density whose terms are multiplied by the
  factor (`F_{n+1}` of `thm:step-density` for `c = c_{n+1}`).

## Main statements

* `CoreTerm.measurable_historyFactor`: the factor is measurable, since the background is a
  measurable function of the fields (`CoreTerm.measurable_backgroundConfig`).
* `CoreTerm.historyFactor_eq_ofReal`: the factor is the real number `exp(c A(φ_n, U_n))`, the
  action being real on a gauge field with values in `G`.
* `CoreTerm.mulFactor_zero`, `CoreTerm.mulFactor_mulFactor`, `Density.mulFactor_zero`,
  `Density.mulFactor_mulFactor`: the factor of the coefficient `0` is `1`, and the factors
  multiply.
* `CoreTerm.isPositive_mulFactor`, `Density.isPositive_mulFactor`: the factor preserves positivity.
* `CoreTerm.historyFactor_eq_one_iff`: the factor is one exactly when the coefficient or the
  weighted action vanishes.
* `CoreTerm.historyFactor_newStepTerm`, `Density.historyFactor_term_step`: on the terms of
  `T ϱ_n` the factor reads the cut-off function `φ_{n+1}` of the new label (`Label.cutoff`, a
  cut-off function of the scale `n + 1`), as `thm:step-density` asks;
  `CoreTerm.historyFactor_newStepTerm_eq_one_iff`: there it is one exactly when the coefficient
  vanishes or the action of the plaquettes based in `Λ_{n+1}` vanishes at `U_{n+1}`.
* `Density.mulIntegrand_mulFactor`: the factor commutes with a further factor of the terms.

## Implementation notes

* The factor reads the cut-off function `φ_n` and the background of the term itself, so it is a
  function of the term and of the coefficient only; the coefficient is the same for all the terms
  of the density.  The new terms of a step carry the cut-off function `Label.cutoff` of their label
  at the new scale (`CoreTerm.cutoff_newStepTerm_succ`), so that on `T ϱ_n` the factor is the
  Core's.
* At the order `n = 0` the cut-off function `φ_0` is not constrained by `IsDensityTerm` (its clause
  (i) asks for `1 ≤ j ≤ n`); the term `initialTerm` of `ϱ₀` has `φ_0 = 0`, so that its factor is
  `1`.  The Core applies the factor to the terms after a step, of the orders `n ≥ 1`.
* The multiplied density keeps its couplings: that the multiplied terms are those of a density
  with the couplings of the history ([WL] `eq:history-coupling`) is the content of Core
  `thm:step-density` and the remark after it, which the step states.
-/

@[expose] public section

open MeasureTheory

open scoped ComplexOrder ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {n : ℕ}

namespace CoreTerm

variable (t : CoreTerm C G n)

/-- **The factor of a history at the coefficient `c`** (Core, `thm:step-density`, the factor of
`F_{n+1}` at the coefficient `c_{n+1}` of `eq:coupling-defect`; [WL] `eq:history-factor`):
`exp(c A(φ_n, U_n))`, with the cut-off function `φ_n` and the background `U_n` of the term at the
field.  At the order `0` the cut-off function `φ_0` is unconstrained; it is `0`, and the factor
`1`, for the term of `ϱ₀`.

The factor reads the cut-off function `φ_n` of the action of the term.  On the new terms of a step,
where `F_{n+1}` is applied, it is a cut-off function of the label (`CoreTerm.isCutoff_newStepTerm`,
`Density.isCutoff_term_step`).  After the operation `𝐑` it need not be: the new label grows `Λ_n`
by the components of the first class (`Label.rLabel_Λ_self`), while the parts of `𝐑` keep the
action of `τ_t` (`CoreTerm.action_rOperationCoreTerm`), so `φ_n` of a term of `𝐑ϱ` is not a
cut-off function of its label.  This is harmless here, `F` reading `φ_{n+1}` before `𝐑`; a user of
the cut-off function should take it from `Density.isCutoff_term_step`, not from the label of an
arbitrary term. -/
def historyFactor (c : ℝ) (x : t.Field) : ℂ :=
  Complex.exp (c * weightedAction (t.action.cutoff n) (t.backgroundConfig x))

/-- The factor of a history is a measurable function of the fields. -/
@[fun_prop]
theorem measurable_historyFactor (c : ℝ) : Measurable (t.historyFactor c) :=
  Complex.measurable_exp.comp
    (measurable_const.mul ((continuous_weightedAction _).measurable.comp
      t.measurable_backgroundConfig))

/-- **The factor of a history is the real number `exp(c A(φ_n, U_n))`**: the action is real on a
gauge field with values in `G`. -/
theorem historyFactor_eq_ofReal (c : ℝ) (x : t.Field) :
    t.historyFactor c x =
      Real.exp (c * (weightedAction (t.action.cutoff n) (t.backgroundConfig x)).re) := by
  set A := weightedAction (t.action.cutoff n) (t.backgroundConfig x)
  have hA : A = (A.re : ℂ) :=
    Complex.ext rfl (by rw [Complex.ofReal_im, im_weightedAction_eq_zero _
      (t.isGField_backgroundConfig x).gauge])
  rw [historyFactor, Complex.ofReal_exp, Complex.ofReal_mul, ← hA]

/-- The factor of a history is a positive real number. -/
theorem historyFactor_pos (c : ℝ) (x : t.Field) : 0 < t.historyFactor c x := by
  rw [historyFactor_eq_ofReal]
  exact Complex.zero_lt_real.2 (Real.exp_pos _)

/-- The factor of the coefficient `0` is `1`. -/
@[simp]
theorem historyFactor_zero : t.historyFactor 0 = 1 := by
  ext x
  simp [historyFactor]

/-- The factors of two coefficients multiply to the factor of their sum. -/
theorem historyFactor_add (c c' : ℝ) :
    t.historyFactor (c + c') = t.historyFactor c * t.historyFactor c' := by
  ext x
  simp only [historyFactor, Pi.mul_apply, Complex.ofReal_add, add_mul, Complex.exp_add]

/-- **The factor of a history is one exactly when the coefficient or the action vanishes**: at a
field, `exp(c A(φ_n, U_n)) = 1` iff `c = 0` or `A(φ_n, U_n) = 0`.  So the factor of a non-zero
coefficient differs from one wherever the action weighted by the cut-off function does not
vanish. -/
theorem historyFactor_eq_one_iff (c : ℝ) (x : t.Field) :
    t.historyFactor c x = 1 ↔
      c = 0 ∨ (weightedAction (t.action.cutoff n) (t.backgroundConfig x)).re = 0 := by
  rw [historyFactor_eq_ofReal, ← Complex.ofReal_one, Complex.ofReal_inj, Real.exp_eq_one_iff,
    mul_eq_zero]

/-- The factor of a term with a further factor in its integrand is that of the term: it reads the
action and the background only. -/
@[simp]
theorem historyFactor_mulIntegrand (f : t.Field → ℂ) (hf : Measurable f) (c : ℝ) :
    (t.mulIntegrand f hf).historyFactor c = t.historyFactor c :=
  rfl

/-- **The term multiplied by the factor of a history** (Core, `thm:step-density`, a term of
`F_{n+1}Tϱ_n`; [WL] `eq:history-factor`): the term whose integrand is that of `t` times
`exp(c A(φ_n, U_n))`, with the same fields, measure, label, action and state. -/
def mulFactor (c : ℝ) : CoreTerm C G n :=
  t.mulIntegrand (t.historyFactor c) (t.measurable_historyFactor c)

/-- The integrand of the multiplied term. -/
@[simp]
theorem integrand_mulFactor (c : ℝ) (x : t.Field) :
    (t.mulFactor c).integrand x = t.integrand x * t.historyFactor c x :=
  rfl

/-- The multiplied term has the state of the term. -/
@[simp]
theorem state_mulFactor (c : ℝ) : (t.mulFactor c).state = t.state :=
  rfl

/-- The multiplied term has the action of the term. -/
@[simp]
theorem action_mulFactor (c : ℝ) : (t.mulFactor c).action = t.action :=
  rfl

/-- The multiplied term has the factors of the term. -/
@[simp]
theorem historyFactor_mulFactor (c c' : ℝ) :
    (t.mulFactor c).historyFactor c' = t.historyFactor c' :=
  rfl

/-- **The factor of the coefficient `0` is `1`**: the factor leaves the term as it is when
`c_{n+1} = 0` (Core, `thm:step-density`: "then `c_{n+1} = 0` and `F_{n+1}Tϱ_n = Tϱ_n`"; [WL],
after `eq:history-factor`: "if `h` is a flow, the factor is one at every step"). -/
@[simp]
theorem mulFactor_zero : t.mulFactor 0 = t :=
  (t.mulIntegrand_congr _ measurable_const t.historyFactor_zero).trans t.mulIntegrand_one

/-- **The factors multiply**: multiplying by the factors of `c` and of `c'` is multiplying by the
factor of `c + c'`. -/
theorem mulFactor_mulFactor (c c' : ℝ) : (t.mulFactor c).mulFactor c' = t.mulFactor (c + c') :=
  (t.mulIntegrand_mulIntegrand _ (t.historyFactor c') _ _).trans
    (t.mulIntegrand_congr _ _ (t.historyFactor_add c c').symm)

/-- **The factor commutes with a further factor of the integrand**: multiplying by `f` and then by
the factor of a history is multiplying by the factor and then by `f`. -/
theorem mulIntegrand_mulFactor (f : t.Field → ℂ) (hf : Measurable f) (c : ℝ) :
    (t.mulIntegrand f hf).mulFactor c = (t.mulFactor c).mulIntegrand f hf :=
  ((t.mulIntegrand_mulIntegrand _ _ hf _).trans (t.mulIntegrand_congr _ _ (mul_comm _ _))).trans
    (t.mulIntegrand_mulIntegrand _ _ _ hf).symm

/-- **The factor preserves positivity**: it is a positive real number at every field. -/
theorem isPositive_mulFactor {t : CoreTerm C G n} (ht : t.IsPositive) (c : ℝ) :
    (t.mulFactor c).IsPositive :=
  isPositive_mulIntegrand ht _ fun x ↦ (t.historyFactor_pos c x).le

end CoreTerm

namespace Density

variable (ϱ : Density C G n)

/-- **The density multiplied by the factor of a history** (Core, `thm:step-density`, the measure
`F_{n+1}Tϱ_n` at `c = c_{n+1}` of `eq:coupling-defect`; [WL] `eq:history-factor`, the factor
`F_{j+1}` of `ϱ^h_{j+1} = 𝐑 F_{j+1} T ϱ^h_j`, at `c = x_j − x_{j+1} − β_{j+1} − β^c_{j+1}`): every
term multiplied by `exp(c A(φ_n, U_n))`, with the couplings of `ϱ`. -/
def mulFactor (c : ℝ) : Density C G n where
  Index := ϱ.Index
  term ℓ := (ϱ.term ℓ).mulFactor c
  couplings := ϱ.couplings

/-- The terms of the multiplied density. -/
@[simp]
theorem term_mulFactor (c : ℝ) (ℓ : ϱ.Index) : (ϱ.mulFactor c).term ℓ = (ϱ.term ℓ).mulFactor c :=
  rfl

/-- The multiplied density has the couplings of the density. -/
@[simp]
theorem couplings_mulFactor (c : ℝ) : (ϱ.mulFactor c).couplings = ϱ.couplings :=
  rfl

instance [IsEmpty ϱ.Index] (c : ℝ) : IsEmpty (ϱ.mulFactor c).Index :=
  ‹IsEmpty ϱ.Index›

/-- The factor commutes with the change of the shared data: the terms do not read them. -/
@[simp]
theorem mulFactor_withCouplings (D : DensityCouplings N C) (c : ℝ) :
    (ϱ.withCouplings D).mulFactor c = (ϱ.mulFactor c).withCouplings D :=
  rfl

/-- **The factor of the coefficient `0` leaves the density as it is** (Core, `thm:step-density`:
`F_{n+1}Tϱ_n = Tϱ_n` when `c_{n+1} = 0`). -/
@[simp]
theorem mulFactor_zero : ϱ.mulFactor 0 = ϱ := by
  simp only [mulFactor, CoreTerm.mulFactor_zero]

/-- **The factors multiply** on a density. -/
theorem mulFactor_mulFactor (c c' : ℝ) : (ϱ.mulFactor c).mulFactor c' = ϱ.mulFactor (c + c') := by
  simp only [mulFactor, CoreTerm.mulFactor_mulFactor]

/-- **The factor commutes with a further factor of the terms** (the numerator of [WL]
`eq:numerator-integral`: `F_{n+1}` multiplies the terms of the density and of the numerator
alike). -/
theorem mulIntegrand_mulFactor (W : ∀ i, (ϱ.term i).Field → ℂ) (hW : ∀ i, Measurable (W i))
    (c : ℝ) : (ϱ.mulIntegrand W hW).mulFactor c = (ϱ.mulFactor c).mulIntegrand W hW := by
  simp only [mulFactor, mulIntegrand, CoreTerm.mulIntegrand_mulFactor]

/-- The factor preserves the positivity of a density. -/
theorem isPositive_mulFactor {ϱ : Density C G n} (h : ϱ.toDensityExpansion.IsPositive) (c : ℝ) :
    (ϱ.mulFactor c).toDensityExpansion.IsPositive := fun ℓ ↦
  CoreTerm.isPositive_mulFactor (h ℓ) c

end Density

/-! ### The factor of the new terms of a step -/

namespace CoreTerm

open HistoryTests

variable [NeZero N] [CompactSpace G.carrier] (t : CoreTerm C G n) (c : DensityConstants C G)
  (f : t.ComponentForm) {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}
  (T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk) (hT : T.HasReferenceFamilies)
  (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx) (t' : ℝ≥0∞)
  (Λ : Finset (C.r (n + 1) hk).Idx)

/-- **The factor of a new term of a step reads the cut-off function `φ_{n+1}` of the new label**
(Core, `thm:step-density`: "with the background `U_{n+1}` and the function `φ_{n+1}` of the new
term in `def:density`(i)"; [WL] `eq:history-factor`): `exp(a A(φ_{n+1}, U_{n+1}))` with
`φ_{n+1} = Label.cutoff` of the label of the step, a cut-off function of the scale `n + 1`
(`isCutoff_newStepTerm`). -/
theorem historyFactor_newStepTerm (a : ℝ) (y : (t.newStepTerm c f T hT Ω R t' Λ).Field) :
    (t.newStepTerm c f T hT Ω R t' Λ).historyFactor a y =
      Complex.exp (a * weightedAction ((t.label.step (.ofCascade Ω R Λ) T.hLR).cutoff (n + 1))
        ((t.newStepTerm c f T hT Ω R t' Λ).backgroundConfig y)) := by
  rw [historyFactor, cutoff_newStepTerm_succ, label_newStepTerm]

/-- **The factor of a new term is one exactly when the coefficient vanishes or the action of the
plaquettes based in `Λ_{n+1}` vanishes at the background** (`historyFactor_eq_one_iff`): the
factor of a non-zero coefficient is not one wherever `A(𝟏_{Λ_{n+1}}, U_{n+1}) ≠ 0`. -/
theorem historyFactor_newStepTerm_eq_one_iff (a : ℝ)
    (y : (t.newStepTerm c f T hT Ω R t' Λ).Field) :
    (t.newStepTerm c f T hT Ω R t' Λ).historyFactor a y = 1 ↔
      a = 0 ∨ (weightedAction ((t.label.step (.ofCascade Ω R Λ) T.hLR).cutoff (n + 1))
        ((t.newStepTerm c f T hT Ω R t' Λ).backgroundConfig y)).re = 0 := by
  rw [historyFactor_eq_one_iff, cutoff_newStepTerm_succ, label_newStepTerm]

end CoreTerm

namespace Density

variable [NeZero N] [CompactSpace G.carrier] {ϱ : Density C G n} {c : DensityConstants C G}
  {hk : n < C.k} (σ : ϱ.StepData c hk)

/-- **The factor `F_{n+1}` of a term of `T ϱ_n` reads a cut-off function of its label** (Core,
`thm:step-density`; [WL] `eq:history-factor`): on the term `p` it is `exp(a A(φ, U_{n+1}))` with
`φ` a cut-off function of the scale `n + 1` of the label of the term (`Label.IsCutoff`), namely
`Label.cutoff`. -/
theorem historyFactor_term_step (p : (ϱ.step σ).Index) (a : ℝ) :
    ((ϱ.step σ).term p).label.IsCutoff (n + 1) hk (((ϱ.step σ).term p).label.cutoff (n + 1)) ∧
      ((ϱ.step σ).term p).historyFactor a = fun y ↦
        Complex.exp (a * weightedAction (((ϱ.step σ).term p).label.cutoff (n + 1))
          (((ϱ.step σ).term p).backgroundConfig y)) :=
  ⟨Label.isCutoff_cutoff _ _ _,
    funext fun y ↦ CoreTerm.historyFactor_newStepTerm _ _ _ _ _ _ _ _ _ _ y⟩

end Density

end WilsonLoop

end CoreLean
