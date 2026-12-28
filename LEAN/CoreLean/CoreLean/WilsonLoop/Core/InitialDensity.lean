module

public import CoreLean.WilsonLoop.Core.Density

@[expose] public section

/-!
# The density `ϱ₀` of the order `0` — the first density of the Core

The construction of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of
`thm:inductive`) starts from the measure `ϱ₀ = e^{−g₀⁻² A(V₀)} dV₀` on the gauge fields of
`T^{(0)}`: a density with one term, with the empty label, the background `V₀`, the Haar measure as
its operation, and no terms in the exponent besides the action.  This file defines it and proves
that it is a density of the order `0` (`Core/Density.lean`, `def:density`).

## Main definitions

* `CoreLean.WilsonLoop.Density.initialWeight`: the weight `exp(−g₀⁻² A(V₀))`.
* `CoreLean.WilsonLoop.Density.initialTerm`: the term of `ϱ₀`.
* `CoreLean.WilsonLoop.Density.initial`: the density `ϱ₀` of the order `0`.

## Main results

* `CoreLean.WilsonLoop.Density.isDensityTerm_initialTerm`,
  `CoreLean.WilsonLoop.Density.isDensity_initial`: `ϱ₀` is a density of the order `0`, for every
  choice of numbers and spaces (Core, the proof of `thm:inductive`).
-/

open MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N}

namespace Density

/-- The weight `exp(−g₀⁻² A(V₀))` of the density `ϱ₀` at a gauge field `V₀` of `T^{(0)}`. -/
def initialWeight (g₀ : ℝ) (V : GField G (C.cellNum 0)) : ℂ :=
  Complex.exp (-weightedAction (fun _ ↦ (g₀ ^ 2)⁻¹) (V.cast C.cellNum_zero).toConfig)

/-- The weight of `ϱ₀` is a measurable function of the gauge field. -/
theorem measurable_initialWeight (g₀ : ℝ) : Measurable (initialWeight (C := C) (G := G) g₀) :=
  (Complex.continuous_exp.comp ((continuous_weightedAction _).neg.comp
    (GField.continuous_toConfig.comp (GField.continuous_cast _)))).measurable

end Density

variable [CompactSpace G.carrier] [NeZero N]

namespace Density

/-! ### The density `ϱ₀` of the order `0` -/

omit [NeZero N] in
/-- **The term of the density `ϱ₀`** (Core, the proof of `thm:inductive`): the label of the order
`0`, the gauge field `V₀` of `T^{(0)}` as its field with the product of the Haar measures, the
identity map, the integrand `e^{−g₀⁻² A(V₀)}`, the background `V₀`, and no terms besides the
action. -/
@[simps -fullyApplied measure toBlock integrand label action state formation history]
def initialTerm (g₀ : ℝ) : CoreTerm C G 0 where
  Field := GField G (C.cellNum 0)
  measure := haarField G (C.cellNum 0)
  toBlock := id
  measurable_toBlock := measurable_id
  integrand := initialWeight g₀
  measurable_integrand := measurable_initialWeight g₀
  label := Label.zero C
  Pending := PUnit
  action := TermAction.ofCutoff (fun _ _ ↦ 0) 0
  state V := ⟨Data.ofZero V, SupportField.restrict _ (Data.ofZero V).background, 0, PUnit.unit, 0⟩
  measurable_state := by
    have hd : Measurable (Data.ofZero : GField G (C.cellNum 0) → Data G C.toScales) :=
      (continuous_mulSingle (A := fun j ↦ GField G (C.cellNum j)) 0).measurable
    exact hd.termStateMk ((GField.measurable_restrict _).comp
      (Data.continuous_background.measurable.comp hd)) measurable_const measurable_const
      measurable_const
  formation := .zero
  history := Set.univ
  measurableSet_history := MeasurableSet.univ

omit [NeZero N] in
/-- The data of the term of `ϱ₀` at `V₀` are the data `Data.ofZero V₀` of the order `0`. -/
@[simp]
theorem initialTerm_data (g₀ : ℝ) : (initialTerm (C := C) (G := G) g₀).data = Data.ofZero :=
  rfl

omit [NeZero N] in
/-- The background of the term of `ϱ₀` is the datum `V₀`, on `W⁺ = 𝕋`. -/
@[simp]
theorem initialTerm_background (g₀ : ℝ) :
    (initialTerm (C := C) (G := G) g₀).background =
      fun V ↦ SupportField.restrict _ (Data.ofZero V).background :=
  rfl

omit [NeZero N] in
/-- The term of `ϱ₀` has no fluctuation fields. -/
@[simp]
theorem initialTerm_fluct (g₀ : ℝ) : (initialTerm (C := C) (G := G) g₀).fluct = 0 :=
  rfl

omit [NeZero N] in
/-- The term of `ϱ₀` has no pending variables. -/
@[simp]
theorem initialTerm_pending (g₀ : ℝ) :
    (initialTerm (C := C) (G := G) g₀).pending = fun _ ↦ PUnit.unit :=
  rfl

omit [NeZero N] in
/-- The term of `ϱ₀` has no boundary fields. -/
@[simp]
theorem initialTerm_boundaryField (g₀ : ℝ) :
    (initialTerm (C := C) (G := G) g₀).boundaryField = 0 :=
  rfl

omit [NeZero N] in
/-- **The density `ϱ₀` of the order `0`** (Core, `thm:inductive`; [WL] `def:construction`): the
measure `e^{−g₀⁻² A(V₀)} dV₀` on the gauge fields of `T^{(0)}`, with the one term
`initialTerm g₀`.  The couplings `g` are those of the system of parameters; `ϱ₀` reads `g₀`
only. -/
def initial (g : ℕ → ℝ) : Density C G 0 where
  Index := PUnit
  term _ := initialTerm (g 0)
  couplings := DensityCouplings.ofCoupling g

omit [NeZero N] in
/-- The background of the term of `ϱ₀` is its field `V₀`. -/
theorem backgroundConfig_initialTerm (g₀ : ℝ) :
    (initialTerm g₀).backgroundConfig =
      fun V : GField G (C.cellNum 0) ↦ (V.cast C.cellNum_zero).toConfig := by
  funext V
  rw [CoreTerm.backgroundConfig_eq, CoreTerm.backgroundField_eq, initialTerm_background,
    initialTerm_data]
  exact congrArg GField.toConfig
    ((SupportField.extend_restrict (Data.ofZero V).background).trans (Data.background_ofZero V))

/-- **The term of `ϱ₀` is a term of a density of the order `0`** (Core, the proof of
`thm:inductive`), for every choice of numbers and spaces. -/
theorem isDensityTerm_initialTerm (g : ℕ → ℝ) (c : DensityConstants C G)
    (S : DensitySpaces N C) :
    (initialTerm (g 0)).IsDensityTerm c (DensityCouplings.ofCoupling g) S where
  integrand_eq V := by
    rw [Set.indicator_of_mem (by rw [initialTerm_history]; trivial), initialTerm_integrand,
      CoreTerm.exponent, TermAction.eval_of_ord_zero, TermAction.relicPart_of_ord_zero,
      backgroundConfig_initialTerm]
    simp [initialWeight, coreIntegrand]
  cutoff _ _ h1 h0 := absurd (h1.trans h0) (by norm_num)
  background_isMinimal h := absurd h (by norm_num)
  background_eq_data _ _ := rfl
  data_eq_toBlock V b _ := by
    rw [initialTerm_data, initialTerm_toBlock]
    exact congrFun (congrFun (Data.ofZero_zero V) b.1) b.2
  hasHistory_of_mem _ _ := trivial
  boundaryField_eq _ := rfl
  componentForm := ⟨DensityTerm.ComponentForm.ofOrdZero _ (MeasurableEquiv.refl _)
    (MeasurePreserving.id _) fun _ ↦ rfl⟩
  ae_history := Filter.Eventually.of_forall fun _ _ ↦ Set.mem_univ _
  collection := TermAction.isCollection_of_ord_zero _ _
  rTerm j := j.elim0
  boundary j := j.elim0
  rTerm_open j := j.elim0
  boundary_pending j := j.elim0
  relic _ hr := by simp at hr
  relic_cube _ hr := by simp at hr
  boundary_readsOn j := j.elim0
  relic_readsOn _ hr := by simp at hr
  boundary_rotated j := j.elim0
  relic_rotated _ hr := by simp at hr
  fluct_eq_zero _ _ _ h1 h0 _ _ _ _ := absurd (h1.trans h0) (by norm_num)
  backgroundIn _ _ _ :=
    { regular := fun j ↦ j.elim0
      rTerm := fun j ↦ j.elim0
      boundary := fun j ↦ j.elim0
      relic := fun _ hr ↦ by simp at hr }
  boundary_collected j := j.elim0
  real := TermAction.isRealOnReal_zero _ _
  fluct_mem _ _ _ _ _ := G.zero_mem_lie
  boundaryField_mem _ _ _ _ _ := G.zero_mem_lie

/-- **`ϱ₀` is a density of the order `0`** (Core, the proof of `thm:inductive`: "it has one term,
with the empty label, the background `V₀`, the Haar measure as its operation, and no terms in the
exponent besides the action"), for every choice of numbers and spaces. -/
theorem isDensity_initial (g : ℕ → ℝ) (c : DensityConstants C G) (S : DensitySpaces N C) :
    (initial (C := C) (G := G) g).IsDensity c S where
  regular _ _ h1 h0 := absurd (h1.trans h0) (by norm_num)
  regular_sum _ _ h1 h0 := absurd (h1.trans h0) (by norm_num)
  regularC _ _ h1 h0 := absurd (h1.trans h0) (by norm_num)
  regularC_sum _ _ h1 h0 := absurd (h1.trans h0) (by norm_num)
  real := DensityCouplings.isRealOnReal_zero _ _
  term _ := isDensityTerm_initialTerm g c S

end Density

end WilsonLoop

end CoreLean
