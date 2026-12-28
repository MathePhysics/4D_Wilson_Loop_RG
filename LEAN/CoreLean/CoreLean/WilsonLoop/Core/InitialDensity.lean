module

public import CoreLean.WilsonLoop.Core.DensityWithCouplings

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
  choice of numbers and spaces (Core, the proof of `thm:inductive`);
  `CoreLean.WilsonLoop.Density.isDensity_initial_withCouplings`: so it is with all shared data with
  the coupling `g₀`.
* `CoreLean.WilsonLoop.Density.initialWeight_smul`: the weight of `ϱ₀` is gauge invariant.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N}

namespace Density

/-- The weight `exp(−g₀⁻² A(V₀))` of the density `ϱ₀` at a gauge field `V₀` of `T^{(0)}`. -/
def initialWeight (g₀ : ℝ) (V : GField G (C.cellNum 0)) : ℂ :=
  Complex.exp (-weightedAction (fun _ ↦ (g₀ ^ 2)⁻¹) (V.cast C.cellNum_zero).toConfig)

/-- The weight of `ϱ₀` is a continuous function of the gauge field. -/
theorem continuous_initialWeight (g₀ : ℝ) : Continuous (initialWeight (C := C) (G := G) g₀) :=
  Complex.continuous_exp.comp ((continuous_weightedAction _).neg.comp
    (GField.continuous_toConfig.comp (GField.continuous_cast _)))

/-- The weight of `ϱ₀` is a measurable function of the gauge field. -/
theorem measurable_initialWeight (g₀ : ℝ) : Measurable (initialWeight (C := C) (G := G) g₀) :=
  (continuous_initialWeight g₀).measurable

/-- **The weight of `ϱ₀` is at most `1`**: the action of a gauge field with values in `G` has a
nonnegative real part (`re_plaquetteAction_nonneg`, `lem:action`(i)). -/
theorem norm_initialWeight_le_one [NeZero N] (g₀ : ℝ) (V : GField G (C.cellNum 0)) :
    ‖initialWeight g₀ V‖ ≤ 1 := by
  rw [initialWeight, Complex.norm_exp, Real.exp_le_one_iff, Complex.neg_re, neg_nonpos]
  exact re_plaquetteAction_nonneg (fun _ ↦ inv_nonneg.2 (sq_nonneg _))
    (GField.isGaugeField_toConfig _)

/-- The weight of `ϱ₀` is integrable for the product of the Haar measures: it is bounded. -/
theorem integrable_initialWeight [CompactSpace G.carrier] [NeZero N] (g₀ : ℝ) :
    Integrable (initialWeight (C := C) (G := G) g₀) (haarField G (C.cellNum 0)) :=
  .of_bound (measurable_initialWeight g₀).aestronglyMeasurable 1
    (.of_forall (norm_initialWeight_le_one g₀))

/-- **The weight of `ϱ₀` is gauge invariant** (Core `lem:action`(ii)). -/
@[simp]
theorem initialWeight_smul (g₀ : ℝ) (u : GaugeTransform G.carrier (C.cellNum 0))
    (V : GField G (C.cellNum 0)) : initialWeight g₀ (u • V) = initialWeight g₀ V := by
  simp only [initialWeight, GField.toConfig_cast, GField.toConfig_smul_eq_gauge,
    Config.cast_gauge, weightedAction_gauge]

end Density

variable [CompactSpace G.carrier] [NeZero N]

namespace Density

/-! ### The density `ϱ₀` of the order `0` -/

omit [NeZero N] in
/-- **The term of the density `ϱ₀`** (Core, the proof of `thm:inductive`): the label of the order
`0`, the gauge field `V₀` of `T^{(0)}` as its field with the product of the Haar measures (the
weight `CoreTerm.weight` of the measure is `1`), the identity map, the integrand
`e^{−g₀⁻² A(V₀)}`, the background `V₀`, and no terms besides the action. -/
@[simps -fullyApplied measure toBlock integrand label action state formation history weight]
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
  weight _ := 1
  measurable_weight := measurable_const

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
/-- The term of `ϱ₀` is `initialTerm g₀`. -/
@[simp]
theorem term_initial (g : ℕ → ℝ) (i : (initial (C := C) (G := G) g).Index) :
    (initial g).term i = initialTerm (g 0) :=
  rfl

omit [NeZero N] in
/-- `ϱ₀` has exactly one term. -/
instance (g : ℕ → ℝ) : Unique (initial (C := C) (G := G) g).Index :=
  inferInstanceAs (Unique PUnit)

omit [NeZero N] in
open scoped ComplexOrder in
/-- **`ϱ₀` is positive** (Core, `thm:inductive`(i), at the order `0`): its weight
`e^{−g₀⁻² A(V₀)}` is a positive real number, the action being real on a gauge field with values in
`G` (`im_weightedAction_eq_zero`). -/
theorem isPositive_initial (g : ℕ → ℝ) :
    (initial (C := C) (G := G) g).toDensityExpansion.IsPositive := fun _ V ↦ by
  change 0 ≤ Complex.exp (-weightedAction (fun _ ↦ (g 0 ^ 2)⁻¹) (V.cast C.cellNum_zero).toConfig)
  set A := weightedAction (fun _ ↦ (g 0 ^ 2)⁻¹) (V.cast C.cellNum_zero).toConfig
  have hA : A = (A.re : ℂ) := Complex.ext rfl (by
    rw [Complex.ofReal_im, im_weightedAction_eq_zero _ (GField.isGaugeField_toConfig _)])
  rw [hA, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
  exact Complex.zero_le_real.2 (Real.exp_pos _).le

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
  bddAbove_weight := ⟨1, by rintro _ ⟨V, rfl⟩; simp⟩
  cutoff _ _ h1 h0 := absurd (h1.trans h0) (by norm_num)
  background_isMinimal h := absurd h (by norm_num)
  background_eq_data _ _ := rfl
  data_eq_toBlock V b _ := by
    rw [initialTerm_data, initialTerm_toBlock]
    exact congrFun (congrFun (Data.ofZero_zero V) b.1) b.2
  hasHistories _ _ := trivial
  boundaryField_eq _ := rfl
  componentForm := ⟨DensityTerm.ComponentForm.ofOrdZero _ (MeasurableEquiv.refl _)
    (MeasurePreserving.id _) fun _ ↦ rfl⟩
  ae_history := Filter.Eventually.of_forall fun _ _ _ ↦ Set.mem_univ _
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

/-- **`ϱ₀` is a density of the order `0` for all shared data with its coupling `g₀`** (Core, the
proof of `thm:inductive`: "it has one term, with the empty label, the background `V₀`, the Haar
measure as its operation, and no terms in the exponent besides the action"), for every choice of
numbers and spaces: the families and coefficients are read at the scales `1 ≤ j ≤ 0` only, of
which there are none. -/
theorem isDensity_initial_withCouplings (g : ℕ → ℝ) (c : DensityConstants C G)
    (S : DensitySpaces N C) {D : DensityCouplings N C} (hD : D.coupling 0 = g 0) :
    ((initial (C := C) (G := G) g).withCouplings D).IsDensity c S where
  regular _ _ h1 h0 := absurd (h1.trans h0) (by norm_num)
  regular_sum _ _ h1 h0 := absurd (h1.trans h0) (by norm_num)
  regularC _ _ h1 h0 := absurd (h1.trans h0) (by norm_num)
  regularC_sum _ _ h1 h0 := absurd (h1.trans h0) (by norm_num)
  real := DensityCouplings.isRealOnReal_zero _ _
  term _ := (isDensityTerm_initialTerm g c S).of_exponent_eq_of_ord_zero
    (CoreTerm.exponent_congr_of_ord_zero _ hD.symm)

/-- **`ϱ₀` is a density of the order `0`**, with its own shared data, for every choice of numbers
and spaces. -/
theorem isDensity_initial (g : ℕ → ℝ) (c : DensityConstants C G) (S : DensitySpaces N C) :
    (initial (C := C) (G := G) g).IsDensity c S :=
  isDensity_initial_withCouplings g c S (D := _) rfl

end Density

end WilsonLoop

end CoreLean
