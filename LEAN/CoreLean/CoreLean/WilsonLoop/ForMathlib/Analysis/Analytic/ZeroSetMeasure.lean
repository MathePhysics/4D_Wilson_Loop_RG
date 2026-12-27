module

public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.Haar.QuasiMeasurePreserving
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Topology.Compactness.Lindelof

/-!
# The zero set of a real-analytic function is a null set

A real-analytic function on a preconnected set of a finite-dimensional real vector space, which is
not identically zero there, vanishes only on a null set for every additive Haar measure.  In one
variable the zeros are isolated (`AnalyticOnNhd.preimage_zero_mem_codiscreteWithin`), hence
countable.  In several variables the statement follows by induction on the dimension: near a point
of the set, in a product of balls `I × B ⊆ ℝ × F`, the slices `t ↦ f (t, y)` vanish on a countable
set or on all of `I`, and the second happens only for the `y` of a zero set of `y ↦ f (t₁, y)` on
`B`, which is null by induction for a `t₁` at which this function is not identically zero; Fubini
(`MeasureTheory.Measure.prod_apply_symm`) gives a null set near the point, and a countable cover
(`measure_null_of_locally_null`) the whole statement.  That `f` is not identically zero near any
point of the set is the identity theorem
(`AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`).  A linear equivalence with
`Fin n → ℝ` is quasi-measure-preserving (`ContinuousLinearEquiv.quasiMeasurePreserving`), and a
continuous linear functional reduces vector values to real ones.  Openness of the set is not needed:
a function analytic on a preconnected set is analytic on the connected component of the open set of
its points of analyticity which contains it.

## Main statements

* `AnalyticOnNhd.countable_inter_preimage_zero`: in one variable, the zeros in a preconnected set
  of a function analytic there and not identically zero form a countable set.
* `AnalyticOnNhd.addHaar_inter_preimage_zero`: the zeros in a preconnected set of a real-analytic
  function which does not vanish identically there form a null set for every additive Haar measure.
* `AnalyticOnNhd.addHaar_inter_preimage_singleton`: the same for a level set.
* `AnalyticOnNhd.ae_mem_imp_ne`, `AnalyticOnNhd.ae_restrict_ne`, `AnalyticOnNhd.ae_ne`: the
  almost-everywhere forms.
* `AnalyticOnNhd.eqOn_zero_or_addHaar_inter_preimage_zero`: a real-analytic function on a
  preconnected set vanishes identically or almost nowhere;
  `AnalyticOnNhd.addHaar_inter_preimage_zero_eq_zero_iff` is the equivalence on an open set.

## References

* B. Mityagin, *The zero set of a real analytic function*, Math. Notes 107 (2020);
  arXiv:1512.07276.
-/

@[expose] public section

open MeasureTheory Set Module Filter Topology Metric

/-- **The zeros of an analytic function of one variable form a countable set**: the zeros in a
preconnected set `U` of a function analytic on `U` which does not vanish at a point of `U` are
isolated (`AnalyticOnNhd.preimage_zero_mem_codiscreteWithin`), so countable in a second countable
field. -/
theorem AnalyticOnNhd.countable_inter_preimage_zero {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SecondCountableTopology 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E}
    {U : Set 𝕜} (hf : AnalyticOnNhd 𝕜 f U) (hU : IsPreconnected U) {x : 𝕜} (hx : x ∈ U)
    (hfx : f x ≠ 0) : (U ∩ f ⁻¹' {0}).Countable := by
  have h := isDiscrete_of_codiscreteWithin (s := f ⁻¹' {0})
    (hf.preimage_zero_mem_codiscreteWithin hfx hx ⟨⟨x, hx⟩, hU⟩)
  rw [inter_comm]
  exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete h

namespace AnalyticOnNhd

section Induction

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  [SecondCountableTopology F]

/-- **The step of the induction on the dimension** (on `ℝ × F`): if the zeros in a connected open
set of `F` of every real-analytic function not identically zero there are `ν`-null, so are the
zeros in a connected open set `U` of `ℝ × F` of a real-analytic function not identically zero there,
for the product measure `volume × ν`.

Near a point `z = (t₀, y₀)` of `U`, take a product of balls `I × B ⊆ U`.  The function does not
vanish on `I × B` (the identity theorem), say at `(t₁, y₁)`.  For `y ∈ B` the slice
`t ↦ f (t, y)` vanishes either on a countable subset of `I`
(`AnalyticOnNhd.countable_inter_preimage_zero`) or on all of `I`, and then `f (t₁, y) = 0`, which
happens on a null set of `B` by hypothesis.  Fubini gives a null set of zeros in `I × B`. -/
private theorem measure_inter_preimage_zero_prod (ν : Measure F) [SFinite ν]
    (hF : ∀ (V : Set F) (g : F → ℝ), IsOpen V → IsPreconnected V → AnalyticOnNhd ℝ g V →
      ∀ y ∈ V, g y ≠ 0 → ν (V ∩ g ⁻¹' {0}) = 0)
    {U : Set (ℝ × F)} (hUo : IsOpen U) (hU : IsPreconnected U) {f : ℝ × F → ℝ}
    (hf : AnalyticOnNhd ℝ f U) {x : ℝ × F} (hx : x ∈ U) (hfx : f x ≠ 0) :
    (volume.prod ν) (U ∩ f ⁻¹' {0}) = 0 := by
  refine measure_null_of_locally_null _ fun z hz ↦ ?_
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hUo z hz.1
  refine ⟨U ∩ f ⁻¹' {0} ∩ ball z r, inter_mem_nhdsWithin _ (ball_mem_nhds z hr), ?_⟩
  -- the function does not vanish on the ball
  obtain ⟨w, hw, hfw⟩ : ∃ w ∈ ball z r, f w ≠ 0 := by
    by_contra! h
    exact hfx (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU hz.1
      (eventually_of_mem (ball_mem_nhds z hr) h) hx)
  have hZ : MeasurableSet (U ∩ f ⁻¹' {0} ∩ ball z r) := by
    have ho := hf.continuousOn.isOpen_inter_preimage hUo (isOpen_compl_singleton (x := (0 : ℝ)))
    rw [show U ∩ f ⁻¹' {0} = U \ (U ∩ f ⁻¹' {0}ᶜ) by ext; simp]
    exact (hUo.measurableSet.diff ho.measurableSet).inter measurableSet_ball
  rw [Measure.prod_apply_symm hZ]
  rw [← ball_prod_same] at hw hrU
  -- the slices vanish identically only over a null set
  have hY : ν (ball z.2 r ∩ (fun y ↦ f (w.1, y)) ⁻¹' {0}) = 0 :=
    hF _ _ isOpen_ball (convex_ball _ _).isPreconnected
      (fun y hy ↦ (hf _ (hrU (mk_mem_prod hw.1 hy))).comp (analyticAt_const.prod analyticAt_id))
      w.2 hw.2 hfw
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  refine measure_mono_null (fun y hy ↦ ?_) hY
  by_contra hy'
  have hsub : (fun t ↦ (t, y)) ⁻¹' (U ∩ f ⁻¹' {0} ∩ ball z r) ⊆
      ball z.1 r ∩ (fun t ↦ f (t, y)) ⁻¹' {0} ∩ {_t | y ∈ ball z.2 r} := by
    rintro t ⟨⟨-, ht⟩, htr⟩
    rw [← ball_prod_same] at htr
    exact ⟨⟨htr.1, ht⟩, htr.2⟩
  -- the factor `{_t | y ∈ ball z.2 r}`, constant in `t`, is `univ` or `∅` by the case below
  refine hy (measure_mono_null hsub ?_)
  by_cases hyB : y ∈ ball z.2 r
  · simp only [hyB, ofPred_true, inter_univ]
    exact (countable_inter_preimage_zero (f := fun t ↦ f (t, y))
      (fun t ht ↦ AnalyticAt.comp (g := f) (f := fun s : ℝ ↦ (s, y))
        (hf _ (hrU (mk_mem_prod ht hyB))) (analyticAt_id.prod analyticAt_const))
      (convex_ball _ _).isPreconnected hw.1 fun h ↦ hy' ⟨hyB, h⟩).measure_zero _
  · simp [hyB]

/-- The statement on `Fin n → ℝ` with the volume, by induction on `n`, through the product
`ℝ × (Fin n → ℝ)` (`measure_inter_preimage_zero_prod`). -/
private theorem volume_inter_preimage_zero_pi : ∀ (n : ℕ) (V : Set (Fin n → ℝ))
    (g : (Fin n → ℝ) → ℝ), IsOpen V → IsPreconnected V → AnalyticOnNhd ℝ g V →
      ∀ y ∈ V, g y ≠ 0 → volume (V ∩ g ⁻¹' {0}) = 0
  | 0, V, g, _, _, _, y, _, hgy => by
    rw [eq_empty_of_forall_notMem fun z (hz : z ∈ V ∩ g ⁻¹' {0}) ↦
      hgy (Subsingleton.elim z y ▸ hz.2), measure_empty]
  | n + 1, V, g, hVo, hV, hg, y, hy, hgy => by
    let e : (Fin (n + 1) → ℝ) ≃L[ℝ] ℝ × (Fin n → ℝ) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp [add_comm])
    have h := measure_inter_preimage_zero_prod volume (volume_inter_preimage_zero_pi n)
      (U := e.symm ⁻¹' V) (f := g ∘ e.symm) (hVo.preimage e.symm.continuous)
      (by simpa [← e.image_eq_preimage_symm] using hV.image _ e.continuous.continuousOn)
      (fun z hz ↦ (hg _ hz).comp (e.symm.analyticAt z)) (x := e y) (by simpa using hy)
      (by simpa using hgy)
    simpa [preimage_inter, ← preimage_comp, Function.comp_def] using
      (e.quasiMeasurePreserving volume (volume.prod volume)).preimage_null h

end Induction

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {U : Set E} {f : E → F} {x : E} {c : F}

/-- The statement for a real-valued function on an open set, through a linear equivalence with
`Fin n → ℝ` (`volume_inter_preimage_zero_pi`). -/
private theorem addHaar_inter_preimage_zero_of_isOpen (hUo : IsOpen U) (hU : IsPreconnected U)
    {g : E → ℝ} (hg : AnalyticOnNhd ℝ g U) (hx : x ∈ U) (hgx : g x ≠ 0) (μ : Measure E)
    [μ.IsAddHaarMeasure] : μ (U ∩ g ⁻¹' {0}) = 0 := by
  let e : E ≃L[ℝ] (Fin (finrank ℝ E) → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have h := volume_inter_preimage_zero_pi _ (e.symm ⁻¹' U) (g ∘ e.symm)
    (hUo.preimage e.symm.continuous)
    (by simpa [← e.image_eq_preimage_symm] using hU.image _ e.continuous.continuousOn)
    (fun z hz ↦ (hg _ hz).comp (e.symm.analyticAt z)) (e x) (by simpa using hx)
    (by simpa using hgx)
  simpa [preimage_inter, ← preimage_comp, Function.comp_def] using
    (e.quasiMeasurePreserving μ volume).preimage_null h

/-- **The zero set of a real-analytic function is a null set**: the zeros in a preconnected set `U`
of a finite-dimensional real space of a function real-analytic on `U`, with values in a real normed
space, which does not vanish at a point of `U`, form a null set for every additive Haar measure.

A continuous linear functional `φ` which does not vanish at `f x` reduces the statement to the
real-valued `φ ∘ f` (`exists_dual_vector`).  This function is analytic on an open set, the points
where it is analytic (`isOpen_analyticAt`), whose connected component through `x` is open and
contains `U`; there the statement is the induction on the dimension. -/
theorem addHaar_inter_preimage_zero (hU : IsPreconnected U) (hf : AnalyticOnNhd ℝ f U)
    (hx : x ∈ U) (hfx : f x ≠ 0) (μ : Measure E) [μ.IsAddHaarMeasure] :
    μ (U ∩ f ⁻¹' {0}) = 0 := by
  obtain ⟨φ, -, hφ⟩ := exists_dual_vector ℝ (f x) (norm_ne_zero_iff.2 hfx)
  have hg : AnalyticOnNhd ℝ (φ ∘ f) U := fun z hz ↦ φ.analyticAt _ |>.comp (hf z hz)
  have hUW : U ⊆ connectedComponentIn {z | AnalyticAt ℝ (φ ∘ f) z} x :=
    hU.subset_connectedComponentIn hx hg
  have h := addHaar_inter_preimage_zero_of_isOpen (isOpen_analyticAt ℝ _).connectedComponentIn
    isPreconnected_connectedComponentIn (fun z hz ↦ connectedComponentIn_subset _ _ hz)
    (mem_connectedComponentIn (hg x hx)) (by simp [hφ, hfx]) μ
  exact measure_mono_null (inter_subset_inter hUW fun y (hy : f y = 0) ↦ by simp [hy]) h

/-- **The level sets of a real-analytic function are null sets**: the points of a preconnected set
`U` at which a function real-analytic on `U` takes a value `c` it does not take everywhere on `U`
form a null set for every additive Haar measure (`addHaar_inter_preimage_zero` for `f - c`). -/
theorem addHaar_inter_preimage_singleton (hU : IsPreconnected U) (hf : AnalyticOnNhd ℝ f U)
    (hx : x ∈ U) (hfx : f x ≠ c) (μ : Measure E) [μ.IsAddHaarMeasure] :
    μ (U ∩ f ⁻¹' {c}) = 0 := by
  have h : (f - fun _ ↦ c) ⁻¹' {0} = f ⁻¹' {c} := by ext; simp [sub_eq_zero]
  rw [← h]
  exact (hf.sub analyticOnNhd_const).addHaar_inter_preimage_zero hU hx (sub_ne_zero.2 hfx) μ

/-- **A real-analytic function takes a value only on a null set**, as an almost-everywhere
statement: almost every point of `U` is a point where `f` does not take the value `c`
(`addHaar_inter_preimage_singleton`). -/
theorem ae_mem_imp_ne (hU : IsPreconnected U) (hf : AnalyticOnNhd ℝ f U) (hx : x ∈ U)
    (hfx : f x ≠ c) (μ : Measure E) [μ.IsAddHaarMeasure] : ∀ᵐ y ∂μ, y ∈ U → f y ≠ c := by
  refine measure_mono_null (fun y hy ↦ ?_) (hf.addHaar_inter_preimage_singleton hU hx hfx μ)
  simpa using hy

/-- The form of `ae_mem_imp_ne` for the measure restricted to `U`, a null-measurable set. -/
theorem ae_restrict_ne (hU : IsPreconnected U) (hf : AnalyticOnNhd ℝ f U) (hx : x ∈ U)
    (hfx : f x ≠ c) {μ : Measure E} [μ.IsAddHaarMeasure] (hUm : NullMeasurableSet U μ) :
    ∀ᵐ y ∂μ.restrict U, f y ≠ c :=
  (ae_restrict_iff'₀ hUm).2 (hf.ae_mem_imp_ne hU hx hfx μ)

/-- The form of `ae_mem_imp_ne` on the whole space: a function real-analytic everywhere which does
not take the value `c` at one point does not take it almost everywhere. -/
theorem ae_ne (hf : AnalyticOnNhd ℝ f univ) (hfx : f x ≠ c) (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∀ᵐ y ∂μ, f y ≠ c :=
  (hf.ae_mem_imp_ne isPreconnected_univ (mem_univ x) hfx μ).mono fun _ h ↦ h (mem_univ _)

/-- **Dichotomy for the zeros of a real-analytic function**: on a preconnected set `U`, a function
real-analytic on `U` vanishes identically or vanishes only on a null set, for every additive Haar
measure.  Compare `AnalyticOnNhd.eqOn_zero_or_eventually_ne_zero_of_preconnected`. -/
theorem eqOn_zero_or_addHaar_inter_preimage_zero (hU : IsPreconnected U)
    (hf : AnalyticOnNhd ℝ f U) (μ : Measure E) [μ.IsAddHaarMeasure] :
    EqOn f 0 U ∨ μ (U ∩ f ⁻¹' {0}) = 0 := by
  by_cases h : EqOn f 0 U
  · exact .inl h
  · obtain ⟨x, hx, hfx⟩ := not_forall₂.1 h
    exact .inr (hf.addHaar_inter_preimage_zero hU hx hfx μ)

/-- On a nonempty preconnected open set, the zeros of a real-analytic function form a null set
exactly when the function does not vanish identically: an open nonempty set is not null
(`IsOpen.measure_ne_zero`). -/
theorem addHaar_inter_preimage_zero_eq_zero_iff (hUo : IsOpen U) (hU : IsPreconnected U)
    (hne : U.Nonempty) (hf : AnalyticOnNhd ℝ f U) (μ : Measure E) [μ.IsAddHaarMeasure] :
    μ (U ∩ f ⁻¹' {0}) = 0 ↔ ¬EqOn f 0 U := by
  refine ⟨fun h hEq ↦ hUo.measure_ne_zero μ hne ?_, fun h ↦ ?_⟩
  · rwa [inter_eq_left.2 fun y hy ↦ hEq hy] at h
  · exact (hf.eqOn_zero_or_addHaar_inter_preimage_zero hU μ).resolve_left h

end AnalyticOnNhd
