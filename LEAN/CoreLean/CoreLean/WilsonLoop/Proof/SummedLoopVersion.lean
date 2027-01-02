module

public import CoreLean.WilsonLoop.Proof.HistoryJointLaw
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Function.AEInvariantOfIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# A conditional version of a loop on a sum of terms

## Main definitions

* `TermExpansion.keyMeasure` is the law of the observables on the terms with a given key,
  with the masses of those terms retained.

## Main statements

* `exists_isSummedLoop_factorsThrough_of_norm_le` gives a version of a loop which depends only
  on the key and the observables, with the same uniform norm bound.
* `IsSummedLoop.ae_eq_of_factorsThrough` gives uniqueness almost everywhere for each key.
* `IsSummedLoop.ae_norm_le_of_factorsThrough` transfers an almost everywhere bound on
  one fibre to any such version at that key.

## Implementation notes

Take the joint law of the observables and the complex loop on each fibre. Condition the second
projection on the first, factor through the first projection and set the result to zero wherever
the bound fails. Neither a measurable space on the keys nor a standard Borel space of observables
is needed.

## References

Supplement `prop:ensemble-operation`(ii), [WL] `eq:flat-value-ratio`. This gives the conditional
version for the weighted measures of the terms. Identifying it with the explicit quotient
`Ξ^𝒞 / Ξ` and evaluating the latter at a flat field are separate steps.
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop.TermExpansion

universe u v w

variable {V : Type v} [MeasurableSpace V] {κ Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- The measure on the observables for one key, the sum of the images of the weighted terms
with that key (Supplement `prop:ensemble-operation`(ii)). -/
def keyMeasure (𝔈 : TermExpansion.{u, v, w} V) (k : 𝔈.Index → κ)
    (obs : ∀ i, (𝔈.term i).Field → Ω) (j : κ) : Measure Ω :=
  Measure.sum fun i : {i // k i = j} ↦ (𝔈.term i.1).weighted.map (obs i.1)

variable {𝔈 : TermExpansion.{u, v, w} V} {k : 𝔈.Index → κ}
  {obs : ∀ i, (𝔈.term i).Field → Ω}

/-- Evaluation of the measure of a key on a measurable set
(Supplement `prop:ensemble-operation`(ii)). -/
theorem keyMeasure_apply (hobs : ∀ i, Measurable (obs i)) (j : κ) {s : Set Ω}
    (hs : MeasurableSet s) :
    𝔈.keyMeasure k obs j s =
      ∑' i : {i // k i = j}, (𝔈.term i.1).weighted (obs i.1 ⁻¹' s) := by
  simp only [keyMeasure, Measure.sum_apply _ hs, Measure.map_apply (hobs _) hs]

/-- Observing a measurable function of the observables pushes forward the measure of each key
(Supplement `prop:ensemble-operation`(ii)). -/
theorem map_keyMeasure {Ω' : Type*} [MeasurableSpace Ω'] {f : Ω → Ω'}
    (hobs : ∀ i, Measurable (obs i)) (hf : Measurable f) (j : κ) :
    (𝔈.keyMeasure k obs j).map f = 𝔈.keyMeasure k (fun i ↦ f ∘ obs i) j := by
  ext s hs
  rw [Measure.map_apply hf hs, keyMeasure_apply hobs j (hf hs),
    keyMeasure_apply (fun i ↦ hf.comp (hobs i)) j hs]
  rfl

/-- A measurable property holds almost everywhere for a key iff it holds almost everywhere
on each term with that key (Supplement `prop:ensemble-operation`(ii)). -/
theorem ae_keyMeasure_iff (hobs : ∀ i, Measurable (obs i)) (j : κ) {p : Ω → Prop}
    (hp : MeasurableSet {ω | p ω}) :
    (∀ᵐ ω ∂𝔈.keyMeasure k obs j, p ω) ↔
      ∀ i : {i // k i = j}, ∀ᵐ y ∂(𝔈.term i.1).weighted, p (obs i.1 y) := by
  simp only [keyMeasure, Measure.ae_sum_iff, ae_map_iff (hobs _).aemeasurable hp]

/-- With finite masses and finitely many terms the measure for every key is finite
(Supplement `prop:ensemble-operation`(ii)). -/
theorem isFiniteMeasure_keyMeasure [Finite 𝔈.Index] (hmass : ∀ i, (𝔈.term i).mass ≠ ∞)
    (j : κ) : IsFiniteMeasure (𝔈.keyMeasure k obs j) := by
  have : ∀ i : {i // k i = j}, IsFiniteMeasure (𝔈.term i.1).weighted :=
    fun i ↦ (𝔈.term i.1).isFiniteMeasure_weighted (hmass i.1)
  unfold keyMeasure
  infer_instance

/-- Integration against the measure for a key is summation of the integrals on its fibre
(Supplement `prop:ensemble-operation`(ii)). -/
theorem integral_keyMeasure [Finite 𝔈.Index] (hobs : ∀ i, Measurable (obs i)) (j : κ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Ω → E}
    (hf : Integrable f (𝔈.keyMeasure k obs j)) :
    ∫ ω, f ω ∂𝔈.keyMeasure k obs j =
      ∑ᶠ i : {i // k i = j}, ∫ y, f (obs i.1 y) ∂(𝔈.term i.1).weighted := by
  unfold keyMeasure at hf ⊢
  rw [integral_sum_measure hf, tsum_eq_finsum (Set.toFinite _)]
  exact finsum_congr fun i ↦ integral_map (hobs i.1).aemeasurable
    (aestronglyMeasurable_sum_measure_iff.mp hf.aestronglyMeasurable i)

/-- A test is integrable at each key for any finite measure on the observables
(Supplement `prop:ensemble-operation`(ii)). -/
theorem IsKeyTest.integrable {g : κ → Ω → ℂ} (hg : IsKeyTest g) (j : κ)
    {μ : Measure Ω} [IsFiniteMeasure μ] : Integrable (g j) μ := by
  obtain ⟨hm, B, hB⟩ := hg j
  exact .of_bound hm.aestronglyMeasurable B (ae_of_all _ hB)

/-- For a loop given by a test, its tested sum on a fibre is an integral over the observables
(Supplement `prop:ensemble-operation`(ii)). -/
theorem integral_keyMeasure_mul [Finite 𝔈.Index] (hmass : ∀ i, (𝔈.term i).mass ≠ ∞)
    (hobs : ∀ i, Measurable (obs i)) {g : κ → Ω → ℂ} (hg : IsKeyTest g) (j : κ)
    {h : Ω → ℂ} (hh : Measurable h) (hb : ∃ C, ∀ ω, ‖h ω‖ ≤ C) :
    ∫ ω, h ω * g j ω ∂𝔈.keyMeasure k obs j =
      ∑ᶠ i : {i // k i = j},
        ∫ y, h (obs i.1 y) * g (k i.1) (obs i.1 y) ∂(𝔈.term i.1).weighted := by
  have := isFiniteMeasure_keyMeasure (k := k) (obs := obs) hmass j
  obtain ⟨C, hC⟩ := hb
  rw [integral_keyMeasure hobs j ((hg.integrable j).bdd_mul hh.aestronglyMeasurable
    (ae_of_all _ hC))]
  exact finsum_congr fun i ↦ by rw [i.2]

/-- Two measurable bounded versions depending only on the key and the observables coincide
almost everywhere for each key (Supplement `prop:ensemble-operation`(ii)). -/
theorem IsSummedLoop.ae_eq_of_factorsThrough [Finite 𝔈.Index]
    (hmass : ∀ i, (𝔈.term i).mass ≠ ∞) (hobs : ∀ i, Measurable (obs i))
    {g g' : κ → Ω → ℂ}
    (h : 𝔈.IsSummedLoop k obs (fun i y ↦ g (k i) (obs i y)) (fun i y ↦ g' (k i) (obs i y)))
    (hg : IsKeyTest g) (hg' : IsKeyTest g') (j : κ) :
    g j =ᵐ[𝔈.keyMeasure k obs j] g' j := by
  have := isFiniteMeasure_keyMeasure (k := k) (obs := obs) hmass j
  refine (hg.integrable j).ae_eq_of_forall_integral_mul_eq (hg'.integrable j) fun f hf h₁ ↦ ?_
  simp_rw [mul_comm _ (f _)]
  rw [integral_keyMeasure_mul hmass hobs hg j hf.measurable ⟨1, h₁⟩,
    integral_keyMeasure_mul hmass hobs hg' j hf.measurable ⟨1, h₁⟩]
  exact (h.integral_eq j f hf.measurable ⟨1, h₁⟩).symm

/-- A bounded complex random variable conditioned on an observable has a measurable version
on the observable space with the bound everywhere, chosen zero for the zero measure
(Supplement `prop:ensemble-operation`(ii)). -/
private theorem exists_bounded_condExp {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {o : X → Ω} (ho : Measurable o) {f : X → ℂ} (hf : Measurable f)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ B) :
    ∃ g : Ω → ℂ, Measurable g ∧ (∀ ω, ‖g ω‖ ≤ B) ∧ (μ = 0 → g = 0) ∧
      ∀ h : Ω → ℂ, Measurable h → (∃ C, ∀ ω, ‖h ω‖ ≤ C) →
        ∫ ω, h ω * g ω ∂μ.map o = ∫ x, h (o x) * f x ∂μ := by
  by_cases hμ : μ = 0
  · exact ⟨0, measurable_zero, fun ω ↦ by simpa using hB, fun _ ↦ rfl, by simp [hμ]⟩
  obtain ⟨g, hg, he⟩ := (stronglyMeasurable_condExp (μ := μ) (f := f)
    (m := mΩ.comap o)).exists_eq_measurable_comp
  let s := {ω | ‖g ω‖ ≤ B}
  have hs : MeasurableSet s := measurableSet_le hg.measurable.norm measurable_const
  have hgs := hg.measurable.indicator hs
  refine ⟨s.indicator g, hgs, fun ω ↦ ?_, fun e ↦ (hμ e).elim, fun h hh ⟨C, hC⟩ ↦ ?_⟩
  · by_cases hω : ω ∈ s
    · rw [Set.indicator_of_mem hω]
      exact hω
    · rw [Set.indicator_of_notMem hω, norm_zero]
      exact hB
  have heq : (fun x ↦ s.indicator g (o x)) =ᵐ[μ] μ[f | mΩ.comap o] := by
    have hbound := ae_bdd_norm_condExp_of_ae_bdd_norm (m := mΩ.comap o) hb
    rw [he] at hbound ⊢
    exact hbound.mono fun x hx ↦ Set.indicator_of_mem hx _
  have hfi : Integrable f μ := .of_bound hf.aestronglyMeasurable B hb
  have hpull := condExp_stronglyMeasurable_bilin_of_bound (ContinuousLinearMap.mul ℝ ℂ)
    ho.comap_le (hh.comp (comap_measurable o)).stronglyMeasurable hfi C
    (ae_of_all _ fun x ↦ hC (o x))
  rw [integral_map (f := fun ω ↦ h ω * s.indicator g ω) ho.aemeasurable
    (hh.mul hgs).aestronglyMeasurable]
  refine (integral_congr_ae ?_).trans (integral_condExp ho.comap_le)
  filter_upwards [heq, hpull] with x hx hx'
  rw [hx]
  exact hx'.symm

/-- Condition on the observables within a single key, using only the bound on its fibre
(Supplement `prop:ensemble-operation`(ii), [WL] `lem:term-bound`). -/
private theorem exists_bounded_keyVersion [Finite 𝔈.Index]
    (hmass : ∀ i, (𝔈.term i).mass ≠ ∞) (hobs : ∀ i, Measurable (obs i))
    {W : ∀ i, (𝔈.term i).Field → ℂ} (hm : ∀ i, Measurable (W i))
    (j : κ) {b : ℝ} (hb₀ : 0 ≤ b)
    (hb : ∀ i, k i = j → ∀ᵐ y ∂(𝔈.term i).weighted, ‖W i y‖ ≤ b) :
    ∃ g : Ω → ℂ, Measurable g ∧ (∀ ω, ‖g ω‖ ≤ b) ∧ (𝔈.keyMeasure k obs j = 0 → g = 0) ∧
      ∀ h : Ω → ℂ, Measurable h → (∃ C, ∀ ω, ‖h ω‖ ≤ C) →
        ∫ ω, h ω * g ω ∂𝔈.keyMeasure k obs j =
          ∑ᶠ i : {i // k i = j}, ∫ y, h (obs i.1 y) * W i.1 y ∂(𝔈.term i.1).weighted := by
  let joint (i : 𝔈.Index) (y : (𝔈.term i).Field) := (obs i y, W i y)
  have hjoint : ∀ i, Measurable (joint i) := fun i ↦ (hobs i).prodMk (hm i)
  let μ := 𝔈.keyMeasure k joint j
  have : IsFiniteMeasure μ := isFiniteMeasure_keyMeasure hmass j
  have hb' : ∀ᵐ p ∂μ, ‖p.2‖ ≤ b :=
    (ae_keyMeasure_iff hjoint j (measurableSet_le measurable_snd.norm measurable_const)).2
      fun i ↦ hb i.1 i.2
  have hmap : μ.map Prod.fst = 𝔈.keyMeasure k obs j :=
    map_keyMeasure hjoint measurable_fst j
  obtain ⟨g, hg, hgb, hz, he⟩ :=
    exists_bounded_condExp μ measurable_fst measurable_snd hb₀ hb'
  refine ⟨g, hg, hgb, fun hj ↦ ?_, fun h hh hc ↦ ?_⟩
  · exact hz ((Measure.map_eq_zero_iff measurable_fst.aemeasurable).mp (hmap.trans hj))
  rw [← hmap, he h hh hc]
  obtain ⟨C, hC⟩ := hc
  have hi : Integrable Prod.snd μ := .of_bound measurable_snd.aestronglyMeasurable b hb'
  exact integral_keyMeasure hjoint j (hi.bdd_mul (hh.comp measurable_fst).aestronglyMeasurable
    (ae_of_all _ fun p ↦ hC p.1))

/-- At one key, every bounded measurable version of the summed loop depending only on the
observables inherits the almost everywhere bound on the terms of that key. This transfers
the history factor of [WL] `lem:term-bound` through the summed relation of Supplement
`prop:ensemble-operation`(ii), without a bound on the original loop at other keys. -/
theorem IsSummedLoop.ae_norm_le_of_factorsThrough [Finite 𝔈.Index]
    (hmass : ∀ i, (𝔈.term i).mass ≠ ∞) (hobs : ∀ i, Measurable (obs i))
    {W : ∀ i, (𝔈.term i).Field → ℂ} (hm : ∀ i, Measurable (W i))
    {g : κ → Ω → ℂ} (hg : IsKeyTest g)
    (h : 𝔈.IsSummedLoop k obs W fun i y ↦ g (k i) (obs i y)) (j : κ) {b : ℝ} (hb₀ : 0 ≤ b)
    (hb : ∀ i, k i = j → ∀ᵐ y ∂(𝔈.term i).weighted, ‖W i y‖ ≤ b) :
    ∀ᵐ ω ∂𝔈.keyMeasure k obs j, ‖g j ω‖ ≤ b := by
  obtain ⟨g', hm', hb', -, he⟩ := exists_bounded_keyVersion hmass hobs hm j hb₀ hb
  have := isFiniteMeasure_keyMeasure (k := k) (obs := obs) hmass j
  have hi : Integrable g' (𝔈.keyMeasure k obs j) :=
    .of_bound hm'.aestronglyMeasurable b (ae_of_all _ hb')
  have heq : g j =ᵐ[𝔈.keyMeasure k obs j] g' := by
    refine (hg.integrable j).ae_eq_of_forall_integral_mul_eq hi fun f hf h₁ ↦ ?_
    simp_rw [mul_comm _ (f _)]
    rw [integral_keyMeasure_mul hmass hobs hg j hf.measurable ⟨1, h₁⟩,
      he f hf.measurable ⟨1, h₁⟩, h.integral_eq j f hf.measurable ⟨1, h₁⟩]
  exact heq.mono fun ω hω ↦ hω ▸ hb' ω

/-- The conditional version of a loop for a finite expansion with finite term masses, with
any prescribed nonnegative bound valid on the terms (Supplement `prop:ensemble-operation`(ii)).
The bound holds everywhere. At a key of zero mass, in particular a key with no terms, the
version is identically zero. -/
theorem exists_isSummedLoop_factorsThrough_of_norm_le (𝔈 : TermExpansion.{u, v, w} V)
    [Finite 𝔈.Index] (hmass : ∀ i, (𝔈.term i).mass ≠ ∞) (k : 𝔈.Index → κ)
    {obs : ∀ i, (𝔈.term i).Field → Ω} (hobs : ∀ i, Measurable (obs i))
    {W : ∀ i, (𝔈.term i).Field → ℂ} (hm : ∀ i, Measurable (W i))
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ i y, ‖W i y‖ ≤ B) :
    ∃ g : κ → Ω → ℂ, IsKeyTest g ∧ (∀ j ω, ‖g j ω‖ ≤ B) ∧
      (∀ j, 𝔈.keyMeasure k obs j = 0 → g j = 0) ∧
      𝔈.IsSummedLoop k obs W fun i y ↦ g (k i) (obs i y) := by
  choose g hg hgb hz he using fun j ↦
    exists_bounded_keyVersion (k := k) hmass hobs hm j hB (fun i _ ↦ ae_of_all _ (hb i))
  have htest : IsKeyTest g := fun j ↦ ⟨hg j, B, hgb j⟩
  refine ⟨g, htest, hgb, hz, fun i ↦ (hg (k i)).comp (hobs i),
    ⟨B, fun i y ↦ hgb (k i) (obs i y)⟩, fun j h hh hc ↦ ?_⟩
  exact (integral_keyMeasure_mul hmass hobs htest j hh hc).symm.trans (he j h hh hc)

/-- Every measurable uniformly bounded loop on finitely many terms of finite mass has a
version depending only on the key and the observables (Supplement `prop:ensemble-operation`(ii)).
For a specified bound use `exists_isSummedLoop_factorsThrough_of_norm_le`. -/
theorem exists_isSummedLoop_factorsThrough (𝔈 : TermExpansion.{u, v, w} V) [Finite 𝔈.Index]
    (hmass : ∀ i, (𝔈.term i).mass ≠ ∞) (k : 𝔈.Index → κ)
    {obs : ∀ i, (𝔈.term i).Field → Ω} (hobs : ∀ i, Measurable (obs i))
    {W : ∀ i, (𝔈.term i).Field → ℂ} (hm : ∀ i, Measurable (W i)) (hb : ∃ B, ∀ i y, ‖W i y‖ ≤ B) :
    ∃ g : κ → Ω → ℂ, IsKeyTest g ∧ 𝔈.IsSummedLoop k obs W fun i y ↦ g (k i) (obs i y) := by
  obtain ⟨B, hB⟩ := hb
  obtain ⟨g, hg, _, _, hsum⟩ := 𝔈.exists_isSummedLoop_factorsThrough_of_norm_le hmass k hobs hm
    (le_max_left 0 B) fun i y ↦ (hB i y).trans (le_max_right _ _)
  exact ⟨g, hg, hsum⟩

end CoreLean.WilsonLoop.TermExpansion
