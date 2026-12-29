module

public import CoreLean.WilsonLoop.Core.TermExpansion
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.Sigma
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.Sum

/-!
# Regrouping the terms of an expansion

The terms of a density of the Core are indexed more finely than [WL] §8 counts them: a *labelled
term* of `ϱ_{K'}` ([WL] `sec:identity`) is "a term of the expansion `eq:density-expansion` at
`k = K'` with given labels", the sum of all the terms of the expansion which carry the same label.
This file sums a countable family of terms into one term, on the disjoint union of their fields
(`ExpansionTerm.sigma`), and regroups an expansion along any map from its index type
(`TermExpansion.regroup`): the measure, the masses and the convex combinations of [WL] §8 are those
of the expansion.

## Main definitions

* `CoreLean.WilsonLoop.ExpansionTerm.sigma t`: the sum of a countable family of terms `t i`, the
  term whose fields are the pairs `(i, x)` of an index and a field of `t i`, with the measure
  `Measure.sigma` of the measures of the terms.
* `CoreLean.WilsonLoop.TermExpansion.regroup 𝔈 f`: the expansion with the index type `κ` whose term
  `k` is the sum of the terms `i` of `𝔈` with `f i = k`.

## Main statements

* `ExpansionTerm.mass_sigma`, `ExpansionTerm.toMeasure_sigma`, `ExpansionTerm.complexMeasure_sigma`:
  the mass, the measure and the complex measure of a sum of terms are the sums of those of the
  terms.
* `ExpansionTerm.hasSum_integral_weighted_sigma`: the integral of an insertion against a sum of
  terms is the sum of its integrals against the terms.
* `TermExpansion.totalMass_ne_top_of_finite`: an expansion with finitely many terms of finite mass
  has finite total mass.
* `TermExpansion.totalMass_regroup`, `TermExpansion.toMeasure_regroup`: regrouping keeps the
  total mass and the measure; `TermExpansion.IsPositive.regroup`: and positivity.
* `TermExpansion.hasSum_weight_smul_expect_regroup`: the convex combination of the term
  expectations of the regrouped expansion, for insertions given on the terms of `𝔈` ([WL]
  `eq:numerator-terms`, `eq:stopping-identity`, with the sum over the labelled terms).

## References

* [WL] `sec:identity`, `eq:term-integral`, `eq:term-expectation`, `thm:stopping-identity`.
-/

@[expose] public section

open MeasureTheory Set

open scoped ENNReal NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

universe u v w

/-! ### The sum of a family of terms -/

namespace ExpansionTerm

variable {V : Type v} [MeasurableSpace V] {ι : Type u} [Countable ι] (t : ι → ExpansionTerm.{u} V)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- This general statement on a term sits here rather than in `Core/TermExpansion.lean` only because
-- that file is imported by many modules, which a new lemma there would all rebuild.
omit [NormedSpace ℝ E] in
/-- **A bounded insertion is integrable against a term of finite mass.** -/
theorem integrable_weighted_of_norm_le {s : ExpansionTerm.{u} V} (h : s.mass ≠ ∞)
    {G : s.Field → E} (hG : AEStronglyMeasurable G s.weighted) {B : ℝ} (hB : ∀ x, ‖G x‖ ≤ B) :
    Integrable G s.weighted :=
  have := s.isFiniteMeasure_weighted h
  .of_bound hG B (Filter.Eventually.of_forall hB)

/-- **The sum of a countable family of terms**, as one term: its fields are the pairs `(i, x)` of
an index and a field of the term `t i`, with the measure which is `τ_i` on the fields of `t i`
(`Measure.sigma`); its map to the block field and its integrand are those of the terms. -/
def sigma : ExpansionTerm.{u} V where
  Field := Σ i, (t i).Field
  measure := Measure.sigma fun i ↦ (t i).measure
  toBlock p := (t p.1).toBlock p.2
  measurable_toBlock := measurable_sigma_iff.2 fun i ↦ (t i).measurable_toBlock
  integrand p := (t p.1).integrand p.2
  measurable_integrand := measurable_sigma_iff.2 fun i ↦ (t i).measurable_integrand

@[simp]
theorem sigma_toBlock (p : (sigma t).Field) : (sigma t).toBlock p = (t p.1).toBlock p.2 :=
  rfl

@[simp]
theorem sigma_integrand (p : (sigma t).Field) : (sigma t).integrand p = (t p.1).integrand p.2 :=
  rfl

/-- A sum of positive terms is positive. -/
theorem isPositive_sigma (h : ∀ i, (t i).IsPositive) : (sigma t).IsPositive := fun p ↦ h p.1 p.2

/-- The measure `F τ` of a sum of terms is the measure on the disjoint union with the measures
`F_i τ_i` of the terms. -/
theorem weighted_sigma : (sigma t).weighted = Measure.sigma fun i ↦ (t i).weighted :=
  Measure.withDensity_sigma _ (sigma t).measurable_posPart.coe_nnreal_ennreal

/-- **The mass of a sum of terms is the sum of their masses.** -/
theorem mass_sigma : (sigma t).mass = ∑' i, (t i).mass :=
  Measure.lintegral_sigma _ _

/-- **The measure `𝐓[F]` of a sum of terms is the sum of their measures.** -/
theorem toMeasure_sigma : (sigma t).toMeasure = Measure.sum fun i ↦ (t i).toMeasure := by
  rw [toMeasure, weighted_sigma]
  exact Measure.map_sigma _ (sigma t).measurable_toBlock

/-- **The complex measure `𝐓[F]` of a sum of terms is the sum of their complex measures**, on a
measurable set, for an integrand integrable on the sum. -/
theorem complexMeasure_sigma (hF : Integrable (sigma t).integrand (sigma t).measure)
    {s : Set V} (hs : MeasurableSet s) :
    (sigma t).complexMeasure s = ∑' i, (t i).complexMeasure s := by
  have hA : MeasurableSet ((sigma t).toBlock ⁻¹' s) := (sigma t).measurable_toBlock hs
  have hres : ((sigma t).measure).restrict ((sigma t).toBlock ⁻¹' s) =
      Measure.sigma fun i ↦ (t i).measure.restrict ((t i).toBlock ⁻¹' s) :=
    Measure.restrict_sigma _ hA
  have h := Measure.hasSum_integral_sigma (fun i ↦ (t i).measure.restrict ((t i).toBlock ⁻¹' s))
    (f := (sigma t).integrand) (hres ▸ hF.integrableOn)
  rw [complexMeasure_apply _ hF hs, hres]
  refine h.tsum_eq.symm.trans (tsum_congr fun i ↦ ?_)
  exact (complexMeasure_apply _ (((Measure.integrable_sigma_iff _).1 hF).1 i) hs).symm

/-- **The integral of an insertion against a sum of terms is the sum of its integrals against the
terms**, for an insertion integrable against the measure `F τ` of the sum. -/
theorem hasSum_integral_weighted_sigma {G : (sigma t).Field → E}
    (hG : Integrable G (sigma t).weighted) :
    HasSum (fun i ↦ ∫ x, G ⟨i, x⟩ ∂(t i).weighted) (∫ p, G p ∂(sigma t).weighted) := by
  rw [weighted_sigma] at hG ⊢
  exact Measure.hasSum_integral_sigma _ hG

end ExpansionTerm

/-! ### Expansions with finitely many terms -/

namespace TermExpansion

variable {V : Type v} [MeasurableSpace V]

-- These general statements sit here rather than in `Core/TermExpansion.lean` only because that
-- file is imported by many modules, which a new lemma there would all rebuild.
/-- **An expansion with finitely many terms of finite mass has finite total mass.** -/
theorem totalMass_ne_top_of_finite {𝔈 : TermExpansion.{u, v, w} V} [Finite 𝔈.Index]
    (h : ∀ i, 𝔈.mass i ≠ ∞) : 𝔈.totalMass ≠ ∞ := by
  have := Fintype.ofFinite 𝔈.Index
  rw [totalMass, tsum_fintype]
  exact ENNReal.sum_ne_top.2 fun i _ ↦ h i

/-- **A positive expansion with finitely many terms with integrable integrands has finite total
mass** (`ExpansionTerm.IsPositive.integrable_iff`). -/
theorem IsPositive.totalMass_ne_top_of_finite {𝔈 : TermExpansion.{u, v, w} V} [Finite 𝔈.Index]
    (hpos : 𝔈.IsPositive) (h : ∀ i, Integrable (𝔈.term i).integrand (𝔈.term i).measure) :
    𝔈.totalMass ≠ ∞ :=
  TermExpansion.totalMass_ne_top_of_finite fun i ↦ (hpos i).integrable_iff.1 (h i)

end TermExpansion

/-! ### Regrouping an expansion -/

namespace TermExpansion

variable {V : Type v} [MeasurableSpace V] (𝔈 : TermExpansion.{u, v, u} V) {κ : Type w}
  [Countable κ] (f : 𝔈.Index → κ)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The expansion regrouped along a map `f` of its index type** ([WL] `sec:identity`: the
labelled terms, the sums of the terms with a given label): its term `k` is the sum of the terms
`i` with `f i = k` (`ExpansionTerm.sigma`), a term without fields if there is none. -/
def regroup : TermExpansion.{u, v, w} V where
  Index := κ
  term k := ExpansionTerm.sigma fun i : {i // f i = k} ↦ 𝔈.term i

@[simp]
theorem regroup_Index : (𝔈.regroup f).Index = κ :=
  rfl

/-- The term `k` of the regrouped expansion is the sum of the terms `i` with `f i = k`. -/
theorem regroup_term (k : κ) :
    (𝔈.regroup f).term k = ExpansionTerm.sigma fun i : {i // f i = k} ↦ 𝔈.term i :=
  rfl

/-- The mass of a regrouped term is the sum of the masses of the terms of its group. -/
theorem mass_regroup (k : κ) : (𝔈.regroup f).mass k = ∑' i : {i // f i = k}, 𝔈.mass i :=
  ExpansionTerm.mass_sigma _

/-- **Regrouping keeps the measure**: the sum over the groups of the sums over their terms is the
sum over the terms (`Measure.sum_sigma`, `Equiv.sigmaFiberEquiv`). -/
@[simp]
theorem toMeasure_regroup : (𝔈.regroup f).toMeasure = 𝔈.toMeasure := by
  have h : ∀ k : κ, ((𝔈.regroup f).term k).toMeasure =
      Measure.sum fun i : {i // f i = k} ↦ (𝔈.term i).toMeasure := fun k ↦
    ExpansionTerm.toMeasure_sigma _
  calc (𝔈.regroup f).toMeasure
      = Measure.sum fun k : κ ↦ Measure.sum fun i : {i // f i = k} ↦ (𝔈.term i).toMeasure :=
        congrArg Measure.sum (funext h)
    _ = Measure.sum fun p : Σ k, {i // f i = k} ↦ (𝔈.term p.2).toMeasure :=
        (Measure.sum_sigma fun p : Σ k, {i // f i = k} ↦ (𝔈.term p.2).toMeasure).symm
    _ = 𝔈.toMeasure :=
        Measure.sum_comp_equiv (Equiv.sigmaFiberEquiv f) fun i ↦ (𝔈.term i).toMeasure

/-- **Regrouping keeps the total mass.** -/
@[simp]
theorem totalMass_regroup : (𝔈.regroup f).totalMass = 𝔈.totalMass := by
  rw [← toMeasure_apply_univ, ← toMeasure_apply_univ, toMeasure_regroup]

variable {𝔈} in
/-- A regrouped positive expansion is positive. -/
theorem IsPositive.regroup (h : 𝔈.IsPositive) : (𝔈.regroup f).IsPositive := fun _ ↦
  ExpansionTerm.isPositive_sigma _ fun i ↦ h i

/-- The insertion of the regrouped term `k` given by insertions `G i` in the terms of `𝔈`. -/
def regroupInsertion {F : Type*} (G : ∀ i, (𝔈.term i).Field → F) (k : κ) :
    ((𝔈.regroup f).term k).Field → F :=
  fun p ↦ G p.1.1 p.2

@[simp]
theorem regroupInsertion_apply {F : Type*} (G : ∀ i, (𝔈.term i).Field → F) (k : κ)
    (p : ((𝔈.regroup f).term k).Field) : 𝔈.regroupInsertion f G k p = G p.1.1 p.2 :=
  rfl

/-- The insertion of a regrouped term is measurable if the insertions in the terms of `𝔈` are. -/
theorem measurable_regroupInsertion {F : Type*} [MeasurableSpace F]
    {G : ∀ i, (𝔈.term i).Field → F}
    (hG : ∀ i, Measurable (G i)) (k : κ) : Measurable (𝔈.regroupInsertion f G k) :=
  measurable_sigma_iff.2 fun i ↦ hG i

/-- **The convex combination of the term expectations of the regrouped expansion** (the step from
[WL] `eq:numerator-terms` to `eq:stopping-identity`, with the labelled terms as groups): if the
integrals of insertions `G i` against the terms of `𝔈` sum to `N` and the insertions are
integrable on every group, then `∑_k w_k ⟨G⟩_k = N / ∑_i Z_i` over the groups. -/
theorem hasSum_weight_smul_expect_regroup (h : 𝔈.totalMass ≠ ∞) {G : ∀ i, (𝔈.term i).Field → E}
    {N : E} (hG : HasSum (fun i ↦ ∫ x, G i x ∂(𝔈.term i).weighted) N)
    (hint : ∀ k, Integrable (𝔈.regroupInsertion f G k) ((𝔈.regroup f).term k).weighted) :
    HasSum (fun k ↦ (𝔈.regroup f).weight k •
      ((𝔈.regroup f).term k).expect (𝔈.regroupInsertion f G k)) (𝔈.totalMass.toReal⁻¹ • N) := by
  rw [← totalMass_regroup 𝔈 f]
  refine (𝔈.regroup f).hasSum_weight_smul_expect_of_hasSum (by rwa [totalMass_regroup]) ?_
  have hσ : HasSum (fun p : Σ k, {i // f i = k} ↦ ∫ x, G p.2.1 x ∂(𝔈.term p.2.1).weighted) N :=
    (Equiv.sigmaFiberEquiv f).hasSum_iff.2 hG
  have hk : ∀ k : κ, HasSum (fun i : {i // f i = k} ↦ ∫ x, G i.1 x ∂(𝔈.term i).weighted)
      (∫ p, 𝔈.regroupInsertion f G k p ∂((𝔈.regroup f).term k).weighted) := fun k ↦
    ExpansionTerm.hasSum_integral_weighted_sigma (fun i : {i // f i = k} ↦ 𝔈.term i)
      (G := 𝔈.regroupInsertion f G k) (hint k)
  exact hσ.sigma hk

end TermExpansion

end WilsonLoop

end CoreLean
