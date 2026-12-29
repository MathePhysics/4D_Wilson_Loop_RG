module

public import CoreLean.WilsonLoop.Core.ConnectedPieces
public import CoreLean.WilsonLoop.Core.LinkedClasses
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.MayerExpansion
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Constructions.PiWithDensity

/-!
# Data for an exponentiation over seeds, and the polymer sum

The abstract exponentiation of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`sec:exponentiation`) sums over the admissible families `F` of a finite set of *seeds*, each with a
connected union of cubes, its *body*, a weight `w_F` integrated over the product of the measure
spaces of the seeds of `F`, and the exponential of a sum of terms `f_F(Y)` attached to connected
unions `Y` of cubes.  This file has the data (`def:seed-data`) and the first part of
`prop:seed-exponentiation`: the sum `Ξ` is the polymer sum of the activities `𝖧(Z)`.

## Main definitions

* `CoreLean.WilsonLoop.Cubes.SeedSystem`: the seeds, the bodies, the admissible families
  (`Cubes.SeedFamilies`), the measure spaces with the majorants `w̄_σ` (`Cubes.SeedMeasures`), and
  the sets `𝒴(F)`.
* `Cubes.SeedSystem.IsLocalData`: the conditions on the functions `w_F` and `f_F(Y)`.
* `Cubes.SeedSystem.partitionFunction`: the sum `Ξ`.
* `Cubes.SeedSystem.pairs`, `pairUnion`, `pairIntegral`: the pairs `(F, 𝐃)`, their unions, and
  their terms; `Cubes.SeedSystem.activity`: the function `𝖧(Z)`.

## Main statements

* `Cubes.SeedSystem.partitionFunction_eq_sum_activity`: `Ξ = Σ_Z 𝖧(Z)`, over all unions of cubes.
* `Cubes.SeedSystem.activity_union`: `𝖧(Z₁ ∪ Z₂) = 𝖧(Z₁) 𝖧(Z₂)` for separated `Z₁`, `Z₂`.
* `Cubes.SeedSystem.partitionFunction_eq_polymerSum`: `prop:seed-exponentiation`(i).

## Implementation notes

* **What depends on parameters.**  `SeedSystem` has the data without the functions `w_F` and
  `f_F(Y)`, so that part (iv) of the proposition can vary the functions with everything else fixed.
  The numbers of `def:seed-data` are arguments of the propositions in which they occur
  (`SeedSystem.IsBounded`, `SeedSystem.IsLocalData`).
* **`σ`-finite measures.**  The Core takes a product measure and uses the theorem of Fubini, which
  needs the measures of the seeds to be `σ`-finite.  This is a field of `SeedMeasures`.
* **Families without `≁` between their bodies are disjoint**, because a body is nonempty and
  `NotSim` is reflexive on nonempty sets; so `union_mem_iff` does not ask it.
* **The pair `(∅, ∅)`.**  The Core sums over the nonempty families in `𝖧(Z)`.  For a nonempty `Z`
  this is automatic, since `𝒴(∅) = ∅` (`terms_empty`, `nonempty_of_pairUnion_eq`), and without the
  condition `𝖧(∅) = 1` and `𝖧` is multiplicative on all separated unions.
* **The proof of (i)** therefore needs no sequence of polymers: `Ξ` is the sum of `𝖧(Z)` over all
  `Z`, `𝖧(Z)` is the product over the components of `Z`, and
  `Cubes.sum_prod_components_eq_polymerSum` is the bijection with the families of components.

## References

* Core, `def:seed-data`, `prop:seed-exponentiation`(i), `eq:polymer-sum`.
-/

@[expose] public section

open Finset MeasureTheory
open scoped NNReal ENNReal

namespace CoreLean.WilsonLoop.Cubes

open PolymerGrid (NotSim notSim_symm notSim_refl)

/-- **Seeds with bodies and admissible families** (Core, `def:seed-data`(i), (ii)), for the cubes
`Fin 4 → ZMod m` of a grid and a finite type `S` of seeds. -/
structure SeedFamilies (m : ℕ) [NeZero m] (S : Type*) [DecidableEq S] where
  /-- The body `S_σ` of a seed. -/
  body : S → Finset (Fin 4 → ZMod m)
  /-- A body is a connected union of cubes. -/
  isConn_body : ∀ σ, IsConn (body σ)
  /-- The admissible families `𝔉`. -/
  admissible : Finset (Finset S)
  /-- The empty family is admissible. -/
  empty_mem : ∅ ∈ admissible
  /-- A union of families no body of one of which is `≁` a body of the other is admissible iff
  both families are. -/
  union_mem_iff : ∀ F₁ F₂ : Finset S, (∀ σ ∈ F₁, ∀ ρ ∈ F₂, ¬NotSim (body σ) (body ρ)) →
    (F₁ ∪ F₂ ∈ admissible ↔ F₁ ∈ admissible ∧ F₂ ∈ admissible)

/-- **The measure spaces of the seeds and the majorants** (Core, `def:seed-data`(iii)). -/
structure SeedMeasures {S : Type*} (Ω : S → Type*) [∀ σ, MeasurableSpace (Ω σ)] where
  /-- The measure `μ_σ`. -/
  measure : ∀ σ, Measure (Ω σ)
  /-- The measures are `σ`-finite.  The Core does not say it: the product measure `μ_F` and the
  theorem of Fubini, which it uses, need it, and it holds in the application. -/
  sigmaFinite : ∀ σ, SigmaFinite (measure σ)
  /-- The majorant `w̄_σ ≥ 0`. -/
  majorant : ∀ σ, Ω σ → ℝ≥0
  /-- The majorants are measurable. -/
  measurable_majorant : ∀ σ, Measurable (majorant σ)
  /-- The number `τ_σ ≥ 0`. -/
  mass : S → ℝ≥0
  /-- `∫ w̄_σ dμ_σ ≤ τ_σ`. -/
  lintegral_majorant_le : ∀ σ, ∫⁻ ω, majorant σ ω ∂measure σ ≤ mass σ

/-- **The data for an exponentiation without its functions** (Core, `def:seed-data`(i)–(iii) and
the sets of (v)), for the cubes `Fin 4 → ZMod m` of a grid and a finite type `S` of seeds. -/
structure SeedSystem (m : ℕ) [NeZero m] {S : Type*} [DecidableEq S] (Ω : S → Type*)
    [∀ σ, MeasurableSpace (Ω σ)] extends SeedFamilies m S, SeedMeasures Ω where
  /-- The set `𝒴(F)`, for an admissible family `F`. -/
  terms : Finset S → Finset (Finset (Fin 4 → ZMod m))
  /-- The members of `𝒴(F)` are connected unions of cubes. -/
  isConn_of_mem_terms : ∀ F ∈ admissible, ∀ Y ∈ terms F, IsConn Y
  /-- The members of `𝒴(F)` are `≁` the body of a seed of `F`. -/
  exists_notSim_of_mem_terms : ∀ F ∈ admissible, ∀ Y ∈ terms F, ∃ σ ∈ F, NotSim Y (body σ)
  /-- **The sets `𝒴(F)` are local**: if `F' ∪ F''` is admissible, no body of `F'` is `≁` a body of
  `F''`, and `Y` is not `≁` a body of `F''`, then `Y ∈ 𝒴(F' ∪ F'')` iff `Y ∈ 𝒴(F')`. -/
  mem_terms_union_iff : ∀ F' F'' : Finset S, F' ∪ F'' ∈ admissible →
    (∀ σ ∈ F', ∀ ρ ∈ F'', ¬NotSim (body σ) (body ρ)) →
    ∀ Y, IsConn Y → (∀ ρ ∈ F'', ¬NotSim Y (body ρ)) → (Y ∈ terms (F' ∪ F'') ↔ Y ∈ terms F')

namespace SeedSystem

variable {m : ℕ} [NeZero m] {S : Type*} [DecidableEq S] {Ω : S → Type*}
  [∀ σ, MeasurableSpace (Ω σ)] (D : SeedSystem m Ω)

instance (σ : S) : SigmaFinite (D.measure σ) := D.sigmaFinite σ

/-- **Two families are apart**: no body of one is `≁` a body of the other. -/
def Apart (F₁ F₂ : Finset S) : Prop :=
  ∀ σ ∈ F₁, ∀ ρ ∈ F₂, ¬NotSim (D.body σ) (D.body ρ)

/-- **The conditions on the functions** (Core, `def:seed-data`(iv), (v)): for every admissible `F`
the weight `w_F` and the terms `f_F(Y)`, `Y ∈ 𝒴(F)`, are measurable functions on the product of the
spaces of the seeds of `F`, `|w_F| ≤ Π_σ w̄_σ`, `w_∅ = 1`, `w` is multiplicative over families
which are apart, `|f_F(Y)| ≤ β(Y)`, and a term which is not `≁` a body of `F''` does not depend on
`F''`.  In the Core `β(Y) = α e^{-κ' d(Y)}`. -/
structure IsLocalData (β : Finset (Fin 4 → ZMod m) → ℝ) (w : ∀ F : Finset S, (∀ σ : F, Ω σ) → ℂ)
    (f : ∀ F : Finset S, Finset (Fin 4 → ZMod m) → (∀ σ : F, Ω σ) → ℂ) : Prop where
  /-- The weights are measurable. -/
  measurable_weight : ∀ F ∈ D.admissible, Measurable (w F)
  /-- `|w_F(ω)| ≤ Π_{σ ∈ F} w̄_σ(ω_σ)`. -/
  norm_weight_le : ∀ F ∈ D.admissible, ∀ ω, ‖w F ω‖ ≤ ∏ σ : F, (D.majorant σ (ω σ) : ℝ)
  /-- `w_∅ = 1`. -/
  weight_empty : ∀ ω, w ∅ ω = 1
  /-- `w_F(ω) = w_{F₁}(ω|_{F₁}) w_{F₂}(ω|_{F₂})` if `F = F₁ ∪ F₂` and `F₁`, `F₂` are apart. -/
  weight_union : ∀ F₁ F₂ : Finset S, F₁ ∪ F₂ ∈ D.admissible → D.Apart F₁ F₂ → ∀ ω,
    w (F₁ ∪ F₂) ω = w F₁ (restrict₂ (π := Ω) subset_union_left ω) *
      w F₂ (restrict₂ (π := Ω) subset_union_right ω)
  /-- The terms are measurable. -/
  measurable_term : ∀ F ∈ D.admissible, ∀ Y ∈ D.terms F, Measurable (f F Y)
  /-- `|f_F(Y, ω)| ≤ β(Y)`. -/
  norm_term_le : ∀ F ∈ D.admissible, ∀ Y ∈ D.terms F, ∀ ω, ‖f F Y ω‖ ≤ β Y
  /-- `f_F(Y, ω) = f_{F'}(Y, ω|_{F'})` if `F = F' ∪ F''`, `F'` and `F''` are apart, and `Y` is not
  `≁` a body of `F''`. -/
  term_union : ∀ F' F'' : Finset S, F' ∪ F'' ∈ D.admissible → D.Apart F' F'' →
    ∀ Y ∈ D.terms (F' ∪ F''), (∀ ρ ∈ F'', ¬NotSim Y (D.body ρ)) →
      ∀ ω, f (F' ∪ F'') Y ω = f F' Y (restrict₂ (π := Ω) subset_union_left ω)

variable (w : ∀ F : Finset S, (∀ σ : F, Ω σ) → ℂ)
  (f : ∀ F : Finset S, Finset (Fin 4 → ZMod m) → (∀ σ : F, Ω σ) → ℂ)

/-- The product measure `μ_F` of a family. -/
noncomputable def familyMeasure (F : Finset S) : Measure (∀ σ : F, Ω σ) :=
  Measure.pi fun σ : F ↦ D.measure σ

/-- **The sum over the seeds** (Core, `prop:seed-exponentiation`):
`Ξ = Σ_{F ∈ 𝔉} ∫ w_F(ω) exp(Σ_{Y ∈ 𝒴(F)} f_F(Y, ω)) μ_F(dω)`. -/
noncomputable def partitionFunction : ℂ :=
  ∑ F ∈ D.admissible, ∫ ω, w F ω * Complex.exp (∑ Y ∈ D.terms F, f F Y ω) ∂D.familyMeasure F

/-- **The pairs `(F, 𝐃)`** of an admissible family and a subset `𝐃 ⊆ 𝒴(F)`. -/
noncomputable def pairs : Finset ((_ : Finset S) × Finset (Finset (Fin 4 → ZMod m))) :=
  D.admissible.sigma fun F ↦ (D.terms F).powerset

/-- The union of the bodies of the seeds of `F` and of the sets of `𝐃`. -/
noncomputable def pairUnion (p : (_ : Finset S) × Finset (Finset (Fin 4 → ZMod m))) :
    Finset (Fin 4 → ZMod m) :=
  p.1.biUnion D.body ∪ p.2.biUnion id

/-- The integrand of the term of a pair, `w_F Π_{Y ∈ 𝐃} (e^{f_F(Y)} - 1)`. -/
noncomputable def pairIntegrand (p : (_ : Finset S) × Finset (Finset (Fin 4 → ZMod m)))
    (ω : ∀ σ : p.1, Ω σ) : ℂ :=
  w p.1 ω * ∏ Y ∈ p.2, (Complex.exp (f p.1 Y ω) - 1)

/-- The term of a pair, `∫ w_F Π_{Y ∈ 𝐃} (e^{f_F(Y)} - 1) dμ_F`. -/
noncomputable def pairIntegral (p : (_ : Finset S) × Finset (Finset (Fin 4 → ZMod m))) : ℂ :=
  ∫ ω, pairIntegrand w f p ω ∂D.familyMeasure p.1

/-- **The activity** `𝖧(Z)` (Core, `prop:seed-exponentiation`): the sum over the pairs `(F, 𝐃)`
with the union `Z` of `∫ w_F Π_{Y ∈ 𝐃} (e^{f_F(Y)} - 1) dμ_F`.  For `Z ≠ ∅` the families are
nonempty (`nonempty_of_pairUnion_eq`), as the Core asks. -/
noncomputable def activity (Z : Finset (Fin 4 → ZMod m)) : ℂ :=
  ∑ p ∈ D.pairs with D.pairUnion p = Z, D.pairIntegral w f p

variable {D w f} {β : Finset (Fin 4 → ZMod m) → ℝ} {F F₁ F₂ : Finset S}
  {p : (_ : Finset S) × Finset (Finset (Fin 4 → ZMod m))} {Z Z₁ Z₂ : Finset (Fin 4 → ZMod m)}

theorem mem_pairs : p ∈ D.pairs ↔ p.1 ∈ D.admissible ∧ p.2 ⊆ D.terms p.1 := by
  simp [pairs]

theorem Apart.symm (h : D.Apart F₁ F₂) : D.Apart F₂ F₁ :=
  fun σ hσ ρ hρ hn ↦ h ρ hρ σ hσ (notSim_symm hn)

/-- Families which are apart are disjoint. -/
theorem Apart.disjoint (h : D.Apart F₁ F₂) : Disjoint F₁ F₂ :=
  disjoint_left.2 fun σ h₁ h₂ ↦ h σ h₁ σ h₂ (notSim_refl (D.isConn_body σ).nonempty)

variable (D) in
/-- `𝒴(∅) = ∅` (Core, `def:seed-data`(v)). -/
theorem terms_empty : D.terms ∅ = ∅ :=
  eq_empty_of_forall_notMem fun Y hY ↦ by
    obtain ⟨σ, hσ, -⟩ := D.exists_notSim_of_mem_terms ∅ D.empty_mem Y hY
    exact absurd hσ (notMem_empty σ)

/-- The family of a pair with a nonempty union is nonempty. -/
theorem nonempty_of_pairUnion_eq (hp : p ∈ D.pairs) (hZ : (D.pairUnion p).Nonempty) :
    p.1.Nonempty := by
  obtain ⟨F, E⟩ := p
  rw [nonempty_iff_ne_empty]
  rintro rfl
  obtain rfl : E = ∅ := subset_empty.1 (D.terms_empty ▸ (mem_pairs.1 hp).2)
  simp [pairUnion] at hZ

theorem body_subset_pairUnion {σ : S} (hσ : σ ∈ p.1) : D.body σ ⊆ D.pairUnion p :=
  (subset_biUnion_of_mem D.body hσ).trans subset_union_left

theorem subset_pairUnion {Y : Finset (Fin 4 → ZMod m)} (hY : Y ∈ p.2) : Y ⊆ D.pairUnion p :=
  (subset_biUnion_of_mem id hY).trans subset_union_right

/-! ### The expansion -/

/-- The integrand of a pair is dominated by a constant multiple of the product of the majorants. -/
theorem IsLocalData.norm_pairIntegrand_le (h : D.IsLocalData β w f) (hp : p ∈ D.pairs)
    (ω : ∀ σ : p.1, Ω σ) :
    ‖pairIntegrand w f p ω‖ ≤
      (∏ σ : p.1, (D.majorant σ (ω σ) : ℝ)) * ∏ Y ∈ p.2, (β Y * Real.exp (β Y)) := by
  obtain ⟨hF, hD⟩ := mem_pairs.1 hp
  rw [pairIntegrand, norm_mul, norm_prod]
  refine mul_le_mul (h.norm_weight_le _ hF ω) (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
    fun Y hY ↦ ?_) (prod_nonneg fun _ _ ↦ norm_nonneg _)
    (prod_nonneg fun _ _ ↦ NNReal.coe_nonneg _)
  have hβ := h.norm_term_le _ hF Y (hD hY) ω
  have h0 := (norm_nonneg _).trans hβ
  have := Complex.norm_exp_sub_sum_le_norm_mul_exp (f p.1 Y ω) 1
  simp only [sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one] at this
  exact this.trans (by gcongr)

theorem IsLocalData.measurable_pairIntegrand (h : D.IsLocalData β w f) (hp : p ∈ D.pairs) :
    Measurable (pairIntegrand w f p) := by
  obtain ⟨hF, hD⟩ := mem_pairs.1 hp
  exact (h.measurable_weight _ hF).mul (Finset.measurable_fun_prod _ fun Y hY ↦
    (Complex.measurable_exp.comp (h.measurable_term _ hF Y (hD hY))).sub_const 1)

variable (D) in
/-- The integral of the product of the majorants of a family is at most `Π_{σ ∈ F} τ_σ`. -/
theorem lintegral_prod_majorant_le (F : Finset S) :
    ∫⁻ ω, ∏ σ : F, (D.majorant σ (ω σ) : ℝ≥0∞) ∂D.familyMeasure F ≤ ∏ σ ∈ F, (D.mass σ : ℝ≥0∞) := by
  rw [familyMeasure, lintegral_fintype_prod_eq_prod (μ := fun σ : F ↦ D.measure σ)
    (f := fun σ ω ↦ (D.majorant σ ω : ℝ≥0∞)) fun σ ↦ (D.measurable_majorant σ).coe_nnreal_ennreal]
  rw [← prod_coe_sort F fun σ ↦ (D.mass σ : ℝ≥0∞)]
  exact prod_le_prod fun σ _ ↦ D.lintegral_majorant_le σ

variable (D) in
/-- The product of the majorants of a family is integrable. -/
theorem integrable_prod_majorant (F : Finset S) :
    Integrable (fun ω : ∀ σ : F, Ω σ ↦ ∏ σ : F, (D.majorant σ (ω σ) : ℝ)) (D.familyMeasure F) := by
  refine ⟨(Finset.measurable_fun_prod _ fun (σ : F) _ ↦ ((D.measurable_majorant σ).comp
    (measurable_pi_apply σ)).coe_nnreal_real).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun ω ↦ ?_))
    ((D.lintegral_prod_majorant_le F).trans_lt (ENNReal.prod_lt_top fun σ _ ↦ ENNReal.coe_lt_top))
  simp only [← NNReal.coe_prod, ← ENNReal.ofNNReal_finsetProd]
  exact NNReal.eNorm_eq _

theorem IsLocalData.integrable_pairIntegrand (h : D.IsLocalData β w f) (hp : p ∈ D.pairs) :
    Integrable (pairIntegrand w f p) (D.familyMeasure p.1) :=
  ((D.integrable_prod_majorant p.1).mul_const _).mono'
    (h.measurable_pairIntegrand hp).aestronglyMeasurable
    (Filter.Eventually.of_forall (h.norm_pairIntegrand_le hp))

/-- **The bound of the term of a pair** (Core, the proof of `prop:seed-exponentiation`(ii)): the
masses of the seeds of `F` times the bounds `|e^f - 1| ≤ β e^β` of the factors of `𝐃`. -/
theorem IsLocalData.norm_pairIntegral_le (h : D.IsLocalData β w f) (hβ : ∀ Y, 0 ≤ β Y)
    (hp : p ∈ D.pairs) :
    ‖D.pairIntegral w f p‖ ≤
      (∏ σ ∈ p.1, (D.mass σ : ℝ)) * ∏ Y ∈ p.2, (β Y * Real.exp (β Y)) := by
  refine (norm_integral_le_of_norm_le ((D.integrable_prod_majorant p.1).mul_const _)
    (Filter.Eventually.of_forall (h.norm_pairIntegrand_le hp))).trans ?_
  rw [integral_mul_const]
  refine mul_le_mul_of_nonneg_right ?_
    (prod_nonneg fun Y _ ↦ mul_nonneg (hβ Y) (Real.exp_pos _).le)
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω ↦
    prod_nonneg fun _ _ ↦ NNReal.coe_nonneg _) (D.integrable_prod_majorant p.1).1]
  refine ENNReal.toReal_le_of_le_ofReal (prod_nonneg fun _ _ ↦ NNReal.coe_nonneg _) ?_
  simp only [← NNReal.coe_prod, ENNReal.ofReal_coe_nnreal, ENNReal.ofNNReal_finsetProd]
  exact D.lintegral_prod_majorant_le p.1

/-- **`Ξ = Σ_Z 𝖧(Z)`**, the sum over all unions `Z` of cubes: the exponential of the sum of the
terms is expanded in the subsets of `𝒴(F)`. -/
theorem IsLocalData.partitionFunction_eq_sum_activity (h : D.IsLocalData β w f) :
    D.partitionFunction w f = ∑ Z, D.activity w f Z := by
  simp only [activity]
  rw [sum_fiberwise, pairs, sum_sigma, partitionFunction]
  refine sum_congr rfl fun F hF ↦ ?_
  simp only [pairIntegral]
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_))
    (integral_finsetSum _ fun E hE ↦
      h.integrable_pairIntegrand (p := ⟨F, E⟩) (mem_pairs.2 ⟨hF, mem_powerset.1 hE⟩))
  simp only [pairIntegrand]
  rw [Complex.exp_sum_eq_sum_powerset_prod_exp_sub_one, mul_sum]

/-- A nonempty union `Z` of cubes with `𝖧(Z) ≠ 0` contains the body of a seed. -/
theorem exists_body_subset_of_activity_ne_zero (hZ : Z.Nonempty) (h : D.activity w f Z ≠ 0) :
    ∃ σ, D.body σ ⊆ Z := by
  obtain ⟨p, hp, -⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hp', rfl⟩ := mem_filter.1 hp
  obtain ⟨σ, hσ⟩ := nonempty_of_pairUnion_eq hp' hZ
  exact ⟨σ, body_subset_pairUnion hσ⟩

/-! ### The factorisation -/

/-- `𝖧(∅) = 1`: the only pair with an empty union is `(∅, ∅)`. -/
theorem IsLocalData.activity_empty (h : D.IsLocalData β w f) : D.activity w f ∅ = 1 := by
  have hpairs : {p ∈ D.pairs | D.pairUnion p = ∅} = {⟨∅, ∅⟩} := by
    ext ⟨F, E⟩
    rw [mem_filter, mem_singleton, mem_pairs]
    constructor
    · rintro ⟨⟨hF, hE⟩, hp⟩
      have hF0 : F = ∅ := eq_empty_of_forall_notMem fun σ hσ ↦
        (D.isConn_body σ).nonempty.ne_empty
          (subset_empty.1 (hp ▸ body_subset_pairUnion (p := ⟨F, E⟩) hσ))
      subst hF0
      obtain rfl : E = ∅ := subset_empty.1 (D.terms_empty ▸ hE)
      rfl
    · rintro ⟨⟩
      exact ⟨⟨D.empty_mem, empty_subset _⟩, by simp [pairUnion]⟩
  rw [activity, hpairs, sum_singleton, pairIntegral, familyMeasure, Measure.pi_of_empty,
    integral_dirac]
  simp [pairIntegrand, h.weight_empty]

/-- The locality of the terms for the second of two families which are apart. -/
theorem IsLocalData.term_union_right (h : D.IsLocalData β w f) (hF : F₁ ∪ F₂ ∈ D.admissible)
    (hapart : D.Apart F₁ F₂) {Y : Finset (Fin 4 → ZMod m)} (hY : Y ∈ D.terms (F₁ ∪ F₂))
    (hY₁ : ∀ ρ ∈ F₁, ¬NotSim Y (D.body ρ)) (ω : ∀ σ : ↥(F₁ ∪ F₂), Ω σ) :
    f (F₁ ∪ F₂) Y ω = f F₂ Y (restrict₂ (π := Ω) subset_union_right ω) := by
  have key : ∀ F, F = F₂ ∪ F₁ → F ∈ D.admissible → Y ∈ D.terms F → ∀ (hsub : F₂ ⊆ F)
      (ω : ∀ σ : F, Ω σ), f F Y ω = f F₂ Y (restrict₂ (π := Ω) hsub ω) := by
    rintro _ rfl hF hY _ ω
    exact h.term_union F₂ F₁ hF hapart.symm Y hY hY₁ ω
  exact key _ (union_comm F₁ F₂) hF hY subset_union_right ω

/-- The members of `𝒴(F₁)` which are not `≁` a body of `F₂` belong to `𝒴(F₁ ∪ F₂)`. -/
theorem mem_terms_union (hF : F₁ ∪ F₂ ∈ D.admissible) (hapart : D.Apart F₁ F₂)
    {Y : Finset (Fin 4 → ZMod m)} (hY : Y ∈ D.terms F₁) (hY₂ : ∀ ρ ∈ F₂, ¬NotSim Y (D.body ρ)) :
    Y ∈ D.terms (F₁ ∪ F₂) :=
  (D.mem_terms_union_iff F₁ F₂ hF hapart Y (D.isConn_of_mem_terms F₁
    ((D.union_mem_iff F₁ F₂ hapart).1 hF).1 Y hY) hY₂).2 hY

/-- The term of the union of two pairs which are apart is the product of the terms (the theorem of
Fubini). -/
theorem IsLocalData.pairIntegral_union (h : D.IsLocalData β w f)
    {E₁ E₂ : Finset (Finset (Fin 4 → ZMod m))} (h₁ : E₁ ⊆ D.terms F₁) (h₂ : E₂ ⊆ D.terms F₂)
    (hF : F₁ ∪ F₂ ∈ D.admissible) (hapart : D.Apart F₁ F₂) (hE : Disjoint E₁ E₂)
    (h₁₂ : ∀ Y ∈ E₁, ∀ ρ ∈ F₂, ¬NotSim Y (D.body ρ))
    (h₂₁ : ∀ Y ∈ E₂, ∀ ρ ∈ F₁, ¬NotSim Y (D.body ρ)) :
    D.pairIntegral w f ⟨F₁ ∪ F₂, E₁ ∪ E₂⟩ =
      D.pairIntegral w f ⟨F₁, E₁⟩ * D.pairIntegral w f ⟨F₂, E₂⟩ := by
  have key : ∀ ω : ∀ σ : ↥(F₁ ∪ F₂), Ω σ, pairIntegrand w f ⟨F₁ ∪ F₂, E₁ ∪ E₂⟩ ω =
      pairIntegrand w f ⟨F₁, E₁⟩ (restrict₂ (π := Ω) subset_union_left ω) *
        pairIntegrand w f ⟨F₂, E₂⟩ (restrict₂ (π := Ω) subset_union_right ω) := fun ω ↦ by
    simp only [pairIntegrand]
    rw [h.weight_union F₁ F₂ hF hapart, prod_union hE,
      prod_congr rfl fun Y hY ↦ by rw [h.term_union F₁ F₂ hF hapart Y
        (mem_terms_union hF hapart (h₁ hY) (h₁₂ Y hY)) (h₁₂ Y hY)],
      prod_congr (s₁ := E₂) rfl fun Y hY ↦ by rw [h.term_union_right hF hapart
        (union_comm F₂ F₁ ▸ mem_terms_union (union_comm F₁ F₂ ▸ hF) hapart.symm (h₂ hY)
          (h₂₁ Y hY)) (h₂₁ Y hY)]]
    ring
  simp only [pairIntegral, familyMeasure, key]
  rw [← (measurePreserving_piFinsetUnion hapart.disjoint D.measure).integral_comp',
    ← integral_prod_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hl : restrict₂ (π := Ω) subset_union_left
      (MeasurableEquiv.piFinsetUnion Ω hapart.disjoint x) = x.1 :=
    funext fun σ ↦ Equiv.piFinsetUnion_left Ω hapart.disjoint σ.2 _
  have hr : restrict₂ (π := Ω) subset_union_right
      (MeasurableEquiv.piFinsetUnion Ω hapart.disjoint x) = x.2 :=
    funext fun σ ↦ Equiv.piFinsetUnion_right Ω hapart.disjoint σ.2 _
  simp only [hl, hr]

variable (D) in
/-- **The part of a pair in a union** `Z` of cubes: the seeds with a body in `Z` and the sets of
`𝐃` in `Z`. -/
noncomputable def pairPart (Z : Finset (Fin 4 → ZMod m))
    (p : (_ : Finset S) × Finset (Finset (Fin 4 → ZMod m))) :
    (_ : Finset S) × Finset (Finset (Fin 4 → ZMod m)) :=
  ⟨{σ ∈ p.1 | D.body σ ⊆ Z}, {Y ∈ p.2 | Y ⊆ Z}⟩

section Parts

variable (hZ : (wallGraph (ZMod m)).Separated (Z₁ : Set (Fin 4 → ZMod m)) Z₂)
include hZ

/-- A set in `Z₂` which is connected does not lie in `Z₁`. -/
theorem not_subset_of_separated {X : Finset (Fin 4 → ZMod m)} (hX : IsConn X) (h₂ : X ⊆ Z₂) :
    ¬X ⊆ Z₁ :=
  fun h₁ ↦ not_notSim_of_separated hZ h₁ h₂ (notSim_refl hX.nonempty)

/-- The parts of a pair in two separated unions make up the pair. -/
theorem pairPart_union (hp : p ∈ D.pairs) (hpZ : D.pairUnion p ⊆ Z₁ ∪ Z₂) :
    (⟨(D.pairPart Z₁ p).1 ∪ (D.pairPart Z₂ p).1, (D.pairPart Z₁ p).2 ∪ (D.pairPart Z₂ p).2⟩ :
      (_ : Finset S) × Finset (Finset (Fin 4 → ZMod m))) = p := by
  obtain ⟨F, E⟩ := p
  obtain ⟨hF, hE⟩ := mem_pairs.1 hp
  have hor : ∀ X, IsConn X → X ⊆ D.pairUnion ⟨F, E⟩ → X ⊆ Z₁ ∨ X ⊆ Z₂ := fun X hX h ↦ by
    simpa only [coe_subset] using hZ.subset_or_subset hX (by exact_mod_cast h.trans hpZ)
  simp only [pairPart, ← filter_or]
  congr 1
  · exact filter_true_of_mem fun σ hσ ↦ hor _ (D.isConn_body σ) (body_subset_pairUnion hσ)
  · exact filter_true_of_mem fun Y hY ↦ hor _ (D.isConn_of_mem_terms F hF Y (hE hY))
      (subset_pairUnion hY)

/-- The families of the two parts of a pair are apart. -/
theorem apart_pairPart : D.Apart (D.pairPart Z₁ p).1 (D.pairPart Z₂ p).1 :=
  fun _ hσ _ hρ ↦ not_notSim_of_separated hZ (mem_filter.1 hσ).2 (mem_filter.1 hρ).2

/-- The part of a pair in one of two separated unions is a pair. -/
theorem pairPart_mem (hp : p ∈ D.pairs) (hpZ : D.pairUnion p ⊆ Z₁ ∪ Z₂) :
    D.pairPart Z₁ p ∈ D.pairs := by
  have hun : (D.pairPart Z₁ p).1 ∪ (D.pairPart Z₂ p).1 = p.1 :=
    congrArg Sigma.fst (pairPart_union hZ hp hpZ)
  obtain ⟨hF, hE⟩ := mem_pairs.1 hp
  have hF' : (D.pairPart Z₁ p).1 ∪ (D.pairPart Z₂ p).1 ∈ D.admissible := by rwa [hun]
  refine mem_pairs.2 ⟨((D.union_mem_iff _ _ (apart_pairPart hZ)).1 hF').1, fun Y hY ↦ ?_⟩
  obtain ⟨hY, hYZ⟩ := mem_filter.1 hY
  refine (D.mem_terms_union_iff _ _ hF' (apart_pairPart hZ) Y
    (D.isConn_of_mem_terms _ hF Y (hE hY)) fun ρ hρ ↦
      not_notSim_of_separated hZ hYZ (mem_filter.1 hρ).2).1 ?_
  rw [hun]
  exact hE hY

/-- The part of a pair with the union `Z₁ ∪ Z₂` in `Z₁` has the union `Z₁`. -/
theorem pairUnion_pairPart (hp : p ∈ D.pairs) (hpZ : D.pairUnion p = Z₁ ∪ Z₂) :
    D.pairUnion (D.pairPart Z₁ p) = Z₁ := by
  obtain ⟨hF, hE⟩ := mem_pairs.1 hp
  have hor : ∀ X, IsConn X → X ⊆ D.pairUnion p → ∀ x ∈ X, x ∈ Z₁ → X ⊆ Z₁ :=
    fun X hX h x hx hxZ ↦ by
      refine (hZ.subset_or_subset hX (by exact_mod_cast h.trans hpZ.subset)).elim id fun h₂ ↦ ?_
      exact absurd rfl (hZ x hxZ x (h₂ hx)).1
  refine subset_antisymm (union_subset (biUnion_subset.2 fun σ hσ ↦ (mem_filter.1 hσ).2)
    (biUnion_subset.2 fun Y hY ↦ (mem_filter.1 hY).2)) fun x hx ↦ ?_
  have hxp : x ∈ D.pairUnion p := hpZ ▸ mem_union_left Z₂ hx
  rcases mem_union.1 hxp with h | h
  · obtain ⟨σ, hσ, hxσ⟩ := mem_biUnion.1 h
    exact mem_union_left _ (mem_biUnion.2 ⟨σ, mem_filter.2 ⟨hσ,
      hor _ (D.isConn_body σ) (body_subset_pairUnion hσ) x hxσ hx⟩, hxσ⟩)
  · obtain ⟨Y, hY, hxY⟩ := mem_biUnion.1 h
    exact mem_union_right _ (mem_biUnion.2 ⟨Y, mem_filter.2 ⟨hY,
      hor _ (D.isConn_of_mem_terms _ hF Y (hE hY)) (subset_pairUnion hY) x hxY hx⟩, hxY⟩)

/-- The part in `Z₁` of the union of pairs with the unions `Z₁` and `Z₂` is the first pair. -/
theorem pairPart_union_left {q : (_ : Finset S) × Finset (Finset (Fin 4 → ZMod m))}
    (hq : q ∈ D.pairs) (hpZ : D.pairUnion p = Z₁) (hqZ : D.pairUnion q = Z₂) :
    D.pairPart Z₁ ⟨p.1 ∪ q.1, p.2 ∪ q.2⟩ = p := by
  obtain ⟨F, E⟩ := p
  obtain ⟨F', E'⟩ := q
  obtain ⟨hF', hE'⟩ := mem_pairs.1 hq
  simp only [pairPart, filter_union]
  congr 1
  · rw [filter_true_of_mem fun σ hσ ↦ hpZ ▸ body_subset_pairUnion (p := ⟨F, E⟩) hσ,
      filter_false_of_mem fun σ hσ ↦ not_subset_of_separated hZ (D.isConn_body σ)
        (hqZ ▸ body_subset_pairUnion (p := ⟨F', E'⟩) hσ), union_empty]
  · rw [filter_true_of_mem fun Y hY ↦ hpZ ▸ subset_pairUnion (p := ⟨F, E⟩) hY,
      filter_false_of_mem fun Y hY ↦ not_subset_of_separated hZ
        (D.isConn_of_mem_terms F' hF' Y (hE' hY))
        (hqZ ▸ subset_pairUnion (p := ⟨F', E'⟩) hY), union_empty]

/-- Two pairs with the unions `Z₁` and `Z₂` have no sets which are `≁`. -/
theorem apart_of_pairUnion {q : (_ : Finset S) × Finset (Finset (Fin 4 → ZMod m))}
    (hp : p ∈ D.pairs) (hpZ : D.pairUnion p = Z₁) (hqZ : D.pairUnion q = Z₂) :
    D.Apart p.1 q.1 ∧ (∀ Y ∈ p.2, ∀ ρ ∈ q.1, ¬NotSim Y (D.body ρ)) ∧
      (∀ Y ∈ q.2, ∀ ρ ∈ p.1, ¬NotSim Y (D.body ρ)) ∧ Disjoint p.2 q.2 := by
  subst hpZ hqZ
  refine ⟨fun σ hσ ρ hρ ↦ not_notSim_of_separated hZ (body_subset_pairUnion hσ)
      (body_subset_pairUnion hρ),
    fun Y hY ρ hρ ↦ not_notSim_of_separated hZ (subset_pairUnion hY) (body_subset_pairUnion hρ),
    fun Y hY ρ hρ ↦ not_notSim_of_separated hZ.symm (subset_pairUnion hY)
      (body_subset_pairUnion hρ),
    disjoint_left.2 fun Y hY hY' ↦ ?_⟩
  obtain ⟨hF, hE⟩ := mem_pairs.1 hp
  exact not_subset_of_separated hZ (D.isConn_of_mem_terms _ hF Y (hE hY)) (subset_pairUnion hY')
    (subset_pairUnion hY)

/-- **The activities are multiplicative** (Core, the proof of `prop:seed-exponentiation`(i)):
`𝖧(Z₁ ∪ Z₂) = 𝖧(Z₁) 𝖧(Z₂)` if `Z₁` and `Z₂` share neither a cube nor a wall of a cube. -/
theorem IsLocalData.activity_union (h : D.IsLocalData β w f) :
    D.activity w f (Z₁ ∪ Z₂) = D.activity w f Z₁ * D.activity w f Z₂ := by
  rw [activity, activity, activity, sum_mul_sum, ← sum_product']
  have hZ' := hZ.symm
  symm
  refine sum_nbij' (fun q ↦ ⟨q.1.1 ∪ q.2.1, q.1.2 ∪ q.2.2⟩)
    (fun p ↦ (D.pairPart Z₁ p, D.pairPart Z₂ p)) (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun q hq ↦ ?_)
    (fun p hp ↦ ?_) fun q hq ↦ ?_
  · obtain ⟨p, q⟩ := q
    obtain ⟨⟨hp, hpZ⟩, hq, hqZ⟩ := by simpa only [mem_product, mem_filter] using hq
    obtain ⟨hF, hE⟩ := mem_pairs.1 hp
    obtain ⟨hF', hE'⟩ := mem_pairs.1 hq
    obtain ⟨hapart, h₁₂, h₂₁, -⟩ := apart_of_pairUnion hZ hp hpZ hqZ
    have hF₂ := (D.union_mem_iff _ _ hapart).2 ⟨hF, hF'⟩
    refine mem_filter.2 ⟨mem_pairs.2 ⟨hF₂, union_subset
      (fun Y hY ↦ mem_terms_union hF₂ hapart (hE hY) (h₁₂ Y hY)) fun Y hY ↦ ?_⟩, ?_⟩
    · rw [union_comm]
      exact mem_terms_union (union_comm q.1 p.1 ▸ hF₂) hapart.symm (hE' hY) (h₂₁ Y hY)
    · rw [← hpZ, ← hqZ, pairUnion, pairUnion, pairUnion, union_biUnion, union_biUnion,
        union_union_union_comm]
  · obtain ⟨hp, hpZ⟩ := mem_filter.1 hp
    have hpZ' : D.pairUnion p = Z₂ ∪ Z₁ := hpZ.trans (union_comm _ _)
    exact mem_product.2 ⟨mem_filter.2 ⟨pairPart_mem hZ hp hpZ.subset, pairUnion_pairPart hZ hp hpZ⟩,
      mem_filter.2 ⟨pairPart_mem hZ' hp hpZ'.subset, pairUnion_pairPart hZ' hp hpZ'⟩⟩
  · obtain ⟨p, q⟩ := q
    obtain ⟨⟨hp, hpZ⟩, hq, hqZ⟩ := by simpa only [mem_product, mem_filter] using hq
    refine Prod.ext (pairPart_union_left hZ hq hpZ hqZ) ?_
    simp only [union_comm p.1, union_comm p.2]
    exact pairPart_union_left hZ' hp hqZ hpZ
  · obtain ⟨hp, hpZ⟩ := mem_filter.1 hp
    exact pairPart_union hZ hp hpZ.subset
  · obtain ⟨p, q⟩ := q
    obtain ⟨⟨hp, hpZ⟩, hq, hqZ⟩ := by simpa only [mem_product, mem_filter] using hq
    obtain ⟨hF, hE⟩ := mem_pairs.1 hp
    obtain ⟨hF', hE'⟩ := mem_pairs.1 hq
    obtain ⟨hapart, h₁₂, h₂₁, hdisj⟩ := apart_of_pairUnion hZ hp hpZ hqZ
    exact (h.pairIntegral_union hE hE' ((D.union_mem_iff _ _ hapart).2 ⟨hF, hF'⟩) hapart hdisj
      h₁₂ h₂₁).symm

end Parts

/-- **The sum over the seeds is the polymer sum of the activities** (Core,
`prop:seed-exponentiation`(i)): `Ξ` is the polymer sum `eq:polymer-sum` of `𝖧` over all connected
unions of cubes. -/
theorem IsLocalData.partitionFunction_eq_polymerSum (h : D.IsLocalData β w f) :
    D.partitionFunction w f = polymerSum (domains m) fun Z ↦ D.activity w f Z := by
  rw [h.partitionFunction_eq_sum_activity,
    ← sum_prod_components_eq_polymerSum (domains m) (fun Z hZ ↦ mem_domains.1 hZ)]
  have hsub : ∀ Z : Finset (Fin 4 → ZMod m), components Z ⊆ domains m := fun Z C hC ↦ by
    rw [components_eq_parts_componentsIn] at hC
    exact mem_domains.2 (SimpleGraph.connected_induce_of_mem_parts hC)
  rw [filter_true_of_mem fun Z _ ↦ hsub Z]
  refine sum_congr rfl fun Z _ ↦ ?_
  rcases Z.eq_empty_or_nonempty with rfl | hZ
  · rw [h.activity_empty, components_eq_parts_componentsIn,
      Finpartition.parts_eq_empty_iff.2 rfl,
      prod_empty]
  · rw [components_eq_parts_componentsIn]
    exact SimpleGraph.eq_prod_parts_componentsIn (φ := D.activity w f)
      (fun t u htu _ _ ↦ h.activity_union htu) hZ

end SeedSystem

end CoreLean.WilsonLoop.Cubes
