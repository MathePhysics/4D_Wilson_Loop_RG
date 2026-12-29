module

public import CoreLean.WilsonLoop.Core.ROperation
public import CoreLean.WilsonLoop.Lattice.ResampleProd

/-!
# The parts of `Π_{X ∈ 𝒳} 𝐑_X` do not depend on the order of the components

The operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:r-operation`(iv))
applies to a term the product `Π_{X ∈ 𝒳} 𝐑_X` of the operations
`𝐑_X τ = χ_n(X^{∼-6}) 𝐑̄'_X τ + (1 - χ_n(X^{∼-6})) 𝐑'_X τ` (`def:r-operation`(iii),
`eq:r-component`) of a set `𝒳` of small and old components, and remarks after the definition that
"the operations of different components commute".  On terms the product is a fold along a list
(`Label.rComponentsTerm`), and its parts for two orders of the list are terms with different
fields: the fields of a part are nested pairs, one value on the box of each component, in the
order of the list.  This file shows that nothing else depends on the order: the measures `𝐓[F]`
and the complex measures of the parts are the same for every order of `𝒳`, and the
fields of a part project to those of the base term, with the block field of the base term off the
boxes.  It adds the bonds of the domain `Ω_n` of the new label (the text after `lem:r-integrals`).

## Main definitions

* `ExpansionTerm.SameComplexIntegrals E t t'`: two terms integrate every bounded strongly
  measurable function alike against their complex measures; for integrable integrands they have
  the same complex measure (`SameComplexIntegrals.complexMeasure_eq`), and if they are positive the
  same mass (`SameComplexIntegrals.mass_eq`).
* `Label.rComponentsTermBase l 𝒳₁ t`: the projection of the fields of a part of `Π_{X ∈ l} 𝐑_X`
  on `t` to the fields of `t`.

## Main statements

* `Label.toBlock_rComponentsTerm_of_notMem`: off the bonds with an end in the boxes of `l`, the
  block field of a part is that of the base term at the projected field.
* `Label.toMeasure_rComponentTerm`: the measure of a part of `𝐑_X` is the resampling of the
  term's measure on the box, with the density of the weight; `toMeasure_rComponentTerm_congr`.
* `ExpansionTerm.SameComplexIntegrals.rComponentTerm`: terms with integrable integrands which
  integrate alike have parts of `𝐑_X` which integrate alike.
* `Label.rel_rComponentsTerm_of_perm`: a reflexive and transitive relation between terms which
  every `𝐑_X` respects and in which the `𝐑_X` of distinct components commute relates the parts
  for two orders of a list.
* `Label.toMeasure_rComponentsTerm_perm`, `Label.complexMeasure_rComponentsTerm_perm`,
  `Label.complexIntegral_rComponentsTerm_perm` (the remark after `def:r-operation`): the measures
  and the complex measures of the parts do not depend on the order of the components; the forms
  `_of_toFinset_eq`, `_eq_toList` and `_toList_insert` of each for finite sets.
* `Label.rLabel_innerBonds`, `Label.IsSmallOld.treatedBoxBonds_subset_bondsMeeting_region`: the
  bonds with an end in the new `Ω_n` are the old ones and those with an end in `𝒵`, among which
  the bonds with an end in the box `Λ_X` of every treated component.

## Implementation notes

The parts are kept as a fold along a list, the shape of `Label.rComponentsTerm`: there is no
order-free product of terms, their fields being of different types.  The order-free statements are
about what the Core's operation acts on, the measures `𝐓[F]` (`ExpansionTerm.toMeasure`) and the
complex measures, the latter through the integrals of bounded strongly measurable functions
(`ExpansionTerm.complexIntegral`).  No hypothesis is asked beyond those of the commutation of two
components (`Label.toMeasure_rComponentTerm_comm`, `Label.complexIntegral_rComponentTerm_comm`):
the components are small and old (the order statements need no `Nodup`: a swap of a component
with itself changes nothing); the complex form asks in addition that the
integrand of the term be integrable and the test function bounded, as `Label.IsRIntegralsTest`
does.

## References

* Core, `def:r-operation`(iii), (iv), `eq:r-component` and the remark after it, the new label after
  `lem:r-integrals`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

universe u u' u''

namespace ExpansionTerm

/-! ### Terms with the same complex measure -/

section SameComplexIntegrals

variable {V : Type*} [MeasurableSpace V] (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Two terms integrate every bounded strongly measurable function alike** against their complex
measures `𝐓[F]` (`complexIntegral`).  The Core's operation `𝐑` acts on complex measures
(`def:r-operation`); on terms, whose fields may differ, its order-free statements take this form.
For integrable integrands and `E = ℂ` the two terms have the same complex measure
(`SameComplexIntegrals.complexMeasure_eq`). -/
def SameComplexIntegrals (t : ExpansionTerm.{u} V) (t' : ExpansionTerm.{u'} V) : Prop :=
  ∀ f : V → E, StronglyMeasurable f → (∃ c, ∀ W, ‖f W‖ ≤ c) →
    t.complexIntegral f = t'.complexIntegral f

variable {E}

/-- A term integrates every function as itself. -/
@[refl]
theorem SameComplexIntegrals.refl (t : ExpansionTerm.{u} V) : t.SameComplexIntegrals E t :=
  fun _ _ _ ↦ rfl

/-- `SameComplexIntegrals` is symmetric. -/
theorem SameComplexIntegrals.symm {t : ExpansionTerm.{u} V} {t' : ExpansionTerm.{u'} V}
    (h : t.SameComplexIntegrals E t') : t'.SameComplexIntegrals E t :=
  fun f hf hfc ↦ (h f hf hfc).symm

/-- `SameComplexIntegrals` is transitive. -/
theorem SameComplexIntegrals.trans {t : ExpansionTerm.{u} V} {t' : ExpansionTerm.{u'} V}
    {t'' : ExpansionTerm.{u''} V} (h : t.SameComplexIntegrals E t')
    (h' : t'.SameComplexIntegrals E t'') : t.SameComplexIntegrals E t'' :=
  fun f hf hfc ↦ (h f hf hfc).trans (h' f hf hfc)

variable (V E) in
/-- `SameComplexIntegrals` is an equivalence relation on the terms of one universe. -/
theorem equivalence_sameComplexIntegrals :
    Equivalence (SameComplexIntegrals.{u, u} (V := V) E) :=
  ⟨SameComplexIntegrals.refl, SameComplexIntegrals.symm, SameComplexIntegrals.trans⟩

/-- **Two terms with integrable integrands which integrate every bounded strongly measurable
function alike have the same complex measure `𝐓[F]`**: test on indicators
(`complexIntegral_indicator`). -/
theorem SameComplexIntegrals.complexMeasure_eq {t : ExpansionTerm.{u} V}
    {t' : ExpansionTerm.{u'} V} (h : t.SameComplexIntegrals ℂ t')
    (hF : Integrable t.integrand t.measure) (hF' : Integrable t'.integrand t'.measure) :
    t.complexMeasure = t'.complexMeasure := by
  ext s hs
  rw [← t.complexIntegral_indicator hF hs, ← t'.complexIntegral_indicator hF' hs]
  refine h _ (stronglyMeasurable_const.indicator hs) ⟨1, fun W ↦ ?_⟩
  by_cases hW : W ∈ s <;> simp [hW]

/-- **Two positive terms with integrable integrands which integrate alike have the same mass**: test
on `1` (`IsPositive.complexIntegral_one`). -/
theorem SameComplexIntegrals.mass_eq {t : ExpansionTerm.{u} V} {t' : ExpansionTerm.{u'} V}
    (h : t.SameComplexIntegrals ℂ t') (ht : t.IsPositive) (ht' : t'.IsPositive)
    (hF : Integrable t.integrand t.measure) (hF' : Integrable t'.integrand t'.measure) :
    t.mass = t'.mass := by
  have h₁ := h _ (stronglyMeasurable_const (b := (1 : ℂ))) ⟨1, fun _ ↦ norm_one.le⟩
  rw [ht.complexIntegral_one, ht'.complexIntegral_one] at h₁
  exact (ENNReal.toReal_eq_toReal_iff' (ht.integrable_iff.1 hF) (ht'.integrable_iff.1 hF')).1
    (Complex.ofReal_injective h₁)

/-- **Multiplying two integrands by the same constant keeps the terms integrating alike**
(`complexIntegral_mulIntegrand_const`). -/
theorem SameComplexIntegrals.mulIntegrand_const {t : ExpansionTerm.{u} V}
    {t' : ExpansionTerm.{u'} V} (h : t.SameComplexIntegrals E t') (a : ℂ) :
    (t.mulIntegrand (fun _ ↦ a) measurable_const).SameComplexIntegrals E
      (t'.mulIntegrand (fun _ ↦ a) measurable_const) := fun f hf hfc ↦ by
  rw [complexIntegral_mulIntegrand_const, complexIntegral_mulIntegrand_const, h f hf hfc]

/-- **Multiplying by a bounded function of the block field keeps two terms integrating alike**
(`complexIntegral_mulBlock`). -/
theorem SameComplexIntegrals.mulBlock {t : ExpansionTerm.{u} V} {t' : ExpansionTerm.{u'} V}
    (h : t.SameComplexIntegrals E t') {g : V → ℝ} (hg : Measurable g) (hgc : ∃ c, ∀ W, |g W| ≤ c) :
    (t.mulBlock hg).SameComplexIntegrals E (t'.mulBlock hg) := by
  intro f hf ⟨c, hfc⟩
  obtain ⟨d, hgd⟩ := hgc
  rw [complexIntegral_mulBlock, complexIntegral_mulBlock]
  refine h _ ((Complex.measurable_ofReal.comp hg).stronglyMeasurable.smul hf) ⟨d * c, fun W ↦ ?_⟩
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (hgd W) (hfc W) (norm_nonneg _) ((abs_nonneg _).trans (hgd W))

variable {N m : ℕ} {G : GaugeGroup N}

/-- **Resampling keeps two terms integrating alike**, for a finite kernel and integrable
integrands: the resampled terms integrate `f` as the terms integrate the average
`V ↦ ∫ f(glue v V) dκ(V)(v)` (`complexIntegral_resample`), which is bounded and strongly
measurable. -/
theorem SameComplexIntegrals.resample {t : ExpansionTerm.{u} (GField G m)}
    {t' : ExpansionTerm.{u'} (GField G m)} (h : t.SameComplexIntegrals E t')
    (B : Finset (Fin 4 × Site m)) (κ : Kernel (GField G m) (B → G.carrier)) [IsFiniteKernel κ]
    (hF : Integrable t.integrand t.measure) (hF' : Integrable t'.integrand t'.measure) :
    (t.resample B κ).SameComplexIntegrals E (t'.resample B κ) := by
  intro f hf ⟨c, hfc⟩
  rw [complexIntegral_resample t B κ hF hf hfc, complexIntegral_resample t' B κ hF' hf hfc]
  exact h _ (GField.stronglyMeasurable_integral_glue κ hf)
    ⟨_, GField.norm_integral_glue_le κ hfc⟩

end SameComplexIntegrals

end ExpansionTerm

variable {N : ℕ}

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N} [CompactSpace G.carrier]
  {P : ROperationParams} {𝔫 : StageNumbers C G}
  {r : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}

/-! ### The fields of a part over those of the base term -/

section Base

variable (ℓ P 𝔫 r s) in
/-- **The projection of the fields of a part of `Π_{X ∈ l} 𝐑_X` on a term to the fields of the
term** (Core, `def:r-operation`(iii), (iv)): a field of a part is a field of the term together with
the values on the box of each member of `l`, nested in the order of `l` (`Label.rComponentsTerm`);
the projection forgets the values on the boxes. -/
def rComponentsTermBase : (l : List (Finset (C.pi n ℓ.ord_le).Idx)) →
    (𝒳₁ : Finset (Finset (C.pi n ℓ.ord_le).Idx)) →
    (t : ExpansionTerm.{u} (GField G (C.cellNum n))) →
    (ℓ.rComponentsTerm P 𝔫 r s l 𝒳₁ t).Field → t.Field
  | [], _, _, x => x
  | _ :: l, 𝒳₁, t, x => rComponentsTermBase l 𝒳₁ t x.1

variable (𝒳₁ : Finset (Finset (C.pi n ℓ.ord_le).Idx))
  (t : ExpansionTerm.{u} (GField G (C.cellNum n)))

/-- The fields of the product over no component are those of the term. -/
@[simp]
theorem rComponentsTermBase_nil (x : (ℓ.rComponentsTerm P 𝔫 r s [] 𝒳₁ t).Field) :
    ℓ.rComponentsTermBase P 𝔫 r s [] 𝒳₁ t x = x :=
  rfl

/-- The projection along `X :: l` forgets the values on the box of `X`, then projects along
`l`. -/
@[simp]
theorem rComponentsTermBase_cons (X : Finset (C.pi n ℓ.ord_le).Idx)
    (l : List (Finset (C.pi n ℓ.ord_le).Idx))
    (x : (ℓ.rComponentsTerm P 𝔫 r s (X :: l) 𝒳₁ t).Field) :
    ℓ.rComponentsTermBase P 𝔫 r s (X :: l) 𝒳₁ t x = ℓ.rComponentsTermBase P 𝔫 r s l 𝒳₁ t x.1 :=
  rfl

/-- The projection of the fields of a part to those of the base term is measurable. -/
theorem measurable_rComponentsTermBase (l : List (Finset (C.pi n ℓ.ord_le).Idx)) :
    Measurable (ℓ.rComponentsTermBase P 𝔫 r s l 𝒳₁ t) := by
  induction l with
  | nil => exact measurable_id
  | cons X l ih => exact ih.comp measurable_fst

/-- **Off the bonds with an end in the boxes of `l`, the block field of a part of
`Π_{X ∈ l} 𝐑_X` is that of the base term** at the projected field (Core, `def:box-weight`(iv),
`def:r-operation`(iii)): each `𝐑_X` resamples the field on the bonds with an end in `Λ_X` only. -/
theorem toBlock_rComponentsTerm_of_notMem {l : List (Finset (C.pi n ℓ.ord_le).Idx)}
    (x : (ℓ.rComponentsTerm P 𝔫 r s l 𝒳₁ t).Field) {μ : Fin 4} {y : Site (C.cellNum n)}
    (h : ∀ X ∈ l, (μ, y) ∉ ℓ.treatedBoxBonds P X) :
    (ℓ.rComponentsTerm P 𝔫 r s l 𝒳₁ t).toBlock x μ y =
      t.toBlock (ℓ.rComponentsTermBase P 𝔫 r s l 𝒳₁ t x) μ y := by
  induction l with
  | nil => rfl
  | cons X l ih =>
    change GField.glue _ x.2 _ μ y = _
    rw [GField.glue_of_notMem (h X List.mem_cons_self)]
    exact ih x.1 fun Y hY ↦ h Y (List.mem_cons_of_mem X hY)

end Base

/-! ### The order of the components -/

section Order

variable {l₁ l₂ : List (Finset (C.pi n ℓ.ord_le).Idx)} {𝒳₁ : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  (t : ExpansionTerm.{u} (GField G (C.cellNum n)))

/-- **The parts of the product for two orders of the components are related** (Core, the remark
after `def:r-operation`): for a relation `R` between terms which every `𝐑_X`, `X ∈ l₁`, respects
on the terms with a property `p` which the `𝐑_X` keep, and in which the parts of `𝐑_X` and `𝐑_Y`
commute for distinct members, the parts along `l₁` and along a permutation `l₂` of `l₁` are
related.  Only reflexivity and transitivity of `R` are used. -/
theorem rel_rComponentsTerm_of_perm
    {R : ExpansionTerm.{u} (GField G (C.cellNum n)) → ExpansionTerm.{u} (GField G (C.cellNum n)) →
      Prop} (hRr : ∀ u, R u u) (hRt : ∀ {u v w}, R u v → R v w → R u w)
    (p : ExpansionTerm.{u} (GField G (C.cellNum n)) → Prop)
    (ht : p t) (hp : ∀ X ∈ l₁, ∀ b u, p u → p (ℓ.rComponentTerm P X 𝔫 (r X) s b u))
    (hcongr : ∀ X ∈ l₁, ∀ b u v, p u → p v → R u v →
      R (ℓ.rComponentTerm P X 𝔫 (r X) s b u) (ℓ.rComponentTerm P X 𝔫 (r X) s b v))
    (hcomm : ∀ X ∈ l₁, ∀ Y ∈ l₁, X ≠ Y → ∀ b b' u, p u →
      R (ℓ.rComponentTerm P X 𝔫 (r X) s b (ℓ.rComponentTerm P Y 𝔫 (r Y) s b' u))
        (ℓ.rComponentTerm P Y 𝔫 (r Y) s b' (ℓ.rComponentTerm P X 𝔫 (r X) s b u)))
    (h : l₁.Perm l₂) :
    R (ℓ.rComponentsTerm P 𝔫 r s l₁ 𝒳₁ t) (ℓ.rComponentsTerm P 𝔫 r s l₂ 𝒳₁ t) := by
  induction h with
  | nil => exact hRr _
  | @cons X m₁ m₂ h ih =>
    have hmem {Y} (hY : Y ∈ m₁) : Y ∈ X :: m₁ := List.mem_cons_of_mem X hY
    exact hcongr X List.mem_cons_self _ _ _
      (rComponentsTerm_induction t p ht fun Y hY ↦ hp Y (hmem hY))
      (rComponentsTerm_induction t p ht fun Y hY ↦ hp Y (hmem (h.symm.subset hY)))
      (ih (fun Y hY ↦ hp Y (hmem hY)) (fun Y hY ↦ hcongr Y (hmem hY))
        (fun Y hY Z hZ ↦ hcomm Y (hmem hY) Z (hmem hZ)))
  | swap X Y l =>
    by_cases hXY : Y = X
    · subst hXY
      exact hRr _
    exact hcomm Y List.mem_cons_self X (List.mem_cons_of_mem _ List.mem_cons_self) hXY _ _ _
      (rComponentsTerm_induction t p ht fun Z hZ ↦
        hp Z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hZ)))
  | trans h₁ h₂ ih₁ ih₂ =>
    exact hRt (ih₁ hp hcongr hcomm)
      (ih₂ (fun Y hY ↦ hp Y (h₁.symm.subset hY)) (fun Y hY ↦ hcongr Y (h₁.symm.subset hY))
        (fun Y hY Z hZ ↦ hcomm Y (h₁.symm.subset hY) Z (h₁.symm.subset hZ)))

/-- **The measure of a part of `𝐑_X` on a term** (Core, `def:r-operation`(iii), `eq:r-component`):
the resampling of the term's measure `𝐓[F]` on the box of `X` with the kernel `ν̄_X` (`true`) or
`ν_X` (`false`), with the density `χ_n(X^{∼-6})` or `1 - χ_n(X^{∼-6})`.  It depends on the term
through its measure only (`toMeasure_rComponentTerm_congr`). -/
theorem toMeasure_rComponentTerm (X : Finset (C.pi n ℓ.ord_le).Idx) {R : SignedPerm (Fin 4)}
    (b : Bool) :
    (ℓ.rComponentTerm P X 𝔫 R s b t).toMeasure =
      (GField.resample _ (ℓ.boxKernelAt P X 𝔫 R s b) t.toMeasure).withDensity
        fun V ↦ ENNReal.ofReal (ℓ.componentWeight X 𝔫.toHistoryTests b V) := by
  rw [rComponentTerm, ExpansionTerm.toMeasure_mulBlock _ _ (ℓ.componentWeight_nonneg X _ b),
    boxResampleTerm, ExpansionTerm.toMeasure_resample]

/-- **Terms with the same measure `𝐓[F]` have parts of `𝐑_X` with the same measure.** -/
theorem toMeasure_rComponentTerm_congr (X : Finset (C.pi n ℓ.ord_le).Idx)
    {R : SignedPerm (Fin 4)} (b : Bool) {t₁ : ExpansionTerm.{u} (GField G (C.cellNum n))}
    {t₂ : ExpansionTerm.{u'} (GField G (C.cellNum n))} (h : t₁.toMeasure = t₂.toMeasure) :
    (ℓ.rComponentTerm P X 𝔫 R s b t₁).toMeasure = (ℓ.rComponentTerm P X 𝔫 R s b t₂).toMeasure := by
  rw [toMeasure_rComponentTerm, toMeasure_rComponentTerm, h]

/-- **Terms with integrable integrands which integrate every bounded strongly measurable function
alike have parts of `𝐑_X` which do** (Core, `def:r-operation`(iii), `eq:r-component`, complex
form): the kernels of the box are finite and the weights bounded by one. -/
theorem _root_.CoreLean.WilsonLoop.ExpansionTerm.SameComplexIntegrals.rComponentTerm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {t₁ : ExpansionTerm.{u} (GField G (C.cellNum n))}
    {t₂ : ExpansionTerm.{u'} (GField G (C.cellNum n))} (h : t₁.SameComplexIntegrals E t₂)
    (hF₁ : Integrable t₁.integrand t₁.measure) (hF₂ : Integrable t₂.integrand t₂.measure)
    (X : Finset (C.pi n ℓ.ord_le).Idx) {R : SignedPerm (Fin 4)} (b : Bool) :
    (ℓ.rComponentTerm P X 𝔫 R s b t₁).SameComplexIntegrals E (ℓ.rComponentTerm P X 𝔫 R s b t₂) :=
  (h.resample _ _ hF₁ hF₂).mulBlock (ℓ.measurable_componentWeight X _ b)
    ⟨1, ℓ.abs_componentWeight_le_one X _ b⟩

variable (hX : ∀ X ∈ l₁, ℓ.IsSmallOld P.toOperationParams X)
include hX

/-- **The measure of a part of `Π_{X ∈ 𝒳} 𝐑_X` on a term does not depend on the order of the
components** (Core, the remark after `def:r-operation`: "the operations of different components
commute"), for a list of small and old components and every term.  The fields of
the part follow the order of the list (`rComponentsTerm`); its measure `𝐓[F]` does not. -/
theorem toMeasure_rComponentsTerm_perm (h : l₁.Perm l₂) :
    (ℓ.rComponentsTerm P 𝔫 r s l₁ 𝒳₁ t).toMeasure = (ℓ.rComponentsTerm P 𝔫 r s l₂ 𝒳₁ t).toMeasure :=
  rel_rComponentsTerm_of_perm t (R := fun t₁ t₂ ↦ t₁.toMeasure = t₂.toMeasure)
    (fun _ ↦ rfl) Eq.trans (fun _ ↦ True) trivial (fun _ _ _ _ _ ↦ trivial)
    (fun X _ b _ _ _ _ ↦ toMeasure_rComponentTerm_congr X b)
    (fun X hXl Y hYl hXY b b' u _ ↦ toMeasure_rComponentTerm_comm (hX X hXl) (hX Y hYl) hXY b b' u)
    h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The parts of `Π_{X ∈ 𝒳} 𝐑_X` on a term integrate every bounded strongly measurable function
alike for every order of the components** (Core, the remark after `def:r-operation`, for complex
measures), for a list of small and old components and a term with an integrable integrand. -/
theorem sameComplexIntegrals_rComponentsTerm_perm (hF : Integrable t.integrand t.measure)
    (h : l₁.Perm l₂) :
    (ℓ.rComponentsTerm P 𝔫 r s l₁ 𝒳₁ t).SameComplexIntegrals E
      (ℓ.rComponentsTerm P 𝔫 r s l₂ 𝒳₁ t) :=
  rel_rComponentsTerm_of_perm t (ExpansionTerm.SameComplexIntegrals.refl (E := E))
    ExpansionTerm.SameComplexIntegrals.trans
    (fun u ↦ Integrable u.integrand u.measure) hF
    (fun X _ b u hu ↦ integrable_integrand_rComponentTerm u X _ b hu)
    (fun X _ b _ _ h₁ h₂ h ↦ h.rComponentTerm h₁ h₂ X b)
    (fun X hXl Y hYl hXY b b' u _ _ hf _ ↦
      complexIntegral_rComponentTerm_comm (hX X hXl) (hX Y hYl) hXY b b' u hf)
    h

/-- **The integral against the complex measure of a part of `Π_{X ∈ 𝒳} 𝐑_X` on a term does not
depend on the order of the components** (Core, the remark after `def:r-operation`, for complex
measures), for a list of small and old components, a term with an integrable integrand and a
bounded strongly measurable function. -/
theorem complexIntegral_rComponentsTerm_perm (hF : Integrable t.integrand t.measure)
    (h : l₁.Perm l₂) {f : GField G (C.cellNum n) → E} (hf : StronglyMeasurable f)
    (hfc : ∃ c, ∀ W, ‖f W‖ ≤ c) :
    (ℓ.rComponentsTerm P 𝔫 r s l₁ 𝒳₁ t).complexIntegral f =
      (ℓ.rComponentsTerm P 𝔫 r s l₂ 𝒳₁ t).complexIntegral f :=
  sameComplexIntegrals_rComponentsTerm_perm t hX hF h f hf hfc

/-- **The complex measure of a part of `Π_{X ∈ 𝒳} 𝐑_X` on a term does not depend on the order of
the components** (Core, the remark after `def:r-operation`, for complex measures: "the operation
`eq:r-component` is defined for complex measures"), for a list of small and old components and a
term with an integrable integrand. -/
theorem complexMeasure_rComponentsTerm_perm (hF : Integrable t.integrand t.measure)
    (h : l₁.Perm l₂) :
    (ℓ.rComponentsTerm P 𝔫 r s l₁ 𝒳₁ t).complexMeasure =
      (ℓ.rComponentsTerm P 𝔫 r s l₂ 𝒳₁ t).complexMeasure :=
  (sameComplexIntegrals_rComponentsTerm_perm (E := ℂ) t hX hF h).complexMeasure_eq
    (integrable_integrand_rComponentsTerm t hF) (integrable_integrand_rComponentsTerm t hF)

end Order

/-! ### Finite sets of components -/

section Finset

variable {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {𝒳₁ : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {l l₁ l₂ : List (Finset (C.pi n ℓ.ord_le).Idx)} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (t : ExpansionTerm.{u} (GField G (C.cellNum n)))

/-! The three orders below are permutations of one another (`List.perm_of_nodup_nodup_toFinset_eq`,
`List.toFinset_toList`, `Finset.toList_insert`); the statements are the `_perm` lemmas at them. -/

/-- **Two duplicate-free lists of the same small and old components give parts of the product
with the same measure** (Core, the remark after `def:r-operation`). -/
theorem toMeasure_rComponentsTerm_of_toFinset_eq
    (hX : ∀ X ∈ l₁, ℓ.IsSmallOld P.toOperationParams X) (hl₁ : l₁.Nodup) (hl₂ : l₂.Nodup)
    (h : l₁.toFinset = l₂.toFinset) :
    (ℓ.rComponentsTerm P 𝔫 r s l₁ 𝒳₁ t).toMeasure = (ℓ.rComponentsTerm P 𝔫 r s l₂ 𝒳₁ t).toMeasure :=
  toMeasure_rComponentsTerm_perm t hX (List.perm_of_nodup_nodup_toFinset_eq hl₁ hl₂ h)

/-- **The measure of a part of `Π_{X ∈ 𝒳} 𝐑_X` for a duplicate-free order `l` of `𝒳` is that for
the order `𝒳.toList`** (Core, the remark after `def:r-operation`), the order of
`CoreTerm.rOperationTerm`. -/
theorem toMeasure_rComponentsTerm_eq_toList (h𝒳 : ∀ X ∈ 𝒳, ℓ.IsSmallOld P.toOperationParams X)
    (hl : l.Nodup) (h : l.toFinset = 𝒳) :
    (ℓ.rComponentsTerm P 𝔫 r s l 𝒳₁ t).toMeasure =
      (ℓ.rComponentsTerm P 𝔫 r s 𝒳.toList 𝒳₁ t).toMeasure :=
  h ▸ toMeasure_rComponentsTerm_perm t (fun X hX ↦ h𝒳 X (h ▸ List.mem_toFinset.2 hX))
    (List.toFinset_toList hl).symm

/-- **The measure of a part of the product over `insert X 𝒳`, for the order `toList`, is that of
the part of `𝐑_X` of the part over `𝒳`**, for `X ∉ 𝒳` (Core, `def:r-operation`(iv) and the remark
after it): `X` may be applied last. -/
theorem toMeasure_rComponentsTerm_toList_insert (hX : X ∉ 𝒳)
    (h𝒳 : ∀ Y ∈ insert X 𝒳, ℓ.IsSmallOld P.toOperationParams Y) :
    (ℓ.rComponentsTerm P 𝔫 r s (insert X 𝒳).toList 𝒳₁ t).toMeasure =
      (ℓ.rComponentTerm P X 𝔫 (r X) s (decide (X ∈ 𝒳₁))
        (ℓ.rComponentsTerm P 𝔫 r s 𝒳.toList 𝒳₁ t)).toMeasure :=
  toMeasure_rComponentsTerm_perm t (fun Y hY ↦ h𝒳 Y (mem_toList.1 hY)) (toList_insert hX)

variable (hF : Integrable t.integrand t.measure)
include hF

/-- **Two duplicate-free lists of the same small and old components give parts of the product
with the same complex measure** (Core, the remark after `def:r-operation`, for complex
measures). -/
theorem complexMeasure_rComponentsTerm_of_toFinset_eq
    (hX : ∀ X ∈ l₁, ℓ.IsSmallOld P.toOperationParams X) (hl₁ : l₁.Nodup) (hl₂ : l₂.Nodup)
    (h : l₁.toFinset = l₂.toFinset) :
    (ℓ.rComponentsTerm P 𝔫 r s l₁ 𝒳₁ t).complexMeasure =
      (ℓ.rComponentsTerm P 𝔫 r s l₂ 𝒳₁ t).complexMeasure :=
  complexMeasure_rComponentsTerm_perm t hX hF (List.perm_of_nodup_nodup_toFinset_eq hl₁ hl₂ h)

/-- **The complex measure of a part of `Π_{X ∈ 𝒳} 𝐑_X` for a duplicate-free order `l` of `𝒳` is
that for the order `𝒳.toList`** (Core, the remark after `def:r-operation`, for complex
measures). -/
theorem complexMeasure_rComponentsTerm_eq_toList
    (h𝒳 : ∀ X ∈ 𝒳, ℓ.IsSmallOld P.toOperationParams X) (hl : l.Nodup) (h : l.toFinset = 𝒳) :
    (ℓ.rComponentsTerm P 𝔫 r s l 𝒳₁ t).complexMeasure =
      (ℓ.rComponentsTerm P 𝔫 r s 𝒳.toList 𝒳₁ t).complexMeasure :=
  h ▸ complexMeasure_rComponentsTerm_perm t (fun X hX ↦ h𝒳 X (h ▸ List.mem_toFinset.2 hX)) hF
    (List.toFinset_toList hl).symm

/-- **The complex measure of a part of the product over `insert X 𝒳`, for the order `toList`, is
that of the part of `𝐑_X` of the part over `𝒳`**, for `X ∉ 𝒳` (Core, `def:r-operation`(iv) and
the remark after it, for complex measures). -/
theorem complexMeasure_rComponentsTerm_toList_insert (hX : X ∉ 𝒳)
    (h𝒳 : ∀ Y ∈ insert X 𝒳, ℓ.IsSmallOld P.toOperationParams Y) :
    (ℓ.rComponentsTerm P 𝔫 r s (insert X 𝒳).toList 𝒳₁ t).complexMeasure =
      (ℓ.rComponentTerm P X 𝔫 (r X) s (decide (X ∈ 𝒳₁))
        (ℓ.rComponentsTerm P 𝔫 r s 𝒳.toList 𝒳₁ t)).complexMeasure :=
  complexMeasure_rComponentsTerm_perm t (fun Y hY ↦ h𝒳 Y (mem_toList.1 hY)) hF (toList_insert hX)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : GField G (C.cellNum n) → E}
  (hf : StronglyMeasurable f) (hfc : ∃ c, ∀ W, ‖f W‖ ≤ c)
include hf hfc

/-- **Two duplicate-free lists of the same small and old components give parts of the product
with the same integrals against their complex measures** (Core, the remark after
`def:r-operation`, for complex measures). -/
theorem complexIntegral_rComponentsTerm_of_toFinset_eq
    (hX : ∀ X ∈ l₁, ℓ.IsSmallOld P.toOperationParams X) (hl₁ : l₁.Nodup) (hl₂ : l₂.Nodup)
    (h : l₁.toFinset = l₂.toFinset) :
    (ℓ.rComponentsTerm P 𝔫 r s l₁ 𝒳₁ t).complexIntegral f =
      (ℓ.rComponentsTerm P 𝔫 r s l₂ 𝒳₁ t).complexIntegral f :=
  complexIntegral_rComponentsTerm_perm t hX hF (List.perm_of_nodup_nodup_toFinset_eq hl₁ hl₂ h)
    hf hfc

/-- **The integral against the complex measure of a part of `Π_{X ∈ 𝒳} 𝐑_X` for a duplicate-free
order `l` of `𝒳` is that for the order `𝒳.toList`** (Core, the remark after `def:r-operation`, for
complex measures). -/
theorem complexIntegral_rComponentsTerm_eq_toList
    (h𝒳 : ∀ X ∈ 𝒳, ℓ.IsSmallOld P.toOperationParams X) (hl : l.Nodup) (h : l.toFinset = 𝒳) :
    (ℓ.rComponentsTerm P 𝔫 r s l 𝒳₁ t).complexIntegral f =
      (ℓ.rComponentsTerm P 𝔫 r s 𝒳.toList 𝒳₁ t).complexIntegral f :=
  h ▸ complexIntegral_rComponentsTerm_perm t (fun X hX ↦ h𝒳 X (h ▸ List.mem_toFinset.2 hX)) hF
    (List.toFinset_toList hl).symm hf hfc

/-- **The integral against the complex measure of a part of the product over `insert X 𝒳`, for the
order `toList`, is that against the part of `𝐑_X` of the part over `𝒳`**, for `X ∉ 𝒳` (Core,
`def:r-operation`(iv) and the remark after it, for complex measures). -/
theorem complexIntegral_rComponentsTerm_toList_insert (hX : X ∉ 𝒳)
    (h𝒳 : ∀ Y ∈ insert X 𝒳, ℓ.IsSmallOld P.toOperationParams Y) :
    (ℓ.rComponentsTerm P 𝔫 r s (insert X 𝒳).toList 𝒳₁ t).complexIntegral f =
      (ℓ.rComponentTerm P X 𝔫 (r X) s (decide (X ∈ 𝒳₁))
        (ℓ.rComponentsTerm P 𝔫 r s 𝒳.toList 𝒳₁ t)).complexIntegral f :=
  complexIntegral_rComponentsTerm_perm t (fun Y hY ↦ h𝒳 Y (mem_toList.1 hY)) hF (toList_insert hX)
    hf hfc

end Finset

/-! ### The bonds of the new label -/

section Bonds

variable (ρ : ℓ.RChoice) (hLR : 27 < C.L * C.R n)

/-- **The bonds with an end in the domain `Ω_n` of the new label** (Core, the new label after
`lem:r-integrals`): those with an end in the old `Ω_n` and those with an end in the union `𝒵` of
the treated components.  The new data is the old one on the bonds with no end in `𝒵` and the field
`V_n` on the others. -/
theorem rLabel_innerBonds :
    (ℓ.rLabel ρ hLR).innerBonds = ℓ.innerBonds ∪ C.bondsMeeting n ℓ.ord_le ρ.region := by
  rw [innerBonds, rLabel_Ω_of_le ρ hLR le_rfl, Scales.bondsMeeting_union]

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {ρ}

/-- **The bonds with an end in the box `Λ_X` of a treated small and old component have an end in
the union `𝒵` of the treated components** (Core, `lem:reduced-regions`(i): `Λ_X ⊂ X`).  It is
stated through `bondsMeeting (treatedBox P X)`, the bonds `treatedBoxBonds`, since `P` is an
`OperationParams`. -/
theorem IsSmallOld.treatedBoxBonds_subset_bondsMeeting_region (hX : ℓ.IsSmallOld P X)
    (hXρ : X ∈ ρ.treated) :
    C.bondsMeeting n ℓ.ord_le (ℓ.treatedBox P X) ⊆ C.bondsMeeting n ℓ.ord_le ρ.region :=
  Scales.bondsMeeting_mono (hX.treatedBox_subset_unionSites.trans (ρ.unionSites_subset_region hXρ))

/-- **The bonds with an end in the box `Λ_X` of a treated small and old component have an end in
the domain `Ω_n` of the new label** (Core, the new label after `lem:r-integrals`).  It is stated
through `bondsMeeting (treatedBox P X)`, the bonds `treatedBoxBonds`, since `P` is an
`OperationParams`. -/
theorem IsSmallOld.treatedBoxBonds_subset_rLabel_innerBonds (hX : ℓ.IsSmallOld P X)
    (hXρ : X ∈ ρ.treated) :
    C.bondsMeeting n ℓ.ord_le (ℓ.treatedBox P X) ⊆ (ℓ.rLabel ρ hLR).innerBonds := by
  rw [rLabel_innerBonds]
  exact (hX.treatedBoxBonds_subset_bondsMeeting_region hXρ).trans subset_union_right

end Bonds

end Label

end WilsonLoop

end CoreLean
