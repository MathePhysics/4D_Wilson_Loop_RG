module

public import CoreLean.WilsonLoop.Core.BoxDenominator
public import CoreLean.WilsonLoop.Core.FreeDataExistence
public import CoreLean.WilsonLoop.Core.ROperationOrder

/-!
# The operation on a term: `lem:r-term`, `eq:r-term`

The operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:r-operation`(iv))
applies to a term `τ_{t,𝒳}` the product `Π_{X ∈ 𝒳} 𝐑_X` of the operations of its small and old
components, and splits it into parts, one for each set `𝒳₁ ⊆ 𝒳` of the components of the first
class (`Label.rComponentsTerm`, a fold along a list of the components).  `lem:r-term` writes such a
part as **one** resampling of all the boxes:
`∫ F_t(s) ∫ f(V^Λ, p^out(s)) Π_{X ∈ 𝒳₁} χ_n(X^{∼-6}) ν̄_X(dV^{Λ_X}; p^out(s))
  Π_{Y ∈ 𝒳 ∖ 𝒳₁} (1 - χ_n(Y^{∼-6})) ν_Y(dV^{Λ_Y}; p^out(s)) λ(ds)` (`eq:r-term`):
every law of a box is read at the old field `p^out(s)` (the laws read the field off their own box
only: `Label.boxKernelAt_congr`), not at the field which the earlier components have resampled,
and the test functions are read at the new field.

## Main definitions

* `Label.componentsWeight 𝒳 𝒳₁`: the weight `Π_{X ∈ 𝒳₁} χ_n(X^{∼-6}) Π_{Y ∈ 𝒳 ∖ 𝒳₁}
  (1 - χ_n(Y^{∼-6}))` of a part (`componentsWeight_eq`).
* `Label.boxResampleKernelProd 𝒳 𝒳₁`: the resampling of the boxes `Λ_X`, `X ∈ 𝒳`, with the law
  `ν̄^{r_X}_X` for `X ∈ 𝒳₁` and `ν^{r_X}_X` otherwise, as one kernel (`GField.resampleKernelProd`).

## Main statements

* `Label.boxResampleKernelProd_apply_eq_const`: the laws of the boxes are all read at the old
  field.
* `Label.toMeasure_rComponentsTerm` (`lem:r-term`, `eq:r-term`, on measures): the measure `𝐓[F]` of
  a part is the resampling of the term's measure with `boxResampleKernelProd`, with the density
  `componentsWeight` read at the new field; `_toList` for the order of `CoreTerm.rOperationTerm`.
* `Label.complexIntegral_rComponentsTerm` (`lem:r-term`, `eq:r-term`, complex form): a part
  integrates a bounded strongly measurable `f` against its complex measure as the term integrates
  `V ↦ ∫ componentsWeight(W) f(W) d(boxResampleKernelProd V)(W)`; `_toList`.
* `Label.IsSmallOld.boxMeasureGaugeAt_eq_withDensity_boxExpDensity` (and `_of_measurable`),
  `Label.IsSmallOld.boxMeasureAt_eq_withDensity_boxExpDensity` (`lem:r-term`, `eq:box-density`): the
  explicit exponential form of the densities of `ν̄^r_X` and of `ν^r_X`, where `𝒩^r_X ≠ 0`.
* `box_density` (`lem:r-term`, `eq:box-density`): the same in the regime of `prop:box-denominator`,
  with `𝒩^r_X > 0` and the bound of `I^r_X` (`Label.BoxDensityProperty`), at the numbers of the
  proposition; `exists_box_density`: there are such numbers, by `box_denominator`.

## Implementation notes

* The statements hold for every duplicate-free order `l` of the components, with the order-free
  right side over `l.toFinset`; the order `𝒳.toList` of `CoreTerm.rOperationTerm` is the case
  `_toList`.
* The Core's hypothesis "`𝒩^r_X > 0` wherever `Π_X` does not vanish" makes its laws `ν_X`, `ν̄_X`
  well defined.  The laws of the box are total here (`Label.boxKernelAt`), and `eq:r-term` holds for
  them with no hypothesis; the hypothesis enters where the laws are used as probability measures
  (`lem:r-integrals`, `Label.sum_complexIntegral_rComponentsTerm`).
* The second statement of `lem:r-term`, the explicit form `eq:box-density` of the densities of
  `ν̄^r_X` and `ν^r_Y` with respect to the Haar measures, holds where `𝒩^r_X ≠ 0`, the hypothesis of
  the lemma (`Label.IsSmallOld.boxMeasureGaugeAt_eq_withDensity_boxExpDensity`,
  `Label.IsSmallOld.boxMeasureAt_eq_withDensity_boxExpDensity`): the density of both is
  `Label.boxDensity` (`lem:box-slice`, `Core/BoxSlice.lean`), and the function `I^r_X` of the
  exponent is defined by `eq:box-denominator` (`Label.boxRemainder`, `Core/BoxDenominator.lean`).
  `𝒩^r_X > 0` and the bound of `I^r_X` are `prop:box-denominator` (`box_denominator`);
  `box_density` is the statement with them.

## References

* Core, `def:r-operation`(iii), (iv), `eq:r-component`, `lem:r-term`, `eq:r-term`,
  `eq:box-density`, `prop:box-denominator`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

universe u

variable {N : ℕ}

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The weight of a part -/

section Weight

variable (𝒳 𝒳₁ : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (H : HistoryTests C G)

/-- **The weight of a part of `Π_{X ∈ 𝒳} 𝐑_X`** (Core, `eq:r-term`): the product of the weights of
the parts of the `𝐑_X` (`componentWeight`), `χ_n(X^{∼-6})` for `X ∈ 𝒳₁` and `1 - χ_n(X^{∼-6})`
otherwise (`componentsWeight_eq`). -/
def componentsWeight (V : GField G (C.cellNum n)) : ℝ :=
  ∏ X ∈ 𝒳, ℓ.componentWeight X H (decide (X ∈ 𝒳₁)) V

/-- **The weight of a part in the Core's form** (`eq:r-term`):
`Π_{X ∈ 𝒳₁} χ_n(X^{∼-6}) Π_{Y ∈ 𝒳 ∖ 𝒳₁} (1 - χ_n(Y^{∼-6}))`. -/
theorem componentsWeight_eq (V : GField G (C.cellNum n)) :
    ℓ.componentsWeight 𝒳 𝒳₁ H V =
      (∏ X ∈ 𝒳 ∩ 𝒳₁, ℓ.componentTest X H V) * ∏ Y ∈ 𝒳 \ 𝒳₁, (1 - ℓ.componentTest Y H V) := by
  have h (X : Finset (C.pi n ℓ.ord_le).Idx) : ℓ.componentWeight X H (decide (X ∈ 𝒳₁)) V =
      if X ∈ 𝒳₁ then ℓ.componentTest X H V else 1 - ℓ.componentTest X H V := by
    by_cases hX : X ∈ 𝒳₁ <;> simp [hX]
  rw [componentsWeight, prod_congr rfl fun X _ ↦ h X, prod_ite, filter_mem_eq_inter,
    filter_notMem_eq_sdiff]

/-- The weight of the part over no component is one. -/
@[simp]
theorem componentsWeight_empty (V : GField G (C.cellNum n)) :
    ℓ.componentsWeight ∅ 𝒳₁ H V = 1 :=
  prod_empty

variable {𝒳} in
/-- The weight of a part over `insert X 𝒳` is that of `X` times that over `𝒳`, for `X ∉ 𝒳`. -/
theorem componentsWeight_insert {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∉ 𝒳)
    (V : GField G (C.cellNum n)) :
    ℓ.componentsWeight (insert X 𝒳) 𝒳₁ H V =
      ℓ.componentWeight X H (decide (X ∈ 𝒳₁)) V * ℓ.componentsWeight 𝒳 𝒳₁ H V :=
  prod_insert hX

/-- The weight of a part is nonnegative. -/
theorem componentsWeight_nonneg (V : GField G (C.cellNum n)) :
    0 ≤ ℓ.componentsWeight 𝒳 𝒳₁ H V :=
  prod_nonneg fun X _ ↦ ℓ.componentWeight_nonneg X H _ V

/-- The weight of a part is at most one. -/
theorem componentsWeight_le_one (V : GField G (C.cellNum n)) :
    ℓ.componentsWeight 𝒳 𝒳₁ H V ≤ 1 :=
  prod_le_one₀ (fun X _ ↦ ℓ.componentWeight_nonneg X H _ V) fun X _ ↦
    (le_abs_self _).trans (ℓ.abs_componentWeight_le_one X H _ V)

/-- The weight of a part has absolute value at most one. -/
theorem abs_componentsWeight_le_one (V : GField G (C.cellNum n)) :
    |ℓ.componentsWeight 𝒳 𝒳₁ H V| ≤ 1 := by
  rw [abs_of_nonneg (ℓ.componentsWeight_nonneg 𝒳 𝒳₁ H V)]
  exact ℓ.componentsWeight_le_one 𝒳 𝒳₁ H V

/-- The weight of a part is measurable. -/
@[fun_prop]
theorem measurable_componentsWeight : Measurable (ℓ.componentsWeight 𝒳 𝒳₁ H) :=
  Finset.measurable_prod _ fun X _ ↦ ℓ.measurable_componentWeight X H _

variable {ℓ 𝒳} in
/-- **The weight of a part does not see the field on bonds outside the components**: a field glued
on a set of bonds disjoint from the bonds within every `X ∈ 𝒳` has the same weight. -/
theorem componentsWeight_glue_of_disjoint {B : Finset (Fin 4 × Site (C.cellNum n))}
    (hB : ∀ X ∈ 𝒳, Disjoint B (C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)))
    (v : B → G.carrier) (V : GField G (C.cellNum n)) :
    ℓ.componentsWeight 𝒳 𝒳₁ H (GField.glue B v V) = ℓ.componentsWeight 𝒳 𝒳₁ H V :=
  prod_congr rfl fun X hX ↦ componentWeight_glue_of_disjoint X H (hB X hX) _ v V

variable {ℓ 𝒳} in
/-- **The weight of a part does not see the field on the box of a further small and old
component** `X ∉ 𝒳`: the box `Λ_X` lies in `X`, which is disjoint from the members of `𝒳`. -/
theorem componentsWeight_glue_treatedBoxBonds {P : OperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (h𝒳 : ∀ Y ∈ 𝒳, ℓ.IsSmallOld P Y)
    (hX𝒳 : X ∉ 𝒳)
    (v : C.bondsMeeting n ℓ.ord_le (ℓ.treatedBox P X) → G.carrier) (V : GField G (C.cellNum n)) :
    ℓ.componentsWeight 𝒳 𝒳₁ H (GField.glue _ v V) = ℓ.componentsWeight 𝒳 𝒳₁ H V :=
  componentsWeight_glue_of_disjoint _ _ (fun Y hY ↦
    (h𝒳 Y hY).disjoint_treatedBoxBonds_bondsWithin hX fun h ↦ hX𝒳 (h ▸ hY)) v V

end Weight

/-! ### The resampling of the boxes -/

section Kernel

variable (P : ROperationParams) (𝔫 : StageNumbers C G)
  (r : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
  (𝒳 𝒳₁ : Finset (Finset (C.pi n ℓ.ord_le).Idx))
  (h𝒳 : ∀ X ∈ 𝒳, ℓ.IsSmallOld P.toOperationParams X)

include h𝒳 in
/-- **The resamplings of the boxes of distinct small and old components are disjoint**: the boxes
have no bond in common, and the laws `ν̄_X`, `ν_X` of each box do not read the field on the
others. -/
theorem disjointResamplings_boxKernelAt :
    GField.DisjointResamplings 𝒳 (ℓ.treatedBoxBonds P ·)
      fun X ↦ ℓ.boxKernelAt P X 𝔫 (r X) s (decide (X ∈ 𝒳₁)) :=
  ⟨fun X hX Y hY hXY ↦ (h𝒳 X hX).disjoint_treatedBoxBonds (h𝒳 Y hY) hXY,
    fun X hX Y hY hXY ↦ boxKernelAt_glue_of_disjoint (h𝒳 X hX)
      ((h𝒳 X hX).disjoint_treatedBoxBonds_bondsWithin (h𝒳 Y hY) hXY) _⟩

/-- **The resampling of the boxes of a part of `Π_{X ∈ 𝒳} 𝐑_X`** (Core, `eq:r-term`): the field on
the bonds with an end in the box `Λ_X` of each `X ∈ 𝒳` is drawn from `ν̄_X` (`X ∈ 𝒳₁`, the first
class) or from `ν_X` (the second class), all laws being read at the old field
(`boxResampleKernelProd_apply_eq_const`; each law reads the field off its own box only,
`boxKernelAt_congr`). -/
def boxResampleKernelProd : Kernel (GField G (C.cellNum n)) (GField G (C.cellNum n)) :=
  GField.resampleKernelProd (ℓ.disjointResamplings_boxKernelAt P 𝔫 r s 𝒳 𝒳₁ h𝒳)

instance isFiniteKernel_boxResampleKernelProd :
    IsFiniteKernel (ℓ.boxResampleKernelProd P 𝔫 r s 𝒳 𝒳₁ h𝒳) :=
  GField.isFiniteKernel_resampleKernelProd _

include h𝒳 in
/-- **The laws of the boxes are read at the old field** (Core, `eq:r-term`: `ν̄_X(·; p^out(s))`,
`ν_Y(·; p^out(s))`, which read the field off their own box only, `boxKernelAt_congr`): at a field
`V`, the resampling of the boxes is that with the constant laws `ν̄_X(V)`, `ν_X(V)`. -/
theorem boxResampleKernelProd_apply_eq_const (V : GField G (C.cellNum n)) :
    ℓ.boxResampleKernelProd P 𝔫 r s 𝒳 𝒳₁ h𝒳 V =
      GField.resampleKernelProd ((ℓ.disjointResamplings_boxKernelAt P 𝔫 r s 𝒳 𝒳₁ h𝒳).const V) V :=
  GField.resampleKernelProd_apply_eq_const _ V

variable {𝒳} in
/-- The resampling of the boxes of no component is the identity kernel. -/
@[simp]
theorem boxResampleKernelProd_empty (h : ∀ X ∈ (∅ : Finset (Finset (C.pi n ℓ.ord_le).Idx)),
    ℓ.IsSmallOld P.toOperationParams X) :
    ℓ.boxResampleKernelProd P 𝔫 r s ∅ 𝒳₁ h = Kernel.id :=
  GField.resampleKernelProd_empty _

variable {𝒳} in
/-- **The resampling of the boxes of `insert X 𝒳`** is that of the box of `X` after those of `𝒳`,
for `X ∉ 𝒳`. -/
theorem boxResampleKernelProd_insert {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∉ 𝒳)
    (h : ∀ Y ∈ insert X 𝒳, ℓ.IsSmallOld P.toOperationParams Y) :
    ℓ.boxResampleKernelProd P 𝔫 r s (insert X 𝒳) 𝒳₁ h =
      GField.resampleKernel (ℓ.treatedBoxBonds P X)
          (ℓ.boxKernelAt P X 𝔫 (r X) s (decide (X ∈ 𝒳₁))) ∘ₖ
        ℓ.boxResampleKernelProd P 𝔫 r s 𝒳 𝒳₁ fun Y hY ↦ h Y (mem_insert_of_mem hY) :=
  GField.resampleKernelProd_insert hX _

end Kernel

/-! ### `eq:r-term` -/

section Term

variable {ℓ} {P : ROperationParams} {𝔫 : StageNumbers C G}
  {r : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {𝒳₁ : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {l : List (Finset (C.pi n ℓ.ord_le).Idx)}
  (hl : l.Nodup) (hX : ∀ X ∈ l, ℓ.IsSmallOld P.toOperationParams X)
  (t : ExpansionTerm.{u} (GField G (C.cellNum n)))
include hl hX

/-- **The measure of a part of `Π_{X ∈ 𝒳} 𝐑_X` on a term** (Core, `lem:r-term`, `eq:r-term`, on
measures), for a duplicate-free order `l` of a set of small and old components: the measure
`𝐓[F]` of the term with the boxes of the components resampled at once, with the laws of
`boxResampleKernelProd` read at the old field, and the density `componentsWeight` read at the new
field.  It is order-free. -/
theorem toMeasure_rComponentsTerm :
    (ℓ.rComponentsTerm P 𝔫 r s l 𝒳₁ t).toMeasure =
      (ℓ.boxResampleKernelProd P 𝔫 r s l.toFinset 𝒳₁ (fun X hX' ↦ hX X (List.mem_toFinset.1 hX'))
        ∘ₘ t.toMeasure).withDensity
        fun V ↦ ENNReal.ofReal (ℓ.componentsWeight l.toFinset 𝒳₁ 𝔫.toHistoryTests V) := by
  induction l with
  | nil => simp [Measure.id_comp]
  | cons X l ih =>
    have hXl := (List.nodup_cons.1 hl).1
    have hXl' : X ∉ l.toFinset := by simpa using hXl
    have hw := ℓ.measurable_componentsWeight l.toFinset 𝒳₁ 𝔫.toHistoryTests
    have hglue := componentsWeight_glue_treatedBoxBonds 𝒳₁ 𝔫.toHistoryTests
      (hX X List.mem_cons_self) (fun Y hY ↦ hX Y (List.mem_cons_of_mem X (List.mem_toFinset.1 hY)))
      hXl'
    rw [rComponentsTerm_cons, toMeasure_rComponentTerm,
      ih hl.of_cons fun Y hY ↦ hX Y (List.mem_cons_of_mem X hY),
      GField.resample_withDensity _ _ hw.ennreal_ofReal fun v V ↦ by rw [hglue],
      GField.resample_eq_comp, Measure.comp_assoc, ← withDensity_mul _ hw.ennreal_ofReal
        (ℓ.measurable_componentWeight X _ _).ennreal_ofReal]
    simp only [List.toFinset_cons]
    rw [boxResampleKernelProd_insert _ _ _ _ _ _ hXl']
    congr 1 with V
    rw [componentsWeight_insert _ _ _ hXl', Pi.mul_apply, mul_comm,
      ENNReal.ofReal_mul (ℓ.componentWeight_nonneg X _ _ V)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **A part of `Π_{X ∈ 𝒳} 𝐑_X` on a term integrates a bounded strongly measurable function `f`
against its complex measure** (Core, `lem:r-term`, `eq:r-term`), for a duplicate-free order `l` of
a set of small and old components and a term with an integrable integrand, **as the term integrates
`V ↦ ∫ w(W) f(W) dK(V)(W)`**, `K` the resampling of all the boxes with the laws read at the old
field `V` (`boxResampleKernelProd`, `boxResampleKernelProd_apply_eq_const`) and `w` the weight
`componentsWeight` of the part read at the new field `W`: the Core's
`∫ F_t(s) ∫ f(V^Λ, p^out(s)) Π_{X ∈ 𝒳₁} χ_n(X^{∼-6}) ν̄_X(dV^{Λ_X}; p^out(s))
Π_{Y ∈ 𝒳 ∖ 𝒳₁} (1 - χ_n(Y^{∼-6})) ν_Y(dV^{Λ_Y}; p^out(s)) λ(ds)`.  It is order-free. -/
theorem complexIntegral_rComponentsTerm (hF : Integrable t.integrand t.measure)
    {f : GField G (C.cellNum n) → E} (hf : StronglyMeasurable f) (hfc : ∃ c, ∀ W, ‖f W‖ ≤ c) :
    (ℓ.rComponentsTerm P 𝔫 r s l 𝒳₁ t).complexIntegral f =
      t.complexIntegral fun V ↦
        ∫ W, (ℓ.componentsWeight l.toFinset 𝒳₁ 𝔫.toHistoryTests W : ℂ) • f W
          ∂ℓ.boxResampleKernelProd P 𝔫 r s l.toFinset 𝒳₁
            (fun X hX' ↦ hX X (List.mem_toFinset.1 hX')) V := by
  -- a weight bounded by one keeps the bound of a function
  have hsmul {g : GField G (C.cellNum n) → E} {c : ℝ} (hgc : ∀ W, ‖g W‖ ≤ c)
      {w : GField G (C.cellNum n) → ℝ} (hw : ∀ W, |w W| ≤ 1) (W) : ‖(w W : ℂ) • g W‖ ≤ c := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw W)).trans (hgc W)
  induction l generalizing f with
  | nil =>
    simp only [rComponentsTerm_nil, List.toFinset_nil, boxResampleKernelProd_empty,
      componentsWeight_empty, Kernel.id_apply, Complex.ofReal_one, one_smul]
    by_cases hE : CompleteSpace E
    · congr 1 with V
      exact (integral_dirac' f V hf).symm
    · simp [ExpansionTerm.complexIntegral, integral_of_not_completeSpace hE]
  | cons X l ih =>
    obtain ⟨c, hfc⟩ := hfc
    have hXl := (List.nodup_cons.1 hl).1
    have hXl' : X ∉ l.toFinset := by simpa using hXl
    have hw := ℓ.measurable_componentWeight X 𝔫.toHistoryTests (decide (X ∈ 𝒳₁))
    have hg : StronglyMeasurable fun W ↦
        (ℓ.componentWeight X 𝔫.toHistoryTests (decide (X ∈ 𝒳₁)) W : ℂ) • f W :=
      (Complex.measurable_ofReal.comp hw).stronglyMeasurable.smul hf
    have hgc := hsmul hfc (ℓ.abs_componentWeight_le_one X 𝔫.toHistoryTests (decide (X ∈ 𝒳₁)))
    rw [rComponentsTerm_cons, rComponentTerm, ExpansionTerm.complexIntegral_mulBlock,
      boxResampleTerm, ExpansionTerm.complexIntegral_resample _ _ _
        (integrable_integrand_rComponentsTerm t hF) hg hgc,
      ih hl.of_cons (fun Y hY ↦ hX Y (List.mem_cons_of_mem X hY))
        (GField.stronglyMeasurable_integral_glue _ hg) ⟨_, GField.norm_integral_glue_le _ hgc⟩]
    congr 1 with V
    simp only [List.toFinset_cons]
    have hW : StronglyMeasurable fun W ↦
        (ℓ.componentsWeight (insert X l.toFinset) 𝒳₁ 𝔫.toHistoryTests W : ℂ) • f W :=
      ((Complex.measurable_ofReal.comp (ℓ.measurable_componentsWeight _ _ _)).stronglyMeasurable
        |>.smul hf)
    rw [boxResampleKernelProd_insert _ _ _ _ _ _ hXl',
      GField.integral_comp_resampleKernel _ _ _ hW (.of_bound hW.aestronglyMeasurable c
        (.of_forall (hsmul hfc (ℓ.abs_componentsWeight_le_one _ _ _))))]
    refine integral_congr_ae (.of_forall fun W ↦ ?_)
    dsimp only
    rw [← integral_smul]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    dsimp only
    rw [componentsWeight_insert _ _ _ hXl', componentsWeight_glue_treatedBoxBonds 𝒳₁ _
      (hX X List.mem_cons_self) (fun Y hY ↦ hX Y (List.mem_cons_of_mem X (List.mem_toFinset.1 hY)))
      hXl', Complex.ofReal_mul, mul_smul, smul_comm]

end Term

/-! ### `eq:r-term` for a finite set of components -/

section Finset

variable {ℓ} {P : ROperationParams} {𝔫 : StageNumbers C G}
  {r : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {𝒳₁ : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx))
  (h𝒳 : ∀ X ∈ 𝒳, ℓ.IsSmallOld P.toOperationParams X)
  (t : ExpansionTerm.{u} (GField G (C.cellNum n)))

/-- **The measure of a part of `Π_{X ∈ 𝒳} 𝐑_X` on a term, for the order `𝒳.toList`** (Core,
`lem:r-term`, `eq:r-term`, on measures), the order of `CoreTerm.rOperationTerm`. -/
theorem toMeasure_rComponentsTerm_toList :
    (ℓ.rComponentsTerm P 𝔫 r s 𝒳.toList 𝒳₁ t).toMeasure =
      (ℓ.boxResampleKernelProd P 𝔫 r s 𝒳 𝒳₁ h𝒳 ∘ₘ t.toMeasure).withDensity
        fun V ↦ ENNReal.ofReal (ℓ.componentsWeight 𝒳 𝒳₁ 𝔫.toHistoryTests V) := by
  simpa using toMeasure_rComponentsTerm 𝒳.nodup_toList (fun X hX ↦ h𝒳 X (mem_toList.1 hX)) t

/-- **`Π_{X ∈ 𝒳} 𝐑_X` on the measure of a term is the sum of the measures `eq:r-term`** (Core,
`def:r-operation`(iv), `lem:r-term`): one for each set `𝒳₁ ⊆ 𝒳` of the components of the first
class, the boxes being resampled at once with the laws read at the old field. -/
theorem rComponentsProd_toMeasure :
    ℓ.rComponentsProd P 𝔫 r s 𝒳 h𝒳 t.toMeasure = ∑ 𝒳₁ ∈ 𝒳.powerset,
      (ℓ.boxResampleKernelProd P 𝔫 r s 𝒳 𝒳₁ h𝒳 ∘ₘ t.toMeasure).withDensity
        fun V ↦ ENNReal.ofReal (ℓ.componentsWeight 𝒳 𝒳₁ 𝔫.toHistoryTests V) := by
  rw [← sum_toMeasure_rComponentsTerm_toList]
  exact sum_congr rfl fun 𝒳₁ _ ↦ toMeasure_rComponentsTerm_toList 𝒳 h𝒳 t

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **A part of `Π_{X ∈ 𝒳} 𝐑_X` on a term, for the order `𝒳.toList`, integrates a bounded strongly
measurable function against its complex measure as in `eq:r-term`** (Core, `lem:r-term`), the
order of `CoreTerm.rOperationTerm`. -/
theorem complexIntegral_rComponentsTerm_toList (hF : Integrable t.integrand t.measure)
    {f : GField G (C.cellNum n) → E} (hf : StronglyMeasurable f) (hfc : ∃ c, ∀ W, ‖f W‖ ≤ c) :
    (ℓ.rComponentsTerm P 𝔫 r s 𝒳.toList 𝒳₁ t).complexIntegral f =
      t.complexIntegral fun V ↦
        ∫ W, (ℓ.componentsWeight 𝒳 𝒳₁ 𝔫.toHistoryTests W : ℂ) • f W
          ∂ℓ.boxResampleKernelProd P 𝔫 r s 𝒳 𝒳₁ h𝒳 V := by
  simpa using complexIntegral_rComponentsTerm 𝒳.nodup_toList
    (fun X hX ↦ h𝒳 X (mem_toList.1 hX)) t hF hf hfc

end Finset

/-! ### The density of the laws of the boxes (`eq:box-density`) -/

section Density

variable {ℓ} [NeZero N] {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {𝔫 : StageNumbers C G} {R : SignedPerm (Fin 4)} {s : ℝ} {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}

/-- **The second statement of `lem:r-term` for `ν̄^r_X`** (Core, `eq:box-density`): where
`𝒩^r_X ≠ 0`, `ν̄^r_X` has the density
`k^r_X exp(-A(ζ_X, U_{n,X}(V_n))/g_n² + A(ζ_X, U^r_0)/g_n²
  + #(Λ_X ∖ G_r) (½ dim 𝔤 log g_n⁻² - log σ₀) + I^r_X)` (`boxExpDensity`)
with respect to the Haar measure of the field on the bonds with an end in `Λ_X`, for a small and
old `X`, in the setting of `thm:minimiser`, if the weight is at `V` a Borel function of the field on
these bonds.  `I^r_X` is the function `boxRemainder` which `eq:box-denominator` determines; its
bound is `prop:box-denominator` (`box_denominator`, `box_density`).

Where `𝒩^r_X ≠ 0`, the background `V^r_Λ` exists
(`Label.hasBoxBackground_of_boxNormaliser_ne_zero`). -/
theorem IsSmallOld.boxMeasureGaugeAt_eq_withDensity_boxExpDensity_of_measurable
    (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hS : 𝔫.toHistoryTests.MinimiserSetting K hr hG eMc) {V : GField G (C.cellNum n)}
    (hw : Measurable fun v : ℓ.treatedBoxBonds P X → G.carrier ↦
      ℓ.boxWeight P X 𝔫 R s (GField.glue _ v V))
    (hN : ℓ.boxNormaliser P X 𝔫 R s V ≠ 0) :
    ℓ.boxMeasureGaugeAt P X 𝔫 R s V =
      (Measure.pi fun _ : ℓ.treatedBoxBonds P X ↦ haar G).withDensity
        fun v ↦ ENNReal.ofReal (ℓ.boxExpDensity P X 𝔫 R s hG V (GField.glue _ v V)) := by
  simp_rw [hX.boxMeasureGaugeAt_eq_withDensity_of_measurable hw,
    boxDensity_glue_eq_boxExpDensity hS hN]

/-- `IsSmallOld.boxMeasureGaugeAt_eq_withDensity_boxExpDensity_of_measurable` under
`IsBoxWeightMeasurable`. -/
theorem IsSmallOld.boxMeasureGaugeAt_eq_withDensity_boxExpDensity
    (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hS : 𝔫.toHistoryTests.MinimiserSetting K hr hG eMc) (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s)
    {V : GField G (C.cellNum n)} (hN : ℓ.boxNormaliser P X 𝔫 R s V ≠ 0) :
    ℓ.boxMeasureGaugeAt P X 𝔫 R s V =
      (Measure.pi fun _ : ℓ.treatedBoxBonds P X ↦ haar G).withDensity
        fun v ↦ ENNReal.ofReal (ℓ.boxExpDensity P X 𝔫 R s hG V (GField.glue _ v V)) :=
  hX.boxMeasureGaugeAt_eq_withDensity_boxExpDensity_of_measurable hS
    (measurable_boxWeight_glue_left H V) hN

/-- **The second statement of `lem:r-term` for `ν^r_X`** (Core, `eq:box-density`): where
`𝒩^r_X ≠ 0`, `ν^r_X` has on its slice, the fields equal to `1` on `G_r`, the density
`boxExpDensity` of `ν̄^r_X` (`IsSmallOld.boxMeasureGaugeAt_eq_withDensity_boxExpDensity`).  No
measurability of the weight is needed on the slice. -/
theorem IsSmallOld.boxMeasureAt_eq_withDensity_boxExpDensity
    (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hS : 𝔫.toHistoryTests.MinimiserSetting K hr hG eMc) {V : GField G (C.cellNum n)}
    (hN : ℓ.boxNormaliser P X 𝔫 R s V ≠ 0) :
    ℓ.boxMeasureAt P X 𝔫 R s V = (ℓ.boxHaar P X G R).withDensity
      fun v ↦ ENNReal.ofReal (ℓ.boxExpDensity P X 𝔫 R s hG V (GField.glue _ v V)) := by
  simp_rw [boxMeasureAt_eq_withDensity (hX.boxGaugeForest R) V,
    boxDensity_glue_eq_boxExpDensity hS hN]

variable (ℓ P X 𝔫 R s) in
/-- **The two statements of `lem:r-term` on the laws of the box, with their hypothesis** (Core,
`lem:r-term`, `eq:box-density`, `prop:box-denominator`) at a field `V_n` and an isometry `r`, with
the bound `c` of `I^r_X`: `𝒩^r_X > 0` and `|I^r_X| ≤ c` (`BoxDenominatorProperty`), and `ν̄^r_X` has
the density `eq:box-density` (`boxExpDensity`) with respect to the Haar measure of the field on the
bonds with an end in `Λ_X`, `ν^r_X` with respect to the Haar measure of its slice. -/
structure BoxDensityProperty (hG : G.LieInput) (V : GField G (C.cellNum n)) (c : ℝ) : Prop extends
    ℓ.BoxDenominatorProperty P X 𝔫 R s hG V c where
  /-- `ν̄^r_X` has the density `eq:box-density` with respect to the Haar measure of the field on the
  bonds with an end in `Λ_X`. -/
  boxMeasureGaugeAt_eq : ℓ.boxMeasureGaugeAt P X 𝔫 R s V =
    (Measure.pi fun _ : ℓ.treatedBoxBonds P X ↦ haar G).withDensity
      fun v ↦ ENNReal.ofReal (ℓ.boxExpDensity P X 𝔫 R s hG V (GField.glue _ v V))
  /-- `ν^r_X` has the density `eq:box-density` with respect to the Haar measure of its slice. -/
  boxMeasureAt_eq : ℓ.boxMeasureAt P X 𝔫 R s V = (ℓ.boxHaar P X G R).withDensity
    fun v ↦ ENNReal.ofReal (ℓ.boxExpDensity P X 𝔫 R s hG V (GField.glue _ v V))

/-- **`eq:box-density` from the conclusion of `prop:box-denominator`** (Core, `lem:r-term`), for a
small and old `X`, in the setting of `thm:minimiser`. -/
theorem BoxDenominatorProperty.boxDensityProperty {V : GField G (C.cellNum n)} {c : ℝ}
    (h : ℓ.BoxDenominatorProperty P X 𝔫 R s hG V c) (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hS : 𝔫.toHistoryTests.MinimiserSetting K hr hG eMc)
    (hw : Measurable fun v : ℓ.treatedBoxBonds P X → G.carrier ↦
      ℓ.boxWeight P X 𝔫 R s (GField.glue _ v V)) :
    ℓ.BoxDensityProperty P X 𝔫 R s hG V c where
  toBoxDenominatorProperty := h
  boxMeasureGaugeAt_eq := hX.boxMeasureGaugeAt_eq_withDensity_boxExpDensity_of_measurable hS hw
    h.boxNormaliser_ne_zero
  boxMeasureAt_eq := hX.boxMeasureAt_eq_withDensity_boxExpDensity hS h.boxNormaliser_ne_zero

end Density

end Label

section Regime

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] [ConnectedSpace G.carrier] {r : ℝ}

omit [ConnectedSpace G.carrier] in
/-- **The second statement of `lem:r-term` in the regime of `prop:box-denominator`** (Core,
`eq:box-density`), at numbers of the proposition (`hd`) and a number `c₉` at which the critical
small fields form a closed set (`hcrit`, for the measurability of the weight): for every admissible
system with small couplings, every small and old `X`, every field `V_n` of the proposition and every
isometry `r` (`MinimiserConstants.HoldsInDenominatorRegime`), `𝒩^r_X > 0`, `ν̄^r_X` and `ν^r_X` have
the density `eq:box-density`, and `|I^r_X| ≤ Cd M⁵` (`Label.BoxDensityProperty`).  There are such
numbers by `exists_box_density`. -/
theorem box_density {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ}
    {K : MinimiserConstants G r L} {eMc : ℕ} {c₉ Cd : ℝ} {Mmin : ℕ} {ρmin : ℕ → ℝ} (hc₉ : 0 ≤ c₉)
    (hcrit : K.IsCriticalClosedConstants hr hG eMc c₉)
    (hd : K.IsBoxDenominatorConstants hr hG eMc c₉ Cd Mmin ρmin) :
    K.HoldsInDenominatorRegime hr hG eMc Mmin ρmin fun S 𝔫 _ ℓ P X V R ↦
      ℓ.BoxDensityProperty P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) hG V (Cd * (S.M : ℝ) ^ 5) :=
  hd.property.mono fun _ _ _ _ _ _ _ _ _ V hV R h ↦
    h.boxDensityProperty hV.isSmallOld hV.minimiserSetting <|
      Label.measurable_boxWeight_glue_left (hV.isSmallOld.isBoxWeightMeasurable
        hV.minimiserSetting hcrit (mul_nonneg hc₉ (by positivity)) le_rfl R) V

/-- **`lem:r-term`, `eq:box-density`, at given numbers `c₉`, `B₈` of `prop:free-data`** (Core): for
the numbers `K` of `thm:minimiser` beyond some thresholds (`MinimiserConstants.orbitRegime`), every
large block size `M_c`, and all numbers `c₉`, `B₈` of `prop:free-data` at which the critical small
fields form a closed set, there are numbers `Cd`, `Mmin`, `ρmin` of `prop:box-denominator`
(`box_denominator`), and in the regime of that proposition the laws of the box have the density
`eq:box-density`, with `𝒩^r_X > 0` and `|I^r_X| ≤ Cd M⁵` (`box_density`).  The numbers `c₉`, `B₈`
are given and not asserted to exist, so that the statement applies to numbers of a run which are
already chosen. -/
theorem exists_box_density_of_isFreeDataConstants (hr : G.IsLogRadius r) (hG : G.LieInput)
    {L : ℕ} (hL : 28 ≤ L) :
    ∀ᶠ K in MinimiserConstants.orbitRegime L hr hG, ∀ᶠ eMc in Filter.atTop, ∀ c₉ B₈ : ℝ,
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → K.IsCriticalClosedConstants hr hG eMc c₉ →
        ∃ (Cd : ℝ) (Mmin : ℕ) (ρmin : ℕ → ℝ),
          K.HoldsInDenominatorRegime hr hG eMc Mmin ρmin fun S 𝔫 _ ℓ P X V R ↦
            ℓ.BoxDensityProperty P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) hG V (Cd * (S.M : ℝ) ^ 5) :=
  (box_denominator hr hG hL).mono fun _ h ↦ h.mono fun _ h _ _ hc hcrit ↦
    let ⟨Cd, Mmin, ρmin, hd⟩ := h _ _ hc
    ⟨Cd, Mmin, ρmin, box_density hc.pos.le hcrit hd⟩

/-- **`lem:r-term`, `eq:box-density`, with the numbers of `prop:free-data` and
`prop:box-denominator`** (Core): for the numbers `K` of `thm:minimiser` beyond some thresholds
(`MinimiserConstants.orbitRegime`) and every large block size `M_c`, there are numbers `c₉`, `B₈` of
`prop:free-data` at which the critical small fields form a closed set
(`exists_isFreeDataConstants_isCriticalClosedConstants`) and numbers `Cd`, `Mmin`, `ρmin` of
`prop:box-denominator` for them (`box_denominator`), and in the regime of that proposition the
laws of the box have the density `eq:box-density`, with `𝒩^r_X > 0` and `|I^r_X| ≤ Cd M⁵`
(`exists_box_density_of_isFreeDataConstants`). -/
theorem exists_box_density (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 28 ≤ L) :
    ∀ᶠ K in MinimiserConstants.orbitRegime L hr hG, ∀ᶠ eMc in Filter.atTop,
      ∃ (c₉ B₈ Cd : ℝ) (Mmin : ℕ) (ρmin : ℕ → ℝ), K.IsFreeDataConstants hr hG eMc c₉ B₈ ∧
        K.IsCriticalClosedConstants hr hG eMc c₉ ∧
        K.HoldsInDenominatorRegime hr hG eMc Mmin ρmin fun S 𝔫 _ ℓ P X V R ↦
          ℓ.BoxDensityProperty P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) hG V (Cd * (S.M : ℝ) ^ 5) := by
  filter_upwards [exists_isFreeDataConstants_isCriticalClosedConstants hr hG hL,
    exists_box_density_of_isFreeDataConstants hr hG hL] with K h₁ h₂
  filter_upwards [h₁, h₂] with eMc ⟨c₉, B₈, hc, hcrit⟩ h₂
  obtain ⟨Cd, Mmin, ρmin, hd⟩ := h₂ c₉ B₈ hc hcrit
  exact ⟨c₉, B₈, Cd, Mmin, ρmin, hc, hcrit, hd⟩

end Regime

end WilsonLoop

end CoreLean
