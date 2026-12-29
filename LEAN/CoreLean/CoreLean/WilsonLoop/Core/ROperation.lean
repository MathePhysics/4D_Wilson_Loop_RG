module

public import CoreLean.WilsonLoop.Core.RComponentComm

/-!
# The product `Π_{X ∈ 𝒳} 𝐑_X` of the operations of the components, and `lem:r-integrals`

The operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:r-operation`(iv))
applies to a term `τ_{t,𝒳}` the product `Π_{X ∈ 𝒳} 𝐑_X` of the operations
`𝐑_X τ = χ_n(X^{∼-6}) 𝐑̄'_X τ + (1 - χ_n(X^{∼-6})) 𝐑'_X τ` (`def:r-operation`(iii),
`eq:r-component`) of a set `𝒳` of small and old components; the operations of different components
commute (the remark after `def:r-operation`).  This file builds the product at the two levels on
which the single `𝐑_X` lives, and connects them.

* **On terms: a fold along a list.**  `𝐑_X` splits a term into two terms, the part `χ 𝐑̄'_X` of the
  first class and the part `(1 - χ) 𝐑'_X` of the second class (`Label.rComponentTerm`).  Applying
  the `𝐑_X` of the members of a list `l` in turn, with the first class exactly for the members of
  a set `𝒳₁`, gives the parts `Label.rComponentsTerm l 𝒳₁ t` of the product, one for each
  `𝒳₁ ⊆ l`.  The parts for two orders of the list are terms with different fields, so there is no
  order-free product of terms; every statement holds for every duplicate-free list.
* **On measures: the order-free product.**  `Label.rComponentsProd 𝒳` is `Π_{X ∈ 𝒳} 𝐑_X` as a
  `Finset.noncommProd` in `AddMonoid.End` of the measures, the commutation being
  `Label.commute_rComponentEnd`.
* **The bridge.**  The measures of the parts of a term sum to the product applied to its measure
  (`Label.sum_toMeasure_rComponentsTerm`), for every order of `𝒳`.

## Main definitions

* `Label.rComponentsTerm`: the parts of `Π_{X ∈ l} 𝐑_X` on a term.
* `Label.rComponentsProd`: `Π_{X ∈ 𝒳} 𝐑_X` on measures (`def:r-operation`(iv)).  The
  operation `𝐑ϱ = Σ_t Σ_𝒳 (Π_{X ∈ 𝒳} 𝐑_X) τ_{t,𝒳}` of `def:r-operation`(iv) on a density is
  `Density.rOperation` (`Core/ROperationDensity.lean`).

## Main statements

* `Label.sum_rComponentsTerm_of_forall_rComponentTerm`: the Core's "applying this to the components
  of `𝒳` in turn": a quantity which each `𝐑_X` keeps, on the terms satisfying a condition which the
  other `𝐑_Y` keep, is kept by the product.
* `Label.sum_complexIntegral_rComponentsTerm` (`eq:r-integrals`, complex form),
  `Label.isPositive_rComponentsTerm` (`lem:r-integrals`, the positivity, at a term), with their
  forms `_toList` for a finite set `𝒳`; `Label.sum_mass_rComponentsTerm`: the masses `∫ (Re F)⁺ dτ`
  of the parts sum to that of the term, the total mass of `𝐓[F]` for a positive term.
* `Label.rComponentsProd_insert`, `Label.rComponentsProd_toFinset`: the product over `insert X 𝒳`
  and over a duplicate-free list.
* `Label.sum_toMeasure_rComponentsTerm`, `Label.sum_toMeasure_rComponentsTerm_toList`: the measures
  of the parts of the product on a term sum to the product applied to its measure.
* `Label.integral_rComponentsProd_toMeasure` (`eq:r-integrals`, in the Core's form on measures):
  `∫ f d(Π_{X ∈ 𝒳} 𝐑_X 𝐓[F]) = ∫ f d𝐓[F]` for a positive term.

## Implementation notes

* The hypothesis `𝒩^r_X > 0` of `lem:r-integrals` ("wherever `Π_X` does not vanish") is asked of
  the base term only, on the carrier of its measure (`ExpansionTerm.AEOnSupport`): the factor
  `Π^Θ_X` of `τ_{t,𝒳}` sits in the integrand, which vanishes where `Π_X` does.  It passes to the
  parts of the other components, whose boxes miss the bonds within `X`
  (`ExpansionTerm.AEOnSupport.boxNormaliser_rComponentTerm`).  Each statement asks for the
  one-component hypotheses (`Label.sum_complexIntegral_rComponentTerm`) for every member, and that
  the list has no duplicates.
* The total mass of `𝐑ϱ` (the last claim of `lem:r-integrals`) needs `lem:r-decomposition` as
  well; it is `Density.toMeasure_rOperation_apply_univ` (`Core/ROperationDensity.lean`).

## References

* Core, `def:r-operation`(iii), (iv), `eq:r-component` and the remark after it,
  `lem:r-normalisation`, `lem:r-integrals`, `eq:r-integrals`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

universe u

variable {N : ℕ}

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) {G : GaugeGroup N} [CompactSpace G.carrier]
  (P : ROperationParams) (𝔫 : StageNumbers C G)
  (r : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)

/-! ### The test functions of `eq:r-integrals` -/

section Test

variable {E : Type*} [NormedAddCommGroup E]

omit [CompactSpace G.carrier] in
/-- **The test functions of `eq:r-integrals`** (Core, `lem:r-integrals`) for a set `𝒳` of sets of
cubes: the bounded strongly measurable functions `f` of the field `V_n` which do not read the field
on the bonds with an end in a box `Λ_X`, `X ∈ 𝒳` (`treatedBoxBonds`): `f` is unchanged when the
field on these bonds is replaced.  The Core's "bounded Borel function"; with values in a separable
space, such as `ℂ`, strongly measurable is Borel. -/
structure IsRIntegralsTest (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx))
    (f : GField G (C.cellNum n) → E) : Prop where
  /-- `f` is strongly measurable. -/
  stronglyMeasurable : StronglyMeasurable f
  /-- `f` is bounded. -/
  bounded : ∃ c, ∀ W, ‖f W‖ ≤ c
  /-- `f` does not read the field on the bonds with an end in a box `Λ_X`, `X ∈ 𝒳`. -/
  glue_eq : ∀ X ∈ 𝒳, ∀ v V, f (GField.glue (ℓ.treatedBoxBonds P X) v V) = f V

variable {ℓ P}

omit [CompactSpace G.carrier] in
/-- A test function for `𝒳` is one for every subset of `𝒳`. -/
theorem IsRIntegralsTest.mono {𝒳 𝒴 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    {f : GField G (C.cellNum n) → E} (hf : ℓ.IsRIntegralsTest P 𝒳 f) (h : 𝒴 ⊆ 𝒳) :
    ℓ.IsRIntegralsTest P 𝒴 f :=
  ⟨hf.stronglyMeasurable, hf.bounded, fun X hX ↦ hf.glue_eq X (h hX)⟩

omit [CompactSpace G.carrier] in
variable (ℓ P G) in
/-- A constant is a test function for every `𝒳`; the case `f = 1` gives the total mass. -/
theorem isRIntegralsTest_const (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (a : E) :
    ℓ.IsRIntegralsTest P 𝒳 fun _ : GField G (C.cellNum n) ↦ a :=
  ⟨stronglyMeasurable_const, ⟨‖a‖, fun _ ↦ le_rfl⟩, fun _ _ _ _ ↦ rfl⟩

end Test

/-! ### The parts of the product on a term -/

section Term

/-- **The parts of `Π_{X ∈ l} 𝐑_X` on a term** (Core, `def:r-operation`(iii), (iv)): the
operations `𝐑_X` of the members of the list `l` applied in turn, the last member first, each with
its part of the first class (`χ 𝐑̄'_X`) for `X ∈ 𝒳₁` and its part of the second class
(`(1 - χ) 𝐑'_X`) otherwise (`rComponentTerm`).  The sets `𝒳₁ ⊆ l` index the parts; the members of
`𝒳₁` outside `l` play no role (`rComponentsTerm_congr`). -/
def rComponentsTerm (l : List (Finset (C.pi n ℓ.ord_le).Idx))
    (𝒳₁ : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (t : ExpansionTerm.{u} (GField G (C.cellNum n))) :
    ExpansionTerm.{u} (GField G (C.cellNum n)) :=
  l.foldr (fun X u ↦ ℓ.rComponentTerm P X 𝔫 (r X) s (decide (X ∈ 𝒳₁)) u) t

variable {ℓ P 𝔫 r s} {l : List (Finset (C.pi n ℓ.ord_le).Idx)}
  {𝒳₁ : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (t : ExpansionTerm.{u} (GField G (C.cellNum n)))

@[simp]
theorem rComponentsTerm_nil : ℓ.rComponentsTerm P 𝔫 r s [] 𝒳₁ t = t :=
  rfl

@[simp]
theorem rComponentsTerm_cons (X : Finset (C.pi n ℓ.ord_le).Idx) :
    ℓ.rComponentsTerm P 𝔫 r s (X :: l) 𝒳₁ t =
      ℓ.rComponentTerm P X 𝔫 (r X) s (decide (X ∈ 𝒳₁)) (ℓ.rComponentsTerm P 𝔫 r s l 𝒳₁ t) :=
  rfl

/-- The parts of the product depend on `𝒳₁` only through its members in `l`. -/
theorem rComponentsTerm_congr {𝒳₂ : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    (h : ∀ X ∈ l, X ∈ 𝒳₁ ↔ X ∈ 𝒳₂) :
    ℓ.rComponentsTerm P 𝔫 r s l 𝒳₁ t = ℓ.rComponentsTerm P 𝔫 r s l 𝒳₂ t := by
  induction l with
  | nil => simp only [rComponentsTerm_nil]
  | cons X l ih =>
    rw [rComponentsTerm_cons, rComponentsTerm_cons, ih fun Y hY ↦ h Y (List.mem_cons_of_mem X hY),
      decide_eq_decide.2 (h X List.mem_cons_self)]

/-- **A property of terms which every `𝐑_X`, `X ∈ l`, keeps holds for the parts of the
product.** -/
theorem rComponentsTerm_induction (p : ExpansionTerm.{u} (GField G (C.cellNum n)) → Prop)
    (ht : p t) (hp : ∀ X ∈ l, ∀ b u, p u → p (ℓ.rComponentTerm P X 𝔫 (r X) s b u)) :
    p (ℓ.rComponentsTerm P 𝔫 r s l 𝒳₁ t) := by
  induction l with
  | nil => exact ht
  | cons X l ih =>
    exact hp X List.mem_cons_self _ _ (ih fun Y hY ↦ hp Y (List.mem_cons_of_mem X hY))

/-- **The product keeps the positivity of a term** (Core, `lem:r-integrals`, the positivity, from
`lem:r-normalisation`(i)). -/
theorem isPositive_rComponentsTerm {t : ExpansionTerm.{u} (GField G (C.cellNum n))}
    (ht : t.IsPositive) : (ℓ.rComponentsTerm P 𝔫 r s l 𝒳₁ t).IsPositive :=
  rComponentsTerm_induction t _ ht fun _ _ b _ hu ↦ isPositive_rComponentTerm hu b

/-- **`𝐑_X` keeps the integrability of the integrand of a term**: the kernels of the box are
finite, and the weights `χ_n(X^{∼-6})`, `1 - χ_n(X^{∼-6})` are bounded by one. -/
theorem integrable_integrand_rComponentTerm (X : Finset (C.pi n ℓ.ord_le).Idx)
    (R : SignedPerm (Fin 4)) (b : Bool) (hF : Integrable t.integrand t.measure) :
    Integrable (ℓ.rComponentTerm P X 𝔫 R s b t).integrand
      (ℓ.rComponentTerm P X 𝔫 R s b t).measure :=
  ExpansionTerm.integrable_integrand_mulBlock _ (ℓ.measurable_componentWeight X 𝔫.toHistoryTests b)
    (ExpansionTerm.integrable_integrand_resample t _ _ hF) (ℓ.abs_componentWeight_le_one X _ b)

/-- **The product keeps the integrability of the integrand of a term.** -/
theorem integrable_integrand_rComponentsTerm (hF : Integrable t.integrand t.measure) :
    Integrable (ℓ.rComponentsTerm P 𝔫 r s l 𝒳₁ t).integrand
      (ℓ.rComponentsTerm P 𝔫 r s l 𝒳₁ t).measure :=
  rComponentsTerm_induction t (fun u ↦ Integrable u.integrand u.measure) hF fun X _ b u hu ↦
    integrable_integrand_rComponentTerm u X _ b hu

/-- **A property of the block field which survives a change of the field on the box of `X` passes
from the carrier of a term to those of the parts of `𝐑_X`.** -/
theorem _root_.CoreLean.WilsonLoop.ExpansionTerm.AEOnSupport.rComponentTerm
    {p : GField G (C.cellNum n) → Prop} {t : ExpansionTerm.{u} (GField G (C.cellNum n))}
    (h : t.AEOnSupport p) {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hp : ∀ v V, p V → p (GField.glue (ℓ.treatedBoxBonds P X) v V)) (R : SignedPerm (Fin 4))
    (b : Bool) : (ℓ.rComponentTerm P X 𝔫 R s b t).AEOnSupport p :=
  (h.resample _ _ hp).mulBlock (ℓ.measurable_componentWeight X 𝔫.toHistoryTests b)

/-- **`𝒩^r_X > 0` on the carrier of a term passes to the parts of `𝐑_Y`** for a second small and
old component `Y` (Core, `lem:r-integrals`): the box of `Y` misses the bonds within `X`, which are
all that `𝒩^r_X` reads (`boxNormaliser_glue_of_disjoint`). -/
theorem _root_.CoreLean.WilsonLoop.ExpansionTerm.AEOnSupport.boxNormaliser_rComponentTerm
    {X Y : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hY : ℓ.IsSmallOld P.toOperationParams Y) (hXY : X ≠ Y)
    {t : ExpansionTerm.{u} (GField G (C.cellNum n))} {R : SignedPerm (Fin 4)}
    (h : t.AEOnSupport fun V ↦ ℓ.boxNormaliser P X 𝔫 R s V ≠ 0) (R' : SignedPerm (Fin 4))
    (b : Bool) :
    (ℓ.rComponentTerm P Y 𝔫 R' s b t).AEOnSupport fun V ↦ ℓ.boxNormaliser P X 𝔫 R s V ≠ 0 :=
  h.rComponentTerm (fun v V hV ↦ by
    rwa [boxNormaliser_glue_of_disjoint hX (hX.disjoint_treatedBoxBonds_bondsWithin hY hXY)]) R'
    b

/-- **The sum over the parts of the product along `X :: l`** is the sum over the parts along `l` of
the sums over the two parts of `𝐑_X`, for `X ∉ l`: the parts with `X` of the first class are those
of `insert X 𝒳₁`, `𝒳₁ ⊆ l`. -/
theorem sum_powerset_rComponentsTerm_cons {M : Type*} [AddCommMonoid M]
    (Φ : ExpansionTerm.{u} (GField G (C.cellNum n)) → M) {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : X ∉ l) :
    ∑ 𝒳₁ ∈ (X :: l).toFinset.powerset, Φ (ℓ.rComponentsTerm P 𝔫 r s (X :: l) 𝒳₁ t) =
      ∑ 𝒳₁ ∈ l.toFinset.powerset, ∑ b, Φ (ℓ.rComponentTerm P X 𝔫 (r X) s b
        (ℓ.rComponentsTerm P 𝔫 r s l 𝒳₁ t)) := by
  rw [List.toFinset_cons, sum_powerset_insert (by simpa using hX), add_comm, ← sum_add_distrib]
  refine sum_congr rfl fun 𝒳₁ h𝒳₁ ↦ ?_
  have hX₁ : X ∉ 𝒳₁ := fun h ↦ hX (List.mem_toFinset.1 (mem_powerset.1 h𝒳₁ h))
  rw [Fintype.sum_bool, rComponentsTerm_cons, rComponentsTerm_cons,
    rComponentsTerm_congr t (𝒳₂ := 𝒳₁) fun Y hY ↦ by
      rw [mem_insert, or_iff_right (ne_of_mem_of_not_mem hY hX)]]
  simp [hX₁]

/-- **The Core's "applying this to the components of `𝒳` in turn"** (the proof of
`lem:r-integrals`): if every `𝐑_X`, `X ∈ l`, keeps a quantity `Φ` on the terms with a property
`p X`, `t` has every `p X`, and every `𝐑_Y` keeps the `p X` of the other members, then the parts of
the product along the duplicate-free list `l` have the sum `Φ t`. -/
theorem sum_rComponentsTerm_of_forall_rComponentTerm {M : Type*} [AddCommMonoid M]
    (Φ : ExpansionTerm.{u} (GField G (C.cellNum n)) → M)
    (p : Finset (C.pi n ℓ.ord_le).Idx → ExpansionTerm.{u} (GField G (C.cellNum n)) → Prop)
    (hl : l.Nodup) (hΦ : ∀ X ∈ l, ∀ u, p X u → ∑ b, Φ (ℓ.rComponentTerm P X 𝔫 (r X) s b u) = Φ u)
    (ht : ∀ X ∈ l, p X t)
    (hp : ∀ X ∈ l, ∀ Y ∈ l, X ≠ Y → ∀ b u, p X u → p X (ℓ.rComponentTerm P Y 𝔫 (r Y) s b u)) :
    ∑ 𝒳₁ ∈ l.toFinset.powerset, Φ (ℓ.rComponentsTerm P 𝔫 r s l 𝒳₁ t) = Φ t := by
  induction l with
  | nil => simp
  | cons X l ih =>
    have hXl := (List.nodup_cons.1 hl).1
    have hmem {Y} (hY : Y ∈ l) : Y ∈ X :: l := List.mem_cons_of_mem X hY
    rw [sum_powerset_rComponentsTerm_cons t Φ hXl]
    refine (sum_congr rfl fun 𝒳₁ _ ↦ hΦ X List.mem_cons_self _ <|
      rComponentsTerm_induction t _ (ht X List.mem_cons_self) fun Y hY b u hu ↦
        hp X List.mem_cons_self Y (hmem hY) (fun h ↦ hXl (h ▸ hY)) b u hu).trans ?_
    exact ih (List.nodup_cons.1 hl).2 (fun Y hY ↦ hΦ Y (hmem hY)) (fun Y hY ↦ ht Y (hmem hY))
      fun Y hY Z hZ ↦ hp Y (hmem hY) Z (hmem hZ)

variable [NeZero N] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **`Π_{X ∈ 𝒳} 𝐑_X` keeps the integral, against the complex measure of a term, of a bounded
function which does not read the field on the bonds with an end in the boxes `Λ_X`, `X ∈ 𝒳`**
(Core, `lem:r-integrals`, `eq:r-integrals`, complex form, for every order `l` of `𝒳`), where
`𝒩^{r_X}_X > 0`, at the orientation `r_X` of each `X ∈ l`, on the carrier of the term.

For the term `τ_{t,𝒳}` the Core asks `𝒩^r_X > 0` "wherever `Π_X` does not vanish".
`Π^Θ_X = Π_X · Π_m 𝗀_{h+m}` is a factor of the integrand of `τ_{t,𝒳}`, which therefore vanishes
where `Π_X` does; so the Core's hypothesis gives `hN` for `τ_{t,𝒳}`
(`CoreTerm.BoxNormaliserNeZero.aeOnSupport_rDecompositionTerm`). -/
theorem sum_complexIntegral_rComponentsTerm (hl : l.Nodup)
    (hX : ∀ X ∈ l, ℓ.IsSmallOld P.toOperationParams X)
    (H : ∀ X ∈ l, ℓ.IsBoxWeightMeasurable P X 𝔫 (r X) s)
    (hN : ∀ X ∈ l, t.AEOnSupport fun V ↦ ℓ.boxNormaliser P X 𝔫 (r X) s V ≠ 0)
    (hF : Integrable t.integrand t.measure) {f : GField G (C.cellNum n) → E}
    (hf : ℓ.IsRIntegralsTest P l.toFinset f) :
    ∑ 𝒳₁ ∈ l.toFinset.powerset, (ℓ.rComponentsTerm P 𝔫 r s l 𝒳₁ t).complexIntegral f =
      t.complexIntegral f := by
  obtain ⟨c, hfc⟩ := hf.bounded
  refine sum_rComponentsTerm_of_forall_rComponentTerm t (·.complexIntegral f)
    (fun X u ↦ Integrable u.integrand u.measure ∧
      u.AEOnSupport fun V ↦ ℓ.boxNormaliser P X 𝔫 (r X) s V ≠ 0) hl
    (fun X hXl u hu ↦ sum_complexIntegral_rComponentTerm u (H X hXl) hu.2 hu.1
      hf.stronglyMeasurable hfc (hf.glue_eq X (List.mem_toFinset.2 hXl)))
    (fun X hXl ↦ ⟨hF, hN X hXl⟩) fun X hXl Y hYl hXY b u hu ↦
      ⟨integrable_integrand_rComponentTerm u Y _ b hu.1,
        hu.2.boxNormaliser_rComponentTerm (hX X hXl) (hX Y hYl) hXY _ b⟩

/-- **`Π_{X ∈ 𝒳} 𝐑_X` on a term, for the order `𝒳.toList`** (Core, `lem:r-integrals`,
`eq:r-integrals`, complex form): `sum_complexIntegral_rComponentsTerm` for a finite set `𝒳`. -/
theorem sum_complexIntegral_rComponentsTerm_toList (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx))
    (hX : ∀ X ∈ 𝒳, ℓ.IsSmallOld P.toOperationParams X)
    (H : ∀ X ∈ 𝒳, ℓ.IsBoxWeightMeasurable P X 𝔫 (r X) s)
    (hN : ∀ X ∈ 𝒳, t.AEOnSupport fun V ↦ ℓ.boxNormaliser P X 𝔫 (r X) s V ≠ 0)
    (hF : Integrable t.integrand t.measure) {f : GField G (C.cellNum n) → E}
    (hf : ℓ.IsRIntegralsTest P 𝒳 f) :
    ∑ 𝒳₁ ∈ 𝒳.powerset, (ℓ.rComponentsTerm P 𝔫 r s 𝒳.toList 𝒳₁ t).complexIntegral f =
      t.complexIntegral f := by
  simpa using sum_complexIntegral_rComponentsTerm t 𝒳.nodup_toList (by simpa using hX)
    (by simpa using H) (by simpa using hN) hF (by simpa using hf)

/-- **`Π_{X ∈ 𝒳} 𝐑_X` keeps the mass `∫ (Re F)⁺ dτ` of a term** (`ExpansionTerm.mass`, for every
order `l` of `𝒳`), where `𝒩^{r_X}_X > 0` for every `X ∈ l` on the carrier of the term.  For a
positive term this is its total mass (Core, `lem:r-integrals`, `f = 1`, at a term); for a complex
term the total mass of `𝐓[F]` is `complexIntegral 1`, the case `f = 1` of
`sum_complexIntegral_rComponentsTerm`. -/
theorem sum_mass_rComponentsTerm (hl : l.Nodup) (hX : ∀ X ∈ l, ℓ.IsSmallOld P.toOperationParams X)
    (H : ∀ X ∈ l, ℓ.IsBoxWeightMeasurable P X 𝔫 (r X) s)
    (hN : ∀ X ∈ l, t.AEOnSupport fun V ↦ ℓ.boxNormaliser P X 𝔫 (r X) s V ≠ 0) :
    ∑ 𝒳₁ ∈ l.toFinset.powerset, (ℓ.rComponentsTerm P 𝔫 r s l 𝒳₁ t).mass = t.mass :=
  sum_rComponentsTerm_of_forall_rComponentTerm t (·.mass)
    (fun X u ↦ u.AEOnSupport fun V ↦ ℓ.boxNormaliser P X 𝔫 (r X) s V ≠ 0) hl
    (fun X hXl u hu ↦ sum_mass_rComponentTerm u (H X hXl) hu.ae_weighted) hN
    fun X hXl Y hYl hXY b _ hu ↦ hu.boxNormaliser_rComponentTerm (hX X hXl) (hX Y hYl) hXY _ b

/-- **`Π_{X ∈ 𝒳} 𝐑_X` keeps the mass `∫ (Re F)⁺ dτ` of a term, for the order `𝒳.toList`**:
`sum_mass_rComponentsTerm` for a finite set `𝒳`. -/
theorem sum_mass_rComponentsTerm_toList (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx))
    (hX : ∀ X ∈ 𝒳, ℓ.IsSmallOld P.toOperationParams X)
    (H : ∀ X ∈ 𝒳, ℓ.IsBoxWeightMeasurable P X 𝔫 (r X) s)
    (hN : ∀ X ∈ 𝒳, t.AEOnSupport fun V ↦ ℓ.boxNormaliser P X 𝔫 (r X) s V ≠ 0) :
    ∑ 𝒳₁ ∈ 𝒳.powerset, (ℓ.rComponentsTerm P 𝔫 r s 𝒳.toList 𝒳₁ t).mass = t.mass := by
  simpa using sum_mass_rComponentsTerm t 𝒳.nodup_toList (by simpa using hX) (by simpa using H)
    (by simpa using hN)

end Term

/-! ### The product on measures -/

section Measure

variable (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx))
  (h𝒳 : ∀ X ∈ 𝒳, ℓ.IsSmallOld P.toOperationParams X)

/-- **The product `Π_{X ∈ 𝒳} 𝐑_X` on measures** (Core, `def:r-operation`(iv)), for a set `𝒳` of
small and old components: the product of the endomorphisms `𝐑_X` (`rComponentEnd`), which is
independent of the order since the `𝐑_X` commute (`commute_rComponentEnd`, the remark after
`def:r-operation`).  The operation `𝐑ϱ = Σ_t Σ_𝒳 (Π_{X ∈ 𝒳} 𝐑_X) τ_{t,𝒳}` of
`def:r-operation`(iv) on a density is `Density.rOperation`. -/
def rComponentsProd : AddMonoid.End (Measure (GField G (C.cellNum n))) :=
  𝒳.noncommProd (fun X ↦ ℓ.rComponentEnd P X 𝔫 (r X) s) fun X hX Y hY hXY ↦
    commute_rComponentEnd (h𝒳 X hX) (h𝒳 Y hY) hXY

variable {ℓ P 𝔫 r s}

/-- The product over no component is the identity. -/
@[simp]
theorem rComponentsProd_empty (h : ∀ X ∈ (∅ : Finset (Finset (C.pi n ℓ.ord_le).Idx)),
    ℓ.IsSmallOld P.toOperationParams X) : ℓ.rComponentsProd P 𝔫 r s ∅ h = 1 :=
  noncommProd_empty _ _

variable {𝒳} in
/-- **The product over `insert X 𝒳`** is `𝐑_X` after the product over `𝒳`, for `X ∉ 𝒳`. -/
theorem rComponentsProd_insert {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∉ 𝒳)
    (h : ∀ Y ∈ insert X 𝒳, ℓ.IsSmallOld P.toOperationParams Y) :
    ℓ.rComponentsProd P 𝔫 r s (insert X 𝒳) h =
      ℓ.rComponentEnd P X 𝔫 (r X) s *
        ℓ.rComponentsProd P 𝔫 r s 𝒳 fun Y hY ↦ h Y (mem_insert_of_mem hY) :=
  noncommProd_insert_of_notMem _ _ _ _ hX

variable {𝒳} in
/-- **The product over `insert X 𝒳` applied to a measure** is `𝐑_X` of the product over `𝒳`
applied to it, for `X ∉ 𝒳`. -/
theorem rComponentsProd_insert_apply {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∉ 𝒳)
    (h : ∀ Y ∈ insert X 𝒳, ℓ.IsSmallOld P.toOperationParams Y)
    (τ : Measure (GField G (C.cellNum n))) :
    ℓ.rComponentsProd P 𝔫 r s (insert X 𝒳) h τ = ℓ.rComponent P X 𝔫 (r X) s
      (ℓ.rComponentsProd P 𝔫 r s 𝒳 (fun Y hY ↦ h Y (mem_insert_of_mem hY)) τ) :=
  DFunLike.congr_fun (rComponentsProd_insert hX h) τ

/-- The product over one component is its operation. -/
@[simp]
theorem rComponentsProd_singleton (X : Finset (C.pi n ℓ.ord_le).Idx)
    (h : ∀ Y ∈ ({X} : Finset _), ℓ.IsSmallOld P.toOperationParams Y) :
    ℓ.rComponentsProd P 𝔫 r s {X} h = ℓ.rComponentEnd P X 𝔫 (r X) s :=
  noncommProd_singleton _ _

variable {l : List (Finset (C.pi n ℓ.ord_le).Idx)}

/-- **The product over the members of a duplicate-free list** is the product along the list
(`Finset.noncommProd_toFinset`). -/
theorem rComponentsProd_toFinset (hl : l.Nodup)
    (h : ∀ X ∈ l.toFinset, ℓ.IsSmallOld P.toOperationParams X) :
    ℓ.rComponentsProd P 𝔫 r s l.toFinset h = (l.map fun X ↦ ℓ.rComponentEnd P X 𝔫 (r X) s).prod :=
  noncommProd_toFinset _ _ _ hl

/-- **The product over the members of `X :: l`** is `𝐑_X` after the product over those of `l`, for
a duplicate-free list. -/
theorem rComponentsProd_toFinset_cons {X : Finset (C.pi n ℓ.ord_le).Idx} (hl : (X :: l).Nodup)
    (h : ∀ Y ∈ (X :: l).toFinset, ℓ.IsSmallOld P.toOperationParams Y) :
    ℓ.rComponentsProd P 𝔫 r s (X :: l).toFinset h = ℓ.rComponentEnd P X 𝔫 (r X) s *
      ℓ.rComponentsProd P 𝔫 r s l.toFinset (fun Y hY ↦ h Y (by simp [List.mem_toFinset.1 hY])) := by
  rw [rComponentsProd_toFinset hl, rComponentsProd_toFinset hl.of_cons, List.map_cons,
    List.prod_cons]

/-- **The product over the members of `X :: l` applied to a measure** is `𝐑_X` of the product over
those of `l` applied to it. -/
theorem rComponentsProd_toFinset_cons_apply {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hl : (X :: l).Nodup) (h : ∀ Y ∈ (X :: l).toFinset, ℓ.IsSmallOld P.toOperationParams Y)
    (τ : Measure (GField G (C.cellNum n))) :
    ℓ.rComponentsProd P 𝔫 r s (X :: l).toFinset h τ = ℓ.rComponent P X 𝔫 (r X) s
      (ℓ.rComponentsProd P 𝔫 r s l.toFinset
        (fun Y hY ↦ h Y (by simp [List.mem_toFinset.1 hY])) τ) :=
  DFunLike.congr_fun (rComponentsProd_toFinset_cons hl h) τ

/-- **The measures of the parts of `Π_{X ∈ l} 𝐑_X` on a term sum to the product applied to its
measure** (Core, `def:r-operation`(iv)), for every term and every duplicate-free list `l` of small
and old components: the bridge between the parts on terms and the order-free product on
measures.  The measure `𝐓[F]` (`ExpansionTerm.toMeasure`) is the image of `(Re F)⁺ τ`, the measure
of the term only for a positive term; for a complex term, `sum_complexIntegral_rComponentsTerm`. -/
theorem sum_toMeasure_rComponentsTerm (t : ExpansionTerm.{u} (GField G (C.cellNum n)))
    (hl : l.Nodup) (h : ∀ X ∈ l.toFinset, ℓ.IsSmallOld P.toOperationParams X) :
    ∑ 𝒳₁ ∈ l.toFinset.powerset, (ℓ.rComponentsTerm P 𝔫 r s l 𝒳₁ t).toMeasure =
      ℓ.rComponentsProd P 𝔫 r s l.toFinset h t.toMeasure := by
  induction l with
  | nil => simp
  | cons X l ih =>
    rw [sum_powerset_rComponentsTerm_cons t _ (List.nodup_cons.1 hl).1,
      rComponentsProd_toFinset_cons_apply hl, ← ih hl.of_cons, rComponent_sum]
    simp only [sum_toMeasure_rComponentTerm]

/-- **The measures of the parts of `Π_{X ∈ 𝒳} 𝐑_X` on a term, for the order `𝒳.toList`, sum to the
product applied to its measure** (Core, `def:r-operation`(iv)), for every term. -/
theorem sum_toMeasure_rComponentsTerm_toList (t : ExpansionTerm.{u} (GField G (C.cellNum n))) :
    ∑ 𝒳₁ ∈ 𝒳.powerset, (ℓ.rComponentsTerm P 𝔫 r s 𝒳.toList 𝒳₁ t).toMeasure =
      ℓ.rComponentsProd P 𝔫 r s 𝒳 h𝒳 t.toMeasure := by
  convert sum_toMeasure_rComponentsTerm t 𝒳.nodup_toList (by simpa using h𝒳) using 2 <;>
    simp

/-- **`Π_{X ∈ 𝒳} 𝐑_X` keeps the integral of a bounded function which does not read the field on
the bonds with an end in the boxes `Λ_X`, `X ∈ 𝒳`** (Core, `lem:r-integrals`, `eq:r-integrals`, in
its form on measures), for the measure `𝐓[F]` of a positive term, where `𝒩^{r_X}_X > 0` for every
`X ∈ 𝒳` on the carrier of the term: the complex form
`sum_complexIntegral_rComponentsTerm_toList` on the parts, which are positive, and the bridge
`sum_toMeasure_rComponentsTerm_toList`. -/
theorem integral_rComponentsProd_toMeasure [NeZero N] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {t : ExpansionTerm.{u} (GField G (C.cellNum n))} (ht : t.IsPositive)
    (H : ∀ X ∈ 𝒳, ℓ.IsBoxWeightMeasurable P X 𝔫 (r X) s)
    (hN : ∀ X ∈ 𝒳, t.AEOnSupport fun V ↦ ℓ.boxNormaliser P X 𝔫 (r X) s V ≠ 0)
    (hF : Integrable t.integrand t.measure) {f : GField G (C.cellNum n) → E}
    (hf : ℓ.IsRIntegralsTest P 𝒳 f) :
    ∫ V, f V ∂ℓ.rComponentsProd P 𝔫 r s 𝒳 h𝒳 t.toMeasure = ∫ V, f V ∂t.toMeasure := by
  obtain ⟨c, hfc⟩ := hf.bounded
  have hpos (𝒳₁ : Finset (Finset (C.pi n ℓ.ord_le).Idx)) :=
    isPositive_rComponentsTerm (ℓ := ℓ) (P := P) (𝔫 := 𝔫) (r := r) (s := s) (l := 𝒳.toList)
      (𝒳₁ := 𝒳₁) ht
  have hfin (𝒳₁ : Finset (Finset (C.pi n ℓ.ord_le).Idx)) :
      IsFiniteMeasure (ℓ.rComponentsTerm P 𝔫 r s 𝒳.toList 𝒳₁ t).toMeasure :=
    ExpansionTerm.isFiniteMeasure_toMeasure _
      ((hpos 𝒳₁).integrable_iff.1 (integrable_integrand_rComponentsTerm t hF))
  rw [← sum_toMeasure_rComponentsTerm_toList 𝒳 h𝒳 t,
    integral_finsetSum_measure fun 𝒳₁ _ ↦
      have := hfin 𝒳₁
      Integrable.of_bound hf.stronglyMeasurable.aestronglyMeasurable c (.of_forall hfc),
    ← ht.complexIntegral_eq_integral hf.stronglyMeasurable.aestronglyMeasurable,
    ← sum_complexIntegral_rComponentsTerm_toList t 𝒳 h𝒳 H hN hF hf]
  exact sum_congr rfl fun 𝒳₁ _ ↦
    ((hpos 𝒳₁).complexIntegral_eq_integral hf.stronglyMeasurable.aestronglyMeasurable).symm

end Measure

end Label

end WilsonLoop

end CoreLean
