module

public import CoreLean.WilsonLoop.ForMathlib.Basic.Rel
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section

/-!
# Minimisation over the fibres of a relation: marginal infimum and minimisers

Let `R : SetRel X Y` be a relation, viewed as a set-valued map `x ↦ Prod.mk x ⁻¹' R` (its
*fibres*), let `A : Y → γ` be a cost (an *action*) and `φ : Y → β` an observable. This file
studies, without any choice of a minimiser,

* the *marginal infimum* `R.fiberInf A x = ⨅ y ∈ Prod.mk x ⁻¹' R, A y`, equal to `⊤` on an empty
  fibre;
* the *argmin correspondence* `R.fiberArgmin A x = {y | (x, y) ∈ R ∧ A y = R.fiberInf A x}`;
* the largest value of `φ` over the minimisers, `R.fiberArgminSup A φ x`, and its variant
  `R.fiberArgminSupOrTop A φ x`, equal to `⊤` (not `⊥`) on an empty fibre;
* the largest value of `φ` over the strict sublevel set `{A < c}` of the fibre,
  `R.fiberSublevelSup A φ c x`, and for a real action over the `δ`-near-minimisers,
  `R.fiberNearMinSup A φ δ x`.

## Main results

When `Y` is compact, `R` is closed and `A` is lower semicontinuous:

* `SetRel.isClosed_preimage`, `SetRel.isClosed_dom`: the preimage of a closed set under `R`, and
  the domain of `R`, are closed (`Prod.fst` is a closed map);
* `SetRel.lowerSemicontinuous_fiberInf`: the marginal infimum is lower semicontinuous (the lower
  half of Berge's maximum theorem);
* `SetRel.isCompact_fiberArgmin`, `SetRel.fiberArgmin_nonempty_iff`: the minimisers form a compact
  set, nonempty exactly when the fibre is;
* `SetRel.iInf_fiberSublevelSup_eq_fiberArgminSupOrTop`: if moreover `φ` is upper semicontinuous
  and `A` does not take the value `⊤`, the largest value of `φ` over the minimisers is the limit
  of its largest values over the near-minimisers,
  `⨅ c > R.fiberInf A x, R.fiberSublevelSup A φ c x = R.fiberArgminSupOrTop A φ x`;
  `SetRel.iInf_fiberNearMinSup_eq_fiberArgminSup` is the form with `δ`-near-minimisers of a real
  action.

Without topology, `SetRel.fiberArgminSupOrTop_eq_of_equiv` transports these quantities along a
bijection of the fibres which preserves `A` and `φ` (e.g. a gauge transformation).

The measurability of `fiberArgminSup` in the parameter is in
`CoreLean.WilsonLoop.ForMathlib.MeasureTheory.FiberArgmin`.

## Implementation notes

The fibre of `R` over `x` is written `Prod.mk x ⁻¹' R`, as for the sections of sets in product
measure theory. The quantities live in complete lattices, so that the infimum over an empty fibre
and the supremum over an empty set of minimisers need no side condition.

These are Mathlib candidates (for a new file `Mathlib/Topology/Semicontinuity/Argmin.lean`;
`SetRel.isClosed_preimage` next to `isClosedMap_fst_of_compactSpace` in
`Mathlib/Topology/Maps/Proper/Basic.lean`).

## References

* [C. D. Aliprantis and K. C. Border, *Infinite Dimensional Analysis*, 3rd ed., Springer 2006],
  Theorem 17.30 (Berge's maximum theorem);
* [C. Berge, *Topological Spaces*, Oliver & Boyd 1963], Chapter VI.

In the project they serve the plaquette test of the Balaban Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:cube-minimiser`(ii), `eq:plaquette-test`):
the largest value of a gauge-invariant observable over the minimisers of the action on the
configurations with prescribed averages, `CoreLean.WilsonLoop.cubeTest`.
-/

open Set

variable {X X' Y Y' γ β : Type*}

namespace SetRel

section Sublevel

variable [Preorder γ] [CompleteLattice β]

/-- The largest value of `φ` over the points of the fibre of `R` over `x` at which `A` is below
the level `c`. -/
def fiberSublevelSup (R : SetRel X Y) (A : Y → γ) (φ : Y → β) (c : γ) (x : X) : β :=
  ⨆ y ∈ {y | (x, y) ∈ R ∧ A y < c}, φ y

/-- `fiberSublevelSup` is monotone in the level. -/
theorem monotone_fiberSublevelSup {R : SetRel X Y} {A : Y → γ} {φ : Y → β} (x : X) :
    Monotone fun c ↦ R.fiberSublevelSup A φ c x :=
  fun _ _ hcc' ↦ biSup_mono fun _ hy ↦ ⟨hy.1, hy.2.trans_le hcc'⟩

end Sublevel

section Definitions

variable [CompleteLattice γ] [CompleteLattice β]

/-- The **marginal infimum** of `A` over the fibre of `R` over `x`: `⨅ y ∈ R_x, A y`, equal to
`⊤` when the fibre is empty. -/
def fiberInf (R : SetRel X Y) (A : Y → γ) (x : X) : γ :=
  ⨅ y ∈ Prod.mk x ⁻¹' R, A y

/-- The **set of minimisers** of `A` on the fibre of `R` over `x`. -/
def fiberArgmin (R : SetRel X Y) (A : Y → γ) (x : X) : Set Y :=
  {y | (x, y) ∈ R ∧ A y = R.fiberInf A x}

/-- The largest value of `φ` over the minimisers of `A` on the fibre of `R` over `x`. It is `⊥`
when no point of the fibre attains the infimum, in particular when the fibre is empty. -/
def fiberArgminSup (R : SetRel X Y) (A : Y → γ) (φ : Y → β) (x : X) : β :=
  ⨆ y ∈ R.fiberArgmin A x, φ y

/-- The largest value of `φ` over the minimisers of `A` on the fibre of `R` over `x`, with the
value `⊤` on an empty fibre. It differs from `fiberArgminSup` only on an empty fibre, where it is
`⊤`; on a nonempty fibre where no point attains the infimum it is `⊥`. -/
def fiberArgminSupOrTop (R : SetRel X Y) (A : Y → γ) (φ : Y → β) (x : X) : β :=
  ⨅ _ : (Prod.mk x ⁻¹' R).Nonempty, R.fiberArgminSup A φ x

variable {R : SetRel X Y} {A : Y → γ} {φ : Y → β} {x : X} {y : Y} {c : γ}

/-- A point is a minimiser when it lies in the fibre and its cost is the marginal infimum. -/
@[simp]
theorem mem_fiberArgmin : y ∈ R.fiberArgmin A x ↔ (x, y) ∈ R ∧ A y = R.fiberInf A x := .rfl

/-- The fibre over `x` is nonempty exactly when `x` lies in the domain of the relation. -/
theorem mem_dom_iff_nonempty : x ∈ R.dom ↔ (Prod.mk x ⁻¹' R).Nonempty := .rfl

/-- The marginal infimum is at most the cost of every point of the fibre. -/
theorem fiberInf_le (h : (x, y) ∈ R) : R.fiberInf A x ≤ A y :=
  biInf_le (fun y ↦ A y) h

/-- A lower bound of the marginal infimum is a lower bound of the cost on the fibre. -/
theorem le_fiberInf_iff : c ≤ R.fiberInf A x ↔ ∀ y, (x, y) ∈ R → c ≤ A y :=
  le_iInf₂_iff

/-- The marginal infimum over an empty fibre is `⊤`. -/
theorem fiberInf_eq_top (h : Prod.mk x ⁻¹' R = ∅) : R.fiberInf A x = ⊤ := by
  rw [fiberInf, h, iInf_emptyset]

/-- The minimisers lie in the fibre. -/
theorem fiberArgmin_subset : R.fiberArgmin A x ⊆ Prod.mk x ⁻¹' R := fun _ hy ↦ hy.1

/-- The minimisers are the points of the fibre at which `A` is at most the marginal infimum. -/
theorem fiberArgmin_eq : R.fiberArgmin A x = Prod.mk x ⁻¹' R ∩ A ⁻¹' Iic (R.fiberInf A x) := by
  ext y
  exact and_congr_right fun h ↦ ⟨le_of_eq, fun h' ↦ le_antisymm h' (fiberInf_le h)⟩

/-- The minimisers are the points of the fibre at which `A` attains its minimum on the fibre. -/
theorem mem_fiberArgmin_iff_isMinOn :
    y ∈ R.fiberArgmin A x ↔ (x, y) ∈ R ∧ IsMinOn A (Prod.mk x ⁻¹' R) y := by
  rw [fiberArgmin_eq]
  exact and_congr_right fun _ ↦ (isMinOn_iff.trans le_fiberInf_iff.symm).symm

/-- On an empty fibre `fiberArgminSup` is `⊥`. -/
theorem fiberArgminSup_eq_bot (h : Prod.mk x ⁻¹' R = ∅) : R.fiberArgminSup A φ x = ⊥ := by
  rw [fiberArgminSup, subset_empty_iff.1 (fiberArgmin_subset.trans h.subset), iSup_emptyset]

/-- On a nonempty fibre `fiberArgminSupOrTop` is `fiberArgminSup`. -/
theorem fiberArgminSupOrTop_of_nonempty (h : (Prod.mk x ⁻¹' R).Nonempty) :
    R.fiberArgminSupOrTop A φ x = R.fiberArgminSup A φ x :=
  iInf_pos h

/-- On an empty fibre `fiberArgminSupOrTop` is `⊤`. -/
theorem fiberArgminSupOrTop_of_not_nonempty (h : ¬(Prod.mk x ⁻¹' R).Nonempty) :
    R.fiberArgminSupOrTop A φ x = ⊤ :=
  iInf_neg h

/-- Below a level above the marginal infimum, every minimiser lies in the sublevel set. -/
theorem fiberArgminSup_le_fiberSublevelSup (hc : R.fiberInf A x < c) :
    R.fiberArgminSup A φ x ≤ R.fiberSublevelSup A φ c x :=
  biSup_mono fun _ hy ↦ ⟨hy.1, hy.2 ▸ hc⟩

end Definitions

section Linear

variable [CompleteLinearOrder γ] {R : SetRel X Y} {A : Y → γ} {x : X} {c : γ}

/-- The marginal infimum is below `c` exactly when the cost is below `c` somewhere on the
fibre. -/
theorem fiberInf_lt_iff : R.fiberInf A x < c ↔ ∃ y, (x, y) ∈ R ∧ A y < c := by
  simp only [fiberInf, iInf_lt_iff, exists_prop]
  exact .rfl

end Linear

/-! ### Transport along a bijection of the fibres -/

section Equiv

variable [CompleteLattice γ] [CompleteLattice β] {R : SetRel X Y} {R' : SetRel X' Y'}
  {A : Y → γ} {A' : Y' → γ} {φ : Y → β} {φ' : Y' → β} {x : X} {x' : X'}

/-- A bijection `e` which maps the fibre of `R` over `x` onto the fibre of `R'` over `x'` and
preserves the costs preserves the marginal infimum. -/
theorem fiberInf_eq_of_equiv (e : Y ≃ Y') (hR : ∀ y, (x', e y) ∈ R' ↔ (x, y) ∈ R)
    (hA : ∀ y, A' (e y) = A y) : R'.fiberInf A' x' = R.fiberInf A x := by
  refine le_antisymm (le_fiberInf_iff.2 fun y hy ↦ ?_) (le_fiberInf_iff.2 fun y' hy' ↦ ?_)
  · exact (fiberInf_le ((hR y).2 hy)).trans_eq (hA y)
  · obtain ⟨y, rfl⟩ := e.surjective y'
    exact (fiberInf_le ((hR y).1 hy')).trans_eq (hA y).symm

/-- Under the hypotheses of `fiberInf_eq_of_equiv`, `e` maps the minimisers over `x` onto the
minimisers over `x'`. -/
theorem apply_mem_fiberArgmin_iff (e : Y ≃ Y') (hR : ∀ y, (x', e y) ∈ R' ↔ (x, y) ∈ R)
    (hA : ∀ y, A' (e y) = A y) {y : Y} :
    e y ∈ R'.fiberArgmin A' x' ↔ y ∈ R.fiberArgmin A x := by
  simp only [fiberArgmin, mem_ofPred_eq, hR, hA, fiberInf_eq_of_equiv e hR hA]

/-- A bijection of the fibres which preserves the costs and the observables preserves the largest
value of the observable over the minimisers. -/
theorem fiberArgminSup_eq_of_equiv (e : Y ≃ Y') (hR : ∀ y, (x', e y) ∈ R' ↔ (x, y) ∈ R)
    (hA : ∀ y, A' (e y) = A y) (hφ : ∀ y, φ' (e y) = φ y) :
    R'.fiberArgminSup A' φ' x' = R.fiberArgminSup A φ x := by
  refine le_antisymm (iSup₂_le fun y' hy' ↦ ?_) (iSup₂_le fun y hy ↦ ?_)
  · obtain ⟨y, rfl⟩ := e.surjective y'
    exact (hφ y).trans_le (le_biSup φ ((apply_mem_fiberArgmin_iff e hR hA).1 hy'))
  · exact (hφ y).symm.trans_le (le_biSup φ' ((apply_mem_fiberArgmin_iff e hR hA).2 hy))

/-- A bijection of the fibres which preserves the costs and the observables preserves the largest
value of the observable over the minimisers, `⊤` on an empty fibre. -/
theorem fiberArgminSupOrTop_eq_of_equiv (e : Y ≃ Y') (hR : ∀ y, (x', e y) ∈ R' ↔ (x, y) ∈ R)
    (hA : ∀ y, A' (e y) = A y) (hφ : ∀ y, φ' (e y) = φ y) :
    R'.fiberArgminSupOrTop A' φ' x' = R.fiberArgminSupOrTop A φ x := by
  have hne : (Prod.mk x' ⁻¹' R').Nonempty ↔ (Prod.mk x ⁻¹' R).Nonempty :=
    ⟨fun ⟨y', hy'⟩ ↦ by
      obtain ⟨y, rfl⟩ := e.surjective y'
      exact ⟨y, (hR y).1 hy'⟩, fun ⟨y, hy⟩ ↦ ⟨e y, (hR y).2 hy⟩⟩
  by_cases h : (Prod.mk x ⁻¹' R).Nonempty
  · rw [fiberArgminSupOrTop_of_nonempty h, fiberArgminSupOrTop_of_nonempty (hne.2 h),
      fiberArgminSup_eq_of_equiv e hR hA hφ]
  · rw [fiberArgminSupOrTop_of_not_nonempty h, fiberArgminSupOrTop_of_not_nonempty (mt hne.1 h)]

end Equiv

/-! ### Closed relations into a compact space -/

section Topology

variable [TopologicalSpace X] [TopologicalSpace Y] {R : SetRel X Y}

/-- If `Y` is compact and `R ⊆ X × Y` and `F ⊆ Y` are closed, then the preimage of `F` under `R`,
the set of `x` whose fibre meets `F`, is closed. -/
theorem isClosed_preimage [CompactSpace Y] (hR : IsClosed R) {F : Set Y} (hF : IsClosed F) :
    IsClosed (R.preimage F) := by
  rw [preimage_eq_image_fst]
  exact isClosedMap_fst_of_compactSpace _ (hR.inter (isClosed_univ.prod hF))

/-- If `Y` is compact and `R ⊆ X × Y` is closed, then the domain of `R` is closed. -/
theorem isClosed_dom [CompactSpace Y] (hR : IsClosed R) : IsClosed R.dom := by
  rw [← preimage_univ_right]
  exact isClosed_preimage hR isClosed_univ

variable [CompleteLinearOrder γ] {A : Y → γ} {x : X}

omit [TopologicalSpace X] in
/-- A cost which is lower semicontinuous on a nonempty compact fibre attains its infimum
there. -/
theorem fiberArgmin_nonempty (hR : IsCompact (Prod.mk x ⁻¹' R))
    (hA : LowerSemicontinuousOn A (Prod.mk x ⁻¹' R)) (hne : (Prod.mk x ⁻¹' R).Nonempty) :
    (R.fiberArgmin A x).Nonempty := by
  obtain ⟨y, hy, hmin⟩ := hA.exists_isMinOn hne hR
  exact ⟨y, hy, le_antisymm (le_fiberInf_iff.2 fun y' hy' ↦ hmin hy') (fiberInf_le hy)⟩

/-- The set of minimisers of a lower semicontinuous cost on the fibre of a closed relation is
closed. -/
theorem isClosed_fiberArgmin (hR : IsClosed R) (hA : LowerSemicontinuous A) :
    IsClosed (R.fiberArgmin A x) := by
  rw [fiberArgmin_eq]
  exact (hR.preimage (Continuous.prodMk_right x)).inter (hA.isClosed_preimage _)

variable [CompactSpace Y]

/-- The minimisers form a nonempty set exactly when the fibre is nonempty. -/
theorem fiberArgmin_nonempty_iff (hR : IsClosed R) (hA : LowerSemicontinuous A) :
    (R.fiberArgmin A x).Nonempty ↔ (Prod.mk x ⁻¹' R).Nonempty :=
  ⟨fun h ↦ h.mono fiberArgmin_subset, fiberArgmin_nonempty
    (hR.preimage (Continuous.prodMk_right x)).isCompact (hA.lowerSemicontinuousOn _)⟩

/-- The set of minimisers of a lower semicontinuous cost is compact. -/
theorem isCompact_fiberArgmin (hR : IsClosed R) (hA : LowerSemicontinuous A) :
    IsCompact (R.fiberArgmin A x) :=
  (isClosed_fiberArgmin hR hA).isCompact

/-- The marginal infimum is at most `c < ⊤` exactly when some point of the fibre has cost at
most `c`. -/
theorem fiberInf_le_iff (hR : IsClosed R) (hA : LowerSemicontinuous A) {c : γ} (hc : c ≠ ⊤) :
    R.fiberInf A x ≤ c ↔ ∃ y, (x, y) ∈ R ∧ A y ≤ c := by
  refine ⟨fun h ↦ ?_, fun ⟨y, hy, hyc⟩ ↦ (fiberInf_le hy).trans hyc⟩
  rcases (Prod.mk x ⁻¹' R).eq_empty_or_nonempty with he | hne
  · rw [fiberInf_eq_top he, top_le_iff] at h
    exact absurd h hc
  · obtain ⟨y, hy, hyx⟩ := (fiberArgmin_nonempty_iff hR hA).2 hne
    exact ⟨y, hy, hyx ▸ h⟩

/-- **Lower semicontinuity of the marginal infimum.** If `Y` is compact, `R` is closed and `A` is
lower semicontinuous, then the infimum of `A` over the fibre of `R` over `x` is lower
semicontinuous in `x`. -/
theorem lowerSemicontinuous_fiberInf (hR : IsClosed R) (hA : LowerSemicontinuous A) :
    LowerSemicontinuous (R.fiberInf A) := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c ↦ ?_
  rcases eq_or_ne c ⊤ with rfl | hc
  · simp only [Iic_top, preimage_univ, isClosed_univ]
  have h : R.fiberInf A ⁻¹' Iic c = R.preimage (A ⁻¹' Iic c) := by
    ext x
    simp only [Set.mem_preimage, mem_Iic, fiberInf_le_iff hR hA hc, SetRel.mem_preimage]
    exact exists_congr fun y ↦ and_comm
  rw [h]
  exact isClosed_preimage hR (hA.isClosed_preimage c)

/-- **The observable at the minimisers is the limit of its values at the near-minimisers.**
If `Y` is compact, `R` is closed, `A` is lower semicontinuous and does not take the value `⊤`,
and `φ` is upper semicontinuous with values in a densely ordered complete linear order, then the
largest value of `φ` over the minimisers is the infimum over the levels `c` above the marginal
infimum of the largest value of `φ` over the points of the fibre where `A < c`. On an empty fibre
both sides are `⊤`. -/
theorem iInf_fiberSublevelSup_eq_fiberArgminSupOrTop [CompleteLinearOrder β] [DenselyOrdered β]
    {φ : Y → β} (hR : IsClosed R) (hA : LowerSemicontinuous A)
    (hA_top : ∀ y, A y ≠ ⊤) (hφ : UpperSemicontinuous φ) (x : X) :
    ⨅ (c) (_ : R.fiberInf A x < c), R.fiberSublevelSup A φ c x = R.fiberArgminSupOrTop A φ x := by
  rcases (Prod.mk x ⁻¹' R).eq_empty_or_nonempty with he | hne
  · rw [fiberArgminSupOrTop_of_not_nonempty (not_nonempty_iff_eq_empty.2 he), fiberInf_eq_top he]
    simp only [not_top_lt, iInf_false, iInf_top]
  rw [fiberArgminSupOrTop_of_nonempty hne]
  refine le_antisymm (le_of_forall_gt fun s hs ↦ ?_)
    (le_iInf₂ fun c hc ↦ fiberArgminSup_le_fiberSublevelSup hc)
  obtain ⟨s', hs', hs's⟩ := exists_between hs
  -- the points of the fibre where `φ ≥ s'` are not minimisers, so `A` is larger there
  have key : ∃ c, R.fiberInf A x < c ∧ ∀ y, (x, y) ∈ R → A y < c → φ y < s' := by
    set K := Prod.mk x ⁻¹' R ∩ φ ⁻¹' Ici s'
    have hKc : IsCompact K :=
      ((hR.preimage (Continuous.prodMk_right x)).inter (hφ.isClosed_preimage s')).isCompact
    have hK_argmin : ∀ y ∈ K, R.fiberInf A x < A y := fun y hy ↦ by
      refine (fiberInf_le hy.1).lt_of_ne fun h ↦ ?_
      have : φ y ≤ R.fiberArgminSup A φ x := le_biSup φ ⟨hy.1, h.symm⟩
      exact (hs'.trans_le hy.2).not_ge this
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · obtain ⟨y₀, hy₀, hy₀x⟩ := (fiberArgmin_nonempty_iff hR hA).2 hne
      refine ⟨⊤, hy₀x ▸ (hA_top y₀).lt_top, fun y hy _ ↦ not_le.1 fun h ↦ ?_⟩
      exact (hKe ▸ (⟨hy, h⟩ : y ∈ K) : y ∈ (∅ : Set Y))
    · obtain ⟨y₁, hy₁, hmin⟩ := (hA.lowerSemicontinuousOn _).exists_isMinOn hKne hKc
      exact ⟨A y₁, hK_argmin y₁ hy₁, fun y hy hy₁y ↦ not_le.1 fun h ↦
        (hy₁y.trans_le (hmin ⟨hy, h⟩)).false⟩
  obtain ⟨c, hc, hcs⟩ := key
  refine (iInf₂_le c hc).trans_lt (lt_of_le_of_lt ?_ hs's)
  exact iSup₂_le fun y hy ↦ (hcs y hy.1 hy.2).le

end Topology

/-! ### Near-minimisers of a real cost -/

section NearMinimisers

variable [CompleteLinearOrder β] {R : SetRel X Y} {A : Y → ℝ} {φ : Y → β}

/-- The largest value of `φ` over the `δ`-near-minimisers of a real cost `A`: the points `y` of
the fibre of `R` over `x` with `A y < R.fiberInf A x + δ` (in `EReal`). It is `⊥` when the fibre
is empty. -/
noncomputable def fiberNearMinSup (R : SetRel X Y) (A : Y → ℝ) (φ : Y → β) (δ : ℝ) (x : X) : β :=
  R.fiberSublevelSup (fun y ↦ (A y : EReal)) φ (R.fiberInf (fun y ↦ (A y : EReal)) x + δ) x

variable [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y] [DenselyOrdered β]

/-- **The observable at the minimisers is the limit of its values at the near-minimisers.**
If `Y` is compact, `R` is closed, the real cost `A` is lower semicontinuous and `φ` is upper
semicontinuous, then the largest value of `φ` over the minimisers is the infimum over `δ > 0` of
its largest value over the `δ`-near-minimisers. -/
theorem iInf_fiberNearMinSup_eq_fiberArgminSup (hR : IsClosed R) (hA : LowerSemicontinuous A)
    (hφ : UpperSemicontinuous φ) (x : X) :
    ⨅ (δ : ℝ) (_ : 0 < δ), R.fiberNearMinSup A φ δ x =
      R.fiberArgminSup (fun y ↦ (A y : EReal)) φ x := by
  set B : Y → EReal := fun y ↦ (A y : EReal)
  have hB : LowerSemicontinuous B :=
    continuous_coe_real_ereal.comp_lowerSemicontinuous hA EReal.coe_strictMono.monotone
  rcases (Prod.mk x ⁻¹' R).eq_empty_or_nonempty with he | hne
  · have hsub : ∀ c : EReal, R.fiberSublevelSup B φ c x = ⊥ := fun c ↦
      iSup₂_eq_bot.2 fun y hy ↦ absurd (he.subset hy.1) (notMem_empty y)
    rw [fiberArgminSup_eq_bot he]
    exact (iInf₂_eq_bot _).2 fun b hb ↦ ⟨1, one_pos, (hsub _).trans_lt hb⟩
  obtain ⟨y₀, -, hy₀⟩ := (fiberArgmin_nonempty_iff hR hB).2 hne
  rw [← fiberArgminSupOrTop_of_nonempty (A := B) (φ := φ) hne,
    ← iInf_fiberSublevelSup_eq_fiberArgminSupOrTop hR hB (fun y ↦ EReal.coe_ne_top (A y)) hφ x]
  have hm : R.fiberInf B x = (A y₀ : EReal) := hy₀.symm
  refine le_antisymm (le_iInf₂ fun c hc ↦ ?_) (le_iInf₂ fun δ hδ ↦ iInf₂_le _ ?_)
  · rw [hm] at hc
    induction c using EReal.rec with
    | bot => exact absurd hc not_lt_bot
    | coe c =>
      refine (iInf₂_le (c - A y₀) (sub_pos.2 (EReal.coe_lt_coe_iff.1 hc))).trans_eq ?_
      rw [fiberNearMinSup, hm, ← EReal.coe_add, add_sub_cancel]
    | top => exact (iInf₂_le 1 one_pos).trans (monotone_fiberSublevelSup x le_top)
  · rw [hm, ← EReal.coe_add]
    exact EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right _ hδ)

end NearMinimisers

end SetRel
