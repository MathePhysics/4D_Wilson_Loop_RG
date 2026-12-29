module

public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochFibre

/-!
# Fundamental charts of invariant subsets and changes of cell

A fundamental chart `H × D ≃ X` of an action (`AddAction.FundamentalChart`) restricts to an
invariant subset `{x | p x}` of `X` whenever membership in it is read on the cell alone,
`p (c.equiv (h, d)) ↔ q d`: the restricted chart is `H × {d | q d} ≃ {x | p x}`
(`AddAction.FundamentalChart.subtype`).  The action on the subset need not be the restriction of
an instance on `X` by definition, only agree with it (`hvadd`), as for the translations of the
coordinates of a step, which are defined on the subsets themselves.  A chart also transports
along an equivalence of cells (`AddAction.FundamentalChart.congrCell`), which removes the
dependence of the type of the cell on propositionally equal parameters, and along an equivalence
of the sets which intertwines the actions (`AddAction.FundamentalChart.map`), such as the
identification of two lattices of equal sizes.

## Main definitions

* `AddAction.FundamentalChart.congrCell c e`: the chart `H × D' ≃ X` from `H × D ≃ X` and
  `e : D ≃ D'`.
* `AddAction.FundamentalChart.map c e he`: the chart `H × D ≃ X'` from `H × D ≃ X` and an
  equivalence `e : X ≃ X'` which intertwines the actions.
* `AddAction.FundamentalChart.subtype c p q hpq hvadd`: the chart of the invariant subset
  `{x | p x}` with the cell `{d | q d}`.

## Main statements

* `AddAction.FundamentalChart.ext`: charts are equal when their identifications are.
* `AddAction.FundamentalChart.map_prodSnd`: the chart of the bonds commutes with `map`.

## Implementation notes

Goes with the Bloch fibres of `BlochFibre.lean` (the fundamental charts
`AddAction.FundamentalChart` of a free action and the Bloch waves); with them, a Mathlib
candidate for a new file in `Mathlib/RepresentationTheory/`.
-/

@[expose] public section

namespace AddAction.FundamentalChart

variable {H D D' X : Type*} [AddGroup H] [AddAction H X] (c : FundamentalChart H D X)

/-- **Two fundamental charts with the same identification are equal.** -/
@[ext]
theorem ext {c c' : FundamentalChart H D X} (h : ∀ p, c.equiv p = c'.equiv p) : c = c' := by
  obtain ⟨e, _⟩ := c
  obtain ⟨e', _⟩ := c'
  congr
  exact Equiv.ext h

/-- **A fundamental chart along an equivalence of cells**: `(h, d') ↦ c (h, e⁻¹ d')`. -/
def congrCell (e : D ≃ D') : FundamentalChart H D' X where
  equiv := (Equiv.prodCongr (Equiv.refl H) e.symm).trans c.equiv
  vadd_equiv g h d := c.vadd_equiv g h (e.symm d)

@[simp]
theorem congrCell_equiv_apply (e : D ≃ D') (h : H) (d : D') :
    (c.congrCell e).equiv (h, d) = c.equiv (h, e.symm d) :=
  rfl

section map

variable {X' : Type*} [AddAction H X']

/-- **A fundamental chart along an equivalence which intertwines the actions**:
`(h, d) ↦ e (c (h, d))`. -/
def map (e : X ≃ X') (he : ∀ (g : H) (x : X), e (g +ᵥ x) = g +ᵥ e x) :
    FundamentalChart H D X' where
  equiv := c.equiv.trans e
  vadd_equiv g h d := by
    rw [Equiv.trans_apply, Equiv.trans_apply, ← he, c.vadd_equiv]

@[simp]
theorem map_equiv_apply (e : X ≃ X') (he : ∀ (g : H) (x : X), e (g +ᵥ x) = g +ᵥ e x) (h : H)
    (d : D) : (c.map e he).equiv (h, d) = e (c.equiv (h, d)) :=
  rfl

attribute [local instance] AddAction.prodSnd in
/-- **The chart of the bonds along an equivalence is the chart of the bonds along the equivalence
of the bonds**: `(c.map e).prodSnd ι = (c.prodSnd ι).map (id × e)`. -/
theorem map_prodSnd (e : X ≃ X') (he : ∀ (g : H) (x : X), e (g +ᵥ x) = g +ᵥ e x) (ι : Type*) :
    (c.map e he).prodSnd ι =
      (c.prodSnd ι).map (Equiv.prodCongr (Equiv.refl ι) e) fun g b ↦ Prod.ext rfl (he g b.2) :=
  ext fun _ ↦ rfl

end map

/-- **The fundamental chart of an invariant subset** `{x | p x}`, membership in which is read on
the cell (`p (c (h, d)) ↔ q d`), for an action on the subset which agrees with that on `X`: the
chart `(h, d) ↦ c (h, d)` with the cell `{d | q d}`. -/
def subtype (p : X → Prop) (q : D → Prop) (hpq : ∀ h d, p (c.equiv (h, d)) ↔ q d)
    [AddAction H (Subtype p)]
    (hvadd : ∀ (g : H) (x : Subtype p), ((g +ᵥ x : Subtype p) : X) = g +ᵥ (x : X)) :
    FundamentalChart H (Subtype q) (Subtype p) where
  equiv :=
    { toFun := fun x ↦ ⟨c.equiv (x.1, x.2.1), (hpq _ _).2 x.2.2⟩
      invFun := fun y ↦ ((c.equiv.symm y.1).1, ⟨(c.equiv.symm y.1).2, by
        have := (hpq (c.equiv.symm y.1).1 (c.equiv.symm y.1).2).1
        rw [Prod.mk.eta, Equiv.apply_symm_apply] at this
        exact this y.2⟩)
      left_inv := fun x ↦ by simp
      right_inv := fun y ↦ by simp }
  vadd_equiv g h d := Subtype.ext <| (hvadd g _).trans (c.vadd_equiv g h d.1)

@[simp]
theorem coe_subtype_equiv_apply (p : X → Prop) (q : D → Prop)
    (hpq : ∀ h d, p (c.equiv (h, d)) ↔ q d) [AddAction H (Subtype p)]
    (hvadd : ∀ (g : H) (x : Subtype p), ((g +ᵥ x : Subtype p) : X) = g +ᵥ (x : X)) (h : H)
    (d : Subtype q) : ((c.subtype p q hpq hvadd).equiv (h, d) : X) = c.equiv (h, d.1) :=
  rfl

end AddAction.FundamentalChart
