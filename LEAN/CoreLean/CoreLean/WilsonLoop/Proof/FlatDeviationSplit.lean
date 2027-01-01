module

public import CoreLean.WilsonLoop.Proof.CarriedProduction
import CoreLean.WilsonLoop.Proof.CarriedRealInsertion

/-!
# The deviation clauses on the carried and the new groups — [WL] `def:dressed-loop`(ii)

On the term without large-field regions of the order `k + 1` a group of the deviation species was
either made at a step `j ≤ k`, and is then carried unchanged from the form of the order `k`, or
made at the step `k + 1`.  [WL] bounds the first by `prop:carried-real`(i) and the second by
`prop:new-deviation`.  This file joins the two cases to two of the clauses of
`def:dressed-loop`(ii) for all groups of the deviation species of the form of the order `k + 1`:
the insertions vanish at the reference data, and `eq:per-insertion` holds on the support of the
term.

## Main definitions

* `DressedLoopForm.DeviationBounds`: these two of the clauses of `def:dressed-loop`(ii), for a form.
* `DressedLoopForm.Carries`: the groups of a form made at the steps `j ≤ k` are groups of a form
  of the order `k`, with the same insertions, no larger weights and no smaller coefficients.

## Main statements

* `DressedLoopForm.Carries.perInsertionCoeff_nonneg`: `b_W ≥ 0` for the carried groups.
* `FullDressedLoopForm.IsFullyDressed.deviationBounds_of_carries`: these two clauses at an order
  `n ≥ k`, from the carried groups and the clauses for the groups made after the step `k`.
* `FullDressedLoopForm.deviationBounds_of_carried_and_made`: the case `n = k + 1`, where the
  groups made after the step `k` are those of `DressedLoopForm.madeGroups`.

## Implementation notes

* **The clauses left out.**  `def:dressed-loop`(ii) also asks of the deviation species that
  `b_W ≥ 0`, that the comparison regions lie in `Ω_k`, and `eq:tail-clause`.  These are separate
  fields of `DressedLoopForm.IsDressed` (`perInsertionCoeff_nonneg`, `comparisonRegion_subset`,
  `summable_tailCoeff`, `tsum_tailCoeff_le`).  The theorems on `DeviationBounds` do not conclude
  them; the first is proved here for the carried groups only.
* **No class assumption on the later form.**  The form of the order `n` is a candidate for the
  strong class, and the theorems give it two of the clauses of `def:dressed-loop`(ii).  Only the
  form of the order `k` is assumed to be in the class.
* **The support.**  The vanishing at the reference data does not refer to a field, so it is proved
  without choosing one and holds also if the integrand of the later term vanishes identically.
* **The order `0`.**  No group is made at a step `j ≤ 0`, so both theorems on
  `DeviationBounds` ask for the fields of the earlier term only if `0 < k`.

## References

[WL] `def:dressed-loop`(ii), `eq:per-insertion`, `prop:new-deviation`, `prop:carried-real`(i),
`prop:regrouping`, `lem:background-averages`.
-/

public section

open scoped Matrix.Norms.L2Operator TensorProduct

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {κ : Type*} [DecidableEq κ] {d : κ → ℕ}
  {γ : κ → List (Bond C.size)} {k n : ℕ} {t : CoreTerm C G k} {u : CoreTerm C G n}

namespace DressedLoopForm

/-- **Two of the clauses of `def:dressed-loop`(ii)** ([WL]) for the groups of the deviation species
of a form `H` of a term: their insertions vanish at the reference data, and they satisfy
`eq:per-insertion` at the fields of the support of the term.

The other clauses of [WL] for this species are not part of it: `b_W ≥ 0`, the comparison regions
in `Ω_k`, and `eq:tail-clause`.  They are the fields `perInsertionCoeff_nonneg`,
`comparisonRegion_subset`, `summable_tailCoeff` and `tsum_tailCoeff_le` of
`DressedLoopForm.IsDressed`. -/
structure DeviationBounds (a : ℂ) (hG : G.LieInput) (H : DressedLoopForm u γ (d := d)) : Prop where
  /-- The insertions of the deviation species vanish at the reference data. -/
  insertion_trivial : ∀ V, H.IsDeviationSpecies V → H.insertion V PairOn.trivial 0 = 0
  /-- `eq:per-insertion`: `e^{θ(V)} ‖Y_V‖ ≤ b_V Dev_p(V; U)` on the support of the term, for every
  traversal `p` of the step of `V` in its interval. -/
  perInsertion_le : ∀ x, u.integrand x ≠ 0 → ∀ V, H.IsDeviationSpecies V →
    ∀ p ∈ V.2.traversals C.M, Real.exp (H.θ V) * ‖H.insertionAt a hG x V‖ ≤
      H.perInsertionCoeff V * V.insertionDeviation p (u.backgroundField x)

/-- **A form carries the groups of an earlier form** ([WL] `prop:regrouping`, `prop:carried-real`):
every group of the form `H` of the order `n` made at a step `j ≤ k` is a group of the form `F` of
the order `k ≤ n`, with the same insertion, no larger weight `θ(W)` and no smaller coefficient
`b_W`.  A group of `F` need not remain in `H`. -/
structure Carries (H : DressedLoopForm u γ (d := d)) (F : DressedLoopForm t γ (d := d))
    (h : k ≤ n) : Prop where
  /-- The groups made at the steps `j ≤ k` are groups of the earlier form. -/
  mem_groups : ∀ W : TermGroup C γ t.label.ord_le, W.castLE h _ u.label.ord_le ∈ H.groups →
    W ∈ F.groups
  /-- The insertion of a carried group is the same function. -/
  insertion_eq : ∀ W : TermGroup C γ t.label.ord_le, W.castLE h _ u.label.ord_le ∈ H.groups →
    ∀ q o, H.insertion (W.castLE h _ u.label.ord_le) q o = F.insertion W q o
  /-- The weight `θ(W)` of a carried group does not increase. -/
  θ_le : ∀ W : TermGroup C γ t.label.ord_le, W.castLE h _ u.label.ord_le ∈ H.groups →
    H.θ (W.castLE h _ u.label.ord_le) ≤ F.θ W
  /-- The coefficient `b_W` of a carried group does not decrease. -/
  perInsertionCoeff_le : ∀ W : TermGroup C γ t.label.ord_le,
    W.castLE h _ u.label.ord_le ∈ H.groups →
      F.perInsertionCoeff W ≤ H.perInsertionCoeff (W.castLE h _ u.label.ord_le)

/-- **A carried group of the deviation species is of the deviation species of the earlier form**,
if the earlier form has no attached groups: whether a group embeds in the torus is read at the step
at which it was made. -/
theorem Carries.isDeviationSpecies {H : DressedLoopForm u γ (d := d)}
    {F : DressedLoopForm t γ (d := d)} {h : k ≤ n} (hH : H.Carries F h) (hF : F.attached = ∅)
    {W : TermGroup C γ t.label.ord_le}
    (hW : H.IsDeviationSpecies (W.castLE h _ u.label.ord_le)) : F.IsDeviationSpecies W :=
  ⟨hH.mem_groups W hW.1, by simp [hF], (W.embeds_castLE h).1 hW.2.2⟩

/-- **The coefficient `b_W` of a carried group is nonnegative** ([WL] `def:dressed-loop`(ii)) if the
earlier form is in the class, on a term without large-field regions: it is no smaller than the
coefficient of the earlier form. -/
theorem Carries.perInsertionCoeff_nonneg [Fintype κ] {π : ∀ i, UnitaryRep G (d i)} {Λ : ℝ}
    {c : DressedLoopConstants Λ} {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
    {H : DressedLoopForm u γ (d := d)} {F : DressedLoopForm t γ (d := d)} {h : k ≤ n}
    (hH : H.Carries F h) (hF : F.IsDressed π c b a hG) (hℓ : t.label.NoLargeFields)
    {W : TermGroup C γ t.label.ord_le}
    (hW : H.IsDeviationSpecies (W.castLE h _ u.label.ord_le)) :
    0 ≤ H.perInsertionCoeff (W.castLE h _ u.label.ord_le) :=
  (hF.perInsertionCoeff_nonneg W (hH.isDeviationSpecies (hF.attached_eq_empty hℓ) hW)).trans
    (hH.perInsertionCoeff_le W hW.1)

end DressedLoopForm

namespace FullDressedLoopForm

variable [Fintype κ] {π : ∀ i, UnitaryRep G (d i)} {Λ : ℝ} {c : DressedLoopConstants Λ}
  {bs : ℕ → DressedLoopBounds} {a : ℂ} {hG : G.LieInput}

/-- **Two clauses of the deviation species at a later order** ([WL] `def:dressed-loop`(ii),
`prop:carried-real`(i)): let `F` be a form of the order `k` in the strong class, on a term without
large-field regions, and `H` a form of an order `n ≥ k`.  Then the insertions of all groups of the
deviation species of `H` vanish at the reference data and satisfy `eq:per-insertion` on the support
of the term of `H`.

These are two of the clauses of `def:dressed-loop`(ii).  Not concluded are `b_W ≥ 0`, the
comparison regions in `Ω_k` and `eq:tail-clause` (the fields `perInsertionCoeff_nonneg`,
`comparisonRegion_subset`, `summable_tailCoeff` and `tsum_tailCoeff_le` of
`DressedLoopForm.IsDressed`).

Assumed here: `H` carries the groups of `F` (`hH`, expected from `prop:regrouping`); if `0 < k`,
every field of the support of the later term has the background and the outer variables of a field
of the support of the earlier one (`hlift`, expected from `lem:background-averages`); and the two
clauses for the groups made after the step `k` (`hzero`, `hle`, expected from
`prop:new-deviation`).

The hypothesis `hlift` is needed at the term of `F`, one term for all fields.  For a chain run
`ParameterConstants.ChainRunSetting.IsCommonFlatTerm.exists_backgroundField_eq` proves it where the
term of `F` is a common flat term, and `IsCommonFlatTerm.lift_of_parent` at the term of origin of a
later flat term, if that is a common flat term.  For the other terms of origin it is not proved:
the `𝐑`-operation also makes flat terms from fresh terms with large-field regions
(`RunData.noLargeFields_parent_or`). -/
theorem IsFullyDressed.deviationBounds_of_carries {F : FullDressedLoopForm t γ (d := d)}
    {H : FullDressedLoopForm u γ (d := d)} (hF : F.IsFullyDressed π c bs a hG)
    (hℓ : t.label.NoLargeFields) (h : k ≤ n)
    (hlift : 0 < k → ∀ x, u.integrand x ≠ 0 → ∃ y, t.integrand y ≠ 0 ∧
      t.backgroundField y = u.backgroundField x ∧ t.outerVariables y = u.outerVariables x)
    (hH : H.toDressedLoopForm.Carries F.toDressedLoopForm h)
    (hzero : ∀ V : TermGroup C γ u.label.ord_le, k < (V.1 : ℕ) + 1 → H.IsDeviationSpecies V →
      H.insertion V PairOn.trivial 0 = 0)
    (hle : ∀ x, u.integrand x ≠ 0 → ∀ V : TermGroup C γ u.label.ord_le, k < (V.1 : ℕ) + 1 →
      H.IsDeviationSpecies V → ∀ p ∈ V.2.traversals C.M,
        Real.exp (H.θ V) * ‖H.insertionAt a hG x V‖ ≤
          H.perInsertionCoeff V * V.insertionDeviation p (u.backgroundField x)) :
    H.DeviationBounds a hG := by
  have hatt := hF.isDressed.attached_eq_empty hℓ
  constructor
  · intro V hV
    obtain hk | hk := lt_or_ge k ((V.1 : ℕ) + 1)
    · exact hzero V hk hV
    obtain ⟨W, rfl⟩ := (TermGroup.mem_range_castLE (hk := t.label.ord_le) h).2 hk
    exact (hH.insertion_eq W hV.1 _ _).trans
      (hF.insertion_trivial W (hH.isDeviationSpecies hatt hV))
  · intro x hx V hV p hp
    obtain hk | hk := lt_or_ge k ((V.1 : ℕ) + 1)
    · exact hle x hx V hk hV p hp
    obtain ⟨y, hy, hU, ho⟩ := hlift (by omega) x hx
    obtain ⟨W, rfl⟩ := (TermGroup.mem_range_castLE (hk := t.label.ord_le) h).2 hk
    exact hF.isDressed.perInsertion_le_of_carried h (hH.isDeviationSpecies hatt hV) hy hU ho
      (hH.insertion_eq W hV.1) (hH.θ_le W hV.1) (hH.perInsertionCoeff_le W hV.1) hp

/-- **Two clauses of the deviation species on the carried and the new groups** ([WL]
`def:dressed-loop`(ii), `prop:carried-real`(i), `prop:new-deviation`): let `F` be a form of the
order `k` in the strong class, on a term without large-field regions, and `H` a form of the order
`k + 1`.  Then the insertions of all groups of the deviation species of `H`, those made at the
steps `j ≤ k` and those made at the step `k + 1`, vanish at the reference data and satisfy
`eq:per-insertion` on the support of the term of `H`.

These are two of the clauses of `def:dressed-loop`(ii).  Not concluded are `b_W ≥ 0`, the
comparison regions in `Ω_k` and `eq:tail-clause` (the fields `perInsertionCoeff_nonneg`,
`comparisonRegion_subset`, `summable_tailCoeff` and `tsum_tailCoeff_le` of
`DressedLoopForm.IsDressed`).

Assumed here: `H` carries the groups of `F` (`hH`, expected from `prop:regrouping`); if `0 < k`,
every field of the support of the later term has the background and the outer variables of a field
of the support of the earlier one (`hlift`, expected from `lem:background-averages`); and the two
clauses for the groups made at the step `k + 1` (`hzero`, `hle`, expected from
`prop:new-deviation`).  No clause of the class is assumed of `H`.

The hypothesis `hlift` is needed at the term of `F`, one term for all fields.  For a chain run
`ParameterConstants.ChainRunSetting.IsCommonFlatTerm.exists_backgroundField_eq` proves it where the
term of `F` is a common flat term, and `IsCommonFlatTerm.lift_of_parent` at the term of origin of a
later flat term, if that is a common flat term.  For the other terms of origin it is not proved:
the `𝐑`-operation also makes flat terms from fresh terms with large-field regions
(`RunData.noLargeFields_parent_or`). -/
theorem deviationBounds_of_carried_and_made {u : CoreTerm C G (k + 1)}
    {F : FullDressedLoopForm t γ (d := d)} {H : FullDressedLoopForm u γ (d := d)}
    (hF : F.IsFullyDressed π c bs a hG) (hℓ : t.label.NoLargeFields)
    (hlift : 0 < k → ∀ x, u.integrand x ≠ 0 → ∃ y, t.integrand y ≠ 0 ∧
      t.backgroundField y = u.backgroundField x ∧ t.outerVariables y = u.outerVariables x)
    (hH : H.toDressedLoopForm.Carries F.toDressedLoopForm k.le_succ)
    (hzero : ∀ V ∈ H.madeGroups, H.IsDeviationSpecies V → H.insertion V PairOn.trivial 0 = 0)
    (hle : ∀ x, u.integrand x ≠ 0 → ∀ V ∈ H.madeGroups, H.IsDeviationSpecies V →
      ∀ p ∈ V.2.traversals C.M, Real.exp (H.θ V) * ‖H.insertionAt a hG x V‖ ≤
        H.perInsertionCoeff V * V.insertionDeviation p (u.backgroundField x)) :
    H.DeviationBounds a hG := by
  have hmade {V : TermGroup C γ u.label.ord_le} (hk : k < (V.1 : ℕ) + 1)
      (hV : H.IsDeviationSpecies V) : V ∈ H.madeGroups :=
    (DressedLoopForm.mem_madeGroups _).2 ⟨hV.1, by have := V.1.isLt; omega⟩
  exact hF.deviationBounds_of_carries hℓ k.le_succ hlift hH
    (fun V hk hV ↦ hzero V (hmade hk hV) hV) fun x hx V hk hV ↦ hle x hx V (hmade hk hV) hV

end FullDressedLoopForm

end CoreLean.WilsonLoop
