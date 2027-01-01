module

public import CoreLean.WilsonLoop.Proof.CarriedCastLE
public import CoreLean.WilsonLoop.Proof.FlatDeviationSplit

/-!
# The deviation clauses of a flat form with carried groups

On a term of the order `k + 1` (intended: without large-field regions),
`FullDressedLoopForm.flatCarriedData` joins selected groups of the form of the order `k` with the
groups which a template makes at the step `k + 1`. This file gives three of the clauses of [WL]
`def:dressed-loop`(ii) for its deviation species, from the class of the old form and the same
clauses for the made groups of the template.

## Main statements

* `FullDressedLoopForm.deviationBounds_flatCarriedData`: the insertions vanish at the reference
  data and `eq:per-insertion` holds on the support of the term.
* `FullDressedLoopForm.perInsertionCoeff_nonneg_flatCarriedData`: `b_W ≥ 0`.

## Implementation notes

* **The template.** It is not assumed to be in the class. Its attached groups play no role, since
  the joined form has none. The hypotheses therefore concern all its made groups that embed.
* **One earlier term.** The old form lives on one term, which must serve every field of the
  support of the later term. A choice of the earlier term after the field does not suffice.
* **Comparison regions.** Without large-field regions `Ω_{k+1}` is the torus and contains them.

## References

[WL] `def:dressed-loop`(ii), `eq:per-insertion`, `lem:background-averages`, `prop:regrouping`,
`prop:new-deviation`, `eq:new-per-insertion`, `prop:carried-real`(i).
-/

public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.FullDressedLoopForm

variable {N k : ℕ} {G : GaugeGroup N} {C : CubeSystem}
  {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {d : κ → ℕ}
  {t : CoreTerm C G k} {u : CoreTerm C G (k + 1)} {Λ : ℝ}
  {F : FullDressedLoopForm t γ (d := d)} {A : FullDressedLoopForm u γ (d := d)}
  {S : Set (TermGroup C γ t.label.ord_le)} {c : DressedLoopConstants Λ}
  {bs : ℕ → DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  [Fintype κ] {π : ∀ i, UnitaryRep G (d i)}

/-- **Two of the deviation clauses of the flat successor** ([WL] `def:dressed-loop`(ii),
`prop:carried-real`(i), `prop:new-deviation`). Let `F` be a form of the order `k` in the strong
class, on a term without large-field regions, and `S` a set of its groups. Then the insertions of
the deviation species of `F.flatCarriedData A S` vanish at the reference data and satisfy
`eq:per-insertion` on the support of the later term.

Not concluded are `b_W ≥ 0` (`perInsertionCoeff_nonneg_flatCarriedData`), the comparison regions in
`Ω_{k+1}` and `eq:tail-clause`.

Assumed here: if `0 < k`, every field of the support of the later term has the background and the
outer variables of a field of the support of the term of `F` (`hlift`, expected from
`lem:background-averages`); and, for the groups made at the step `k + 1` in the template `A` which
embed, the vanishing at the reference data and `eq:per-insertion` (`hzero`, `hle`, expected from
`prop:new-deviation`). -/
theorem deviationBounds_flatCarriedData
    (hF : F.IsFullyDressed π c bs a hG) (hS : S ⊆ F.groups)
    (hℓ : t.label.NoLargeFields)
    (hlift : 0 < k → ∀ x, u.integrand x ≠ 0 → ∃ y, t.integrand y ≠ 0 ∧
      t.backgroundField y = u.backgroundField x ∧ t.outerVariables y = u.outerVariables x)
    (hzero : ∀ V ∈ A.madeGroups, V.Embeds → A.insertion V PairOn.trivial 0 = 0)
    (hle : ∀ x, u.integrand x ≠ 0 → ∀ V ∈ A.madeGroups, V.Embeds →
      ∀ p ∈ V.2.traversals C.M, Real.exp (A.θ V) * ‖A.insertionAt a hG x V‖ ≤
        A.perInsertionCoeff V * V.insertionDeviation p (u.backgroundField x)) :
    (F.flatCarriedData A S).DeviationBounds a hG := by
  refine deviationBounds_of_carried_and_made hF hℓ hlift (F.flatCarriedData_carries A hS)
    (fun V hVA hV ↦ ?_) fun x hx V hVA hV p hp ↦ ?_
  all_goals rw [F.flatCarriedData_madeGroups A S] at hVA
  · rw [F.flatCarriedData_insertion_of_mem_madeGroups A S V hVA]
    exact hzero V hVA hV.2.2
  · rw [DressedLoopForm.insertionAt, F.flatCarriedData_insertion_of_mem_madeGroups A S V hVA,
      F.flatCarriedData_θ_of_mem_madeGroups A S V hVA,
      F.flatCarriedData_perInsertionCoeff_of_mem_madeGroups A S V hVA]
    exact hle x hx V hVA hV.2.2 p hp

/-- **The coefficients `b_W` of the flat successor are nonnegative** ([WL] `def:dressed-loop`(ii))
for its deviation species. The old form `F` is in the strong class, on a term without large-field
regions, and `S` is a set of its groups.

Assumed here: `b_V ≥ 0` for the groups made at the step `k + 1` in the template `A` which embed
(`hb`, expected from the choice of `b_V` in `prop:new-deviation`). -/
theorem perInsertionCoeff_nonneg_flatCarriedData
    (hF : F.IsFullyDressed π c bs a hG) (hS : S ⊆ F.groups)
    (hℓ : t.label.NoLargeFields)
    (hb : ∀ V ∈ A.madeGroups, V.Embeds → 0 ≤ A.perInsertionCoeff V)
    {V : TermGroup C γ u.label.ord_le} (hV : (F.flatCarriedData A S).IsDeviationSpecies V) :
    0 ≤ (F.flatCarriedData A S).perInsertionCoeff V := by
  obtain hk | hk := lt_or_ge k ((V.1 : ℕ) + 1)
  · have hVA : V ∈ A.madeGroups := by
      rw [← F.flatCarriedData_madeGroups A S]
      exact (DressedLoopForm.mem_madeGroups _).2 ⟨hV.1, le_antisymm V.1.isLt hk⟩
    rw [F.flatCarriedData_perInsertionCoeff_of_mem_madeGroups A S V hVA]
    exact hb V hVA hV.2.2
  · obtain ⟨W, rfl⟩ := (TermGroup.mem_range_castLE (hk := t.label.ord_le) k.le_succ).2 hk
    exact (F.flatCarriedData_carries A hS).perInsertionCoeff_nonneg hF.isDressed hℓ hV

end CoreLean.WilsonLoop.FullDressedLoopForm
