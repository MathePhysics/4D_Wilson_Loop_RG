module

public import CoreLean.WilsonLoop.Core.DataBonds
public import CoreLean.WilsonLoop.Core.DensityExpansion
public import CoreLean.WilsonLoop.Core.LabelComponents
public import CoreLean.WilsonLoop.Core.RLabel
public import CoreLean.WilsonLoop.Core.StepComponents
public import CoreLean.WilsonLoop.Core.StepField

/-!
# The Haar distributed bonds of a component of the region of large fields

The step `j + 1` of the construction integrates the field `V^{out}_j` on the Haar distributed bonds
of `T^{(j)}` with no end in the new domain `Ω_{j+1}` (Core, `def:step-operation`,
`thm:step-identity`), and the measure `τ_X` of the component `X` of `Z_{j+1}` which such a bond
meets carries the Haar measure of the field on it (the product form read in the proof of
`lem:step-term`).  Nothing later changes these data or their law on the components which the
operations do not treat.  So in a term of the order `n` the data `V_j`, `j < n`, are Haar
distributed among the fields of `X` on the bonds of `T^{(j)}` which meet `X`, have an end in `Ω_j`
and none in `Ω_{j+1}`, and meet no relic region of the scale `j` (`Label.componentHaarBonds`).

This file defines these bonds and describes them for the label of a step and for the label of an
operation.

## Main definitions

* `Label.relicBondsAt`: the bonds of `T^{(j)}` which meet a relic region of the scale `j`.
* `Label.layerHaarBonds`: the bonds of `T^{(j)}` with an end in `Ω_j`, none in `Ω_{j+1}`, which meet
  no relic region of the scale `j` and meet a given set.
* `Label.componentHaarBonds`: these bonds, over the scales `j < n`, for a component `X` of `Z_n`.

## Main statements

* `Label.layerHaarBonds_step_of_lt`, `Label.layerHaarBonds_step_self`: the bonds of the label of a
  step: those of the old label below the scale `n`, and the bonds of `V^{out}_n` at the scale `n`.
* `Label.exists_mem_componentHaarBonds_of_mem_componentHaarBonds_step`: a bond of a component of
  the label of a step below the scale `n` is a bond of a component of `Z_n` in it.
* `Label.componentHaarBonds_rLabel_of_notMem_treated`: an operation does not change the bonds of an
  untreated component; `Label.componentHaarBonds_rLabel_of_mem_treated`: a treated component which
  stays a component of the new label (a component of the second class) has none.

## References

* Core, `def:density`(iv), `def:step-operation`, `thm:step-identity`, the proof of `lem:step-term`,
  `def:r-operation`, `thm:r-operation`(v), the relic regions after `def:label`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n)

/-! ### The bonds -/

/-- **The bonds of `T^{(j)}` which meet a relic region of the scale `j`** (Core, the relic regions
after `def:label`).  At the order of the label these are `Label.relicBonds`
(`Label.relicBondsAt_self`). -/
def relicBondsAt (j : ℕ) (hj : j ≤ C.k) : Finset (Fin 4 × Site (C.cellNum j)) :=
  (ℓ.relicsAt j).biUnion fun r ↦ C.bondsMeeting j hj r.2

variable {ℓ} in
theorem mem_relicBondsAt {j : ℕ} {hj : j ≤ C.k} {b : Fin 4 × Site (C.cellNum j)} :
    b ∈ ℓ.relicBondsAt j hj ↔ ∃ r ∈ ℓ.relics, r.1 = j ∧ b ∈ C.bondsMeeting j hj r.2 := by
  simp [relicBondsAt, and_assoc]

theorem relicBondsAt_self : ℓ.relicBondsAt n ℓ.ord_le = ℓ.relicBonds :=
  rfl

/-- **The Haar distributed bonds of `T^{(j)}` which meet a set `S`** (Core, `def:density`(iv),
`def:step-operation`): the bonds with an end in `Ω_j` and none in `Ω_{j+1}`, which meet no relic
region of the scale `j`, and which meet `S`.  These are the bonds of the field `V^{out}_j` of the
step `j + 1` (`Label.stepOutBonds`) which meet `S`, read in the label of the order `n > j`. -/
def layerHaarBonds (j : ℕ) (hj : j ≤ C.k) (S : Finset (Site C.size)) :
    Finset (Fin 4 × Site (C.cellNum j)) :=
  ((C.bondsMeeting j hj (ℓ.Ω j) \ C.bondsMeeting j hj (ℓ.Ω (j + 1))) \ ℓ.relicBondsAt j hj) ∩
    C.bondsMeeting j hj S

variable {ℓ} in
theorem mem_layerHaarBonds {j : ℕ} {hj : j ≤ C.k} {S : Finset (Site C.size)}
    {b : Fin 4 × Site (C.cellNum j)} :
    b ∈ ℓ.layerHaarBonds j hj S ↔ b ∈ C.bondsMeeting j hj (ℓ.Ω j) ∧
      b ∉ C.bondsMeeting j hj (ℓ.Ω (j + 1)) ∧ b ∉ ℓ.relicBondsAt j hj ∧
        b ∈ C.bondsMeeting j hj S := by
  simp [layerHaarBonds, and_assoc]

/-- **The Haar distributed bonds of a component `X` of `Z_n`** (Core, `def:density`(iv),
`def:step-operation`, the product form read in the proof of `lem:step-term`): the bonds `(j, b)`
with `j < n` of `Label.layerHaarBonds` which meet `X`.  The steps put the Haar measure of the data
on these bonds into the measure `τ_X` of the component, and the operations keep it there. -/
def componentHaarBonds (X : Finset (C.pi n ℓ.ord_le).Idx) : Finset C.toScales.Bond :=
  (range n).sigma fun j ↦
    if hj : j ≤ C.k then ℓ.layerHaarBonds j hj ((C.pi n ℓ.ord_le).unionSites X) else ∅

variable {ℓ}

theorem mem_componentHaarBonds {X : Finset (C.pi n ℓ.ord_le).Idx} {b : C.toScales.Bond} :
    b ∈ ℓ.componentHaarBonds X ↔
      ∃ h : b.1 < n, b.2 ∈ ℓ.layerHaarBonds b.1 (h.le.trans ℓ.ord_le)
        ((C.pi n ℓ.ord_le).unionSites X) := by
  obtain ⟨j, b⟩ := b
  simp only [componentHaarBonds, mem_sigma, mem_range]
  constructor <;> rintro ⟨h, hb⟩ <;> exact ⟨h, by simpa [h.le.trans ℓ.ord_le] using hb⟩

theorem fst_lt_of_mem_componentHaarBonds {X : Finset (C.pi n ℓ.ord_le).Idx} {b : C.toScales.Bond}
    (hb : b ∈ ℓ.componentHaarBonds X) : b.1 < n :=
  (mem_componentHaarBonds.1 hb).1

/-- A label of the order `0` has no Haar distributed bonds. -/
@[simp]
theorem componentHaarBonds_zero (ℓ : Label C 0) (X : Finset (C.pi 0 ℓ.ord_le).Idx) :
    ℓ.componentHaarBonds X = ∅ := by
  simp [componentHaarBonds]

/-- A bond with no end in a set has both ends in its complement. -/
theorem _root_.CoreLean.WilsonLoop.Scales.mem_bondsMeeting_compl_of_notMem {S : Scales} {j : ℕ}
    {hj : j ≤ S.k} {Ω : Finset (Site S.size)} {b : Fin 4 × Site (S.cellNum j)}
    (hb : b ∉ S.bondsMeeting j hj Ω) : b ∈ S.bondsMeeting j hj Ωᶜ := by
  rw [Scales.mem_bondsMeeting, not_or] at hb
  exact Scales.mem_bondsMeeting.2 (.inl (mem_compl.2 hb.1))

/-- **A Haar distributed bond below the order has both ends in `Z_n`**: it has no end in
`Ω_{j+1} ⊇ Λ_n`. -/
theorem mem_bondsMeeting_Z_of_mem_layerHaarBonds {j : ℕ} (hjn : j < n) {S : Finset (Site C.size)}
    {b : Fin 4 × Site (C.cellNum j)} (hb : b ∈ ℓ.layerHaarBonds j (hjn.le.trans ℓ.ord_le) S) :
    b ∈ C.bondsMeeting j (hjn.le.trans ℓ.ord_le) (ℓ.Z n) := by
  refine Scales.bondsMeeting_mono (compl_subset_compl.2 ?_)
    (Scales.mem_bondsMeeting_compl_of_notMem (mem_layerHaarBonds.1 hb).2.1)
  exact (ℓ.Λ_subset_Ω n).trans (ℓ.toDomainSeq.Ω_anti (by omega))

/-! ### The label of a step -/

section Step

variable {hk : n < C.k} (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1))

/-- **Below the scale `n` a step does not change the Haar distributed bonds**: the domains
`Ω_j`, `j ≤ n`, and the relic regions are those of the old label. -/
theorem layerHaarBonds_step_of_lt {j : ℕ} (hjn : j < n) (hj : j ≤ C.k)
    (S : Finset (Site C.size)) :
    (ℓ.step σ hLR).layerHaarBonds j hj S = ℓ.layerHaarBonds j hj S := by
  rw [layerHaarBonds, layerHaarBonds, step_Ω_of_ne _ _ (by omega), step_Ω_of_ne _ _ (by omega)]
  rfl

/-- **At the scale `n` the Haar distributed bonds of the label of a step are the bonds of
`V^{out}_n`** (Core, `thm:step-identity`, `Label.stepOutBonds`) which meet the set. -/
theorem layerHaarBonds_step_self (S : Finset (Site C.size)) :
    (ℓ.step σ hLR).layerHaarBonds n hk.le S =
      ℓ.stepOutBonds σ.region ∩ C.bondsMeeting n hk.le S := by
  rw [layerHaarBonds, step_Ω_succ, step_Ω_of_ne _ _ (by omega), stepOutBonds, haarBonds,
    sdiff_right_comm]
  rfl

/-- **A Haar distributed bond of a component `X` of `Z_{n+1}` below the scale `n` is one of a
component `Y` of `Z_n` in `X`.** -/
theorem exists_mem_componentHaarBonds_of_mem_componentHaarBonds_step
    {X : Finset (C.pi (n + 1) hk).Idx} (hX : X ∈ (ℓ.step σ hLR).largeComponents)
    {b : C.toScales.Bond} (hb : b ∈ (ℓ.step σ hLR).componentHaarBonds X) (hbn : b.1 < n) :
    ∃ Y ∈ ℓ.largeComponents, (C.pi n ℓ.ord_le).unionSites Y ⊆ (C.pi (n + 1) hk).unionSites X ∧
      b ∈ ℓ.componentHaarBonds Y := by
  obtain ⟨h, hb⟩ := mem_componentHaarBonds.1 hb
  rw [layerHaarBonds_step_of_lt _ _ hbn] at hb
  obtain ⟨Y, hY, hbY⟩ := exists_mem_largeComponents_of_mem_bondsMeeting_Z
    (mem_bondsMeeting_Z_of_mem_layerHaarBonds hbn hb)
  obtain ⟨X', ⟨hX', hYX'⟩, -⟩ := existsUnique_mem_largeComponents_step σ hLR hY
  have hXX' : X' = X := eq_of_mem_bondsMeeting_largeComponents (ℓ := ℓ.step σ hLR) h.le hX' hX
    (Scales.bondsMeeting_mono hYX' hbY) (mem_layerHaarBonds.1 hb).2.2.2
  subst hXX'
  refine ⟨Y, hY, hYX', mem_componentHaarBonds.2 ⟨hbn, ?_⟩⟩
  have := mem_layerHaarBonds.1 hb
  exact mem_layerHaarBonds.2 ⟨this.1, this.2.1, this.2.2.1, hbY⟩

/-- **A Haar distributed bond of a component `Y` of `Z_n` is one of the component of `Z_{n+1}` which
contains `Y`.** -/
theorem mem_componentHaarBonds_step_of_subset {Y : Finset (C.pi n ℓ.ord_le).Idx}
    {X : Finset (C.pi (n + 1) hk).Idx}
    (hYX : (C.pi n ℓ.ord_le).unionSites Y ⊆ (C.pi (n + 1) hk).unionSites X)
    {b : C.toScales.Bond} (hb : b ∈ ℓ.componentHaarBonds Y) :
    b ∈ (ℓ.step σ hLR).componentHaarBonds X := by
  obtain ⟨h, hb⟩ := mem_componentHaarBonds.1 hb
  refine mem_componentHaarBonds.2 ⟨h.trans n.lt_succ_self, ?_⟩
  rw [layerHaarBonds_step_of_lt _ _ h]
  have := mem_layerHaarBonds.1 hb
  exact mem_layerHaarBonds.2 ⟨this.1, this.2.1, this.2.2.1, Scales.bondsMeeting_mono hYX this.2.2.2⟩

end Step

/-! ### The label of an operation -/

section Operation

variable (ρ : ℓ.RChoice) (hLR : 27 < C.L * C.R n)

/-- **A bond of the scale `j ≤ n` which meets a component outside `𝒳` does not meet `𝒵`.** -/
theorem notMem_bondsMeeting_region {j : ℕ} (hjn : j ≤ n) {Y : Finset (C.pi n ℓ.ord_le).Idx}
    (hY : Y ∈ ℓ.largeComponents) (hYt : Y ∉ ρ.treated) {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ C.bondsMeeting j (hjn.trans ℓ.ord_le) ((C.pi n ℓ.ord_le).unionSites Y)) :
    b ∉ C.bondsMeeting j (hjn.trans ℓ.ord_le) ρ.region := by
  intro hb'
  have hsub : ρ.region ⊆ ℓ.Z n := fun x hx ↦ by
    obtain ⟨X, hX, hxX⟩ := ρ.mem_region.1 hx
    exact unionSites_subset_Z_of_mem_largeComponents (ρ.treated_subset hX) hxX
  obtain ⟨x, hxY, hx⟩ :=
    not_disjoint_iff.1 (not_disjoint_unionSites_of_mem_bondsMeeting hjn hY hsub hb hb')
  obtain ⟨X, hX, hxX⟩ := ρ.mem_region.1 hx
  exact hYt (eq_of_mem_unionSites_of_mem_largeComponents hY (ρ.treated_subset hX) hxY hxX ▸ hX)

/-- **An operation does not change the Haar distributed bonds of an untreated component**: the bonds
which meet it do not meet `𝒵`, by which the domains grow and in which the relic regions which the
operation drops lie. -/
theorem componentHaarBonds_rLabel_of_notMem_treated {Y : Finset (C.pi n ℓ.ord_le).Idx}
    (hY : Y ∈ ℓ.largeComponents) (hYt : Y ∉ ρ.treated) :
    (ℓ.rLabel ρ hLR).componentHaarBonds Y = ℓ.componentHaarBonds Y := by
  ext ⟨j, b⟩
  simp only [mem_componentHaarBonds, mem_layerHaarBonds]
  refine exists_congr fun hjn ↦ ?_
  by_cases hbY : b ∈ C.bondsMeeting j (hjn.le.trans ℓ.ord_le) ((C.pi n ℓ.ord_le).unionSites Y)
  swap
  · simp only [hbY, and_false]
  have hb := ℓ.notMem_bondsMeeting_region ρ hjn.le hY hYt hbY
  have hrelic : b ∈ (ℓ.rLabel ρ hLR).relicBondsAt j (hjn.le.trans ℓ.ord_le) ↔
      b ∈ ℓ.relicBondsAt j (hjn.le.trans ℓ.ord_le) := by
    simp only [mem_relicBondsAt, mem_rLabel_relics]
    constructor
    · rintro ⟨r, hr, hrj, hbr⟩
      rcases hr with ⟨X, -, rfl⟩ | hr
      · exact absurd hrj hjn.ne'
      · exact ⟨r, hr.1, hrj, hbr⟩
    · rintro ⟨r, hr, hrj, hbr⟩
      exact ⟨r, .inr ⟨hr, fun h ↦ hb (Scales.bondsMeeting_mono h hbr)⟩, hrj, hbr⟩
  rw [rLabel_Ω_of_le _ _ hjn.le, rLabel_Ω_of_le _ _ hjn, Scales.bondsMeeting_union,
    Scales.bondsMeeting_union, mem_union, mem_union, hrelic, or_iff_left hb, or_iff_left hb]

/-- **A treated component which stays a component of the new label has no Haar distributed bonds**:
it lies in `𝒵 ⊆ Ω_{j+1}` for `j < n`. -/
theorem componentHaarBonds_rLabel_of_mem_treated {Y : Finset (C.pi n ℓ.ord_le).Idx}
    (hYt : Y ∈ ρ.treated) : (ℓ.rLabel ρ hLR).componentHaarBonds Y = ∅ := by
  refine eq_empty_of_forall_notMem fun b hb ↦ ?_
  obtain ⟨hjn, hb⟩ := mem_componentHaarBonds.1 hb
  refine (mem_layerHaarBonds.1 hb).2.1 (Scales.bondsMeeting_mono ?_ (mem_layerHaarBonds.1 hb).2.2.2)
  rw [rLabel_Ω_of_le _ _ hjn]
  exact (unionSites_subset_treatedRegion hYt).trans subset_union_right

end Operation

end Label

end WilsonLoop

end CoreLean
