module

public import CoreLean.WilsonLoop.Core.LabelComponents
public import CoreLean.WilsonLoop.Core.StepOuterFactors

/-!
# The components of the region of large fields after a step — `def:density`(iv), `lem:step-term`

After a step the fields of a term (Core `lem:step-term`, `Continuum Limit Drafts/BALABAN_CORE.tex`)
are those of the components of `Z_n`, the field `V^{out}_n` on the Haar distributed bonds with no
end in `Ω_{n+1}`, the field `W` on `𝖼(Ω_{n+1})` and the outer variable `A'^{out}`.  This file proves
the geometry with which these fields are attached to the connected components of the region
`Z_{n+1}` of large fields, as `def:density`(iv) asks for a term of the order `n + 1`.

## Main statements

For the label `ℓ_{n+1}` of a step:

* `Label.haarBonds_step`: its Haar distributed bonds are `𝖼(Ω_{n+1})`, the bonds of `W`;
* `Label.densityTestRegion_step`: the region tested by `χ_{n+1}` after a step is `Ω_{n+1}`;
* `Label.step_Z_of_ne`, `Label.step_largeCubes_of_ne`: a step keeps the regions `Z_j` of large
  fields, and their cubes, for `j ≠ n + 1`;
* `Label.existsUnique_mem_largeComponents_step`: a component of `Z_n` lies in exactly one component
  of `Z_{n+1}`;
* `Label.mem_bondsWithin_Z_step_of_notMem_stepBonds`: a bond with no end in `Ω_{n+1}`, for instance
  a bond of `V^{out}_n`, has both ends in `Z_{n+1}`;
* `Label.mem_bondsMeeting_Z_step_of_mem_outerBonds`: a bond of `A'^{out}`, the variable on the outer
  bonds of a union `Λ`, has an end in `Z_{n+1}`, for `Λ ⊇ Λ_{n+1}`.

For the average `M(V_n)` (`lem:average`(ii)):

* `stepAverage_apply_congr_of_mem_bondsWithin`: at a bond with both ends in a union `W` of cells it
  reads `V_n` on the bonds with both ends in `W` only;
* `HistoryTests.stepAverage_apply_congr_of_mem_largeComponents_step`: at a bond of `T^{(n+1)}`
  which meets a component `X` of `Z_{n+1}` and is not Haar distributed, it reads `V_n` on the bonds
  with both ends in `X \ Ω_{n+1}` only.

## Implementation notes

`mem_bondsMeeting_Z_step_of_mem_outerBonds` is about the outer bonds of a union `Λ` which contains
the region `Λ_{n+1}` of the choice.  The new terms (`CoreTerm.stepTermField`) take the outer bonds
of a union `Λ` and the label of `StepChoice.ofCascade Ω 𝖱 Λ`.  The terms of a density after a step
are indexed by the regions `Λ` of the cascade (`Label.StepTermIndex`), and there the two agree:
the region of the choice is `Λ` (`Label.StepTermIndex.newΛ_choice`).

`stepAverage_apply_congr_of_mem_bondsWithin` is the companion of
`stepAverage_apply_congr_of_notMem_bondsMeeting` of `Core/LocalAverages.lean`, a file which most of
the library imports; it is kept here with its user.

## References

* Core, `def:density`(iv), `def:step-regions`, `def:step-operation`, `lem:step-term`,
  `lem:average`(ii).
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

open CubeGrid

/-! ### The label of a step -/

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {hk : n < C.k} (σ : ℓ.StepChoice hk)
  (hLR : 27 < 8 * C.L * C.R (n + 1))

/-- **The label of a step has no relic region of its own order**: its relic regions are those of the
old label, of the scales at most `n`. -/
theorem relicsAt_step : (ℓ.step σ hLR).relicsAt (n + 1) = ∅ :=
  filter_eq_empty_iff.2 fun r hr hr' ↦ by have := (ℓ.relic_scale r hr).2; omega

/-- **The Haar distributed bonds of the label of a step are `𝖼(Ω_{n+1})`** (Core, `def:density`(iv)
for the new term of `lem:step-term`): the bonds of `T^{(n+1)}` with an end in `Ω_{n+1}`, on which
the block field of the new term is the field `W`. -/
theorem haarBonds_step :
    (ℓ.step σ hLR).haarBonds = (ℓ.stepCoordinateSets hLR σ.region).coarse := by
  rw [haarBonds_eq_innerBonds _ (relicsAt_step σ hLR), innerBonds, step_Ω_succ,
    coarse_stepCoordinateSets]

variable (ℓ) in
/-- **The region of the test function of a label formed by a step is `Ω_{n+1}`** (Core,
`def:density`): it has no relic region of the order `n + 1` (`relicsAt_step`). -/
theorem densityTestRegion_step :
    (ℓ.step σ hLR).densityTestRegion = (C.r (n + 1) hk).unionSites σ.region := by
  rw [densityTestRegion_eq_Ω _ (relicsAt_step σ hLR), step_Ω_succ]

/-- **A step changes the region of large fields only at its new order**: `Z_j` of the new label is
that of the old one for `j ≠ n + 1`.

This belongs in `Core/StepRegions.lean`, next to `Label.step_Λ_of_ne`; it is kept here because of
the downstream count of that file. -/
theorem step_Z_of_ne {j : ℕ} (hj : j ≠ n + 1) : (ℓ.step σ hLR).Z j = ℓ.Z j := by
  rw [Z, Z, step_Λ_of_ne _ _ hj]

/-- **A step changes the large cubes only at its new order**: the cubes of `π_j` in `Z_j` of the
new label are those of the old one for `j ≠ n + 1` (`step_Z_of_ne`). -/
theorem step_largeCubes_of_ne {j : ℕ} (hj : j ≤ C.k) (hjn : j ≠ n + 1) :
    (ℓ.step σ hLR).largeCubes j hj = ℓ.largeCubes j hj := by
  rw [largeCubes, largeCubes, step_Z_of_ne σ hLR hjn]

/-- `Z_n ⊆ Z_{n+1}` (Core, `def:step-regions`). -/
theorem Z_subset_Z_step : ℓ.Z n ⊆ (ℓ.step σ hLR).Z (n + 1) :=
  step_Z_of_ne σ hLR n.lt_succ_self.ne ▸ (ℓ.step σ hLR).Z_mono n.le_succ

/-- **A component of `Z_n` lies in exactly one component of `Z_{n+1}`** (Core, `def:density`(iv) for
the new term of `lem:step-term`): it is touch-connected and lies in `Z_{n+1}`
(`existsUnique_mem_largeComponents_of_isTouchConn`). -/
theorem existsUnique_mem_largeComponents_step {Y : Finset (C.pi n ℓ.ord_le).Idx}
    (hY : Y ∈ ℓ.largeComponents) :
    ∃! X, X ∈ (ℓ.step σ hLR).largeComponents ∧
      (C.pi n ℓ.ord_le).unionSites Y ⊆ (C.pi (n + 1) hk).unionSites X :=
  existsUnique_mem_largeComponents_of_isTouchConn (ℓ := ℓ.step σ hLR)
    (C.grid_side_dvd _ _ (by omega))
    (isTouchConn_of_mem_largeComponents hY)
    ((unionSites_subset_Z_of_mem_largeComponents hY).trans (Z_subset_Z_step σ hLR))

/-- **A bond of `T^{(n)}` with no end in `Ω_{n+1}` has both ends in `Z_{n+1}`**, in particular a
bond of the field `V^{out}_n` (`Label.stepOutBonds`). -/
theorem mem_bondsWithin_Z_step_of_notMem_stepBonds {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∉ C.stepBonds hk σ.region) :
    b ∈ C.bondsWithin n hk.le ((ℓ.step σ hLR).Z (n + 1)) :=
  mem_bondsWithin_Z_of_notMem_bondsMeeting_Ω (n + 1) ((step_Ω_succ σ hLR).symm ▸ hb)

/-- **A bond of the outer variable `A'^{out}` has an end in `Z_{n+1}`** (Core,
`def:step-operation`): the bonds of `𝖡^out = 𝖻^*(Ω_{n+1}) \ 𝖻^*(Λ)` do not have both ends in `Λ`,
hence not in `Λ_{n+1} ⊆ Λ`.  In the Core `Λ = Λ_{n+1}`, and so it is at every index of the new terms
(`Label.StepTermIndex.newΛ_choice`).  Without `Λ_{n+1} ⊆ Λ` it fails: the region `Λ_{n+1}` of the
choice can be the torus, and then `Z_{n+1} = ∅`. -/
theorem mem_bondsMeeting_Z_step_of_mem_outerBonds {Λ : Finset (C.r (n + 1) hk).Idx}
    (hΛ : σ.newΛ ⊆ Λ) {b : Fin 4 × Site (C.cellNum n)}
    (hb : C.unitBond n hk b ∈ σ.outerBonds Λ) :
    b ∈ C.bondsMeeting n hk.le ((ℓ.step σ hLR).Z (n + 1)) := by
  have h := (Scales.mem_unitStarBondsOut.1 hb).2
  rw [Scales.mem_bondsWithin, not_and_or] at h
  rw [Scales.mem_bondsMeeting, Z, step_Λ_succ, mem_compl, mem_compl]
  exact h.imp (fun h h' ↦ h (unionSites_mono hΛ h')) fun h h' ↦ h (unionSites_mono hΛ h')

end Label

/-! ### The average at the bonds of a component -/

section Average

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The average `M` at the bonds within a union of cells reads the field on the bonds within it
only** (Core, `lem:average`(ii)): for a union `W` of cells of `T^{(i+1)}`, the averages at a bond
with both ends in `W` of two fields of `T^{(i)}` which agree at the bonds with both ends in `W` are
equal (`stepAverage_apply_congr`; for the bonds with no end in a union see
`stepAverage_apply_congr_of_notMem_bondsMeeting`). -/
theorem stepAverage_apply_congr_of_mem_bondsWithin {S : Scales} {r : ℝ} (hr : G.IsLogRadius r)
    {W : Finset (Site S.size)} {i : ℕ} (hi : i + 1 ≤ S.k) (hW : (S.cells (i + 1) hi).IsUnion W)
    {V V' : GField G (S.cellNum i)}
    (h : ∀ b ∈ S.bondsWithin i (Nat.le_of_succ_le hi) W, V b.1 b.2 = V' b.1 b.2)
    {b : Fin 4 × Site (S.cellNum (i + 1))} (hb : b ∈ S.bondsWithin (i + 1) hi W) :
    stepAverage S hr i hi V b.1 b.2 = stepAverage S hr i hi V' b.1 b.2 := by
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
  refine stepAverage_apply_congr hr hi hW le_rfl h₁ h₂ fun c hc ↦ congrArg Subtype.val (h c ?_)
  rw [mem_bondsIn, mem_pointsIn, mem_pointsIn] at hc
  exact Scales.mem_bondsWithin.2 hc

variable {C : CubeSystem} (H : HistoryTests C G) {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
  (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1))

/-- **On the bonds of a component `X` of `Z_{n+1}` the average `M(V_n)` reads `V_n` in `X` only**
(Core, `def:density`(iv) for the new term of `lem:step-term`, by the locality `lem:average`(ii)): at
a bond of `T^{(n+1)}` which meets `X` and is not Haar distributed, that is
(`Label.haarBonds_step`) has no end in `Ω_{n+1}`, the averages of two fields of `T^{(n)}` which
agree on the bonds with both ends in `X \ Ω_{n+1}` are equal.  Both ends of the bond lie in `X`, a
union of cells, and off `Ω_{n+1}`. -/
theorem HistoryTests.stepAverage_apply_congr_of_mem_largeComponents_step
    {X : Finset (C.pi (n + 1) hk).Idx} (hX : X ∈ (ℓ.step σ hLR).largeComponents)
    {V V' : GField G (C.cellNum n)}
    (h : ∀ b ∈ C.bondsWithin n hk.le
      ((C.pi (n + 1) hk).unionSites X \ (C.r (n + 1) hk).unionSites σ.region),
      V b.1 b.2 = V' b.1 b.2) {b : Fin 4 × Site (C.cellNum (n + 1))}
    (hbX : b ∈ C.bondsMeeting (n + 1) hk ((C.pi (n + 1) hk).unionSites X))
    (hb : b ∉ (ℓ.step σ hLR).haarBonds) :
    stepAverage C.toScales H.cubeTest.hr n hk V b.1 b.2 =
      stepAverage C.toScales H.cubeTest.hr n hk V' b.1 b.2 := by
  rw [Label.haarBonds_eq_innerBonds _ (Label.relicsAt_step σ hLR)] at hb
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1
    (Label.mem_bondsWithin_unionSites_of_mem_largeComponents le_rfl hX
      (Label.mem_bondsWithin_Z_of_notMem_bondsMeeting_Ω _ hb) hbX)
  rw [Label.innerBonds, Label.step_Ω_succ, Scales.mem_bondsMeeting, not_or] at hb
  exact stepAverage_apply_congr_of_mem_bondsWithin H.cubeTest.hr hk
    (((isUnion_unionSites X).of_dvd (C.grid_side_dvd _ _ (by omega))).sdiff
      ((isUnion_unionSites _).of_dvd (C.grid_side_dvd _ _ (by omega)))) h
    (Scales.mem_bondsWithin.2 ⟨mem_sdiff.2 ⟨h₁, hb.1⟩, mem_sdiff.2 ⟨h₂, hb.2⟩⟩)

end Average

end WilsonLoop

end CoreLean
