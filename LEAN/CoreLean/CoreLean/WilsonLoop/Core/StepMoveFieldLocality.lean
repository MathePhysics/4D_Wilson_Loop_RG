module

public import CoreLean.WilsonLoop.Core.StepMoveField
public import CoreLean.WilsonLoop.Core.UnitAverageLocality
public import CoreLean.WilsonLoop.Core.StageLocality

@[expose] public section

/-!
# The locality of the field `B'(A)` of a fluctuation and of the field `eq:step-field`

The field `B' = g_nCA - hD̃(g_nCA)` of a fluctuation `A` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `eq:step-field`, `eq:fluctuation-coordinates`) is local:
`B'(b) = g_nA(b)` unless `b` is the central bond `b_0(c)` of a bond `c` of `𝖼(Ω_{n+1})`, and there
`B'(b)` reads the fluctuation and the reference field `V^{ref}_W` on the bonds of the two blocks of
`c` only ([WL] `sec:localisation-expansion`, "The step from order zero"; Core `def:unit-average`,
`lem:unit-maps`(i), (iii)).  The two blocks of `c` are the cells of `T^{(n+1)}` of the ends of `c`,
so that, for a union `Y` of cells of `T^{(n+1)}`, `B'` on the bonds of `T^{(n)}` within `Y` is a
function of the fluctuation and of the reference field on the bonds within `Y`.  This is the
locality used for the variables `B'` of the components of the localisation expansion ([WL],
`sec:localisation-expansion`, and the proof of the locality of the groups made by a step: "the
variables `B'`, which the maps of Core, Definition `def:unit-average`, form from the field on the
bonds of the components").

## Main statements

* `Scales.parent_eq_or_of_blockPair`, `Scales.centre_mem_of_blockPair`,
  `Scales.unitBond_symm_mem_bondsWithin_of_blockPair`: a point of `T^{(n)}` in the two blocks of a
  bond `c` of `T^{(n+1)}` lies in the cell of `c_-` or of `c_+`; so, for a union `Y` of cells of
  `T^{(n+1)}`, the bonds of the two blocks of a bond within `Y` lie within `Y`.
* `Scales.centre_centralBondAt_mem_iff`, `Scales.centralBondAt_mem_bondsWithin_iff`,
  `Scales.centralBondAt_mem_bondsMeeting_iff`: `b_0(c)` lies within (meets) `Y` iff `c` does;
  `Scales.mem_bondsWithin_compl`: the bonds within `Yᶜ` are those which do not meet `Y`.
* `HistoryTests.stepMoveField_apply_congr_of_centralBondAt`: at the central bond `b_0(c)`, `B'`
  reads the fluctuation and the reference field on the bonds of the two blocks of `c` only.
* `HistoryTests.stepMoveField_apply_congr`: two fluctuations which agree at the bonds within `Y`,
  and two reference fields which agree there, give fields `B'` which agree at the bonds within
  `Y`.
* `HistoryTests.stepField_apply_congr`: the same for the field `eq:step-field`.
* `HistoryTests.BoundaryChangeStep.moveField_apply_congr`,
  `HistoryTests.BoundaryChangeStep.stepField_apply_congr`: at the data of a step.

## Implementation notes

* **The reference field.**  `B'` reads the reference field `V^{ref}_W` (`stepReference`): the field
  `V^{(n)}_W` on `𝖻(Ω_{n+1})` and `V^{out}_n` off it.  The field `V^{(n)}_W` is the average of a
  minimal configuration, which depends on `W` and on `V^{out}_n` everywhere; the hypotheses are
  stated on the reference field, at the bonds within `Y`.
* **The read set.**  At the central bond `b_0(c)` the sources say "the bonds of the two blocks of
  `c`", which is `stepMoveField_apply_congr_of_centralBondAt` (and `linearisedForm_apply_congr`
  on the unit lattice, `Core/UnitAverageLocality.lean`).  For the fields on a region the
  statements are on the unions `Y` of cells of `T^{(n+1)}`, which contain the two blocks of each
  bond of `T^{(n+1)}` within them.

## References

* Core, `eq:step-field`, `eq:fluctuation-coordinates`, `def:unit-average`, `lem:unit-maps`,
  `prop:unit-linearising`, `def:step-setting`(ii).
* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `sec:localisation-expansion`.
-/

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ}

/-! ### The two blocks of a bond of `T^{(n+1)}` and the cells of `T^{(n+1)}` -/

namespace Scales

variable {S : Scales} {n : ℕ} {hn : n + 1 ≤ S.k}

/-- **A point of `T^{(n)}` in the two blocks `B^1(c_-) ∪ B^1(c_+)` of a bond `c` of `T^{(n+1)}`
lies in the cell of `c_-` or of `c_+`** (`blockIdx_of_blockPair`). -/
theorem parent_eq_or_of_blockPair {c : Fin 4 × Site (S.cellNum (n + 1))} {x : Site (S.cellNum n)}
    (hx : blockPair S.L c.1 c.2 (x.cast (S.L_mul_cellNum_succ (by omega)).symm)) :
    parent (S.cells n (by omega)) (S.cells (n + 1) hn) x = c.2 ∨
      parent (S.cells n (by omega)) (S.cells (n + 1) hn) x = c.2 + unit _ c.1 := by
  have e := S.L_mul_cellNum_succ (j := n) (by omega)
  have hpx (σ : Fin 4) : parent (S.cells n (by omega)) (S.cells (n + 1) hn) x σ =
      blockIdx S.L (S.cellNum (n + 1)) (x.cast e.symm σ) := by
    rw [parent_cells_apply, ← blockIdx_cast_apply e (x.cast e.symm), Site.cast_symm_cast]
  rcases blockIdx_of_blockPair S.odd_L hx with h | h
  · exact Or.inl (funext fun σ ↦ (hpx σ).trans (h σ))
  · exact Or.inr (funext fun σ ↦ (hpx σ).trans (h σ))

/-- **The points of `T^{(n)}` of the two blocks of a bond within a union `Y` of cells of
`T^{(n+1)}` lie in `Y`**: they lie in the cells of the ends of the bond
(`parent_eq_or_of_blockPair`). -/
theorem centre_mem_of_blockPair {Y : Finset (Site S.size)} (hY : (S.cells (n + 1) hn).IsUnion Y)
    {c : Fin 4 × Site (S.cellNum (n + 1))} (hc : c ∈ S.bondsWithin (n + 1) hn Y)
    {x : Site (S.cellNum n)}
    (hx : blockPair S.L c.1 c.2 (x.cast (S.L_mul_cellNum_succ (by omega)).symm)) :
    (S.cells n (by omega)).centre x ∈ Y := by
  have hdvd := S.cells_side_dvd_cells (m := n) (n := n + 1) (by omega) hn n.le_succ
  refine (hY.centre_mem_iff_centre_parent_mem hdvd x).2 ?_
  rcases parent_eq_or_of_blockPair hx with h | h <;> rw [h]
  exacts [(mem_bondsWithin.1 hc).1, (mem_bondsWithin.1 hc).2]

/-- **The ends of the central bond `b_0(c)` lie in a union `Y` of cells of `T^{(n+1)}` iff those of
`c` do** (Core, `def:step-setting`(ii): `b_0(c)` joins `B^1(c_-)` to `B^1(c_+)`): its ends lie in
the blocks of order one of the ends of `c` (`parent_centralBondAt`,
`parent_centralBondAt_add_unit`). -/
theorem centre_centralBondAt_mem_iff {Y : Finset (Site S.size)}
    (hY : (S.cells (n + 1) hn).IsUnion Y) (c : Fin 4 × Site (S.cellNum (n + 1))) :
    ((S.cells n (by omega)).centre (S.centralBondAt n hn c).2 ∈ Y ↔
        (S.cells (n + 1) hn).centre c.2 ∈ Y) ∧
      ((S.cells n (by omega)).centre
          ((S.centralBondAt n hn c).2 + unit _ (S.centralBondAt n hn c).1) ∈ Y ↔
        (S.cells (n + 1) hn).centre (c.2 + unit _ c.1) ∈ Y) := by
  have hdvd := S.cells_side_dvd_cells (m := n) (n := n + 1) (by omega) hn n.le_succ
  exact ⟨parent_centralBondAt (hn := hn) c ▸ hY.centre_mem_iff_centre_parent_mem hdvd _,
    parent_centralBondAt_add_unit (hn := hn) c ▸ hY.centre_mem_iff_centre_parent_mem hdvd _⟩

/-- **The central bond `b_0(c)` lies within a union `Y` of cells of `T^{(n+1)}` iff `c` does**
(`centre_centralBondAt_mem_iff`). -/
theorem centralBondAt_mem_bondsWithin_iff {Y : Finset (Site S.size)}
    (hY : (S.cells (n + 1) hn).IsUnion Y) {c : Fin 4 × Site (S.cellNum (n + 1))} :
    S.centralBondAt n hn c ∈ S.bondsWithin n (by omega) Y ↔ c ∈ S.bondsWithin (n + 1) hn Y := by
  rw [mem_bondsWithin, mem_bondsWithin]
  exact and_congr (centre_centralBondAt_mem_iff hY c).1 (centre_centralBondAt_mem_iff hY c).2

/-- **The central bond `b_0(c)` meets a union `Y` of cells of `T^{(n+1)}` iff `c` does**
(`centre_centralBondAt_mem_iff`). -/
theorem centralBondAt_mem_bondsMeeting_iff {Y : Finset (Site S.size)}
    (hY : (S.cells (n + 1) hn).IsUnion Y) {c : Fin 4 × Site (S.cellNum (n + 1))} :
    S.centralBondAt n hn c ∈ S.bondsMeeting n (by omega) Y ↔ c ∈ S.bondsMeeting (n + 1) hn Y := by
  rw [mem_bondsMeeting, mem_bondsMeeting]
  exact or_congr (centre_centralBondAt_mem_iff hY c).1 (centre_centralBondAt_mem_iff hY c).2

/-- **The bonds of the two blocks of a bond within a union `Y` of cells of `T^{(n+1)}` lie within
`Y`**, as bonds of the unit lattice of `T^{(n+1)}` read on `T^{(n)}` (`centre_mem_of_blockPair`). -/
theorem unitBond_symm_mem_bondsWithin_of_blockPair {Y : Finset (Site S.size)}
    (hY : (S.cells (n + 1) hn).IsUnion Y) {c : Fin 4 × Site (S.cellNum (n + 1))}
    (hc : c ∈ S.bondsWithin (n + 1) hn Y) {σ : Fin 4} {w : Site (S.L * S.cellNum (n + 1))}
    (hw : blockPair S.L c.1 c.2 w) (hw' : blockPair S.L c.1 c.2 (w + unit _ σ)) :
    (S.unitBond n hn).symm (σ, w) ∈ S.bondsWithin n (by omega) Y := by
  have e := S.L_mul_cellNum_succ (j := n) (by omega)
  have h₁ := centre_mem_of_blockPair hY hc (x := w.cast e) (by rwa [Site.cast_symm_cast])
  have h₂ := centre_mem_of_blockPair hY hc (x := (w + unit _ σ).cast e)
    (by rwa [Site.cast_symm_cast])
  rw [Site.cast_add_unit] at h₂
  exact mem_bondsWithin.2 ⟨h₁, h₂⟩

/-- **The bonds within the complement of `Y` are the bonds which do not meet `Y`.** -/
theorem mem_bondsWithin_compl {j : ℕ} {hj : j ≤ S.k} {Y : Finset (Site S.size)}
    {b : Fin 4 × Site (S.cellNum j)} : b ∈ S.bondsWithin j hj Yᶜ ↔ b ∉ S.bondsMeeting j hj Y := by
  simp only [mem_bondsWithin, mem_bondsMeeting, mem_compl, not_or]

end Scales

/-! ### The field `B'(A)` near a union of cells -/

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (H : HistoryTests C G)
  {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {hLR : 27 < 8 * C.L * C.R (n + 1)}
  {Ω : ℓ.newRegions hk} {W W' : Finset (Site C.size)} {V V' : Data G C.toScales} {g : ℝ}
  {A A' : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG}
  {w w' : (ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier} {Vo Vo' : GField G (C.cellNum n)}
  {Y : Finset (Site C.size)}

/-- **`B'` at a central bond reads the fluctuation and the reference field on the two blocks of
its bond only** ([WL] `sec:localisation-expansion`, "The step from order zero": "there `B'(b)`
depends on `A_0` on the bonds of the two blocks of `c` only"; Core `def:unit-average`(ii), (iii),
`lem:unit-maps`(i), (iii)): at the central bond `b_0(c)` of a bond `c` of `T^{(n+1)}`, two
fluctuations which agree at the bonds of `𝖻^*(Ω_{n+1})` of the two blocks of `c`, and two
reference fields `V^{ref}_W` (`stepReference`) which agree at the bonds of the two blocks of `c`,
give the same value of `B' = g_nCA - hD̃(g_nCA)` (`linearisedForm_apply_congr`).  No hypothesis
`c ∈ 𝖼(Ω_{n+1})`. -/
theorem stepMoveField_apply_congr_of_centralBondAt {c : Fin 4 × Site (C.cellNum (n + 1))}
    (hA : ∀ σ z, blockPair C.L c.1 c.2 z → blockPair C.L c.1 c.2 (z + unit _ σ) →
      ∀ hb : (σ, z) ∈ ℓ.regionUnitBonds Ω, A ⟨(σ, z), hb⟩ = A' ⟨(σ, z), hb⟩)
    (hV : ∀ σ z, blockPair C.L c.1 c.2 z → blockPair C.L c.1 c.2 (z + unit _ σ) →
      H.stepReference ℓ hLR Ω W V w Vo σ z = H.stepReference ℓ hLR Ω W' V' w' Vo' σ z) :
    H.stepMoveField ℓ hLR Ω W V g A w Vo (C.centralBondAt n hk c).1 (C.centralBondAt n hk c).2 =
      H.stepMoveField ℓ hLR Ω W' V' g A' w' Vo'
        (C.centralBondAt n hk c).1 (C.centralBondAt n hk c).2 := by
  have hub := C.unitBond_centralBondAt (hn := hk) c
  generalize C.centralBondAt n hk c = b at hub ⊢
  obtain ⟨μ, x⟩ := b
  by_cases hbΩ : (μ, x) ∈ C.stepBonds hk Ω
  swap
  · rw [H.stepMoveField_apply_of_notMem hbΩ, H.stepMoveField_apply_of_notMem hbΩ]
  have hm := C.three_le_cellNum_succ hk
  have hL := C.odd_L
  -- the fluctuations, scaled by `g` and extended by zero, agree on the two blocks of `c`
  have hB (σ z) (h₁ : blockPair C.L c.1 c.2 z) (h₂ : blockPair C.L c.1 c.2 (z + unit _ σ)) :
      lieForm H.cubeTest.hG _ (H.stepScaledFluct ℓ hLR Ω g A) σ z =
        lieForm H.cubeTest.hG _ (H.stepScaledFluct ℓ hLR Ω g A') σ z :=
    lieForm_apply_congr fun _ ↦ by rw [stepScaledFluct_apply, stepScaledFluct_apply, hA σ z h₁ h₂]
  have key := linearisedForm_apply_congr H.cubeTest.hG H.cubeTest.r hL hm
    (V := (H.stepReference ℓ hLR Ω W V w Vo).toConfig)
    (V' := (H.stepReference ℓ hLR Ω W' V' w' Vo').toConfig)
    (B := H.stepScaledFluct ℓ hLR Ω g A) (B' := H.stepScaledFluct ℓ hLR Ω g A')
    (fun c' _ hc' σ z h₁ h₂ ↦ by
      obtain rfl := unitCentralBond_injective hL hc'
      simp only [GField.toConfig, hV σ z h₁ h₂])
    (hB _ _ (blockPair_unitCentralBond hL (by omega) c)
      (blockPair_unitCentralBond_add_unit hL (by omega) c))
    fun c' _ hc' ↦ by
      obtain rfl := unitCentralBond_injective hL hc'
      exact hB
  rw [← fst_unitCentralBond (L := C.L) c, ← hub] at key
  rw [H.stepMoveField_apply_of_mem hbΩ, H.stepMoveField_apply_of_mem hbΩ, linearisedField,
    linearisedField]
  exact congrArg (fun X ↦ val (LieSpace.proj H.cubeTest.hG X)) key

/-- **The locality of `B'`** (Core, `eq:step-field`, `eq:fluctuation-coordinates`,
`def:unit-average`, `lem:unit-maps`(i), (iii); [WL] `sec:localisation-expansion`): for a union
`Y` of cells of `T^{(n+1)}`, two fluctuations which agree at the bonds of `𝖻^*(Ω_{n+1})` within
`Y`, and two reference fields `V^{ref}_W` (`stepReference`) which agree at the bonds within `Y`,
give fields `B' = g_nCA - hD̃(g_nCA)` which agree at the bonds within `Y`.  At a bond of
`𝖻^*(Ω_{n+1})`, `B'` is `g_nA` (`stepMoveField_apply_of_mem_regionUnitBonds`); at the central bond
`b_0(c)` it reads the data on the two blocks of `c` (`stepMoveField_apply_congr_of_centralBondAt`),
which lie within `Y` when `b_0(c)` does (`Scales.centralBondAt_mem_bondsWithin_iff`,
`Scales.unitBond_symm_mem_bondsWithin_of_blockPair`); off `𝖻(Ω_{n+1})` it vanishes. -/
theorem stepMoveField_apply_congr (hY : (C.cells (n + 1) hk).IsUnion Y)
    (hA : ∀ b (hb : b ∈ ℓ.regionUnitBonds Ω), (C.unitBond n hk).symm b ∈ C.bondsWithin n hk.le Y →
      A ⟨b, hb⟩ = A' ⟨b, hb⟩)
    (hV : ∀ b ∈ C.bondsWithin n hk.le Y,
      H.stepReference ℓ hLR Ω W V w Vo (C.unitBond n hk b).1 (C.unitBond n hk b).2 =
        H.stepReference ℓ hLR Ω W' V' w' Vo' (C.unitBond n hk b).1 (C.unitBond n hk b).2)
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ C.bondsWithin n hk.le Y) :
    H.stepMoveField ℓ hLR Ω W V g A w Vo b.1 b.2 =
      H.stepMoveField ℓ hLR Ω W' V' g A' w' Vo' b.1 b.2 := by
  obtain ⟨μ, x⟩ := b
  by_cases hbΩ : (μ, x) ∈ C.stepBonds hk Ω
  swap
  · rw [H.stepMoveField_apply_of_notMem hbΩ, H.stepMoveField_apply_of_notMem hbΩ]
  by_cases hs : C.unitBond n hk (μ, x) ∈ ℓ.regionUnitBonds Ω
  · rw [H.stepMoveField_apply_of_mem_regionUnitBonds hs,
      H.stepMoveField_apply_of_mem_regionUnitBonds hs, hA _ hs (by rwa [Equiv.symm_apply_apply])]
  -- otherwise `(μ, x)` is the central bond of a bond `c` of `𝖼(Ω_{n+1})`, within `Y`
  obtain ⟨c, -, hc⟩ : ∃ c ∈ (ℓ.stepCoordinateSets hLR Ω).coarse,
      unitCentralBond C.L c = C.unitBond n hk (μ, x) := by
    by_contra hne
    push Not at hne
    exact hs (ℓ.starBonds_stepCoordinateSets hLR Ω ▸ CoordinateSets.mem_starBonds.2
      ⟨(ℓ.unitBond_mem_fine_stepCoordinateSets_iff hLR Ω).2 hbΩ, hne⟩)
  have hcb : C.centralBondAt n hk c = (μ, x) :=
    (C.unitBond n hk).injective ((C.unitBond_centralBondAt c).trans hc)
  have hcY := (Scales.centralBondAt_mem_bondsWithin_iff hY).1 (hcb ▸ hb)
  rw [← hcb]
  exact H.stepMoveField_apply_congr_of_centralBondAt
    (fun σ z h₁ h₂ hb' ↦ hA _ hb' (Scales.unitBond_symm_mem_bondsWithin_of_blockPair hY hcY h₁ h₂))
    fun σ z h₁ h₂ ↦ by
      have h := hV _ (Scales.unitBond_symm_mem_bondsWithin_of_blockPair hY hcY h₁ h₂)
      rw [Equiv.apply_symm_apply] at h
      exact h

/-- **The locality of the field `eq:step-field`** (Core, `thm:step-identity`, `eq:step-field`):
for a union `Y` of cells of `T^{(n+1)}`, two fluctuations which agree at the bonds of
`𝖻^*(Ω_{n+1})` within `Y`, and two reference fields `V^{ref}_W` which agree at the bonds within
`Y`, give fields `eq:step-field` which agree at the bonds within `Y`: on `𝖻(Ω_{n+1})` the field
is `e^{iB'}V^{(n)}_W` (`stepField_eq_glue_move`), with `B'` local (`stepMoveField_apply_congr`)
and `V^{(n)}_W` the reference field there, and off `𝖻(Ω_{n+1})` it is `V^{out}_n`, the reference
field there. -/
theorem stepField_apply_congr (hY : (C.cells (n + 1) hk).IsUnion Y)
    (hA : ∀ b (hb : b ∈ ℓ.regionUnitBonds Ω), (C.unitBond n hk).symm b ∈ C.bondsWithin n hk.le Y →
      A ⟨b, hb⟩ = A' ⟨b, hb⟩)
    (hV : ∀ b ∈ C.bondsWithin n hk.le Y,
      H.stepReference ℓ hLR Ω W V w Vo (C.unitBond n hk b).1 (C.unitBond n hk b).2 =
        H.stepReference ℓ hLR Ω W' V' w' Vo' (C.unitBond n hk b).1 (C.unitBond n hk b).2)
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ C.bondsWithin n hk.le Y) :
    H.stepField ℓ hLR Ω W V g A w Vo b.1 b.2 = H.stepField ℓ hLR Ω W' V' g A' w' Vo' b.1 b.2 := by
  have hVb := hV b hb
  rw [H.stepField_eq_glue_move, H.stepField_eq_glue_move]
  by_cases hbΩ : b ∈ C.stepBonds hk Ω
  · have hfine := (ℓ.unitBond_mem_fine_stepCoordinateSets_iff hLR Ω).2 hbΩ
    rw [H.stepReference_apply_of_mem_fine hfine, H.stepReference_apply_of_mem_fine hfine,
      GField.cast_apply_eq, GField.cast_apply_eq] at hVb
    simp only [C.unitBond_apply, Site.cast_symm_cast] at hVb
    rw [GField.glue_of_mem hbΩ, GField.glue_of_mem hbΩ, GField.restrict_apply,
      GField.restrict_apply]
    ext1
    rw [GField.coe_move_apply, GField.coe_move_apply, H.stepMoveField_apply_congr hY hA hV hb, hVb]
  · have hfine := (ℓ.unitBond_mem_fine_stepCoordinateSets_iff hLR Ω).not.2 hbΩ
    rw [H.stepReference_apply_of_notMem_fine hfine, H.stepReference_apply_of_notMem_fine hfine,
      GField.cast_apply_eq, GField.cast_apply_eq] at hVb
    simp only [C.unitBond_apply, Site.cast_symm_cast] at hVb
    rw [GField.glue_of_notMem hbΩ, GField.glue_of_notMem hbΩ, hVb]

end HistoryTests

/-! ### The field `B'(A)` at a step -/

namespace HistoryTests.BoundaryChangeStep

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}
  {eM₁ R₂ : ℕ} {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
  (S : H.BoundaryChangeStep eM₁ R₂ σ) {Y : Finset (Site C.size)}
  {A A' : S.unitBonds → LieSpace S.P.hG}

/-- **The locality of `B'(A)` at a step** (Core, `eq:step-field`, `prop:action-fluctuation`; [WL]
`sec:localisation-expansion`): for a union `Y` of cells of `T^{(n+1)}`, two fluctuations which
agree at the bonds of `𝖻^*(Ω_{n+1})` within `Y` give fields `B'(A)` which agree at the bonds within
`Y` (`HistoryTests.stepMoveField_apply_congr`, at the reference field of the step). -/
theorem moveField_apply_congr (hY : (C.cells (n + 1) hk).IsUnion Y)
    (hA : ∀ b (hb : b ∈ S.unitBonds), (C.unitBond n hk).symm b ∈ C.bondsWithin n hk.le Y →
      A ⟨b, hb⟩ = A' ⟨b, hb⟩)
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ C.bondsWithin n hk.le Y) :
    S.moveField A b.1 b.2 = S.moveField A' b.1 b.2 :=
  H.stepMoveField_apply_congr hY hA (fun _ _ ↦ rfl) hb

/-- **The locality of the field `eq:step-field` at a step** (Core, `thm:step-identity`): for a union
`Y` of cells of `T^{(n+1)}`, two fluctuations which agree at the bonds of `𝖻^*(Ω_{n+1})` within `Y`
give fields `V_n(A)` which agree at the bonds within `Y`
(`HistoryTests.stepField_apply_congr`). -/
theorem stepField_apply_congr (hY : (C.cells (n + 1) hk).IsUnion Y)
    (hA : ∀ b (hb : b ∈ S.unitBonds), (C.unitBond n hk).symm b ∈ C.bondsWithin n hk.le Y →
      A ⟨b, hb⟩ = A' ⟨b, hb⟩)
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ C.bondsWithin n hk.le Y) :
    S.stepField A b.1 b.2 = S.stepField A' b.1 b.2 :=
  H.stepField_apply_congr hY hA (fun _ _ ↦ rfl) hb

end HistoryTests.BoundaryChangeStep

end WilsonLoop

end CoreLean
