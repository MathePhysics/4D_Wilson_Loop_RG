module

public import CoreLean.WilsonLoop.Core.AdmissibleSystem
public import CoreLean.WilsonLoop.Core.LabelGaugeGroup
public import CoreLean.WilsonLoop.Core.LowerScaleDomains
public import CoreLean.WilsonLoop.Core.TrivialTerm

/-!
# A small and old component formed by steps

## Main statements

* `Label.exists_isSmallOld_of_isActive` constructs a separated label with a single component,
  small and old in the sense of the Core, `def:treated-components`.
* `Label.exists_isSmallOld_of_isConstructionTorus` uses the torus bounds of the construction.
* `Label.exists_isSmallOld` gives an unconditional example on a construction torus.
  These existence statements are ours. The Core gives the definition.

## Construction

Start from the empty label and use `Label.step` throughout. At order `h` one plaquette test
cube starts a box. Subsequent steps have empty failure sets. The cascade leaves the complement
of a box unchanged, giving precisely the eight and ten layers of `eq:old-component`.

The formation records geometric choices only. We make no assertion about the weight of a term.
Condition (iv) of `def:treated-components` concerns density terms and is outside `Label.IsSmallOld`.

## Placement of the general lemmas

The general lemmas belong in the files on cubes, filling and cube systems. Move them there
when those files are next edited. The cube and filling lemmas are `Cubes.IsBox.hull_eq`,
`Cubes.IsBox.fill_compl` and `CubeGrid.exists_dinf_le_of_mem_enlargeIter_meet`. The system
lemmas are `CubeSystem.cascadeRegion_eq_compl_of_isBox`, `CubeSystem.inCube_of_dinf_le` and
`CubeSystem.InCube.mono_width`.

## References

Core, `def:step-regions`, `def:treated-components`, `lem:component-sizes`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open Cubes CubeGrid

/-! ### Filling a box and bounding its enlargement -/

namespace Cubes

variable {m : ℕ} [NeZero m] {X : Finset (Fin 4 → ZMod m)}

/-- A box is its own hull (Core, `def:step-regions`(vi)). The containing arc
chosen for each side has no more points than that side, even on the cyclic grid. -/
theorem IsBox.hull_eq (hX : IsBox X) : hull X = X := by
  rcases X.eq_empty_or_nonempty with rfl | hne
  · have h : arcLen (∅ : Finset (ZMod m)) = 0 :=
      Nat.eq_zero_of_le_zero (arcLen_le (empty_subset (arc 0 0)))
    exact box_eq_empty (μ := 0) (by simp [proj, h])
  obtain ⟨c, l, rfl⟩ := hX
  have h := subset_hull (box c l)
  refine Subset.antisymm (fun x hx ↦ mem_box.2 fun μ ↦ ?_) h
  have he := Finset.eq_of_subset_of_card_le (arc_subset_of_box_subset hne h μ) (by
    rw [card_arc, card_arc]
    exact min_le_min_right _ (arcLen_proj_le Subset.rfl μ))
  rw [he]
  exact mem_box.1 hx μ

/-- A nonempty product of intervals is connected in the wall graph
(Core, `def:treated-components`(ii)). -/
theorem IsBox.isConn (hX : IsBox X) (hne : X.Nonempty) : IsConn X := by
  obtain ⟨c, l, rfl⟩ := hX
  exact isConn_box hne

/-- Filling leaves the complement of a box unchanged (Core, `def:step-regions`(vi),
as needed for `def:treated-components`(iii)). -/
theorem IsBox.fill_compl (hX : IsBox X) (w : ℕ) : fill w Xᶜ = Xᶜ := by
  classical
  rcases X.eq_empty_or_nonempty with rfl | hne
  · simp [fill, components]
  rw [fill, compl_compl, components_eq_singleton (hX.isConn hne)]
  apply sdiff_eq_self_of_disjoint
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨Y, hY, hxy⟩ := mem_biUnion.1 hy
  have he : Y = X := mem_singleton.1 (mem_filter.1 hY).1
  rw [he, hX.hull_eq] at hxy
  exact mem_compl.1 hx hxy

end Cubes

/-- With no failing bonds and a box as the initial large region, the cascade is stationary
(Core, `def:step-regions`(vi), `def:treated-components`(iii)). -/
theorem CubeSystem.cascadeRegion_eq_compl_of_isBox {C : CubeSystem} {n : ℕ} {hk : n < C.k}
    {Ω X : Finset (C.r (n + 1) hk).Idx} {R : Finset (C.s (n + 1) hk).Idx}
    (h : C.cascadeStart hk Ω R = Xᶜ) (hX : IsBox X) :
    C.cascadeRegion hk Ω R ∅ = Xᶜ := by
  have hb : C.badOf hk Ω ∅ Xᶜ = ∅ := by
    ext c
    simp [CubeSystem.badOf, Scales.mem_endCubes]
  rw [CubeSystem.cascadeRegion, h, cascadeLimit, cascade]
  apply Function.iterate_fixed
  rw [cascadeStep, hb, enlarge_empty, sdiff_empty, hX.fill_compl]

/-- A point of the `k` layers about the coarse cubes meeting `Y` is within `k + 1` coarse
sides and one fine side of `Y`. The fine side accounts for the touching cubes in `meet`
(Core, `def:treated-components`(iii), compare `lem:component-sizes`(iii)). -/
theorem CubeGrid.exists_dinf_le_of_mem_enlargeIter_meet {m : ℕ} [NeZero m]
    {g G : CubeGrid m} (h : g.side ∣ G.side) {k : ℕ} {Y : Finset g.Idx} {x : Site m}
    (hx : x ∈ G.unionSites (enlargeIter k (meet g G Y))) :
    ∃ y ∈ g.unionSites Y, Blocks.dinf x y ≤ (k + 1) * G.side + g.side := by
  obtain ⟨c, hc, hcx⟩ := mem_enlargeIter.1 (mem_unionSites.1 hx)
  obtain ⟨z, hz, hxz⟩ := G.exists_cubeOf_eq_dinf_le hcx.symm
  obtain ⟨y, hy, hzy⟩ := exists_dinf_le_of_mem_cover_enlargeIter h (l := 1) (Z := Y)
    (x := z) (mem_unionSites.2 (hz.symm ▸ hc))
  refine ⟨y, hy, (Blocks.dinf_triangle x z y).trans ?_⟩
  rw [Nat.add_mul, one_mul]
  omega

/-- A radius bound in units of `𝗋_j` gives a containing cube aligned to that grid
(Core, `def:treated-components`(i)–(ii)). -/
theorem CubeSystem.inCube_of_dinf_le {C : CubeSystem} {j r : ℕ} (hj : j ≤ C.k)
    {A : Finset (Site C.size)} {z : Site C.size}
    (h : ∀ x ∈ A, Blocks.dinf z x ≤ r * (C.r j hj).side) :
    C.InCube j (1 + 2 * r) A := by
  have hs : A ⊆ (C.r j hj).unionSites (enlargeIter r {(C.r j hj).cubeOf z}) :=
    fun x hx ↦ mem_unionSites.2 (mem_enlargeIter.2
      ⟨_, mem_singleton_self _, near_of_dinf_le (h x hx)⟩)
  rw [← box_one, enlargeIter_box (fun _ ↦ le_rfl)] at hs
  exact ⟨hj, _, hs⟩

/-- Increasing the width preserves containment in a grid-aligned cube
(Core, `def:treated-components`(i)–(ii)). -/
theorem CubeSystem.InCube.mono_width {C : CubeSystem} {j w w' : ℕ} {A : Finset (Site C.size)}
    (hA : C.InCube j w A) (hw : w ≤ w') : C.InCube j w' A := by
  obtain ⟨hj, c, hc⟩ := hA
  refine ⟨hj, c, hc.trans (unionSites_mono fun x hx ↦ mem_box.2 fun μ ↦ ?_)⟩
  exact mem_arc.2 ((mem_arc.1 (mem_box.1 hx μ)).trans_le hw)

/-- Among any two consecutive steps from the orders `h` through `n - 1`, at least one
is ordinary. This is the part of the spacing of rare steps in the Core,
`lem:component-sizes`(i), needed for the example of `def:treated-components`. -/
def CubeSystem.NoConsecutiveRareFrom (C : CubeSystem) (h n : ℕ) : Prop :=
  ∀ j, h ≤ j → j + 1 < n → C.R (j + 1) = C.R j ∨ C.R (j + 2) = C.R (j + 1)

/-- A cube of width `w < 516` on `𝗋_i` has side strictly less than that of a construction
torus (Core, `thm:inductive`, applied to `def:treated-components`(i)). -/
theorem CubeSystem.IsConstructionTorus.mul_lt_size {C : CubeSystem} (h : C.IsConstructionTorus)
    {i w : ℕ} (hi : i ≤ C.k) (hw : w < 516) :
    w * (C.M * C.R i * C.L ^ i) < C.size := by
  refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hw (C.one_le_M_mul_R_mul_pow i)) ?_
  simpa only [mul_assoc] using h.le_size i hi

namespace Label

variable {C : CubeSystem} {n h : ℕ} {ℓ : Label C n} {hk : n < C.k}

/-! ### A single box in the step construction -/

/-- The large cubes of a box-shaped large region form a box
(Core, `def:treated-components`(ii)). -/
theorem isBox_largeCubes {j : ℕ} (hj : j ≤ n) (hZ : IsBox (ℓ.Z j)) :
    IsBox (ℓ.largeCubes j (hj.trans ℓ.ord_le)) := by
  apply isBox_of_isBox_unionSites
  rwa [largeCubes, (ℓ.isUnion_Z hj).unionSites_inner]

/-- When the new domain excludes `k` layers about a box and no fluctuation test fails,
the large region has exactly two further layers (Core, `def:step-regions`(vi),
`def:treated-components`(iii)). -/
theorem step_Z_of_isBox {σ : ℓ.StepChoice hk} (hLR : 27 < 8 * C.L * C.R (n + 1))
    (hR : σ.R = ∅) (hf : σ.fail = ∅) {W : Finset (C.r (n + 1) hk).Idx} {k : ℕ}
    (hΩ : σ.region.1 = (enlargeIter k W)ᶜ) (hW : IsBox W) :
    (ℓ.step σ hLR).Z (n + 1) = (C.r (n + 1) hk).unionSites (enlargeIter (k + 2) W) := by
  have hs : C.cascadeStart hk σ.region ∅ = (enlargeIter (k + 2) W)ᶜ := by
    rw [CubeSystem.cascadeStart, meet_empty, enlarge_empty, sdiff_empty, hΩ, shrink,
      compl_compl, enlargeIter_enlargeIter]
  rw [Z, step_Λ_succ, StepChoice.newΛ, hR, hf,
    CubeSystem.cascadeRegion_eq_compl_of_isBox hs (hW.enlargeIter _), unionSites_compl,
    compl_compl]

/-- With `𝖱 = ∅`, the set `S` is the inner boundary layer of the step domain
(Core, `eq:new-s`, `def:treated-components`(iii)). -/
theorem step_S_of_R_eq_empty {σ : ℓ.StepChoice hk} (hLR : 27 < 8 * C.L * C.R (n + 1))
    (hR : σ.R = ∅) :
    (ℓ.step σ hLR).S (n + 1) = (ℓ.step σ hLR).Ω (n + 1) \
      (C.r (n + 1) hk).shrinkSites ((ℓ.step σ hLR).Ω (n + 1)) 1 := by
  rw [step_S_succ, step_Ω_succ, StepChoice.newS, hR, unionSites_empty, union_empty,
    unionSites_sdiff, shrinkSites, inner_unionSites]

private theorem step_separation_bound (hL : 28 ≤ C.L) (j : ℕ) :
    27 < 8 * C.L * C.R j := by
  have hp : 0 < C.R j := pow_pos C.L_pos _
  exact lt_of_lt_of_le (by omega : 27 < 8 * C.L) (Nat.le_mul_of_pos_right _ hp)

/-- Start with steps with no large fields up to the order before `h`
(Core, `def:treated-components`, `def:step-regions`). -/
private theorem exists_formation_noLargeFields (hL : 28 ≤ C.L) (hn : n ≤ C.k) :
    ∃ ℓ : Label C n, Nonempty ℓ.Formation ∧ ℓ.Separated ∧ ℓ.NoLargeFields := by
  induction n with
  | zero =>
    exact ⟨zero C, ⟨.zero⟩, fun j _ hj ↦ (Nat.not_lt_zero j hj).elim, (zero C).Λ_zero⟩
  | succ n ih =>
    obtain ⟨ℓ, ⟨f⟩, hsep, hℓ⟩ := ih (Nat.le_of_succ_le hn)
    let σ : ℓ.StepChoice hn := ⟨univRegion hℓ, ∅, empty_subset _, ∅⟩
    have hb := step_separation_bound hL (n + 1)
    refine ⟨ℓ.step σ hb, ⟨f.step hn σ hb⟩, step_separated σ hb hsep, ?_⟩
    rw [NoLargeFields, step_Λ_succ]
    change (C.r (n + 1) hn).unionSites (C.cascadeRegion hn univ ∅ ∅) = _
    rw [C.cascadeRegion_univ, unionSites_univ]

/-- The geometric recursion of `def:treated-components` before intersecting with the
last component. We record the starting radius separately to allow isolated rare steps. -/
private structure BoxSteps (ℓ : Label C n) (h : ℕ) : Prop where
  le : h ≤ n
  formed : Nonempty ℓ.Formation
  separated : ℓ.Separated
  nonempty : (ℓ.Z n).Nonempty
  isBox : ∀ j, h ≤ j → j ≤ n → IsBox (ℓ.Z j)
  start : ∀ x ∈ ℓ.Z h, Blocks.dinf 0 x ≤ 12 * (C.r h (le.trans ℓ.ord_le)).side
  steps : ∀ j, h ≤ j → ∀ hj : j < n,
    ℓ.Ω (j + 1) = ((C.r (j + 1) (hj.trans_le ℓ.ord_le)).unionSites
      (enlargeIter 8 (ℓ.ZpAt j (hj.trans_le ℓ.ord_le))))ᶜ ∧
    ℓ.Z (j + 1) = (C.r (j + 1) (hj.trans_le ℓ.ord_le)).unionSites
      (enlargeIter 10 (ℓ.ZpAt j (hj.trans_le ℓ.ord_le))) ∧
    ℓ.S (j + 1) = ℓ.Ω (j + 1) \
      (C.r (j + 1) (hj.trans_le ℓ.ord_le)).shrinkSites (ℓ.Ω (j + 1)) 1

/-- At order `h`, take just the test cube at the origin in `𝖯`. The new domain excludes
four layers about `𝖯'`, so the large region has six (Core, `def:step-regions`,
`def:treated-components`). -/
private theorem exists_boxSteps_start (hL : 28 ≤ C.L) (hh : 1 ≤ h) (hk : h ≤ C.k) :
    ∃ ℓ : Label C h, ℓ.BoxSteps h := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hh)
  obtain ⟨ℓ, ⟨f⟩, hsep, hℓ⟩ := exists_formation_noLargeFields hL (Nat.le_of_succ_le hk)
  let g := C.s (j + 1) hk
  let G := C.r (j + 1) hk
  let P : Finset g.Idx := {g.cubeOf 0}
  let W := meet g G P
  have hd : g.side ∣ G.side := C.s_side_dvd_r hk
  have hW : IsBox W := IsBox.meet hd ⟨_, _, (box_one _).symm⟩
  have hp : ℓ.Zp hk = ∅ := by
    have he : ℓ.largeCubes j (Nat.le_of_succ_le hk) = ∅ := by
      apply unionSites_injective
      rw [largeCubes, (ℓ.isUnion_Z le_rfl).unionSites_inner, hℓ.Z_eq_empty le_rfl,
        unionSites_empty]
    rw [Zp, he, meet_empty]
  have hΩ : (enlargeIter 4 W)ᶜ ∈ ℓ.newRegions hk := by
    refine mem_newRegions.2 ⟨P, ?_, ∅, empty_subset _, ?_⟩
    · intro c _
      simp [mem_refine, D₁, hp]
    · rw [newΩ, D₂, hp, meet_empty, enlargeIter_empty, empty_union, compl_compl,
        enlargeIter_empty, union_empty, ← enlargeIter_one, enlargeIter_enlargeIter]
  let σ : ℓ.StepChoice hk := ⟨⟨_, hΩ⟩, ∅, empty_subset _, ∅⟩
  have hb := step_separation_bound hL (j + 1)
  have hZ : (ℓ.step σ hb).Z (j + 1) = G.unionSites (enlargeIter 6 W) :=
    step_Z_of_isBox (σ := σ) hb rfl rfl (k := 4) rfl hW
  refine ⟨ℓ.step σ hb, {
    le := le_rfl
    formed := ⟨f.step hk σ hb⟩
    separated := step_separated σ hb hsep
    nonempty := ?_
    isBox := ?_
    start := ?_
    steps := fun i hi hi' ↦ (hi'.not_ge hi).elim }⟩
  · rw [hZ, unionSites_nonempty]
    exact (meet_nonempty (singleton_nonempty _)).mono (subset_enlargeIter _ _)
  · intro i hi hi'
    rw [le_antisymm hi' hi, hZ]
    exact isBox_unionSites_of_isBox (hW.enlargeIter _)
  · rw [hZ]
    intro x hx
    obtain ⟨y, hy, hxy⟩ := exists_dinf_le_of_mem_enlargeIter_meet hd hx
    have hy0 : Blocks.dinf 0 y ≤ g.side - 1 :=
      dinf_le_side_sub_one_of_mem_sites (g.mem_sites_cubeOf 0) (mem_sites.2
        (mem_singleton.1 (mem_unionSites.1 hy)))
    have hs := Nat.le_of_dvd G.side_pos hd
    change Blocks.dinf 0 x ≤ 12 * G.side
    rw [Blocks.dinf_comm]
    rw [Blocks.dinf_comm] at hy0
    exact (Blocks.dinf_triangle x y 0).trans (by omega)

/-- The step with `𝖯 = 𝖰 = 𝖱 = ∅` and no failing bonds continues the recursion of
`def:treated-components` (Core, `eq:old-component`). -/
private theorem BoxSteps.exists_succ (b : ℓ.BoxSteps h) (hL : 28 ≤ C.L) (hk : n < C.k) :
    ∃ ℓ' : Label C (n + 1), ℓ'.BoxSteps h := by
  have hΩ : (enlargeIter 8 (ℓ.Zp hk))ᶜ ∈ ℓ.newRegions hk := by
    refine mem_newRegions.2 ⟨∅, empty_subset _, ∅, empty_subset _, ?_⟩
    rw [newΩ, D₂, meet_empty, enlargeIter_empty, empty_union, compl_compl, enlarge_empty,
      empty_union, enlargeIter_enlargeIter]
  let σ : ℓ.StepChoice hk := ⟨⟨_, hΩ⟩, ∅, empty_subset _, ∅⟩
  have hb := step_separation_bound hL (n + 1)
  have hW : IsBox (ℓ.Zp hk) :=
    (isBox_largeCubes le_rfl (b.isBox n b.le le_rfl)).meet (C.pi_side_dvd_r_succ hk)
  have hZ := step_Z_of_isBox (σ := σ) hb rfl rfl (k := 8) rfl hW
  obtain ⟨f⟩ := b.formed
  refine ⟨ℓ.step σ hb, {
    le := b.le.trans n.le_succ
    formed := ⟨f.step hk σ hb⟩
    separated := step_separated σ hb b.separated
    nonempty := b.nonempty.mono (Z_subset_Z_step σ hb)
    isBox := ?_
    start := ?_
    steps := ?_ }⟩
  · intro j hj hj'
    rcases hj'.eq_or_lt with rfl | hjn
    · rw [hZ]
      exact isBox_unionSites_of_isBox (hW.enlargeIter _)
    · rw [step_Z_of_ne σ hb hjn.ne]
      exact b.isBox j hj (Nat.le_of_lt_succ hjn)
  · rw [step_Z_of_ne σ hb (Nat.lt_succ_of_le b.le).ne]
    exact b.start
  · intro j hj hj'
    have hw : (ℓ.step σ hb).ZpAt j (hj'.trans_le hk) = ℓ.ZpAt j (hj'.trans_le hk) := by
      rw [ZpAt, ZpAt, step_largeCubes_of_ne _ _ _ hj'.ne]
    rw [hw]
    rcases (Nat.le_of_lt_succ hj').eq_or_lt with rfl | hjn
    · rw [ZpAt_self]
      refine ⟨?_, hZ, step_S_of_R_eq_empty hb rfl⟩
      rw [step_Ω_succ, ← unionSites_compl]
    · have hs : (ℓ.step σ hb).S (j + 1) = ℓ.S (j + 1) :=
        Function.update_of_ne (Nat.succ_lt_succ hjn).ne _ _
      rw [hs, step_Ω_of_ne σ hb (Nat.succ_lt_succ hjn).ne,
        step_Z_of_ne σ hb (Nat.succ_lt_succ hjn).ne]
      exact b.steps j hj hjn

private theorem exists_boxSteps (hL : 28 ≤ C.L) (hh : 1 ≤ h) (hn : n ≤ C.k) (hhn : h ≤ n) :
    ∃ ℓ : Label C n, ℓ.BoxSteps h := by
  induction hhn with
  | refl => exact exists_boxSteps_start hL hh hn
  | step _ ih =>
    obtain ⟨ℓ, b⟩ := ih (Nat.le_of_succ_le hn)
    exact b.exists_succ hL hn

/-! ### Size and identification of the component -/

/-- The radius in units of `𝗋_j` is at most 24, and at most 12 before any rare step.
Indeed an ordinary step divides the old radius by at least 28. A rare step can add
at most 12 and cannot immediately follow another rare step (Core, `lem:component-sizes`
(i), (iii), `def:treated-components`(ii)). -/
private theorem BoxSteps.radius (b : ℓ.BoxSteps h) (hL : 28 ≤ C.L)
    (hR : C.NoConsecutiveRareFrom h n)
    {j : ℕ} (hhj : h ≤ j) (hj : j ≤ n) (x : Site C.size) (hx : x ∈ ℓ.Z j) :
    Blocks.dinf 0 x ≤ 24 * (C.r j (hj.trans ℓ.ord_le)).side ∧
    (j < n → C.R (j + 1) ≠ C.R j → Blocks.dinf 0 x ≤ 12 * (C.r j (hj.trans ℓ.ord_le)).side) := by
  induction hhj generalizing x with
  | refl =>
    have hs := b.start x hx
    exact ⟨by omega, fun _ _ ↦ hs⟩
  | @step j hhj ih =>
    have hk := hj.trans ℓ.ord_le
    rw [(b.steps j hhj hj).2.1] at hx
    obtain ⟨y, hy, hxy⟩ :=
      exists_dinf_le_of_mem_enlargeIter_meet (C.pi_side_dvd_r_succ hk) hx
    have hj' := Nat.le_of_succ_le hj
    obtain ⟨hy₁, hy₂⟩ := ih hj' y (ℓ.unionSites_largeCubes_subset _ _ hy)
    rw [Blocks.dinf_comm] at hxy
    have ht := Blocks.dinf_triangle 0 y x
    have hp := Nat.le_of_dvd (C.r j (hj'.trans ℓ.ord_le)).side_pos
      (C.pi_side_dvd_r (hj'.trans ℓ.ord_le))
    simp only [Nat.succ_eq_add_one]
    by_cases he : C.R (j + 1) = C.R j
    · have hm : 28 * (C.r j (hj'.trans ℓ.ord_le)).side ≤ (C.r (j + 1) hk).side := by
        rw [CubeSystem.r_side, CubeSystem.r_side, he, pow_succ, mul_comm 28, ← mul_assoc]
        exact Nat.mul_le_mul_left _ hL
      have hs : Blocks.dinf 0 x ≤ 12 * (C.r (j + 1) hk).side := by omega
      exact ⟨by omega, fun _ _ ↦ hs⟩
    · have hs := hy₂ hj he
      have hm := Nat.le_of_dvd (C.r (j + 1) hk).side_pos
        (C.r_side_dvd_r_of_le j.le_succ hk)
      exact ⟨by omega, fun hjn hne ↦ (hne ((hR j hhj hjn).resolve_left he)).elim⟩

/-- If a component occupies all of `Z_n`, the cubes `W_j` are just the step cubes `Z'_j`
(Core, `def:treated-components`(iii)). -/
theorem oldCubes_eq_ZpAt {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : (C.pi n ℓ.ord_le).unionSites X = ℓ.Z n) {j : ℕ} (hj : j < n) :
    ℓ.oldCubes X hj = ℓ.ZpAt j (hj.trans_le ℓ.ord_le) := by
  unfold oldCubes ZpAt
  congr 1
  apply unionSites_injective
  rw [unionSites_largeCubes_inter_refine hj.le, hX, inter_eq_left.2 (ℓ.Z_mono hj.le),
    largeCubes, (ℓ.isUnion_Z hj.le).unionSites_inner]

/-- **Existence of a small and old component** (our example for the Core,
`def:treated-components`). At an active order it suffices that the torus has more than
49 final grid sides and that two consecutive steps from `h` onwards are never both rare.
The label is formed by steps, is separated, and has no other large component. -/
theorem exists_isSmallOld_of_isActive {P : OperationParams} (hn : n ≤ C.k)
    (ha : P.IsActive C n) (hL : 28 ≤ C.L)
    (hsize : 49 * (C.M * C.R n * C.L ^ n) < C.size)
    (hR : C.NoConsecutiveRareFrom (P.oldOrder n) n) :
    ∃ ℓ : Label C n, ∃ X, ℓ.IsSmallOld P X ∧ ℓ.Separated ∧ ℓ.smallOldComponents P = {X} ∧
      ℓ.largeComponents = {X} ∧ Nonempty ℓ.Formation := by
  obtain ⟨ℓ, b⟩ := exists_boxSteps hL ha.one_le_oldOrder hn (P.oldOrder_le n)
  let X := ℓ.largeCubes n ℓ.ord_le
  have hX : (C.pi n ℓ.ord_le).unionSites X = ℓ.Z n := (ℓ.isUnion_Z le_rfl).unionSites_inner
  have hcomp : ℓ.largeComponents = {X} := by
    apply components_eq_singleton
    exact (isBox_largeCubes le_rfl (b.isBox n b.le le_rfl)).isConn
      ((ℓ.isUnion_Z le_rfl).inner_nonempty b.nonempty)
  have hbox : ∀ j, P.oldOrder n ≤ j → j ≤ n → C.InCube j 49 (ℓ.Z j) := by
    intro j hhj hj
    exact CubeSystem.inCube_of_dinf_le (r := 24) (z := 0) (hj.trans hn)
      fun x hx ↦ (b.radius hL hR hhj hj x hx).1
  have hi (j : ℕ) (hj : j ≤ n) :
      ℓ.Z j ∩ (C.pi n ℓ.ord_le).unionSites X = ℓ.Z j := by
    rw [hX, inter_eq_left.2 (ℓ.Z_mono hj)]
  have hw (j : ℕ) (hj : j < n) (k : ℕ) :
      ℓ.oldNbhd X j k = (C.r (j + 1) (hj.trans_le hn)).unionSites
        (enlargeIter k (ℓ.ZpAt j (hj.trans_le hn))) := by
    rw [oldNbhd_of_lt hj, oldCubes_eq_ZpAt hX]
  have hz (j : ℕ) (hhj : P.oldOrder n ≤ j) (hj : j < n) :
      ℓ.Z (j + 1) = ℓ.oldNbhd X j 10 :=
    (b.steps j hhj hj).2.1.trans (hw j hj 10).symm
  have hsmall : ℓ.IsSmallOld P X := by
    refine {
      mem_largeComponents := hcomp.symm ▸ mem_singleton_self X
      isActive := ha
      inCube := by rw [hX]; exact (hbox n b.le le_rfl).mono_width (by omega)
      inShortBox := by rw [hX]; exact (hbox n b.le le_rfl).inShortBox hsize
      isBox_inter := ?_
      inCube_inter := ?_
      sdiff_Ω := ?_
      Z_inter := ?_
      S_inter := ?_
      free := ?_ }
    · intro j hhj hj
      rw [hi j hj]
      exact b.isBox j hhj hj
    · intro j hhj hj
      rw [hi j hj]
      exact (hbox j hhj hj).mono_width (by omega)
    · intro j hhj hj
      have hs : ℓ.oldNbhd X j 8 ⊆ ℓ.Z n :=
        (oldNbhd_mono (by omega : 8 ≤ 10)).trans (hz j hhj hj ▸ ℓ.Z_mono hj)
      rw [hX, (b.steps j hhj hj).1, ← hw j hj, sdiff_compl]
      exact inter_eq_right.2 hs
    · intro j hhj hj
      rw [hi (j + 1) hj, hz j hhj hj]
    · intro j hhj hj
      rw [(b.steps j hhj hj).2.2, inter_comm]
    · intro Y hY hne
      rw [hcomp, mem_singleton] at hY
      exact (hne hY).elim
  refine ⟨ℓ, X, hsmall, b.separated, ?_, hcomp, b.formed⟩
  classical
  simp [smallOldComponents, hcomp, hsmall]

/-- **A single small and old component on a construction torus** (our example for the
Core, `def:treated-components`). The torus bound of `thm:inductive` supplies the room
for the box at every active order. -/
theorem exists_isSmallOld_of_isConstructionTorus {P : OperationParams} (hn : n ≤ C.k)
    (ha : P.IsActive C n) (hL : 28 ≤ C.L) (hT : C.IsConstructionTorus)
    (hR : C.NoConsecutiveRareFrom (P.oldOrder n) n) :
    ∃ ℓ : Label C n, ∃ X, ℓ.IsSmallOld P X ∧ ℓ.Separated ∧ ℓ.smallOldComponents P = {X} ∧
      ℓ.largeComponents = {X} ∧ Nonempty ℓ.Formation :=
  exists_isSmallOld_of_isActive hn ha hL (hT.mul_lt_size hn (by norm_num)) hR

end Label

/-- The hypotheses of `Label.exists_isSmallOld_of_isActive` hold on a construction torus
(our example for the Core, `def:treated-components`). Take `R_j = L = 29` throughout,
`M = L²`, `M₂ = 1`, `k = n = 4`, depth three and start depth two. With `mT = 5` the torus
has `2 L²` sides of the final grid per direction. -/
theorem OperationParams.exists_active_system :
    ∃ (C : CubeSystem) (n : ℕ) (P : OperationParams), n ≤ C.k ∧ P.IsActive C n ∧ 28 ≤ C.L ∧
      49 * (C.M * C.R n * C.L ^ n) < C.size ∧
      C.NoConsecutiveRareFrom (P.oldOrder n) n ∧ C.IsConstructionTorus := by
  let C : CubeSystem := {
    L := 29
    odd_L := ⟨14, rfl⟩
    three_le_L := by norm_num
    k := 4
    mT := 5
    one_le_mT := by norm_num
    eM := 2
    eM₂ := 0
    eR := fun _ ↦ 1
    eM₂_add_two_le := le_rfl
    eR_succ_le := fun _ _ ↦ le_rfl
    eR_le_succ := fun _ _ ↦ Nat.le_succ _
    fits := fun j hj ↦ by omega }
  let P : OperationParams := ⟨3, by norm_num, 3, le_rfl⟩
  have ha : P.IsActive C 4 := ⟨le_rfl, 2, le_rfl, by change 2 < 3; norm_num, rfl⟩
  have hT : C.IsConstructionTorus := by
    constructor
    · change 20 * 29 ^ 2 * 29 ^ 4 < 2 * 29 ^ (5 + 4)
      norm_num
    · intro i hi
      rw [mul_assoc 516, mul_assoc 516]
      refine (Nat.mul_le_mul_left 516 (C.M_mul_R_mul_pow_le hi le_rfl)).trans ?_
      change 516 * (29 ^ 2 * 29 ^ 1 * 29 ^ 4) ≤ 2 * 29 ^ (5 + 4)
      norm_num
  exact ⟨C, 4, P, le_rfl, ha, Nat.le_succ 28, hT.mul_lt_size le_rfl (by norm_num),
    fun _ _ _ ↦ Or.inl rfl, hT⟩

/-- **A small and old component exists on a construction torus**, with no hypotheses
(our example for the Core, `def:treated-components`). -/
theorem Label.exists_isSmallOld :
    ∃ (C : CubeSystem) (n : ℕ) (P : OperationParams) (ℓ : Label C n), ∃ X,
      ℓ.IsSmallOld P X ∧ C.IsConstructionTorus := by
  obtain ⟨C, n, P, hn, ha, hL, -, hR, hT⟩ := OperationParams.exists_active_system
  obtain ⟨ℓ, X, hX, -⟩ := Label.exists_isSmallOld_of_isConstructionTorus hn ha hL hT hR
  exact ⟨C, n, P, ℓ, X, hX, hT⟩

end CoreLean.WilsonLoop
