module

public import CoreLean.WilsonLoop.Proof.TorusEmbedding

/-!
# Labels and position-dependent couplings on a cover

## Main definitions and statements

* `periodPreimage` takes all copies of a region. It commutes with `CubeGrid.unionSites` and
  `CubeGrid.shrinkSites` on grids of equal side.
* `Label.lift` takes preimages of the regions and keeps the copies of each relic box separate.
* `Label.AreCutoffs.lift` and `invCouplingSq_comp` give validity of the pulled-back cutoffs
  and the corresponding position-dependent coupling.
* `TermAction.liftCutoffs` installs these cutoffs in a supplied action on the cover.
  Identifying the cutoffs chosen for the term of the density on the cover remains open.

## Implementation notes

`periodPreimage` filters the finite set of all sites because `Finset.preimage` requires
injectivity on the preimage, which a nontrivial cover generally lacks.

A relic box is specified by a corner and four arc lengths. On small grids an arc may cover
the circle. We take at most one period in each coordinate, then use every lift of the corner.
Projection is bijective on each copy. The offset of a lifted site determines its corner.

## References

[WL] §6, "The two tori of the clause (vi)", `lem:action-two-tori`, `eq:position-coupling`.
Core `def:label`, `def:density`(i), `def:grid-maps`(i).
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Finset Blocks
local notation "red" => RetainedVariational.criticalRegularPeriodReduction

section Grids

variable {n n' : ℕ} [NeZero n'] (hd : n ∣ n')

/-- The full inverse image under the covering map of [WL] §6, also used on cube indices. -/
def periodPreimage (X : Finset (Site n)) : Finset (Site n') :=
  univ.filter fun x ↦ red hd x ∈ X

@[simp]
theorem mem_periodPreimage {X : Finset (Site n)} {x : Site n'} :
    x ∈ periodPreimage hd X ↔ red hd x ∈ X := by simp [periodPreimage]

/-- Taking all periodic copies preserves inclusion of regions ([WL] §6). -/
theorem periodPreimage_mono {X Y : Finset (Site n)} (h : X ⊆ Y) :
    periodPreimage hd X ⊆ periodPreimage hd Y :=
  fun _ hx ↦ (mem_periodPreimage hd).2 (h ((mem_periodPreimage hd).1 hx))

variable [NeZero n]

@[simp]
theorem periodPreimage_compl (X : Finset (Site n)) :
    periodPreimage hd Xᶜ = (periodPreimage hd X)ᶜ := by ext; simp

/-- The same lower bound on separation holds for all periodic copies of two regions,
since projection is 1-Lipschitz (Core `def:label`). -/
theorem DistGE.periodPreimage {D : ℕ} {X Y : Finset (Site n)} (h : DistGE D X Y) :
    DistGE D (periodPreimage hd X) (periodPreimage hd Y) := by
  intro x hx y hy
  exact (h _ ((mem_periodPreimage hd).1 hx) _ ((mem_periodPreimage hd).1 hy)).trans
    (Nat.sub_le_sub_right (RetainedVariational.dinf_criticalRegularPeriodReduction_le hd x y) 1)

omit [NeZero n] in
/-- Every ball projects onto the ball of the same radius, even on the grid of cube indices. -/
theorem exists_criticalRegularPeriodReduction_eq_of_dinf_le {x : Site n'} {y : Site n} {r : ℕ}
    (h : dinf y (red hd x) ≤ r) :
    ∃ z, red hd z = y ∧ dinf z x ≤ r := by
  refine ⟨fun μ ↦ ((y μ - red hd x μ).valMinAbs : ZMod n') + x μ, ?_, ?_⟩
  · funext μ
    simp [RetainedVariational.criticalRegularPeriodReduction, map_add, map_intCast]
  · refine dinf_le_iff.2 fun μ ↦ ?_
    rw [add_sub_cancel_right]
    exact (cd_intCast_le _).trans (dinf_le_iff.1 h μ)

namespace CubeGrid

variable {g : CubeGrid n} {g' : CubeGrid n'} (hs : g'.side = g.side)

omit [NeZero n] [NeZero n'] in
include hs in
/-- Divisibility of the periods in cube units (Core `def:grid-maps`(i)). -/
theorem num_dvd_num (hd : n ∣ n') : g.num ∣ g'.num := by
  apply Nat.dvd_of_mul_dvd_mul_left g.side_pos
  rwa [g.side_mul_num, ← hs, g'.side_mul_num]

/-- The centre of a cube projects to the centre of the projected cube. -/
theorem criticalRegularPeriodReduction_centre (c : g'.Idx) :
    red hd (g'.centre c) = g.centre (red (num_dvd_num hs hd) c) := by
  funext μ
  have h := ZMod.coe_valMinAbs (c μ)
  simp only [RetainedVariational.criticalRegularPeriodReduction, centre]
  rw [blockCtr_eq_intCast g'.side_mul_num h, map_intCast, hs]
  symm
  apply blockCtr_eq_intCast g.side_mul_num
  exact (map_intCast (ZMod.castHom (num_dvd_num hs hd) (ZMod g.num)) _).symm.trans
    (congrArg _ h)

/-- The sites of a single cube project onto the corresponding cube (Core `def:grids`). -/
theorem image_sites_criticalRegularPeriodReduction (c : g'.Idx) :
    (g'.sites c).image (red hd) = g.sites (red (num_dvd_num hs hd) c) := by
  ext y
  rw [sites, sites, mem_siteBox, ← criticalRegularPeriodReduction_centre hd hs, ← hs, mem_image]
  simp only [mem_siteBox]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (RetainedVariational.dinf_criticalRegularPeriodReduction_le hd z _).trans hz
  · intro hy
    obtain ⟨z, hz, hz'⟩ := exists_criticalRegularPeriodReduction_eq_of_dinf_le hd hy
    exact ⟨z, hz', hz⟩

/-- Taking the cube of a site commutes with projection (Core `def:grid-maps`(i)). -/
theorem cubeOf_criticalRegularPeriodReduction (x : Site n') :
    g.cubeOf (red hd x) = red (num_dvd_num hs hd) (g'.cubeOf x) := by
  apply mem_sites.1
  rw [← image_sites_criticalRegularPeriodReduction hd hs]
  exact mem_image_of_mem _ (mem_sites_cubeOf x)

/-- A union of cubes projects onto the union of the projected cubes
(Core `def:grid-maps`(i), [WL] §6). -/
theorem image_unionSites_criticalRegularPeriodReduction (Y : Finset g'.Idx) :
    (g'.unionSites Y).image (red hd) = g.unionSites (Y.image (red (num_dvd_num hs hd))) := by
  rw [unionSites_eq_biUnion, unionSites_eq_biUnion, biUnion_image, image_biUnion]
  exact biUnion_congr rfl fun c _ ↦ image_sites_criticalRegularPeriodReduction hd hs c

/-- If distinct cubes have distinct projections, the covering map is injective on all their
sites. Inside one cube the diameter is strictly less than the smaller period ([WL] §6). -/
theorem injOn_unionSites_criticalRegularPeriodReduction {Y : Finset g'.Idx}
    (hY : Set.InjOn (red (num_dvd_num hs hd)) Y) :
    Set.InjOn (red hd) (g'.unionSites Y) := by
  intro x hx y hy hxy
  have he : g'.cubeOf x = g'.cubeOf y := by
    apply hY (mem_unionSites.1 hx) (mem_unionSites.1 hy)
    rw [← cubeOf_criticalRegularPeriodReduction hd hs,
      ← cubeOf_criticalRegularPeriodReduction hd hs, hxy]
  apply RetainedVariational.eq_of_criticalRegularPeriodReduction_eq hd hxy
  refine (dinf_le_side_sub_one he).trans_lt ?_
  rw [hs]
  exact (Nat.sub_lt g.side_pos one_pos).trans_le
    (Nat.le_of_dvd (NeZero.pos _) ⟨g.num, g.side_mul_num.symm⟩)

/-- All copies of the cubes of a region give precisely its full inverse image ([WL] §6). -/
theorem unionSites_periodPreimage (X : Finset g.Idx) :
    g'.unionSites (periodPreimage (num_dvd_num hs hd) X) = periodPreimage hd (g.unionSites X) := by
  ext x
  rw [mem_unionSites, mem_periodPreimage, mem_periodPreimage, mem_unionSites,
    cubeOf_criticalRegularPeriodReduction hd hs]

include hs in
/-- Unions of cubes lift to unions of cubes ([WL] §6, Core `def:label`(i),(iii)). -/
theorem IsUnion.periodPreimage {X : Finset (Site n)} (h : g.IsUnion X) :
    g'.IsUnion (periodPreimage hd X) := by
  obtain ⟨Y, rfl⟩ := isUnion_iff_exists.1 h
  rw [← unionSites_periodPreimage hd hs]
  exact isUnion_unionSites _

include hs in
/-- Removing layers commutes with periodic pullback, as needed for Core `def:density`(i). -/
theorem shrinkSites_periodPreimage (X : Finset (Site n)) (r : ℕ) :
    g'.shrinkSites (periodPreimage hd X) r = periodPreimage hd (g.shrinkSites X r) := by
  ext x
  have e := num_dvd_num hs hd
  simp only [shrinkSites, mem_periodPreimage, mem_unionSites, Cubes.mem_shrink, mem_inner,
    cubeOf_criticalRegularPeriodReduction hd hs]
  constructor
  · intro h c hc y hy
    obtain ⟨b, rfl, hb⟩ := exists_criticalRegularPeriodReduction_eq_of_dinf_le e hc.symm
    rw [← image_sites_criticalRegularPeriodReduction hd hs] at hy
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
    exact (mem_periodPreimage hd).1 (h b (Cubes.Near.symm hb) hz)
  · intro h b hb z hz
    refine (mem_periodPreimage hd).2 (h (red e b)
      ((RetainedVariational.dinf_criticalRegularPeriodReduction_le e _ _).trans hb) ?_)
    rw [← image_sites_criticalRegularPeriodReduction hd hs]
    exact mem_image_of_mem _ hz

end CubeGrid

end Grids

namespace Cubes

variable {n n' : ℕ} [NeZero n'] (hd : n ∣ n') {c : Site n} {b : Site n'}
  {l : Fin 4 → ℕ}

/-- On a box of at most one period in each direction the offsets survive projection. -/
private theorem box_offset {x : Site n'} (hx : x ∈ box b (fun μ ↦ min (l μ) n)) (μ : Fin 4) :
    (red hd x μ - red hd b μ).val = (x μ - b μ).val := by
  have h := (lt_min_iff.1 (mem_arc.1 (mem_box.1 hx μ))).2
  simp only [RetainedVariational.criticalRegularPeriodReduction, ← map_sub]
  conv_lhs => rw [← ZMod.natCast_zmod_val (x μ - b μ), map_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt h]

/-- One period per coordinate makes projection injective, including for full arcs. -/
theorem injOn_box_criticalRegularPeriodReduction (b : Site n') (l : Fin 4 → ℕ) :
    Set.InjOn (red hd) (box b fun μ ↦ min (l μ) n) := by
  intro x hx y hy he
  funext μ
  have h : x μ - b μ = y μ - b μ := by
    apply ZMod.val_injective
    rw [← box_offset hd hx, ← box_offset hd hy, he]
  exact sub_left_injective h

variable [NeZero n]

/-- Each copy of a relic box projects onto the entire original box (Core `def:label`). -/
theorem image_box_criticalRegularPeriodReduction (b : Site n') (l : Fin 4 → ℕ) :
    (box b (fun μ ↦ min (l μ) n)).image (red hd) = box (red hd b) l := by
  ext y
  constructor
  · rintro hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    refine mem_box.2 fun μ ↦ mem_arc.2 ?_
    rw [box_offset hd hx]
    exact (lt_min_iff.1 (mem_arc.1 (mem_box.1 hx μ))).1
  · intro hy
    refine mem_image.2 ⟨fun μ ↦ ((y μ - red hd b μ).val : ZMod n') + b μ,
      mem_box.2 fun μ ↦ mem_arc.2 ?_, ?_⟩
    · have h := ZMod.val_lt (y μ - red hd b μ)
      rw [add_sub_cancel_right, ZMod.val_natCast,
        Nat.mod_eq_of_lt (h.trans_le (Nat.le_of_dvd (NeZero.pos n') hd))]
      exact lt_min (mem_arc.1 (mem_box.1 hy μ)) h
    · funext μ
      simp only [RetainedVariational.criticalRegularPeriodReduction, map_add, map_natCast,
        ZMod.natCast_zmod_val, sub_add_cancel]

/-- A site above a box determines the unique lift of its corner ([WL] §6). -/
theorem existsUnique_mem_box {x : Site n'} (hx : red hd x ∈ box c l) :
    ∃! b, red hd b = c ∧ x ∈ box b (fun μ ↦ min (l μ) n) := by
  refine ⟨fun μ ↦ x μ - ((red hd x μ - c μ).val : ZMod n'), ⟨?_, ?_⟩, ?_⟩
  · funext μ
    simp only [RetainedVariational.criticalRegularPeriodReduction, map_sub, map_natCast,
      ZMod.natCast_zmod_val, sub_sub_cancel]
  · refine mem_box.2 fun μ ↦ mem_arc.2 ?_
    have h := ZMod.val_lt (red hd x μ - c μ)
    rw [sub_sub_cancel, ZMod.val_natCast,
      Nat.mod_eq_of_lt (h.trans_le (Nat.le_of_dvd (NeZero.pos n') hd))]
    exact lt_min (mem_arc.1 (mem_box.1 hx μ)) h
  · rintro b ⟨rfl, hb⟩
    funext μ
    rw [box_offset hd hb, ZMod.natCast_zmod_val, sub_sub_cancel]

end Cubes

variable {C : CubeSystem} {m j : ℕ} (hm : C.mT ≤ m)

namespace CubeSystem.IsRelicBox

variable {X : Finset (Site C.size)} (h : C.IsRelicBox j X)

include h in
/-- Split the inverse image of a relic region into disjoint boxes, each mapping onto the
original region bijectively ([WL] "The two tori of the clause (vi)", Core after `def:label`). -/
theorem exists_copies :
    ∃ B : Finset (Finset (Site (C.onTorus m hm).size)),
      (∀ Y ∈ B, (C.onTorus m hm).IsRelicBox j Y ∧
        Set.BijOn (red (size_dvd_size_onTorus hm)) Y X) ∧
      ∀ x, red (size_dvd_size_onTorus hm) x ∈ X → ∃! Y, Y ∈ B ∧ x ∈ Y := by
  obtain ⟨hj, c, l, hl, rfl⟩ := h
  let g := C.r j hj
  let g' := (C.onTorus m hm).r j hj
  have hd := size_dvd_size_onTorus (C := C) hm
  have hs : g'.side = g.side := rfl
  have e := CubeGrid.num_dvd_num hs hd
  let a := fun μ ↦ min (l μ) g.num
  let B := fun b ↦ g'.unionSites (Cubes.box b a)
  refine ⟨(univ.filter fun b ↦ red e b = c).image B, ?_, ?_⟩
  · intro Y hY
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hY
    refine ⟨⟨hj, b, a, fun μ ↦ ⟨le_min (hl μ).1 (NeZero.pos g.num),
      (min_le_left _ _).trans (hl μ).2⟩, rfl⟩, ?_⟩
    have hc := (mem_filter.1 hb).2
    have him : (B b).image (red hd) = g.unionSites (Cubes.box c l) := by
      rw [← hc, ← Cubes.image_box_criticalRegularPeriodReduction]
      exact CubeGrid.image_unionSites_criticalRegularPeriodReduction hd hs _
    rw [← him, coe_image]
    exact (CubeGrid.injOn_unionSites_criticalRegularPeriodReduction hd hs
      (Cubes.injOn_box_criticalRegularPeriodReduction e b l)).bijOn_image
  · intro x hx
    have hx' := CubeGrid.mem_unionSites.1 hx
    rw [CubeGrid.cubeOf_criticalRegularPeriodReduction hd hs] at hx'
    obtain ⟨b, ⟨hb, hx⟩, hu⟩ := Cubes.existsUnique_mem_box e hx'
    refine ⟨B b, ⟨mem_image.2 ⟨b, mem_filter.2 ⟨mem_univ _, hb⟩, rfl⟩,
      CubeGrid.mem_unionSites.2 hx⟩, ?_⟩
    rintro Y ⟨hY, hy⟩
    obtain ⟨d, hd', rfl⟩ := mem_image.1 hY
    exact congrArg B (hu d ⟨(mem_filter.1 hd').2, CubeGrid.mem_unionSites.1 hy⟩)

/-- The separate copies of a relic box on the larger torus ([WL] §6). -/
def copies (h : C.IsRelicBox j X) : Finset (Finset (Site (C.onTorus m hm).size)) :=
  (h.exists_copies hm).choose

/-- Projection maps each separate relic box bijectively onto the original. -/
theorem of_mem_copies {Y} (hY : Y ∈ h.copies hm) :
    (C.onTorus m hm).IsRelicBox j Y ∧ Set.BijOn (red (size_dvd_size_onTorus hm)) Y X :=
  (h.exists_copies hm).choose_spec.1 Y hY

/-- Each site above the relic lies in exactly one copy. -/
theorem existsUnique_copy {x} (hx : red (size_dvd_size_onTorus hm) x ∈ X) :
    ∃! Y, Y ∈ h.copies hm ∧ x ∈ Y :=
  (h.exists_copies hm).choose_spec.2 x hx

/-- Projection sends each site of a copy to the given relic. -/
theorem criticalRegularPeriodReduction_mem {Y} (hY : Y ∈ h.copies hm) {x} (hx : x ∈ Y) :
    red (size_dvd_size_onTorus hm) x ∈ X :=
  (h.of_mem_copies hm hY).2.mapsTo hx

end CubeSystem.IsRelicBox

namespace Label

variable {k : ℕ} (ℓ : Label C k)

/-- The relic regions of the lifted label, one pair for each separate copy ([WL] §6). -/
def liftRelics : Finset (ℕ × Finset (Site (C.onTorus m hm).size)) :=
  ℓ.relics.attach.biUnion fun r ↦
    ((ℓ.relic_box _ r.2).copies hm).image (Prod.mk r.val.1)

/-- Membership means being a copy of some original relic at this scale (Core `def:label`). -/
theorem mem_liftRelics {j Y} :
    (j, Y) ∈ ℓ.liftRelics hm ↔
      ∃ X, ∃ h : (j, X) ∈ ℓ.relics, Y ∈ (ℓ.relic_box _ h).copies hm := by
  constructor
  · intro h
    obtain ⟨⟨⟨i, X⟩, hX⟩, _, h⟩ := mem_biUnion.1 h
    obtain ⟨Z, hZ, he⟩ := mem_image.1 h
    cases he
    exact ⟨X, hX, hZ⟩
  · rintro ⟨X, hX, hY⟩
    exact mem_biUnion.2 ⟨⟨(j, X), hX⟩, mem_attach _ _, mem_image.2 ⟨Y, hY, rfl⟩⟩

/-- **The lifted label** `ℓ♯` of [WL] "The two tori of the clause (vi)".
All regions lift periodically, with a separate relic for each copy of a box. -/
def lift : Label (C.onTorus m hm) k where
  ord_le := ℓ.ord_le
  Ω j := periodPreimage (CubeSystem.size_dvd_size_onTorus hm) (ℓ.Ω j)
  Λ j := periodPreimage (CubeSystem.size_dvd_size_onTorus hm) (ℓ.Λ j)
  S j := periodPreimage (CubeSystem.size_dvd_size_onTorus hm) (ℓ.S j)
  Ω_zero := by ext; simp [ℓ.Ω_zero]
  Λ_zero := by ext; simp [ℓ.Λ_zero]
  S_zero := by ext; simp [ℓ.S_zero]
  Ω_of_lt j hj := by ext; simp [ℓ.Ω_of_lt j hj]
  Λ_of_lt j hj := by ext; simp [ℓ.Λ_of_lt j hj]
  S_of_lt j hj := by ext; simp [ℓ.S_of_lt j hj]
  isUnion_Ω j hj := (ℓ.isUnion_Ω j hj).periodPreimage _ (by rfl)
  isUnion_Λ j hj := (ℓ.isUnion_Λ j hj).periodPreimage _ (by rfl)
  Λ_subset_Ω j := periodPreimage_mono _ (ℓ.Λ_subset_Ω j)
  Ω_succ_subset_Λ j := periodPreimage_mono _ (ℓ.Ω_succ_subset_Λ j)
  sep j hj hjk := by
    rw [← periodPreimage_compl]
    exact (ℓ.sep j hj hjk).periodPreimage _
  isUnion_S j hj := (ℓ.isUnion_S j hj).periodPreimage _ (by rfl)
  S_subset_Ω j := periodPreimage_mono _ (ℓ.S_subset_Ω j)
  disjoint_S_Λ j := disjoint_left.2 fun _ hx hy ↦ disjoint_left.1 (ℓ.disjoint_S_Λ j)
    ((mem_periodPreimage _).1 hx) ((mem_periodPreimage _).1 hy)
  relics := ℓ.liftRelics hm
  relic_scale := by
    rintro ⟨j, Y⟩ hY
    obtain ⟨X, hX, -⟩ := (ℓ.mem_liftRelics hm).1 hY
    exact ℓ.relic_scale _ hX
  relic_subset_Ω := by
    rintro ⟨j, Y⟩ hY x hx
    obtain ⟨X, hX, h⟩ := (ℓ.mem_liftRelics hm).1 hY
    apply (mem_periodPreimage _).2
    apply ℓ.relic_subset_Ω _ hX
    exact (ℓ.relic_box _ hX).criticalRegularPeriodReduction_mem hm h hx
  relic_disjoint_Λ := by
    rintro ⟨j, Y⟩ hY
    obtain ⟨X, hX, h⟩ := (ℓ.mem_liftRelics hm).1 hY
    refine disjoint_left.2 fun x hx hy ↦ disjoint_left.1 (ℓ.relic_disjoint_Λ _ hX) ?_
      ((mem_periodPreimage _).1 hy)
    exact (ℓ.relic_box _ hX).criticalRegularPeriodReduction_mem hm h hx
  relic_box := by
    rintro ⟨j, Y⟩ hY
    obtain ⟨X, hX, h⟩ := (ℓ.mem_liftRelics hm).1 hY
    exact ((ℓ.relic_box _ hX).of_mem_copies hm h).1
  relic_disjoint := by
    rintro ⟨i, Y⟩ hY ⟨j, Z⟩ hZ hne
    obtain ⟨A, hA, h⟩ := (ℓ.mem_liftRelics hm).1 hY
    obtain ⟨B, hB, h'⟩ := (ℓ.mem_liftRelics hm).1 hZ
    refine disjoint_left.2 fun x hx hy ↦ ?_
    have ha := (ℓ.relic_box _ hA).criticalRegularPeriodReduction_mem hm h hx
    have hb := (ℓ.relic_box _ hB).criticalRegularPeriodReduction_mem hm h' hy
    by_cases e : (i, A) = (j, B)
    · cases e
      exact hne (congrArg (Prod.mk i) (((ℓ.relic_box _ hA).existsUnique_copy hm ha).unique
        ⟨h, hx⟩ ⟨h', hy⟩))
    · exact disjoint_left.1 (ℓ.relic_disjoint _ hA _ hB e) ha hb

@[simp]
theorem lift_Ω (j : ℕ) :
    (ℓ.lift hm).Ω j = periodPreimage (CubeSystem.size_dvd_size_onTorus hm) (ℓ.Ω j) := rfl

@[simp]
theorem lift_Λ (j : ℕ) :
    (ℓ.lift hm).Λ j = periodPreimage (CubeSystem.size_dvd_size_onTorus hm) (ℓ.Λ j) := rfl

@[simp]
theorem lift_S (j : ℕ) :
    (ℓ.lift hm).S j = periodPreimage (CubeSystem.size_dvd_size_onTorus hm) (ℓ.S j) := rfl

@[simp]
theorem lift_relics : (ℓ.lift hm).relics = ℓ.liftRelics hm := rfl

/-- The trivial label lifts to the trivial label ([WL] §6, `ℓ₀♯ = ℓ₀`). -/
@[simp]
theorem lift_top (hk : k ≤ C.k) :
    (top C k hk).lift hm = top (C.onTorus m hm) k hk := by
  refine Label.ext ?_ ?_ ?_ (by simp [liftRelics, top])
  all_goals funext i; ext; by_cases hi : i ≤ k <;> simp [top, hi]

/-- A site of a relic region lifts into a relic of the same scale, and conversely. -/
theorem mem_lift_relic_iff (j : ℕ) (x : Site (C.onTorus m hm).size) :
    (∃ Y, (j, Y) ∈ (ℓ.lift hm).relics ∧ x ∈ Y) ↔
      ∃ X, (j, X) ∈ ℓ.relics ∧ red (CubeSystem.size_dvd_size_onTorus hm) x ∈ X := by
  constructor
  · rintro ⟨Y, hY, hx⟩
    obtain ⟨X, hX, h⟩ := (ℓ.mem_liftRelics hm).1 hY
    exact ⟨X, hX, (ℓ.relic_box _ hX).criticalRegularPeriodReduction_mem hm h hx⟩
  · rintro ⟨X, hX, hx⟩
    obtain ⟨Y, ⟨hY, hy⟩, -⟩ := (ℓ.relic_box _ hX).existsUnique_copy hm hx
    exact ⟨Y, (ℓ.mem_liftRelics hm).2 ⟨X, hX, hY⟩, hy⟩

/-- Interior regions lift periodically (Core `def:density`(i)). -/
@[simp]
theorem lift_innerΛ (j : ℕ) (hj : j ≤ C.k) :
    (ℓ.lift hm).innerΛ j hj =
      periodPreimage (CubeSystem.size_dvd_size_onTorus hm) (ℓ.innerΛ j hj) := by
  exact CubeGrid.shrinkSites_periodPreimage _ (by rfl) _ _

/-- Pullback along the covering map preserves the cutoff conditions of Core
`def:density`(i) on the lifted label. -/
theorem AreCutoffs.lift {ℓ : Label C k} {φ : ℕ → Site C.size → ℝ} (h : ℓ.AreCutoffs φ) :
    (ℓ.lift hm).AreCutoffs (fun j ↦ φ j ∘ red (CubeSystem.size_dvd_size_onTorus hm)) := by
  intro j hj hj₁ hjk
  have hφ := h j hj hj₁ hjk
  refine ⟨fun _ ↦ hφ.nonneg _, fun _ ↦ hφ.le_one _, fun x hx ↦ hφ.eq_zero _ ?_,
    fun x hx ↦ hφ.eq_one _ ?_⟩
  · simpa using hx
  · rw [ℓ.lift_innerΛ hm j hj] at hx
    exact (mem_periodPreimage _).1 hx

end Label

/-- The position-dependent inverse squared coupling commutes with pullback of the cutoff
family along any map of sites ([WL] `eq:position-coupling`). -/
theorem invCouplingSq_comp {n n' : ℕ} (g : ℕ → ℝ) (φ : ℕ → Site n → ℝ)
    (f : Site n' → Site n) (k : ℕ) (x : Site n') :
    invCouplingSq g (fun j ↦ φ j ∘ f) k x = invCouplingSq g φ k (f x) := by
  simp only [invCouplingSq_eq, Function.comp_apply]

namespace TermAction

variable {N : ℕ} {P P' : Type*} (T : TermAction N C P) (U : TermAction N (C.onTorus m hm) P')

/-- Install the pullbacks of `T`'s cutoffs in `U` ([WL] `lem:action-two-tori`).
All other data, including pending variables and the families of terms, come from `U`. -/
@[simps R collected B const relic]
def liftCutoffs : TermAction N (C.onTorus m hm) P' :=
  { U with cutoff := fun j ↦ T.cutoff j ∘ red (CubeSystem.size_dvd_size_onTorus hm) }

@[simp]
theorem liftCutoffs_cutoff_apply (j : ℕ) (x : Site (C.onTorus m hm).size) :
    (T.liftCutoffs hm U).cutoff j x = T.cutoff j (red (CubeSystem.size_dvd_size_onTorus hm) x) :=
  rfl

/-- Lifted cutoffs satisfy Core `def:density`(i) for the lifted label. -/
theorem areCutoffs_lift {k : ℕ} {ℓ : Label C k} (h : ℓ.AreCutoffs T.cutoff) :
    (ℓ.lift hm).AreCutoffs (T.liftCutoffs hm U).cutoff :=
  h.lift hm

/-- For the cutoffs installed by `liftCutoffs`, the inverse squared coupling is the pullback
of the original one ([WL] `lem:action-two-tori`). Identifying these cutoffs with those of the
density's term `ℓ♯` on the cover is a separate step. -/
@[simp]
theorem invCouplingSq_lift (g : ℕ → ℝ) (k : ℕ) (x : Site (C.onTorus m hm).size) :
    invCouplingSq g (T.liftCutoffs hm U).cutoff k x =
      invCouplingSq g T.cutoff k (red (CubeSystem.size_dvd_size_onTorus hm) x) :=
  invCouplingSq_comp g T.cutoff (red (CubeSystem.size_dvd_size_onTorus hm)) k x

end TermAction

end CoreLean.WilsonLoop
