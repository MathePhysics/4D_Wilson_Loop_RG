module

public import CoreLean.WilsonLoop.Core.BoxWeightDistance
public import CoreLean.WilsonLoop.Core.CubeComparison
public import CoreLean.WilsonLoop.Core.StageBoundaryRegion
public import CoreLean.WilsonLoop.Core.WilsonTail

/-!
# Cubes for the restriction in the Wilson tail — `lem:wilson-tail`

## Main definitions and statements

* `Label.wilsonRegion` picks the cubes in the support within three quarters of the shell width
  of a plaquette.
* `Label.IsSmallOld.disjoint_wilsonRegion_treatedBox` separates this support from the treated box
  for the third bracket.
* `Label.wilsonRegion_distance` puts the inner corners in the top layer and gives the distance
  to all lower layer bonds of the minimal sequence.

## Implementation notes

For (3) take as the plaquette set all plaquettes of the support with `ζ_X ≠ 1`, allowing
zero weights. This includes the outer collar, so a newly exposed boundary of the restriction
lies well inside `X`. Only the plaquettes of nonzero weight enter the action estimate.

## References

Core, `lem:wilson-tail` (The restriction and (3)), `lem:reduced-regions`(ii), `def:box-weight`,
`def:minimal-sequence`, `lem:distance`(i).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.Label

open Blocks

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (X : Finset (C.pi n ℓ.ord_le).Idx)

local notation "W" => CubeGrid.unionSites (C.pi n ℓ.ord_le) X
local notation "width" => C.M * C.R n * C.L ^ n

/-- **The common support `Z`** (Core, `lem:wilson-tail`). Here `X` indexes the cubes of `π_n`
inside both supports. A cube is retained if it meets the closed `3ℓ/4` neighbourhood of a corner. -/
def wilsonRegion (Pl : Finset (Site C.size × Fin 4 × Fin 4)) : Finset (Site C.size) :=
  (C.pi n ℓ.ord_le).unionSites (X.filter fun c ↦ ∃ p ∈ Pl,
    ∃ z ∈ plaqCorners p.1 p.2.1 p.2.2, ∃ y ∈ (C.pi n ℓ.ord_le).sites c,
      4 * dinf z y ≤ 3 * width)

/-- **The plaquettes for (3)** (Core, `lem:wilson-tail`), before dropping zero weights. -/
def wilsonBoxPlaquettes : Finset (Site C.size × Fin 4 × Fin 4) :=
  (plaquettesIn W).filter fun p ↦ ℓ.boxActionWeight X p ≠ 1

variable {ℓ X} {Pl : Finset (Site C.size × Fin 4 × Fin 4)}
  {p : Site C.size × Fin 4 × Fin 4} {z x : Site C.size} {P : OperationParams}

/-- The cubes selected in `lem:wilson-tail` lie in the original support. -/
theorem wilsonRegion_subset : ℓ.wilsonRegion X Pl ⊆ W :=
  CubeGrid.unionSites_mono (filter_subset _ _)

/-- **Every site in the common support near a tested corner is retained** (`lem:wilson-tail`). -/
theorem mem_wilsonRegion (hp : p ∈ Pl) (hz : z ∈ plaqCorners p.1 p.2.1 p.2.2)
    (hx : x ∈ W) (hd : 4 * dinf z x ≤ 3 * width) : x ∈ ℓ.wilsonRegion X Pl :=
  CubeGrid.mem_unionSites.2 (mem_filter.2
    ⟨CubeGrid.mem_unionSites.1 hx, p, hp, z, hz, x, CubeGrid.mem_sites_cubeOf _, hd⟩)

/-- The side of a cube of `π_n` is at most the width of a shell (`def:grids`). -/
private theorem pi_side_le_width : (C.pi n ℓ.ord_le).side ≤ width := by
  rw [CubeSystem.pi_side]
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _))

/-- **The box lies outside the restriction for (3)** (Core, `lem:reduced-regions`(ii),
`lem:wilson-tail`). Even the diameter of a retained cube costs at most one shell width. -/
theorem IsSmallOld.disjoint_wilsonRegion_treatedBox (hX : ℓ.IsSmallOld P X) :
    Disjoint (ℓ.wilsonRegion X (ℓ.wilsonBoxPlaquettes X)) (ℓ.treatedBox P X) := by
  refine disjoint_left.2 fun x hx hxΛ ↦ ?_
  obtain ⟨-, p, hp, z, hz, y, hy, hd⟩ := mem_filter.1 (CubeGrid.mem_unionSites.1 hx)
  obtain ⟨hp, hζ⟩ := mem_filter.1 hp
  have h := hX.le_dinf_of_boxActionWeight_ne_one (mem_plaquettesIn.1 hp).1.ne hζ hz
    (z := x) (mem_siteNbhd.2 ⟨x, hxΛ, by simp⟩)
  have := CubeGrid.dinf_le_side_sub_one_of_mem_sites hy (CubeGrid.mem_sites_cubeOf x)
  have := pi_side_le_width (ℓ := ℓ)
  have := dinf_triangle z y x
  have := C.one_le_M_mul_R_mul_pow n
  omega

/-- **A discarded cube is deep inside `X`** (Core, `lem:wilson-tail`(3)). A plaquette based
at the centre of a cube close to the complement has `ζ_X = 0`, so the cube is retained. -/
theorem le_dinf_of_notMem_wilsonRegion (hx : x ∈ W)
    (ho : x ∉ ℓ.wilsonRegion X (ℓ.wilsonBoxPlaquettes X)) {y : Site C.size} (hy : y ∉ W) :
    width < dinf x y := by
  by_contra! hd
  let g := C.pi n ℓ.ord_le
  let c := g.cubeOf x
  let q : Site C.size × Fin 4 × Fin 4 := (g.centre c, 0, 1)
  have hside : 3 ≤ g.side := by
    have hm : C.L ^ 1 ≤ C.M :=
      Nat.pow_le_pow_right C.L_pos (by have := C.eM₂_add_two_le; omega)
    rw [pow_one] at hm
    rw [CubeSystem.pi_side]
    exact C.three_le_L.trans (hm.trans (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)))
  have hq : q ∈ plaquettesIn W := by
    refine mem_plaquettesIn.2 ⟨show (0 : Fin 4) < 1 by decide,
      fun z hz ↦ CubeGrid.isUnion_unionSites X x hx ?_⟩
    have hz' : dinf z q.1 ≤ 1 := dinf_le_iff.2 <| Cubes.near_iff.1 <|
      touch_of_corners (show (0 : Fin 4) ≠ 1 by decide) (by simpa [q, plaqCorners] using hz)
        (.inl rfl)
    exact mem_siteBox.2 (hz'.trans (by change 1 ≤ (g.side - 1) / 2; omega))
  have hζ : ℓ.boxActionWeight X q = 0 := by
    apply boxActionWeight_eq_zero_of_dinf_le (mem_plaqCorners_self _ _ _) hy
    have hx' : dinf x q.1 ≤ (g.side - 1) / 2 := mem_siteBox.1 (CubeGrid.mem_sites_cubeOf x)
    rw [dinf_comm] at hx'
    have hs : g.side ≤ width := pi_side_le_width (ℓ := ℓ)
    have := dinf_triangle q.1 x y
    have h : 2 * dinf q.1 y ≤ 3 * width := by omega
    have h' : 2 * (dinf q.1 y : ℝ) ≤ 3 * (width : ℕ) := by exact_mod_cast h
    linarith
  exact ho (CubeGrid.mem_unionSites.2 (mem_filter.2 ⟨CubeGrid.mem_unionSites.1 hx, q,
    mem_filter.2 ⟨hq, by simp [hζ]⟩, q.1, mem_plaqCorners_self _ _ _, q.1,
    CubeGrid.centre_mem_sites _, by simp⟩))

variable {eMc M₁ : ℕ} {heMc : eMc ≤ C.mT}

private theorem width_margin (hL : 28 ≤ C.L) (hM₂ : eMc ≤ C.eM₂) :
    32 * C.L ^ eMc * C.L ^ n ≤ width := by
  refine Nat.mul_le_mul_right _ (le_trans ?_ (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)))
  calc 32 * C.L ^ eMc ≤ C.L ^ 2 * C.L ^ eMc := Nat.mul_le_mul_right _ (by nlinarith)
    _ = C.L ^ (eMc + 2) := by ring
    _ ≤ C.M := Nat.pow_le_pow_right C.L_pos (by have := C.eM₂_add_two_le; omega)

/-- **Inner corners and the lower layers of the restriction** (Core, `lem:wilson-tail`,
`lem:distance`(i)). The half-width margin to the exterior survives the choice of cubes.
Deducting `4 M_c a_n` for a lower layer and one spacing for the centre of a cell still
leaves a quarter of the shell width. -/
theorem wilsonRegion_distance (hL : 28 ≤ C.L) (hM₂ : eMc ≤ C.eM₂) (hM₁ : M₁ ≤ C.L ^ eMc)
    (hp : p ∈ Pl) (hw : ℓ.wilsonInnerWeight X p ≠ 0) (hz : z ∈ plaqCorners p.1 p.2.1 p.2.2) :
    z ∈ ℓ.wilsonRegion X Pl ∧
    (minimalSeq C.toScales eMc M₁ (ℓ.wilsonRegion X Pl) heMc n ℓ.ord_le).toDomSeq.sc z = n ∧
    ∀ i (hi : i ≤ C.k), i ≠ n →
      ∀ c ∈ (minimalSeq C.toScales eMc M₁ (ℓ.wilsonRegion X Pl) heMc n ℓ.ord_le).layerBonds i hi,
        ∀ y ∈ bondEnds c, (C.M : ℝ) * C.R n / 4 ≤
          (minimalSeq C.toScales eMc M₁ (ℓ.wilsonRegion X Pl) heMc n ℓ.ord_le).siteDist
            (SmallFieldBlocks.bc
              (minimalSeq C.toScales eMc M₁ (ℓ.wilsonRegion X Pl) heMc n ℓ.ord_le).toDomSeq z)
            ((C.cells i hi).centre y) := by
  let Z := ℓ.wilsonRegion X Pl
  let D := minimalSeq C.toScales eMc M₁ Z heMc n ℓ.ord_le
  have hs := width_margin (n := n) hL hM₂
  have hl : C.L ^ n ≤ C.L ^ eMc * C.L ^ n :=
    Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)
  rw [mul_assoc] at hs
  have hd (y) (hy : y ∉ Z) : width ≤ 2 * dinf z y := by
    by_contra! h
    refine hy (mem_wilsonRegion hp hz ?_ (by omega))
    by_contra h'
    exact hw (ite_eq_right fun H ↦ h.not_ge (H z hz y (mem_compl.2 h')))
  have htop : D.Ω (n + 1) = ∅ := minimalSeq_Ω_succ
  have hsc : D.toDomSeq.sc z = n := by
    refine le_antisymm (not_lt.1 fun hlt ↦ ?_) ((D.toDomSeq.mem_iff _ _).1
      (D.mem_toDomSeq_Ω.2 ?_))
    · exact notMem_empty _ (htop ▸ D.mem_toDomSeq_Ω.1 ((D.toDomSeq.mem_iff _ _).2 hlt))
    rw [minimalSeq_Ω_of_le le_rfl]
    refine mem_minimalDomain_of_distGE (Nat.add_le_add heMc ℓ.ord_le) fun y hy v hv ↦ ?_
    obtain rfl := mem_singleton.1 hv
    have := hd y (mem_compl.1 hy)
    have hdepth := minimalDepth_le_four_mul (S := C.toScales) (by omega) hM₁ n
    rw [mul_assoc 4] at hdepth
    rw [dinf_comm y]
    omega
  refine ⟨mem_wilsonRegion hp hz (by_contra fun h ↦
    hw (wilsonInnerWeight_eq_zero_of_notMem hz h)) (by simp), hsc, ?_⟩
  intro i hi hin c hc y hy
  obtain ⟨v, hv, hvy⟩ := mem_siteNbhd.1
    (centre_mem_siteNbhd_of_mem_layerBonds_minimalSeq (by omega) hM₁ hin hc hy)
  have hv' := hd v (mem_compl.1 hv)
  have hbc : dinf z (SmallFieldBlocks.bc D.toDomSeq z) ≤ C.L ^ n := by
    rw [← hsc]
    exact (SmallFieldBlocks.dinf_bc_lt _ _).le
  have h₁ := dinf_triangle z (SmallFieldBlocks.bc D.toDomSeq z) v
  have h₂ := dinf_triangle (SmallFieldBlocks.bc D.toDomSeq z) ((C.cells i hi).centre y) v
  rw [mul_assoc 4] at hvy
  have h : width ≤ 4 * dinf (SmallFieldBlocks.bc D.toDomSeq z) ((C.cells i hi).centre y) := by
    omega
  refine le_trans ?_ (D.dinf_div_pow_le_siteDist htop _ _)
  rw [le_div_iff₀ (pow_pos (by exact_mod_cast C.L_pos) _), div_mul_eq_mul_div,
    div_le_iff₀ (by norm_num), mul_comm _ (4 : ℝ)]
  exact_mod_cast h

/-- **Inclusion of the domains of the restriction** (Core, `lem:wilson-tail`(2),(3)).
Localising a minimal sequence to a smaller union of cubes gives its minimal sequence. -/
theorem _root_.CoreLean.WilsonLoop.minimalSeq_Ω_mono {S : Scales} {eMc M₁ n : ℕ}
    {he : eMc ≤ S.mT} {hn : n ≤ S.k} {Y Y' : Finset (Site S.size)} (hY : Y ⊆ Y') (i : ℕ) :
    (minimalSeq S eMc M₁ Y he n hn).Ω i ⊆ (minimalSeq S eMc M₁ Y' he n hn).Ω i := by
  by_cases hi : i ≤ n
  · rw [minimalSeq_Ω_of_le hi, minimalSeq_Ω_of_le hi]
    exact minimalDomain_mono hY _
  · rw [minimalSeq_Ω, minimalΩ_of_lt (lt_of_not_ge hi)]
    exact empty_subset _

/-- **New bonds after removing deep cubes** (Core, `lem:wilson-tail`(3),(5)). If a layer
bond of the restriction is new, one end has been removed
from `Ω_{i+1}` by the cut. Both ends are near discarded cubes in the original top layer. -/
theorem top_of_notMem_layerBonds_of_cut {Z : Finset (Site C.size)} (hZ : Z ⊆ W)
    (hcut : ∀ u ∈ W \ Z, ∀ y ∉ W, width < dinf u y)
    (hL : 28 ≤ C.L) (hM₂ : eMc ≤ C.eM₂)
    (hM₁ : M₁ ≤ C.L ^ eMc) {i : ℕ} {hi : i ≤ C.k} {c : Fin 4 × Site (C.cellNum i)}
    (hc : c ∈ (minimalSeq C.toScales eMc M₁ Z heMc n ℓ.ord_le).layerBonds i hi)
    (ho : c ∉ (minimalSeq C.toScales eMc M₁ W heMc n ℓ.ord_le).layerBonds i hi) :
    i < n ∧ c ∈ C.bondsWithin i hi (minimalDomain C.toScales eMc M₁ W n) ∧
    ∀ v ∈ bondEnds c, ∃ u ∈ W \ Z,
      dinf u ((C.cells i hi).centre v) ≤ 4 * (C.L ^ eMc * C.L ^ n) + C.L ^ n := by
  let D := minimalSeq C.toScales eMc M₁ W heMc n ℓ.ord_le
  let D' := minimalSeq C.toScales eMc M₁ Z heMc n ℓ.ord_le
  have hΩ (j) : D'.Ω j ⊆ D.Ω j := minimalSeq_Ω_mono hZ j
  obtain ⟨hm, hl, hr⟩ := D'.mem_layerBonds.1 hc
  have he : ∃ y ∈ bondEnds c, (C.cells i hi).centre y ∈ D.Ω (i + 1) ∧
      (C.cells i hi).centre y ∉ D'.Ω (i + 1) := by
    by_contra! hn
    exact ho (D.mem_layerBonds.2 ⟨hm.imp (hΩ i ·) (hΩ i ·),
      fun h ↦ hl (hn _ (mem_bondEnds.2 (.inl rfl)) h),
      fun h ↦ hr (hn _ (mem_bondEnds.2 (.inr rfl)) h)⟩)
  obtain ⟨y, hy, hy₁, hy₂⟩ := he
  have hin : i < n := D.le_of_mem_Ω minimalSeq_Ω_succ hy₁
  rw [minimalSeq_Ω_of_le hin] at hy₁ hy₂
  obtain ⟨u, hu, huy⟩ := exists_dinf_le_of_not_distGE fun h ↦
    hy₂ (subset_minimalDomain_of_distGE_sdiff (singleton_subset_iff.2 hy₁) h (mem_singleton_self _))
  have hnear := huy.trans ((minimalDepth_le_four_mul (S := C.toScales) (by omega) hM₁ _).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos hin)))
  have key (v) (hv : v ∈ bondEnds c) :
      (C.cells i hi).centre v ∈ minimalDomain C.toScales eMc M₁ W n := by
    refine mem_minimalDomain_of_distGE (Nat.add_le_add heMc ℓ.ord_le) fun w hw t ht ↦ ?_
    obtain rfl := mem_singleton.1 ht
    have hw' := hcut u hu w (mem_compl.1 hw)
    have hdist := (C.cells i hi).dinf_centre_le_of_mem_bondEnds hy hv
    rw [Scales.cells_side] at hdist
    have hpow := Nat.pow_le_pow_right C.L_pos hin.le
    have hl : C.L ^ n ≤ C.L ^ eMc * C.L ^ n := Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)
    have hs := width_margin (n := n) hL hM₂
    have hdeep := minimalDepth_le_four_mul (S := C.toScales) (by omega) hM₁ n
    have := dinf_triangle u ((C.cells i hi).centre y) w
    have := dinf_triangle ((C.cells i hi).centre y) ((C.cells i hi).centre v) w
    rw [dinf_comm w]
    rw [mul_assoc 4] at hnear hdeep
    rw [mul_assoc] at hs
    omega
  refine ⟨hin, Scales.mem_bondsWithin.2 ⟨key _ (mem_bondEnds.2 (.inl rfl)),
    key _ (mem_bondEnds.2 (.inr rfl))⟩, fun v hv ↦ ⟨u, hu, ?_⟩⟩
  rw [mul_assoc 4] at hnear
  refine (dinf_triangle _ _ _).trans (Nat.add_le_add hnear ?_)
  have hdist := (C.cells i hi).dinf_centre_le_of_mem_bondEnds hy hv
  rw [Scales.cells_side] at hdist
  exact hdist.trans (Nat.pow_le_pow_right C.L_pos hin.le)

/-- **The references on the new bonds of (3) come from the top layer** (Core,
`lem:wilson-tail`). Every layer bond after restriction either belongs to the original layer
or has both ends in the original top layer. In the second case an end has been removed from
`Ω_{i+1}` by the cut, hence is near a discarded cube, far from the exterior of `X`. -/
theorem mem_layerBonds_or_top_wilsonBoxPlaquettes (hL : 28 ≤ C.L) (hM₂ : eMc ≤ C.eM₂)
    (hM₁ : M₁ ≤ C.L ^ eMc) {i : ℕ} {hi : i ≤ C.k} {c : Fin 4 × Site (C.cellNum i)}
    (hc : c ∈ (minimalSeq C.toScales eMc M₁ (ℓ.wilsonRegion X (ℓ.wilsonBoxPlaquettes X))
      heMc n ℓ.ord_le).layerBonds i hi) :
    c ∈ (minimalSeq C.toScales eMc M₁ W heMc n ℓ.ord_le).layerBonds i hi ∨
      i < n ∧ c ∈ C.bondsWithin i hi (minimalDomain C.toScales eMc M₁ W n) := by
  refine or_iff_not_imp_left.2 fun ho ↦ ?_
  have h := top_of_notMem_layerBonds_of_cut (ℓ := ℓ) (X := X) wilsonRegion_subset
    (fun _ hu _ ↦ le_dinf_of_notMem_wilsonRegion (mem_sdiff.1 hu).1 (mem_sdiff.1 hu).2)
    hL hM₂ hM₁ hc ho
  exact ⟨h.1, h.2.1⟩

end CoreLean.WilsonLoop.Label
