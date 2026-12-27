module

public import CoreLean.WilsonLoop.Core.HistoryRegularStep
public import CoreLean.WilsonLoop.Core.PlaquetteCells

/-!
# The data of an operation are regular in the layers — `prop:history-regular`(i), the operations

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) proves `prop:history-regular`(i) by an
induction on the formation of the label.  This file has the case of an operation (the paragraph "An
operation of an order `n`: the data" of the proof), up to the bound at the relic regions which the
operation forms.

Let an operation of the order `n` form the new label from `ℓ` with the treated components `𝒵`, let
`V` be the new data and `W` the data of `ℓ` which equal `V` on the bonds with no end in `𝒵^{∼-2}`.

* A plaquette of the data of a layer of the new label with no corner in `𝒵^{∼-2}` is a plaquette of
  the data of the same layer of `ℓ`, with the same bonds and the same averages.  Since
  `𝒵 \ 𝒵^{∼-2} ⊆ Ω_n`, the domains of the two labels have the same points off `𝒵^{∼-2}`.
* The others belong to the layer `n`, since `𝒵` lies in every domain `Ω_j`, `j ≤ n`, of the new
  label.  If a corner lies in a cube whose factor of the test function of the new label does not
  vanish, the test bounds the plaquette.
* Otherwise the corner in `𝒵^{∼-2}` lies in the set `Y^{∼-6}` of a relic region `(Y, n)` which the
  operation forms, and the plaquette lies in `Y`.  The bound there comes from the tests of
  `def:history`(iii)(c) and `prop:box-background`(i); it is a hypothesis of this file.

## Main statements

* `CoreLean.WilsonLoop.CubeSystem.plaqCornerSites_subset_of_mem_shrinkSites`: a plaquette with a
  corner in `S^{∼-d}`, `d ≥ 2`, lies in `S`.
* `CoreLean.WilsonLoop.Label.RChoice.TreatsSmallOld.region_sdiff_shrunkRegion_subset_Ω`:
  `𝒵 \ 𝒵^{∼-2} ⊆ Ω_n`.
* `CoreLean.WilsonLoop.Label.RChoice.TreatsSmallOld.supportPlus_rLabel_sdiff_subset`: off `𝒵^{∼-2}`
  the support `W⁺` of the new label lies in that of the old one.
* `CoreLean.WilsonLoop.Label.RChoice.TreatsSmallOld.plaqDev_dataPlaqField_rLabel`: the plaquettes
  of the data with no corner in `𝒵^{∼-2}` are those of the old label.
* `CoreLean.WilsonLoop.Label.RChoice.TreatsSmallOld.exists_mem_shrinkSites_of_notMem_inner`: a point
  of `𝒵` whose cube of `𝗌_n` carries no factor of the test function of the new label lies in the set
  `Y^{∼-6}` of a component `Y` of the second class.
* `CoreLean.WilsonLoop.HistoryTests.plaqDev_le_of_regionTest_ne_zero`: a plaquette with a corner in
  a cube whose factor of `χ_n` does not vanish is at most `2(1 + κ_s) ε_n` ("The top layer").
* `CoreLean.WilsonLoop.Label.isLayerRegularData_operation`: the case of an operation, from the bound
  at the plaquettes in the relic regions.

## References

* Core, `prop:history-regular`(i) and its proof, `def:history`(iii), `def:density`,
  `def:treated-components`, `lem:box-tests`, `eq:old-component`.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}
  {ℓ : Label C n}

/-- **A plaquette with a corner in `S^{∼-d}`, `d ≥ 2`, lies in `S`**, the operation `∼` being that
of `𝗋_n`: its corners are within `a_n` of each other, and `S^{∼-d}` is `d` sides of the cubes of
`𝗋_n` away from the complement of `S`. -/
theorem CubeSystem.plaqCornerSites_subset_of_mem_shrinkSites (C : CubeSystem) {hn : n ≤ C.k}
    {S : Finset (Site C.size)} {d : ℕ} (hd : 2 ≤ d) {p : Site (C.cellNum n) × Fin 4 × Fin 4}
    (hp : p.2.1 ≠ p.2.2) {z : Site C.size} (hz : z ∈ DomainSeq.plaqCornerSites n hn p)
    (hzS : z ∈ (C.r n hn).shrinkSites S d) : DomainSeq.plaqCornerSites n hn p ⊆ S := by
  intro x hx
  by_contra hxS
  have hfar := distGE_unionSites_shrink (g := C.r n hn) ((C.r n hn).inner S) d z hzS x
    (mem_compl.2 fun h ↦ hxS (unionSites_inner_subset S h))
  have hnear := DomainSeq.dinf_le_of_mem_plaqCornerSites hp hz hx
  have hside : C.L ^ n ≤ (C.r n hn).side :=
    Nat.le_of_dvd (C.r n hn).side_pos (C.cells_side_dvd_r hn)
  have hpos : 0 < C.L ^ n := pow_pos C.L_pos n
  have := Nat.mul_le_mul hd hside
  omega

/-! ### The new label off `𝒵^{∼-2}` -/

namespace Label.RChoice

variable {ρ : ℓ.RChoice} {P : OperationParams} (hLR : 27 < C.L * C.R n)

/-- **The sets `Y^{∼-6}` of the new label in `𝒵`** (Core, the new label after `lem:r-integrals`): a
point of `𝒵` in one of the sets `Y^{∼-6}` of the relic regions `(Y, n)` of the new label lies in
that of a component `Y` of the second class.  The relic regions of the old label which the new one
keeps miss `𝒵`. -/
theorem exists_mem_shrinkSites_of_mem_relicCores {z : Site C.size} (hz : z ∈ ρ.region)
    (h : z ∈ (ℓ.rLabel ρ hLR).relicCores) :
    ∃ Y ∈ ρ.treated \ ρ.first,
      z ∈ (C.r n ℓ.ord_le).shrinkSites ((C.pi n ℓ.ord_le).unionSites Y) 6 := by
  obtain ⟨q, hq, hzq⟩ := mem_relicCores.1 h
  rcases (mem_rLabel_relics ρ hLR).1 (mem_relicsAt.1 hq).1 with ⟨Y, hY, rfl⟩ | ⟨hq, hqZ⟩
  · exact ⟨Y, hY, hzq⟩
  · exact absurd hz (disjoint_left.1 (ρ.disjoint_region_of_relic hq hqZ)
      (shrinkSites_subset _ _ hzq))

namespace TreatsSmallOld

variable (hρ : ρ.TreatsSmallOld P)
include hρ

/-- **`𝒵 \ 𝒵^{∼-2} ⊆ Ω_n`** (Core, the proof of `prop:history-regular`), for treated components
which are small and old: `X \ Ω_n = W_{n-1}^{∼8} ⊆ X^{∼-2}` for each of them. -/
theorem region_sdiff_shrunkRegion_subset_Ω : ρ.region \ ρ.shrunkRegion ⊆ ℓ.Ω n := by
  intro x hx
  obtain ⟨hxZ, hxS⟩ := mem_sdiff.1 hx
  obtain ⟨X, hX, hxX⟩ := ρ.mem_region.1 hxZ
  by_contra hxΩ
  refine hxS (shrinkSites_mono (ρ.unionSites_subset_region hX) 2 ?_)
  refine (hρ X hX).oldNbhd_subset_shrinkSites_of_add_eq (k := 8) (by norm_num) ?_
  rw [← (hρ X hX).unionSites_sdiff_Ω_eq_oldNbhd]
  exact mem_sdiff.2 ⟨hxX, hxΩ⟩

/-- **Off `𝒵^{∼-2}` the domains of the new label are those of the old one**, up to the order `n`. -/
theorem mem_rLabel_Ω_iff {j : ℕ} (hj : j ≤ n) {x : Site C.size} (hx : x ∉ ρ.shrunkRegion) :
    x ∈ (ℓ.rLabel ρ hLR).Ω j ↔ x ∈ ℓ.Ω j := by
  rw [rLabel_Ω_of_le ρ hLR hj, mem_union, or_iff_left_iff_imp]
  exact fun h ↦ ℓ.toDomainSeq.Ω_anti hj
    (hρ.region_sdiff_shrunkRegion_subset_Ω (mem_sdiff.2 ⟨h, hx⟩))

/-- **Off `𝒵^{∼-2}` the support `W⁺` of the new label lies in that of the old one** (Core, the proof
of `prop:history-regular`: "the points near a component lying in it or in `Λ_n`").  A point of the
new support is in the old one, or within three sides of the cubes of `π₁` of a point of `𝒵`; in the
second case it lies in `𝒵`, or, `𝒵` being at the distance `M R_n a_n ≥ 3 M a₁` from the rest of
`Z_n`, in `Λ_n`. -/
theorem supportPlus_rLabel_sdiff_subset :
    (ℓ.rLabel ρ hLR).supportPlus \ ρ.shrunkRegion ⊆ ℓ.supportPlus := by
  intro x hx
  obtain ⟨hxW, hxS⟩ := mem_sdiff.1 hx
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [ℓ.supportPlus_of_ord_eq_zero rfl]
    exact mem_univ x
  rw [supportPlus_of_one_le _ hn, mem_unionSites, mem_enlargeIter] at hxW
  obtain ⟨c, hc, hcx⟩ := hxW
  have hΩW : ℓ.Ω 1 ⊆ ℓ.supportPlus :=
    (ℓ.Ω_one_subset_support hn).trans ℓ.support_subset_supportPlus
  have hcΩ : (C.pi 1 ((Nat.succ_le_of_lt hn).trans ℓ.ord_le)).centre c ∈ ℓ.Ω 1 ∪ ρ.region := by
    rw [← rLabel_Ω_of_le ρ hLR hn]
    exact mem_inner.1 hc (centre_mem_sites c)
  rcases mem_union.1 hcΩ with h | h
  · rw [supportPlus_of_one_le _ hn, mem_unionSites, mem_enlargeIter]
    refine ⟨c, mem_inner.2 ?_, hcx⟩
    have := (ℓ.isUnion_Ω 1 hn) _ h
    rwa [cubeOf_centre] at this
  · by_cases hxZ : x ∈ ρ.region
    · exact hΩW (ℓ.toDomainSeq.Ω_anti hn
        (hρ.region_sdiff_shrunkRegion_subset_Ω (mem_sdiff.2 ⟨hxZ, hxS⟩)))
    obtain ⟨X, hX, -⟩ := ρ.mem_region.1 h
    have hn2 : 2 ≤ n := by
      have h1 := (hρ X hX).isActive.oldOrder_lt_baseOrder
      have h2 := (hρ X hX).isActive.baseOrder_add_one_lt
      omega
    refine ℓ.Λ_subset_supportPlus ?_
    by_contra hxΛ
    have hfar := ρ.distGE_region _ h x (mem_sdiff.2 ⟨mem_compl.2 hxΛ, hxZ⟩)
    have hnear := near_cubeOf_iff_dinf_centre_le.1 hcx.symm
    rw [Blocks.dinf_comm, C.pi_side, pow_one] at hnear
    have hpow : C.L * C.L ≤ C.L ^ n := by
      rw [← pow_two]
      exact Nat.pow_le_pow_right C.L_pos hn2
    have hR : 1 ≤ C.R n := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hLR
    have hside : 3 * (C.M * C.L) ≤ C.M * C.R n * C.L ^ n :=
      calc 3 * (C.M * C.L) ≤ C.L * (C.M * C.L) := Nat.mul_le_mul_right _ C.three_le_L
        _ = C.M * 1 * (C.L * C.L) := by ring
        _ ≤ _ := by gcongr
    have hpos : 0 < C.M * C.L := Nat.mul_pos (by simp [CubeSystem.M, C.L_pos]) C.L_pos
    omega

variable {r : ℝ} {hr : G.IsLogRadius r} {V W : Data G C.toScales} {j : ℕ} {hj : j ≤ C.k}
  {p : Site (C.cellNum j) × Fin 4 × Fin 4}

/-- **A plaquette of the data of the new label with no corner in `𝒵^{∼-2}` is a plaquette of the
data of the same layer of the old label** (Core, the proof of `prop:history-regular`, "An operation
of an order `n`: the data"). -/
theorem mem_layerPlaquettes_of_rLabel (hjn : j ≤ n)
    (hp : p ∈ (ℓ.rLabel ρ hLR).toDomainSeq.layerPlaquettes j hj)
    (hpS : Disjoint (DomainSeq.plaqCornerSites j hj p) ρ.shrunkRegion) :
    p ∈ ℓ.toDomainSeq.layerPlaquettes j hj :=
  DomainSeq.mem_layerPlaquettes_of_iff hp
    (fun _ hx ↦ hρ.mem_rLabel_Ω_iff hLR hjn (disjoint_left.1 hpS hx))
    fun _ _ h ↦ Ω_subset_rLabel_Ω ρ hLR _ h

/-- **The plaquettes of the data of the new label with no corner in `𝒵^{∼-2}` are those of the old
label** (Core, the proof of `prop:history-regular`, "An operation of an order `n`: the data": "with
the same bonds and the same averages"), for data `V` and `W` which agree on the bonds of the layers
of the new label with no end in `𝒵^{∼-2}` (`def:history`(iii)(b)). -/
theorem plaqDev_dataPlaqField_rLabel
    (hVW : ∀ i (hi : i ≤ C.k), ∀ b ∈ (ℓ.rLabel ρ hLR).toDomainSeq.layerBonds i hi \
      C.bondsMeeting i hi ρ.shrunkRegion, V i b.1 b.2 = W i b.1 b.2) (hjn : j ≤ n)
    (hp : p ∈ (ℓ.rLabel ρ hLR).toDomainSeq.layerPlaquettes j hj)
    (hpS : Disjoint (DomainSeq.plaqCornerSites j hj p) ρ.shrunkRegion) :
    plaqDev (dataPlaqField hr (ℓ.rLabel ρ hLR).toDomainSeq V j hj) p =
      plaqDev (dataPlaqField hr ℓ.toDomainSeq W j hj) p := by
  have hcells : (C.cells n ℓ.ord_le).IsUnion ρ.shrunkRegionᶜ :=
    ((isUnion_unionSites _).of_dvd (C.cells_side_dvd_r ℓ.ord_le)).compl
  have h₁ := Data.EqOnLayers.eqOnBondsIn_dataPlaqField_of_containsPlaquetteBlocks (hr := hr)
    (D := (ℓ.rLabel ρ hLR).toDomainSeq) (W := ρ.shrunkRegionᶜ) (V := V) (V' := W)
    ⟨fun i hi b hb hb₁ hb₂ ↦ hVW i hi b (mem_sdiff.2 ⟨hb, fun h ↦
      (Scales.mem_bondsMeeting.1 h).elim (mem_compl.1 hb₁) (mem_compl.1 hb₂)⟩)⟩
    C.two_mul_L_le_mul_pow_eM
    (DomainSeq.containsPlaquetteBlocks_of_isUnion ℓ.ord_le hcells
      ((ℓ.rLabel ρ hLR).Ω_of_lt (n + 1) n.lt_succ_self)) hj hp
    fun x hx ↦ mem_compl.2 (disjoint_left.1 hpS hx)
  refine plaqDev_congr (eqOnBondsIn_toConfig_iff.2 fun b hb ↦ (h₁ b hb).trans ?_)
  obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
  exact dataPlaqField_apply_congr_of_iff _ _ hj <| or_congr
    (hρ.mem_rLabel_Ω_iff hLR hjn
      (disjoint_left.1 hpS (DomainSeq.centre_mem_plaqCornerSites_of_mem hj hb₁)))
    (hρ.mem_rLabel_Ω_iff hLR hjn
      (disjoint_left.1 hpS (DomainSeq.centre_mem_plaqCornerSites_of_mem hj hb₂)))

/-- **The cubes of `𝒵` without a factor of the test function of the new label** (Core, the proof of
`prop:history-regular`: "there remain the plaquettes all of whose corners lie in cubes of the set
`Y^{∼-6}` of a relic region `(Y, n)` of the new label"): if the cube of `𝗌_n` of a point `z` of `𝒵`
is not a cube of the test function of the new label, then `z` lies in `Y^{∼-6}` for a component `Y`
of the second class (`exists_mem_shrinkSites_of_mem_relicCores`). -/
theorem exists_mem_shrinkSites_of_notMem_inner {z : Site C.size} (hz : z ∈ ρ.region)
    (h : (C.s n ℓ.ord_le).cubeOf z ∉
      (C.s n ℓ.ord_le).inner (ℓ.rLabel ρ hLR).densityTestRegion) :
    ∃ Y ∈ ρ.treated \ ρ.first,
      z ∈ (C.r n ℓ.ord_le).shrinkSites ((C.pi n ℓ.ord_le).unionSites Y) 6 := by
  have hdvd := C.s_side_dvd_r ℓ.ord_le
  refine ρ.exists_mem_shrinkSites_of_mem_relicCores hLR hz ?_
  by_contra hzc
  refine h (mem_inner.2 fun y hy ↦ mem_sdiff.2 ⟨?_, fun hyc ↦ hzc ?_⟩)
  · obtain ⟨X, hX, hzX⟩ := ρ.mem_region.1 hz
    rw [rLabel_Ω_of_le ρ hLR le_rfl]
    exact mem_union_right _ (ρ.unionSites_subset_region hX ((hρ X hX).isUnion_s z hzX hy))
  · have := ((ℓ.rLabel ρ hLR).isUnion_relicCores.of_dvd hdvd) y hyc
    rw [mem_sites.1 hy] at this
    exact this (mem_sites_cubeOf z)

end TreatsSmallOld

end Label.RChoice

/-! ### The cubes of the test function -/

/-- **A plaquette at a cube whose factor of the test function does not vanish** (Core, the proof of
`prop:history-regular`, "The top layer"): let `n ≥ 1`, `R_n ≥ 7`, and let `χ_n(X)` not vanish at
`V_n`.  A plaquette of `T^{(n)}` one of whose corners `z` lies in a cube of `𝗌_n` in `X` is at most
`2(1 + κ_s) ε_n`: the blocks of its corners lie in `□^∼`, and `prop:regular-averages`(ii) applies
to the minimiser of the test `f_□(V_n) < (1 + κ_s) ε_n`. -/
theorem HistoryTests.plaqDev_le_of_regionTest_ne_zero [NeZero N] {H : HistoryTests C G}
    (hP : H.cubeTest.ParameterBounds) (hn0 : n ≠ 0) {hn : n ≤ C.k} (hR : 7 ≤ C.R n)
    (hκ : 0 < H.κs) (hε : H.ε n ≠ 0) (hε' : H.ε n ≠ ⊤) {X : Finset (Site C.size)}
    {V : GField G (C.cellNum n)} (hV : H.regionTest n hn X V ≠ 0)
    {p : Site (C.cellNum n) × Fin 4 × Fin 4} (hp : p.2.1 ≠ p.2.2) {z : Site C.size}
    (hz : z ∈ DomainSeq.plaqCornerSites n hn p)
    (hzX : (C.s n hn).cubeOf z ∈ (C.s n hn).inner X) :
    (plaqDev V p : ℝ) ≤ 2 * ((1 + H.κs) * (H.ε n).toReal) := by
  rw [H.regionTest_of_ne_zero hn0] at hV
  exact CubeTestParams.plaqDev_le_of_testProduct_ne_zero hP.M₁_le hP.eMc_le_eM₂ hR hκ hε hε'
    (.inr ⟨hP.a₀v_nonneg, hP.a₀v_le⟩) hV hzX (C.plaqCornerSites_subset_cubeSupport_cubeOf hp hz)

/-! ### The operation -/

/-- **An operation keeps the data regular in the layers** (Core, the proof of
`prop:history-regular`(i), "An operation of an order `n`: the data").  Let the new label be formed
from `ℓ`, of the order `n ≥ 1`, by an operation with small and old treated components, let `W` be
data of `ℓ` which are regular in the layers with the numbers `δ_j`, and let `V` be data of the new
label which equal `W` on the bonds of its layers with no end in `𝒵^{∼-2}` and at which the test
function of the new label does not vanish.  Then `V` are regular in the layers with the same numbers
if `2(1 + κ_s) ε_n ≤ δ_n` and if the plaquettes of `V_n` in each relic region `(Y, n)` which the
operation forms are at most `δ_n` (`hrelic`). -/
theorem Label.isLayerRegularData_operation [NeZero N] {H : HistoryTests C G}
    (hP : H.cubeTest.ParameterBounds) (hn : 1 ≤ n) (hR : 7 ≤ C.R n) (hκ : 0 < H.κs)
    (hε : H.ε n ≠ 0) (hε' : H.ε n ≠ ⊤) {δ : ℕ → ℝ}
    (hδ : 2 * ((1 + H.κs) * (H.ε n).toReal) ≤ δ n) {ρ : ℓ.RChoice} (hLR : 27 < C.L * C.R n)
    {P : OperationParams} (hρ : ρ.TreatsSmallOld P) {V W : Data G C.toScales}
    (hW : IsLayerRegularData H.cubeTest.hr ℓ.toDomainSeq ℓ.supportPlus W δ)
    (hVW : ∀ i (hi : i ≤ C.k), ∀ b ∈ (ℓ.rLabel ρ hLR).toDomainSeq.layerBonds i hi \
      C.bondsMeeting i hi ρ.shrunkRegion, V i b.1 b.2 = W i b.1 b.2)
    (hV : H.labelTest (ℓ.rLabel ρ hLR) (V n) ≠ 0)
    (hrelic : ∀ Y ∈ ρ.treated \ ρ.first, C.PlaqSmallOn n ℓ.ord_le
      ((C.pi n ℓ.ord_le).unionSites Y) (δ n) (V n)) :
    IsLayerRegularData H.cubeTest.hr (ℓ.rLabel ρ hLR).toDomainSeq (ℓ.rLabel ρ hLR).supportPlus
      V δ := by
  intro j hj p hp hpW
  -- the new label has the layers up to `n` only
  have hjn : j ≤ n := by
    by_contra h
    rw [layerPlaquettes_toDomainSeq_eq_empty _ (not_le.1 h)] at hp
    exact notMem_empty p hp
  by_cases hpS : Disjoint (DomainSeq.plaqCornerSites j hj p) ρ.shrunkRegion
  · -- a plaquette of the old label
    rw [hρ.plaqDev_dataPlaqField_rLabel hLR hVW hjn hp hpS]
    exact hW j hj p (hρ.mem_layerPlaquettes_of_rLabel hLR hjn hp hpS) fun x hx ↦
      hρ.supportPlus_rLabel_sdiff_subset hLR (mem_sdiff.2 ⟨hpW hx, disjoint_left.1 hpS hx⟩)
  obtain ⟨z, hz, hzS⟩ := not_disjoint_iff.1 hpS
  have hzZ := ρ.shrunkRegion_subset_region hzS
  obtain ⟨hlt, -, hnot⟩ := (ℓ.rLabel ρ hLR).toDomainSeq.mem_layerPlaquettes.1 hp
  -- the plaquette belongs to the layer `n`
  obtain rfl : j = n := by
    refine hjn.eq_or_lt.resolve_right fun hjn ↦ hnot z hz ?_
    change z ∈ (ℓ.rLabel ρ hLR).Ω (j + 1)
    rw [rLabel_Ω_of_le ρ hLR hjn]
    exact mem_union_right _ hzZ
  rw [plaqDev_dataPlaqField_of_subset]
  swap
  · change _ ⊆ (ℓ.rLabel ρ hLR).Ω j
    rw [rLabel_Ω_of_le ρ hLR le_rfl]
    exact (C.plaqCornerSites_subset_of_mem_shrinkSites le_rfl hlt.ne hz hzS).trans
      subset_union_right
  by_cases hzT : (C.s j hj).cubeOf z ∈ (C.s j hj).inner (ℓ.rLabel ρ hLR).densityTestRegion
  · -- a corner in a cube of the test function of the new label
    exact (H.plaqDev_le_of_regionTest_ne_zero hP (by omega) hR hκ hε hε' hV hlt.ne hz hzT).trans hδ
  · -- the plaquette lies in a relic region
    obtain ⟨Y, hY, hzY⟩ := hρ.exists_mem_shrinkSites_of_notMem_inner hLR hzZ hzT
    exact Scales.plaqSmallOn_iff.1 (hrelic Y hY) p hlt
      (C.plaqCornerSites_subset_of_mem_shrinkSites (by norm_num) hlt.ne hz hzY)

end WilsonLoop

end CoreLean
