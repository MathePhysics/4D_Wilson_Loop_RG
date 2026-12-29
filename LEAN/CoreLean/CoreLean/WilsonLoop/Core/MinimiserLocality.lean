module

public import CoreLean.WilsonLoop.Core.BoundaryDataCovariance
public import CoreLean.WilsonLoop.Core.ConstraintLocality
public import CoreLean.WilsonLoop.Core.DataBonds
public import CoreLean.WilsonLoop.Core.FreeData

/-!
# The minimiser on a union of cells reads the data in it only

The variational problem on a set `W` of fine sites (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:regular-fields`, `def:support`, `thm:minimiser`)
reads its data `V` through the regularity of `V` on `W`, the constraints `𝔙_W(V)` and the axial
gauge of the fields on `W`.  The axial gauge reads a field on any `W ⊇ Ω₁` only.  If `W` is a
union of cells of `T^{(n)}` which contains `Ω₁`, and the sequence has no domain of the order
`n + 1`, the regularity and the constraints read the data of the orders `i ≤ n` on the bonds of
`T^{(i)}` in `W` only (`CoreLean.WilsonLoop.Data.EqOnBondsUpTo`, `Core/DataBonds.lean`), by the
locality of the averages (`lem:average`(ii)).  Hence so does the minimiser in the axial gauge
(`CoreLean.WilsonLoop.Data.EqOnBondsUpTo.axialMinimiser_eq`); no uniqueness of the minimiser is
used.

The data of a cube, `M^i(Q^{s*}_n V_n)` (`CoreLean.WilsonLoop.cubeData`), read the field `V_n` in
this way (`CoreLean.WilsonLoop.EqOnBondsIn.eqOnBondsUpTo_cubeData`): the minimiser with free data
`U_{n,Z}` reads `V_n` on the bonds of `T^{(n)}` in `Z` only
(`CoreLean.WilsonLoop.CubeTestParams.isFreeLocal`, `Core/BoxWeightLocality.lean`), which the Core
takes as the definition (`sec:free-data`).

## Main statements

* `CoreLean.WilsonLoop.isRegularData_congr_on`: the regularity on `W` reads the data on the
  plaquettes of the layers with corners in `W` only.
* `CoreLean.WilsonLoop.Data.EqOnBondsUpTo.isRegularData_iff`,
  `CoreLean.WilsonLoop.Data.EqOnBondsUpTo.eqOnLayers`: the regularity and the constraints on a
  union `W` of cells of `T^{(n)}` read the data up to the order `n` on the bonds in `W` only.
* `CoreLean.WilsonLoop.DomainSeq.isAxialGauge_congr`: the axial gauge reads the field on any set
  `W ⊇ Ω₁` only; `CoreLean.WilsonLoop.DomainSeq.isAxialGaugeOn_congr_of_Ω_one_subset`: so the
  axial gauge of a field on such a set does not depend on its continuation off it.
* `CoreLean.WilsonLoop.Data.EqOnLayers.axialMinimiser_eq_of_containsLayerBlocks`: the minimiser
  in the axial gauge reads the data at the bonds of the layers and through their regularity.
* `CoreLean.WilsonLoop.Data.EqOnBondsUpTo.isAxialMinimiserDefined_iff`,
  `CoreLean.WilsonLoop.Data.EqOnBondsUpTo.axialMinimiser_eq`: the minimiser in the axial gauge on
  a union of cells of `T^{(n)}` containing `Ω₁`, if `Ω_{n+1} = ∅`, reads the data up to the order
  `n` on the bonds in it only.
* `CoreLean.WilsonLoop.isRegularData_congr_of_forall_le`,
  `CoreLean.WilsonLoop.axialMinimiser_congr_of_forall_le`: on any set, the regularity and the
  minimiser do not read the data above the order `n` if `Ω_{n+1} = ∅`.
* `CoreLean.WilsonLoop.EqOnBondsIn.straightExt`,
  `CoreLean.WilsonLoop.EqOnBondsIn.eqOnBondsUpTo_averages`,
  `CoreLean.WilsonLoop.EqOnBondsIn.eqOnBondsUpTo_cubeData`: the straight extension and the
  averages read the field in a union of cells only, and so do the data of a cube.
* `CoreLean.WilsonLoop.mixedData_eqOnBondsUpTo_averages`,
  `CoreLean.WilsonLoop.axialMinimiser_mixedData_eq_of_subset`: on a set in `Ω` the data of the
  localised minimiser (`mixedData`) are the averages of the straight extension of `V_{n+1}`, and
  so is its minimiser that of these data.

## Implementation notes

`CoreLean.WilsonLoop.isRegularData_congr_on` generalises `CoreLean.WilsonLoop.isRegularData_congr`
(`Core/Variational.lean`), which asks for the agreement at all the plaquettes of the layers.
Upstream's analogue of `CoreLean.WilsonLoop.DomainSeq.isAxialGauge_congr`, for its supports with a
collar, is `CoreLean.RetainedVariational.retained_support_axial_congr`
(`CoreLean/RetainedSupportAxialLocality.lean`).

## References

* Core, `def:regular-data`, `def:regular-fields`(ii), `def:support`, `def:axial-gauge`,
  `thm:minimiser`, `lem:average`(ii), `def:cube-minimiser`, `sec:free-data`; ledger #120.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-! ### Domains -/

/-- **A domain of a sequence with `Ω_{n+1} = ∅` which has a point is of an order at most `n`**:
the domains decrease. -/
theorem DomainSeq.le_of_mem_Ω {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    {D : DomainSeq S e he R} {n j : ℕ} (hΩ : D.Ω (n + 1) = ∅) {x : Site S.size}
    (hx : x ∈ D.Ω j) : j ≤ n :=
  not_lt.1 fun hnj ↦ notMem_empty x (hΩ ▸ D.Ω_anti (Nat.succ_le_of_lt hnj) hx)

/-! ### Data which agree up to an order on the bonds in a set -/

namespace Data

variable {G : GaugeGroup N} {S : Scales} {n : ℕ} {W : Finset (Site S.size)} {V V' : Data G S}

namespace EqOnBondsUpTo

variable {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R}

/-- **Data which agree up to the order `n` on the bonds in `W` agree on the layers in `W`**, if
`Ω_{n+1} = ∅`: the layers of the orders above `n` have no bonds. -/
theorem eqOnLayers (h : V.EqOnBondsUpTo n W V') (hΩ : D.Ω (n + 1) = ∅) :
    V.EqOnLayers D W V' :=
  ⟨fun _ hj b hb h₁ h₂ ↦ h.eqOnBondsIn hj
    (not_lt.1 fun hnj ↦ D.notMem_layerBonds_of_lt hΩ hj hnj b hb) b
    (mem_bondsIn.2 ⟨CubeGrid.mem_pointsIn.2 h₁, CubeGrid.mem_pointsIn.2 h₂⟩)⟩

variable [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}

/-- **The data on the plaquettes of a layer of an order `j ≤ n` read the data up to the order `n`
on the bonds in a union `W` of cells of `T^{(n)}` only** (Core, `def:regular-data`,
`lem:average`(ii)): at a bond with an end in `Ω_j` they are `V_j`, and at the others the average
`M(V_{j-1})`, which reads `V_{j-1}` on the bonds in `W`
(`dataPlaqField_succ_apply_congr_of_notMem`). -/
theorem eqOnBondsIn_dataPlaqField (h : V.EqOnBondsUpTo n W V') (hn : n ≤ S.k)
    (hW : (S.cells n hn).IsUnion W) {j : ℕ} (hj : j ≤ S.k) (hjn : j ≤ n) :
    EqOnBondsIn (n := S.cellNum j) ((S.cells j hj).pointsIn W) (dataPlaqField hr D V j hj)
      (dataPlaqField hr D V' j hj) := by
  intro b hb
  obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
  cases j with
  | zero => exact h.eqOnBondsIn hj hjn b hb
  | succ i =>
    by_cases hΩ : (S.cells (i + 1) hj).centre b.2 ∈ D.Ω (i + 1) ∨
        (S.cells (i + 1) hj).centre (b.2 + unit _ b.1) ∈ D.Ω (i + 1)
    · rw [dataPlaqField_apply_of_mem hr D V hj hΩ, dataPlaqField_apply_of_mem hr D V' hj hΩ]
      exact h.eqOnBondsIn hj hjn b hb
    · exact dataPlaqField_succ_apply_congr_of_notMem hr D hj
        (hW.of_dvd (Scales.cells_side_dvd_cells hj hn hjn)) hΩ (CubeGrid.mem_pointsIn.1 hb₁)
        (CubeGrid.mem_pointsIn.1 hb₂)
        (eqOnBondsIn_toConfig_iff.2 (h.eqOnBondsIn (by omega) (by omega)))

end EqOnBondsUpTo

end Data

/-! ### The regularity on a set -/

section Regularity

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} {hr : G.IsLogRadius r} {D : DomainSeq S e he R}
  {W : Finset (Site S.size)} {n : ℕ} {V V' : Data G S}

/-- **The regularity on `W` reads the data on the plaquettes of the layers with corners in `W`
only** (Core, `def:regular-data`, `def:support`(ii)): two data whose `dataPlaqField` agree on the
bonds of every plaquette of the data of every layer with its corners in `W` are regular on `W`
with the same constants (`plaqDev_congr`).  This generalises `isRegularData_congr`. -/
theorem isRegularData_congr_on
    (h : ∀ j (hj : j ≤ S.k), ∀ p ∈ D.layerPlaquettes j hj, DomainSeq.plaqCornerSites j hj p ⊆ W →
      EqOnBondsIn (plaqCorners p.1 p.2.1 p.2.2) (dataPlaqField hr D V j hj)
        (dataPlaqField hr D V' j hj))
    {ε₁ : ℝ} : IsRegularData hr D W V ε₁ ↔ IsRegularData hr D W V' ε₁ :=
  forall₂_congr fun j hj ↦ forall₂_congr fun p hp ↦ imp_congr_right fun hpW ↦ by
    rw [plaqDev_congr (eqOnBondsIn_toConfig_iff.2 (h j hj p hp hpW))]

/-- **The regularity on a union `W` of cells of `T^{(n)}` reads the data up to the order `n` on
the bonds in `W` only** (Core, `def:regular-data`, `lem:average`(ii)), if `Ω_{n+1} = ∅`: the layers
above `n` have no plaquettes, and the plaquettes with corners in `W` have their bonds in `W`. -/
theorem Data.EqOnBondsUpTo.isRegularData_iff (h : V.EqOnBondsUpTo n W V') (hn : n ≤ S.k)
    (hW : (S.cells n hn).IsUnion W) (hΩ : D.Ω (n + 1) = ∅) {ε₁ : ℝ} :
    IsRegularData hr D W V ε₁ ↔ IsRegularData hr D W V' ε₁ :=
  isRegularData_congr_on fun j hj _ hp hpW ↦
    have hjn : j ≤ n :=
      let ⟨_, _, hx⟩ := (D.mem_layerPlaquettes.1 hp).2.1
      DomainSeq.le_of_mem_Ω hΩ hx
    (h.eqOnBondsIn_dataPlaqField hn hW hj hjn).mono (Scales.plaqCorners_subset_pointsIn_iff.2 hpW)

/-- **The regularity does not read the data above the order `n` if `Ω_{n+1} = ∅`** (Core,
`def:regular-data`), on any set `W`: the layers above `n` have no plaquettes.  For a union `W` of
cells the data are read on the bonds in `W` only (`Data.EqOnBondsUpTo.isRegularData_iff`). -/
theorem isRegularData_congr_of_forall_le (h : ∀ i ≤ n, V i = V' i) (hΩ : D.Ω (n + 1) = ∅)
    {ε₁ : ℝ} : IsRegularData hr D W V ε₁ ↔ IsRegularData hr D W V' ε₁ :=
  isRegularData_congr fun j hj _ hp _ _ ↦
    have hjn : j ≤ n :=
      let ⟨_, _, hx⟩ := (D.mem_layerPlaquettes.1 hp).2.1
      DomainSeq.le_of_mem_Ω hΩ hx
    dataPlaqField_apply_congr hj (fun i hi ↦ h i (hi.le.trans hjn)) (by rw [h j hjn])

end Regularity

/-! ### The axial gauge on a set containing `Ω₁` -/

namespace DomainSeq

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {W : Finset (Site S.size)}
  {𝔱 : TransportRule G S} {hr : G.IsLogRadius r}

/-- **The axial gauge reads the field on a set containing `Ω₁` only** (Core, `def:axial-gauge`,
`lem:axial-representative`, `def:support`, `lem:average`(ii)): two fields which agree on the bonds
in a set `W ⊇ Ω₁` are in the axial gauge together.  The chain step of the order `m` at a site `x`
with `m < sc(x)` transports the averages `M^m` on the block of the parent of the cell of `x` in
`T^{(m+1)}`; this block lies in `Ω_{m+1}`, a union of cells of `T^{(m+1)}` which contains `x`, so
these averages read the field on `Ω_{m+1} ⊆ Ω₁ ⊆ W` only. -/
theorem isAxialGauge_congr (hΩ1 : D.Ω 1 ⊆ W) {F F' : GField G S.size} (h : EqOnBondsIn W F F') :
    D.IsAxialGauge 𝔱 hr F ↔ D.IsAxialGauge 𝔱 hr F' := by
  rw [isAxialGauge_iff, isAxialGauge_iff]
  refine forall₃_congr fun x m hm ↦ ?_
  have hk : m + 1 ≤ S.k := D.lt_k_of_lt_sc hm
  have hxm : x ∈ D.Ω (m + 1) :=
    D.Ω_anti (show m + 1 ≤ D.toDomSeq.sc x by omega) (mem_sdiff.1 (D.mem_sdiff_sc x)).1
  have hWm : (S.cells (m + 1) hk).IsUnion (D.Ω (m + 1)) := D.isUnion_cells hk
  have hsub : D.Ω (m + 1) ⊆ W := fun y hy ↦ hΩ1 (D.Ω_anti (show 1 ≤ m + 1 by omega) hy)
  have hdvd : (S.cells m (by omega)).side ∣ (S.cells (m + 1) hk).side :=
    Scales.cells_side_dvd_cells (by omega) hk (by omega)
  have key (w : Site (S.cellNum m))
      (hw : CubeGrid.parent (S.cells m (by omega)) (S.cells (m + 1) hk) w =
        CubeGrid.parent (S.cells m (by omega)) (S.cells (m + 1) hk)
          ((S.cells m (by omega)).cubeOf x)) :
      (S.cells m (by omega)).centre w ∈ D.Ω (m + 1) := by
    have h1 := CubeGrid.centre_mem_sites_parent hdvd w
    rw [hw, CubeGrid.parent_cubeOf hdvd x] at h1
    exact hWm x hxm h1
  rw [𝔱.chainStep_of_lt hr hk, 𝔱.chainStep_of_lt hr hk,
    𝔱.transport_congr m hk _ _ _ ((Scales.eqOnBlock_iff hk).2 fun μ w hw hw' ↦
      fieldAverage_apply_congr S hr hk hWm
        (fun μ y hy hy' ↦ h (μ, y) (mem_bondsIn.2 ⟨hsub hy, hsub hy'⟩))
        (Nat.le_succ m) μ w (key w hw) (key _ hw'))]

/-- **The axial gauge on a set containing `Ω₁` does not depend on the continuation** (Core,
`def:axial-gauge` on a support, `lem:axial-representative`, `def:support`; ledger #120): a field
on a set `W ⊇ Ω₁` is in the axial gauge for the data `V` if and only if it is for the data `V'`,
whatever their backgrounds.  So `IsAxialGaugeOn` is the Core's notion, intrinsic to `W`; every
support contains `Ω₁` (`DomainSeq.Support.Ω_one_subset`). -/
theorem isAxialGaugeOn_congr_of_Ω_one_subset (hΩ1 : D.Ω 1 ⊆ W) (V V' : Data G S)
    (U : SupportField G W) : D.IsAxialGaugeOn W 𝔱 hr V U ↔ D.IsAxialGaugeOn W 𝔱 hr V' U :=
  isAxialGauge_congr hΩ1 fun _ hb ↦ SupportField.extend_congr _ _ U hb

end DomainSeq

/-! ### The minimiser on a union of cells -/

/-- **The minimiser reads the data at the bonds of the layers and through their regularity**
(Core, `thm:minimiser`, `def:regular-fields`(ii), `def:axial-gauge`): on a set `W ⊇ Ω₁` which
contains the blocks of the bonds of the layers with both ends in it, data which agree at these
bonds and are regular together have the same minimiser in the axial gauge.  No uniqueness of the
minimiser is used. -/
theorem Data.EqOnLayers.axialMinimiser_eq_of_containsLayerBlocks {G : GaugeGroup N}
    [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    {hr : G.IsLogRadius r} {D : DomainSeq S e he R} {W : Finset (Site S.size)} {hG : G.LieInput}
    {𝔱 : TransportRule G S} {a₀v a₁v : ℝ} {V V' : Data G S} (h : V.EqOnLayers D W V')
    (hreg : IsRegularData hr D W V a₁v ↔ IsRegularData hr D W V' a₁v)
    (hW : D.ContainsLayerBlocks W) (hΩ1 : D.Ω 1 ⊆ W) :
    axialMinimiser hr D W hG 𝔱 a₀v a₁v V = axialMinimiser hr D W hG 𝔱 a₀v a₁v V' :=
  axialMinimiser_congr_of_fieldsWithData_eq hreg (hW.fieldsWithData_congr h)
    (DomainSeq.isAxialGaugeOn_congr_of_Ω_one_subset hΩ1 V V')

namespace Data.EqOnBondsUpTo

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} {hr : G.IsLogRadius r} {D : DomainSeq S e he R}
  {W : Finset (Site S.size)} {hG : G.LieInput} {𝔱 : TransportRule G S} {a₀v a₁v : ℝ} {n : ℕ}
  {V V' : Data G S}

/-- **The domain of the minimiser on a union of cells reads the data in it only** (Core,
`thm:minimiser` on a support, `def:cube-minimiser`(ii)): if `W` is a union of cells of `T^{(n)}`
with `Ω₁ ⊆ W` and `Ω_{n+1} = ∅`, data which agree up to the order `n` on the bonds in `W` are in
the domain of the minimiser in the axial gauge together. -/
theorem isAxialMinimiserDefined_iff (h : V.EqOnBondsUpTo n W V') (hn : n ≤ S.k)
    (hW : (S.cells n hn).IsUnion W) (hΩ1 : D.Ω 1 ⊆ W) (hΩ : D.Ω (n + 1) = ∅) :
    IsAxialMinimiserDefined hr D W hG 𝔱 a₀v a₁v V ↔
      IsAxialMinimiserDefined hr D W hG 𝔱 a₀v a₁v V' :=
  isAxialMinimiserDefined_congr (h.isRegularData_iff hn hW hΩ)
    ((DomainSeq.containsLayerBlocks_of_isUnion hn hW hΩ).fieldsWithData_congr (h.eqOnLayers hΩ))
    (DomainSeq.isAxialGaugeOn_congr_of_Ω_one_subset hΩ1 V V')

/-- **The minimiser on a union of cells reads the data in it only** (Core, `thm:minimiser` on a
support, `def:cube-minimiser`(ii), `sec:free-data`): if `W` is a union of cells of `T^{(n)}` with
`Ω₁ ⊆ W` and `Ω_{n+1} = ∅`, data which agree up to the order `n` on the bonds in `W` have the same
minimiser in the axial gauge.  No uniqueness of the minimiser is used. -/
theorem axialMinimiser_eq (h : V.EqOnBondsUpTo n W V') (hn : n ≤ S.k)
    (hW : (S.cells n hn).IsUnion W) (hΩ1 : D.Ω 1 ⊆ W) (hΩ : D.Ω (n + 1) = ∅) :
    axialMinimiser hr D W hG 𝔱 a₀v a₁v V = axialMinimiser hr D W hG 𝔱 a₀v a₁v V' :=
  (h.eqOnLayers hΩ).axialMinimiser_eq_of_containsLayerBlocks (h.isRegularData_iff hn hW hΩ)
    (DomainSeq.containsLayerBlocks_of_isUnion hn hW hΩ) hΩ1

end Data.EqOnBondsUpTo

/-- **The minimiser does not read the data above the order `n` if `Ω_{n+1} = ∅`** (Core,
`thm:minimiser`, `def:regular-fields`(ii)), on any set `W`: the layers above `n` have no bonds and
no plaquettes.  For a union `W ⊇ Ω₁` of cells the data are read on the bonds in `W` only
(`Data.EqOnBondsUpTo.axialMinimiser_eq`). -/
theorem axialMinimiser_congr_of_forall_le {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
    {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {hr : G.IsLogRadius r} {D : DomainSeq S e he R}
    {W : Finset (Site S.size)} {hG : G.LieInput} {𝔱 : TransportRule G S} {a₀v a₁v : ℝ} {n : ℕ}
    {V V' : Data G S} (h : ∀ i ≤ n, V i = V' i) (hΩ : D.Ω (n + 1) = ∅) :
    axialMinimiser hr D W hG 𝔱 a₀v a₁v V = axialMinimiser hr D W hG 𝔱 a₀v a₁v V' :=
  axialMinimiser_congr (isRegularData_congr_of_forall_le h hΩ)
    { layer := fun j hj b hb _ _ ↦ by
        rw [h j (not_lt.1 fun hnj ↦ D.notMem_layerBonds_of_lt hΩ hj hnj b hb)]
      background := fun _ _ ↦ by rw [Data.background, Data.background, h 0 n.zero_le] }

/-! ### The data of a cube -/

section CubeData

variable {G : GaugeGroup N} {S : Scales} {n : ℕ} {hn : n ≤ S.k} {Z : Finset (Site S.size)}

/-- **The straight extension reads the field on a union of cells only** (Core,
`def:cube-minimiser`(i)): if `Z` is a union of cells of `T^{(n)}`, the straight extensions of two
fields which agree on the bonds of `T^{(n)}` in `Z` agree on the fine bonds in `Z`.  Such a bond
lies in one cell, where both are `1`, or runs between two cells in `Z`, where both are the value at
the coarse bond between them. -/
theorem EqOnBondsIn.straightExt {V V' : GField G (S.cellNum n)}
    (h : EqOnBondsIn (n := S.cellNum n) ((S.cells n hn).pointsIn Z) V V')
    (hZ : (S.cells n hn).IsUnion Z) :
    EqOnBondsIn Z (straightExt S n hn V) (straightExt S n hn V') := by
  rintro ⟨μ, x⟩ hb
  obtain ⟨hx, hx'⟩ := mem_bondsIn.1 hb
  dsimp only at hx hx' ⊢
  by_cases hc : (S.cells n hn).cubeOf x = (S.cells n hn).cubeOf (x + unit _ μ)
  · rw [straightExt_of_eq _ _ hc, straightExt_of_eq _ _ hc]
  rw [straightExt_of_ne _ _ hc, straightExt_of_ne _ _ hc]
  have h2 : (S.cells n hn).cubeOf (x + unit _ μ) = (S.cells n hn).cubeOf x + unit _ μ :=
    ((S.cells n hn).cubeOf_add_unit x μ).resolve_left fun h' ↦ hc h'.symm
  refine h (μ, (S.cells n hn).cubeOf x) (mem_bondsIn.2 ⟨CubeGrid.mem_pointsIn.2
    ((hZ.centre_mem_iff _).2 (hZ x hx)), CubeGrid.mem_pointsIn.2 ?_⟩)
  have h3 := (hZ.centre_mem_iff _).2 (hZ _ hx')
  rw [h2] at h3
  exact h3

variable [CompactSpace G.carrier] {r : ℝ}

/-- **The averages read the field on a union of cells only** (Core, `def:average`,
`lem:average`(ii)): if `Z` is a union of cells of `T^{(n)}`, the averages of two fields which agree
on the bonds in `Z` agree up to the order `n` on the bonds in `Z` (`fieldAverage_apply_congr`). -/
theorem EqOnBondsIn.eqOnBondsUpTo_averages {F F' : GField G S.size} (h : EqOnBondsIn Z F F')
    (hr : G.IsLogRadius r) (hZ : (S.cells n hn).IsUnion Z) :
    (Data.averages hr F).EqOnBondsUpTo n Z (Data.averages hr F') :=
  Data.eqOnBondsUpTo_iff.2 fun i hi hin b hb ↦ by
  obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
  rw [Data.averages_apply_of_le hr F hi, Data.averages_apply_of_le hr F' hi]
  exact fieldAverage_apply_congr S hr hn hZ (fun μ x hx hx' ↦ h (μ, x) (mem_bondsIn.2 ⟨hx, hx'⟩))
    hin b.1 b.2 (CubeGrid.mem_pointsIn.1 hb₁) (CubeGrid.mem_pointsIn.1 hb₂)

end CubeData

/-- **The data of a cube read the field on a union of cells only** (Core, `def:cube-minimiser`(ii),
`sec:free-data`): if `Z` is a union of cells of `T^{(n)}`, the data `M^i(Q^{s*}_n V_n)` of two
fields which agree on the bonds of `T^{(n)}` in `Z` agree up to the order `n` on the bonds in
`Z`. -/
theorem EqOnBondsIn.eqOnBondsUpTo_cubeData {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
    {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k} {Z : Finset (Site C.size)}
    {V V' : GField G (C.cellNum n)}
    (h : EqOnBondsIn (n := C.cellNum n) ((C.cells n hn).pointsIn Z) V V') (hr : G.IsLogRadius r)
    (hZ : (C.cells n hn).IsUnion Z) :
    (cubeData C hr n hn V).EqOnBondsUpTo n Z (cubeData C hr n hn V') :=
  (h.straightExt hZ).eqOnBondsUpTo_averages hr hZ

/-! ### The data of the localised minimiser on a set in `Ω` -/

section MixedData

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {hr : G.IsLogRadius r}
  {Ω X : Finset (Site S.size)} {n : ℕ} {hn : n + 1 ≤ S.k} {V' : GField G (S.cellNum (n + 1))}
  {Vn : GField G (S.cellNum n)}

/-- **On a set in `Ω` the data of the localised minimiser are the averages of the straight
extension of `V_{n+1}`** (Core, the proof of `lem:old-tests`(iii): "its data in that lemma
consists of the averages of the straight extension of `V_{n+1}`, every bond of `W'` having its
ends in `Ω_{n+1}`"): the data `mixedData` agree with them, up to every order, on the bonds in a
set `X ⊆ Ω`. -/
theorem mixedData_eqOnBondsUpTo_averages (hX : X ⊆ Ω) (m : ℕ) :
    (mixedData S hr Ω n hn V' Vn).EqOnBondsUpTo m X
      (Data.averages hr (straightExt S (n + 1) hn V')) :=
  Data.eqOnBondsUpTo_iff.2 fun i hi _ b hb ↦ by
    rw [mixedData_of_mem hi (Scales.mem_bondsMeeting.2
      (.inl (hX (CubeGrid.mem_pointsIn.1 (mem_bondsIn.1 hb).1)))), Data.averages_apply_of_le]

variable {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {hG : G.LieInput}
  {𝔱 : TransportRule G S} {a₀v a₁v : ℝ}

/-- **The localised minimiser on a set in `Ω` is the minimiser for the averages of the straight
extension of `V_{n+1}`** (Core, the proof of `lem:old-tests`(iii): "so that `U_{W'} = U'`"): for
a sequence of the order `n + 1` whose first domain lies in a union `X ⊆ Ω` of cells of
`T^{(n+1)}`, the minimiser on `X` in the axial gauge reads the data on the bonds in `X` only
(`Data.EqOnBondsUpTo.axialMinimiser_eq`), where the data `mixedData` are those averages
(`mixedData_eqOnBondsUpTo_averages`). -/
theorem axialMinimiser_mixedData_eq_of_subset (hX : X ⊆ Ω)
    (hXu : (S.cells (n + 1) hn).IsUnion X) (hΩ1 : D.Ω 1 ⊆ X) (hD : D.Ω (n + 2) = ∅) :
    axialMinimiser hr D X hG 𝔱 a₀v a₁v (mixedData S hr Ω n hn V' Vn) =
      axialMinimiser hr D X hG 𝔱 a₀v a₁v (Data.averages hr (straightExt S (n + 1) hn V')) :=
  (mixedData_eqOnBondsUpTo_averages hX (n + 1)).axialMinimiser_eq hn hXu hΩ1 hD

end MixedData

end WilsonLoop

end CoreLean
