module

public import CoreLean.WilsonLoop.Core.PartialPolarisation
public import CoreLean.WilsonLoop.Core.PolarisationDictionary
public import CoreLean.WilsonLoop.Core.SmallRegular
public import CoreLean.WilsonLoop.Core.ZoneChartMinimiser

/-!
# A part of the sum of a family at the minimal configurations — Core `lem:cell-energy`

The step "The kernel of the cell" of the proof of Core `lem:cell-energy`
(`Continuum Limit Drafts/BALABAN_CORE.tex`) takes the second derivatives at `0` of
`B ↦ ∑_{z ∈ S} 𝐄(Λ, U_j(e^{iB}), z)`, the sum of the terms of a family of regular terms with the
base point in a cell `S` and the domain in a set `Λ`.  The bounds and the Ward identity of such a
part of the sum are known for upstream's function `partialPhi` of the fields of the chart of
`thm:background-field`(iii) (`Core/PartialPolarisation.lean`, with the facts of the single terms
from `Core/FamilyNearBounds.lean`).  This file proves that the two functions agree near `0`.

## Main definitions

* `CubeSystem.levelCellEquiv`: upstream's points of `T^{(j+1)}` and the cells of our grid.
* `CubeSystem.domainSet`: the union of the cubes of a domain as a set of upstream's torus.
* `CubeSystem.cellDomains`: the domains in `Λ` of the points in `S`, as sets of that torus.

## Main statements

* `RegularFamily.partialPhi_toTermFamily`: the part of the sum at the configurations of the chart,
  for all fields.
* `eventually_torusMovedMinimiser_eq_gauge_cast_zoneE`: the minimal configurations are gauge
  transforms of those of the chart.
* `RegularFamily.IsInvariant.eventually_sum_sumIn_torusMovedMinimiser_eq_partialPhi`: the part of
  the sum at the minimal configurations `U_{j+1}(e^{iB})`, for `B` near `0`;
  `RegularFamily.IsInvariant.eventually_torusTotal_torusMovedMinimiser_eq_partialPhi`: the total.

## Implementation notes

* `S` and `Λ` are any sets of sites.  With `S` a cell and `Λ = Q_c` this is the sum of the cell of
  `lem:cell-energy`; with `S = Λ` the whole torus it is the total whose polarisation is that of
  `prop:polarisation` (`CubeSystem.cellDomains_univ`, `partialPhi_polDomains`).

## References

* Core `lem:cell-energy`, `def:polarisation`, `def:regular-terms`, `thm:background-field`(iii).
-/

@[expose] public section

open Set Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedSmallField Lattices SequenceAverages SequenceIndex RetainedGauge MultiscaleAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem} {j : ℕ} {hj : j + 1 ≤ C.k}

/-! ### The domains of a part of the sum -/

namespace CubeSystem

variable (C hj) in
/-- The union of the cubes of `F` as a set of upstream's torus. -/
def domainSet (F : Finset (C.pi (j + 1) hj).Idx) : Set (Tor (ellT C.seqDom.L C.seqDom.mT)) :=
  C.toTorus ((C.pi (j + 1) hj).unionSites F)

/-- A domain is determined by the union of its cubes. -/
theorem domainSet_injective : Function.Injective (C.domainSet hj) := fun _ _ h ↦
  CubeGrid.unionSites_injective (Scales.toTorus_injective h)

variable (C hj) in
open Classical in
/-- **The domains of a part of the sum of a family** (Core `lem:cell-energy`): for a point `y` of
`T^{(j+1)}` in `S` the domains `X ∋ y` in `Λ`, as sets of the torus of upstream; for the other
points none. For domains through a cell with a linear size cutoff see
`CubeGrid.cellDomains`. -/
def cellDomains (Λ S : Finset (Site C.size))
    (y : Site (nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (j + 1))) :
    Finset (Set (Tor (ellT C.seqDom.L C.seqDom.mT))) :=
  if C.levelCellEquiv hj y ∈ (C.cells (j + 1) hj).pointsIn S then
    ((Cubes.domains (C.pi (j + 1) hj).num).filter fun F ↦
      C.levelCellEquiv hj y ∈ (C.cells (j + 1) hj).pointsIn ((C.pi (j + 1) hj).unionSites F) ∧
        (C.pi (j + 1) hj).unionSites F ⊆ Λ).image (C.domainSet hj)
  else ∅

variable {Λ S : Finset (Site C.size)}
  {y : Site (nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (j + 1))}

/-- The points outside `S` have no domains. -/
theorem cellDomains_eq_empty (hy : C.levelCellEquiv hj y ∉ (C.cells (j + 1) hj).pointsIn S) :
    C.cellDomains hj Λ S y = ∅ :=
  ite_eq_right hy

variable (Λ S y) in
/-- The domains of a part are domains of the point. -/
theorem cellDomains_subset :
    C.cellDomains hj Λ S y ⊆ polDomains C.seqDom hj (levelPoint C.seqDom (j + 1) y) := by
  unfold cellDomains
  split_ifs
  · refine Finset.image_subset_iff.2 fun F hF ↦ ?_
    obtain ⟨hF, hyF, -⟩ := Finset.mem_filter.1 hF
    exact C.toTorus_unionSites_mem_polDomains hF hyF
  · exact Finset.empty_subset _

/-- For the whole torus these are all the domains of all the points. -/
theorem cellDomains_univ : C.cellDomains hj Finset.univ Finset.univ =
    fun y ↦ polDomains C.seqDom hj (levelPoint C.seqDom (j + 1) y) := by
  funext y
  refine (cellDomains_subset _ _ y).antisymm fun X hX ↦ ?_
  obtain ⟨F, hF, rfl, z, hz, h⟩ := exists_of_mem_polDomains hX
  have hzy : z = C.levelCellEquiv hj y := by
    rw [← C.siteAt_emb_centre hj z, ← h, levelPoint_eq_emb_centre (hj := hj), C.siteAt_emb_centre]
  rw [cellDomains, ite_eq_left (CubeGrid.mem_pointsIn.2 (Finset.mem_univ _))]
  exact Finset.mem_image.2
    ⟨F, Finset.mem_filter.2 ⟨hF, hzy ▸ hz, Finset.subset_univ _⟩, rfl⟩

end CubeSystem

/-! ### A part of the sum at the configurations of a chart -/

omit [NeZero N] in
/-- **A part of the sum of a family at a configuration is that of upstream's terms** (Core
`eq:regular-sum`): the sum over the points of `T^{(j+1)}` in `T` of the terms of the domains in `Λ`
at the pair of `U` and its current. -/
theorem RegularFamily.sum_toTermFamily_restrictPair (hG : G.LieInput)
    (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)) (Λ T : Finset (Site C.size))
    (U : Config N C.size) :
    ∑ y, ∑ X ∈ C.cellDomains hj Λ T y, E.toTermFamily X (restrictPair C.seqDom X
        (U.cast C.size_eq_N0) (current (PairConcrete.aC C.seqDom) hG (U.cast C.size_eq_N0)))
        (levelPoint C.seqDom (j + 1) y) =
      ∑ z ∈ (C.cells (j + 1) hj).pointsIn T, E.sumIn (C.spacing 0 : ℂ) hG Λ U z := by
  classical
  have key : ∀ y, ∑ X ∈ C.cellDomains hj Λ T y, E.toTermFamily X (restrictPair C.seqDom X
        (U.cast C.size_eq_N0) (current (PairConcrete.aC C.seqDom) hG (U.cast C.size_eq_N0)))
        (levelPoint C.seqDom (j + 1) y) =
        if C.levelCellEquiv hj y ∈ (C.cells (j + 1) hj).pointsIn T then
          E.sumIn (C.spacing 0 : ℂ) hG Λ U (C.levelCellEquiv hj y) else 0 := fun y ↦ by
    split_ifs with hy
    · rw [CubeSystem.cellDomains, ite_eq_left hy, Finset.sum_image fun _ _ _ _ h ↦
        CubeSystem.domainSet_injective h, sumIn]
      refine Finset.sum_congr rfl fun F hF ↦ ?_
      rw [CubeSystem.levelPoint_eq_emb_centre (hj := hj)]
      refine (E.toTermFamily_apply (Finset.mem_filter.1 hF).1 _ _).trans ?_
      exact congrArg (E F · _) (C.pairOnEquiv_symm_restrictPair hG _ U)
    · rw [CubeSystem.cellDomains_eq_empty hy, Finset.sum_empty]
  refine (Finset.sum_congr rfl fun y _ ↦ key y).trans ?_
  rw [(C.levelCellEquiv hj).sum_comp fun z ↦ if z ∈ (C.cells (j + 1) hj).pointsIn T then
    E.sumIn (C.spacing 0 : ℂ) hG Λ U z else 0, Finset.sum_ite_mem, Finset.univ_inter]

/-- **A part of the sum of a family at the configurations of a chart is that of upstream's terms**
(Core `lem:cell-energy`, "The kernel of the cell"): the sum over the points of `T^{(j+1)}` in `S` of
the terms of the domains in `Λ` at the configuration `e^{ia₀ℋ(B)}` of the chart is `partialPhi`. -/
theorem RegularFamily.partialPhi_toTermFamily {hG : G.LieInput} {Q : PairSetting hG C.seqDom}
    (c : ZoneChart C.seqDom Q univ (j + 1) hj)
    (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)) (Λ S : Finset (Site C.size))
    (B : LBond (zoneT C.seqDom Q univ (j + 1) hj) → G.lieCSubmodule hG) :
    partialPhi C.seqDom c E.toTermFamily (C.cellDomains hj Λ S) B =
      ∑ z ∈ (C.cells (j + 1) hj).pointsIn S, E.sumIn (C.spacing 0 : ℂ) hG Λ
        ((zoneE c (dataL hG _ B)).cast C.size_eq_N0.symm) z := by
  rw [← E.sum_toTermFamily_restrictPair, Config.cast_cast, Config.cast_rfl]
  rfl

omit [NeZero N] in
/-- The sum of a family over the domains of a point at a gauge transform with values in `G`, if the
terms are invariant at the pairs of `U`. -/
private theorem RegularFamily.sumIn_gauge_of_forall {n : ℕ} [NeZero n] {π c : CubeGrid n}
    {E : RegularFamily N π c} (a : ℂ) (hG : G.LieInput) {Λ : Finset (Site n)} {U : Config N n}
    {w : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hw : ∀ x, w x ∈ G.carrier) {z : c.Idx}
    (h : ∀ X ∈ Cubes.domains π.num, z ∈ c.pointsIn (π.unionSites X) →
      E X ((PairOn.ofCurrent a hG (π.unionSites X) U).gauge w) z =
        E X (PairOn.ofCurrent a hG (π.unionSites X) U) z) :
    E.sumIn a hG Λ (U.gauge w) z = E.sumIn a hG Λ U z :=
  Finset.sum_congr rfl fun X hX ↦ by
    obtain ⟨hX, hz, -⟩ := Finset.mem_filter.1 hX
    rw [PairOn.ofCurrent_gauge_of_mem_carrier a hG U hw]
    exact h X hX hz

omit [NeZero N] in
/-- **The sum of a family over the domains of a point is invariant under the gauge transformations
with values in `G`** (Core `def:regular-terms`(ii), `eq:regular-sum`), at the configurations whose
pairs lie in the spaces. -/
theorem RegularFamily.IsRegular.sumIn_gauge {n : ℕ} [NeZero n] {π c : CubeGrid n}
    {E : RegularFamily N π c} {𝔘 : PairSets N π} {E₀ κ : ℝ} (hE : E.IsRegular G 𝔘 E₀ κ) (a : ℂ)
    (hG : G.LieInput) {Λ : Finset (Site n)} {U : Config N n}
    (hU : ∀ X, PairOn.ofCurrent a hG (π.unionSites X) U ∈ 𝔘 X)
    {w : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hw : ∀ x, w x ∈ G.carrier) (z : c.Idx) :
    E.sumIn a hG Λ (U.gauge w) z = E.sumIn a hG Λ U z :=
  sumIn_gauge_of_forall a hG hw fun X hX hz ↦ hE.gauge_invariant X hX z hz _ (hU X) w hw

omit [NeZero N] in
/-- **The sum of a family over the domains of a point is invariant under the gauge transformations
with values in `G`**, at the gauge fields, for a family which is invariant at the real pairs. -/
theorem RegularFamily.IsInvariant.sumIn_gauge {n : ℕ} [NeZero n] {π c : CubeGrid n}
    {E : RegularFamily N π c} {𝔘 : PairSets N π} (hE : E.IsInvariant G 𝔘) {a : ℂ} (ha : a.im = 0)
    (hG : G.LieInput) {Λ : Finset (Site n)} {U : Config N n} (hUG : LatticeKappa.IsGField G U)
    (hU : ∀ X, PairOn.ofCurrent a hG (π.unionSites X) U ∈ 𝔘 X)
    {w : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hw : ∀ x, w x ∈ G.carrier) (z : c.Idx) :
    E.sumIn a hG Λ (U.gauge w) z = E.sumIn a hG Λ U z :=
  sumIn_gauge_of_forall a hG hw fun X hX hz ↦
    hE.gauge_invariant X hX z hz _ (hU X) (PairOn.isReal_ofCurrent hG ha hUG) w hw

/-! ### A part of the sum at the minimal configurations of the torus -/

/-- **The minimal configurations of the torus are gauge transforms of those of the chart**, on the
lattice of the cube system (`eventually_torusMovedMinimiser_eq_gauge_zoneE`): for the real fields
`B` of `T^{(j+1)}` near `0`, `U_{j+1}(e^{iB}) = (e^{ia₀ℋ(ιB)})^w` with `w` with values in `G`. -/
theorem eventually_torusMovedMinimiser_eq_gauge_cast_zoneE [CompactSpace G.carrier]
    {P : PairSpaceParams N C G} {P₀ : DerivedConstants P.setting.hG C.L} (hP₀ : P₀.Good)
    (hP : P.setting.consts.SameNumbers P₀) (hL : 28 ≤ C.L)
    {r : ℝ} {hr : G.IsLogRadius r} {L : ℕ} {K : MinimiserConstants G r L}
    {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R] (H : K.IsMinimalOrbit hr P.setting.hG)
    (hK : K.Fits (DomainSeq.torus C.toScales e he R (j + 1) hj)) (hR : 27 ≤ R)
    (hLe : C.L ≤ C.L ^ e) (c : ZoneChart C.seqDom P.setting.pair univ (j + 1) hj) :
    ∀ᶠ B in 𝓝 (0 : Fin 4 × Site (C.cellNum (j + 1)) → GaugeGroup.LieSpace P.setting.hG),
      ∃ w : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) ∧
        torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v j hj B =
          ((zoneE c (dataL P.setting.hG _ (zoneField C.seqDom P.setting.pair hj
            (C.toScales.cellNum_eq_nn hj).symm B))).cast C.size_eq_N0.symm).gauge w := by
  filter_upwards [eventually_torusMovedMinimiser_eq_gauge_zoneE H hK hR hLe C.seqDom rfl P₀ hP₀
      P.setting.pair hP P.setting.layer_ϱb.ge
      (P.setting.pair.two_mul_mul_pow_mc_le (by rw [C.seqDom_L]; omega)) c] with B hU
  obtain ⟨w, hw, hU⟩ := hU
  exact ⟨fun x ↦ w (x.cast C.size_eq_N0), fun x ↦ hw _,
    (Config.cast_cast C.size_eq_N0 C.size_eq_N0.symm _).symm.trans
      ((congrArg (Config.cast C.size_eq_N0.symm) hU).trans (Config.cast_gauge _ _ _))⟩

omit [NeZero N] in
/-- A configuration with a gauge transform with values in `G`, by a gauge transformation with values
in `G`, has values in `G`. -/
theorem isGField_of_eq_gauge {n : ℕ} [NeZero n] {U V : Config N n}
    {w : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hw : ∀ x, w x ∈ G.carrier) (h : U = V.gauge w)
    (hU : LatticeKappa.IsGField G U) : LatticeKappa.IsGField G V := fun μ x ↦ by
  have := G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.inv_mem (hw x)) (h ▸ hU μ x))
    (hw (x + unit _ μ))
  simpa [Config.gauge, mul_assoc] using this

/-- **The images of the minimal configurations of a chart at the real fields of `T^{(j+1)}`** under
a symmetry `h` of the lattice lie near `0` in the sets of pairs which contain the small fields
(Core `lem:cell-energy`, "The kernel of the cell"; `HasSmallFields.eventually_act_zoneE_mem`). -/
theorem HasSmallFields.eventually_act_zoneE_zoneField_mem {P : PairSpaceParams N C G}
    {π : CubeGrid C.size} {𝔘 : PairSets N π}
    (h𝔘 : HasSmallFields P.setting.hG (C.spacing 0 : ℂ) 𝔘)
    (c : ZoneChart C.seqDom P.setting.pair univ (j + 1) hj) (h : LatticeSymm C.size) :
    ∀ᶠ B in 𝓝 (0 : Fin 4 × Site (C.cellNum (j + 1)) → GaugeGroup.LieSpace P.setting.hG),
      ∀ X, PairOn.ofCurrent (C.spacing 0 : ℂ) P.setting.hG (π.unionSites X)
        (AverageHolo.act h⁻¹.bond ((zoneE c (dataL P.setting.hG _ (zoneField C.seqDom
          P.setting.pair hj (C.toScales.cellNum_eq_nn hj).symm B))).cast C.size_eq_N0.symm)) ∈
            𝔘 X :=
  ((tendsto_zoneField P.setting.pair hj (C.toScales.cellNum_eq_nn hj).symm).eventually
    (h𝔘.eventually_act_zoneE_mem c h)).mono fun _ hB ↦ hB fun _ ↦ GaugeGroup.LieSpace.val_mem _

/-- **A part of the sum of a family at the minimal configurations of the torus is that of upstream's
terms** (Core `lem:cell-energy`, "The kernel of the cell"; `def:polarisation`): for a family of
the scale `j + 1` which is invariant on sets of pairs which contain the small fields and every chart
`c` at the trivial pair, for the real fields `B` of `T^{(j+1)}` near `0` the sum over the points of
`T^{(j+1)}` in `S` of the terms of the domains in `Λ` at `U_{j+1}(e^{iB})` (`torusMovedMinimiser`)
is `partialPhi` at upstream's field `ι B` (`zoneField`).  The minimal configuration is a gauge
transform of that of the chart (`eventually_torusMovedMinimiser_eq_gauge_zoneE`), whose pairs lie in
the sets (`HasSmallFields.eventually_act_zoneE_zoneField_mem`), and the terms are gauge invariant.
-/
theorem RegularFamily.IsInvariant.eventually_sum_sumIn_torusMovedMinimiser_eq_partialPhi
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] {P : PairSpaceParams N C G}
    {P₀ : DerivedConstants P.setting.hG C.L} (hP₀ : P₀.Good)
    (hP : P.setting.consts.SameNumbers P₀) (hL : 28 ≤ C.L)
    {r : ℝ} {hr : G.IsLogRadius r} {L : ℕ} {K : MinimiserConstants G r L}
    {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R] (H : K.IsMinimalOrbit hr P.setting.hG)
    (hK : K.Fits (DomainSeq.torus C.toScales e he R (j + 1) hj)) (hR : 27 ≤ R)
    (hLe : C.L ≤ C.L ^ e) (c : ZoneChart C.seqDom P.setting.pair univ (j + 1) hj)
    {E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)}
    {𝔘 : PairSets N (C.pi (j + 1) hj)} (hE : E.IsInvariant G 𝔘)
    (h𝔘 : HasSmallFields P.setting.hG (C.spacing 0 : ℂ) 𝔘) (Λ S : Finset (Site C.size)) :
    ∀ᶠ B in 𝓝 (0 : Fin 4 × Site (C.cellNum (j + 1)) → GaugeGroup.LieSpace P.setting.hG),
      ∑ z ∈ (C.cells (j + 1) hj).pointsIn S, E.sumIn (C.spacing 0 : ℂ) P.setting.hG Λ
        (torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v j hj B) z =
      partialPhi C.seqDom c E.toTermFamily (C.cellDomains hj Λ S)
        (zoneField C.seqDom P.setting.pair hj (C.toScales.cellNum_eq_nn hj).symm B) := by
  filter_upwards [eventually_torusMovedMinimiser_eq_gauge_cast_zoneE hP₀ hP hL H hK hR hLe c,
    h𝔘.eventually_act_zoneE_zoneField_mem c 1] with B hU hB
  simp only [inv_one, LatticeSymm.act_one] at hB
  obtain ⟨w, hw, hU⟩ := hU
  have hV := isGField_of_eq_gauge hw hU (GField.isGField_toConfig _)
  rw [E.partialPhi_toTermFamily c Λ S, hU]
  exact Finset.sum_congr rfl fun z _ ↦ hE.sumIn_gauge (by simp) _ hV hB hw z

/-- **The total of a family at the minimal configurations of the torus is upstream's function of the
chart** (Core `def:polarisation`): the case `S = Λ = 𝕋`. -/
theorem RegularFamily.IsInvariant.eventually_torusTotal_torusMovedMinimiser_eq_partialPhi
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] {P : PairSpaceParams N C G}
    {P₀ : DerivedConstants P.setting.hG C.L} (hP₀ : P₀.Good)
    (hP : P.setting.consts.SameNumbers P₀) (hL : 28 ≤ C.L)
    {r : ℝ} {hr : G.IsLogRadius r} {L : ℕ} {K : MinimiserConstants G r L}
    {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R] (H : K.IsMinimalOrbit hr P.setting.hG)
    (hK : K.Fits (DomainSeq.torus C.toScales e he R (j + 1) hj)) (hR : 27 ≤ R)
    (hLe : C.L ≤ C.L ^ e) (c : ZoneChart C.seqDom P.setting.pair univ (j + 1) hj)
    {E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)}
    {𝔘 : PairSets N (C.pi (j + 1) hj)} (hE : E.IsInvariant G 𝔘)
    (h𝔘 : HasSmallFields P.setting.hG (C.spacing 0 : ℂ) 𝔘) :
    ∀ᶠ B in 𝓝 (0 : Fin 4 × Site (C.cellNum (j + 1)) → GaugeGroup.LieSpace P.setting.hG),
      E.torusTotal (C.spacing 0 : ℂ) P.setting.hG
        (torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v j hj) B =
      partialPhi C.seqDom c E.toTermFamily (C.cellDomains hj Finset.univ Finset.univ)
        (zoneField C.seqDom P.setting.pair hj (C.toScales.cellNum_eq_nn hj).symm B) := by
  refine (hE.eventually_sum_sumIn_torusMovedMinimiser_eq_partialPhi hP₀ hP hL H hK hR hLe c h𝔘
    Finset.univ Finset.univ).mono fun B hB ↦ ?_
  rw [← hB]
  simp [RegularFamily.torusTotal, CubeGrid.pointsIn]

/-- Special case of
`RegularFamily.IsInvariant.eventually_sum_sumIn_torusMovedMinimiser_eq_partialPhi`. -/
theorem RegularFamily.IsRegular.eventually_sum_sumIn_torusMovedMinimiser_eq_partialPhi
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] {P : PairSpaceParams N C G}
    {P₀ : DerivedConstants P.setting.hG C.L} (hP₀ : P₀.Good)
    (hP : P.setting.consts.SameNumbers P₀) (hL : 28 ≤ C.L)
    {r : ℝ} {hr : G.IsLogRadius r} {L : ℕ} {K : MinimiserConstants G r L}
    {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R] (H : K.IsMinimalOrbit hr P.setting.hG)
    (hK : K.Fits (DomainSeq.torus C.toScales e he R (j + 1) hj)) (hR : 27 ≤ R)
    (hLe : C.L ≤ C.L ^ e) (c : ZoneChart C.seqDom P.setting.pair univ (j + 1) hj)
    {E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)} {α₀ α₁ E₀ κ : ℝ}
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hE : E.IsRegular G (fun X ↦ pairSpace P (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀)
      E₀ κ) (Λ S : Finset (Site C.size)) :
    ∀ᶠ B in 𝓝 (0 : Fin 4 × Site (C.cellNum (j + 1)) → GaugeGroup.LieSpace P.setting.hG),
      ∑ z ∈ (C.cells (j + 1) hj).pointsIn S, E.sumIn (C.spacing 0 : ℂ) P.setting.hG Λ
        (torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v j hj B) z =
      partialPhi C.seqDom c E.toTermFamily (C.cellDomains hj Λ S)
        (zoneField C.seqDom P.setting.pair hj (C.toScales.cellNum_eq_nn hj).symm B) :=
  hE.isInvariant.eventually_sum_sumIn_torusMovedMinimiser_eq_partialPhi hP₀ hP hL H hK hR hLe c
    (hasSmallFields_pairSpace hP₀ hP hL hj hα₀ hα₁) Λ S

/-- Special case of
`RegularFamily.IsInvariant.eventually_torusTotal_torusMovedMinimiser_eq_partialPhi`. -/
theorem RegularFamily.IsRegular.eventually_torusTotal_torusMovedMinimiser_eq_partialPhi
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] {P : PairSpaceParams N C G}
    {P₀ : DerivedConstants P.setting.hG C.L} (hP₀ : P₀.Good)
    (hP : P.setting.consts.SameNumbers P₀) (hL : 28 ≤ C.L)
    {r : ℝ} {hr : G.IsLogRadius r} {L : ℕ} {K : MinimiserConstants G r L}
    {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R] (H : K.IsMinimalOrbit hr P.setting.hG)
    (hK : K.Fits (DomainSeq.torus C.toScales e he R (j + 1) hj)) (hR : 27 ≤ R)
    (hLe : C.L ≤ C.L ^ e) (c : ZoneChart C.seqDom P.setting.pair univ (j + 1) hj)
    {E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)} {α₀ α₁ E₀ κ : ℝ}
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hE : E.IsRegular G (fun X ↦ pairSpace P (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀)
      E₀ κ) :
    ∀ᶠ B in 𝓝 (0 : Fin 4 × Site (C.cellNum (j + 1)) → GaugeGroup.LieSpace P.setting.hG),
      E.torusTotal (C.spacing 0 : ℂ) P.setting.hG
        (torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v j hj) B =
      partialPhi C.seqDom c E.toTermFamily (C.cellDomains hj Finset.univ Finset.univ)
        (zoneField C.seqDom P.setting.pair hj (C.toScales.cellNum_eq_nn hj).symm B) :=
  hE.isInvariant.eventually_torusTotal_torusMovedMinimiser_eq_partialPhi hP₀ hP hL H hK hR hLe c
    (hasSmallFields_pairSpace hP₀ hP hL hj hα₀ hα₁)

end WilsonLoop

end CoreLean
