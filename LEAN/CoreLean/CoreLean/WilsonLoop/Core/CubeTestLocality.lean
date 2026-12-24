module

public import CoreLean.WilsonLoop.Core.History
public import CoreLean.WilsonLoop.Core.MinimiserLocality
public import CoreLean.WilsonLoop.Core.StepBonds

@[expose] public section

/-!
# The plaquette test of a cube reads the field on `□^{∼4}` only

The plaquette test `f_□(V_j)` of a cube `□` of `𝗌_j` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:cube-minimiser`(ii), `cubeTest`)
is a function of the field `V_j` of `T^{(j)}` which reads it only on the bonds of `T^{(j)}` within
`□^{∼4}` (Core, `lem:box-tests`: "the factor `χ̄(f_□(V_n)/ε_n)` depends on `V_n` only through its
restriction to `□^{∼4}`").  The test reads `V_j` through three things, each local:

* the regularity of the data `V_□ = M^i(Q^{s*}_j V_j)` on `□^{∼4}`, and the constraints
  `𝔙_W(V_□)`, which read the data up to the order `j` on the bonds in `□^{∼4}` only
  (`Data.EqOnBondsUpTo.isRegularData_iff`,
  `DomainSeq.ContainsLayerBlocks.fieldsWithData_congr`), the data of a cube
  reading `V_j` on `□^{∼4}` only (`EqOnBondsIn.eqOnBondsUpTo_cubeData`);
* the domain `𝒪_W` of the averages read (`avgDomainOn`), which on a support
  does not depend on the data at all (`DomainSeq.ContainsLayerBlocks.avgDomainOn_eq`): the
  condition of the first branch of `eq:average` at a bond reads the field on the two blocks of the
  bond only (`lem:average`(ii), `Config.avgLoopsAt_congr`), so the domain read on a union
  `W` of cells reads the field on the bonds in `W` only (`fineAvgDomainOn_congr`).

Hence the fibres of the graph `cubeGraph` over two fields which agree on
`□^{∼4}` are equal (`mk_mem_cubeGraph_congr`), and so are the tests (`cubeTest_congr`).  The test
function `χ_j(X)` of `def:soft-test` reads the field on the sets `□^{∼4}` of its cubes only
(`CubeTestParams.testProduct_congr`, `HistoryTests.regionTest_congr`), and on a set `Y^{∼-d}`,
`d ≥ 1`, these lie in `Y` (`HistoryTests.regionTest_shrinkSites_congr`).

## Main statements

* `Config.avgLoopsAt_congr`: the condition `𝒪_c` of a bond reads the configuration on the
  two blocks of the bond only.
* `fineAvgDomainOn_congr` (`lem:average`(ii)): the domain of the averages read
  on a union `W` of cells of `T^{(j)}` reads the field on the bonds in `W` only.
* `DomainSeq.ContainsLayerBlocks.mem_layerAvgDomain_congr`,
  `DomainSeq.ContainsLayerBlocks.avgDomainOn_eq`: on a set which contains the
  blocks of the bonds of its layers, `𝒪_W` reads the field on `W` only, and the fields on `W` in
  `𝒪_W` do not depend on the data.
* `cubeTest_congr` (`def:cube-minimiser`(ii), `lem:box-tests`): `f_□(V_j)`
  reads `V_j` on the bonds within `□^{∼4}` only.
* `CubeTestParams.testProduct_congr`,
  `HistoryTests.regionTest_congr` (`def:soft-test`): so does `χ_j(X)`, on the
  sets `□^{∼4}` of the cubes of `𝗌_j` in `X`.
* `cubeSupport_subset_unionSites_of_mem_shrinkCubes`,
  `HistoryTests.regionTest_shrinkSites_congr`: for a cube of `𝗌_j` in
  `Ω^{∼-d}`, `d ≥ 1`, `□^{∼4}` lies in `Ω`; so `χ_j(Y^{∼-d})` reads the field in `Y` only.
* `CubeSystem.cubeSupport_subset_unionSites_enlarge_cubeOf`,
  `CubeSystem.disjoint_cubeSupport_unionSites`,
  `HistoryTests.regionTest_sdiff_unionSites_enlarge_congr`: the outside form: for a cube `□` of
  `𝗌_j` and `j ≤ i`, `□^{∼4}` lies in the cubes of `𝗋_i` touching that of `□`; so
  `χ_n(X \ Ω^∼_{n+1})` reads `V_n` off the bonds meeting `Ω_{n+1}` only (`thm:step-identity`).

## Implementation notes

The statements need no hypothesis on the numbers of the tests (`CubeTestParams`): in particular not
the conditions `2L ≤ 27 M_c` and `0 ≤ a^v_0 ≤ c₂` under which the constraint set lies in `𝒪_W`
(`cubeConstraintSet_subset_avgDomainOn`), since `𝒪_W` is shown not to depend
on the field at all.

## References

* Core, `def:average`, `lem:average`(ii), `def:cube-minimiser`(ii), `def:soft-test`,
  `lem:box-tests`.
-/

open Finset

open scoped ENNReal

noncomputable section

namespace CoreLean

variable {N : ℕ}

/-! ### The condition of the first branch of the average at a bond -/

section AvgLoopsAt

open AverageHolo BlockPaths LatticePaths AxialReference WilsonLoop

/-- **The loops of a bond lie in the ball for both or neither** of two configurations which agree
on the positive bonds with both ends in the two blocks `B(c₋) ∪ B(c₊)` of the bond (Core,
`def:average`, `lem:average`(ii)), for an odd `L`: the condition `𝒪_c` reads the configuration on
these bonds only (`Config.hol_lpathZ_congr`). -/
theorem Config.avgLoopsAt_congr {n L : ℕ} [NeZero (L * n)] {r : ℝ} (hL : Odd L) (hn : 2 ≤ n)
    {μ : Fin 4} {y : Site n} {U U' : Config N (L * n)}
    (h : ∀ σ w, blockPair L μ y w → blockPair L μ y (w + unit _ σ) → U σ w = U' σ w) :
    U.AvgLoopsAt r L μ y ↔ U'.AvgLoopsAt r L μ y := by
  simp only [Config.AvgLoopsAt, Config.hol_lpathZ_congr hL hn h]

end AvgLoopsAt

namespace WilsonLoop

/-! ### The domain of the averages read on a set -/

section AvgDomain

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} (hr : G.IsLogRadius r)

/-- **The domain of the averages read on a union of cells reads the field there only** (Core,
`def:average`, `lem:average`(ii)): if `W` is a union of cells of `T^{(j)}`, two fine fields which
agree on the bonds in `W` lie in `fineAvgDomainOn W j` together.  The condition at a bond of
`T^{(i+1)}` with both ends in `W` reads `M^i` on the bonds of the two blocks of the bond
(`Config.avgLoopsAt_congr`), whose ends lie in `W`, and there `M^i` reads the field on the bonds in
`W` only (`fieldAverage_apply_congr`). -/
theorem fineAvgDomainOn_congr {W : Finset (Site S.size)} {j : ℕ} (hj : j ≤ S.k)
    (hW : (S.cells j hj).IsUnion W) {V V' : GField G S.size} (h : EqOnBondsIn W V V') :
    V ∈ fineAvgDomainOn S hr W j hj ↔ V' ∈ fineAvgDomainOn S hr W j hj := by
  have hV : ∀ μ x, x ∈ W → x + unit _ μ ∈ W → V μ x = V' μ x :=
    fun μ x hx hx' ↦ h (μ, x) (mem_bondsIn.2 ⟨hx, hx'⟩)
  refine forall₂_congr fun i hi ↦ forall₄_congr fun μ y hy hy' ↦ ?_
  have h2 : S.L * S.cellNum (i + 1) = S.cellNum i := S.L_mul_cellNum_succ (by omega)
  refine Config.avgLoopsAt_congr S.odd_L (S.two_le_cellNum _) fun σ w hw hw' ↦ ?_
  simp only [GField.toConfig_apply, GField.cast_apply]
  refine congrArg Subtype.val (fieldAverage_apply_congr S hr hj hW hV (by omega) σ _
    (S.centre_natCast_val_mem hj hW (by omega) hy hy' hw) ?_)
  convert S.centre_natCast_val_mem hj hW (by omega) hy hy' hw' using 2
  exact congrArg _ (natCast_val_add_unit h2 w σ).symm

variable {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {W : Finset (Site S.size)}

/-- **On a set which contains the blocks of the bonds of its layers, the domain `𝒪_W` of the
averages read by the constraints reads the field on `W` only** (Core, `def:average` and the remark
after it, `lem:average`(ii)): the blocks of each bond of a layer with both ends in `W` lie in `W`
(`DomainSeq.ContainsLayerBlocks`), and the domain read on them reads the field on their bonds only
(`fineAvgDomainOn_congr`). -/
theorem DomainSeq.ContainsLayerBlocks.mem_layerAvgDomain_congr (hW : D.ContainsLayerBlocks W)
    {F F' : GField G S.size} (h : EqOnBondsIn W F F') :
    F ∈ layerAvgDomain hr D W ↔ F' ∈ layerAvgDomain hr D W := by
  simp only [mem_layerAvgDomain]
  refine forall₄_congr fun i hi b hb ↦ forall₂_congr fun hb₁ hb₂ ↦ ?_
  exact fineAvgDomainOn_congr hr hi (S.isUnion_bondCells hi b)
    (h.mono (hW i hi b hb hb₁ hb₂))

/-- **On a support, the fields in `𝒪_W` do not depend on the data** (Core, `def:average` and the
remark after it, `def:support`, `lem:average`(ii)): on a set which contains the blocks of the
bonds of its layers, a field on `W` continued by the backgrounds of any two data lies in
`layerAvgDomain D W` for both or neither. -/
theorem DomainSeq.ContainsLayerBlocks.avgDomainOn_eq (hW : D.ContainsLayerBlocks W)
    (V V' : Data G S) : avgDomainOn hr D W V = avgDomainOn hr D W V' :=
  Set.ext fun U ↦ hW.mem_layerAvgDomain_congr hr fun _ hb ↦
    SupportField.extend_congr V.background V'.background U hb

end AvgDomain

/-! ### The plaquette test of a cube -/

section CubeTest

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {C : CubeSystem}
  {hr : G.IsLogRadius r} {eMc M₁ : ℕ} {heMc : eMc ≤ C.mT} {j : ℕ} {hj : j ≤ C.k}
  {c : (C.s j hj).Idx} {hG : G.LieInput} {V V' : GField G (C.cellNum j)}

/-- **The fibre of the graph of the problem of a cube reads the field on `□^{∼4}` only** (Core,
`def:cube-minimiser`(ii), `lem:box-tests`): over two fields of `T^{(j)}` which agree on the bonds
within `□^{∼4}`, the fibres `𝔘_W(α) ∩ 𝔙_W(V_□) ∩ 𝒪_W` are equal.  The data `V_□` agree up to the
order `j` on the bonds in `□^{∼4}` (`EqOnBondsIn.eqOnBondsUpTo_cubeData`), so the constraints
agree (`DomainSeq.ContainsLayerBlocks.fieldsWithData_congr`), and `𝒪_W` does not depend on the
data (`DomainSeq.ContainsLayerBlocks.avgDomainOn_eq`). -/
theorem mk_mem_cubeGraph_congr
    (h : EqOnBondsIn (n := C.cellNum j) ((C.cells j hj).pointsIn (cubeSupport C j hj c 4)) V V')
    {α : ℝ} (U : SupportField G (cubeSupport C j hj c 4)) :
    (V, U) ∈ cubeGraph C hr eMc M₁ heMc j hj c hG α ↔
      (V', U) ∈ cubeGraph C hr eMc M₁ heMc j hj c hG α := by
  have hW := isUnion_cubeSupport C j hj c 4
  have hΩ := cubeSeq_Ω_succ C eMc M₁ heMc j hj c
  have hL := DomainSeq.containsLayerBlocks_of_isUnion hj hW hΩ
  have hd := h.eqOnBondsUpTo_cubeData hr hW
  simp only [cubeGraph, cubeConstraintSet, constraintSet, Set.mem_ofPred_eq, Set.mem_inter_iff,
    hL.fieldsWithData_congr (hd.eqOnLayers hΩ), hL.avgDomainOn_eq hr (cubeData C hr j hj V)
      (cubeData C hr j hj V')]

variable {a₀v a₁v : ℝ}

/-- **The plaquette test of a cube reads the field on `□^{∼4}` only** (Core,
`def:cube-minimiser`(ii), `lem:box-tests`): two fields of `T^{(j)}` which agree on the bonds of
`T^{(j)}` within `□^{∼4}` have the same test `f_□`.  The regularity of the data reads them on
`□^{∼4}` only (`Data.EqOnBondsUpTo.isRegularData_iff`), and the fibres of the graph are equal
(`mk_mem_cubeGraph_congr`).  No condition on the numbers of the test. -/
theorem cubeTest_congr
    (h : EqOnBondsIn (n := C.cellNum j) ((C.cells j hj).pointsIn (cubeSupport C j hj c 4)) V V') :
    cubeTest C hr eMc M₁ heMc j hj c hG a₀v a₁v V =
      cubeTest C hr eMc M₁ heMc j hj c hG a₀v a₁v V' := by
  have hreg : IsRegularCubeData C hr eMc M₁ heMc j hj c a₁v V ↔
      IsRegularCubeData C hr eMc M₁ heMc j hj c a₁v V' :=
    (h.eqOnBondsUpTo_cubeData hr (isUnion_cubeSupport C j hj c 4)).isRegularData_iff hj
      (isUnion_cubeSupport C j hj c 4) (cubeSeq_Ω_succ C eMc M₁ heMc j hj c)
  by_cases hV : IsRegularCubeData C hr eMc M₁ heMc j hj c a₁v V
  · rw [cubeTest_of_isRegularCubeData hV, cubeTest_of_isRegularCubeData (hreg.1 hV)]
    exact SetRel.fiberArgminSupOrTop_eq_of_equiv (Equiv.refl _) (mk_mem_cubeGraph_congr h)
      (fun _ ↦ rfl) fun _ ↦ rfl
  · rw [cubeTest_of_not_isRegularCubeData hV,
      cubeTest_of_not_isRegularCubeData (mt hreg.2 hV)]

end CubeTest

/-! ### The test functions of a set -/

section TestProduct

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {j : ℕ} {hj : j ≤ C.k}
  {V V' : GField G (C.cellNum j)}

/-- **The plaquette test at the numbers `P` reads the field on `□^{∼4}` only**
(`cubeTest_congr`). -/
theorem CubeTestParams.test_congr (P : CubeTestParams C G) {c : (C.s j hj).Idx}
    (h : EqOnBondsIn (n := C.cellNum j) ((C.cells j hj).pointsIn (cubeSupport C j hj c 4)) V V') :
    P.test j hj c V = P.test j hj c V' :=
  cubeTest_congr h

/-- **The test function `χ_j(X)` reads the field on the sets `□^{∼4}` of its cubes only** (Core,
`def:soft-test`, `lem:box-tests`): two fields which agree on the bonds within `□^{∼4}` for every
cube `□` of `𝗌_j` in `X` have the same `χ_j(X)`. -/
theorem CubeTestParams.testProduct_congr (P : CubeTestParams C G) (κ : ℝ) (t : ℝ≥0∞)
    {X : Finset (Site C.size)}
    (h : ∀ c ∈ (C.s j hj).inner X,
      EqOnBondsIn (n := C.cellNum j) ((C.cells j hj).pointsIn (cubeSupport C j hj c 4)) V V') :
    P.testProduct j hj κ t X V = P.testProduct j hj κ t X V' := by
  simp only [testProduct_eq_softProduct, softProduct]
  exact prod_congr rfl fun c hc ↦ by rw [P.test_congr (h c hc)]

/-- **The test function `χ_j(X)` of a history reads the field on the sets `□^{∼4}` of its cubes
only** (Core, `def:soft-test`, `lem:box-tests`; `χ₀ = 1`). -/
theorem HistoryTests.regionTest_congr (H : HistoryTests C G) {X : Finset (Site C.size)}
    (h : ∀ c ∈ (C.s j hj).inner X,
      EqOnBondsIn (n := C.cellNum j) ((C.cells j hj).pointsIn (cubeSupport C j hj c 4)) V V') :
    H.regionTest j hj X V = H.regionTest j hj X V' := by
  simp only [regionTest]
  split_ifs
  · rfl
  · exact H.cubeTest.testProduct_congr _ _ h

/-- **For a cube of `𝗌_j` in `Ω^{∼-d}`, `d ≥ 1`, the set `□^{∼l}` lies in `Ω`**, for
`L + l ≤ L²` (Core, the proofs of `lem:region-cascade`(ii), `lem:old-tests`(iii) and
`lem:box-tests`): `□^{∼l}` lies in the cubes of `𝗋_j` touching the cube which contains `□`
(`cubeSupport_subset_unionSites_enlarge`). -/
theorem cubeSupport_subset_unionSites_of_mem_shrinkCubes {d : ℕ} (hd : 1 ≤ d)
    {Ω : Finset (C.r j hj).Idx} {c : (C.s j hj).Idx} (hc : c ∈ C.shrinkCubes j hj d Ω) {l : ℕ}
    (hl : C.L + l ≤ C.L ^ 2) : cubeSupport C j hj c l ⊆ (C.r j hj).unionSites Ω := by
  refine (cubeSupport_subset_unionSites_enlarge C j hj c hl).trans
    (CubeGrid.unionSites_mono fun c' hc' ↦ ?_)
  refine (Cubes.mem_shrink.1 (CubeSystem.mem_shrinkCubes.1
    (CubeSystem.shrinkCubes_anti_left hd Ω hc))) c' ?_
  obtain ⟨d, hd, hdc'⟩ := Cubes.mem_enlarge.1 hc'
  rwa [mem_singleton.1 hd] at hdc'

/-- **The test function of `Y^{∼-d}`, `d ≥ 1`, reads the field in `Y` only** (Core,
`lem:box-tests`, `def:r-operation`(iii)): two fields which agree on the bonds of `T^{(j)}` within
`Y` have the same `χ_j(Y^{∼-d})`, the operation `∼` being that of `𝗋_j`; for each cube `□` of
`𝗌_j` in `Y^{∼-d}`, `□^{∼4}` lies in `Y` (`cubeSupport_subset_unionSites_of_mem_shrinkCubes`). -/
theorem HistoryTests.regionTest_shrinkSites_congr (H : HistoryTests C G)
    {Y : Finset (Site C.size)} {d : ℕ} (hd : 1 ≤ d)
    (h : EqOnBondsIn (n := C.cellNum j) ((C.cells j hj).pointsIn Y) V V') :
    H.regionTest j hj ((C.r j hj).shrinkSites Y d) V =
      H.regionTest j hj ((C.r j hj).shrinkSites Y d) V' := by
  refine H.regionTest_congr fun c hc ↦ h.mono (CubeGrid.pointsIn_mono ?_)
  rw [CubeSystem.inner_shrinkSites] at hc
  exact (cubeSupport_subset_unionSites_of_mem_shrinkCubes hd hc
    (by have := C.three_le_L; nlinarith)).trans (CubeGrid.unionSites_inner_subset Y)

end TestProduct

/-! ### The sets `□^{∼l}` outside a union of cubes of a coarser grid -/

section Outside

open Cubes CubeGrid

/-- **`Y' ⊆ (cover Y)^∼`**: a cube of a coarser grid `G` which contains a cube of `g` touching `Y`
touches the cube of `G` which contains that cube of `Y`, the parents of touching cubes touching
(`CubeGrid.Touch.parent`).  Belongs next to `CubeGrid.meet` (`Core/CubeUnion.lean`). -/
theorem CubeGrid.meet_subset_enlarge_cover {n : ℕ} [NeZero n] {g G : CubeGrid n}
    (h : g.side ∣ G.side) (Y : Finset g.Idx) : meet g G Y ⊆ enlarge (cover g G Y) := fun Q hQ ↦ by
  obtain ⟨q, rfl, c, hc, hcq⟩ := mem_meet.1 hQ
  exact mem_enlarge.2 ⟨_, mem_cover.2 ⟨c, hc, rfl⟩, Touch.parent h hcq⟩

/-- **Fields which agree off the bonds meeting `Y` agree on the bonds of a set `X` disjoint from
`Y`**, the points of `T^{(j)}` in `X` being those whose centres lie in `X`. -/
theorem Scales.eqOnBondsIn_pointsIn_of_disjoint {S : Scales} {j : ℕ} {hj : j ≤ S.k}
    {X Y : Finset (Site S.size)} (hXY : Disjoint X Y) {α : Type*}
    {U U' : Fin 4 → Site (S.cellNum j) → α}
    (h : ∀ b ∉ S.bondsMeeting j hj Y, U b.1 b.2 = U' b.1 b.2) :
    EqOnBondsIn ((S.cells j hj).pointsIn X) U U' := fun b hb ↦ by
  obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
  refine h b (Scales.mem_bondsMeeting.not.2 (not_or.2 ⟨fun h' ↦ ?_, fun h' ↦ ?_⟩))
  exacts [disjoint_left.1 hXY (mem_pointsIn.1 h₁) h', disjoint_left.1 hXY (mem_pointsIn.1 h₂) h']

namespace CubeSystem

variable {C : CubeSystem}

/-- **`□^{∼l}` lies in the cubes of `𝗋_i` touching the cube of `𝗋_i` of the centre of `□`**, for
a cube `□` of `𝗌_j`, `j ≤ i`, and `L + l ≤ L²`: for `i = j` this is
`cubeSupport_subset_unionSites_enlarge`, and the grid `𝗋_j` is finer than `𝗋_i`
(`CubeSystem.r_side_dvd_r_of_le`). -/
theorem cubeSupport_subset_unionSites_enlarge_cubeOf {j i : ℕ} (hji : j ≤ i) (hi : i ≤ C.k)
    (c : (C.s j (hji.trans hi)).Idx) {l : ℕ} (hl : C.L + l ≤ C.L ^ 2) :
    cubeSupport C j (hji.trans hi) c l ⊆
      (C.r i hi).unionSites (enlarge {(C.r i hi).cubeOf ((C.s j (hji.trans hi)).centre c)}) := by
  have hdvd := C.r_side_dvd_r_of_le hji hi
  refine (cubeSupport_subset_unionSites_enlarge C j _ c hl).trans
    ((unionSites_enlarge_subset_meet hdvd _).trans
      (unionSites_mono ((meet_subset_enlarge_cover hdvd _).trans (enlarge_mono fun Q hQ ↦ ?_))))
  obtain ⟨P, hP, rfl⟩ := mem_cover.1 hQ
  rw [mem_singleton.1 hP, ← cubeOf_centre_eq_parent (C.s_side_dvd_r _), parent_cubeOf hdvd]
  exact mem_singleton_self _

/-- **`□^{∼l}` shares no site with a union `Z` of cubes of `𝗋_i` if the cube of `𝗋_i` of the centre
of `□` touches no cube of `Z`**, for a cube `□` of `𝗌_j`, `j ≤ i`, and `L + l ≤ L²`: the
"outside" form of `cubeSupport_subset_unionSites_of_mem_shrinkCubes`. -/
theorem disjoint_cubeSupport_unionSites {j i : ℕ} (hji : j ≤ i) (hi : i ≤ C.k)
    (c : (C.s j (hji.trans hi)).Idx) {Z : Finset (C.r i hi).Idx}
    (hc : (C.r i hi).cubeOf ((C.s j (hji.trans hi)).centre c) ∉ enlarge Z) {l : ℕ}
    (hl : C.L + l ≤ C.L ^ 2) :
    Disjoint (cubeSupport C j (hji.trans hi) c l) ((C.r i hi).unionSites Z) :=
  disjoint_left.2 fun _ hx hxZ ↦ hc <| by
    obtain ⟨Q, hQ, hQx⟩ :=
      mem_enlarge.1 (mem_unionSites.1 (cubeSupport_subset_unionSites_enlarge_cubeOf hji hi c hl hx))
    rw [mem_singleton.1 hQ] at hQx
    exact mem_enlarge.2 ⟨_, mem_unionSites.1 hxZ, Near.symm hQx⟩

end CubeSystem

/-- **`χ_n(X \ Ω^∼_{n+1})` reads `V_n` off the bonds meeting `Ω_{n+1}` only** (Core,
`thm:step-identity`, `def:soft-test`): for a cube `□` of `𝗌_n` outside `Ω^∼_{n+1}`, the set
`□^{∼4}` lies in the cubes of `𝗋_{n+1}` touching that of `□`
(`CubeSystem.disjoint_cubeSupport_unionSites`), none in `Ω_{n+1}`; the test reads the field there
only (`HistoryTests.regionTest_congr`).  The "outside" form of `regionTest_shrinkSites_congr`. -/
theorem HistoryTests.regionTest_sdiff_unionSites_enlarge_congr {G : GaugeGroup N}
    [CompactSpace G.carrier] {C : CubeSystem} (H : HistoryTests C G) {n : ℕ} (hk : n < C.k)
    (Ω : Finset (C.r (n + 1) hk).Idx) (X : Finset (Site C.size)) {V V' : GField G (C.cellNum n)}
    (h : V' ∈ GField.extensions (C.stepBonds hk Ω) V) :
    H.regionTest n hk.le (X \ (C.r (n + 1) hk).unionSites (enlarge Ω)) V' =
      H.regionTest n hk.le (X \ (C.r (n + 1) hk).unionSites (enlarge Ω)) V := by
  refine H.regionTest_congr fun c hc ↦ Scales.eqOnBondsIn_pointsIn_of_disjoint
    (CubeSystem.disjoint_cubeSupport_unionSites n.le_succ hk c ?_ ?_) h
  · exact fun h' ↦ (mem_sdiff.1 (mem_inner.1 hc (centre_mem_sites c))).2 (mem_unionSites.2 h')
  · have := C.three_le_L
    nlinarith

end Outside

end WilsonLoop

end CoreLean
