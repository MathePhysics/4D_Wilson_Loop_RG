module

public import CoreLean.WilsonLoop.Core.BoxSlice
public import CoreLean.WilsonLoop.Core.MinimiserLocality
public import CoreLean.WilsonLoop.Core.TreatedBoxRegion
public import CoreLean.WilsonLoop.Lattice.ResampleComm

/-!
# The measures `ν^r_X`, `ν̄^r_X` of the box read the field in `X` only

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:box-weight`(ii)) says that the measure
`ν^r_X` of the box of a small and old component `X` "depends on the field `V^out_n` on the bonds
of `X` with no end in `Λ_X`", and the remark after `def:r-operation` draws from it that "the
operations of different components commute, since the measure `ν_X` depends on the field in `X`
only".  `Label.boxMeasureAt_glue` (`Core/BoxWeight.lean`) gives the independence of the bonds with
an end in `Λ_X`; this file gives the rest, the locality in `X`.

The weight `w^r_X` reads the field through the minimiser with free data `U_{n,X}`, through the
background `V^r_Λ`, a critical point of `V ↦ A_X(U_{n,X}(V))` among the small extensions, and
through the values on the bonds with an end in `Λ_X`.  The Core defines `U_{n,Z}(V_n)` for a field
`V_n` on the bonds of `T^{(n)}` in `Z` (`sec:free-data`); the Lean minimiser is a function of the
whole field, and that it reads the field in `Z` only is the named property
`CubeTestParams.IsFreeLocal`, proved on every union `Z` of cells of `T^{(n)}`
(`CubeTestParams.isFreeLocal`).  From it, `V^r_Λ` on the bonds of the box reads the field in `Z`
only (`CubeTestParams.IsFreeLocal.boxBackground_congr`), and so do `w^r_X`, `ν^r_X` and `ν̄^r_X`.

## Main definitions

* `CoreLean.WilsonLoop.CubeTestParams.IsFreeLocal`: `U_{n,Z}` and its domain read the field on the
  bonds of `T^{(n)}` in `Z` only.
* `Label.boxKernelAt`: the kernels `ν̄^r_X` (`true`) and `ν^r_X` (`false`) of the box at the
  orientation `r`.

## Main statements

* `CoreLean.WilsonLoop.CubeTestParams.isFreeLocal`: `IsFreeLocal` on every union `Z` of cells of
  `T^{(n)}`; `Label.IsSmallOld.isFreeLocal`: in particular on a small and old component.
* `CubeTestParams.IsFreeLocal.boxBackground_congr`: `V^r_Λ` on the bonds with an end in `Λ` reads
  the field on the bonds in `Z` only, for a box `Λ` whose bonds lie in `Z`.
* `Label.boxWeight_congr`: `w^r_X` reads the field on the bonds in `X` only.
* `Label.boxWeightedHaar_congr`, `Label.boxNormaliser_congr`, `Label.boxMeasureAt_congr`,
  `Label.boxMeasureGaugeAt_congr`, `Label.boxKernelAt_congr` (Core, `def:box-weight`(ii)): the
  measures of the box, at two outer fields which agree on the bonds of `X` with no end in `Λ_X`,
  are equal.
* `Label.boxDensity_congr` (Core, `lem:box-slice`): the density `w^r_X/𝒩^r_X` of the box reads the
  field on the bonds in `X` only.
* `Label.boxKernelAt_glue_of_disjoint`: hence the kernels `ν̄^r_X`, `ν^r_X` of the box do not read
  the field on a set of bonds disjoint from the bonds in `X`, as the commutation of the operations
  of different components asks (`GField.resampleKernel_comp_comm`).
* `Label.resample_boxKernelAt_comm` (Core, the remark after `def:r-operation`): the resamplings of
  the boxes of distinct small and old components commute, at any orientations;
  `Label.rPrimeAt_comm`, `Label.rPrimeGaugeAt_comm`, `Label.rPrimeGaugeAt_rPrimeAt_comm`: for `𝐑'`
  and `𝐑̄'`.
* `Scales.bondsMeeting_subset_bondsWithin`: the bonds of `T^{(i)}` with an end in `A` lie within
  a set `B ⊇ A` at the distance `≥ L^i` from its complement;
  `Scales.mem_bondsMeeting_of_mem_bondEnds`: a bond with an end whose centre lies in `A` meets `A`.
* `Label.IsSmallOld.bondsMeeting_treatedBox_subset_bondsWithin`,
  `Label.IsSmallOld.treatedBoxBonds_subset_bondsWithin`: the bonds of `T^{(i)}`, `i ≤ n`, with an
  end in `Λ_X` are bonds in `X`; `Label.IsSmallOld.disjoint_treatedBoxBonds_bondsWithin`: those of
  a second component `Y` are not.

## Implementation notes

* **The locality of `U_{n,Z}`.**  `CubeTestParams.isFreeLocal` is the locality of the minimiser
  in the axial gauge on a union of cells (`Data.EqOnBondsUpTo.axialMinimiser_eq`,
  `Core/MinimiserLocality.lean`) for the data of a cube (`EqOnBondsIn.eqOnBondsUpTo_cubeData`): the
  regularity, the constraints and the axial gauge on `Z` read the data up to the order `n` on the
  bonds in `Z` only.  No uniqueness of the minimiser is used.
* The agreement of two fields on the bonds in `Z` is `EqOnBondsIn` of the points of `T^{(n)}` in
  `Z`, the bonds `Scales.bondsWithin` (`Scales.bondsWithin_eq_bondsIn`).

## References

* Core, `sec:free-data`, `def:box-background`, `def:box-weight`(ii), `def:r-operation` and the
  remark after it; ledger #716 (the locality of `ν_X`), #120 (the axial gauge).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-! ### Bonds and plaquettes in a set of sites -/

/-- **A bond of the gauge tree `G_r` of `Q` has an end in `Q`** (Core, `def:box-background`(ii)):
the tree of `h(Q)` has its bonds in `h(Q)` and its root bond ends there. -/
theorem exists_mem_bondEnds_of_mem_gaugeTree {m : ℕ} [NeZero m]
    {h : LatticeSymm m} {Q : Finset (Site m)} {b : Fin 4 × Site m} (hb : b ∈ gaugeTree h Q) :
    ∃ y ∈ bondEnds b, y ∈ Q := by
  obtain ⟨y', hy', hyQ⟩ := (mem_union.1 (mem_gaugeTree.1 hb)).elim
    exists_mem_bondEnds_of_mem_axialTree exists_mem_bondEnds_of_mem_axialRoot
  exact h.exists_mem_bondEnds_of_mem_image hy' hyQ

namespace Scales

variable {S : Scales} {n : ℕ} {hn : n ≤ S.k} {G : GaugeGroup N}

/-- **A bond with an end whose centre lies in `Λ` meets `Λ`.** -/
theorem mem_bondsMeeting_of_mem_bondEnds {Λ : Finset (Site S.size)}
    {b : Fin 4 × Site (S.cellNum n)} {y : Site (S.cellNum n)} (hy : y ∈ bondEnds b)
    (hyΛ : (S.cells n hn).centre y ∈ Λ) : b ∈ S.bondsMeeting n hn Λ := by
  rw [bondEnds, Sym2.mem_iff] at hy
  rcases hy with rfl | rfl
  exacts [mem_bondsMeeting.2 (.inl hyΛ), mem_bondsMeeting.2 (.inr hyΛ)]

/-- Two fields which agree on the bonds of `T^{(n)}` in `Z` agree on the bonds `bondsWithin Z`. -/
theorem apply_eq_of_eqOnBondsIn {Z : Finset (Site S.size)} {V V' : GField G (S.cellNum n)}
    (h : EqOnBondsIn (n := S.cellNum n) ((S.cells n hn).pointsIn Z) V V')
    {b : Fin 4 × Site (S.cellNum n)} (hb : b ∈ S.bondsWithin n hn Z) : V b.1 b.2 = V' b.1 b.2 :=
  h b (mem_bondsWithin_iff_mem_bondsIn.1 hb)

/-- **The plaquettes in `Z` read the field on the bonds in `Z` only.** -/
theorem plaqSmallOn_congr {Z : Finset (Site S.size)} {s : ℝ} {V V' : GField G (S.cellNum n)}
    (h : EqOnBondsIn (n := S.cellNum n) ((S.cells n hn).pointsIn Z) V V') :
    S.PlaqSmallOn n hn Z s V ↔ S.PlaqSmallOn n hn Z s V' :=
  forall₂_congr fun _ hp ↦ Iff.of_eq <| congrArg (fun x : NNReal ↦ (x : ℝ) ≤ s)
    (plaqDev_congr (eqOnBondsIn_toConfig_iff.2 (h.mono (mem_plaquettesIn.1 hp).2)))

/-- **The gauge tree `G_r` of the points in `Λ` lies in the bonds with an end in `Λ`.** -/
theorem gaugeTree_pointsIn_subset_bondsMeeting (h : LatticeSymm (S.cellNum n))
    (Λ : Finset (Site S.size)) :
    gaugeTree h ((S.cells n hn).pointsIn Λ) ⊆ S.bondsMeeting n hn Λ := fun b hb ↦ by
  obtain ⟨y, hy, hyΛ⟩ := exists_mem_bondEnds_of_mem_gaugeTree hb
  exact mem_bondsMeeting_of_mem_bondEnds hy (CubeGrid.mem_pointsIn.1 hyΛ)

end Scales

/-! ### The locality of the minimiser with free data -/

namespace CubeTestParams

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (P : CubeTestParams C G)
  (𝔱 : TransportRule G C.toScales) (n : ℕ) (hn : n ≤ C.k) (Z : Finset (Site C.size))

/-- **`U_{n,Z}` reads the field on the bonds of `T^{(n)}` in `Z` only** (Core, `sec:free-data`:
`U_{n,Z}(V_n)` is defined for "a gauge field `V_n` on the bonds of `T^{(n)}` in `Z`"): two fields
which agree on these bonds have the same minimiser with free data, and it is defined at both or at
neither.  It holds on every union of cells of `T^{(n)}` (`isFreeLocal`). -/
structure IsFreeLocal : Prop where
  /-- The domain of `U_{n,Z}` reads the field on the bonds in `Z` only. -/
  isFreeDefined_congr : ∀ ⦃V V' : GField G (C.cellNum n)⦄,
    EqOnBondsIn (n := C.cellNum n) ((C.cells n hn).pointsIn Z) V V' →
      (P.IsFreeDefined 𝔱 n hn Z V ↔ P.IsFreeDefined 𝔱 n hn Z V')
  /-- `U_{n,Z}` reads the field on the bonds in `Z` only. -/
  freeMinimiser_congr : ∀ ⦃V V' : GField G (C.cellNum n)⦄,
    EqOnBondsIn (n := C.cellNum n) ((C.cells n hn).pointsIn Z) V V' →
      P.freeMinimiser 𝔱 n hn Z V = P.freeMinimiser 𝔱 n hn Z V'

/-- **`U_{n,Z}` reads the field on the bonds of `T^{(n)}` in `Z` only** (Core, `sec:free-data`,
where this is the definition), for every union `Z` of cells of `T^{(n)}`: the data
`M^i(Q^{s*}_n V_n)` agree up to the order `n` on the bonds in `Z`
(`EqOnBondsIn.eqOnBondsUpTo_cubeData`), and the minimal sequence of `Z` of the order `n` has
`Ω₁ ⊆ Z` and `Ω_{n+1} = ∅`, so the minimiser in the axial gauge on `Z` and its domain read them
there only (`Data.EqOnBondsUpTo.axialMinimiser_eq`). -/
theorem isFreeLocal (hZ : (C.cells n hn).IsUnion Z) : P.IsFreeLocal 𝔱 n hn Z := by
  have hΩ1 : (P.freeSeq n hn Z).Ω 1 ⊆ Z := minimalSeq_Ω_one_subset
  have hΩ : (P.freeSeq n hn Z).Ω (n + 1) = ∅ := P.freeSeq_Ω_succ n hn Z
  exact ⟨fun _ _ h ↦ (h.eqOnBondsUpTo_cubeData P.hr hZ).isAxialMinimiserDefined_iff hn hZ hΩ1 hΩ,
    fun _ _ h ↦ (h.eqOnBondsUpTo_cubeData P.hr hZ).axialMinimiser_eq hn hZ hΩ1 hΩ⟩

variable {P 𝔱 n hn Z}

/-- **The least action `A_Z(U_{n,Z}(V))` reads the field on the bonds in `Z` only.** -/
theorem IsFreeLocal.freeAction_congr (hloc : P.IsFreeLocal 𝔱 n hn Z)
    {V V' : GField G (C.cellNum n)}
    (h : EqOnBondsIn (n := C.cellNum n) ((C.cells n hn).pointsIn Z) V V') :
    P.freeAction 𝔱 n hn Z V = P.freeAction 𝔱 n hn Z V' := by
  rw [freeAction, freeAction, hloc.freeMinimiser_congr h]

/-- **The criticality of `A_Z(U_{n,Z}(·))` for the variations on a set `T` of bonds reads the
field on the bonds in `Z` only.** -/
theorem IsFreeLocal.isCriticalOn_congr (hloc : P.IsFreeLocal 𝔱 n hn Z)
    {T : Finset (Fin 4 × Site (C.cellNum n))} {V V' : GField G (C.cellNum n)}
    (h : EqOnBondsIn (n := C.cellNum n) ((C.cells n hn).pointsIn Z) V V') :
    GField.IsCriticalOn T (P.freeAction 𝔱 n hn Z) V ↔
      GField.IsCriticalOn T (P.freeAction 𝔱 n hn Z) V' := by
  have key (B : T → G.lie) (t : ℝ) :
      P.freeAction 𝔱 n hn Z (GField.vary T B t V) =
        P.freeAction 𝔱 n hn Z (GField.vary T B t V') :=
    hloc.freeAction_congr fun b hb ↦ by
      by_cases hbT : (b.1, b.2) ∈ T
      · rw [GField.vary_of_mem B t V hbT, GField.vary_of_mem B t V' hbT, h b hb]
      · rw [GField.vary_of_notMem B t V hbT, GField.vary_of_notMem B t V' hbT, h b hb]
  simp only [GField.IsCriticalOn, key]

variable {Λ : Finset (Site C.size)} {s : ℝ} {h : LatticeSymm (C.cellNum n)}

/-- The critical small extensions equal to `1` on `G_r` of two outer fields which agree on the
bonds in `Z` correspond by the transfer `W ↦ glue (W on 𝖻_Λ) V'`. -/
theorem IsFreeLocal.glue_mem_boxCriticalGraph (hloc : P.IsFreeLocal 𝔱 n hn Z)
    {V V' W : GField G (C.cellNum n)}
    (hV : EqOnBondsIn (n := C.cellNum n) ((C.cells n hn).pointsIn Z) V V')
    (hW : (V, W) ∈ P.boxCriticalGraph 𝔱 n hn Z Λ s h) :
    (V', GField.glue _ (GField.restrict (C.bondsMeeting n hn Λ) W) V') ∈
      P.boxCriticalGraph 𝔱 n hn Z Λ s h := by
  obtain ⟨⟨⟨hext, hsmall⟩, hcrit⟩, htree⟩ := hW
  dsimp only at hext hsmall hcrit htree
  set B := C.bondsMeeting n hn Λ
  have hWW : EqOnBondsIn (n := C.cellNum n) ((C.cells n hn).pointsIn Z) W
      (GField.glue B (GField.restrict B W) V') :=
    fun b hb ↦ by
      by_cases hbB : (b.1, b.2) ∈ B
      · rw [GField.glue_of_mem hbB]
        rfl
      · rw [GField.glue_of_notMem hbB, hext b hbB, hV b hb]
  refine ⟨⟨⟨GField.glue_mem_extensions _ _ _, (Scales.plaqSmallOn_congr hWW).1 hsmall⟩,
    (hloc.isCriticalOn_congr hWW).1 hcrit⟩, fun b hb ↦ ?_⟩
  have hbB := Scales.gaugeTree_pointsIn_subset_bondsMeeting h Λ hb
  change GField.glue B _ V' b.1 b.2 = 1
  rw [GField.glue_of_mem hbB]
  exact htree b hb

/-- **The domain of the background `V^r_Λ` reads the field on the bonds in `Z` only** (Core,
`def:box-background`(iii) with `sec:free-data`): the critical small extensions equal to `1` on `G_r`
of two fields which agree on these bonds correspond by keeping the values on the bonds of the
box. -/
theorem IsFreeLocal.hasBoxBackground_congr (hloc : P.IsFreeLocal 𝔱 n hn Z)
    {V V' : GField G (C.cellNum n)}
    (hV : EqOnBondsIn (n := C.cellNum n) ((C.cells n hn).pointsIn Z) V V') :
    P.HasBoxBackground 𝔱 n hn Z Λ s h V ↔ P.HasBoxBackground 𝔱 n hn Z Λ s h V' := by
  set B := C.bondsMeeting n hn Λ
  have back {V V' W' : GField G (C.cellNum n)}
      (hW' : (V', W') ∈ P.boxCriticalGraph 𝔱 n hn Z Λ s h) :
      GField.glue B (GField.restrict B (GField.glue B (GField.restrict B W') V)) V' = W' := by
    rw [GField.restrict_glue]
    exact GField.glue_restrict_of_mem_extensions hW'.1.1.1
  have one {V V' : GField G (C.cellNum n)}
      (hV : EqOnBondsIn (n := C.cellNum n) ((C.cells n hn).pointsIn Z) V V')
      (H : P.HasBoxBackground 𝔱 n hn Z Λ s h V) : P.HasBoxBackground 𝔱 n hn Z Λ s h V' := by
    obtain ⟨W, hW, huniq⟩ := H
    refine ⟨_, hloc.glue_mem_boxCriticalGraph hV hW, fun W' hW' ↦ ?_⟩
    rw [← huniq _ (hloc.glue_mem_boxCriticalGraph hV.symm hW'), back hW']
  exact ⟨one hV, one hV.symm⟩

/-- **The background `V^r_Λ` on the bonds with an end in `Λ` reads the field on the bonds in `Z`
only** (Core, `def:box-background`(iii) with `sec:free-data`), if these bonds lie in `Z`: it is
defined at both of two fields which agree on the bonds in `Z` or at neither
(`hasBoxBackground_congr`), and where it is not it is the field itself. -/
theorem IsFreeLocal.boxBackground_congr (hloc : P.IsFreeLocal 𝔱 n hn Z)
    (hΛ : C.bondsMeeting n hn Λ ⊆ C.bondsWithin n hn Z) {V V' : GField G (C.cellNum n)}
    (hV : EqOnBondsIn (n := C.cellNum n) ((C.cells n hn).pointsIn Z) V V')
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ C.bondsMeeting n hn Λ) :
    P.boxBackground 𝔱 n hn Z Λ s h V b.1 b.2 = P.boxBackground 𝔱 n hn Z Λ s h V' b.1 b.2 := by
  have hiff := hloc.hasBoxBackground_congr (Λ := Λ) (s := s) (h := h) hV
  by_cases H : P.HasBoxBackground 𝔱 n hn Z Λ s h V
  · rw [boxBackground_eq_of_mem (hiff.1 H)
      (hloc.glue_mem_boxCriticalGraph hV (boxBackground_spec H)),
      GField.glue_of_mem hb]
    rfl
  · rw [boxBackground_of_not_hasBoxBackground H,
      boxBackground_of_not_hasBoxBackground (hiff.not.1 H)]
    exact Scales.apply_eq_of_eqOnBondsIn hV (hΛ hb)

end CubeTestParams

/-! ### Bonds near a set -/

/-- **`L^i ≤ M R_i L^i`**: the side of the cells of `T^{(i)}` is at most that of the cubes of
`𝗋_i`.  Belongs next to `CubeSystem.one_le_M_mul_R_mul_pow` (`Core/Scales.lean`). -/
theorem CubeSystem.pow_le_M_mul_R_mul_pow (C : CubeSystem) (i : ℕ) :
    C.L ^ i ≤ C.M * C.R i * C.L ^ i := by
  have := C.L_pos
  exact Nat.le_mul_of_pos_left _ (by simp only [CubeSystem.M, CubeSystem.R]; positivity)

/-- **The bonds of `T^{(i)}` with an end in `A` lie within `B`** if `A ⊆ B` and `A` is at the
distance `≥ L^i`, the side of the cells of `T^{(i)}`, from the complement of `B`.  Its home is next
to `Scales.bondsMeeting` and `Scales.bondsWithin` (`Core/MinimalSequence.lean`). -/
theorem Scales.bondsMeeting_subset_bondsWithin {S : Scales} {i : ℕ} (hi : i ≤ S.k)
    {A B : Finset (Site S.size)} {D : ℕ} (hAB : A ⊆ B) (hD : DistGE D A Bᶜ)
    (hside : S.L ^ i ≤ D) : S.bondsMeeting i hi A ⊆ S.bondsWithin i hi B := by
  have hd (b : Fin 4 × Site (S.cellNum i)) :
      Blocks.dinf ((S.cells i hi).centre b.2) ((S.cells i hi).centre (b.2 + unit _ b.1)) ≤
        S.L ^ i :=
    (S.cells i hi).dinf_centre_add_unit_le b.2 b.1
  have hin {x y : Site S.size} (hx : x ∈ A) (hxy : Blocks.dinf x y ≤ S.L ^ i) : y ∈ B := by
    by_contra hy
    have h1 := hD x hx y (mem_compl.2 hy)
    have h2 : 0 < S.L ^ i := (S.cells i hi).side_pos
    omega
  intro b hb
  rw [Scales.mem_bondsWithin]
  rcases Scales.mem_bondsMeeting.1 hb with h | h
  · exact ⟨hAB h, hin h (hd b)⟩
  · exact ⟨hin h (by rw [Blocks.dinf_comm]; exact hd b), hAB h⟩

/-! ### The box of a small and old component -/

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X Y : Finset (C.pi n ℓ.ord_le).Idx}

/-- **The bonds of `T^{(i)}`, `i ≤ n`, with an end in `Λ_X` lie within `X`**: `Λ_X` is at the
distance `10 M R_n L^n ≥ L^i` from the complement of `X` (`distGE_treatedBox_compl`). -/
theorem bondsMeeting_treatedBox_subset_bondsWithin (hX : ℓ.IsSmallOld P X) {i : ℕ} (hi : i ≤ C.k)
    (hin : i ≤ n) :
    C.bondsMeeting i hi (ℓ.treatedBox P X) ⊆
      C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X) := by
  refine Scales.bondsMeeting_subset_bondsWithin hi hX.treatedBox_subset_unionSites
    hX.distGE_treatedBox_compl ?_
  calc C.L ^ i ≤ C.L ^ n := Nat.pow_le_pow_right C.L_pos hin
    _ ≤ C.M * C.R n * C.L ^ n := C.pow_le_M_mul_R_mul_pow n
    _ ≤ 10 * (C.M * C.R n * C.L ^ n) := Nat.le_mul_of_pos_left _ (by norm_num)

/-- **The bonds with an end in `Λ_X` are bonds in `X`**: the case `i = n` of
`bondsMeeting_treatedBox_subset_bondsWithin`. -/
theorem treatedBoxBonds_subset_bondsWithin (hX : ℓ.IsSmallOld P X) :
    C.bondsMeeting n ℓ.ord_le (ℓ.treatedBox P X) ⊆
      C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) :=
  hX.bondsMeeting_treatedBox_subset_bondsWithin ℓ.ord_le le_rfl

/-- **Distinct small and old components are disjoint.** -/
theorem disjoint_unionSites (hX : ℓ.IsSmallOld P X) (hY : ℓ.IsSmallOld P Y) (hXY : X ≠ Y) :
    Disjoint ((C.pi n ℓ.ord_le).unionSites X) ((C.pi n ℓ.ord_le).unionSites Y) := by
  have hd := Cubes.disjoint_of_mem_touchComponents hX.mem_largeComponents hY.mem_largeComponents hXY
  exact disjoint_left.2 fun x hx hx' ↦ disjoint_left.1 hd (CubeGrid.mem_unionSites.1 hx)
    (CubeGrid.mem_unionSites.1 hx')

/-- **The bonds with an end in the box of a second component `Y` are not bonds in `X`.** -/
theorem disjoint_treatedBoxBonds_bondsWithin (hX : ℓ.IsSmallOld P X) (hY : ℓ.IsSmallOld P Y)
    (hXY : X ≠ Y) :
    Disjoint (C.bondsMeeting n ℓ.ord_le (ℓ.treatedBox P Y))
      (C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)) := by
  refine disjoint_left.2 fun b hbY hbX ↦ ?_
  have hb := Scales.mem_bondsWithin.1 (hY.treatedBoxBonds_subset_bondsWithin hbY)
  exact disjoint_left.1 (hX.disjoint_unionSites hY hXY) (Scales.mem_bondsWithin.1 hbX).1 hb.1

/-- **The boxes of distinct small and old components have no bond in common.** -/
theorem disjoint_treatedBoxBonds (hX : ℓ.IsSmallOld P X) (hY : ℓ.IsSmallOld P Y) (hXY : X ≠ Y) :
    Disjoint (C.bondsMeeting n ℓ.ord_le (ℓ.treatedBox P X))
      (C.bondsMeeting n ℓ.ord_le (ℓ.treatedBox P Y)) :=
  (hX.disjoint_treatedBoxBonds_bondsWithin hY hXY).symm.mono_left
    hX.treatedBoxBonds_subset_bondsWithin

/-- **The minimiser with free data of a small and old component reads the field in the component
only** (`CubeTestParams.isFreeLocal`): the component is a union of cubes of `𝗋_n`, hence of cells
of `T^{(n)}`. -/
theorem isFreeLocal {G : GaugeGroup N} [CompactSpace G.carrier] (hX : ℓ.IsSmallOld P X)
    (Q : CubeTestParams C G) (𝔱 : TransportRule G C.toScales) :
    Q.IsFreeLocal 𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) :=
  Q.isFreeLocal 𝔱 n ℓ.ord_le _ (hX.isUnion_r.of_dvd (C.cells_side_dvd_r _))

end Label.IsSmallOld

/-! ### The weight and the measures of the box read the field in `X` only -/

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N} [CompactSpace G.carrier]
  {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {𝔫 : StageNumbers C G}
  {R : SignedPerm (Fin 4)} {s : ℝ}

section Weight

variable (hX : ℓ.IsSmallOld P.toOperationParams X)
include hX

/-- **The weight `w^r_X` reads the field on the bonds in `X` only** (Core, `def:box-weight`(i),
(ii)), since `U_{n,X}` does (`Label.IsSmallOld.isFreeLocal`). -/
theorem boxWeight_congr {W W' : GField G (C.cellNum n)}
    (h : EqOnBondsIn (n := C.cellNum n)
      ((C.cells n ℓ.ord_le).pointsIn ((C.pi n ℓ.ord_le).unionSites X)) W W') :
    ℓ.boxWeight P X 𝔫 R s W = ℓ.boxWeight P X 𝔫 R s W' := by
  classical
  have hloc := hX.isFreeLocal 𝔫.cubeTest 𝔫.𝔱
  have hΛ := hX.treatedBoxBonds_subset_bondsWithin
  have hbond : ∀ b ∈ ℓ.treatedBoxBonds P X, W b.1 b.2 = W' b.1 b.2 ∧
      ℓ.boxBackgroundAt P X 𝔫 R s W b.1 b.2 = ℓ.boxBackgroundAt P X 𝔫 R s W' b.1 b.2 :=
    fun b hb ↦ ⟨Scales.apply_eq_of_eqOnBondsIn h (hΛ hb), hloc.boxBackground_congr hΛ h hb⟩
  have hdev : ∀ b ∈ ℓ.treatedBoxBonds P X, bondDeviation W (ℓ.boxBackgroundAt P X 𝔫 R s W) b =
      bondDeviation W' (ℓ.boxBackgroundAt P X 𝔫 R s W') b := fun b hb ↦ by
    rw [bondDeviation, bondDeviation, (hbond b hb).1, (hbond b hb).2]
  have hdef : ℓ.IsBoxWeightDefined P X 𝔫 R s W ↔ ℓ.IsBoxWeightDefined P X 𝔫 R s W' := by
    rw [IsBoxWeightDefined, IsBoxWeightDefined, CubeTestParams.isBoxWeightDefined_iff,
      CubeTestParams.isBoxWeightDefined_iff, hloc.isFreeDefined_congr h,
      hloc.hasBoxBackground_congr h]
    exact and_congr_right' (and_congr_left' (forall₂_congr fun b hb ↦ by rw [hdev b hb]))
  have hcut : ℓ.boxWeightCutoff P X 𝔫 R s W = ℓ.boxWeightCutoff P X 𝔫 R s W' :=
    prod_congr rfl fun b hb ↦ by
      have h2 := (hbond b hb).2
      rw [boxBackgroundAt_def, boxBackgroundAt_def] at h2
      rw [bondLog, bondLog, (hbond b hb).1, h2]
  have hact : ℓ.boxWeightAction X 𝔫 W = ℓ.boxWeightAction X 𝔫 W' := by
    rw [boxWeightAction, boxWeightAction, hloc.freeMinimiser_congr h]
  by_cases hW : ℓ.IsBoxWeightDefined P X 𝔫 R s W
  · rw [boxWeight_of_isBoxWeightDefined hW, boxWeight_of_isBoxWeightDefined (hdef.1 hW), hcut,
      hact]
  · rw [boxWeight_of_not_isBoxWeightDefined hW,
      boxWeight_of_not_isBoxWeightDefined (hdef.not.1 hW)]

variable {V V' : GField G (C.cellNum n)}
  (hV : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X), V b.1 b.2 = V' b.1 b.2)
include hV

omit [CompactSpace G.carrier] hX in
/-- The fields glued from the values `v` on the bonds of the box and from two outer fields which
agree on the bonds of `X` with no end in `Λ_X` agree on the bonds in `X`. -/
theorem eqOnBondsIn_glue (v : ℓ.treatedBoxBonds P X → G.carrier) :
    EqOnBondsIn (n := C.cellNum n)
      ((C.cells n ℓ.ord_le).pointsIn ((C.pi n ℓ.ord_le).unionSites X))
      (GField.glue _ v V) (GField.glue _ v V') := fun b hb ↦ by
  by_cases hbB : (b.1, b.2) ∈ ℓ.treatedBoxBonds P X
  · rw [GField.glue_of_mem hbB, GField.glue_of_mem hbB]
  · rw [GField.glue_of_notMem hbB, GField.glue_of_notMem hbB]
    exact hV b (Scales.mem_outerBonds.2 ⟨Scales.mem_bondsWithin_iff_mem_bondsIn.2 hb, hbB⟩)

/-- **`w^r_X · boxHaar` reads the outer field on the bonds of `X` with no end in `Λ_X` only.** -/
theorem boxWeightedHaar_congr :
    ℓ.boxWeightedHaar P X 𝔫 R s V = ℓ.boxWeightedHaar P X 𝔫 R s V' := by
  simp only [boxWeightedHaar, boxWeight_congr hX (eqOnBondsIn_glue hV _)]

/-- **`𝒩^r_X` reads the outer field on the bonds of `X` with no end in `Λ_X` only.** -/
theorem boxNormaliser_congr :
    ℓ.boxNormaliser P X 𝔫 R s V = ℓ.boxNormaliser P X 𝔫 R s V' := by
  rw [boxNormaliser, boxWeightedHaar_congr hX hV, boxNormaliser]

/-- **`ν^r_X` reads the outer field on the bonds of `X` with no end in `Λ_X` only** (Core,
`def:box-weight`(ii)). -/
theorem boxMeasureAt_congr :
    ℓ.boxMeasureAt P X 𝔫 R s V = ℓ.boxMeasureAt P X 𝔫 R s V' := by
  rw [boxMeasureAt, boxWeightedHaar_congr hX hV, boxNormaliser_congr hX hV,
    boxMeasureAt]

omit hV in
/-- **The density `w^r_X/𝒩^r_X` reads the field on the bonds in `X` only** (Core, `lem:box-slice`),
as the weight `w^r_X` does. -/
theorem boxDensity_congr (h : EqOnBondsIn (n := C.cellNum n)
      ((C.cells n ℓ.ord_le).pointsIn ((C.pi n ℓ.ord_le).unionSites X)) V V') :
    ℓ.boxDensity P X 𝔫 R s V = ℓ.boxDensity P X 𝔫 R s V' := by
  have hb {b : Fin 4 × Site (C.cellNum n)}
      (hb : b ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)) :
      V b.1 b.2 = V' b.1 b.2 := Scales.apply_eq_of_eqOnBondsIn h hb
  rw [boxDensity, boxDensity, boxNormaliser_congr hX fun b h ↦ hb (Scales.mem_outerBonds.1 h).1,
    boxGauge_congr (hX.boxGaugeForest R) fun b h ↦ hb <| hX.treatedBoxBonds_subset_bondsWithin
      (C.gaugeTree_pointsIn_subset_bondsMeeting _ _ h),
    boxWeight_congr hX fun b hb ↦ (GaugeTransform.smul_apply_eq_iff _ V V' b.1 b.2).2 (h b hb)]

end Weight

section Gauge

variable (hX : ℓ.IsSmallOld P.toOperationParams X) {V V' : GField G (C.cellNum n)}
  (hV : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X), V b.1 b.2 = V' b.1 b.2)
include hX hV

/-- **`ν̄^r_X` reads the outer field on the bonds of `X` with no end in `Λ_X` only** (Core,
`def:box-weight`(ii), (iii)). -/
theorem boxMeasureGaugeAt_congr :
    ℓ.boxMeasureGaugeAt P X 𝔫 R s V = ℓ.boxMeasureGaugeAt P X 𝔫 R s V' := by
  rw [boxMeasureGaugeAt, boxMeasureAt_congr hX hV, boxMeasureGaugeAt]

end Gauge

/-! ### The kernels of the box -/

variable (ℓ P X 𝔫 R s) in
/-- **The kernels of the box at the orientation `r`**: `ν̄^r_X` (`true`, the kernel of `𝐑̄'^r_X`)
and `ν^r_X` (`false`, the kernel of `𝐑'^r_X`). -/
def boxKernelAt (b : Bool) : Kernel (GField G (C.cellNum n)) (ℓ.treatedBoxBonds P X → G.carrier) :=
  bif b then ℓ.boxMeasureGaugeAtKernel P X 𝔫 R s else ℓ.boxMeasureAtKernel P X 𝔫 R s

@[simp]
theorem boxKernelAt_true :
    ℓ.boxKernelAt P X 𝔫 R s true = ℓ.boxMeasureGaugeAtKernel P X 𝔫 R s :=
  rfl

@[simp]
theorem boxKernelAt_false : ℓ.boxKernelAt P X 𝔫 R s false = ℓ.boxMeasureAtKernel P X 𝔫 R s :=
  rfl

instance (b : Bool) : IsFiniteKernel (ℓ.boxKernelAt P X 𝔫 R s b) := by
  cases b
  · exact inferInstanceAs (IsFiniteKernel (ℓ.boxMeasureAtKernel P X 𝔫 R s))
  · exact inferInstanceAs (IsFiniteKernel (ℓ.boxMeasureGaugeAtKernel P X 𝔫 R s))

/-- **The kernels of the box read the outer field on the bonds of `X` with no end in `Λ_X`
only.** -/
theorem boxKernelAt_congr (hX : ℓ.IsSmallOld P.toOperationParams X) {V V' : GField G (C.cellNum n)}
    (hV : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), V b.1 b.2 = V' b.1 b.2) (b : Bool) :
    ℓ.boxKernelAt P X 𝔫 R s b V = ℓ.boxKernelAt P X 𝔫 R s b V' := by
  cases b
  · exact Kernel.ofFun_apply_congr (boxMeasureAt_congr hX hV)
  · exact Kernel.ofFun_apply_congr (boxMeasureGaugeAt_congr hX hV)

/-- **The kernels of the box at the orientation `r` do not read the field on bonds outside `X`**:
a field glued on a set of bonds disjoint from the bonds in `X` has the same `ν^r_X` and `ν̄^r_X`,
as the commutation of the operations of different components asks
(`GField.resampleKernel_comp_comm`). -/
theorem boxKernelAt_glue_of_disjoint (hX : ℓ.IsSmallOld P.toOperationParams X)
    {B : Finset (Fin 4 × Site (C.cellNum n))}
    (hB : Disjoint B (C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))) (b : Bool)
    (v : B → G.carrier) (V : GField G (C.cellNum n)) :
    ℓ.boxKernelAt P X 𝔫 R s b (GField.glue B v V) = ℓ.boxKernelAt P X 𝔫 R s b V :=
  boxKernelAt_congr hX (fun _ hc ↦
    GField.glue_of_notMem (Finset.disjoint_right.1 hB (Scales.mem_outerBonds.1 hc).1)) b

/-! ### The operations of different components commute -/

variable (ℓ P X 𝔫 R s) in
/-- `𝐑'^r_X` is the resampling with the kernel `ν^r_X`. -/
theorem rPrimeAt_eq_resample (τ : Measure (GField G (C.cellNum n))) :
    ℓ.rPrimeAt P X 𝔫 R s τ = GField.resample _ (ℓ.boxKernelAt P X 𝔫 R s false) τ := by
  rw [boxKernelAt_false, boxMeasureAtKernel, GField.resample_ofFun, rPrimeAt]

variable (ℓ P X 𝔫 R s) in
/-- `𝐑̄'^r_X` is the resampling with the kernel `ν̄^r_X`. -/
theorem rPrimeGaugeAt_eq_resample (τ : Measure (GField G (C.cellNum n))) :
    ℓ.rPrimeGaugeAt P X 𝔫 R s τ = GField.resample _ (ℓ.boxKernelAt P X 𝔫 R s true) τ := by
  rw [boxKernelAt_true, boxMeasureGaugeAtKernel, GField.resample_ofFun, rPrimeGaugeAt]

section Comm

variable {Y : Finset (C.pi n ℓ.ord_le).Idx} {R' : SignedPerm (Fin 4)}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hY : ℓ.IsSmallOld P.toOperationParams Y) (hXY : X ≠ Y)
  (τ : Measure (GField G (C.cellNum n)))
include hX hY hXY

/-- **The resamplings of the boxes of two distinct small and old components commute** (Core, the
remark after `def:r-operation`), each at its own orientation and with the kernel `ν̄` or `ν` at each
box: the boxes have no bond in common, and the kernel of each box does not read the field on the
other (`boxKernelAt_glue_of_disjoint`). -/
theorem resample_boxKernelAt_comm (b b' : Bool) :
    GField.resample _ (ℓ.boxKernelAt P X 𝔫 R s b)
        (GField.resample _ (ℓ.boxKernelAt P Y 𝔫 R' s b') τ) =
      GField.resample _ (ℓ.boxKernelAt P Y 𝔫 R' s b')
        (GField.resample _ (ℓ.boxKernelAt P X 𝔫 R s b) τ) :=
  GField.resample_comm _ _ (hX.disjoint_treatedBoxBonds hY hXY)
    (boxKernelAt_glue_of_disjoint hX (hX.disjoint_treatedBoxBonds_bondsWithin hY hXY) b)
    (boxKernelAt_glue_of_disjoint hY (hY.disjoint_treatedBoxBonds_bondsWithin hX hXY.symm) b')
    τ

/-- **`𝐑'^r_X` and `𝐑'^{r'}_Y` commute** for distinct small and old components `X`, `Y` (Core, the
remark after `def:r-operation`). -/
theorem rPrimeAt_comm :
    ℓ.rPrimeAt P X 𝔫 R s (ℓ.rPrimeAt P Y 𝔫 R' s τ) =
      ℓ.rPrimeAt P Y 𝔫 R' s (ℓ.rPrimeAt P X 𝔫 R s τ) := by
  simpa only [rPrimeAt_eq_resample] using resample_boxKernelAt_comm hX hY hXY τ false false

/-- **`𝐑̄'^r_X` and `𝐑̄'^{r'}_Y` commute** for distinct small and old components `X`, `Y`. -/
theorem rPrimeGaugeAt_comm :
    ℓ.rPrimeGaugeAt P X 𝔫 R s (ℓ.rPrimeGaugeAt P Y 𝔫 R' s τ) =
      ℓ.rPrimeGaugeAt P Y 𝔫 R' s (ℓ.rPrimeGaugeAt P X 𝔫 R s τ) := by
  simpa only [rPrimeGaugeAt_eq_resample] using resample_boxKernelAt_comm hX hY hXY τ true true

/-- **`𝐑̄'^r_X` and `𝐑'^{r'}_Y` commute** for distinct small and old components `X`, `Y`. -/
theorem rPrimeGaugeAt_rPrimeAt_comm :
    ℓ.rPrimeGaugeAt P X 𝔫 R s (ℓ.rPrimeAt P Y 𝔫 R' s τ) =
      ℓ.rPrimeAt P Y 𝔫 R' s (ℓ.rPrimeGaugeAt P X 𝔫 R s τ) := by
  simpa only [rPrimeAt_eq_resample, rPrimeGaugeAt_eq_resample] using
    resample_boxKernelAt_comm hX hY hXY τ true false

end Comm

end Label

end WilsonLoop

end CoreLean
