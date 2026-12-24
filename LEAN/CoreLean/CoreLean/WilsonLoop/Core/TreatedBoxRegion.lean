module

public import CoreLean.WilsonLoop.Core.BoxWeight
public import CoreLean.WilsonLoop.Core.MinimiserSetting
public import CoreLean.WilsonLoop.Core.SequenceSupport

@[expose] public section

/-!
# The box of a small and old component is a region of `prop:free-data`

The operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:r-operation`)
integrates the field of a small and old component `X` in its box `Λ_X = W_{n₀}^{∼4}`
(`def:reduced-regions`) about the background `V^r_Λ` of `def:box-background`, the element of the
critical orbit of `prop:free-data` for `Z = X`, `Λ = Λ_X` which equals `1` on the tree `G_r`.
This file proves that `(X, Λ_X)` is a pair of regions of `prop:free-data`
(`CubeSystem.IsFreeDataRegion`), so that the results stated for such regions apply to the box:
`V^r_Λ` is defined wherever the critical orbit exists (the remark after `def:box-background`), and
the measures `ν_X`, `ν̄_X` of `def:box-weight` are measurable in the outer field at the Core's
smallness `s = c₉ M^{-10}`.

## Main statements

* `Label.IsSmallOld.treatedBox_nonempty`: `Λ_X ≠ ∅`, by a downward induction on `Z_j ∩ X` along
  `Z_{j+1} ∩ X = W_j^{∼10}` (`def:treated-components`(iii)).
* `Label.IsSmallOld.isFreeDataRegion`: `(X, Λ_X)` is a pair of regions of `prop:free-data`, for `X`
  which does not wrap around the torus (`Cubes.InShortBox`).
* `CubeSystem.IsFreeDataRegion.exists_pointsIn_eq_box`: the points of `T^{(n)}` in the box `Λ` of
  such a pair form a box shorter than the torus `T^{(n)}`.
* `CubeTestParams.HasFreeCriticalOrbit.hasBoxBackground_of_isFreeDataRegion`,
  `CubeTestParams.BoxBackgroundProperty.hasBoxBackground_of_isFreeDataRegion`: hence `V^r_Λ` is
  defined where the critical orbit exists, for every isometry `r` (the remark after
  `def:box-background`).
* `HistoryTests.MinimiserSetting.isFreeMinimiserContinuous`: in the setting of `thm:minimiser`,
  `U_{n,Z}` is continuous up to gauge on every union `Z` of cubes of `π_n`.
* `Label.IsSmallOld.isBoxMeanMeasurable`: the hypotheses `Label.IsBoxMeanMeasurable` of the
  measurability of `ν_X` hold at the box of a small and old component, in the setting of
  `thm:minimiser`, for `0 ≤ s ≤ c₉ M^{-10}` with `c₉` a number at which the critical small fields
  form a closed set (`MinimiserConstants.IsCriticalClosedConstants`).

## Implementation notes

* The geometric lemmas on boxes of cubes (`Cubes.IsBox.exists_eq_box_of_forall_ne`,
  `CubeGrid.exists_refine_box_eq`, …) belong with `Core/CubeLayers.lean`; they are here because
  that file is imported by most of the tree.
* `Label.IsSmallOld.isBoxMeanMeasurable` rests on the sorried continuity of the minimiser,
  `CubeTestParams.isFreeMinimiserContinuous`.  The closedness of the critical small fields is its
  hypothesis `MinimiserConstants.IsCriticalClosedConstants`, which the owed
  `exists_isFreeDataConstants_isCriticalClosedConstants` supplies together with the numbers of
  `prop:free-data`.  It also takes that `XZ` does not wrap around the torus (`Cubes.InShortBox`,
  ledger #481).

## References

* Core, `def:treated-components`, `def:reduced-regions`, `prop:free-data`, `def:box-background`
  and the remark after it, `def:box-weight`, `lem:r-normalisation`.
-/

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-! ### Boxes of cubes -/

namespace Cubes

variable {m : ℕ} [NeZero m]

/-- **A set in a short box misses a hyperplane in each direction.** -/
theorem InShortBox.exists_forall_ne {X : Finset (Fin 4 → ZMod m)} (h : InShortBox X) (μ : Fin 4) :
    ∃ w : ZMod m, ∀ x ∈ X, x μ ≠ w := by
  obtain ⟨c, l, hl, hX⟩ := h
  have hcard : (arc (c μ) (l μ)).card < (univ : Finset (ZMod m)).card := by
    rw [card_arc, card_univ, ZMod.card]
    exact (min_le_left _ _).trans_lt (hl μ)
  obtain ⟨w, -, hw⟩ := exists_mem_notMem_of_card_lt_card hcard
  exact ⟨w, fun x hx hxw ↦ hw (hxw ▸ mem_box.1 (hX hx) μ)⟩

/-- **A box which misses a hyperplane in each direction has sides shorter than the torus**: it is
`box c l` with `l μ < m` for all `μ`. -/
theorem IsBox.exists_eq_box_of_forall_ne {X : Finset (Fin 4 → ZMod m)} (hX : IsBox X)
    (h : ∀ μ, ∃ w : ZMod m, ∀ x ∈ X, x μ ≠ w) :
    ∃ c l, (∀ μ, l μ < m) ∧ X = box c l := by
  obtain ⟨c, l, rfl⟩ := hX
  rcases (box c l).eq_empty_or_nonempty with he | ⟨y, hy⟩
  · refine ⟨c, 0, fun _ ↦ Nat.pos_of_ne_zero (NeZero.ne m), he.trans ?_⟩
    ext x
    simp [arc_zero]
  refine ⟨c, fun μ ↦ min (l μ) m, fun μ ↦ ?_, by simp only [box, arc_min]⟩
  obtain ⟨w, hw⟩ := h μ
  have hsub : arc (c μ) (l μ) ⊆ univ.erase w := fun v hv ↦ by
    refine mem_erase.2 ⟨fun hvw ↦ hw (Function.update y μ v) (mem_box.2 fun ν ↦ ?_) ?_, mem_univ _⟩
    · rcases eq_or_ne ν μ with rfl | hν
      · simpa using hv
      · simpa [Function.update_of_ne hν] using mem_box.1 hy ν
    · simpa using hvw
  have := card_le_card hsub
  rw [card_arc, card_erase_of_mem (mem_univ _), card_univ, ZMod.card] at this
  have := Nat.pos_of_ne_zero (NeZero.ne m)
  change min (l μ) m < m
  omega

end Cubes

namespace CubeGrid

variable {n : ℕ} [NeZero n] {g : CubeGrid n}

/-- **A union of cubes is nonempty iff it has a cube.** -/
@[simp]
theorem unionSites_nonempty {Y : Finset g.Idx} : (g.unionSites Y).Nonempty ↔ Y.Nonempty :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨_, mem_unionSites.1 hx⟩, fun ⟨c, hc⟩ ↦
    ⟨g.centre c, mem_unionSites.2 (by rwa [cubeOf_centre])⟩⟩

/-- **A union of cubes has a site with each coordinate of each of its cubes**: if the cube `y` of
`Y` has the coordinate `y μ = blockIdx v`, then a site of `y` has the coordinate `v`. -/
theorem exists_mem_unionSites_apply_eq {Y : Finset g.Idx} {y : g.Idx} (hy : y ∈ Y) {μ : Fin 4}
    {v : ZMod n} (hv : blockIdx g.side g.num v = y μ) : ∃ x ∈ g.unionSites Y, x μ = v := by
  refine ⟨Function.update (g.centre y) μ v, mem_unionSites.2 ?_, by simp⟩
  convert hy using 1
  funext ν
  rcases eq_or_ne ν μ with rfl | hν
  · simpa [cubeOf] using hv
  · change blockIdx _ _ _ = _
    rw [Function.update_of_ne hν]
    exact congrFun (g.cubeOf_centre y) ν

/-- **The cubes of a finer grid in a box of cubes form a box**, whose sides are longer by the
ratio of the sides of the cubes. -/
theorem exists_refine_box_eq {G : CubeGrid n} (h : g.side ∣ G.side) (b : G.Idx) (t : Fin 4 → ℕ) :
    ∃ a, refine g G (Cubes.box b t) = Cubes.box a fun μ ↦ G.side / g.side * t μ := by
  choose a hal using fun μ ↦
    exists_arc_blockIdx_mem_arc_iff (div_side_mul_num h) (odd_div_side h) (b μ) (t μ)
  refine ⟨a, ?_⟩
  ext c
  simp only [mem_refine, Cubes.mem_box, parent]
  exact forall_congr' fun μ ↦ hal μ (c μ)

end CubeGrid

/-! ### The box of a region of `prop:free-data` -/

namespace CubeSystem.IsFreeDataRegion

variable {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k} {Z Λ : Finset (Site C.size)}

/-- **The points of `T^{(n)}` in the box of a region of `prop:free-data` form a box shorter than
the torus `T^{(n)}`**: `Λ` is a box of cubes of `π_n`, whose points of `T^{(n)}` form a box, and it
lies in `Z`, which does not wrap around the torus.  This is the form in which the tree `G_r` of the
box is built (`gaugeTreeForest`). -/
theorem exists_pointsIn_eq_box (h : C.IsFreeDataRegion n hn Z Λ) :
    ∃ (x₀ : Site (C.cellNum n)) (ℓv : Fin 4 → ℕ), (∀ μ, ℓv μ < C.cellNum n) ∧
      (C.cells n hn).pointsIn Λ = Cubes.box x₀ ℓv := by
  set π := C.pi n hn
  have hU : π.unionSites (π.inner Λ) = Λ := h.isUnion_box.unionSites_inner
  have hY : Cubes.IsBox (π.inner Λ) :=
    CubeGrid.isBox_of_isBox_unionSites (by rw [hU]; exact h.isBox_box)
  obtain ⟨b, t, ht, hb⟩ := hY.exists_eq_box_of_forall_ne fun μ ↦ by
    obtain ⟨v, hv⟩ := (h.inShortBox.mono h.subset).exists_forall_ne μ
    refine ⟨blockIdx π.side π.num v, fun y hy hyv ↦ ?_⟩
    obtain ⟨x, hx, hxv⟩ := CubeGrid.exists_mem_unionSites_apply_eq hy hyv.symm
    exact hv x (hU ▸ hx) hxv
  have hd := C.cells_side_dvd_pi hn
  obtain ⟨a, ha⟩ := CubeGrid.exists_refine_box_eq hd b t
  refine ⟨a, fun μ ↦ π.side / (C.cells n hn).side * t μ, fun μ ↦ ?_, ?_⟩
  · have hpos : 0 < π.side / (C.cells n hn).side :=
      Nat.div_pos (Nat.le_of_dvd π.side_pos hd) (C.cells n hn).side_pos
    calc π.side / (C.cells n hn).side * t μ < π.side / (C.cells n hn).side * π.num :=
          Nat.mul_lt_mul_of_pos_left (ht μ) hpos
      _ = C.cellNum n := CubeGrid.div_side_mul_num hd
  · rw [← hU, CubeGrid.pointsIn_unionSites hd, hb, ha]
    rfl

end CubeSystem.IsFreeDataRegion

namespace CubeTestParams

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}
  {P : CubeTestParams C G} {𝔱 : TransportRule G C.toScales} {n : ℕ} {hn : n ≤ C.k}
  {Z Λ : Finset (Site C.size)} {s : ℝ} {V : GField G (C.cellNum n)}

/-- **Where the critical orbit exists, `V^r_Λ` is defined** (Core, the remark after
`def:box-background`), for the box `Λ` of a region of `prop:free-data` and every isometry `r`:
the orbit has exactly one element equal to `1` on `G_r`. -/
theorem HasFreeCriticalOrbit.hasBoxBackground_of_isFreeDataRegion
    (ho : P.HasFreeCriticalOrbit 𝔱 n hn Z Λ s V) (hR : C.IsFreeDataRegion n hn Z Λ)
    (h : LatticeSymm (C.cellNum n)) : P.HasBoxBackground 𝔱 n hn Z Λ s h V := by
  obtain ⟨x₀, ℓv, hℓ, hbox⟩ := hR.exists_pointsIn_eq_box
  exact ho.hasBoxBackground_of_eq_box hℓ hbox

/-- **Under the conclusion of `prop:box-general`(i), `V^r_Λ` is defined** for every isometry `r`,
for the box `Λ` of a region of `prop:free-data` (the remark after `def:box-background`). -/
theorem BoxBackgroundProperty.hasBoxBackground_of_isFreeDataRegion {εp εb α : ℝ}
    (H : P.BoxBackgroundProperty 𝔱 n hn Z Λ s V εp εb α) (hR : C.IsFreeDataRegion n hn Z Λ)
    (h : LatticeSymm (C.cellNum n)) : P.HasBoxBackground 𝔱 n hn Z Λ s h V :=
  H.orbit.hasBoxBackground_of_isFreeDataRegion hR h

end CubeTestParams

/-! ### The box of a small and old component -/

namespace Label.IsSmallOld

open Cubes CubeGrid

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
include hX

/-- The order of a label with a small and old component is at least `1`. -/
theorem one_le : 1 ≤ n := by
  have := hX.oldOrder_lt
  omega

/-- **`Z_j ∩ X` is nonempty for `h ≤ j ≤ n`**: `X ≠ ∅`, and `Z_{j+1} ∩ X = W_j^{∼10}`
(`def:treated-components`(iii)) is empty if `Z_j ∩ X` is, `W_j` being the cubes which meet
`Z_j ∩ X`. -/
theorem inter_Z_nonempty {j : ℕ} (hj : P.oldOrder n ≤ j) (hjn : j ≤ n) :
    (ℓ.Z j ∩ (C.pi n ℓ.ord_le).unionSites X).Nonempty := by
  obtain ⟨d, hd⟩ : ∃ d, n - j = d := ⟨_, rfl⟩
  induction d generalizing j with
  | zero =>
    obtain rfl : j = n := by omega
    rw [inter_eq_right.2 hX.unionSites_subset_Z, unionSites_nonempty]
    exact (isConn_of_mem_largeComponents hX.mem_largeComponents).nonempty
  | succ d ih =>
    have hj1 : j < n := by omega
    have hne := ih (j := j + 1) (by omega) hj1 (by omega)
    rw [hX.Z_inter j hj hj1, oldNbhd_of_lt hj1, unionSites_nonempty] at hne
    obtain ⟨c, hc⟩ := hne
    obtain ⟨c', hc', -⟩ := mem_enlargeIter.1 hc
    rw [← unionSites_largeCubes_inter_refine hjn, unionSites_nonempty, ← meet_nonempty_iff]
    exact ⟨c', hc'⟩

/-- **The box `Λ_X` is nonempty**: it contains `Z_{n₀} ∩ X`, which is nonempty
(`inter_Z_nonempty`). -/
theorem treatedBox_nonempty : (ℓ.treatedBox P X).Nonempty := by
  have h1 := hX.isActive.oldOrder_lt_baseOrder
  have h2 := hX.isActive.baseOrder_add_one_lt
  exact (hX.inter_Z_nonempty h1.le (by omega)).mono (inter_Z_subset_oldNbhd (by omega) 4)

/-- **`(X, Λ_X)` is a pair of regions of `prop:free-data`** (Core, `def:box-background`, which
applies `prop:free-data` with `Z = X` and `Λ = Λ_X`), for `X` which does not wrap around the torus
(the convention of ledger #481): `X` is a product of intervals in a cube of side `100 M R_n a_n`
which is a union of cubes of `𝗋_n` (`def:treated-components`(i), (ii) at `j = n`), and `Λ_X` is a
nonempty product of intervals which is a union of cubes of `π_n` in a cube of side `100 M a_n`, at
the distance `10 M R_n a_n ≥ M a_n` from the complement of `X` (`lem:reduced-regions`). -/
theorem isFreeDataRegion (hS : Cubes.InShortBox ((C.pi n ℓ.ord_le).unionSites X)) :
    C.IsFreeDataRegion n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P X) where
  isBox := by
    simpa [inter_eq_right.2 hX.unionSites_subset_Z] using
      hX.isBox_inter n hX.oldOrder_lt.le le_rfl
  isUnion := hX.isUnion_r
  inCube := hX.inCube
  inShortBox := hS
  isBox_box := hX.isBox_treatedBox
  nonempty := hX.treatedBox_nonempty
  isUnion_box := hX.isUnion_treatedBox
  subset_box := by
    obtain ⟨_, c, hc⟩ := hX.inCube_treatedBox
    obtain ⟨a, ha⟩ := exists_unionSites_box_eq c fun _ ↦ 100
    refine ⟨a, hc.trans_eq (ha.trans ?_)⟩
    rw [CubeSystem.r_side, hX.M_mul_R_mul_pow_baseOrder_succ_eq, mul_comm]
  subset := hX.treatedBox_subset_unionSites
  distGE := hX.distGE_treatedBox_compl.mono
    (by
      have : 1 ≤ C.R n := Nat.one_le_pow _ _ C.L_pos
      nlinarith [Nat.zero_le (C.M * C.L ^ n)]) Subset.rfl Subset.rfl

end Label.IsSmallOld

/-! ### The continuity of `U_{n,Z}` in the setting of `thm:minimiser` -/

section Setting

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-- **`U_{n,Z}` is continuous up to gauge where it is defined** (`isFreeMinimiserContinuous`)
under the hypotheses `DomainSeq.MinimiserHyp` of `thm:minimiser` on the minimal sequence of `Z`
and the support `Z`, for a connected group. -/
theorem CubeTestParams.isFreeMinimiserContinuous_of_minimiserHyp [ConnectedSpace G.carrier]
    {C : CubeSystem}
    {P : CubeTestParams C G} (𝔱 : TransportRule G C.toScales) {n : ℕ} {hn : n ≤ C.k}
    {Z : Finset (Site C.size)} {B₃ : ℝ}
    (H : (P.freeSeq n hn Z).MinimiserHyp P.hr Z P.hG P.a₀v P.a₁v B₃) :
    P.IsFreeMinimiserContinuous 𝔱 n hn Z :=
  P.isFreeMinimiserContinuous 𝔱 n hn Z H.two_mul_L_le
    H.containsLayerBlocks H.containsΩOneBonds H.minimalOrbit H.a₁v_nonneg fun V ↦
      constraintSet_subset_avgDomainOn H.two_mul_L_le H.containsLayerBlocks H.a₀v_nonneg
        H.a₀v_le V

/-- **The hypotheses of `thm:minimiser` hold on the minimal sequence of a union of cubes of
`π_n`**, with the support `Z` (the remark after `def:minimal-sequence`), at numbers `K` at which
`thm:minimiser` holds, for a block size `M_c` with `R₂ M₁ ≤ M_c ≤ M₂`: the sequence fits `K`,
and `Z` is a union of cubes of `π^{M₁}_0` and of `π^{M_c}_1`, since `M ≥ L² M_c`. -/
theorem MinimiserConstants.IsMinimalOrbit.minimiserHyp_freeSeq {r : ℝ} {L : ℕ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
    (h : K.IsMinimalOrbit hr hG) {C : CubeSystem} (hL : C.L = L) {eMc : ℕ} (heMc : eMc ≤ C.mT)
    (hMc : K.R₂ * K.M₁ ≤ C.L ^ eMc) (hM₂ : eMc ≤ C.eM₂) {n : ℕ} (hn : n ≤ C.k)
    {Z : Finset (Site C.size)} (hZ : (C.pi n hn).IsUnion Z) :
    ((K.cubeTestParams hr hG C eMc heMc).freeSeq n hn Z).MinimiserHyp hr Z hG K.a₀v K.a₁v
      K.B₃ := by
  have hK : K.Fits ((K.cubeTestParams hr hG C eMc heMc).freeSeq n hn Z) :=
    fits_of_le hL heMc hMc (by norm_num) le_rfl _
  subst hL
  have he : K.eM₁ ≤ eMc := K.eM₁_le_of_mul_le hMc
  have := C.eM₂_add_two_le
  have := C.eM_le_mT
  have hgn : C.eM + n ≤ C.mT + C.k := by omega
  have hP : (K.cubeTestParams hr hG C eMc heMc).eMc = eMc := rfl
  exact h.minimiserHyp hK (heM₁ := by omega)
    (minimalSeqSupport (hZ.of_dvd (Scales.grid_side_dvd _ hgn (by omega))) (hg := by omega)
      (fun _ ↦ hZ.of_dvd (Scales.grid_side_dvd _ hgn (by omega))) (pow_pos C.L_pos _) hMc)

/-- **`U_{n,Z}` is continuous up to gauge where it is defined, in the setting of `thm:minimiser`**
(`CubeTestParams.isFreeMinimiserContinuous`), for every union `Z` of cubes of `π_n`. -/
theorem HistoryTests.MinimiserSetting.isFreeMinimiserContinuous [ConnectedSpace G.carrier]
    {C : CubeSystem}
    {H : HistoryTests C G} {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} (hS : H.MinimiserSetting K hr hG eMc)
    (𝔱 : TransportRule G C.toScales) {n : ℕ} (hn : n ≤ C.k) {Z : Finset (Site C.size)}
    (hZ : (C.pi n hn).IsUnion Z) : H.cubeTest.IsFreeMinimiserContinuous 𝔱 n hn Z := by
  rw [hS.cubeTest_eq]
  exact CubeTestParams.isFreeMinimiserContinuous_of_minimiserHyp 𝔱
    (hS.isMinimalOrbit.minimiserHyp_freeSeq hS.L_eq hS.eMc_le_mT hS.R₂_mul_M₁_le
      hS.eMc_le_eM₂ hn hZ)

end Setting

/-! ### The measurability of `ν_X` at the Core's numbers -/

/-- The numbers of the plaquette tests of the stages of a density are those of the density. -/
@[simp]
theorem DensityConstants.stageNumbers_cubeTest {N : ℕ} [NeZero N] {C : CubeSystem}
    {G : GaugeGroup N} [CompactSpace G.carrier] (c : DensityConstants C G) (g : ℕ → ℝ) :
    (c.stageNumbers g).cubeTest = c.cubeTest :=
  rfl

namespace Label.IsSmallOld

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {C : CubeSystem} {n : ℕ}
  {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {𝔫 : StageNumbers C G}

/-- **The measures `ν_X`, `ν̄_X` of the box are measurable in the outer field at the Core's
smallness** (Core, `def:box-weight`, implicit; ledger #669): in the setting of `thm:minimiser`
for the numbers `𝔫` of the stages (`HistoryTests.MinimiserSetting`), for a small and old component
`X` which does not wrap around the torus and `0 ≤ s ≤ c₉ M^{-10}`, with `c₉` a number at which the
critical small fields form a closed set (`MinimiserConstants.IsCriticalClosedConstants`, owed
with the numbers of `prop:free-data` by `exists_isFreeDataConstants_isCriticalClosedConstants`),
the hypotheses `IsBoxMeanMeasurable` hold: `U_{n,X}` is continuous where it is defined
(`HistoryTests.MinimiserSetting.isFreeMinimiserContinuous`, from the owed
`CubeTestParams.isFreeMinimiserContinuous`), and `V^r_Λ` is Borel for every `r`
(`CubeTestParams.measurable_boxBackground_of_isClosed`), `(X, Λ_X)` being a region of
`prop:free-data` (`isFreeDataRegion`). -/
theorem isBoxMeanMeasurable [ConnectedSpace G.carrier] (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hS : Cubes.InShortBox ((C.pi n ℓ.ord_le).unionSites X)) {r : ℝ} {L : ℕ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
    (h𝔫 : 𝔫.toHistoryTests.MinimiserSetting K hr hG eMc) {c₉ : ℝ}
    (hc : K.IsCriticalClosedConstants hr hG eMc c₉) {s : ℝ} (hs₀ : 0 ≤ s)
    (hs : s ≤ c₉ * (C.M : ℝ)⁻¹ ^ 10) : ℓ.IsBoxMeanMeasurable P X 𝔫 s := by
  refine IsBoxMeanMeasurable.of_isClosed
    (h𝔫.isFreeMinimiserContinuous 𝔫.𝔱 ℓ.ord_le (hX.isUnion_r.of_dvd (C.pi_side_dvd_r _))) ?_
  have := hc.isClosed C h𝔫.L_eq h𝔫.eMc_le_mT h𝔫.eMc_le_eM₂ 𝔫.𝔱 n ℓ.ord_le hX.one_le _ _
    (hX.isFreeDataRegion hS) s hs₀ hs
  rwa [← h𝔫.cubeTest_eq] at this

end Label.IsSmallOld

end WilsonLoop

end CoreLean
