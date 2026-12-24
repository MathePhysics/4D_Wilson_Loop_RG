module

public import CoreLean.WilsonLoop.Core.BoundaryField
public import CoreLean.WilsonLoop.Core.Density
public import CoreLean.WilsonLoop.Core.StepWeights
public import CoreLean.WilsonLoop.Core.SuccessiveSequences

@[expose] public section

/-!
# The data of the operation, the bonds of the stages and the successive data

The stages of the operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`sec:preparatory`) bring the field of the label in a small and old component `X` from the
sequence of the label to the reduced sequence `{Ω''_j}` one scale at a time: the stage
`m = j - h` writes the field of the scale `j` in `D_j` in the coordinates of a step, its averages on
the bonds of `T^{(j+1)}` becoming data of the layer `j + 1` of the next sequence.  This file
defines the analytic data of the operation, the sets of bonds and points of a stage, and the data
`V^{(m)}` of the successive sequences.

## The definitions of the Core

* The data of the operation (the beginning of `sec:treated-regions`; `eq:a-star`): the depth `N`,
  the thresholds `δ'_j > 0`, `β ∈ (0, 1/4]`, `M₀ > 0`, the width `c ≥ 3`, and the constant
  `0 < a_⋆ ≤ a_∘` of the regularity of the data in the treated components; `κ_c = κ_s/(N + 1)`
  (`def:cascade`).
* `def:preparatory-tests`, the introduction: `𝖻(D_j)` is the set of the positive bonds of
  `T^{(j)}` with an end in `D_j` and no end in `Ω_{j+1}`, `𝖼(D_j)` the same for `T^{(j+1)}`, and
  `D*_j` is `𝖻(D_j)` without the central bonds `b_0(c)` of the bonds `c ∈ 𝖼(D_j)`.
* `def:preparatory-tests`(ii): `𝖯_j` is the set of the points of `T^{(j+1)}` in `D_j ∩ W_j^{∼5}`;
  `𝖯'_j` (`lem:stage-invariance`) the set of the points of their blocks `B¹(y)` but the centres.
* `def:successive-sequences`(ii): `V^{(0)}` is the data of the label, and `V^{(m+1)}` equals
  `V^{(m)}` on the bonds which belong to both determining sets and the average `M(V^{(m)}_j)` on
  the bonds of the layer `j + 1` of `𝐁^{(m+1)}` which do not belong to `𝐁^{(m)}`, `j = h + m`.

## Main definitions

* `CoreLean.WilsonLoop.ROperationParams`: the data of the operation, extending `OperationParams`;
  `ROperationParams.cascadeSoftness`: `κ_c`.
* `CoreLean.WilsonLoop.StageNumbers`: the numbers of the construction which the stages read, the
  numbers of the tests of the histories with the conditions `M ≥ L² M_c`, `M₁ ≤ M_c` on the block
  sizes and the couplings; `StageNumbers.toBoundaryParams`: the numbers of the boundary fields
  which they carry; `DensityConstants.stageNumbers`: those of a density.
* `CoreLean.WilsonLoop.Label.stageFineBonds`, `.stageCoarseBonds`, `.stageStarBonds`,
  `.stageGaugePoints`, `.stageGaugeSites`: `𝖻(D_j)`, `𝖼(D_j)`, `D*_j`, `𝖯_j`, `𝖯'_j`.
* `CoreLean.WilsonLoop.Label.stageNext`, `CoreLean.WilsonLoop.Label.stageData`: the passage from
  `V^{(m)}` to `V^{(m+1)}`, and `V^{(m)}`.

## Main results

* `CoreLean.WilsonLoop.Label.IsSmallOld.stageFineBonds_eq`,
  `CoreLean.WilsonLoop.Label.IsSmallOld.stageCoarseBonds_eq`: `𝖻(D_j)` consists of the bonds of the
  layer `j` of `𝐁^{(m)}` which are not in the layer `j` of `𝐁^{(m+1)}`, and `𝖼(D_j)` of the bonds of
  the layer `j + 1` of `𝐁^{(m+1)}` which are not in `𝐁^{(m)}` (`def:preparatory-tests`, the
  introduction).
* `CoreLean.WilsonLoop.Label.card_stageGaugeSites`: `#𝖯'_j = (L⁴ - 1)#𝖯_j`.
* `CoreLean.WilsonLoop.Label.measurable_stageData`: `V^{(m)}` is a Borel function of `V^{(0)}`.
* `CoreLean.WilsonLoop.Label.stageNext_gauge`, `CoreLean.WilsonLoop.Label.stageData_gauge`: the
  successive data are covariant under the gauge transformations of the fine lattice,
  `(V^u)^{(m)} = (V^{(m)})^u` (`lem:average`(iii)); with the action of `𝒢_j` by the transformation
  `ũ` of `T^{(0)}` this is the commutation which the proof of `lem:r-decomposition` uses.

## Implementation notes

* **Data on all bonds.**  As everywhere in the Core files (`CoreLean.WilsonLoop.Data`), data are
  given on all the lattices `T^{(i)}` and only their values on the layers enter.  `V^{(m+1)}` is
  `V^{(m)}` with its field of the scale `j + 1` replaced by `M(V^{(m)}_j)` on `𝖼(D_j)`; on the bonds
  of `𝖻(D_j)`, which leave the determining set, it keeps the old values, which no later object
  reads.
  The field `V_n` of the scale `n` is the datum `V^{(m)}_n` of the scale `n`.
* **`D*_j`.**  `def:successive-sequences`(iv) removes from `𝖻(D_j)` the central bonds of all the
  bonds of `T^{(j+1)}`, `def:preparatory-tests` those of the bonds of `𝖼(D_j)`; the definition here
  is the second.  A central bond of a bond `c ∉ 𝖼(D_j)` with an end in `D_j` has an end in the
  block of an end of `c` in `Ω_{j+1}`, a union of blocks, and so is not a bond of `𝖻(D_j)`: the two
  agree.  This geometric remark is not formalised here.
* **The thresholds** `ε_j`, `ϑ_j` take values in `[0, ∞]`, as in `HistoryTests`; the couplings
  `g_j` are real.

## References

* Core, `sec:treated-regions`, `def:successive-sequences`, `sec:preparatory`, `def:cascade`,
  `def:preparatory-tests`, `lem:stage-invariance`, `eq:a-star`, `lem:average`(iii),
  `lem:r-decomposition`.
-/

open MeasureTheory Finset

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-! ### The data of the operation -/

/-- **The data of the operation on small regions of large fields** (Core, the beginning of
`sec:treated-regions`, the remark after `eq:a-star`): besides the depth `N` and the width `c`
(`OperationParams`), the thresholds `δ'_j > 0` of the fluctuation fields of the operation,
`β ∈ (0, 1/4]`, `M₀ > 0`, and the constant `a_⋆ > 0` of the regularity of the data in the treated
components.  The Core asks also `a_⋆ ≤ a_∘` (`eq:a-star`); `a_∘` is a number of `lem:two-minimisers`
and the condition is stated where it is used. -/
structure ROperationParams extends OperationParams where
  /-- The thresholds `δ'_j` of the fluctuation fields of the operation. -/
  δ' : ℕ → ℝ
  δ'_pos : ∀ j, 0 < δ' j
  /-- The number `β` of the thresholds of the cascade (`def:cascade`). -/
  β : ℝ
  β_pos : 0 < β
  β_le : β ≤ 1 / 4
  /-- The number `M₀`. -/
  M₀ : ℝ
  M₀_pos : 0 < M₀
  /-- The constant `a_⋆` of the regularity of the data in the treated components. -/
  aStar : ℝ
  aStar_pos : 0 < aStar

namespace ROperationParams

variable (P : ROperationParams)

/-- **The softness `κ_c = κ_s/(N + 1)` of the cascade** (Core, `def:cascade`). -/
def cascadeSoftness (κs : ℝ) : ℝ := κs / (P.depth + 1)

theorem cascadeSoftness_pos {κs : ℝ} (hκ : 0 < κs) : 0 < P.cascadeSoftness κs :=
  div_pos hκ (by positivity)

end ROperationParams

/-- **The numbers of the construction which the stages of the operation read** (Core,
`sec:preparatory`): the numbers of the tests of the histories (`HistoryTests`: the numbers of the
plaquette tests and of the minimisers, the softness `κ_s`, the thresholds `ε_j` of the plaquette
tests, the numbers `ϑ_j` of the deviation tests and the transport rule `𝔱` of the axial gauge),
the conditions `M ≥ L² M_c` and `M₁ ≤ M_c` on the block sizes of the localised sequences (as in
`BoundaryParams`, for the same geometry), and the couplings `g_j`.  For a density they are its
constants and its couplings (`DensityConstants.stageNumbers`). -/
structure StageNumbers (C : CubeSystem) (G : GaugeGroup N) extends HistoryTests C G where
  /-- `M ≥ L² M_c` for the block size `M = L^{eM}` of the labels (Core, `eq:block-size`). -/
  eMc_add_two_le : cubeTest.eMc + 2 ≤ C.eM
  /-- `M₁ ≤ M_c`, from the first condition `M_c ≥ L R₂ M₁` of Core `eq:layer-condition`. -/
  M₁_le : cubeTest.M₁ ≤ C.L ^ cubeTest.eMc
  /-- The couplings `g_j`. -/
  g : ℕ → ℝ

namespace StageNumbers

variable {C : CubeSystem} {G : GaugeGroup N} (𝔫 : StageNumbers C G)

/-- The numbers of the boundary fields (`BoundaryParams`) which the stages carry: those of the
plaquette tests, the transport rule and the conditions on the block sizes. -/
@[simps toCubeTestParams 𝔱]
def toBoundaryParams : BoundaryParams C G where
  toCubeTestParams := 𝔫.cubeTest
  𝔱 := 𝔫.𝔱
  eMc_add_two_le := 𝔫.eMc_add_two_le
  M₁_le := 𝔫.M₁_le

/-- `M_c ≤ M` (Core, `def:localised-sequence`). -/
theorem eMc_le_eM : 𝔫.cubeTest.eMc ≤ C.eM :=
  𝔫.toBoundaryParams.eMc_le_eM

/-- The numbers of the localised minimisers of the stages (`BoundaryNumbers`) for the sequences of
the labels, with the block size `M = L^{eM}` and the separation `27`. -/
@[simps!]
def toBoundaryNumbers : BoundaryNumbers G C.toScales C.eM 27 :=
  𝔫.toBoundaryParams.toBoundaryNumbers

end StageNumbers

/-- **The numbers of the stages of a density** (Core, `def:density`, `sec:preparatory`): the numbers
of the tests of its histories (`DensityConstants.historyTests`) and the couplings `g_j`, for a
density the couplings `DensityCouplings.coupling` of its effective action. -/
@[simps!]
def DensityConstants.stageNumbers [NeZero N] {C : CubeSystem} {G : GaugeGroup N}
    [CompactSpace G.carrier] (c : DensityConstants C G) (g : ℕ → ℝ) : StageNumbers C G where
  toHistoryTests := c.historyTests
  eMc_add_two_le := c.boundaryParams.eMc_add_two_le
  M₁_le := c.boundaryParams.M₁_le
  g := g

/-! ### The bonds and the points of a stage -/

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : OperationParams)
  (X : Finset (C.pi n ℓ.ord_le).Idx)

/-- **The bonds `𝖻(D_j)`** (Core, `def:preparatory-tests`): the positive bonds of `T^{(j)}` with an
end in `D_j` and no end in `Ω_{j+1}`. -/
def stageFineBonds (j : ℕ) (hj : j < n) : Finset (Fin 4 × Site (C.cellNum j)) :=
  C.bondsMeeting j (hj.trans_le ℓ.ord_le).le (ℓ.stageDomain P X j) \
    C.bondsMeeting j (hj.trans_le ℓ.ord_le).le (ℓ.Ω (j + 1))

/-- **The bonds `𝖼(D_j)`** (Core, `def:preparatory-tests`): the positive bonds of `T^{(j+1)}` with
an end in `D_j` and no end in `Ω_{j+1}`. -/
def stageCoarseBonds (j : ℕ) (hj : j < n) : Finset (Fin 4 × Site (C.cellNum (j + 1))) :=
  C.bondsMeeting (j + 1) (hj.trans_le ℓ.ord_le) (ℓ.stageDomain P X j) \
    C.bondsMeeting (j + 1) (hj.trans_le ℓ.ord_le) (ℓ.Ω (j + 1))

/-- **The bonds `D*_j`** (Core, `def:preparatory-tests`, `def:successive-sequences`(iv)): the bonds
of `𝖻(D_j)` which are not central bonds `b_0(c)` of bonds `c ∈ 𝖼(D_j)` (`Scales.starBondsOf`); the
coordinates `B_j` of the stage live on them. -/
def stageStarBonds (j : ℕ) (hj : j < n) : Finset (Fin 4 × Site (C.cellNum j)) :=
  C.starBondsOf j (hj.trans_le ℓ.ord_le) (ℓ.stageFineBonds P X j hj) (ℓ.stageCoarseBonds P X j hj)

/-- **The points `𝖯_j` of the gauge fixing of a stage** (Core, `def:preparatory-tests`(ii)): the
points of `T^{(j+1)}` in `D_j ∩ W_j^{∼5}`, with the operations of `𝗋_{j+1}`. -/
def stageGaugePoints (j : ℕ) (hj : j < n) : Finset (C.cells (j + 1) (hj.trans_le ℓ.ord_le)).Idx :=
  (C.cells (j + 1) (hj.trans_le ℓ.ord_le)).pointsIn (ℓ.stageDomain P X j ∩ ℓ.oldNbhd X j 5)

/-- **The points `𝖯'_j`** (Core, `lem:stage-invariance`): the points of the blocks `B¹(y)`,
`y ∈ 𝖯_j`, other than the points `y`; the group `𝒢_j` consists of the gauge transformations of
`T^{(j)}` which are `id` outside `𝖯'_j`. -/
abbrev stageGaugeSites (j : ℕ) (hj : j < n) : Finset (Site (C.cellNum j)) :=
  C.offCentrePoints j (hj.trans_le ℓ.ord_le) (ℓ.stageGaugePoints P X j hj)

variable {ℓ P X}

theorem mem_stageFineBonds {j : ℕ} {hj : j < n} {b : Fin 4 × Site (C.cellNum j)} :
    b ∈ ℓ.stageFineBonds P X j hj ↔
      b ∈ C.bondsMeeting j (hj.trans_le ℓ.ord_le).le (ℓ.stageDomain P X j) ∧
        b ∉ C.bondsMeeting j (hj.trans_le ℓ.ord_le).le (ℓ.Ω (j + 1)) :=
  mem_sdiff

theorem mem_stageCoarseBonds {j : ℕ} {hj : j < n} {c : Fin 4 × Site (C.cellNum (j + 1))} :
    c ∈ ℓ.stageCoarseBonds P X j hj ↔
      c ∈ C.bondsMeeting (j + 1) (hj.trans_le ℓ.ord_le) (ℓ.stageDomain P X j) ∧
        c ∉ C.bondsMeeting (j + 1) (hj.trans_le ℓ.ord_le) (ℓ.Ω (j + 1)) :=
  mem_sdiff

theorem mem_stageStarBonds {j : ℕ} {hj : j < n} {b : Fin 4 × Site (C.cellNum j)} :
    b ∈ ℓ.stageStarBonds P X j hj ↔ b ∈ ℓ.stageFineBonds P X j hj ∧
      ∀ c ∈ ℓ.stageCoarseBonds P X j hj, C.centralBondAt j (hj.trans_le ℓ.ord_le) c ≠ b :=
  Scales.mem_starBondsOf

theorem stageStarBonds_subset (j : ℕ) (hj : j < n) :
    ℓ.stageStarBonds P X j hj ⊆ ℓ.stageFineBonds P X j hj :=
  Scales.starBondsOf_subset ..

/-- The central bond of a bond of `𝖼(D_j)` is not a bond of `D*_j`. -/
theorem centralBondAt_notMem_stageStarBonds {j : ℕ} {hj : j < n}
    {c : Fin 4 × Site (C.cellNum (j + 1))} (hc : c ∈ ℓ.stageCoarseBonds P X j hj) :
    C.centralBondAt j (hj.trans_le ℓ.ord_le) c ∉ ℓ.stageStarBonds P X j hj :=
  Scales.centralBondAt_notMem_starBondsOf hc

theorem mem_stageGaugePoints {j : ℕ} {hj : j < n}
    {y : (C.cells (j + 1) (hj.trans_le ℓ.ord_le)).Idx} :
    y ∈ ℓ.stageGaugePoints P X j hj ↔
      (C.cells (j + 1) (hj.trans_le ℓ.ord_le)).centre y ∈ ℓ.stageDomain P X j ∩ ℓ.oldNbhd X j 5 :=
  CubeGrid.mem_pointsIn

/-- **`#𝖯'_j = (L⁴ - 1)#𝖯_j`**: the exponent of the normalisation `z_j` of the gauge fixing
`𝗀_j` (`eq:preparatory-gauge`, `lem:gauge-fixing`). -/
theorem card_stageGaugeSites (j : ℕ) (hj : j < n) :
    #(ℓ.stageGaugeSites P X j hj) = (C.L ^ 4 - 1) * #(ℓ.stageGaugePoints P X j hj) :=
  Scales.card_offCentrePoints _

/-! ### The bonds of a stage and the layers of the successive sequences -/

namespace IsSmallOld

variable (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
include hX

/-- **`𝖻(D_j)` consists of the bonds of the layer `j` of `𝐁^{(m)}` which are not bonds of the layer
`j` of `𝐁^{(m+1)}`** (Core, `def:preparatory-tests`, the introduction), `j = h + m`. -/
theorem stageFineBonds_eq {m : ℕ} (hj : P.oldOrder n + m < n) :
    ℓ.stageFineBonds P X (P.oldOrder n + m) hj =
      (hX.stageSeq hL m).layerBonds _ (hj.trans_le ℓ.ord_le).le \
        (hX.stageSeq hL (m + 1)).layerBonds _ (hj.trans_le ℓ.ord_le).le := by
  have hD : ℓ.stageDomain P X (P.oldOrder n + m) ⊆ ℓ.reducedΩ P X (P.oldOrder n + m) :=
    fun x hx ↦ hX.reducedΩ_succ_subset _ (mem_sdiff.1 (mem_inter.1 hx).2).1
  rw [DomainSeq.layerBonds_eq_sdiff, DomainSeq.layerBonds_eq_sdiff, stageSeq_Ω, stageSeq_Ω,
    stageΩ_of_le le_rfl, stageΩ_of_gt (Nat.lt_succ_self _), stageΩ_of_le (by omega),
    stageΩ_of_le (by omega), hX.reducedΩ_eq_union_stageDomain, Scales.bondsMeeting_union,
    stageFineBonds]
  have hD' := Scales.bondsMeeting_mono (hj := (hj.trans_le ℓ.ord_le).le) hD
  ext b
  simp only [mem_sdiff, mem_union]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨hD' h1, h2⟩, fun h ↦ h.2 (Or.inr h1)⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨?_, h2⟩
    by_contra h4
    exact h3 ⟨h1, fun h ↦ h.elim h2 h4⟩

/-- **`𝖼(D_j)` consists of the bonds of the layer `j + 1` of `𝐁^{(m+1)}` which do not belong to
`𝐁^{(m)}`** (Core, `def:preparatory-tests`, the introduction), `j = h + m`: on them the data
`V^{(m+1)}` are the averages `M(V^{(m)}_j)` (`def:successive-sequences`(ii)). -/
theorem stageCoarseBonds_eq {m : ℕ} (hj : P.oldOrder n + m < n) :
    ℓ.stageCoarseBonds P X (P.oldOrder n + m) hj =
      (hX.stageSeq hL (m + 1)).layerBonds _ (hj.trans_le ℓ.ord_le) \
        (hX.stageSeq hL m).layerBonds _ (hj.trans_le ℓ.ord_le) := by
  have h21 := Scales.bondsMeeting_mono (hj := hj.trans_le ℓ.ord_le)
    (ℓ.toDomainSeq.Ω_succ_subset (P.oldOrder n + m + 1))
  rw [DomainSeq.layerBonds_eq_sdiff, DomainSeq.layerBonds_eq_sdiff, stageSeq_Ω, stageSeq_Ω,
    stageΩ_of_le (by omega), stageΩ_of_gt (by omega), stageΩ_of_gt (by omega),
    stageΩ_of_gt (by omega), hX.reducedΩ_eq_union_stageDomain, Scales.bondsMeeting_union,
    stageCoarseBonds]
  ext b
  simp only [mem_sdiff, mem_union]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨Or.inr h1, fun h ↦ h2 (h21 h)⟩, fun h ↦ h2 h.1⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h4 : b ∉ C.bondsMeeting _ _ (ℓ.Ω (P.oldOrder n + m + 1)) := fun h ↦ h3 ⟨h, h2⟩
    exact ⟨h1.resolve_left h4, h4⟩

end IsSmallOld

/-! ### The successive data -/

variable (ℓ P X) {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)

/-- **The passage from `V^{(m)}` to `V^{(m+1)}`** (Core, `def:successive-sequences`(ii)) at the
stage of the scale `j = h + m`: the field of the scale `j + 1` is replaced by the average
`M(V^{(m)}_j)` on the bonds of `𝖼(D_j)` (the bonds of the layer `j + 1` of `𝐁^{(m+1)}` which are
not in `𝐁^{(m)}`, `IsSmallOld.stageCoarseBonds_eq`); all the other data are kept. -/
def stageNext (j : ℕ) (hj : j < n) (W : Data G C.toScales) : Data G C.toScales :=
  Function.update W (j + 1) fun μ y ↦
    if (μ, y) ∈ ℓ.stageCoarseBonds P X j hj then
      stepAverage C.toScales hr j (hj.trans_le ℓ.ord_le) (W j) μ y
    else W (j + 1) μ y

/-- **The data `V^{(m)}` of the `m`-th sequence** (Core, `def:successive-sequences`(ii)): `V^{(0)}`
is the data `V` of the label, and `V^{(m+1)}` is formed from `V^{(m)}` by `stageNext` at the scale
`h + m` (for `h + m ≥ n`, where there is no stage, it is `V^{(m)}`). -/
def stageData (V : Data G C.toScales) : ℕ → Data G C.toScales
  | 0 => V
  | m + 1 => if h : P.oldOrder n + m < n then
      ℓ.stageNext P X hr (P.oldOrder n + m) h (stageData V m) else stageData V m

variable {ℓ P X hr}

@[simp]
theorem stageData_zero (V : Data G C.toScales) : ℓ.stageData P X hr V 0 = V := rfl

theorem stageData_succ {V : Data G C.toScales} {m : ℕ} (h : P.oldOrder n + m < n) :
    ℓ.stageData P X hr V (m + 1) =
      ℓ.stageNext P X hr (P.oldOrder n + m) h (ℓ.stageData P X hr V m) := by
  simp [stageData, h]

/-- Beyond the last stage the data are kept. -/
theorem stageData_succ_of_not_lt {V : Data G C.toScales} {m : ℕ} (h : ¬P.oldOrder n + m < n) :
    ℓ.stageData P X hr V (m + 1) = ℓ.stageData P X hr V m := by
  simp [stageData, h]

/-- The stage changes the data of the scale `j + 1` only. -/
theorem stageNext_of_ne {j : ℕ} {hj : j < n} (W : Data G C.toScales) {i : ℕ} (hi : i ≠ j + 1) :
    ℓ.stageNext P X hr j hj W i = W i :=
  Function.update_of_ne hi _ _

/-- On the bonds of `𝖼(D_j)` the new data are the averages `M(V^{(m)}_j)`. -/
theorem stageNext_of_mem {j : ℕ} {hj : j < n} (W : Data G C.toScales) {μ : Fin 4}
    {y : Site (C.cellNum (j + 1))} (h : (μ, y) ∈ ℓ.stageCoarseBonds P X j hj) :
    ℓ.stageNext P X hr j hj W (j + 1) μ y =
      stepAverage C.toScales hr j (hj.trans_le ℓ.ord_le) (W j) μ y := by
  simp [stageNext, h]

/-- Off the bonds of `𝖼(D_j)` the data of the scale `j + 1` are kept. -/
theorem stageNext_of_notMem {j : ℕ} {hj : j < n} (W : Data G C.toScales) {μ : Fin 4}
    {y : Site (C.cellNum (j + 1))} (h : (μ, y) ∉ ℓ.stageCoarseBonds P X j hj) :
    ℓ.stageNext P X hr j hj W (j + 1) μ y = W (j + 1) μ y := by
  simp [stageNext, h]

/-- **The passage to the next data is a Borel function of the data.** -/
theorem measurable_stageNext (j : ℕ) (hj : j < n) :
    Measurable (ℓ.stageNext (G := G) P X hr j hj) := by
  have hF : Measurable fun W : Data G C.toScales ↦ fun (μ : Fin 4) (y : Site (C.cellNum (j + 1))) ↦
      if (μ, y) ∈ ℓ.stageCoarseBonds P X j hj then
        stepAverage C.toScales hr j (hj.trans_le ℓ.ord_le) (W j) μ y else W (j + 1) μ y := by
    refine Measurable.of_eval fun μ ↦ Measurable.of_eval fun y ↦ ?_
    split_ifs
    · exact (measurable_pi_apply y).comp ((measurable_pi_apply μ).comp
        ((measurable_stepAverage C.toScales hr j (hj.trans_le ℓ.ord_le)).comp
          (measurable_pi_apply j)))
    · exact (measurable_pi_apply y).comp ((measurable_pi_apply μ).comp (measurable_pi_apply _))
  exact measurable_update'.comp (measurable_id.prodMk hF)

/-- **The stages `m' ≥ m` keep the data of the scales `i ≤ h + m`**: the stage `m'` changes the data
of the scale `h + m' + 1` only. -/
theorem stageData_apply_of_le (V : Data G C.toScales) {m m' i : ℕ} (hm : m ≤ m')
    (hi : i ≤ P.oldOrder n + m) : ℓ.stageData P X hr V m' i = ℓ.stageData P X hr V m i := by
  induction m', hm using Nat.le_induction with
  | base => rfl
  | succ m' hmm' ih =>
    by_cases h : P.oldOrder n + m' < n
    · rw [stageData_succ h, stageNext_of_ne _ (by omega), ih]
    · rw [stageData_succ_of_not_lt h, ih]

/-- **The data of the scales `i ≤ h` are those of the label.** -/
theorem stageData_apply_of_le_oldOrder (V : Data G C.toScales) (m : ℕ) {i : ℕ}
    (hi : i ≤ P.oldOrder n) : ℓ.stageData P X hr V m i = V i :=
  stageData_apply_of_le V (Nat.zero_le m) (by simpa using hi)

/-- **The data `V^{(m)}` are a Borel function of the data of the label.** -/
theorem measurable_stageData (m : ℕ) :
    Measurable fun V : Data G C.toScales ↦ ℓ.stageData P X hr V m := by
  induction m with
  | zero => exact measurable_id
  | succ m ih =>
    by_cases h : P.oldOrder n + m < n
    · simp only [stageData_succ h]
      exact (measurable_stageNext _ h).comp ih
    · simpa only [stageData_succ_of_not_lt h] using ih

/-! ### The successive data are gauge covariant -/

/-- **The passage to the next data commutes with the gauge transformations of the fine lattice**:
`(W^u)^{+} = (W^{+})^u`, the averages being covariant (`stepAverage_gauge`, `lem:average`(iii)). -/
theorem stageNext_gauge (j : ℕ) (hj : j < n) (W : Data G C.toScales)
    (u : Site C.size → G.carrier) :
    ℓ.stageNext P X hr j hj (W.gauge u) = (ℓ.stageNext P X hr j hj W).gauge u := by
  have hj' : j + 1 ≤ C.k := hj.trans_le ℓ.ord_le
  funext i
  by_cases hi : i = j + 1
  · subst hi
    rw [Data.gauge_apply_of_le _ _ hj']
    funext μ y
    by_cases h : (μ, y) ∈ ℓ.stageCoarseBonds P X j hj
    · rw [stageNext_of_mem _ h, Data.gauge_apply_of_le _ _ (by omega), stepAverage_gauge]
      simp only [GField.gauge, stageNext_of_mem _ h]
    · rw [stageNext_of_notMem _ h, Data.gauge_apply_of_le _ _ hj']
      simp only [GField.gauge, stageNext_of_notMem _ h]
  · by_cases hik : i ≤ C.k
    · rw [stageNext_of_ne _ hi, Data.gauge_apply_of_le _ _ hik, Data.gauge_apply_of_le _ _ hik,
        stageNext_of_ne _ hi]
    · rw [stageNext_of_ne _ hi, Data.gauge_apply_of_not_le _ _ hik,
        Data.gauge_apply_of_not_le _ _ hik, stageNext_of_ne _ hi]

/-- **The successive data are gauge covariant**: `(V^u)^{(m)} = (V^{(m)})^u` for every gauge
transformation `u` of the fine lattice, acting on every scale through the centres of the cells
(`stageNext_gauge`). -/
theorem stageData_gauge (V : Data G C.toScales) (u : Site C.size → G.carrier) (m : ℕ) :
    ℓ.stageData P X hr (V.gauge u) m = (ℓ.stageData P X hr V m).gauge u := by
  induction m with
  | zero => rfl
  | succ m ih =>
    by_cases h : P.oldOrder n + m < n
    · rw [stageData_succ h, stageData_succ h, ih, stageNext_gauge]
    · rw [stageData_succ_of_not_lt h, stageData_succ_of_not_lt h, ih]

end Label

end WilsonLoop

end CoreLean
