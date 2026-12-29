module

public import CoreLean.WilsonLoop.Core.FreeMinimiserContinuity
public import CoreLean.WilsonLoop.Core.BoxWeight
public import CoreLean.WilsonLoop.Core.GridCounts
public import CoreLean.WilsonLoop.Core.MinimiserSetting

/-!
# The background and the measures of the box of a small and old component

The operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:r-operation`)
integrates the field of a small and old component `X` in its box `Λ_X = W_{n₀}^{∼4}`
(`def:reduced-regions`) about the background `V^r_Λ` of `def:box-background`, the element of the
critical orbit of `prop:free-data` for `Z = X`, `Λ = Λ_X` which equals `1` on the tree `G_r`.
`(X, Λ_X)` is a pair of regions of `prop:free-data` (`Label.IsSmallOld.isFreeDataRegion`,
`Core/FreeDataRegion.lean`).  This file applies the results stated for such regions to the box:
`V^r_Λ` is defined wherever the critical orbit exists (the remark after `def:box-background`), and
the measures `ν_X`, `ν̄_X` of `def:box-weight` are measurable in the outer field at the Core's
smallness `s = c₉ M^{-10}`.

## Main statements

* `CubeTestParams.HasFreeCriticalOrbit.hasBoxBackground_of_isFreeDataRegion`,
  `CubeTestParams.BoxBackgroundProperty.hasBoxBackground_of_isFreeDataRegion`: hence `V^r_Λ` is
  defined where the critical orbit exists, for every isometry `r` (the remark after
  `def:box-background`).
* `HistoryTests.MinimiserSetting.isFreeMinimiserContinuous`: in the setting of `thm:minimiser`,
  `U_{n,Z}` is continuous up to gauge on every union `Z` of cubes of `π_n`.
* `Label.IsSmallOld.isBoxWeightMeasurable`: the hypotheses `Label.IsBoxWeightMeasurable` of the
  measurability of `ν^r_X` hold at the box of a small and old component, at every isometry `r`, in
  the setting of
  `thm:minimiser`, for `0 ≤ s ≤ c₉ M^{-10}` with `c₉` a number at which the critical small fields
  form a closed set (`MinimiserConstants.IsCriticalClosedConstants`).

## Implementation notes

* The closedness of the critical small fields is a hypothesis of
  `Label.IsSmallOld.isBoxWeightMeasurable`, `MinimiserConstants.IsCriticalClosedConstants`, which
  `exists_isFreeDataConstants_isCriticalClosedConstants` supplies together with the numbers
  of `prop:free-data`.

## References

* Core, `def:treated-components`, `def:reduced-regions`, `prop:free-data`, `def:box-background`
  and the remark after it, `def:box-weight`, `lem:r-normalisation`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-! ### Boxes of cubes -/

namespace Cubes

variable {m : ℕ} [NeZero m]

end Cubes

namespace CubeGrid

variable {n : ℕ} [NeZero n] {g : CubeGrid n}

end CubeGrid

/-! ### The box of a region of `prop:free-data` -/

namespace CubeSystem.IsFreeDataRegion

variable {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k} {Z Λ : Finset (Site C.size)}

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

end Label.IsSmallOld

/-! ### The continuity of `U_{n,Z}` in the setting of `thm:minimiser` -/

section Setting

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-- **The hypotheses of `thm:minimiser` hold on the minimal sequence of a union of cubes of
`π_n`**, with the support `Z` (the remark after `def:minimal-sequence`), at numbers `K` at which
`thm:minimiser` holds, for a block size `M_c` with `R₂ M₁ ≤ M_c ≤ M₂`: the sequence fits `K`
and `Z` is a support of it (`MinimiserConstants.fits_freeSeq`, `CubeTestParams.freeSeqSupport`). -/
theorem MinimiserConstants.IsMinimalOrbit.minimiserHyp_freeSeq {r : ℝ} {L : ℕ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
    (h : K.IsMinimalOrbit hr hG) {C : CubeSystem} (hL : C.L = L) {eMc : ℕ} (heMc : eMc ≤ C.mT)
    (hMc : K.R₂ * K.M₁ ≤ C.L ^ eMc) (hM₂ : eMc ≤ C.eM₂) {n : ℕ} (hn : n ≤ C.k)
    {Z : Finset (Site C.size)} (hZ : (C.pi n hn).IsUnion Z) :
    ((K.cubeTestParams hr hG C eMc heMc).freeSeq n hn Z).MinimiserHyp hr Z hG K.a₀v K.a₁v
      K.B₃ := by
  have hK := MinimiserConstants.fits_freeSeq (hr := hr) (hG := hG) (heMc := heMc) (hn := hn)
    (Z := Z) hL hMc
  subst hL
  exact h.minimiserHyp hK (heM₁ := DomainSeq.FitsBlock.eM₁_le_add hK)
    ((K.cubeTestParams hr hG C eMc heMc).freeSeqSupport K.R₂_pos (pow_pos C.L_pos _) hMc hM₂ hZ)

/-- **The hypotheses of `thm:minimiser` hold for `U_{n,Z}` in the setting of the theorem**, for a
union `Z` of cubes of `π_n` (`MinimiserConstants.IsMinimalOrbit.minimiserHyp_freeSeq`). -/
theorem HistoryTests.MinimiserSetting.minimiserHyp_freeSeq {C : CubeSystem}
    {H : HistoryTests C G} {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
    (hS : H.MinimiserSetting K hr hG eMc) {n : ℕ} (hn : n ≤ C.k) {Z : Finset (Site C.size)}
    (hZ : (C.pi n hn).IsUnion Z) :
    (H.cubeTest.freeSeq n hn Z).MinimiserHyp H.cubeTest.hr Z H.cubeTest.hG H.cubeTest.a₀v
      H.cubeTest.a₁v K.B₃ := by
  rw [hS.cubeTest_eq]
  exact hS.isMinimalOrbit.minimiserHyp_freeSeq hS.L_eq hS.eMc_le_mT hS.R₂_mul_M₁_le
    hS.eMc_le_eM₂ hn hZ

/-- **`U_{n,Z}` is continuous up to gauge where it is defined, in the setting of `thm:minimiser`**
(`CubeTestParams.isFreeMinimiserContinuous`), for every union `Z` of cubes of `π_n`. -/
theorem HistoryTests.MinimiserSetting.isFreeMinimiserContinuous {C : CubeSystem}
    {H : HistoryTests C G} {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} (hS : H.MinimiserSetting K hr hG eMc)
    (𝔱 : TransportRule G C.toScales) {n : ℕ} (hn : n ≤ C.k) {Z : Finset (Site C.size)}
    (hZ : (C.pi n hn).IsUnion Z) : H.cubeTest.IsFreeMinimiserContinuous 𝔱 n hn Z :=
  H.cubeTest.isFreeMinimiserContinuous 𝔱 n hn Z (hS.minimiserHyp_freeSeq hn hZ)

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

/-- **The measures `ν^r_X`, `ν̄^r_X` of the box are measurable in the outer field at the Core's
smallness** (Core, `def:box-weight`, implicit; ledger #669): in the setting of `thm:minimiser`
for the numbers `𝔫` of the stages (`HistoryTests.MinimiserSetting`), for a small and old component
`X` and `0 ≤ s ≤ c₉ M^{-10}`, with `c₉` a number at which the
critical small fields form a closed set (`MinimiserConstants.IsCriticalClosedConstants`; such a
number exists by `exists_isFreeDataConstants_isCriticalClosedConstants`),
the hypotheses `IsBoxWeightMeasurable` hold at every isometry `r`: `U_{n,X}` is continuous where
it is defined (`HistoryTests.MinimiserSetting.isFreeMinimiserContinuous`), and `V^r_Λ` is Borel
(`CubeTestParams.measurable_boxBackground_of_isClosed`), `(X, Λ_X)` being a region of
`prop:free-data` (`isFreeDataRegion`). -/
theorem isBoxWeightMeasurable (hX : ℓ.IsSmallOld P.toOperationParams X) {r : ℝ} {L : ℕ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
    (h𝔫 : 𝔫.toHistoryTests.MinimiserSetting K hr hG eMc) {c₉ : ℝ}
    (hc : K.IsCriticalClosedConstants hr hG eMc c₉) {s : ℝ} (hs₀ : 0 ≤ s)
    (hs : s ≤ c₉ * (C.M : ℝ)⁻¹ ^ 10) (R : SignedPerm (Fin 4)) :
    ℓ.IsBoxWeightMeasurable P X 𝔫 R s := by
  refine IsBoxWeightMeasurable.of_isClosed
    (h𝔫.isFreeMinimiserContinuous 𝔫.𝔱 ℓ.ord_le (hX.isUnion_r.of_dvd (C.pi_side_dvd_r _))) ?_
  have := hc.isClosed C h𝔫.L_eq h𝔫.eMc_le_mT h𝔫.eMc_le_eM₂ 𝔫.𝔱 n ℓ.ord_le hX.one_le _ _
    hX.isFreeDataRegion s hs₀ hs
  rwa [← h𝔫.cubeTest_eq] at this

end Label.IsSmallOld

end WilsonLoop

end CoreLean
