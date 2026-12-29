module

public import CoreLean.WilsonLoop.Core.BoxFluctuationEnds

/-!
# The last test of the box, and the configurations of the box of a component

This file defines the last test of the box of a small and old component `X` of a label (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:box-fluctuation`(v)), and names the configuration
`U^r_0` and the test function `χ_{n,Λ}` of `def:box-background` for the box of `X`.  The factor of
the box and the products of the operation are formed with them in `Core/OperationFactors.lean`.

## The definitions of the Core

* `def:box-fluctuation`(v): let `Y_h := W_h^{∼3}`, and let `D_h` be the data, on the determining
  set of the sequence of the label localised to `Y_h`, of the order `h`, which equal `V^{(N)}`, in
  the gauge of (iv), on the bonds with an end in `W_h^{∼1}` and `id` on the other bonds.  If `D_h`
  is regular on `Y_h ∩ W⁺` with the constant `a_⋆`, `U_{h,1/2}` is the minimal configuration for
  `D_h` on the support `Y_h ∩ W⁺` in the axial gauge, and `f_{h,1/2}` is the supremum of
  `(a_h/a₀)² |U_{h,1/2}(∂p) - id|` over the plaquettes `p` of `T^{(0)}` in `W_h^{∼2}` with every
  corner at distance at least `½ M R_{h+1} a_{h+1}` from `W_h`; otherwise `f_{h,1/2} := ∞`.  Then
  `χ_{h,1/2} := χ̄(2 f_{h,1/2}/ε_h)`.

## Main definitions

* `CoreLean.WilsonLoop.Label.boxHalfSeq`, `.boxHalfData`, `.boxHalfMinimiser`, `.boxHalfTest`:
  the localised sequence of the order `h`, the data `D_h`, `U_{h,1/2}` and `f_{h,1/2}`.
* `CoreLean.WilsonLoop.Label.boxHalfFactor`: `χ_{h,1/2}`.
* `CoreLean.WilsonLoop.Label.IsBoxDefinedAt`, `.IsBoxMinimiserMeasurableAt`, `.IsBoxMeasurable`:
  `U^r_0` of the box of `X` is defined, is a Borel function of the field, and the hypotheses of
  the measurability of the factor of the box.
* `CoreLean.WilsonLoop.Label.boxTestFactorAt`, `.boxMinimiserAt`: `χ_{n,Λ}` and `U^r_0` of the box
  of `X`.

## Main results

* `boxHalfFactor_mem_Icc`, `measurable_boxHalfFactor`: the values, and a Borel function.
* `isBoxHalfRegular_iff_of_aStar_le`: for `a_⋆ ≤ a^v_1`, `U_{h,1/2}` is defined exactly where the
  Core says.
* `boxHalfFactor_of_not_isBoxHalfRegular`: `χ_{h,1/2} = 0` where `U_{h,1/2}` is not defined.

## Implementation notes

* **Undefined configurations.**  `U_{h,1/2}` is the axial minimiser in its measurable form
  (`measurableAxialMinimiser`), which is defined where its data are regular with the constant
  `a^v_1`; `f_{h,1/2} = ∞` unless `D_h` is regular with both `a_⋆` (the Core's condition) and
  `a^v_1` (where the minimiser is defined), as for the stages (`IsStageRegular`).  For
  `a_⋆ ≤ a^v_1`, which the Core's choice `a_⋆ ≤ a_∘ ≤ a^v_1/(8 B₃)` (`eq:a-star`) gives, this is the
  Core's condition (`isBoxHalfRegular_iff_of_aStar_le`).
* **The isometry `r`** which forms `T^r_0` and `U^r_0` is a parameter, a signed permutation
  `R` of the axes; so is the number `s` of the critical set of `U^r_0` (`c₉ M⁻¹⁰` in
  `IsBoxGeneralConstants`).

## References

* Core, `def:box-fluctuation`(v), `def:box-background`, `def:localised-sequence`, `eq:a-star`.
-/

@[expose] public section

open MeasureTheory Finset

open scoped ENNReal NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The last test of the box -/

section Half

variable (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G)

/-- **The sequence of the label localised to `Y_h = W_h^{∼3}`, of the order `h`** (Core,
`def:box-fluctuation`(v), `def:localised-sequence`), with the block size `M_c` and the distance
`M₁` of the numbers `𝔫`. -/
def boxHalfSeq : DomainSeq C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.heMc 27 :=
  ℓ.toDomainSeq.localisedSeq 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ (ℓ.oldNbhd X (P.oldOrder n) 3)
    𝔫.cubeTest.heMc 𝔫.eMc_le_eM le_rfl (P.oldOrder n) ((P.oldOrder_le n).trans ℓ.ord_le)

omit [CompactSpace G.carrier] in
/-- The domains of the sequence of the box above the order `h` are empty. -/
theorem boxHalfSeq_Ω_succ_oldOrder : (ℓ.boxHalfSeq P X 𝔫).Ω (P.oldOrder n + 1) = ∅ :=
  DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self _)

/-- **The support `Y_h ∩ W⁺`** of `U_{h,1/2}`, `Y_h = W_h^{∼3}` (Core, `def:box-fluctuation`(v)):
the data of layer zero are regular on `W⁺` only. -/
def boxHalfSites (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) :
    Finset (Site C.size) :=
  ℓ.oldNbhd X (P.oldOrder n) 3 ∩ ℓ.supportPlus

/-- **The region of the test `f_{h,1/2}`** (Core, `def:box-fluctuation`(v)): the sites of `W_h^{∼2}`
at distance at least `½ M R_{h+1} a_{h+1}` from `W_h`. -/
def boxHalfRegion (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) :
    Finset (Site C.size) :=
  {x ∈ ℓ.oldNbhd X (P.oldOrder n) 2 | ∀ w ∈ ℓ.oldNbhd X (P.oldOrder n) 0,
    C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) ≤ 2 * Blocks.dinf x w}

/-- **The data `D_h`** (Core, `def:box-fluctuation`(v)) of the data `W'` (`V^{(N)}` in the gauge
of (iv)): `W'` on the bonds with an end in `W_h^{∼1}` (operations of `𝗋_{h+1}`), and `1` on the
other bonds (`Data.piecewise`). -/
def boxHalfData (W' : Data G C.toScales) : Data G C.toScales :=
  Data.piecewise (fun i hi ↦ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)) W' 1

/-- **The configuration `U_{h,1/2}`** (Core, `def:box-fluctuation`(v)): the minimal configuration
for the data `D_h` on the support `Y_h ∩ W⁺`, `Y_h = W_h^{∼3}`, in the axial gauge of the rule of
`𝔫`, in its measurable form (`measurableAxialMinimiser`). -/
def boxHalfMinimiser (W' : Data G C.toScales) :
    SupportField G (ℓ.boxHalfSites P X) :=
  measurableAxialMinimiser 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) _ 𝔫.cubeTest.hG 𝔫.𝔱
    𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v (ℓ.boxHalfData P X W')

/-- `U_{h,1/2}` is defined at the data `W'`: `D_h` is regular on `Y_h ∩ W⁺` with the constant `a_⋆`
of the operation (the Core's condition) and with the constant `a^v_1` (where the minimiser is
defined).  For `a_⋆ ≤ a^v_1` the second condition follows from the first
(`isBoxHalfRegular_iff_of_aStar_le`). -/
def IsBoxHalfRegular (W' : Data G C.toScales) : Prop :=
  IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.boxHalfSites P X)
      (ℓ.boxHalfData P X W') P.aStar ∧
    IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.boxHalfSites P X)
      (ℓ.boxHalfData P X W') 𝔫.cubeTest.a₁v

open Classical in
/-- **The test `f_{h,1/2}`** (Core, `def:box-fluctuation`(v)): where `U_{h,1/2}` is defined, the
supremum of `(a_h/a₀)² |U_{h,1/2}(∂p) - 1|` over the plaquettes of `T^{(0)}` in `W_h^{∼2}` with
every corner at distance at least `½ M R_{h+1} a_{h+1}` from `W_h`; `∞` elsewhere. -/
def boxHalfTest (W' : Data G C.toScales) : ℝ≥0∞ :=
  if ℓ.IsBoxHalfRegular P X 𝔫 W' then
    C.plaqTestValue (P.oldOrder n)
      (ℓ.boxHalfRegion P X) (ℓ.boxHalfMinimiser P X 𝔫 W')
  else ⊤

variable {ℓ P X 𝔫}

omit [CompactSpace G.carrier] in
/-- `D_h` is the data on the bonds with an end in `W_h^{∼1}`. -/
theorem boxHalfData_of_mem {i : ℕ} (hi : i ≤ C.k) {W' : Data G C.toScales} {μ : Fin 4}
    {y : Site (C.cellNum i)} (h : (μ, y) ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)) :
    ℓ.boxHalfData P X W' i μ y = W' i μ y :=
  Data.piecewise_apply_of_mem hi h

omit [CompactSpace G.carrier] in
/-- `D_h` is `1` on the bonds with no end in `W_h^{∼1}`. -/
theorem boxHalfData_of_notMem {i : ℕ} (hi : i ≤ C.k) {W' : Data G C.toScales} {μ : Fin 4}
    {y : Site (C.cellNum i)} (h : (μ, y) ∉ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)) :
    ℓ.boxHalfData P X W' i μ y = 1 :=
  Data.piecewise_apply_of_notMem hi h

/-- **For `a_⋆ ≤ a^v_1`, `U_{h,1/2}` is defined exactly where `D_h` is regular with the constant
`a_⋆`**, the Core's condition (`def:box-fluctuation`(v); the Core's `a_⋆ ≤ a_∘ ≤ a^v_1/(8 B₃)`,
`eq:a-star`, gives `a_⋆ ≤ a^v_1`). -/
theorem isBoxHalfRegular_iff_of_aStar_le (h : P.aStar ≤ 𝔫.cubeTest.a₁v) {W' : Data G C.toScales} :
    ℓ.IsBoxHalfRegular P X 𝔫 W' ↔
      IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.boxHalfSites P X)
        (ℓ.boxHalfData P X W') P.aStar :=
  ⟨And.left, fun h' ↦ ⟨h', h'.mono h⟩⟩

/-- `f_{h,1/2}` is the supremum of the plaquettes of `U_{h,1/2}` where `U_{h,1/2}` is defined. -/
theorem boxHalfTest_of_isBoxHalfRegular {W' : Data G C.toScales}
    (h : ℓ.IsBoxHalfRegular P X 𝔫 W') :
    ℓ.boxHalfTest P X 𝔫 W' = C.plaqTestValue (P.oldOrder n)
      (ℓ.boxHalfRegion P X)
      (ℓ.boxHalfMinimiser P X 𝔫 W') := by
  classical
  simp [boxHalfTest, h]

/-- `f_{h,1/2} = ∞` where `U_{h,1/2}` is not defined. -/
theorem boxHalfTest_of_not_isBoxHalfRegular {W' : Data G C.toScales}
    (h : ¬ℓ.IsBoxHalfRegular P X 𝔫 W') : ℓ.boxHalfTest P X 𝔫 W' = ⊤ := by
  classical
  simp [boxHalfTest, h]

variable (ℓ P X 𝔫)

omit [CompactSpace G.carrier] in
/-- `D_h` is a Borel function of the data. -/
theorem measurable_boxHalfData : Measurable (ℓ.boxHalfData (G := G) P X) :=
  Measurable.data_piecewise measurable_id measurable_const

/-- The data at which `U_{h,1/2}` is defined form a measurable set. -/
theorem measurableSet_isBoxHalfRegular :
    MeasurableSet {W' : Data G C.toScales | ℓ.IsBoxHalfRegular P X 𝔫 W'} :=
  (measurableSet_isRegularData _ _ _ (measurable_pi_iff.1 (ℓ.measurable_boxHalfData P X)) _).inter
    (measurableSet_isRegularData _ _ _ (measurable_pi_iff.1 (ℓ.measurable_boxHalfData P X)) _)

/-- **`U_{h,1/2}` is a Borel function of the data.** -/
theorem measurable_boxHalfMinimiser : Measurable (ℓ.boxHalfMinimiser P X 𝔫 (G := G)) :=
  (measurable_measurableAxialMinimiser ..).comp (ℓ.measurable_boxHalfData P X)

/-- **`f_{h,1/2}` is a Borel function of the data.** -/
theorem measurable_boxHalfTest : Measurable (ℓ.boxHalfTest P X 𝔫 (G := G)) := by
  classical
  exact Measurable.ite (ℓ.measurableSet_isBoxHalfRegular P X 𝔫)
    ((C.continuous_plaqTestValue _ _).measurable.comp (ℓ.measurable_boxHalfMinimiser P X 𝔫))
    measurable_const

/-- **The test function `χ_{h,1/2} = χ̄(2 f_{h,1/2}/ε_h)`** (Core, `def:box-fluctuation`(v)), with
the softness `κ_s`, at the reference data `W₀` and the data `W = V^{(N)}`: `f_{h,1/2}` is formed
with the data in the gauge of (iv). -/
def boxHalfFactor (R : SignedPerm (Fin 4)) (W₀ W : Data G C.toScales) : ℝ :=
  softChi 𝔫.κs (2 * ℓ.boxHalfTest P X 𝔫 (ℓ.boxGaugedData P.toOperationParams X R W₀ W) /
    𝔫.ε (P.oldOrder n))

/-- `χ_{h,1/2} ∈ [0, 1]`. -/
theorem boxHalfFactor_mem_Icc (R : SignedPerm (Fin 4)) (W₀ W : Data G C.toScales) :
    ℓ.boxHalfFactor P X 𝔫 R W₀ W ∈ Set.Icc (0 : ℝ) 1 :=
  softChi_mem_Icc _ _

variable {ℓ P X 𝔫} in
/-- **`χ_{h,1/2} = 0` where `U_{h,1/2}` is not defined** (Core, `def:box-fluctuation`(v):
`f_{h,1/2} = ∞`), for `ε_h < ∞`. -/
theorem boxHalfFactor_of_not_isBoxHalfRegular (hε : 𝔫.ε (P.oldOrder n) ≠ ⊤)
    {R : SignedPerm (Fin 4)} {W₀ W : Data G C.toScales}
    (h : ¬ℓ.IsBoxHalfRegular P X 𝔫 (ℓ.boxGaugedData P.toOperationParams X R W₀ W)) :
    ℓ.boxHalfFactor P X 𝔫 R W₀ W = 0 := by
  rw [boxHalfFactor, boxHalfTest_of_not_isBoxHalfRegular h, ENNReal.mul_top two_ne_zero,
    ENNReal.top_div_of_ne_top hε, softChi_top]

/-- **`χ_{h,1/2}` is a Borel function of the reference data and the data.** -/
theorem measurable_boxHalfFactor (R : SignedPerm (Fin 4)) :
    Measurable fun p : Data G C.toScales × Data G C.toScales ↦
      ℓ.boxHalfFactor P X 𝔫 R p.1 p.2 :=
  (measurable_softChi _).comp ((((ℓ.measurable_boxHalfTest P X 𝔫).comp
    (ℓ.measurable_boxGaugedData P.toOperationParams X R)).const_mul 2).div_const _)

namespace IsSmallOld

variable {ℓ P X} (hX : ℓ.IsSmallOld P.toOperationParams X)

/-- The region of the test lies in `W_h^{∼2}`. -/
theorem _root_.CoreLean.WilsonLoop.Label.boxHalfRegion_subset :
    ℓ.boxHalfRegion P X ⊆ ℓ.oldNbhd X (P.oldOrder n) 2 :=
  filter_subset _ _

include hX in
/-- The region of the test contains the sites of `W_h^{∼2}` off `W_h^{∼1}`. -/
theorem sdiff_subset_boxHalfRegion :
    ℓ.oldNbhd X (P.oldOrder n) 2 \ ℓ.oldNbhd X (P.oldOrder n) 1 ⊆ ℓ.boxHalfRegion P X :=
  fun x hx ↦ mem_filter.2 ⟨(mem_sdiff.1 hx).1, fun w hw ↦ by
    have h := distGE_oldNbhd (ℓ := ℓ) (X := X) hX.oldOrder_lt 0 1 w hw x
      (mem_compl.2 (mem_sdiff.1 hx).2)
    rw [Blocks.dinf_comm] at h
    omega⟩

/-- The region of the test does not meet `W_h`. -/
theorem _root_.CoreLean.WilsonLoop.Label.notMem_oldNbhd_of_mem_boxHalfRegion {x : Site C.size}
    (hx : x ∈ ℓ.boxHalfRegion P X) : x ∉ ℓ.oldNbhd X (P.oldOrder n) 0 := fun h ↦ by
  have h₁ := (mem_filter.1 hx).2 x h
  have h₂ := C.one_le_M_mul_R_mul_pow (P.oldOrder n + 1)
  rw [Blocks.dinf_self] at h₁
  omega

include hX in
/-- **The region of the test lies in `Ω_h`**: `X \ Ω_h ⊆ W_h`. -/
theorem boxHalfRegion_subset_Ω : ℓ.boxHalfRegion P X ⊆ ℓ.Ω (P.oldOrder n) := fun x hx ↦ by
  by_contra h
  exact notMem_oldNbhd_of_mem_boxHalfRegion hx (hX.sdiff_Ω_oldOrder_subset (mem_sdiff.2
    ⟨hX.oldNbhd_subset_unionSites le_rfl hX.oldOrder_lt (by norm_num) (boxHalfRegion_subset hx),
      h⟩))

include hX in
/-- The region of the test lies in the support `Y_h ∩ W⁺` of `U_{h,1/2}`. -/
theorem boxHalfRegion_subset_boxHalfSites : ℓ.boxHalfRegion P X ⊆ ℓ.boxHalfSites P X :=
  fun x hx ↦ mem_inter.2 ⟨oldNbhd_mono (by norm_num) (boxHalfRegion_subset hx),
    ℓ.support_subset_supportPlus (ℓ.Ω_one_subset_support
      (hX.isActive.one_le_oldOrder.trans (P.oldOrder_le n))
      (ℓ.toDomainSeq.Ω_anti hX.isActive.one_le_oldOrder (hX.boxHalfRegion_subset_Ω hx)))⟩

end IsSmallOld

end Half

/-! ### The configurations of the box of a component -/

section Box

variable (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G)

/-- **`U^r_0` of the box of `X` is defined at the field `V_n`** (Core, `def:box-background`(iii)):
`CubeTestParams.IsBoxDefined` for the region `Z = X`, the box `Λ = Λ_X`, the isometry `r` the
signed permutation `R` of the axes, and the number `s` of the critical set. -/
abbrev IsBoxDefinedAt (R : SignedPerm (Fin 4)) (s : ℝ) (V : GField G (C.cellNum n)) : Prop :=
  𝔫.cubeTest.IsBoxDefined 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) V

/-- **`U^r_0` of the box of `X` is a Borel function of the field `V_n` where it is defined**
(`CubeTestParams.IsBoxMinimiserMeasurable` for `Z = X`, `Λ = Λ_X`). -/
abbrev IsBoxMinimiserMeasurableAt (R : SignedPerm (Fin 4)) (s : ℝ) : Prop :=
  𝔫.cubeTest.IsBoxMinimiserMeasurable 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R)

/-- **The test function `χ_{n,Λ}` of the box of `X`** (Core, `def:box-background`(i)):
`CubeTestParams.boxTestFactor` for the region `Z = X`, the box `Λ = Λ_X`, the plaquettes of
`X \ Ω_n`, the softness `κ_s` and the threshold `ε_n` (as the real number `(ε_n).toReal`); a
function of the field `V_n`. -/
abbrev boxTestFactorAt (V : GField G (C.cellNum n)) : ℝ :=
  𝔫.cubeTest.boxTestFactor 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X) 𝔫.κs (𝔫.ε n).toReal
    ((C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω n) V

/-- **The configuration `U^r_0` of the box of `X`** (Core, `def:box-background`(iii)):
`CubeTestParams.boxMinimiser` for the region `Z = X`, the box `Λ = Λ_X`, the isometry `r` the
signed permutation `R` of the axes, and the number `s` of the critical set; a function of the
field `V_n`. -/
abbrev boxMinimiserAt (R : SignedPerm (Fin 4)) (s : ℝ) (V : GField G (C.cellNum n)) :
    SupportField G ((C.pi n ℓ.ord_le).unionSites X) :=
  𝔫.cubeTest.boxMinimiser 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) V

/-- **The hypotheses under which the factor of the box of `X` is a Borel function** of the data:
`U_{n,X}` is continuous where it is defined (`IsFreeMinimiserContinuous`, for `χ_{n,Λ}`; the parent
it shares with the hypotheses `Label.IsBoxWeightMeasurable` of the weight and the measure of the box
at the same `r`), and `U^r_0` is a
Borel function of the field where it is defined (`IsBoxMinimiserMeasurableAt`). -/
structure IsBoxMeasurable (R : SignedPerm (Fin 4)) (s : ℝ) : Prop extends
    𝔫.cubeTest.IsFreeMinimiserContinuous 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) where
  /-- `U^r_0` is a Borel function of the field where it is defined. -/
  boxMinimiserMeasurable : ℓ.IsBoxMinimiserMeasurableAt P X 𝔫 R s

variable {P X 𝔫} in
/-- **`χ_{n,Λ}` of the box of `X` is a Borel function of the field `V_n`**, where `U_{n,X}` is
continuous where it is defined (`CubeTestParams.measurable_boxTestFactor`). -/
theorem measurable_boxTestFactorAt
    (h : 𝔫.cubeTest.IsFreeMinimiserContinuous 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)) :
    Measurable (ℓ.boxTestFactorAt P X 𝔫) :=
  CubeTestParams.measurable_boxTestFactor _ h

end Box

end Label

end WilsonLoop

end CoreLean
