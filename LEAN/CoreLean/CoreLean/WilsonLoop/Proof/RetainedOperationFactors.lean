module

public import CoreLean.WilsonLoop.Core.OperationFactorLocality
public import CoreLean.WilsonLoop.Core.SeparatedLabels
public import CoreLean.WilsonLoop.Proof.DensityWithFluct
public import CoreLean.WilsonLoop.Proof.HistoryJointLaw
import CoreLean.WilsonLoop.Core.LabelGaugeGroup
import CoreLean.WilsonLoop.Core.OldRegionDistance
import CoreLean.WilsonLoop.Core.StepFactorsTreated
import CoreLean.WilsonLoop.Core.StepState
import CoreLean.WilsonLoop.Core.TreatedLabelLocality
import CoreLean.WilsonLoop.Proof.PendingReading

/-!
# The factors of the operation are functions of the retained state

The products `Π^Θ_X` and `P_X` of the operation `𝐑` of the Core (`eq:operation-factors`) are formed
with the data `V_j` of the label and the outer variables `A'_j` of the steps.  A term of a density
retains the live data of its label (`Label.liveData`) and the outer variables on the outer bonds
(`Label.outerFluct`).  This file shows that the products, and the factor
`∏_{X ∈ 𝒳} Π^Θ_X ∏_{X ∈ S \ 𝒳} (1 - P_X)` of the term `τ_{t,𝒳}` of `lem:r-decomposition`, read
nothing else: each is one function of the label and of these retained fields, the same for all the
terms with this label.

* **The data.**  The products read the data on the bonds `𝖣_X` of the component
  (`Label.IsSmallOld.dependsOnBonds_operationProduct`), where the data are live.
* **The outer variables.**  They enter through the test `χ^{(j)}_cpl` of
  `def:preparatory-tests`(iv), on bonds with both ends in `Z_{j+1} ∩ X`.  Such a bond is not within
  `Λ_{j+1}`, and it meets no relic region of the order `j + 1`, since the relic regions in `X` have
  orders of at most `h ≤ j` (`Label.IsSmallOld.relic_scale_le_oldOrder`).  So the cut to the outer
  bonds keeps it.

## Main definitions

* `Label.ReadsRetained`: a family of functions of the stages which reads the data on `𝖣_X` and the
  outer variables through `χ^{(j)}_cpl`.
* `Label.operationFactor`, `Label.rDecompositionWeight`: the products of the operation and the
  factor of `τ_{t,𝒳}` as functions of the label, the data and the outer variables.

## Main statements

* `Label.IsSmallOld.stageOuterTest_outerFluct`: `χ^{(j)}_cpl` is the same at the cut variables.
* `Label.IsSmallOld.operationGaugeProduct_eq_of_retained`,
  `Label.IsSmallOld.operationAverageProduct_eq_of_retained`: `Π^Θ_X` and `P_X` are the same at two
  fields with the same live data and the same cut outer variables.
* `Label.measurable_rDecompositionWeight`, `Label.exists_abs_rDecompositionWeight_le`: the factor
  of `τ_{t,𝒳}` is Borel and bounded.
* `CoreTerm.operationFactor_eq_label`, `CoreTerm.rDecompositionWeight_eq_label`: on the fields of a
  term they are the functions of the label at the retained fields of the term.
* `CoreTerm.operationFactor_eq_of_retained`, `CoreTerm.rDecompositionWeight_eq_of_retained`: so they
  are the same for two terms with one label at fields with the same retained fields.

## Implementation notes

The statements on a label assume that its relic regions are isolated (`Label.IsolatedRelics`), which
the Core does not state.  The label of a term carries its formation, and a formed label has isolated
relic regions (`Label.Formation.isolatedRelics`), so the statements on terms do not assume it.

`CoreTerm.operationFactor` is `0` if the product is not a Borel function on the fields of the term,
which could differ for two terms with one label.  So the statements on terms assume
`Label.IsBoxMeasurable`, a property of the label (`Label.IsBoxWeightMeasurable.isBoxMeasurable`).

## References

* Core, `def:preparatory-tests`(iv), `def:r-operation`(i), (ii), `eq:operation-factors`,
  `lem:r-decomposition`, `def:component-measure`, `thm:r-operation`(iii), (iv), (v).
-/

@[expose] public section

open Finset MeasureTheory

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N}

namespace Label

variable {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

/-! ### The bonds of the test of the outer variables -/

/-- **A point of `X` within one layer of cubes of `𝗋_{j+1}` of the complement of `Ω_{j+1}` lies in
`W_j^{∼9}`** (Core, `def:treated-components`, `lem:preparatory-geometry`), for a small and old
component `X` and `h ≤ j < n`: the part of `X` off `Ω_{j+1}` is `W_j^{∼8}`. -/
theorem IsSmallOld.mem_oldNbhd_nine_of_notMem_shrinkSites
    (hX : ℓ.IsSmallOld P.toOperationParams X) {j : ℕ} (hhj : P.oldOrder n ≤ j) (hj : j < n)
    {x : Site C.size} (hxX : x ∈ (C.pi n ℓ.ord_le).unionSites X)
    (hxΩ : x ∉ (C.r (j + 1) (hj.trans_le ℓ.ord_le)).shrinkSites (ℓ.Ω (j + 1)) 1) :
    x ∈ ℓ.oldNbhd X j 9 := by
  by_cases hΩ : x ∈ ℓ.Ω (j + 1)
  · refine (mem_sdiff.1 (hX.S_inter_subset_oldNbhd_sdiff hhj hj ?_)).1
    rw [hX.S_inter j hhj hj]
    exact mem_inter.2 ⟨hxX, mem_sdiff.2 ⟨hΩ, hxΩ⟩⟩
  · exact oldNbhd_mono (by norm_num) (hX.sdiff_Ω j hhj hj ▸ mem_sdiff.2 ⟨hxX, hΩ⟩)

/-- **Both ends of a bond of the test `χ^{(j)}_cpl` lie in `Z_{j+1} ∩ X`** (Core,
`def:preparatory-tests`(iv)), for a small and old component `X` and `h ≤ j < n`: the cube of the
test lies in `W_j^{∼9}`, and `Z_{j+1} ∩ X = W_j^{∼10}`. -/
theorem IsSmallOld.ends_mem_Z_inter_of_mem_deviationBonds
    (hX : ℓ.IsSmallOld P.toOperationParams X) {j : ℕ} (hhj : P.oldOrder n ≤ j) (hj : j < n)
    {c : (C.s (j + 1) (hj.trans_le ℓ.ord_le)).Idx}
    (hc : c ∈ (C.s (j + 1) (hj.trans_le ℓ.ord_le)).inner ((C.pi n ℓ.ord_le).unionSites X ∩
      (ℓ.Ω (j + 1) \ (C.r (j + 1) (hj.trans_le ℓ.ord_le)).shrinkSites (ℓ.Ω (j + 1)) 1)))
    {b : Fin 4 × Site (C.cellNum j)} (hb : b ∈ deviationBonds j (hj.trans_le ℓ.ord_le) c) :
    (C.cells j (hj.trans_le ℓ.ord_le).le).centre b.2 ∈
        ℓ.Z (j + 1) ∩ (C.pi n ℓ.ord_le).unionSites X ∧
      (C.cells j (hj.trans_le ℓ.ord_le).le).centre (b.2 + unit _ b.1) ∈
        ℓ.Z (j + 1) ∩ (C.pi n ℓ.ord_le).unionSites X := by
  have hk : j + 1 ≤ C.k := hj.trans_le ℓ.ord_le
  obtain ⟨hcX, hcΩ⟩ := mem_inter.1 (mem_inner.1 hc (centre_mem_sites c))
  have h9 := hX.mem_oldNbhd_nine_of_notMem_shrinkSites hhj hj hcX (mem_sdiff.1 hcΩ).2
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 (deviationBonds_subset_bondsWithin c hb)
  have key {y : Site C.size} (hy : y ∈ cubeSupport C (j + 1) hk c 4) :
      y ∈ ℓ.Z (j + 1) ∩ (C.pi n ℓ.ord_le).unionSites X := by
    rw [hX.Z_inter j hhj hj]
    refine mem_oldNbhd_succ_of_dinf_le hj h9 ?_
    have hy' := CubeSystem.mem_cubeSupport_iff.1 hy
    rw [Blocks.dinf_comm] at hy'
    -- `s/2 + 4 m < 3 s ≤ r`, for the sides `s = L m`, `m` and `r ≥ L s` of the cubes
    have hr := C.r_side hk
    have hs := C.mul_s_side_le_r_side hk
    have hm := C.s_side_eq_mul_m_side hk
    have hs₃ := Nat.mul_le_mul_right (C.s (j + 1) hk).side C.three_le_L
    have hm₃ := Nat.mul_le_mul_right (C.m (j + 1) hk).side C.three_le_L
    have := (C.s (j + 1) hk).side_pos
    omega
  exact ⟨key h₁, key h₂⟩

/-- **The cut to the outer bonds of the label keeps the outer variable at the bonds of the test
`χ^{(j)}_cpl`** (Core, `def:preparatory-tests`(iv), `thm:r-operation`(v)), for a small and old
component of a label with isolated relic regions and `h ≤ j < n`. -/
theorem IsSmallOld.latticeForm_outerFluct_of_mem_deviationBonds
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hℓ : ℓ.IsolatedRelics) {j : ℕ}
    (hhj : P.oldOrder n ≤ j) (hj : j < n) {c : (C.s (j + 1) (hj.trans_le ℓ.ord_le)).Idx}
    (hc : c ∈ (C.s (j + 1) (hj.trans_le ℓ.ord_le)).inner ((C.pi n ℓ.ord_le).unionSites X ∩
      (ℓ.Ω (j + 1) \ (C.r (j + 1) (hj.trans_le ℓ.ord_le)).shrinkSites (ℓ.Ω (j + 1)) 1)))
    {b : Fin 4 × Site (C.cellNum j)} (hb : b ∈ deviationBonds j (hj.trans_le ℓ.ord_le) c)
    (A : ScaleForms N C.size) :
    C.latticeForm (ℓ.outerFluct A) j b.1 b.2 = C.latticeForm A j b.1 b.2 := by
  have hk := (hj.trans_le ℓ.ord_le).le
  obtain ⟨h₁, h₂⟩ := hX.ends_mem_Z_inter_of_mem_deviationBonds hhj hj hc hb
  have hend : (C.cells j hk).centre b.2 + C.L ^ (j + 1 - 1) • unit _ b.1 =
      (C.cells j hk).centre (b.2 + unit _ b.1) := by
    have h := centre_add_unit_eq (C.cells j hk) b.2 b.1
    rw [C.cells_side] at h
    exact h.symm
  have hrel {r : ℕ × Finset (Site C.size)} (hr : r ∈ ℓ.relicsAt (j + 1)) {x : Site C.size}
      (hxr : x ∈ r.2) : x ∉ (C.pi n ℓ.ord_le).unionSites X := fun hxX ↦ by
    obtain ⟨hr, hrj⟩ := mem_relicsAt.1 hr
    have := hX.relic_scale_le_oldOrder hℓ hr
      (hX.relic_subset_unionSites_of_mem_siteNbhd hr (mem_siteNbhd.2 ⟨x, hxr, by simp⟩) hxX)
    omega
  rw [Scales.latticeForm_apply hk, Scales.latticeForm_apply hk]
  refine IsOuterBond.outerFluct_apply
    ⟨⟨by omega, hj⟩, fun h ↦ mem_compl.1 (mem_inter.1 h₁).1 h.1, ?_⟩ A
  rw [hend]
  rintro ⟨r, hr, hx | hx⟩
  exacts [hrel hr hx (mem_inter.1 h₁).2, hrel hr hx (mem_inter.1 h₂).2]

/-- **The test `χ^{(j)}_cpl` of the outer variables is the same after the cut to the outer bonds of
the label** (Core, `def:preparatory-tests`(iv), `thm:r-operation`(v)), for a small and old component
of a label with isolated relic regions and `h ≤ j < n`. -/
theorem IsSmallOld.stageOuterTest_outerFluct (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hℓ : ℓ.IsolatedRelics) (𝔫 : StageNumbers C G) {j : ℕ} (hhj : P.oldOrder n ≤ j) (hj : j < n)
    (A : ScaleForms N C.size) :
    ℓ.stageOuterTest X 𝔫 j hj (C.latticeForm (ℓ.outerFluct A) j) =
      ℓ.stageOuterTest X 𝔫 j hj (C.latticeForm A j) := by
  classical
  refine prod_congr rfl fun c hc ↦ if_congr (forall₂_congr fun b hb ↦ ?_) rfl rfl
  rw [hX.latticeForm_outerFluct_of_mem_deviationBonds hℓ hhj hj hc (mem_inter.1 hb).1]

/-! ### The products at two retained states -/

variable [CompactSpace G.carrier]

section Products

variable {𝔫 : StageNumbers C G}

variable (ℓ P X 𝔫) in
/-- **A family of functions of the stages which reads the retained fields**: each function is Borel,
it reads the data on the bonds `𝖣_X` of the component only, and the outer variable through the test
`χ^{(j)}_cpl` only.  The functions of the stages in `Π^Θ_X` and `P_X` are such families (Core,
`def:preparatory-tests`, `def:r-operation`(i)). -/
structure ReadsRetained (F : (m : ℕ) → P.oldOrder n + m < n → Data G C.toScales →
    Form1 N (C.cellNum (P.oldOrder n + m)) → ℝ) : Prop where
  /-- The functions are Borel. -/
  measurable : ∀ m hm, Measurable fun p : Data G C.toScales ×
    Form1 N (C.cellNum (P.oldOrder n + m)) ↦ F m hm p.1 p.2
  /-- They read the data on `𝖣_X` only. -/
  dependsOnBonds : ∀ m hm A, Data.DependsOnBonds (fun W ↦ F m hm W A) (ℓ.dataBonds X)
  /-- They read the outer variable through `χ^{(h+m)}_cpl` only. -/
  congr_outer : ∀ m hm W A A', ℓ.stageOuterTest X 𝔫 (P.oldOrder n + m) hm A =
    ℓ.stageOuterTest X 𝔫 (P.oldOrder n + m) hm A' → F m hm W A = F m hm W A'

namespace IsSmallOld

variable (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)

/-- The functions `𝗀_{h+m} ψ_{h+m}` of the stages in `Π^Θ_X` read the retained fields (Core,
`eq:operation-factors`). -/
theorem readsRetained_stageWeight : ℓ.ReadsRetained P X 𝔫 (hX.stageWeight hL 𝔫) where
  measurable := hX.measurable_stageWeight hL 𝔫
  dependsOnBonds := hX.dependsOnBonds_stageWeight hL 𝔫
  congr_outer m hm W A A' h := by simp only [stageWeight, stageTestFactor, h]

/-- The functions `θ̄_{h+m}` of the stages in `P_X` read the retained fields (Core,
`eq:operation-factors`). -/
theorem readsRetained_stageGaugeAverage :
    ℓ.ReadsRetained P X 𝔫 (hX.stageGaugeAverage hL 𝔫) where
  measurable := hX.measurable_stageGaugeAverage hL 𝔫
  dependsOnBonds := hX.dependsOnBonds_stageGaugeAverage hL 𝔫
  congr_outer m hm W A A' h := by
    simp only [stageGaugeAverage, stageWeight, stageTestFactor, h]

/-- **A product of the operation at a small and old component is a function of the live data of the
label and of the outer variables on its outer bonds** (Core, `def:r-operation`(i),
`eq:operation-factors`), for a label with isolated relic regions, if its functions of the stages
read the retained fields. -/
theorem operationProduct_eq_of_retained (hℓ : ℓ.IsolatedRelics)
    {F : (m : ℕ) → P.oldOrder n + m < n → Data G C.toScales →
      Form1 N (C.cellNum (P.oldOrder n + m)) → ℝ} (hF : ℓ.ReadsRetained P X 𝔫 F)
    (R : SignedPerm (Fin 4)) (s : ℝ) {V V' : Data G C.toScales} {A A' : ScaleForms N C.size}
    (hV : ℓ.liveData V = ℓ.liveData V') (hA : ℓ.outerFluct A = ℓ.outerFluct A') :
    hX.operationProduct hL 𝔫 F R s V (C.latticeForm A) =
      hX.operationProduct hL 𝔫 F R s V' (C.latticeForm A') := by
  refine (hX.dependsOnBonds_operationProduct hL 𝔫 hF.dependsOnBonds R s _
    ((liveData_eq_iff.1 hV).mono dataBonds_subset_termDataBonds)).trans ?_
  unfold operationProduct
  refine congrArg (· * _) (congrArg (_ * ·) (prod_congr rfl fun m _ ↦
    congrArg (_ * ·) (hF.congr_outer m _ _ _ _ ?_)))
  have hm := hX.isActive.oldOrder_add_lt m.2
  rw [← hX.stageOuterTest_outerFluct hℓ 𝔫 (Nat.le_add_right _ _) hm A, hA,
    hX.stageOuterTest_outerFluct hℓ 𝔫 (Nat.le_add_right _ _) hm A']

/-- **`Π^Θ_X` is a function of the live data of the label and of the outer variables on its outer
bonds** (Core, `eq:operation-factors`), for a label with isolated relic regions. -/
theorem operationGaugeProduct_eq_of_retained (hℓ : ℓ.IsolatedRelics) (R : SignedPerm (Fin 4))
    (s : ℝ) {V V' : Data G C.toScales} {A A' : ScaleForms N C.size}
    (hV : ℓ.liveData V = ℓ.liveData V') (hA : ℓ.outerFluct A = ℓ.outerFluct A') :
    hX.operationGaugeProduct hL 𝔫 R s V (C.latticeForm A) =
      hX.operationGaugeProduct hL 𝔫 R s V' (C.latticeForm A') :=
  hX.operationProduct_eq_of_retained hL hℓ (hX.readsRetained_stageWeight hL) R s hV hA

/-- **`P_X` is a function of the live data of the label and of the outer variables on its outer
bonds** (Core, `eq:operation-factors`), for a label with isolated relic regions. -/
theorem operationAverageProduct_eq_of_retained (hℓ : ℓ.IsolatedRelics) (R : SignedPerm (Fin 4))
    (s : ℝ) {V V' : Data G C.toScales} {A A' : ScaleForms N C.size}
    (hV : ℓ.liveData V = ℓ.liveData V') (hA : ℓ.outerFluct A = ℓ.outerFluct A') :
    hX.operationAverageProduct hL 𝔫 R s V (C.latticeForm A) =
      hX.operationAverageProduct hL 𝔫 R s V' (C.latticeForm A') :=
  hX.operationProduct_eq_of_retained hL hℓ (hX.readsRetained_stageGaugeAverage hL) R s hV hA

end IsSmallOld

end Products

/-! ### The factors as functions of the label and of the retained fields -/

variable (ℓ P) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

section Factor

variable (F : (X : Finset (C.pi n ℓ.ord_le).Idx) → ℓ.IsSmallOld P.toOperationParams X →
  (m : ℕ) → P.oldOrder n + m < n → Data G C.toScales → Form1 N (C.cellNum (P.oldOrder n + m)) → ℝ)

open Classical in
/-- **The product of the operation of a set `X` of cubes as a function of the label, the data and
the outer variables** (Core, `def:r-operation`(i), `eq:operation-factors`):
`χ^{(0)}_X ∏_{m<N} φ_m F_m · φ_Λ` (`Label.IsSmallOld.operationProduct`) for a small and old
component `X`, and `0` otherwise.  On the fields of a term it is `CoreTerm.operationFactor`
(`CoreTerm.operationFactor_eq_label`). -/
def operationFactor (X : Finset (C.pi n ℓ.ord_le).Idx) (R : SignedPerm (Fin 4)) (s : ℝ)
    (V : Data G C.toScales) (A : ScaleForms N C.size) : ℝ :=
  if hX : ℓ.IsSmallOld P.toOperationParams X then
    hX.operationProduct hL 𝔫 (F X hX) R s V (C.latticeForm A)
  else 0

variable {ℓ P 𝔫 F} {R : SignedPerm (Fin 4)} {s : ℝ}

/-- At a small and old component the function is the product of the operation. -/
theorem operationFactor_of_isSmallOld (hX : ℓ.IsSmallOld P.toOperationParams X)
    (V : Data G C.toScales) (A : ScaleForms N C.size) :
    ℓ.operationFactor P hL 𝔫 F X R s V A =
      hX.operationProduct hL 𝔫 (F X hX) R s V (C.latticeForm A) :=
  dite_eq_left hX

/-- At a set of cubes which is not small and old the function is `0`. -/
theorem operationFactor_of_not_isSmallOld (hX : ¬ℓ.IsSmallOld P.toOperationParams X)
    (V : Data G C.toScales) (A : ScaleForms N C.size) :
    ℓ.operationFactor P hL 𝔫 F X R s V A = 0 :=
  dite_eq_right hX

/-- The product of the operation is a Borel function of the data and the outer variables, if the
functions of the stages are and under the hypotheses `IsBoxMeasurable` of the factor of the box. -/
theorem measurable_operationFactor (hF : ∀ hX, ℓ.ReadsRetained P X 𝔫 (F X hX))
    (H : ℓ.IsSmallOld P.toOperationParams X → ℓ.IsBoxMeasurable P X 𝔫 R s) :
    Measurable fun p : Data G C.toScales × ScaleForms N C.size ↦
      ℓ.operationFactor P hL 𝔫 F X R s p.1 p.2 := by
  by_cases hX : ℓ.IsSmallOld P.toOperationParams X
  · have h := (hX.measurable_operationProduct hL 𝔫 (hF hX).measurable (H hX)).comp
      (measurable_fst.prodMk (C.measurable_latticeForm.comp measurable_snd) :
        Measurable fun p : Data G C.toScales × ScaleForms N C.size ↦ (p.1, C.latticeForm p.2))
    simp only [operationFactor_of_isSmallOld hL hX]
    exact h
  · simp only [operationFactor_of_not_isSmallOld hL hX, measurable_const]

/-- **The product of the operation reads the live data and the outer variables on the outer bonds
only** (Core, `eq:operation-factors`), for a label with isolated relic regions. -/
theorem operationFactor_eq_of_retained (hℓ : ℓ.IsolatedRelics)
    (hF : ∀ hX, ℓ.ReadsRetained P X 𝔫 (F X hX)) {V V' : Data G C.toScales}
    {A A' : ScaleForms N C.size} (hV : ℓ.liveData V = ℓ.liveData V')
    (hA : ℓ.outerFluct A = ℓ.outerFluct A') :
    ℓ.operationFactor P hL 𝔫 F X R s V A = ℓ.operationFactor P hL 𝔫 F X R s V' A' := by
  by_cases hX : ℓ.IsSmallOld P.toOperationParams X
  · simpa only [operationFactor_of_isSmallOld hL hX] using
      hX.operationProduct_eq_of_retained hL hℓ (hF hX) R s hV hA
  · simp only [operationFactor_of_not_isSmallOld hL hX]

end Factor

variable (r : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
  (S 𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx))

/-- **The factor of `τ_{t,𝒳}` as a function of the label, the data and the outer variables** (Core,
`def:r-operation`(ii), `lem:r-decomposition`): `∏_{X ∈ 𝒳} Π^Θ_X ∏_{X ∈ S \ 𝒳} (1 - P_X)`, for the
set `S` of the components which the operation may treat.  On the fields of a term it is
`CoreTerm.rDecompositionWeight` (`CoreTerm.rDecompositionWeight_eq_label`). -/
def rDecompositionWeight (V : Data G C.toScales) (A : ScaleForms N C.size) : ℝ :=
  (∏ X ∈ 𝒳, ℓ.operationFactor P hL 𝔫 (fun _ hX ↦ hX.stageWeight hL 𝔫) X (r X) s V A) *
    ∏ X ∈ S \ 𝒳,
      (1 - ℓ.operationFactor P hL 𝔫 (fun _ hX ↦ hX.stageGaugeAverage hL 𝔫) X (r X) s V A)

/-- **The factor of `τ_{t,𝒳}` is bounded, uniformly in the data and the outer variables** (Core,
`def:r-operation`(ii), `lem:r-decomposition`): `Π^Θ_X` is bounded by the gauge fixings
(`Label.IsSmallOld.operationGaugeProduct_le`) and `1 - P_X ∈ [0, 1]`. -/
theorem exists_abs_rDecompositionWeight_le :
    ∃ b, ∀ V A, |ℓ.rDecompositionWeight P hL 𝔫 r s S 𝒳 V A| ≤ b := by
  have hΘ (X : Finset (C.pi n ℓ.ord_le).Idx) : ∃ b, ∀ V A,
      |ℓ.operationFactor P hL 𝔫 (fun _ hX ↦ hX.stageWeight hL 𝔫) X (r X) s V A| ≤ b := by
    by_cases hX : ℓ.IsSmallOld P.toOperationParams X
    · refine ⟨∏ m : Fin P.depth, ℓ.stageGaugeFixingBound P.toOperationParams X 𝔫
        (P.oldOrder n + m) (hX.isActive.oldOrder_add_lt m.2), fun V A ↦ ?_⟩
      rw [operationFactor_of_isSmallOld hL hX]
      exact (abs_of_nonneg (hX.operationGaugeProduct_nonneg hL 𝔫 (r X) s V _)).trans_le
        (hX.operationGaugeProduct_le hL 𝔫 (r X) s V _)
    · exact ⟨0, fun V A ↦ by rw [operationFactor_of_not_isSmallOld hL hX, abs_zero]⟩
  have hP (X : Finset (C.pi n ℓ.ord_le).Idx) (V : Data G C.toScales) (A : ScaleForms N C.size) :
      |1 - ℓ.operationFactor P hL 𝔫 (fun _ hX ↦ hX.stageGaugeAverage hL 𝔫) X (r X) s V A| ≤ 1 := by
    by_cases hX : ℓ.IsSmallOld P.toOperationParams X
    · rw [operationFactor_of_isSmallOld hL hX]
      obtain ⟨h₀, h₁⟩ := Set.Icc.mem_iff_one_sub_mem.1
        (hX.operationAverageProduct_mem_Icc hL 𝔫 (r X) s V (C.latticeForm A))
      exact abs_le.2 ⟨(neg_nonpos.2 zero_le_one).trans h₀, h₁⟩
    · rw [operationFactor_of_not_isSmallOld hL hX, sub_zero, abs_one]
  choose b hb using hΘ
  refine ⟨∏ X ∈ 𝒳, b X, fun V A ↦ ?_⟩
  rw [rDecompositionWeight, abs_mul, abs_prod, abs_prod]
  exact (mul_le_of_le_one_right (prod_nonneg fun _ _ ↦ abs_nonneg _)
    (prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun X _ ↦ hP X V A)).trans
      (prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun X _ ↦ hb X V A)

variable {ℓ P 𝔫 r s S 𝒳}

/-- The factor of `τ_{t,𝒳}` is a Borel function of the data and the outer variables, under the
hypotheses `IsBoxMeasurable` of the boxes of its small and old components. -/
theorem measurable_rDecompositionWeight
    (H : ∀ X ∈ 𝒳 ∪ S, ℓ.IsSmallOld P.toOperationParams X → ℓ.IsBoxMeasurable P X 𝔫 (r X) s) :
    Measurable fun p : Data G C.toScales × ScaleForms N C.size ↦
      ℓ.rDecompositionWeight P hL 𝔫 r s S 𝒳 p.1 p.2 :=
  (Finset.measurable_fun_prod _ fun X hX ↦ measurable_operationFactor hL
    (fun h ↦ h.readsRetained_stageWeight hL) (H X (mem_union_left _ hX))).mul
  (Finset.measurable_fun_prod _ fun X hX ↦ measurable_const.sub (measurable_operationFactor hL
    (fun h ↦ h.readsRetained_stageGaugeAverage hL) (H X (mem_union_right _ (mem_sdiff.1 hX).1))))

end Label

/-! ### The factors on the fields of a term -/

namespace CoreTerm

variable [CompactSpace G.carrier] {P : ROperationParams} (hL : 28 ≤ C.L) {𝔫 : StageNumbers C G}

section OneTerm

variable {t : CoreTerm C G n}

/-- **A product of the operation on the fields of a term is the function `Label.operationFactor` of
its label, at the live data and the outer variables on the outer bonds** (Core,
`def:r-operation`(i), `eq:operation-factors`), if the functions of the stages read the retained
fields and under the
hypotheses `IsBoxMeasurable` of the factor of the box. -/
theorem operationFactor_eq_label
    {F : (X : Finset (C.pi n t.label.ord_le).Idx) → t.label.IsSmallOld P.toOperationParams X →
      (m : ℕ) → P.oldOrder n + m < n → Data G C.toScales →
        Form1 N (C.cellNum (P.oldOrder n + m)) → ℝ}
    {X : Finset (C.pi n t.label.ord_le).Idx} {R : SignedPerm (Fin 4)} {s : ℝ}
    (hF : ∀ hX, t.label.ReadsRetained P X 𝔫 (F X hX))
    (H : t.label.IsSmallOld P.toOperationParams X → t.label.IsBoxMeasurable P X 𝔫 R s)
    (x : t.Field) :
    t.operationFactor P hL 𝔫 F X R s x = t.label.operationFactor P hL 𝔫 F X R s
      (t.label.liveData (t.data x)) (t.label.outerFluct (t.fluct x)) := by
  have hlive : t.label.liveData (t.data x) = t.label.liveData (t.label.liveData (t.data x)) :=
    Label.liveData_eq_iff.2 fun _ hb ↦ (Label.liveData_apply_of_mem _ hb).symm
  have hcut : t.label.outerFluct (t.fluct x) =
      t.label.outerFluct (t.label.outerFluct (t.fluct x)) :=
    (t.label.outerFluct_outerFluct _).symm
  rw [← Label.operationFactor_eq_of_retained hL t.formation.isolatedRelics hF hlive hcut]
  by_cases hX : t.label.IsSmallOld P.toOperationParams X
  · rw [t.operationFactor_eq P hL 𝔫 F hX (hF hX).measurable (H hX),
      Label.operationFactor_of_isSmallOld hL hX, outerVariables_eq_latticeForm]
  · rw [t.operationFactor_of_not_isSmallOld P hL 𝔫 F hX,
      Label.operationFactor_of_not_isSmallOld hL hX, Pi.zero_apply]

/-- **The factor of `τ_{t,𝒳}` is the function `Label.rDecompositionWeight` of the label, at the live
data and the outer variables on the outer bonds** (Core, `def:r-operation`(ii),
`lem:r-decomposition`), under the hypotheses `IsBoxMeasurable` of the boxes. -/
theorem rDecompositionWeight_eq_label
    {r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
    {S 𝒳 : Finset (Finset (C.pi n t.label.ord_le).Idx)}
    (H : ∀ X ∈ 𝒳 ∪ S, t.label.IsSmallOld P.toOperationParams X →
      t.label.IsBoxMeasurable P X 𝔫 (r X) s) (x : t.Field) :
    t.rDecompositionWeight P hL 𝔫 r s S 𝒳 x = t.label.rDecompositionWeight P hL 𝔫 r s S 𝒳
      (t.label.liveData (t.data x)) (t.label.outerFluct (t.fluct x)) :=
  congrArg₂ (· * ·)
    (prod_congr rfl fun X hX ↦ operationFactor_eq_label hL
      (fun h ↦ h.readsRetained_stageWeight hL) (H X (mem_union_left _ hX)) x)
    (prod_congr rfl fun X hX ↦ congrArg (1 - ·) (operationFactor_eq_label hL
      (fun h ↦ h.readsRetained_stageGaugeAverage hL)
      (H X (mem_union_right _ (mem_sdiff.1 hX).1)) x))

end OneTerm

section TwoTerms

variable {t t' : CoreTerm C G n} (h : t.label = t'.label) {x : t.Field} {x' : t'.Field}
  (hV : t.label.liveData (t.data x) = t'.label.liveData (t'.data x'))
  (hA : t.label.outerFluct (t.fluct x) = t'.label.outerFluct (t'.fluct x'))
include h hV hA

/-- **A product of the operation is the same on two terms with one label**, at fields with the same
live data and the same outer variables on the outer bonds (Core, `def:r-operation`(i),
`eq:operation-factors`).  The functions `F` of the stages are given for every label; they read the
retained fields, and the factor of the box is Borel (`IsBoxMeasurable`), at the common label. -/
theorem operationFactor_eq_of_retained
    {F : (ℓ : Label C n) → (X : Finset (C.pi n ℓ.ord_le).Idx) →
      ℓ.IsSmallOld P.toOperationParams X → (m : ℕ) → P.oldOrder n + m < n → Data G C.toScales →
        Form1 N (C.cellNum (P.oldOrder n + m)) → ℝ}
    {X : Finset (C.pi n t.label.ord_le).Idx} {R : SignedPerm (Fin 4)} {s : ℝ}
    (hF : ∀ hX, t.label.ReadsRetained P X 𝔫 (F t.label X hX))
    (H : t.label.IsSmallOld P.toOperationParams X → t.label.IsBoxMeasurable P X 𝔫 R s) :
    t.operationFactor P hL 𝔫 (F t.label) X R s x =
      t'.operationFactor P hL 𝔫 (F t'.label) X R s x' := by
  rw [operationFactor_eq_label hL hF H,
    operationFactor_eq_label hL (by rw [← h]; exact hF) (by rw [← h]; exact H), hV, hA, h]

/-- **The factor of `τ_{t,𝒳}` is the same on two terms with one label**, at fields with the same
live data and the same outer variables on the outer bonds (Core, `def:r-operation`(ii),
`lem:r-decomposition`), under the hypotheses `IsBoxMeasurable` of the boxes at the common label. -/
theorem rDecompositionWeight_eq_of_retained
    {r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
    {S 𝒳 : Finset (Finset (C.pi n t.label.ord_le).Idx)}
    (H : ∀ X ∈ 𝒳 ∪ S, t.label.IsSmallOld P.toOperationParams X →
      t.label.IsBoxMeasurable P X 𝔫 (r X) s) :
    t.rDecompositionWeight P hL 𝔫 r s S 𝒳 x = t'.rDecompositionWeight P hL 𝔫 r s S 𝒳 x' := by
  rw [rDecompositionWeight_eq_label hL H,
    rDecompositionWeight_eq_label hL (by rw [← h]; exact H), hV, hA, h]

end TwoTerms

end CoreTerm

end CoreLean.WilsonLoop
