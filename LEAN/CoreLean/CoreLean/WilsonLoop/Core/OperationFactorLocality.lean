module

public import CoreLean.WilsonLoop.Core.ComponentNearData
public import CoreLean.WilsonLoop.Core.OperationLocality

/-!
# The factor `Π^Θ_X` of a component is a function of the fields near it

The operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:r-operation`,
`thm:r-operation`(v)) integrates over the old fields of a small and old component `X`, with the
factor `Π^Θ_X` of `eq:operation-factors` in the integrand.  The factors of a component are
"functions of the fields of the component" (the remark after `def:preparatory-tests`): for a term
whose state is local on the fibres and component by component
(`DensityTerm.ComponentForm.StateLocal`, `DensityTerm.ComponentForm.ComponentLocal`) this file
shows that `Π^Θ_X` is a Borel function of the old fields near `X`
(`DensityTerm.ComponentForm.nearFields`), the fields of `X` and the Haar distributed field on the
bonds which meet `X`.

* **The data.**  `Π^Θ_X` reads the data on the bonds `𝖣_X` (`Label.dataBonds`): within `X`, and with
  no end in `Ω_{j+1}` at the scale `j` (`Core/OperationLocality.lean`).  There the data of the term
  read the fields near `X` only (`eqOn_data_of_nearFields_eq`, `Core/ComponentNearData.lean`).
* **The outer variables.**  The test `χ^{(j)}_cpl` reads `A'_j` on bonds which do not meet the rest
  of `Z_n` (`Label.otherComponentBonds`, `Label.IsSmallOld.stageOuterTest_congr`), where the outer
  variables of the term read the fields of `X` only.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.operationProduct_congr`: a product of the operation at data
  which agree on `𝖣_X` and outer variables which agree off the rest of `Z_n`.
* `CoreLean.WilsonLoop.CoreTerm.operationGaugeFactor_eq_of_nearFields_eq`: `Π^Θ_X` is the same at
  two fields of a term with the same fields near `X`.
* `CoreLean.WilsonLoop.CoreTerm.exists_measurableSet_operationGaugeFactor_ne_zero`: so the fields
  with `Π^Θ_X ≠ 0`, for some isometry `r`, are given by a measurable set of the fields near `X`, on
  which `lem:stage-coordinates`(iii) is a change of variables
  (`ROperationData.IsConstruction.exists_isChangeOfVariables`).

## References

* Core, `def:r-operation`(i), `eq:operation-factors`, `def:preparatory-tests` and the remark after
  it, `lem:stage-coordinates`(iii), `thm:r-operation`(v), `def:density`(iv),
  `def:treated-components`(v).
-/

@[expose] public section

open Finset MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The products of the operation in the data and the outer variables -/

namespace Label.IsSmallOld

variable {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) {𝔫 : StageNumbers C G}

include hX in
omit [CompactSpace G.carrier] in
/-- **The bonds of the deviation test of a cube of `𝗌_{j+1}` in `X` do not meet the rest of `Z_n`**,
for `j < n` (Core, `def:preparatory-tests`(iv)): their ends lie in `□^{∼4}`, within the side of the
cubes of `𝗋_n` of the centre of `□`, and `X` is farther from the other components of `Z_n`
(`distGE_Z_sdiff`, from the freeness `def:treated-components`(v)). -/
theorem notMem_otherComponentBonds_of_mem_deviationBonds {j : ℕ} (hj : j < n)
    {c : (C.s (j + 1) (hj.trans_le ℓ.ord_le)).Idx}
    (hc : (C.s (j + 1) (hj.trans_le ℓ.ord_le)).centre c ∈ (C.pi n ℓ.ord_le).unionSites X)
    {b : Fin 4 × Site (C.cellNum j)} (hb : b ∈ deviationBonds j (hj.trans_le ℓ.ord_le) c) :
    b ∉ ℓ.otherComponentBonds X j (hj.le.trans ℓ.ord_le) := by
  have hk : j + 1 ≤ C.k := hj.trans_le ℓ.ord_le
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 (deviationBonds_subset_bondsWithin c hb)
  have key {y : Site C.size} (hy : y ∈ cubeSupport C (j + 1) hk c 4) :
      y ∉ ℓ.Z n \ (C.pi n ℓ.ord_le).unionSites X := fun hyZ ↦ by
    have hd := hX.distGE_Z_sdiff _ hc y hyZ
    have hy' := CubeSystem.mem_cubeSupport_iff.1 hy
    rw [Blocks.dinf_comm] at hy'
    rw [← C.r_side ℓ.ord_le] at hd
    have hr := Nat.le_of_dvd (C.r n ℓ.ord_le).side_pos
      (C.r_side_dvd_r_of_le (show j + 1 ≤ n from hj) ℓ.ord_le)
    -- `s/2 + 4 m < 3 s ≤ r`, for the sides `s = L m`, `m` and `r ≥ L s` of the cubes of the
    -- grids `𝗌_{j+1}`, `𝗆_{j+1}` and `𝗋_{j+1}`
    have hs := C.mul_s_side_le_r_side hk
    have hm := C.s_side_eq_mul_m_side hk
    have hs₃ := Nat.mul_le_mul_right (C.s (j + 1) hk).side C.three_le_L
    have hm₃ := Nat.mul_le_mul_right (C.m (j + 1) hk).side C.three_le_L
    have := (C.s (j + 1) hk).side_pos
    omega
  exact fun h ↦ (Scales.mem_bondsMeeting.1 h).elim (key h₁) (key h₂)

include hX in
omit [CompactSpace G.carrier] in
/-- **`χ^{(j)}_cpl` reads the outer variable off the rest of `Z_n` only** (Core,
`def:preparatory-tests`(iv)). -/
theorem stageOuterTest_congr {j : ℕ} {hj : j < n} {A A' : Form1 N (C.cellNum j)}
    (h : Set.EqOn (Function.uncurry A) (Function.uncurry A')
      (ℓ.otherComponentBonds X j (hj.le.trans ℓ.ord_le))ᶜ) :
    ℓ.stageOuterTest X 𝔫 j hj A = ℓ.stageOuterTest X 𝔫 j hj A' := by
  classical
  refine prod_congr rfl fun c hc ↦ if_congr (forall₂_congr fun b hb ↦ ?_) rfl rfl
  rw [show A b.1 b.2 = A' b.1 b.2 from h (hX.notMem_otherComponentBonds_of_mem_deviationBonds hj
    (mem_inter.1 (CubeGrid.mem_inner.1 hc (CubeGrid.centre_mem_sites c))).1 (mem_inter.1 hb).1)]

variable (hL : 28 ≤ C.L)

/-- **A product of the operation at data which agree on `𝖣_X` and outer variables which agree off
the rest of `Z_n`** (Core, `def:r-operation`(i), `eq:operation-factors`), if its functions `F_m` of
the stages read the data and the outer variables there only. -/
theorem operationProduct_congr
    {F : (m : ℕ) → P.oldOrder n + m < n → Data G C.toScales →
      Form1 N (C.cellNum (P.oldOrder n + m)) → ℝ}
    (hF : ∀ m hm A, Data.DependsOnBonds (fun W ↦ F m hm W A) (ℓ.dataBonds X))
    (hFA : ∀ m hm W A A', Set.EqOn (Function.uncurry A) (Function.uncurry A')
      (ℓ.otherComponentBonds X (P.oldOrder n + m) (hm.le.trans ℓ.ord_le))ᶜ →
        F m hm W A = F m hm W A')
    (R : SignedPerm (Fin 4)) (s : ℝ) {V V' : Data G C.toScales}
    {A A' : (j : ℕ) → Form1 N (C.cellNum j)}
    (hV : Set.EqOn V.toBond V'.toBond (ℓ.dataBonds X))
    (hA : ∀ j (hj : j < n), Set.EqOn (Function.uncurry (A j)) (Function.uncurry (A' j))
      (ℓ.otherComponentBonds X j (hj.le.trans ℓ.ord_le))ᶜ) :
    hX.operationProduct hL 𝔫 F R s V A = hX.operationProduct hL 𝔫 F R s V' A' := by
  refine (hX.dependsOnBonds_operationProduct hL 𝔫 hF R s A hV).trans ?_
  unfold operationProduct
  exact congrArg (· * _) (congrArg (_ * ·) (Finset.prod_congr rfl fun m _ ↦
    congrArg (_ * ·) (hFA m _ _ _ _ (hA _ (hX.isActive.oldOrder_add_lt m.2)))))

end Label.IsSmallOld

/-! ### The factor `Π^Θ_X` -/

namespace CoreTerm

open DensityTerm.ComponentForm

variable {t : CoreTerm C G n} {f : t.ComponentForm} (hf : f.StateLocal) (hf' : f.ComponentLocal)
  {P : ROperationParams} (hL : 28 ≤ C.L) {𝔫 : StageNumbers C G}
  {X : t.label.largeComponents}
include hf hf'

/-- **`Π^Θ_X` is a function of the fields near `X`** (Core, `eq:operation-factors`, the remark after
`def:preparatory-tests`): at two fields of a term with the same fields near `X` it is the same. -/
theorem operationGaugeFactor_eq_of_nearFields_eq (R : SignedPerm (Fin 4)) (s : ℝ) {x y : t.Field}
    (h : f.nearFields P X x = f.nearFields P X y) :
    t.operationGaugeFactor P hL 𝔫 X R s x = t.operationGaugeFactor P hL 𝔫 X R s y := by
  by_cases hX : t.label.IsSmallOld P.toOperationParams X
  · rw [operationGaugeFactor, t.operationFactor_of_isSmallOld P hL 𝔫 _ hX]
    refine measurableOrConst_apply_congr (hX.operationProduct_congr hL
      (hX.dependsOnBonds_stageWeight hL 𝔫) (fun m hm W A A' hA ↦ ?_) R s
      (eqOn_data_of_nearFields_eq hf hf' hX h) fun j hj b hb ↦
        hf'.outerVariables_eq x y j _ b
          (agreeAt_of_notMem_otherComponentBonds (congrArg Prod.snd h) hb))
    rw [Label.IsSmallOld.stageWeight, Label.IsSmallOld.stageWeight,
      Label.IsSmallOld.stageTestFactor, Label.IsSmallOld.stageTestFactor,
      hX.stageOuterTest_congr hA]
  · rw [operationGaugeFactor, t.operationFactor_of_not_isSmallOld P hL 𝔫 _ hX]
    rfl

/-- **The fields with `Π^Θ_X ≠ 0`, for some isometry `r`, are given by a measurable set of the
fields near `X`** (Core, `lem:stage-coordinates`(iii), `thm:r-operation`(v)): the set on which the
stages of `X` have to be a change of variables
(`DensityTerm.ComponentForm.ROperationData.IsConstruction.exists_isChangeOfVariables`). -/
theorem exists_measurableSet_operationGaugeFactor_ne_zero (s : ℝ) :
    ∃ S : Set (f.NearFields P X), MeasurableSet S ∧
      ∀ x, f.nearFields P X x ∈ S ↔ ∃ R, t.operationGaugeFactor P hL 𝔫 X R s x ≠ 0 := by
  rcases isEmpty_or_nonempty t.Field with h₀ | ⟨⟨x₀⟩⟩
  · exact ⟨∅, .empty, fun x ↦ h₀.elim x⟩
  refine ⟨{φ | ∃ R, t.operationGaugeFactor P hL 𝔫 X R s (f.ofNearFields P X x₀ φ) ≠ 0}, ?_,
    fun x ↦ exists_congr fun R ↦ ?_⟩
  · simp only [Set.ofPred_exists]
    exact .iUnion fun R ↦ ((t.measurable_operationGaugeFactor P hL 𝔫).comp
      (measurable_ofNearFields x₀)) (measurableSet_singleton 0).compl
  · rw [operationGaugeFactor_eq_of_nearFields_eq hf hf' hL R s
      (nearFields_ofNearFields x₀ (f.nearFields P X x))]

end CoreTerm

end WilsonLoop

end CoreLean
