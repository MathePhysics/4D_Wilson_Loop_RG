module

public import CoreLean.WilsonLoop.Core.AxialStraightData
public import CoreLean.WilsonLoop.Core.ComponentFactor
public import CoreLean.WilsonLoop.Core.NearOldRegion
public import CoreLean.WilsonLoop.Core.OldRegionField
public import CoreLean.WilsonLoop.Core.WilsonBasePlaquettes

/-!
# The configurations of the label in the old region — `lem:old-region-configuration`

The last sentence of `lem:old-region-configuration` of the Core (`Continuum Limit
Drafts/BALABAN_CORE.tex`): under the hypotheses of `lem:label-data-real` every configuration
`c^{(m)}_X` of the label (`def:label-data`) has the three properties of the lemma
(`Label.IsOldRegionConfig`, the axial gauge, and `B = 0` at the bonds with an end in `W_h^{∼1}`),
so that in the old region it is `e^{ia₀𝓗''}U_{h,1/2}` up to a gauge transformation, and its weighted
actions there are close to those of `U_{h,1/2}`.

The proof has two parts.  The first concerns one critical configuration `U` in the axial gauge of
any sequence of domains which agrees on `Y_h = W_h^{∼3}` with the sequence of the last stage: its
averages on the layers of the sequence `𝒮` localised to `Y_h` are its data off the boundary bonds
of `𝒮`, and near the averages of the straight extension of its data of the layer `h` on these bonds
(`cor:axial-straight`).  The second is the geometry of the stages: the sequences of all stages agree
on `W_h^{∼3}`, and the recursion of `def:label-data` does not change the data there, as the sets
`𝖻(D_j)` have no bond within `W_h^{∼3}`.

## Main definitions

* `CoreLean.WilsonLoop.Label.oldRegionDeviation`: the bound of `B` for the configurations of the
  label.

## Main statements

* `CoreLean.WilsonLoop.exists_isOldRegionConfig_of_agreeIn`: a critical configuration in the axial
  gauge of a sequence which agrees with that of the last stage on `W_h^{∼3}`, whose data there are
  those of `D_h` near `W_h` and near `1` in the layer `h`, has the three properties.
* `Label.IsSmallOld.stageLocalSeq_agreeIn_depth`: the sequences of the stages agree on `W_h^{∼3}`.
* `Label.IsSmallOld.realLabelData_apply_of_forall_notMem`: the recursion leaves the data at a bond
  which belongs to no `𝖻(D_j)`;
  `Label.IsSmallOld.realLabelData_apply_of_mem_bondsWithin`: the data of the stages agree there;
  `Label.IsSmallOld.realLabelData_apply_of_mem_bondsMeeting`: at the bonds of the layers with an end
  in `W_h^{∼1}` they are the field `F` of `def:label-data`(i).
* `HasSupportMovedMinimiser.exists_isOldRegionConfig_realLabelConfig`: **the last sentence of
  `lem:old-region-configuration`**.
* `HasSupportMovedMinimiser.exists_oldRegionAction_realLabelConfig`: `eq:old-region-field` and
  `eq:old-region-action` for the configurations `c^{(m)}_X`.

## Implementation notes

* **The bound of `B`.**  The Core has `4 C_d L² B₃ a_⋆`, for data with `δ'_n + ϑ ≤ L² B₃ a_⋆`; here
  it is `Label.oldRegionDeviation`, with the constant `C_s` of `cor:axial-straight`.
* **The last stage** is also in `Core/NearOldRegion.lean`, with the boundary bonds as the support of
  `B`, for `prop:last-tests`.
* `D_h` is formed with the field `F` of `def:label-data`(i), the field of the label on the bonds
  with an end in `W_h^{∼1}`, as in `lem:label-data-real` (`Label.IsSmallOld.IsRealFields`).

## References

* Core, `lem:old-region-configuration`, `def:label-data`, `lem:label-data-real`,
  `def:successive-sequences`, `def:box-fluctuation`(v), `cor:axial-straight`,
  `lem:last-tests-supports`(ii), `prop:third-inside`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator ENNReal

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **Two sequences which agree in `X` have the same bonds of the layers within `X`.** -/
theorem DomainSeq.AgreeIn.mem_layerBonds_iff {S : Scales} {e e' : ℕ} {he : e ≤ S.mT}
    {he' : e' ≤ S.mT} {R R' : ℕ} {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'}
    {X : Finset (Site S.size)} (h : D.AgreeIn D' X) {j : ℕ} {hj : j ≤ S.k}
    {b : Fin 4 × Site (S.cellNum j)} (hb : b ∈ S.bondsWithin j hj X) :
    b ∈ D.layerBonds j hj ↔ b ∈ D'.layerBonds j hj := by
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
  refine DomainSeq.mem_layerBonds_congr fun i x _ hx ↦ ?_
  have hxX : x ∈ X := hx.elim (· ▸ h₁) (· ▸ h₂)
  simpa [hxX] using Finset.ext_iff.1 (h i) x

/-! ### The stages near the old region -/

namespace Label.IsSmallOld

variable {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
  (𝔫 : StageNumbers C G)

/-- **The domains of the sequence of a stage lie in those of the last stage** (Core,
`def:successive-sequences`). -/
theorem stageLocalSeq_Ω_subset_depth (m i : ℕ) :
    (hX.stageLocalSeq hL 𝔫 m).Ω i ⊆ (hX.stageLocalSeq hL 𝔫 P.depth).Ω i := by
  simp only [stageLocalSeq, DomainSeq.localisedSeq_Ω, stageSeq_Ω]
  refine inter_subset_inter ?_ subset_rfl
  rw [stageΩ_depth hX.depth_le]
  unfold stageΩ
  split_ifs
  exacts [Subset.rfl, hX.Ω_subset_reducedΩ i]

/-- **The sequences of the stages agree on `W_h^{∼3}`** (Core, `def:successive-sequences`, the proof
of `lem:old-region-configuration`): there the domains of the orders `i ≤ h` are those of the label,
and the domains of the orders `i > h` are empty. -/
theorem stageLocalSeq_agreeIn_depth (m : ℕ) :
    (hX.stageLocalSeq hL 𝔫 m).AgreeIn (hX.stageLocalSeq hL 𝔫 P.depth)
      (ℓ.oldNbhd X (P.oldOrder n) 3) := fun i ↦ by
  rcases le_or_gt i (P.oldOrder n) with hi | hi
  · simp only [stageLocalSeq, DomainSeq.localisedSeq_Ω, stageSeq_Ω]
    rw [stageΩ_of_le (hi.trans (Nat.le_add_right _ _)),
      stageΩ_of_le (hi.trans (Nat.le_add_right _ _))]
  · have h := (hX.disjoint_oldNbhd_stageLocalSeq_depth_Ω hL 𝔫).mono_right
      (DomainSeq.Ω_anti _ (Nat.succ_le_of_lt hi))
    rw [disjoint_iff_inter_eq_empty.1 h.symm, disjoint_iff_inter_eq_empty.1
      (h.mono_right (hX.stageLocalSeq_Ω_subset_depth hL 𝔫 m i)).symm]

include hX hL in
/-- **The sets `D_j` do not meet `W_h^{∼3}`** (Core, `def:successive-sequences`(iv)): the domains
`Ω''_{j+1}`, `j ≥ h`, do not. -/
theorem disjoint_oldNbhd_stageDomain {j : ℕ} (hj : P.oldOrder n ≤ j) :
    Disjoint (ℓ.oldNbhd X (P.oldOrder n) 3) (ℓ.stageDomain P.toOperationParams X j) := by
  refine disjoint_left.2 fun x hx hxD ↦ ?_
  obtain ⟨hxX, hxΩ⟩ := mem_inter.1 hxD
  have h : x ∈ ℓ.reducedΩ P.toOperationParams X (P.oldOrder n + 1) :=
    (hX.reducedSeq hL).Ω_anti (Nat.succ_le_succ hj) (mem_sdiff.1 hxΩ).1
  exact (mem_reducedΩ_iff_of_mem_unionSites (Nat.lt_add_one _) hxX).1 h
    (by rwa [hX.reducedRegion_oldOrder_add_one])

variable [CompactSpace G.carrier]

/-- **The data of every stage are those of the last one within `W_h^{∼3}`** (Core,
`def:label-data`(iii), the proof of `lem:old-region-configuration`): the step to the stage `m`
changes the data on `𝖻(D_j)` only, `j = h + m`, and these bonds have an end in `D_j`. -/
theorem realLabelData_apply_of_mem_bondsWithin (W : Data G C.toScales)
    (B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG) (m : ℕ) {i : ℕ} (hi : i ≤ C.k)
    {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ C.bondsWithin i hi (ℓ.oldNbhd X (P.oldOrder n) 3)) :
    hX.realLabelData hL 𝔫 W B m i b.1 b.2 = W i b.1 b.2 := by
  refine hX.realLabelData_apply_of_forall_notMem hL 𝔫 W B m fun m' hm' e h ↦ ?_
  subst e
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
  have hd := disjoint_left.1 (hX.disjoint_oldNbhd_stageDomain hL (Nat.le_add_right _ m'))
  exact (Scales.mem_bondsMeeting.1 (mem_stageFineBonds.1 h).1).elim (hd h₁) (hd h₂)

variable {hX hL 𝔫} in
/-- **At the bonds with an end in `W_h^{∼1}` the data of every stage are the field `F`** (Core,
`def:label-data`(i), (iii)), for the data `W = 𝖵^{(N)}_X` of the last stage formed with `F`: these
bonds are not bonds of `𝐁_0`. -/
theorem realLabelData_apply_of_mem_bondsMeeting {W F : Data G C.toScales}
    {Vn : Config N (C.cellNum n)} {V₀ : ComplexData N C.toScales}
    {B' : ∀ i, Fin 4 × Site (C.cellNum i) → Mat}
    (hW : W.toComplex = hX.lastStageData hL 𝔫 Vn V₀ B' F.toComplex)
    (B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG) {m i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi)
    (hbY : b ∈ C.bondsWithin i hi (ℓ.oldNbhd X (P.oldOrder n) 3))
    (hbW : b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)) :
    hX.realLabelData hL 𝔫 W B m i b.1 b.2 = F i b.1 b.2 := by
  rw [hX.realLabelData_apply_of_mem_bondsWithin hL 𝔫 W B m hi hbY]
  exact Subtype.ext ((congrFun₂ (congrFun hW i) b.1 b.2).trans (hX.lastStageData_apply_of_mem hL 𝔫
    (mem_inter.2 ⟨((hX.stageLocalSeq_agreeIn_depth hL 𝔫 m).mem_layerBonds_iff hbY).1 hb,
      Scales.bondsWithin_mono hX.oldNbhd_oldOrder_three_subset_unionSites hbY⟩) hbW))

end Label.IsSmallOld

/-! ### A critical configuration near the old region -/

section Config

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ}

/-- **A critical configuration in the axial gauge near the old region, on a set `T`** (Core, the proof
of `lem:old-region-configuration`, "The configurations of the label"), with the part of `Y_h` in `Ω₁`
in `T ⊆ Y_h ∩ W₁`: its averages are `e^{iB}D_h` on the bonds of the layers of `𝒮` in `T`, with the
bounds of `exists_isOldRegionConfig_of_agreeIn`, where the statement is described and `T = Y_h ∩ W⁺`. -/
theorem exists_averages_eqOnLayers_boxHalfData_of_agreeIn (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧
      ∀ ⦃C : CubeSystem⦄ (hL : 28 ≤ C.L) ⦃𝔫 : StageNumbers C G⦄, 𝔫.cubeTest.r = r →
        𝔫.UsesMeanTransports →
      ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃P : ROperationParams⦄ ⦃X : Finset (C.pi n ℓ.ord_le).Idx⦄
        (hX : ℓ.IsSmallOld P.toOperationParams X)
        ⦃e : ℕ⦄ ⦃he : e ≤ C.mT⦄ ⦃R : ℕ⦄ [NeZero R] ⦃D : DomainSeq C.toScales e he R⦄
        ⦃W₁ T : Finset (Site C.size)⦄ ⦃V V₁ : Data G C.toScales⦄ ⦃a₀ α ϖ : ℝ⦄
        ⦃U : SupportField G W₁⦄,
      2 * C.L ≤ R * C.L ^ e → D.HasCollar W₁ →
      T ⊆ ℓ.oldNbhd X (P.oldOrder n) 3 → T ⊆ W₁ →
      (∀ x ∈ ℓ.oldNbhd X (P.oldOrder n) 3, x ∈ ℓ.Ω 1 → x ∈ T) →
      (ℓ.boxHalfSeq P X 𝔫).ContainsLayerBlocks T →
      D.AgreeIn (hX.stageLocalSeq hL 𝔫 P.depth) (ℓ.oldNbhd X (P.oldOrder n) 3) →
      IsCritical 𝔫.cubeTest.hr D W₁ 𝔫.cubeTest.hG a₀ V₁ U →
      U ∈ regularFields D W₁ 𝔫.cubeTest.hG α → 0 ≤ α → α ≤ cs →
      D.IsAxialGaugeOn W₁ 𝔫.𝔱 𝔫.cubeTest.hr V₁ U →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ D.layerBonds i hi,
        b ∈ C.bondsWithin i hi (ℓ.oldNbhd X (P.oldOrder n) 3) →
        b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) → V₁ i b.1 b.2 = V i b.1 b.2) →
      0 ≤ ϖ →
      (∀ (hh : P.oldOrder n ≤ C.k) (b : Fin 4 × Site (C.cellNum (P.oldOrder n))),
        C.bondCells hh b ⊆ ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1 →
          ‖((V₁ (P.oldOrder n) b.1 b.2 : GLN) : Mat) - 1‖ ≤ ϖ) →
      Cs * α + ϖ ≤ r →
      ∃ B : (j : ℕ) → Fin 4 × Site (C.cellNum j) → LieSpace 𝔫.cubeTest.hG,
        (∀ j b, ‖LieSpace.val (B j b)‖ ≤ 2 * (Cs * α + ϖ)) ∧
        (Data.averages 𝔫.cubeTest.hr (U.extend 1)).EqOnLayers (ℓ.boxHalfSeq P X 𝔫) T
          (Data.expMul 𝔫.cubeTest.hG B (ℓ.boxHalfData P X V)) ∧
        (∀ j (hj : j ≤ C.k), ∀ b ∈ (ℓ.boxHalfSeq P X 𝔫).layerBonds j hj,
          b ∈ C.bondsMeeting j hj (ℓ.oldNbhd X (P.oldOrder n) 1) → B j b = 0) ∧
        ∀ j (hj : j ≤ C.k), ∀ b ∈ (ℓ.boxHalfSeq P X 𝔫).layerBonds j hj,
          (b ∈ C.bondsWithin j hj (ℓ.oldNbhd X (P.oldOrder n) 3) →
            b ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds j hj) →
              ‖LieSpace.val (B j b)‖ ≤ 2 * ϖ := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ :=
    exists_bondDeviation_fieldAverage_straightExt_le_of_mem_constraintSet hr hG
  refine ⟨Cs, hCs, cs, hcs, ?_⟩
  intro C hL 𝔫 hr𝔫 h𝔱 n ℓ P X hX e he R _ D W₁ T V V₁ a₀ α ϖ U hRM hcol hT₃ hW₁ hTΩ hlay hD hcrit hU hα hαs hax
    hV hϖ hV₁ hsm
  subst hr𝔫
  have hh : P.oldOrder n ≤ C.k := (P.oldOrder_le n).trans ℓ.ord_le
  have hCα : 0 ≤ Cs * α := mul_nonneg (zero_le_one.trans hCs) hα
  have hu (k : ℕ) := Label.isUnion_cells_oldNbhd_oldOrder (ℓ := ℓ) (X := X) P.toOperationParams k
  -- a bond within `T` lies within `Y_h`
  have hYs {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
      (hb : b ∈ C.bondsWithin i hi (T)) :
      b ∈ C.bondsWithin i hi (ℓ.oldNbhd X (P.oldOrder n) 3) :=
    Scales.bondsWithin_mono hT₃ hb
  have hc : U ∈ constraintSet 𝔫.cubeTest.hr D W₁ 𝔫.cubeTest.hG α V₁ :=
    ⟨hU, hcrit.mem_constraintSet.2⟩
  have ht : TransportRule.ofRetained C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG .mean = 𝔫.𝔱 := by
    rw [TransportRule.ofRetained_mean]
    exact h𝔱.symm
  -- the averages of `U` do not see its continuation at the bonds of the layers of `𝒮`
  have hext {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
      (hb : b ∈ (ℓ.boxHalfSeq P X 𝔫).layerBonds i hi)
      (hbY : b ∈ C.bondsWithin i hi (T)) :
      Data.averages 𝔫.cubeTest.hr (U.extend 1) i b.1 b.2 =
        fieldAverage C.toScales 𝔫.cubeTest.hr i hi (U.extend V₁.background) b.1 b.2 := by
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbY
    rw [Data.averages_apply_of_le _ _ hi]
    exact hlay.fieldAverage_extend_eq _ hW₁ U _ _ hb h₁ h₂
  -- the averages on the bonds of the layers of `D`
  have hon {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
      (hb : b ∈ (ℓ.boxHalfSeq P X 𝔫).layerBonds i hi)
      (hbY : b ∈ C.bondsWithin i hi (T))
      (hbD : b ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi) :
      Data.averages 𝔫.cubeTest.hr (U.extend 1) i b.1 b.2 = V₁ i b.1 b.2 := by
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbY
    exact (hext hb hbY).trans
      (hc.2 i hi b ((hD.mem_layerBonds_iff (hYs hbY)).2 hbD) (hW₁ h₁) (hW₁ h₂))
  -- at the bonds with an end in `W_h^{∼1}` the averages are the data `D_h`
  have hnear {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
      (hb : b ∈ (ℓ.boxHalfSeq P X 𝔫).layerBonds i hi)
      (hbY : b ∈ C.bondsWithin i hi (T))
      (hbW : b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)) :
      bondDeviation (Data.averages 𝔫.cubeTest.hr (U.extend 1) i) (ℓ.boxHalfData P X V i) b =
        0 := by
    have hl := (hX.mem_layerBonds_or_isBoundaryBond_boxHalfSeq hL 𝔫 hb (hYs hbY)).resolve_right
      fun h ↦ Label.IsSmallOld.notMem_bondsMeeting_of_isBoundaryBond_boxHalfRim 𝔫 h hbW
    rw [bondDeviation_congr ((hon hb hbY hl).trans
      (hV i hi b ((hD.mem_layerBonds_iff (hYs hbY)).2 hl) (hYs hbY) hbW))
        (Label.boxHalfData_of_mem hi hbW),
      bondDeviation_self]
  -- at the other bonds of the last stage they are the data `V₁` of the layer `h`
  have hmid {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
      (hb : b ∈ (ℓ.boxHalfSeq P X 𝔫).layerBonds i hi)
      (hbY : b ∈ C.bondsWithin i hi (T))
      (hbW : b ∉ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1))
      (hl : b ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi) :
      bondDeviation (Data.averages 𝔫.cubeTest.hr (U.extend 1) i) (ℓ.boxHalfData P X V i) b ≤
        ENNReal.ofReal ϖ := by
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbY
    have hbW' := not_or.1 (mt Scales.mem_bondsMeeting.2 hbW)
    have hbA : b ∈ C.bondsWithin i hi
        (ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1) :=
      Scales.mem_bondsWithin.2 ⟨mem_sdiff.2 ⟨hT₃ h₁, hbW'.1⟩,
        mem_sdiff.2 ⟨hT₃ h₂, hbW'.2⟩⟩
    obtain rfl := hX.eq_oldOrder_of_mem_layerBonds_stageLocalSeq hL 𝔫 hl hbA
    rw [bondDeviation_congr (W' := 1) (hon hb hbY hl) (Label.boxHalfData_of_notMem hi hbW)]
    exact (bondDeviation_le_ofReal_iff_norm_sub_le (W := 1) hϖ).2 (hV₁ hi b
      (C.bondCells_subset hi ((hu 3).sdiff (hu 1)) (Scales.mem_bondsWithin.1 hbA).1
        (Scales.mem_bondsWithin.1 hbA).2))
  have hdev : (Data.averages 𝔫.cubeTest.hr (U.extend 1)).DeviationOnLayersLe
      (ℓ.boxHalfSeq P X 𝔫) (T) (ℓ.boxHalfData P X V)
        (Cs * α + ϖ) := by
    intro i hi b hb h₁ h₂
    have hbY := Scales.mem_bondsWithin.2 ⟨h₁, h₂⟩
    by_cases hbW : b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)
    · exact (hnear hb hbY hbW).trans_le zero_le
    rcases hX.mem_layerBonds_or_isBoundaryBond_boxHalfSeq hL 𝔫 hb (hYs hbY) with hl | hl
    · -- a bond of the layer `h` between `W_h^{∼1}` and `W_h^{∼3}`
      exact (hmid hb hbY hbW hl).trans (ENNReal.ofReal_le_ofReal (by linarith))
    · -- a boundary bond, by `cor:axial-straight`
      rw [bondDeviation_congr (W' := 1) (hext hb hbY) (Label.boxHalfData_of_notMem hi hbW)]
      obtain ⟨hih, c, hcA, hbc⟩ := hl.mono (inter_subset_left.trans
        (sdiff_subset_sdiff Subset.rfl (Label.oldNbhd_mono (k := 1) (by norm_num))))
      have hY := C.isUnion_bondCells hh c
      have hΩ : C.bondCells hh c ⊆
          W₁ ∩ (D.Ω (P.oldOrder n) \ D.Ω (P.oldOrder n + 1)) := fun x hx ↦ by
        have hx₃ := (mem_sdiff.1 (hcA hx)).1
        have hx' := mem_sdiff.1 (hX.oldNbhd_sdiff_subset_stageLocalSeq_depth_Ω hL 𝔫 (hcA hx))
        have key (j : ℕ) : x ∈ D.Ω j ↔ x ∈ (hX.stageLocalSeq hL 𝔫 P.depth).Ω j := by
          simpa [hx₃] using Finset.ext_iff.1 (hD j) x
        have hxP : x ∈ ℓ.Ω 1 :=
          ((hX.stageΩ_one P.depth).subset (DomainSeq.Ω_anti _ hX.isActive.one_le_oldOrder
            (DomainSeq.localisedSeq_Ω_subset _ hx'.1)))
        exact mem_inter.2 ⟨hW₁ (hTΩ x hx₃ hxP), mem_sdiff.2 ⟨(key _).2 hx'.1, fun h ↦ hx'.2
            ((key _).1 h)⟩⟩
      obtain ⟨hb₁, hb₂⟩ := Scales.mem_bondsWithin.1 hbc
      have e₁ := H .mean D hcol.Ω_one_subset hα hαs U hc (ht ▸ hax) hh
        (A := V₁ (P.oldOrder n)) (fun _ _ _ _ ↦ rfl) hih.le b (hΩ hb₁) (hΩ hb₂)
      have e₂ := (bondDeviation_le_ofReal_iff_norm_sub_le (W := 1) hϖ).2
        (norm_fieldAverage_straightExt_sub_one_le 𝔫.cubeTest.hr hh hY hϖ (fun e he ↦
          hV₁ hh e ((C.bondCells_subset hh hY (Scales.mem_bondsWithin.1 he).1
            (Scales.mem_bondsWithin.1 he).2).trans hcA)) hih.le hbc)
      exact (bondDeviation_le_add _ _ _ b).trans
        ((add_le_add e₁ e₂).trans_eq (ENNReal.ofReal_add hCα hϖ).symm)
  obtain ⟨B, hEq, hB, hBd, hBn⟩ := hdev.exists_eqOnLayers_expMul_bondDeviation 𝔫.cubeTest.hr
    𝔫.cubeTest.hG (add_nonneg hCα hϖ) hsm
  have hB₀ : ∀ j (hj : j ≤ C.k), ∀ b ∈ (ℓ.boxHalfSeq P X 𝔫).layerBonds j hj,
      b ∈ C.bondsMeeting j hj (ℓ.oldNbhd X (P.oldOrder n) 1) → B j b = 0 := by
    intro j hj b hb hbW
    by_cases hbY : (C.cells j hj).centre b.2 ∈ T ∧
        (C.cells j hj).centre (b.2 + unit _ b.1) ∈ T
    swap
    · exact hBn j hj b hbY
    have h₀ := hBd j b
    rw [hnear hb (Scales.mem_bondsWithin.2 hbY) hbW, ENNReal.toReal_zero, mul_zero] at h₀
    exact LieSpace.val_injective ((norm_le_zero_iff.1 h₀).trans (map_zero _).symm)
  refine ⟨B, fun j b ↦ (hB j b).trans ?_, hEq, hB₀, fun j hj b hb hbl ↦ ?_⟩
  · nlinarith [Real.pi_le_four, add_nonneg hCα hϖ]
  · by_cases hbW : b ∈ C.bondsMeeting j hj (ℓ.oldNbhd X (P.oldOrder n) 1)
    · rw [hB₀ j hj b hb hbW, map_zero, norm_zero]
      positivity
    by_cases hbY : b ∈ C.bondsWithin j hj (T)
    swap
    · rw [hBn j hj b fun h ↦ hbY (Scales.mem_bondsWithin.2 h), map_zero, norm_zero]
      positivity
    refine (hBd j b).trans (mul_le_mul (by linarith only [Real.pi_le_four]) ?_
      ENNReal.toReal_nonneg zero_le_two)
    exact ENNReal.toReal_le_of_le_ofReal hϖ (hmid hb hbY hbW (hbl (hYs hbY)))

/-- **A critical configuration in the axial gauge has the three properties near the old region**
(Core, the proof of `lem:old-region-configuration`, "The configurations of the label"; the
hypothesis (b) of `prop:third-inside`).  There are numbers `C_s ≥ 1` and `c_s > 0`, depending on `G`
and `r_G` only, with the following property.

Let `D` be a sequence of domains which agrees on `Y_h = W_h^{∼3}` with the sequence of the last
stage, `W₁` a set with the collar of `D` and `Y_h ∩ W⁺ ⊆ W₁ ⊆ W⁺`, and `U ∈ 𝔘_{W₁}(α)`, `α ≤ c_s`,
critical on `W₁` for its data `V₁` and in the axial gauge.  Let `V₁` agree with `V` on the bonds of
the layers within `Y_h` with an end in `W_h^{∼1}`, and be within `ϖ` of `1` on the bonds of
`T^{(h)}` with their blocks in `W_h^{∼3} \ W_h^{∼1}`.  Then `U` has the three properties of the
lemma for the data `D_h` formed with `V`, with `‖B‖ ≤ 2 (C_s α + ϖ)`, if `C_s α + ϖ ≤ r_G`: those of
`IsOldRegionConfig`, the axial gauge, which is a hypothesis, and `B = 0` at the bonds with either
end in `W_h^{∼1}`.  At the bonds of the layers of the last stage, that is, away from the boundary
bonds of `𝒮`, one has `‖B‖ ≤ 2ϖ`.

On a bond of a layer of `𝒮` within `Y_h ∩ W⁺` which is not a boundary bond the average of `U` is the
datum `V₁`; this is `D_h` if the bond has an end in `W_h^{∼1}`, and within `ϖ` of `D_h = 1`
otherwise.  A boundary bond has no end in `W_h^{∼1}`, and there the average is within `C_s α` of
that of the straight extension of the data of the layer `h`. -/
theorem exists_isOldRegionConfig_of_agreeIn (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧
      ∀ ⦃C : CubeSystem⦄ (hL : 28 ≤ C.L) ⦃𝔫 : StageNumbers C G⦄, 𝔫.cubeTest.r = r →
        𝔫.UsesMeanTransports →
      ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃P : ROperationParams⦄ ⦃X : Finset (C.pi n ℓ.ord_le).Idx⦄
        (hX : ℓ.IsSmallOld P.toOperationParams X)
        ⦃e : ℕ⦄ ⦃he : e ≤ C.mT⦄ ⦃R : ℕ⦄ [NeZero R] ⦃D : DomainSeq C.toScales e he R⦄
        ⦃W₁ : Finset (Site C.size)⦄ ⦃V V₁ : Data G C.toScales⦄ ⦃a₀ α ϖ : ℝ⦄
        ⦃U : SupportField G W₁⦄,
      2 * C.L ≤ R * C.L ^ e → D.HasCollar W₁ → ℓ.boxHalfSites P X ⊆ W₁ → W₁ ⊆ ℓ.supportPlus →
      D.AgreeIn (hX.stageLocalSeq hL 𝔫 P.depth) (ℓ.oldNbhd X (P.oldOrder n) 3) →
      IsCritical 𝔫.cubeTest.hr D W₁ 𝔫.cubeTest.hG a₀ V₁ U →
      U ∈ regularFields D W₁ 𝔫.cubeTest.hG α → 0 ≤ α → α ≤ cs →
      D.IsAxialGaugeOn W₁ 𝔫.𝔱 𝔫.cubeTest.hr V₁ U →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ D.layerBonds i hi,
        b ∈ C.bondsWithin i hi (ℓ.oldNbhd X (P.oldOrder n) 3) →
        b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) → V₁ i b.1 b.2 = V i b.1 b.2) →
      0 ≤ ϖ →
      (∀ (hh : P.oldOrder n ≤ C.k) (b : Fin 4 × Site (C.cellNum (P.oldOrder n))),
        C.bondCells hh b ⊆ ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1 →
          ‖((V₁ (P.oldOrder n) b.1 b.2 : GLN) : Mat) - 1‖ ≤ ϖ) →
      Cs * α + ϖ ≤ r →
      ∃ B, ℓ.IsOldRegionConfig P X 𝔫 V D V₁ a₀ U B (2 * (Cs * α + ϖ)) ∧
        (∀ j (hj : j ≤ C.k), ∀ b ∈ (ℓ.boxHalfSeq P X 𝔫).layerBonds j hj,
          b ∈ C.bondsMeeting j hj (ℓ.oldNbhd X (P.oldOrder n) 1) → B j b = 0) ∧
        ∀ j (hj : j ≤ C.k), ∀ b ∈ (ℓ.boxHalfSeq P X 𝔫).layerBonds j hj,
          (b ∈ C.bondsWithin j hj (ℓ.oldNbhd X (P.oldOrder n) 3) →
            b ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds j hj) →
              ‖LieSpace.val (B j b)‖ ≤ 2 * ϖ := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_averages_eqOnLayers_boxHalfData_of_agreeIn hr hG
  refine ⟨Cs, hCs, cs, hcs, ?_⟩
  intro C hL 𝔫 hr𝔫 h𝔱 n ℓ P X hX e he R _ D W₁ V V₁ a₀ α ϖ U hRM hcol hW₁ hWP hD hcrit hU hα hαs hax
    hV hϖ hV₁ hsm
  obtain ⟨B, hB, hEq, hB₀, hBh⟩ := H hL hr𝔫 h𝔱 hX (T := ℓ.boxHalfSites P X) hRM hcol
    inter_subset_left hW₁ (fun x hx hxΩ ↦ mem_inter.2 ⟨hx, ℓ.hasCollar_supportPlus.Ω_one_subset hxΩ⟩)
    (ℓ.containsLayerBlocks_boxHalfSites P X 𝔫) hD hcrit hU hα hαs hax hV hϖ hV₁ hsm
  refine ⟨B, { two_mul_L_le := hRM
               Ω_subset := fun j x hx ↦ ?_
               hasCollar := hcol
               boxHalfSites_subset := hW₁
               subset_supportPlus := hWP
               isCritical := hcrit
               norm_le := hB
               eq_zero := fun j hj b hb hbW ↦
                 hB₀ j hj b hb (Scales.mem_bondsMeeting.2 (.inl hbW))
               averages_eqOnLayers := hEq }, hB₀, hBh⟩
  obtain _ | j := j
  · rw [DomainSeq.Ω_zero]
    exact mem_univ x
  have hx₃ : x ∈ ℓ.oldNbhd X (P.oldOrder n) 3 :=
    DomainSeq.localisedSeq_Ω_one_subset (DomainSeq.Ω_anti _ (Nat.succ_pos j) hx)
  exact (mem_inter.1 ((hD _).ge (mem_inter.2
    ⟨hX.boxHalfSeq_Ω_subset hL 𝔫 _ hx, hx₃⟩))).1

/-! ### The configurations of the label -/

/-- **The bound of the function `B`** of a configuration of the label in the old region (Core,
`lem:old-region-configuration`, where it is `4 C_d L² B₃ a_⋆`):
`β = 2 (2 C_s B₃ a_⋆ + δ'_n + C₀ M⁷ ε)`, for data of the size of `lem:label-data-real`. -/
def Label.oldRegionDeviation (C : CubeSystem) (P : ROperationParams) (n : ℕ) (B₃ Cs C₀ ε : ℝ) : ℝ :=
  2 * (Cs * (2 * (B₃ * P.aStar)) + (P.δ' n + C₀ * ((C.M : ℝ) ^ 7 * ε)))

variable {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L}
  {Kd : BackgroundFieldNumbers}

/-- **The configurations of the label have the three properties** (Core,
`lem:old-region-configuration`, the last sentence): under the hypotheses of `lem:label-data-real`
(`HasSupportMovedMinimiser.exists_isRegularData_realLabelData`), for the data `W = 𝖵^{(N)}_X` of the
last stage formed with the fields `V`, `F`, `B'` and `B`, every configuration `c^{(m)}_X`,
`h + m ≤ n`,

* is critical on `X ∩ W⁺ ⊇ Y_h ∩ W⁺` in the class `𝔘(2 B₃ a_⋆)` for its sequence;
* is in the axial gauge of its sequence for its data;
* has on the layers of the sequence of the box the averages `e^{iB_m}D_h`, with `D_h` formed with
  `F`, `B_m = 0` at the bonds with an end in `W_h^{∼1}` and
  `‖B_m‖ ≤ 2 (2 C_s B₃ a_⋆ + δ'_n + C₀ M⁷ ε)`; the constant `C_s` depends on `G` and `r_G` only.

The first and the third are `Label.IsOldRegionConfig`, which asks `B = 0` for the first end only, as
its uses need no more. -/
theorem HasSupportMovedMinimiser.exists_isOldRegionConfig_realLabelConfig
    (hL28 : 28 ≤ L) (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∀ ⦃eMc : ℕ⦄ ⦃c₉ B₈ c₁₀ C₁₄ : ℝ⦄ ⦃Kd' : BackgroundFieldNumbers⦄
      ⦃Q : LocalisedBackgroundConstants⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ →
      K.TwoMinimisersComparison hr hG eMc Kd' Q →
    ∃ a₀ δ C₀ : ℝ, 0 < a₀ ∧ 0 < δ ∧ 0 ≤ C₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∃ c₁₀' cX : ℝ, 0 < c₁₀' ∧ c₁₀' ≤ c₁₀ ∧ 0 < cX ∧
      ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G),
        𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
        (hX : ℓ.IsSmallOld P.toOperationParams X), P.aStar = a →
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀' →
      Label.labelDataSize C P n δ ε ≤ cX →
      ∀ (R : SignedPerm (Fin 4)) (V : GField G (C.cellNum n)) (F : Data G C.toScales)
        (B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ)
        (B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG),
      hX.IsRealFields hL 𝔫 ε V F B' B →
      ∃ W : Data G C.toScales,
        W.toComplex = hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V V.toConfig B'
              F.toComplex ∧
        ∀ m, P.oldOrder n + m ≤ n →
          ∃ Bm, ℓ.IsOldRegionConfig P X 𝔫 F (hX.stageLocalSeq hL 𝔫 m)
              (hX.realLabelData hL 𝔫 W B m) (2 * (K.B₃ * P.aStar)) (hX.realLabelConfig hL 𝔫 W B m)
              Bm (Label.oldRegionDeviation C P n K.B₃ Cs C₀ ε) ∧
            (hX.stageLocalSeq hL 𝔫 m).IsAxialGaugeOn (ℓ.componentSupport X) 𝔫.𝔱
              𝔫.cubeTest.hr (hX.realLabelData hL 𝔫 W B m) (hX.realLabelConfig hL 𝔫 W B m) ∧
            ∀ j (hj : j ≤ C.k), ∀ b ∈ (ℓ.boxHalfSeq P X 𝔫).layerBonds j hj,
              b ∈ C.bondsMeeting j hj (ℓ.oldNbhd X (P.oldOrder n) 1) → Bm j b = 0 := by
  obtain ⟨Cs, hCs, cs, hcs, Hconf⟩ := exists_isOldRegionConfig_of_agreeIn hr hG
  obtain ⟨Cs', cs', hs⟩ := exists_isAxialStraightConstants hr hG
  refine ⟨Cs, hCs, fun eMc c₉ B₈ c₁₀ C₁₄ Kd' Q hMc hc hb hQ ↦ ?_⟩
  obtain ⟨a₀, δ, C₀, ha₀, hδ, hC₀, H⟩ :=
    hS.exists_isTwoMinimisersSetting_realLabelConfig hL28 hK hMc hc hb hs hQ
  have hB₃ := K.B₃_pos
  have ha₁ := K.a₁v_pos
  have hr₀ := hr.pos
  have hCs₀ : 0 < Cs := zero_lt_one.trans_le hCs
  refine ⟨min a₀ (min (K.a₁v / 2) (min (cs / (2 * K.B₃)) (r / (4 * (Cs * K.B₃))))), δ, C₀,
    by positivity, hδ, hC₀, fun a ha haa ↦ ?_⟩
  simp only [le_min_iff] at haa
  obtain ⟨haa₀, haa₁, haa₂, haa₃⟩ := haa
  rw [le_div_iff₀ (by positivity)] at haa₂ haa₃
  obtain ⟨c₁₀', cX, hc₁₀', hle, hcX, H⟩ := H a ha haa₀
  refine ⟨c₁₀', min cX (r / (2 * (1 + C₀))), hc₁₀', hle, by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε h16 h5 hsize R V F B' B hreal
  obtain ⟨hsX, hsr⟩ := le_min_iff.1 hsize
  obtain ⟨hs7, hsn, -⟩ := Label.le_of_labelDataSize_le hε.le hsr
  obtain ⟨W, hW, hreg, href, -⟩ :=
    H C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε h16 h5 hsX R V F B' B hreal
  replace href := href.mono_ϑ
    (mul_le_mul_of_nonneg_left (C.toScales.mul_inv_pow_mul_le (by positivity) hε.le P.depth) hC₀)
  have hϖ : 0 ≤ P.δ' n + C₀ * ((C.M : ℝ) ^ 7 * ε) := add_nonneg (P.δ'_pos n).le (by positivity)
  have hϖr : P.δ' n + C₀ * ((C.M : ℝ) ^ 7 * ε) ≤ r / 2 := by
    have h₁ := mul_le_mul_of_nonneg_left hs7 hC₀
    have h₂ : (1 + C₀) * (r / (2 * (1 + C₀))) = r / 2 := by field_simp
    linarith
  subst hPa
  have hα : K.B₃ * (2 * P.aStar) = 2 * (K.B₃ * P.aStar) := by ring
  refine ⟨W, hW, fun m hm ↦ ?_⟩
  have Hm := h𝔫.minimiserHyp_stageLocalSeq hX hL m
  have ha' : 2 * P.aStar ≤ K.a₁v := by linarith
  have ha₀' : 0 ≤ 2 * P.aStar := by linarith
  have hmem := Label.IsSmallOld.localMinimiser_mem_regularFields_inter_fieldsWithData h𝔫 hX hL
    ha₀' ha' (hreg m hm)
  obtain ⟨hcrit, hax⟩ := Label.IsSmallOld.isCritical_localMinimiser h𝔫 ha' (hreg m hm)
  rw [hα] at hmem
  have h3X : ℓ.boxHalfSites P X ⊆ ℓ.componentSupport X :=
    inter_subset_inter_right hX.oldNbhd_oldOrder_three_subset_unionSites
  have hdat (hh : P.oldOrder n ≤ C.k) (b : Fin 4 × Site (C.cellNum (P.oldOrder n)))
      (hbA : C.bondCells hh b ⊆ ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1) :
      ‖((hX.realLabelData hL 𝔫 W B m (P.oldOrder n) b.1 b.2 : GLN) : Mat) - 1‖ ≤
        P.δ' n + C₀ * ((C.M : ℝ) ^ 7 * ε) := by
    rw [hX.realLabelData_apply_of_mem_bondsWithin hL 𝔫 W B m hh (Scales.mem_bondsWithin.2
      ⟨(mem_sdiff.1 (hbA (C.centre_mem_bondCells_left hh b))).1,
        (mem_sdiff.1 (hbA (C.centre_mem_bondCells_right hh b))).1⟩)]
    exact href.norm_data_sub_one_le hbA
  obtain ⟨Bm, hBm, hBm₀, -⟩ := Hconf hL h𝔫.r_eq h𝔱 hX Hm.two_mul_L_le Hm.hasCollar h3X
    (ℓ.componentSupport_subset_supportPlus X) (hX.stageLocalSeq_agreeIn_depth hL 𝔫 m)
      (hcrit.of_mem_regularFields hmem.1) hmem.1
    (by positivity) (by linarith) hax (fun i hi b hb hbY hbW ↦
      Label.IsSmallOld.realLabelData_apply_of_mem_bondsMeeting hW B hb hbY hbW) hϖ
    hdat (by linarith)
  exact ⟨Bm, hBm, hax, hBm₀⟩

/-- **The configurations of the label in the old region** (Core, `lem:old-region-configuration`):
`eq:old-region-field` and `eq:old-region-action` for the configurations `c^{(m)}_X` of
`def:label-data`, under the hypotheses of `lem:label-data-real`, at numbers `Q'` at which
`prop:comparison` holds.  The configurations are continued off their supports by the prescribed data
`F` of layer zero.  On `Y_h ∩ W⁺` the configuration of every stage is a gauge transform of
`e^{ia₀𝓗''}U_{h,1/2}`, with `U_{h,1/2}` formed with `F`, and their weighted actions in `W_h` differ
by at most the bounds of `eq:old-region-action`, with `ω_o = C β e^{-½ δ₂ L M R_{h+1}}`,
`β` the number `Label.oldRegionDeviation`. -/
theorem HasSupportMovedMinimiser.exists_oldRegionAction_realLabelConfig [ConnectedSpace G.carrier]
    (hL28 : 28 ≤ L) (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd)
    {Q' : ComparisonConstants} (hQ' : Q'.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∃ (Cs C₁ : ℝ) (eMc₀ : ℕ), 1 ≤ Cs ∧ 0 ≤ C₁ ∧
      ∀ ⦃eMc : ℕ⦄ ⦃c₉ B₈ c₁₀ C₁₄ : ℝ⦄ ⦃Kd' : BackgroundFieldNumbers⦄
      ⦃Q : LocalisedBackgroundConstants⦄, eMc₀ ≤ eMc → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ →
      K.TwoMinimisersComparison hr hG eMc Kd' Q →
    ∃ a₀ δ C₀ : ℝ, 0 < a₀ ∧ 0 < δ ∧ 0 ≤ C₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∃ c₁₀' cX : ℝ, 0 < c₁₀' ∧ c₁₀' ≤ c₁₀ ∧ 0 < cX ∧
      ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G),
        𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
        (hX : ℓ.IsSmallOld P.toOperationParams X), P.aStar = a →
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀' →
      Label.labelDataSize C P n δ ε ≤ cX →
      ∀ (R : SignedPerm (Fin 4)) (V : GField G (C.cellNum n)) (F : Data G C.toScales)
        (B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ)
        (B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG),
      hX.IsRealFields hL 𝔫 ε V F B' B →
      ∃ W : Data G C.toScales,
        W.toComplex = hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V V.toConfig B'
              F.toComplex ∧
        ∀ m, P.oldOrder n + m ≤ n →
          ℓ.HasOldRegionForm P.toOperationParams X ((hX.realLabelConfig hL 𝔫 W B m).extend
            F.background)
              ((ℓ.boxHalfMinimiser P X 𝔫 F).extend F.background) ((L : ℝ) ^ 2 * (K.B₃ * P.aStar))
              (C₁ * Label.oldRegionDeviation C P n K.B₃ Cs C₀ ε *
                Real.exp (-(Q'.δ₂ / 2 * (L * C.M * C.R (P.oldOrder n + 1))))) ∧
            ℓ.HasOldRegionActionBounds P.toOperationParams X
              ((hX.realLabelConfig hL 𝔫 W B m).extend F.background)
              ((ℓ.boxHalfMinimiser P X 𝔫 F).extend F.background) ((L : ℝ) ^ 2 * (K.B₃ * P.aStar))
              (C₁ * Label.oldRegionDeviation C P n K.B₃ Cs C₀ ε *
                Real.exp (-(Q'.δ₂ / 2 * (L * C.M * C.R (P.oldOrder n + 1))))) := by
  obtain ⟨a', ρ, C₁, eMc₀, ha', ha₁', hBa', hρ, hC₁, Hact⟩ := hK.exists_oldRegionAction hQ'
  obtain ⟨Cs, hCs, H⟩ := hS.exists_isOldRegionConfig_realLabelConfig hL28 hK
  refine ⟨Cs, C₁, eMc₀, hCs, hC₁, fun eMc c₉ B₈ c₁₀ C₁₄ Kd' Q heMc hMc hc hb hQ ↦ ?_⟩
  obtain ⟨a₀, δ, C₀, ha₀, hδ, hC₀, H⟩ := H hMc hc hb hQ
  have hB₃ := K.B₃_pos
  have hCs₀ : 0 < Cs := zero_lt_one.trans_le hCs
  refine ⟨min a₀ (min a' (ρ / (8 * (Cs * K.B₃)))), δ, C₀, by positivity, hδ, hC₀,
    fun a ha haa ↦ ?_⟩
  simp only [le_min_iff] at haa
  obtain ⟨haa₀, haa', haa₂⟩ := haa
  rw [le_div_iff₀ (by positivity)] at haa₂
  obtain ⟨c₁₀', cX, hc₁₀', hle, hcX, H⟩ := H a ha haa₀
  refine ⟨c₁₀', min cX (ρ / (4 * (1 + C₀))), hc₁₀', hle, by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε h16 h5 hsize R V F B' B hreal
  obtain ⟨hsX, hsρ⟩ := le_min_iff.1 hsize
  obtain ⟨hs7, hsn, -⟩ := Label.le_of_labelDataSize_le hε.le hsρ
  obtain ⟨W, hW, hconf⟩ := H C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε h16 h5 hsX R V F B' B hreal
  refine ⟨W, hW, fun m hm ↦ ?_⟩
  obtain ⟨Bm, hBm, -⟩ := hconf m hm
  have hB₃a : K.B₃ * P.aStar ≤ K.B₃ * a' :=
    mul_le_mul_of_nonneg_left (hPa.trans_le haa') hB₃.le
  refine Hact heMc h𝔫 hL hX (hPa.trans_le haa') ⟨hreal.isRegularData, hreal.isRegularData.mono
    ((hPa.trans_le (haa'.trans ha₁')).trans h𝔫.a₁v_eq.ge)⟩
    { hBm with isCritical := hBm.isCritical.mono (by linarith) } ?_
  have h₁ := mul_le_mul_of_nonneg_left hs7 hC₀
  have h₂ : (1 + C₀) * (ρ / (4 * (1 + C₀))) = ρ / 4 := by field_simp
  rw [Label.oldRegionDeviation]
  nlinarith

end Config

end CoreLean.WilsonLoop
