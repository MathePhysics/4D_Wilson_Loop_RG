module

public import CoreLean.WilsonLoop.Core.ComponentSupport
public import CoreLean.WilsonLoop.Core.MinimiserSettingLocalised
public import CoreLean.WilsonLoop.Core.DomainPlaquettes
public import CoreLean.WilsonLoop.Core.LinkRestriction
public import CoreLean.WilsonLoop.Core.StageBoundaryRegion

/-!
# The data of `U_{𝖸_X}` near the new background — `prop:preparatory-tests`(v)

Let `Û = U^{(m+1)}_{n,X}` be the new background of the stage `m`, `j = h + m`, with the properties
`Label.IsSmallOld.StageNewBackground` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of
`prop:preparatory-tests`), and `𝖸_X = W_j^{∼10} \ (Z_j ∩ X)` the region of the test (v).  On `𝖸_X`
the field `Û` is critical for the sequence of `U_{𝖸_X}` and its own averages, and in its axial
gauge.  This file bounds the deviation of the data of `U_{𝖸_X}` from these averages.

## Main definitions

* `HistoryTests.MinimiserSetting.stageBoundarySupport`: `𝖸_X` as a support of its sequence.

## Main statements

Under `Label.IsSmallOld.StageNewBackground`, with the bounds `α` and `ν`:

* `bondDeviation_straightExt_le`: the averages `M^i(Q^{s*}_l V_l)` deviate from `M^i(Û)` by at most
  `C_s α + ν` in a part of the layer `l` of the stage.
* `bondDeviation_stageBoundaryData_le_of_mem_layerBonds`: the data of `U_{𝖸_X}` deviate from the
  averages of `Û` by at most `ν` at the bonds of the stage.
* `deviationOnLayersLe_stageBoundaryData`: they deviate by at most `C_s α + ν` everywhere.
* `isCritical_restrict_stageBoundaryRegion`, `isRegularData_averages_stageBoundaryRegion`,
  `isAxialGaugeOn_stageBoundaryRegion`: the properties of `Û` on `𝖸_X`.
* `Label.IsSmallOld.exists_isRegularData_stageBoundaryData`: the data of `U_{𝖸_X}` are regular.

## Implementation notes

The Core applies `lem:two-averages` twice, to compare `U_{𝖸_X}` with `U^{(m)}_{n,X}` on `𝖸_X` and
`U^{(m)}_{n,X}` with `Û` on `X`.  Here the data of `U_{𝖸_X}` are compared with the averages of `Û`
itself, so that one application of the lemma, on `𝖸_X`, suffices.

## References

* Core, `prop:preparatory-tests`(v) and its proof ("the bonds which meet `Ω_{j+1}`"),
  `cor:axial-straight`, `thm:background-field`(iii), `prop:comparison`(i).
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator ENNReal

namespace CoreLean.WilsonLoop

open GaugeGroup Cubes

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {C : CubeSystem} {n : ℕ}
  {ℓ : Label C n} {X : Finset (C.pi n ℓ.ord_le).Idx} {𝔫 : StageNumbers C G} {r : ℝ} {L eMc : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-! ### `𝖸_X` as a support -/

namespace HistoryTests.MinimiserSetting

omit [CompactSpace G.carrier] [NeZero N] in
/-- `𝖸_X` is a union of cubes of the side `L M_c`. -/
theorem isUnion_grid_stageBoundaryRegion (hg : 𝔫.cubeTest.eMc + 1 ≤ C.mT + C.k) {j : ℕ}
    (hj : j < n) : (C.grid (𝔫.cubeTest.eMc + 1) hg).IsUnion (ℓ.stageBoundaryRegion X j) :=
  (Label.IsSmallOld.isUnion_stageBoundaryRegion hj).of_dvd (Scales.grid_side_dvd _ _
    (((Nat.le_succ _).trans 𝔫.eMc_add_two_le).trans (Nat.le_add_right ..)))

variable (ℓ X) in
/-- **`𝖸_X` as a support of the sequence of `U_{𝖸_X}`** (Core, `prop:preparatory-tests`(v),
`def:support`): in the setting of `thm:minimiser` for the tests, `𝖸_X`, a union of cubes of `π_j`,
is a support of the sequence localised to it (`MinimiserSetting.localisedSupport`), for the numbers
`M₁`, `R₂` of `K`. -/
def stageBoundarySupport (hS : 𝔫.MinimiserSetting K hr hG eMc) {j : ℕ} (hj : j < n) :
    (ℓ.stageBoundarySeq X 𝔫 j hj).Support K.eM₁ hS.eM₁_le K.R₂ :=
  hS.localisedSupport hS.eMc_eq.ge hS.cubeTest_M₁_pos
    (hg := ((Nat.le_succ _).trans 𝔫.eMc_add_two_le).trans (C.eM_le_mT.trans (Nat.le_add_right ..)))
    (isUnion_grid_stageBoundaryRegion _ hj)

/-- The sites of the support `stageBoundarySupport` are those of `𝖸_X`. -/
@[simp]
theorem stageBoundarySupport_sites (hS : 𝔫.MinimiserSetting K hr hG eMc) {j : ℕ} (hj : j < n) :
    (hS.stageBoundarySupport ℓ X hj).sites = ℓ.stageBoundaryRegion X j :=
  rfl

variable (ℓ X) in
/-- **The hypotheses of `thm:minimiser` hold for the sequence of `U_{𝖸_X}` on `𝖸_X`** (Core,
`prop:preparatory-tests`(v), `thm:support`), in the setting of `thm:minimiser` for the tests. -/
theorem minimiserHyp_stageBoundarySeq (hS : 𝔫.MinimiserSetting K hr hG eMc) {j : ℕ} (hj : j < n) :
    (ℓ.stageBoundarySeq X 𝔫 j hj).MinimiserHyp 𝔫.cubeTest.hr (ℓ.stageBoundaryRegion X j)
      𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v K.B₃ :=
  hS.minimiserHyp hS.eMc_eq.ge _ (hS.stageBoundarySupport ℓ X hj)

end HistoryTests.MinimiserSetting

namespace Label.IsSmallOld

variable {P : ROperationParams} {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L} {m : ℕ}
  {α ν : ℝ} {hm : P.oldOrder n + m < n} {W : Data G C.toScales} {Cs cs : ℝ}

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The region `𝖸_X` lies in the support `X ∩ W⁺`**: it lies in `Ω_j`, `j ≥ h ≥ 1`. -/
theorem stageBoundaryRegion_subset_componentSupport (hX : ℓ.IsSmallOld P.toOperationParams X)
    {j : ℕ} (hj : P.oldOrder n ≤ j) (hjn : j < n) :
    ℓ.stageBoundaryRegion X j ⊆ ℓ.componentSupport X := fun x hx ↦
  mem_componentSupport.2 ⟨hX.stageBoundaryRegion_subset_unionSites hj hjn hx,
    ℓ.hasCollar_supportPlus.Ω_one_subset (ℓ.toDomainSeq.Ω_anti
      (hX.isActive.one_le_oldOrder.trans hj) (hX.stageBoundaryRegion_subset_Ω hj hjn hx))⟩

/-! ### The data in a layer -/

/-- **The averages of the straight extension of a datum of the stage near those of `Û`** (Core, the
proof of `prop:preparatory-tests`(v); `cor:axial-straight`): let `Y ⊂ X ∩ W⁺` be a union of blocks
of points of `T^{(l)}` in the domain of the index `l` of the localised `m`-th sequence which does
not meet the next domain of the `m`-th sequence.  Then `M^i(Q^{s*}_l V^{(m)}_l)`, `i ≤ l`, deviates
from `M^i(Û)` by at most `C_s α + ν` at the bonds in `Y`. -/
theorem StageNewBackground.bondDeviation_straightExt_le
    (hU : hX.StageNewBackground hL 𝔫 α ν m hm W) (hS : 𝔫.MinimiserSetting K hr hG eMc)
    (h𝔱 : 𝔫.UsesMeanTransports) (hs : IsAxialStraightConstants hr hG Cs cs) (hα₀ : 0 ≤ α)
    (hα : α ≤ cs) (hν : 0 ≤ ν) {l : ℕ} {hl : l ≤ C.k} {Y : Finset (Site C.size)}
    (hY : (C.cells l hl).IsUnion Y) (hYX : Y ⊆ ℓ.componentSupport X)
    (hYΩ : Y ⊆ (hX.stageLocalSeq hL 𝔫 m).Ω l)
    (hYΩ' : ∀ x ∈ Y, x ∉ (hX.stageSeq hL m).Ω (l + 1)) {i : ℕ} (hi : i ≤ l)
    {c : Fin 4 × Site (C.cellNum i)} (hc : c ∈ C.bondsWithin i (hi.trans hl) Y) :
    bondDeviation (fieldAverage C.toScales 𝔫.cubeTest.hr i (hi.trans hl)
        (straightExt C.toScales l hl (W l)))
      (Data.averages 𝔫.cubeTest.hr (hX.stageNewField hL 𝔫 m hm W) i) c ≤
        ENNReal.ofReal (Cs * α + ν) := by
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  have ht : TransportRule.ofRetained C.toScales hr hG .mean = 𝔫.𝔱 := by
    rw [TransportRule.ofRetained_mean]
    exact h𝔱.symm
  have hΩ := hYΩ.trans (hX.stageLocalSeq_Ω_subset_succ hL 𝔫 m l)
  have hax : (hX.stageLocalSeq hL 𝔫 (m + 1)).IsAxialGauge 𝔫.𝔱 𝔫.cubeTest.hr
      (hX.stageNewField hL 𝔫 m hm W) := by
    have h := hU.isAxialGaugeOn
    rwa [stageNewField, SupportField.restrict_extend] at h
  rw [Data.averages_apply_of_le _ _ (hi.trans hl)]
  refine hs.bondDeviation_straightExt_le .mean hY hα₀ hα
    (fun x μ ρ hx ↦ hU.plaqDev_le l hl x μ ρ (hx.trans (subset_inter hYX hΩ)))
    (fun x hx k hk ↦ ?_) hν (fun b hb ↦ ?_) hi hc
  · rw [ht]
    exact hax x k (hk.trans_le (((DomainSeq.toDomSeq _).mem_iff x l).1
      ((DomainSeq.mem_toDomSeq_Ω _).2 (hΩ hx))))
  · obtain ⟨hb₁, hb₂⟩ := Scales.mem_bondsWithin.1 hb
    have hsub (i : ℕ) : (hX.stageLocalSeq hL 𝔫 m).Ω i ⊆ (hX.stageSeq hL m).Ω i :=
      DomainSeq.localisedSeq_Ω_subset i
    have h := hU.deviationOnLayersLe l hl b ((DomainSeq.mem_layerBonds _).2
      ⟨.inl (hYΩ hb₁), fun h ↦ hYΩ' _ hb₁ (hsub _ h), fun h ↦ hYΩ' _ hb₂ (hsub _ h)⟩)
      (hYX hb₁) (hYX hb₂)
    rwa [bondDeviation_congr (hX.stageLocalData_of_mem hL 𝔫 hl ((DomainSeq.mem_layerBonds _).2
      ⟨.inl (hsub _ (hYΩ hb₁)), hYΩ' _ hb₁, hYΩ' _ hb₂⟩))
      (congrFun₂ (Data.averages_apply_of_le _ _ hl) _ _)] at h

/-! ### The data of `U_{𝖸_X}` -/

omit [NeZero N] in
/-- **The data of `U_{𝖸_X}` at the bonds of the stage** (Core, the proof of
`prop:preparatory-tests`(v)): at the bonds in `𝖸_X` of the layers of the localised `m`-th sequence
they deviate from the averages of `Û` by at most `ν`, as they are the data of the stage there
(`stageBoundaryData_eq_stageLocalData`).  The bonds of the layers of the sequence of `𝖸_X` far from
the complement of `𝖸_X` are such bonds (`mem_layerBonds_stageLocalSeq_of_notMem_collarBonds`). -/
theorem StageNewBackground.bondDeviation_stageBoundaryData_le_of_mem_layerBonds
    (hU : hX.StageNewBackground hL 𝔫 α ν m hm W) {i : ℕ} {hi : i ≤ C.k}
    {c : Fin 4 × Site (C.cellNum i)}
    (h₁ : (C.cells i hi).centre c.2 ∈ ℓ.stageBoundaryRegion X (P.oldOrder n + m))
    (h₂ : (C.cells i hi).centre (c.2 + unit _ c.1) ∈ ℓ.stageBoundaryRegion X (P.oldOrder n + m))
    (hcX : c ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi) :
    bondDeviation (ℓ.stageBoundaryData 𝔫 (P.oldOrder n + m) hm W i)
      (Data.averages 𝔫.cubeTest.hr (hX.stageNewField hL 𝔫 m hm W) i) c ≤ ENNReal.ofReal ν := by
  have hYX := hX.stageBoundaryRegion_subset_componentSupport (Nat.le_add_right _ _) hm
  exact (bondDeviation_congr (hX.stageBoundaryData_eq_stageLocalData hL 𝔫 hm W h₁ h₂ hcX)
    rfl).trans_le (hU.deviationOnLayersLe i hi c hcX (hYX h₁) (hYX h₂))

/-- **The data of `U_{𝖸_X}` at the bonds which are not bonds of the stage** (Core, the proof of
`prop:preparatory-tests`(v)): they are averages of the straight extension of `V_{j+1}`, if both ends
lie in `Ω_{j+1}`, or of `V_j`, if none does (`mem_Ω_succ_iff_of_mem_layerBonds`), and deviate from
the averages of `Û` by at most `C_s α + ν` (`bondDeviation_straightExt_le`). -/
theorem StageNewBackground.bondDeviation_stageBoundaryData_le_of_notMem_layerBonds
    (hU : hX.StageNewBackground hL 𝔫 α ν m hm W) (hS : 𝔫.MinimiserSetting K hr hG eMc)
    (h𝔱 : 𝔫.UsesMeanTransports) (hs : IsAxialStraightConstants hr hG Cs cs) (hα₀ : 0 ≤ α)
    (hα : α ≤ cs) (hν : 0 ≤ ν) {i : ℕ} {hi : i ≤ C.k} {c : Fin 4 × Site (C.cellNum i)}
    (hc : c ∈ (ℓ.stageBoundarySeq X 𝔫 (P.oldOrder n + m) hm).layerBonds i hi)
    (h₁ : (C.cells i hi).centre c.2 ∈ ℓ.stageBoundaryRegion X (P.oldOrder n + m))
    (h₂ : (C.cells i hi).centre (c.2 + unit _ c.1) ∈ ℓ.stageBoundaryRegion X (P.oldOrder n + m))
    (hcX : c ∉ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi) :
    bondDeviation (ℓ.stageBoundaryData 𝔫 (P.oldOrder n + m) hm W i)
      (Data.averages 𝔫.cubeTest.hr (hX.stageNewField hL 𝔫 m hm W) i) c ≤
        ENNReal.ofReal (Cs * α + ν) := by
  have hk := hm.trans_le ℓ.ord_le
  have hYX := hX.stageBoundaryRegion_subset_componentSupport (Nat.le_add_right _ _) hm
  have hYc : (C.cells (P.oldOrder n + m + 1) hk).IsUnion
      (ℓ.stageBoundaryRegion X (P.oldOrder n + m)) :=
    (isUnion_stageBoundaryRegion hm).of_dvd
      (Scales.grid_side_dvd _ _ (by have := 𝔫.eMc_add_two_le; omega))
  have hΩc := ℓ.toDomainSeq.isUnion_cells hk
  obtain ⟨hij, hiff, hn⟩ := hX.mem_Ω_succ_iff_of_mem_layerBonds hL 𝔫 hm hc h₁ h₂ hcX
  by_cases hcΩ : (C.cells i hi).centre c.2 ∈ ℓ.Ω (P.oldOrder n + m + 1)
  · -- both ends in `Ω_{j+1}`, `j + 1 < n`
    have hjn : P.oldOrder n + m + 1 < n := lt_of_le_of_ne hm fun h ↦ hn h hcΩ
    have hdata : ℓ.stageBoundaryData 𝔫 (P.oldOrder n + m) hm W i c.1 c.2 = _ :=
      DomainSeq.boundaryData_of_mem hi (Scales.mem_bondsMeeting.2 (.inl hcΩ))
    refine (bondDeviation_congr hdata rfl).trans_le ?_
    refine hU.bondDeviation_straightExt_le hS h𝔱 hs hα₀ hα hν (hYc.inter hΩc)
      (inter_subset_left.trans hYX)
      (hX.stageBoundaryRegion_inter_Ω_subset_stageLocalSeq_Ω hL 𝔫 hm hjn) (fun x hx h ↦ ?_)
      (Nat.le_succ_of_le hij)
      (Scales.mem_bondsWithin.2 ⟨mem_inter.2 ⟨h₁, hcΩ⟩, mem_inter.2 ⟨h₂, hiff.1 hcΩ⟩⟩)
    have := hX.le_of_mem_stageΩ_of_mem_stageBoundaryRegion hm (mem_inter.1 hx).1 h
    omega
  · -- no end in `Ω_{j+1}`
    have hdata : ℓ.stageBoundaryData 𝔫 (P.oldOrder n + m) hm W i c.1 c.2 = _ :=
      DomainSeq.boundaryData_of_notMem hi fun h ↦
        (Scales.mem_bondsMeeting.1 h).elim hcΩ (hcΩ ∘ hiff.2)
    refine (bondDeviation_congr hdata rfl).trans_le ?_
    refine hU.bondDeviation_straightExt_le hS h𝔱 hs hα₀ hα hν
      ((hYc.sdiff hΩc).of_dvd (Scales.cells_side_dvd_cells hk.le hk (Nat.le_succ _)))
      (sdiff_subset.trans hYX) (hX.stageBoundaryRegion_sdiff_Ω_subset_stageLocalSeq_Ω hL 𝔫 hm)
      (fun x hx h ↦ ?_) hij
      (Scales.mem_bondsWithin.2 ⟨mem_sdiff.2 ⟨h₁, hcΩ⟩, mem_sdiff.2 ⟨h₂, hcΩ ∘ hiff.2⟩⟩)
    exact (mem_sdiff.1 hx).2 ((hX.mem_stageΩ_iff_of_mem_stageBoundaryRegion hm
      (mem_sdiff.1 hx).1 le_rfl).1 h)

/-- **The data of `U_{𝖸_X}` near the averages of `Û`** (Core, the proof of
`prop:preparatory-tests`(v)): on the layers of the sequence of `𝖸_X` the deviation is at most
`C_s α + ν`; it is at most `ν` at the bonds of the stage. -/
theorem StageNewBackground.deviationOnLayersLe_stageBoundaryData
    (hU : hX.StageNewBackground hL 𝔫 α ν m hm W) (hS : 𝔫.MinimiserSetting K hr hG eMc)
    (h𝔱 : 𝔫.UsesMeanTransports) (hs : IsAxialStraightConstants hr hG Cs cs) (hα₀ : 0 ≤ α)
    (hα : α ≤ cs) (hν : 0 ≤ ν) :
    (ℓ.stageBoundaryData 𝔫 (P.oldOrder n + m) hm W).DeviationOnLayersLe
      (ℓ.stageBoundarySeq X 𝔫 (P.oldOrder n + m) hm) (ℓ.stageBoundaryRegion X (P.oldOrder n + m))
      (Data.averages 𝔫.cubeTest.hr (hX.stageNewField hL 𝔫 m hm W)) (Cs * α + ν) := by
  intro i hi c hc h₁ h₂
  by_cases hcX : c ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi
  · exact (hU.bondDeviation_stageBoundaryData_le_of_mem_layerBonds h₁ h₂ hcX).trans
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left
        (mul_nonneg (zero_le_one.trans hs.one_le) hα₀)))
  · exact hU.bondDeviation_stageBoundaryData_le_of_notMem_layerBonds hS h𝔱 hs hα₀ hα hν hc h₁ h₂ hcX

/-! ### `Û` on `𝖸_X` -/

/-- **`Û` is critical on `𝖸_X` for the sequence of `𝖸_X` and its averages** (Core, the proof of
`prop:preparatory-tests`(v), `prop:comparison`(i)). -/
theorem StageNewBackground.isCritical_restrict_stageBoundaryRegion
    (hU : hX.StageNewBackground hL 𝔫 α ν m hm W) (hS : 𝔫.MinimiserSetting K hr hG eMc) :
    IsCritical 𝔫.cubeTest.hr (ℓ.stageBoundarySeq X 𝔫 (P.oldOrder n + m) hm)
      (ℓ.stageBoundaryRegion X (P.oldOrder n + m)) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v
      (Data.averages 𝔫.cubeTest.hr (hX.stageNewField hL 𝔫 m hm W))
      (SupportField.restrict _ (hX.stageNewField hL 𝔫 m hm W)) :=
  have H := hS.minimiserHyp_stageLocalSeq hX hL m
  have H' := hS.minimiserHyp_stageBoundarySeq ℓ X hm
  hU.isCritical_averages.restrict_averages_of_Ω_subset (hX.stageBoundarySeq_Ω_subset hL 𝔫 hm)
    H.two_mul_L_le H'.two_mul_L_le H.hasCollar H'.hasCollar
    (hX.stageBoundaryRegion_subset_componentSupport (Nat.le_add_right _ _) hm)

/-- **`Û` is on `𝖸_X` in the axial gauge of the sequence of `𝖸_X`** (Core, the proof of
`prop:preparatory-tests`(v)), for any data off `𝖸_X`. -/
theorem StageNewBackground.isAxialGaugeOn_stageBoundaryRegion
    (hU : hX.StageNewBackground hL 𝔫 α ν m hm W) (hS : 𝔫.MinimiserSetting K hr hG eMc)
    (V : Data G C.toScales) :
    (ℓ.stageBoundarySeq X 𝔫 (P.oldOrder n + m) hm).IsAxialGaugeOn
      (ℓ.stageBoundaryRegion X (P.oldOrder n + m)) 𝔫.𝔱 𝔫.cubeTest.hr V
      (SupportField.restrict _ (hX.stageNewField hL 𝔫 m hm W)) :=
  hU.isAxialGaugeOn.restrict_of_Ω_subset (fun i ↦ (hX.stageBoundarySeq_Ω_subset hL 𝔫 hm i).trans
      (hX.stageLocalSeq_Ω_subset_succ hL 𝔫 m i))
    (hS.stageSupport hX hL (m + 1)).Ω_one_subset (hS.stageBoundarySupport ℓ X hm).Ω_one_subset

/-- **The averages of `Û` are regular on `𝖸_X`** for the sequence of `𝖸_X`, with the constant
`2 L² α`, for `L² α ≤ c₂` (Core, the proof of `prop:preparatory-tests`(v),
`prop:regular-averages`). -/
theorem StageNewBackground.isRegularData_averages_stageBoundaryRegion
    (hU : hX.StageNewBackground hL 𝔫 α ν m hm W) (hS : 𝔫.MinimiserSetting K hr hG eMc)
    (hα₀ : 0 ≤ α) (hα : (C.L : ℝ) ^ 2 * α ≤ regAvgSmallConst G 𝔫.cubeTest.r C.L) :
    IsRegularData 𝔫.cubeTest.hr (ℓ.stageBoundarySeq X 𝔫 (P.oldOrder n + m) hm)
      (ℓ.stageBoundaryRegion X (P.oldOrder n + m))
      (Data.averages 𝔫.cubeTest.hr (hX.stageNewField hL 𝔫 m hm W)) (2 * ((C.L : ℝ) ^ 2 * α)) :=
  have H' := hS.minimiserHyp_stageBoundarySeq ℓ X hm
  DomainSeq.HasSmallPlaquettesOn.isRegularData_averages
    (D := hX.stageLocalSeq hL 𝔫 (m + 1)) hU.plaqDev_le 𝔫.cubeTest.hr H'.two_mul_L_le
    (fun i ↦ (hX.stageBoundarySeq_Ω_subset hL 𝔫 hm i).trans
      (hX.stageLocalSeq_Ω_subset_succ hL 𝔫 m i))
    (hX.stageBoundaryRegion_subset_componentSupport (Nat.le_add_right _ _) hm) H'.hasCollar hα₀ hα

/-- **The data of `U_{𝖸_X}` are regular** (Core, `prop:preparatory-tests`(v)): there are `c > 0` and
`A ≥ 1`, which depend on `G`, `r_G` and `L` only, such that under the properties
`StageNewBackground` with bounds `α`, `ν` with `2 L² α + C_s α + ν ≤ c`, `α ≤ c_s` and `L² α ≤ c₂`,
the data are regular on `𝖸_X` for the sequence of `𝖸_X`, with the constant
`A (2 L² α + C_s α + ν)`. -/
theorem exists_isRegularData_stageBoundaryData (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {eMc : ℕ} {K : MinimiserConstants G r L} {C : CubeSystem}
      {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L} {m : ℕ}
        {hm : P.oldOrder n + m < n} {W : Data G C.toScales} {Cs cs α ν : ℝ},
        IsAxialStraightConstants hr hG Cs cs → 0 ≤ α → α ≤ cs → 0 ≤ ν →
        (L : ℝ) ^ 2 * α ≤ regAvgSmallConst G r L →
        2 * ((L : ℝ) ^ 2 * α) + (Cs * α + ν) ≤ c → hX.StageNewBackground hL 𝔫 α ν m hm W →
        IsRegularData 𝔫.cubeTest.hr (ℓ.stageBoundarySeq X 𝔫 (P.oldOrder n + m) hm)
          (ℓ.stageBoundaryRegion X (P.oldOrder n + m))
          (ℓ.stageBoundaryData 𝔫 (P.oldOrder n + m) hm W)
          (A * (2 * ((L : ℝ) ^ 2 * α) + (Cs * α + ν))) := by
  obtain ⟨c, A, hc, hA, h⟩ := exists_isRegularData_of_deviationOnLayersLe hr hG L
  refine ⟨c, A, hc, hA, ?_⟩
  intro eMc K C 𝔫 hS h𝔱 n ℓ P X hX hL m hm W Cs cs α ν hs hα₀ hα hν hαL hsum hU
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  have hCs := zero_le_one.trans hs.one_le
  have hsα : 0 ≤ Cs * α + ν := by positivity
  have hLα : 0 ≤ 2 * ((C.L : ℝ) ^ 2 * α) := by positivity
  have hR₂ := K.twentyOne_mul_le_R₂
  have := K.one_lt_L
  have H₁ := (hU.isRegularData_averages_stageBoundaryRegion hS hα₀ hαL).mono
    (le_add_of_nonneg_right hsα)
  have H₂ := (hU.deviationOnLayersLe_stageBoundaryData hS h𝔱 hs hα₀ hα hν).mono
    (le_add_of_nonneg_left hLα) subset_rfl
  have he := K.two_le_eM₁
  exact h rfl _ (hS.minimiserHyp_stageBoundarySeq ℓ X hm).two_mul_L_le
    (hS.stageBoundarySupport ℓ X hm) (by omega) (by omega) (add_nonneg hLα hsα) hsum H₁ H₂

end Label.IsSmallOld

end CoreLean.WilsonLoop
