module

public import CoreLean.WilsonLoop.Core.CloseTransports
public import CoreLean.WilsonLoop.Core.DeviationBlockBounds
public import CoreLean.WilsonLoop.Core.StageLayer
public import CoreLean.WilsonLoop.Core.StageLayerSupport

/-!
# The tests of the data at a stage — `prop:preparatory-tests`(iv), (vi)

Where the factors of the stage `m`, `j = h + m`, do not vanish, the fields `V^{(m)}_j` have small
transports in the blocks of `T^{(j+1)}` in `D_j`, and small plaquettes at the bonds of `𝖻(D_j)`
(Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `prop:preparatory-tests`(iv), (vi)).  Both follow
from the average `M^j(Û)` of the new background `Û = U^{(m+1)}_{n,X}`, from which `V^{(m)}_j`
deviates by at most `ν` there:

* the transports of `M^j(Û)` in these blocks are `id`, as `Û` is in the axial gauge of its sequence,
  and `lem:close-transports` compares the transports of the two fields;
* the plaquettes of `Û` near `D_j` are bounded by the thresholds of `χ^{(m+1)}_X`, those of
  `M^j(Û)` by `prop:regular-averages`(ii).

## Main statements

* `Label.IsSmallOld.StageNewBackground.axialCutoff_eq_one`: (iv).
* `Label.IsSmallOld.StageNewBackground.plaqDev_le_of_mem_stageFineBonds`: (vi).

## References

* Core, `prop:preparatory-tests`(iv), (vi), `lem:close-transports`, `prop:regular-averages`(ii),
  `eq:preparatory-cascade`, `lem:cascade-factor`(ii).
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator ENNReal

namespace CoreLean.WilsonLoop

open GaugeGroup Cubes

variable {N : ℕ} {G : GaugeGroup N}

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} [CompactSpace G.carrier] {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} {m : ℕ} {α ν : ℝ} {hm : P.oldOrder n + m < n} {W : Data G C.toScales}

/-- **The field `V^{(m)}_j` next to `D_j`**, `j = h + m` (Core, `eq:preparatory-b`): at the bonds of
`T^{(j)}` between points with a number of the scale `j`, it deviates by at most `ν` from the average
`M^j(Û)`. -/
theorem StageNewBackground.bondDeviation_le (hU : hX.StageNewBackground hL 𝔫 α ν m hm W)
    {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))}
    (hb : b ∈ C.bondsWithin _ (hm.trans_le ℓ.ord_le).le (ℓ.cascadeLayer P X (P.oldOrder n + m))) :
    bondDeviation (W (P.oldOrder n + m)) (fieldAverage C.toScales 𝔫.cubeTest.hr (P.oldOrder n + m)
      (hm.trans_le ℓ.ord_le).le (hX.stageNewField hL 𝔫 m hm W)) b ≤ ENNReal.ofReal ν := by
  have hj := (hm.trans_le ℓ.ord_le).le
  obtain ⟨h₁, h₂⟩ := hX.mem_layerBonds_of_mem_bondsWithin hL 𝔫 hm sdiff_subset
    (hX.cascadeLayer_subset_reducedΩ (Nat.le_add_right _ _)) hb
  obtain ⟨hb₁, hb₂⟩ := Scales.mem_bondsWithin.1 hb
  have hsub := hX.cascadeLayer_subset_componentSupport hL (Nat.le_add_right _ m)
  have h := hU.deviationOnLayersLe _ hj b h₂ (hsub hb₁) (hsub hb₂)
  rwa [bondDeviation_congr (hX.stageLocalData_of_mem hL 𝔫 hj h₁)
    (congrFun₂ (Data.averages_apply_of_le _ _ hj) _ _)] at h

/-- **The plaquettes of `Û` next to `D_j`** (Core, the proof of `prop:preparatory-tests`(vi)): where
`χ^{(m+1)}_X` does not vanish at the data of the stage `m + 1`, the plaquettes of
`Û = U^{(m+1)}_{n,X}` between points with a number of the scale `j = h + m` are at most
`e^{κ_s} L² 4^{N₀} ε_j (a₀/a_j)²`, for `ε_{j+1} ≤ 2 ε_j`. -/
theorem plaqDev_stageNewField_le (hκ : 0 < 𝔫.κs)
    (hε : 𝔫.ε (P.oldOrder n + m + 1) ≤ 2 * 𝔫.ε (P.oldOrder n + m))
    (hε' : 𝔫.ε (P.oldOrder n + m) ≠ ⊤)
    (hχ : hX.cascadeFunction hL 𝔫 (m + 1)
      (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W) ≠ 0)
    {x : Site C.size} {μ ρ : Fin 4}
    (hp : plaqCorners x μ ρ ⊆ ℓ.cascadeLayer P X (P.oldOrder n + m)) :
    (plaqDev (hX.stageNewField hL 𝔫 m hm W) (x, μ, ρ) : ℝ) ≤
      Real.exp 𝔫.κs * (C.L : ℝ) ^ 2 * 4 ^ P.startDepth C n * (𝔫.ε (P.oldOrder n + m)).toReal *
        (C.spacing 0 / C.spacing (P.oldOrder n + m)) ^ 2 := by
  refine plaqDev_le_of_forall_mem_plaquettesIn (D := ℓ.cascadeLayer P X (P.oldOrder n + m))
    (by positivity) (fun p hp ↦ ?_) hp
  have hpL := (mem_plaquettesIn.1 hp).2
  have h₁ := hX.plaqDev_le_exp_mul_cascadeThreshold (hL := hL) hκ (by omega) hχ
    (plaquettesIn_mono (sdiff_subset.trans
      (hX.unionSites_sdiff_Ω_subset_componentInterior hm)) hp)
  have h₂ := h₁.trans (mul_le_mul_right
    (hX.cascadeThreshold_succ_le_of_subset_cascadeLayer hL hm hε hpL) _)
  rw [stageNewField, SupportField.plaqDev_extend_congr _ 1 _
    (plaquettesIn_mono
    (hX.cascadeLayer_subset_componentSupport hL (Nat.le_add_right _ m)) hp)]
  rw [CubeSystem.cascadeNumber, ← ENNReal.ofReal_toReal hε', ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_coe_nnreal] at h₂
  exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h₂).trans_eq (by ring)

variable [NeZero N]

/-- **`prop:preparatory-tests`(iv)** (Core): let `Û = U^{(m+1)}_{n,X}` have the properties
`StageNewBackground` with the bounds `α` and `ν`, let the rule `𝔱` have close transports at the
threshold `t` (`lem:close-transports`), and let `0 ≤ α ≤ c₂` (the constant of
`prop:regular-averages`(ii)), `2 α ≤ t`, `ν ≤ t` and `48 π L ν < ε_j`, `j = h + m`.  Then
`‖V^{(m)}_j(y, x) - 1‖ < ε_j` for the points `y` of `T^{(j+1)}` in `D_j` and `x ∈ B¹(y)`, that is
`χ_Ax(D_j^{(j+1)}, V^{(m)}_j) = 1`. -/
theorem StageNewBackground.axialCutoff_eq_one (hU : hX.StageNewBackground hL 𝔫 α ν m hm W)
    {t : ℝ} (h𝔱 : 𝔫.𝔱.HasCloseTransports t) (hα : 0 ≤ α)
    (hα' : α ≤ regAvgSmallConst G 𝔫.cubeTest.r C.L) (hαt : 2 * α ≤ t) (hν : 0 ≤ ν) (hνt : ν ≤ t)
    (hνε : 48 * Real.pi * C.L * ν < (𝔫.ε (P.oldOrder n + m)).toReal) :
    𝔫.𝔱.axialCutoff (P.oldOrder n + m) (hm.trans_le ℓ.ord_le) (𝔫.ε (P.oldOrder n + m)).toReal
      ((C.cells (P.oldOrder n + m + 1) (hm.trans_le ℓ.ord_le)).pointsIn
        (ℓ.stageDomain P.toOperationParams X (P.oldOrder n + m))) (W (P.oldOrder n + m)) = 1 := by
  have hj := hm.trans_le ℓ.ord_le
  have hD := (hX.isUnion_stageDomain hm).of_dvd (C.cells_side_dvd_pi hj)
  have hDΩ : ℓ.stageDomain P.toOperationParams X (P.oldOrder n + m) ⊆
      (hX.stageLocalSeq hL 𝔫 (m + 1)).Ω (P.oldOrder n + m + 1) := fun x hx ↦ by
    obtain ⟨hxX, hxΩ⟩ := mem_inter.1 hx
    refine (hX.mem_stageLocalSeq_Ω_iff hL 𝔫 (m + 1) hm
      (hX.unionSites_sdiff_Ω_subset_componentInterior hm
        (mem_sdiff.2 ⟨hxX, (mem_sdiff.1 hxΩ).2⟩))).2 ?_
    rw [stageΩ_of_le (by omega)]
    exact (mem_sdiff.1 hxΩ).1
  -- a point of `T^{(j)}` whose block has its centre in `D_j` lies in `D_j`
  have hmem (z : Site (C.cellNum (P.oldOrder n + m))) := hD.centre_mem_iff_centre_parent_mem
    (Scales.cells_side_dvd_cells hj.le hj (Nat.le_succ _)) z
  refine 𝔫.𝔱.axialCutoff_eq_one _ _ fun z hz ↦ ?_
  have hz' := CubeGrid.mem_pointsIn.1 (Scales.mem_offCentrePoints.1 hz).1
  have key := h𝔱.norm_transport_mul_inv_sub_one_le hj (V := W (P.oldOrder n + m)) (z := z)
    (V₀ := fieldAverage C.toScales 𝔫.cubeTest.hr (P.oldOrder n + m) hj.le
      (hX.stageNewField hL 𝔫 m hm W)) (α := ν) (fun x μ ρ hx ↦ ?_) (fun μ x hx hx' ↦ ?_) hνt
  · have hax : (hX.stageLocalSeq hL 𝔫 (m + 1)).IsAxialGauge 𝔫.𝔱 𝔫.cubeTest.hr
        (hX.stageNewField hL 𝔫 m hm W) := by
      have h := hU.isAxialGaugeOn
      rwa [stageNewField, SupportField.restrict_extend] at h
    rw [hax.transport_fieldAverage_eq_one hj (hDΩ ((hmem z).2 hz')), inv_one, mul_one] at key
    exact key.trans_lt hνε
  · refine (plaqDev_fieldAverage_le_two_mul_of_le C.toScales 𝔫.cubeTest.hr hj hD le_rfl hα hα'
      (fun x μ ρ hx ↦ hU.plaqDev_le _ hj x μ ρ
        (hx.trans (subset_inter
          (hX.stageDomain_subset_componentSupport hL (Nat.le_add_right _ m) hm) hDΩ)))
            (Nat.le_succ _) _ fun y hy ↦ ?_).trans hαt
    obtain ⟨w, hw, rfl⟩ := DomainSeq.exists_centre_eq_of_mem_plaqCornerSites hy
    exact (hmem w).2 (hx w hw ▸ hz')
  · have h := hU.bondDeviation_le (b := (μ, x)) (Scales.bondsWithin_mono
      (hX.stageDomain_subset_cascadeLayer hL (Nat.le_add_right _ _) hm)
      (Scales.mem_bondsWithin.2 ⟨(hmem x).2 (hx ▸ hz'), (hmem _).2 (hx' ▸ hz')⟩))
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hν)

/-- **`prop:preparatory-tests`(vi)** (Core): let `Û = U^{(m+1)}_{n,X}` have the properties
`StageNewBackground` with a bound `ν` of the deviation of the data, let `χ^{(m+1)}_X` not vanish at
the data of the stage `m + 1`, `ε_{j+1} ≤ 2 ε_j` and `ε_j < ∞`, `j = h + m`, and let
`2 e^{κ_s} L² 4^{N₀} ε_j ≤ δ̄` (`lem:cascade-factor`(ii)), `4 ν ≤ δ̄` and `δ̄ ≤ 2 c₂` (the constant
of `prop:regular-averages`(ii)).  Then the plaquettes of the data `V^{(m)}` in the layer `j` of the
sequence of the stage `m` which contain a bond of `𝖻(D_j)` are at most `2 δ̄`. -/
theorem StageNewBackground.plaqDev_le_of_mem_stageFineBonds
    (hU : hX.StageNewBackground hL 𝔫 α ν m hm W) (hκ : 0 < 𝔫.κs) (hν : 0 ≤ ν)
    (hε : 𝔫.ε (P.oldOrder n + m + 1) ≤ 2 * 𝔫.ε (P.oldOrder n + m))
    (hε' : 𝔫.ε (P.oldOrder n + m) ≠ ⊤)
    (hχ : hX.cascadeFunction hL 𝔫 (m + 1)
      (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W) ≠ 0)
    {δbar : ℝ} (hδ : 2 * Real.exp 𝔫.κs * (C.L : ℝ) ^ 2 * 4 ^ P.startDepth C n *
      (𝔫.ε (P.oldOrder n + m)).toReal ≤ δbar)
    (hνδ : 4 * ν ≤ δbar) (hδ' : δbar ≤ 2 * regAvgSmallConst G 𝔫.cubeTest.r C.L)
    {p : Site (C.cellNum (P.oldOrder n + m)) × Fin 4 × Fin 4}
    (hp : p ∈ (hX.stageSeq hL m).layerPlaquettes (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le)
    (hpD : ∃ b ∈ bondsIn (plaqCorners p.1 p.2.1 p.2.2),
      b ∈ ℓ.stageFineBonds P.toOperationParams X (P.oldOrder n + m) hm) :
    (plaqDev (dataPlaqField 𝔫.cubeTest.hr (hX.stageSeq hL m) W (P.oldOrder n + m)
      (hm.trans_le ℓ.ord_le).le) p : ℝ) ≤ 2 * δbar := by
  have hj := (hm.trans_le ℓ.ord_le).le
  obtain ⟨b₀, hb₀, hbD⟩ := hpD
  have hcells := hX.plaqCells_subset_cascadeLayer hL hm hp hb₀ hbD
  -- the plaquette of `M^j(Û)`
  have havg := plaqDev_fieldAverage_le_two_mul_of_cells C.toScales 𝔫.cubeTest.hr hj
    (C.isUnion_plaqCells hj p) le_rfl (α := Real.exp 𝔫.κs * (C.L : ℝ) ^ 2 *
      4 ^ P.startDepth C n * (𝔫.ε (P.oldOrder n + m)).toReal) (by positivity) (by linarith)
    (fun x μ ρ hx ↦ hX.plaqDev_stageNewField_le hκ hε hε' hχ (hx.trans hcells)) p
    (C.plaqCornerSites_subset_plaqCells hj p)
  -- the data deviate from it by `ν`
  refine (GField.plaqDev_le_add_of_bondDeviation_le hν fun b hb ↦ ?_).trans
    ((add_le_add_left havg _).trans (by linarith))
  obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
  have h₁ := hcells (Scales.centre_mem_plaqCells hb₁)
  rw [bondDeviation_congr (dataPlaqField_apply_of_mem _ _ _ hj (Or.inl ?_)) rfl]
  · exact hU.bondDeviation_le
      (Scales.mem_bondsWithin.2 ⟨h₁, hcells (Scales.centre_mem_plaqCells hb₂)⟩)
  · rw [stageSeq_Ω, stageΩ_of_le le_rfl]
    exact hX.cascadeLayer_subset_reducedΩ (Nat.le_add_right _ _) h₁

end Label.IsSmallOld

end CoreLean.WilsonLoop
