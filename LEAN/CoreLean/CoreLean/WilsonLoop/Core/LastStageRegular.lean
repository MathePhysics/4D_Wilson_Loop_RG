module

public import CoreLean.WilsonLoop.Core.ChainCutRegularData
public import CoreLean.WilsonLoop.Core.NearOldRegion

/-!
# The data of the last stage are regular

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of `prop:last-tests`, "The data is
regular") shows that the data `𝖵^{(N)}_X` of the last stage of a small and old component `X` are
regular on `X`, so that the configuration of the last stage is defined.  A plaquette of the data
with no block which meets `W_h^{∼1}` is compared with the plaquette of the averages of the
background `U^♮_0` of the box, from which the data differ by `e^{iB'}` on `𝐁_0`.  A plaquette with
such a block has its corners in `W_h^{∼2}`; it is compared with the plaquette of the data `D_h` of
the test `χ_{h,1/2}`, which equal the data except on the bonds of `T^{(h)}` with no end in
`W_h^{∼1}`, where they are `1` and the data are near `1` (`eq:layer-h-field`).

## Main statements

* `CoreLean.WilsonLoop.dataPlaqField_apply_congr_of_eqOn_layerBonds`: the datum of a bond on the
  plaquettes of a layer reads the data at the bonds of the layers in the blocks of the bond.
* `CoreLean.WilsonLoop.Label.IsSmallOld.plaqDev_le_of_mem_oldNbhd_one`: the plaquettes near the old
  region, for any data near `1` between `W_h^{∼1}` and `W_h^{∼3}`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.LastStageFields.exists_isRegularData`: **the data of the
  last stage are regular**, with the constant `max (A (α + δ)) (a' + 4 (δ + ϑ))`.

## Implementation notes

The Core bounds the first kind of plaquettes by `(5 + 2 C₁₄ M⁶) ε_n + 4 (1 + C'_3) L δ'_n`, with a
separate case off `Λ_X`.  Here both cases are one, with the constant of
`exists_isRegularData_of_deviationOnLayersLe` (`Core/RegularDataPerturbation.lean`), which also
contains the averages at the bonds of the third kind of the Core.  Near the old region the Core has
three bonds on which the data differ from `D_h`; we use the bound with four.

## References

* Core, `prop:last-tests` ("The data is regular"), `eq:layer-h-field`, `def:regular-data`,
  `def:label-data`(i), `def:box-fluctuation`(v), `lem:last-tests-supports`(iv).
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator ENNReal

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The data of a bond on the plaquettes of a layer -/

section Layers

variable [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} {hr : G.IsLogRadius r} {D : DomainSeq S e he R}
  {W : Finset (Site S.size)} {V V' : Data G S}

/-- **The datum of a bond on the plaquettes of a layer reads the data at the bonds of the layers in
the blocks of the bond** (Core, `def:regular-data`, `lem:average`(ii)): for a bond `b` of a
plaquette of the data of the layer `j`, the datum at `b` if `b` is a bond of the layer, and
otherwise the data at the bonds of the lower layers with both ends in the blocks of `b`.  It joins
`dataPlaqField_apply_congr_of_eqOn_bondCells`, which reads all bonds in the blocks, and
`Data.EqOnLayers.eqOnBondsIn_dataPlaqField_of_containsPlaquetteBlocks`, which reads the bonds of the
layers in all of `W`. -/
theorem dataPlaqField_apply_congr_of_eqOn_layerBonds (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hW : D.ContainsPlaquetteBlocks W) {j : ℕ} {hj : j ≤ S.k}
    {p : Site (S.cellNum j) × Fin 4 × Fin 4} (hp : p ∈ D.layerPlaquettes j hj)
    (hpW : DomainSeq.plaqCornerSites j hj p ⊆ W) {b : Fin 4 × Site (S.cellNum j)}
    (hb : b ∈ bondsIn (plaqCorners p.1 p.2.1 p.2.2))
    (hself : b ∈ D.layerBonds j hj → V j b.1 b.2 = V' j b.1 b.2)
    (hlt : ∀ i (hi : i ≤ S.k), i < j → ∀ c ∈ D.layerBonds i hi, c ∈ S.bondsWithin i hi W →
      c ∈ S.bondsWithin i hi (S.bondCells hj b) → V i c.1 c.2 = V' i c.1 c.2) :
    dataPlaqField hr D V j hj b.1 b.2 = dataPlaqField hr D V' j hj b.1 b.2 := by
  classical
  obtain ⟨-, -, hno⟩ := D.mem_layerPlaquettes.1 hp
  have hc₁ := DomainSeq.centre_mem_plaqCornerSites_of_mem hj (mem_bondsIn.1 hb).1
  have hc₂ := DomainSeq.centre_mem_plaqCornerSites_of_mem hj (mem_bondsIn.1 hb).2
  by_cases hbΩ : (S.cells j hj).centre b.2 ∈ D.Ω j ∨
      (S.cells j hj).centre (b.2 + unit _ b.1) ∈ D.Ω j
  · rw [dataPlaqField_apply_of_mem hr D V hj hbΩ, dataPlaqField_apply_of_mem hr D V' hj hbΩ]
    exact hself (D.mem_layerBonds.2 ⟨hbΩ, hno _ hc₁, hno _ hc₂⟩)
  · -- the data which are `V'` in the blocks of the bond and `V` elsewhere
    let V₁ : Data G S := fun i μ y ↦
      if ∃ hi : i ≤ S.k, i < j ∧ (μ, y) ∈ S.bondsWithin i hi (S.bondCells hj b) then V' i μ y
        else V i μ y
    have h₁ : V.EqOnLayers D W V₁ := ⟨fun i hi c hc hc₁ hc₂ ↦ by
      by_cases h : ∃ hi : i ≤ S.k, i < j ∧ (c.1, c.2) ∈ S.bondsWithin i hi (S.bondCells hj b)
      · obtain ⟨_, hij, hcb⟩ := h
        exact (hlt i hi hij c hc (Scales.mem_bondsWithin.2 ⟨hc₁, hc₂⟩) hcb).trans
          (ite_eq_left ⟨hi, hij, hcb⟩).symm
      · exact (ite_eq_right h).symm⟩
    refine (h₁.eqOnBondsIn_dataPlaqField_of_containsPlaquetteBlocks hRM hW hj hp hpW b hb).trans ?_
    exact dataPlaqField_apply_congr_of_eqOn_bondCells (fun h ↦ absurd h hbΩ)
      fun i hi hij c hc ↦ ite_eq_left ⟨hi, hij, hc⟩

end Layers

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

/-! ### The plaquettes near the old region -/

section Near

variable [CompactSpace G.carrier] [NeZero N]
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  {V W : Data G C.toScales} {a' ϖ : ℝ}

omit [CompactSpace G.carrier] [NeZero N] in
include hX hL in
/-- **A plaquette of the data of the last stage with a block which meets `W_h^{∼1}` is one of a
layer `j ≤ h`** (Core, the proof of `prop:last-tests`, "The data is regular"): the layers above `h`
lie outside `Z''_j`, at a distance of more than `2 a_j` from `W_h^{∼1}`. -/
theorem le_oldOrder_of_mem_layerPlaquettes_stageLocalSeq {j : ℕ} {hj : j ≤ C.k}
    {p : Site (C.cellNum j) × Fin 4 × Fin 4}
    (hp : p ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerPlaquettes j hj)
    (hpX : DomainSeq.plaqCornerSites j hj p ⊆ (C.pi n ℓ.ord_le).unionSites X) {z : Site C.size}
    (hz : z ∈ C.plaqCells hj p) (hzW : z ∈ ℓ.oldNbhd X (P.oldOrder n) 1) :
    j ≤ P.oldOrder n := by
  obtain ⟨hlt, ⟨x₀, hx₀, hx₀Ω⟩, -⟩ := (DomainSeq.mem_layerPlaquettes _).1 hp
  refine not_lt.1 fun h ↦ ?_
  have hjn : j ≤ n := not_lt.1 fun hjn ↦ by
    rw [stageLocalSeq, DomainSeq.localisedSeq_Ω_of_lt hjn] at hx₀Ω
    exact notMem_empty _ hx₀Ω
  exact absurd (Scales.dinf_le_two_mul_of_mem_plaqCells hlt.ne hz
    (C.plaqCornerSites_subset_plaqCells hj p hx₀)) (not_le.2
      (hX.two_mul_pow_lt_dinf_of_notMem_reducedRegion hL h hjn hzW
        ((mem_reducedΩ_iff_of_mem_unionSites h (hpX hx₀)).1
          (hX.stageLocalSeq_depth_Ω_subset_reducedΩ hL 𝔫 j hx₀Ω))))

/-- **The plaquettes of the data of the last stage near the old region** (Core, the proof of
`prop:last-tests`, "The data is regular", the last case).  Let the data `D_h` of `V` be regular on
`W_h^{∼3}` with the constant `a'`; let the data `W` be `V` on the bonds of the layers with an end in
`W_h^{∼1}`, and within `ϖ` of `1` on the bonds of `T^{(h)}` with their blocks in
`W_h^{∼3} \ W_h^{∼1}`.  Then a plaquette of the data `W` with a block which meets `W_h^{∼1}` is at
most `a' + 4 ϖ`. -/
theorem plaqDev_le_of_mem_oldNbhd_one (hϖ : 0 ≤ ϖ)
    (hc : (hX.stageLocalSeq hL 𝔫 P.depth).ContainsPlaquetteBlocks
      (ℓ.componentSupport X)) (hRM : 2 * C.L ≤ 27 * C.L ^ 𝔫.cubeTest.eMc)
    (hD : IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.boxHalfSites P X)
      (ℓ.boxHalfData P X V) a')
    (hV : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.stageDataBonds hL 𝔫 P.depth i hi,
      b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) → W i b.1 b.2 = V i b.1 b.2)
    (hW : ∀ (hh : P.oldOrder n ≤ C.k) (b : Fin 4 × Site (C.cellNum (P.oldOrder n))),
      C.bondCells hh b ⊆ ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1 →
        ‖((W (P.oldOrder n) b.1 b.2 : GLN) : Mat) - 1‖ ≤ ϖ) {j : ℕ} {hj : j ≤ C.k}
    {p : Site (C.cellNum j) × Fin 4 × Fin 4}
    (hp : p ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerPlaquettes j hj)
    (hpX : DomainSeq.plaqCornerSites j hj p ⊆ ℓ.componentSupport X) {z : Site C.size}
    (hz : z ∈ C.plaqCells hj p) (hzW : z ∈ ℓ.oldNbhd X (P.oldOrder n) 1) :
    (plaqDev (dataPlaqField 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) W j hj) p : ℝ) ≤
      a' + 4 * ϖ := by
  obtain ⟨hlt, -, hno⟩ := (DomainSeq.mem_layerPlaquettes _).1 hp
  have hjh := hX.le_oldOrder_of_mem_layerPlaquettes_stageLocalSeq hL 𝔫 hp
    (hpX.trans (ℓ.componentSupport_subset X)) hz hzW
  have hpW₂ : C.plaqCells hj p ⊆ ℓ.oldNbhd X (P.oldOrder n) 2 := fun y hy ↦
    hX.mem_oldNbhd_two_of_dinf_le hzW ((Scales.dinf_le_two_mul_of_mem_plaqCells hlt.ne hy hz).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos hjh)))
  have hpc := C.plaqCornerSites_subset_plaqCells hj p
  have h23 : ℓ.oldNbhd X (P.oldOrder n) 2 ⊆ ℓ.oldNbhd X (P.oldOrder n) 3 :=
    oldNbhd_mono (by norm_num)
  -- the plaquettes of the data `D_h`
  have hDp : (plaqDev (dataPlaqField 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth)
      (ℓ.boxHalfData P X V) j hj) p : ℝ) ≤ a' := by
    have hΩ {i : ℕ} (hi : i ≤ P.oldOrder n) {x} (hx : x ∈ DomainSeq.plaqCornerSites j hj p) :
        x ∈ (hX.stageLocalSeq hL 𝔫 P.depth).Ω i ↔ x ∈ (ℓ.boxHalfSeq P X 𝔫).Ω i := by
      rw [hX.mem_boxHalfSeq_Ω_iff_mem_reducedΩ hL 𝔫 hi (hpW₂ (hpc hx)), reducedΩ_of_le_oldOrder hi,
        hX.mem_stageLocalSeq_depth_Ω_iff hL 𝔫 hi (h23 (hpW₂ (hpc hx)))]
    refine hD.plaqDev_le_of_eqOn_plaqCells hp (subset_inter (hpc.trans (hpW₂.trans h23))
      (hpX.trans (ℓ.componentSupport_subset_supportPlus X))) (fun x hx ↦ hΩ hjh hx)
      (fun x hx hxΩ ↦ (hΩ (not_lt.1 fun h ↦ ?_) hx).2 hxΩ) fun _ _ _ _ _ ↦ rfl
    rw [show (ℓ.boxHalfSeq P X 𝔫).Ω (j + 1) = ∅ from DomainSeq.localisedSeq_Ω_of_lt h] at hxΩ
    exact notMem_empty _ hxΩ
  refine (GField.plaqDev_le_add_of_bondDeviation_le hϖ fun b hb ↦ ?_).trans
    (add_le_add_left hDp _)
  obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
  have hbp : C.bondCells hj b ⊆ C.plaqCells hj p := C.bondCells_subset hj (C.isUnion_plaqCells hj p)
    (Scales.centre_mem_plaqCells hb₁) (Scales.centre_mem_plaqCells hb₂)
  -- the bonds of the layers with an end in `W_h^{∼1}`, and the others
  have key {i : ℕ} {hi : i ≤ C.k} {c : Fin 4 × Site (C.cellNum i)}
      (hc : c ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi)
      (hcp : c ∈ C.bondsWithin i hi (C.bondCells hj b)) :
      W i c.1 c.2 = ℓ.boxHalfData P X V i c.1 c.2 ∨ (i = P.oldOrder n ∧
        c ∈ C.bondsWithin i hi (ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1)) := by
    have hc₃ := Scales.bondsWithin_mono (hbp.trans (hpW₂.trans h23)) hcp
    by_cases hcW : c ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)
    · refine .inl ((hV i hi c (mem_inter.2 ⟨hc, Scales.bondsWithin_mono
        hX.oldNbhd_oldOrder_three_subset_unionSites hc₃⟩) hcW).trans
          (boxHalfData_of_mem hi hcW).symm)
    · obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hc₃
      obtain ⟨h₁', h₂'⟩ := not_or.1 (mt Scales.mem_bondsMeeting.2 hcW)
      have hc' := Scales.mem_bondsWithin.2 ⟨mem_sdiff.2 ⟨h₁, h₁'⟩, mem_sdiff.2 ⟨h₂, h₂'⟩⟩
      exact .inr ⟨hX.eq_oldOrder_of_mem_layerBonds_stageLocalSeq hL 𝔫 hc hc', hc'⟩
  have hbb : b ∈ C.bondsWithin j hj (C.bondCells hj b) := Scales.mem_bondsWithin.2
    ⟨C.centre_mem_bondCells_left hj b, C.centre_mem_bondCells_right hj b⟩
  have hlow : ∀ i (hi : i ≤ C.k), i < j → ∀ c ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi,
      c ∈ C.bondsWithin i hi (ℓ.componentSupport X) →
      c ∈ C.bondsWithin i hi (C.bondCells hj b) →
        W i c.1 c.2 = ℓ.boxHalfData P X V i c.1 c.2 := fun i hi hij c hc _ hcb ↦
    (key hc hcb).resolve_right fun h ↦ absurd h.1 (hij.trans_le hjh).ne
  by_cases hbe : b ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds j hj ∧
      W j b.1 b.2 ≠ ℓ.boxHalfData P X V j b.1 b.2
  · -- a bond of `T^{(h)}` with no end in `W_h^{∼1}`
    obtain ⟨hbl, hbne⟩ := hbe
    obtain ⟨rfl, hbA⟩ := (key hbl hbb).resolve_left hbne
    have hbΩ := ((DomainSeq.mem_layerBonds _).1 hbl).1
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbA
    have hbW : b ∉ C.bondsMeeting (P.oldOrder n) hj (ℓ.oldNbhd X (P.oldOrder n) 1) := fun h ↦
      (Scales.mem_bondsMeeting.1 h).elim (mem_sdiff.1 h₁).2 (mem_sdiff.1 h₂).2
    rw [bondDeviation_congr (dataPlaqField_apply_of_mem _ _ _ hj hbΩ)
      ((dataPlaqField_apply_of_mem _ _ _ hj hbΩ).trans (boxHalfData_of_notMem hj hbW)
        : _ = (1 : GField G (C.cellNum (P.oldOrder n))) b.1 b.2)]
    exact (bondDeviation_le_ofReal_iff_norm_sub_le (W := 1) hϖ).2 (hW hj b
      (C.bondCells_subset hj ((isUnion_cells_oldNbhd_oldOrder P.toOperationParams 3).sdiff
        (isUnion_cells_oldNbhd_oldOrder P.toOperationParams 1)) h₁ h₂))
  · rw [bondDeviation_congr (dataPlaqField_apply_congr_of_eqOn_layerBonds hRM hc hp hpX hb
      (fun h ↦ not_not.1 fun h' ↦ hbe ⟨h, h'⟩) hlow) rfl, bondDeviation_self]
    exact zero_le

end Near

/-! ### The data are regular -/

section Fields

variable [CompactSpace G.carrier] [NeZero N]

namespace LastStageFields

/-- **The data of the last stage are regular** (Core, the proof of `prop:last-tests`, "The data is
regular").  There are `c > 0` and `A ≥ 1`, depending on `G`, `r_G` and `L` only, with the following
property.  Let `thm:minimiser` hold at the numbers of the tests, let `U₀` be a reference field for
the data `W` (`LastStageFields`) with `α, δ ≤ c`, let the data `D_h` of `V` be regular on `W_h^{∼3}`
with the constant `a'`, and let `W` and `V` agree on the bonds of the layers with an end in
`W_h^{∼1}`.  Then the data `W` are regular on `X` for the last sequence, with the constant
`max (A (α + δ)) (a' + 4 (δ + ϑ))`. -/
theorem exists_isRegularData {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {K : MinimiserConstants G r L} {eMc : ℕ} {C : CubeSystem}
      {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc → ∀ {n : ℕ} {ℓ : Label C n}
      {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
      {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L} {α δ ϑ a' : ℝ}
      {B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ} {V W : Data G C.toScales}
      {U₀ : GField G C.size}, hX.LastStageFields hL 𝔫 α δ ϑ B' W U₀ → α ≤ c → δ ≤ c →
      IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.boxHalfSites P X)
        (ℓ.boxHalfData P X V) a' →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ hX.stageDataBonds hL 𝔫 P.depth i hi,
        b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) → W i b.1 b.2 = V i b.1 b.2) →
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth)
        (ℓ.componentSupport X) W (max (A * (α + δ)) (a' + 4 * (δ + ϑ))) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hpert⟩ := exists_isRegularData_of_deviationOnLayersLe hr hG L
  by_cases hL0 : 0 < L
  swap
  · refine ⟨1, 1, one_pos, le_rfl, fun hS ↦ absurd (hS.L_eq ▸ Scales.L_pos _) hL0⟩
  have hs := regAvgSmallConst_pos (G := G) hr.pos hL0
  have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hL0)
  refine ⟨min (regAvgSmallConst G r L / (L : ℝ) ^ 2) (c₀ / (4 * (L : ℝ) ^ 2)),
    C₀ * (2 * (L : ℝ) ^ 2), by positivity,
    one_le_mul_of_one_le_of_one_le hC₀ (by linarith), ?_⟩
  intro K eMc C 𝔫 hS n ℓ P X hX hL α δ ϑ a' B' V W U₀ h hα hδ hD hV
  simp only [le_min_iff] at hα hδ
  obtain ⟨has, hα₀⟩ := hα
  obtain ⟨-, hδ₀⟩ := hδ
  rw [le_div_iff₀' (by positivity)] at has hα₀ hδ₀
  have hα' := h.α_nonneg
  have hδ' := h.δ_nonneg
  have H := hS.minimiserHyp_stageLocalSeq hX hL P.depth
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  have hcont := H.hasCollar.containsPlaquetteBlocks H.two_mul_L_le
  -- the data with the averages of `U^♮_0` on the bonds with an end in `W_h^{∼1}`
  let W₁ : Data G C.toScales := fun i μ y ↦
    if ∃ hi : i ≤ C.k, (μ, y) ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) then
      Data.averages 𝔫.cubeTest.hr U₀ i μ y else W i μ y
  have hdev : W₁.DeviationOnLayersLe (hX.stageLocalSeq hL 𝔫 P.depth)
      (ℓ.componentSupport X) (Data.averages 𝔫.cubeTest.hr U₀) δ := by
    intro i hi b hb hb₁ hb₂
    by_cases hbW : b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)
    · rw [bondDeviation_congr (V' := Data.averages 𝔫.cubeTest.hr U₀ i) (ite_eq_left ⟨hi, hbW⟩) rfl,
        bondDeviation_self]
      exact zero_le
    have hbX := mem_inter.2 ⟨hb, Scales.mem_bondsWithin.2
      ⟨ℓ.componentSupport_subset X hb₁, ℓ.componentSupport_subset X hb₂⟩⟩
    rw [bondDeviation_congr (V' := W i) (ite_eq_right fun h ↦ hbW h.2) rfl]
    by_cases hbB : b ∈ hX.boxBonds hL i hi
    · exact h.bondDeviation_data_le hbX hbB
    · rw [bondDeviation_congr (h.eq_averages i hi b hbX hbB hbW) rfl, bondDeviation_self]
      exact zero_le
  have h₁ : 2 * ((C.L : ℝ) ^ 2 * α) ≤ 2 * (C.L : ℝ) ^ 2 * (α + δ) := by nlinarith
  have h₂ : δ ≤ 2 * (C.L : ℝ) ^ 2 * (α + δ) := by nlinarith
  have hW₁ := hpert rfl _ H.two_mul_L_le (hS.stageSupport hX hL P.depth)
    (by have := K.two_le_eM₁; omega)
    (by have := K.twentyOne_mul_le_R₂; have := C.L_pos; omega)
    (by positivity : 0 ≤ 2 * (C.L : ℝ) ^ 2 * (α + δ)) (by linarith)
    ((h.isRegularData_averages_of_Ω_subset H.two_mul_L_le H.hasCollar
      (ℓ.componentSupport_subset X)
      (hX.stageLocalSeq_depth_Ω_subset_freeSeq_Ω hL 𝔫) has).mono h₁) (hdev.mono h₂ subset_rfl)
  rw [← mul_assoc, HistoryTests.MinimiserSetting.stageSupport_sites] at hW₁
  intro j hj p hp hpX
  by_cases hW : ∃ z ∈ C.plaqCells hj p, z ∈ ℓ.oldNbhd X (P.oldOrder n) 1
  · obtain ⟨z, hz, hzW⟩ := hW
    exact (hX.plaqDev_le_of_mem_oldNbhd_one hL 𝔫 (add_nonneg h.δ_nonneg h.ϑ_nonneg) hcont
      H.two_mul_L_le hD hV (fun _ _ ↦ h.norm_data_sub_one_le) hp hpX hz hzW).trans
        (le_max_right _ _)
  · refine ((hW₁.plaqDev_le_of_eqOn_plaqCells hp hpX (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ id)
      fun i hi _ b hb ↦ (ite_eq_right fun ⟨_, h⟩ ↦ ?_).symm)).trans (le_max_left _ _)
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
    exact (Scales.mem_bondsMeeting.1 h).elim (hW ⟨_, h₁, ·⟩) (hW ⟨_, h₂, ·⟩)

end LastStageFields

end Fields

end Label.IsSmallOld

end CoreLean.WilsonLoop
