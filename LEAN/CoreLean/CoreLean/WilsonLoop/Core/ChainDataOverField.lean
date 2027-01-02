module

public import CoreLean.WilsonLoop.Core.ThirdDataRegular
public import CoreLean.WilsonLoop.Core.WilsonTailBaseRegular
public import CoreLean.WilsonLoop.Core.ChainCutRegularData
public import CoreLean.WilsonLoop.Core.ChainCentreRegular
public import CoreLean.WilsonLoop.Core.LastStageRegular
public import CoreLean.WilsonLoop.Core.ChainOnDomains
public import CoreLean.WilsonLoop.Core.BoxLayerPoints

/-!
# The data of the three links of a chain over a gauge field

`lem:third-exists` of the Core, and the same statement for the first two links, for a chain over any regular gauge field. The gauge field need not be the background of a term.

## Main statements

* `Label.AreSmallOld.isRegularData_firstLink_of_averages`: the data of the first link are regular.
* `Label.AreSmallOld.isRegularData_secondLink_of_averages`: the data of the second link are regular.
* `Label.AreSmallOld.exists_regularCentres_of_averages`: the three links have regular data, and centres which are the minimal configurations of these data.

## Implementation notes

Away from the boxes the data of a link are the averages of the configuration from which the link starts. A plaquette which meets a box of a component `X` is one of the layer `n` for the first link, where the data are the fields of the boxes. For the second link it is
one of the layer `n`, or the data are trivial: the support of the second link does not meet `𝒲₂`, so that the data `D_h` of `def:box-fluctuation`(v) are not read.

## References

* Core, `lem:third-exists`, `def:chain-pair`, `prop:chain-regular`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.Label

open SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {𝔟 : BoundaryParams C G}

omit [NeZero N] [CompactSpace G.carrier] in
/-- **Near a box the localisation to `Y` changes nothing** (Core, `def:localised-sequence`): if a block of a plaquette of `T^{(j)}`, `j ≤ n`, meets the box of a component `X ⊆ Y`, all blocks of the plaquette lie in the minimal domains of `Y` of the orders up to `n`. -/
theorem AreSmallOld.mem_minimalDomain_of_mem_plaqCells {𝔟 : BoundaryParams C G} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) {X Y : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) (hXY : X ⊆ Y) {j : ℕ} {hj : j ≤ C.k} (hjn : j ≤ n)
    {p : Site (C.cellNum j) × Fin 4 × Fin 4} (hp : p.2.1 ≠ p.2.2) {x y : Site C.size} (hx : x ∈ C.plaqCells hj p) (hxΛ : x ∈ ℓ.treatedBox P.toOperationParams X) (hy : y ∈ C.plaqCells hj p) {i : ℕ} (hi : i ≤ n) :
    y ∈ minimalDomain C.toScales 𝔟.eMc 𝔟.M₁ ((C.pi n ℓ.ord_le).unionSites Y) i := by
  have h₁ : Blocks.dinf x y ≤ 2 * C.L ^ j := Scales.dinf_le_two_mul_of_mem_plaqCells hp hx hy
  have h₂ : C.L ^ j ≤ C.L ^ n := Nat.pow_le_pow_right C.L_pos hjn
  have h₃ : C.L ^ n ≤ C.M * C.R n * C.L ^ n := Nat.le_mul_of_pos_left _ (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _))
  have h₄ : y ∈ ℓ.componentInterior X := (h𝒳 X hX).mem_componentInterior_of_dinf_le (P := P) hxΛ (by omega)
  exact minimalDomain_mono (CubeGrid.unionSites_mono hXY) i (componentInterior_subset_minimalDomain hL 𝔟.M₁_le 𝔟.eMc_add_two_le hi h₄)

/-- **The data of the first link are regular** (Core, `def:chain-pair`(iii), `lem:third-exists`): let the averages of the gauge field `U` of the centre be regular with the constant `a` on `Y₃ ∩ W`, and let the field which is that of the boxes on the bonds
with an end in a box and the average of `U` on the others have plaquettes of at most `η` in the components `X ⊆ Y₃`. Then the data of the first link are regular with the constant `max a η`. -/
theorem AreSmallOld.isRegularData_firstLink_of_averages (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) {Y₃ : Finset (C.pi n ℓ.ord_le).Idx} (hY₃ : ℓ.IsConfigDomain 𝒳 Y₃) {W : Finset (Site C.size)} {Z : ℓ.ChainCentre G} {a η : ℝ}
    (hU : IsRegularData 𝔟.hr (h𝒳.newSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y₃)) ((C.pi n ℓ.ord_le).unionSites Y₃ ∩ W) (Data.averages 𝔟.hr Z.base) a)
    (hΛ : ∀ X ∈ 𝒳, X ⊆ Y₃ → C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) η (ℓ.chainBoxData P.toOperationParams 𝒳 (Data.averages 𝔟.hr Z.base) Z.boxField n)) :
    IsRegularData 𝔟.hr (h𝒳.newSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y₃)) ((C.pi n ℓ.ord_le).unionSites Y₃ ∩ W) (h𝒳.firstLink 𝔟 hL Z).data (max a η) := by
  intro j hj p hp hpW
  obtain ⟨hlt, ⟨x₀, hx₀, hx₀Ω⟩, hno⟩ := (DomainSeq.mem_layerPlaquettes _).1 hp
  have hjn : j ≤ n := DomainSeq.le_of_mem_Ω (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hx₀Ω
  have hsub : DomainSeq.plaqCornerSites j hj p ⊆ C.plaqCells hj p := C.plaqCornerSites_subset_plaqCells hj p
  by_cases hX : ∃ X ∈ 𝒳, ∃ x ∈ C.plaqCells hj p, x ∈ ℓ.treatedBox P.toOperationParams X
  · -- a block meets a box: the layer is `n`, and the data are those of the box
    obtain ⟨X, hX, x, hx, hxΛ⟩ := hX
    have hpX : C.plaqCells hj p ⊆ (C.pi n ℓ.ord_le).unionSites X := (h𝒳 X hX).plaqCells_subset_unionSites hjn hlt.ne hx hxΛ
    have hXY : X ⊆ Y₃ := hY₃.subset_of_nonempty_inter.subset_of_mem_unionSites hX (hpX (hsub hx₀)) (mem_inter.1 (hpW hx₀)).1
    have hΩ {i : ℕ} (hi : i ≤ n) {y : Site C.size} (hy : y ∈ C.plaqCells hj p) : y ∈ (h𝒳.newSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y₃)).Ω i := by
      rw [newSeqOn, DomainSeq.localisedSeq_Ω_of_le hi, chainNewSeq_Ω, chainNewΩ, ite_eq_left hi]
      exact mem_inter.2 ⟨mem_union_right _ (unionSites_subset_treatedRegion hX (hpX hy)), h𝒳.mem_minimalDomain_of_mem_plaqCells hL hX hXY hjn hlt.ne hx hxΛ hy hi⟩
    obtain rfl : j = n := hjn.antisymm (not_lt.1 fun h ↦ hno x₀ hx₀ (hΩ h (hsub hx₀)))
    refine le_trans (le_of_eq (congrArg _ (plaqDev_congr (eqOnBondsIn_toConfig_iff.2 fun b hb ↦ ?_)))) ((hΛ X hX hXY p (mem_plaquettesIn.2 ⟨hlt, fun y hy ↦ ?_⟩)).trans (le_max_right _ _))
    · have hb₁ : (C.cells j hj).centre b.2 ∈ C.plaqCells hj p := Scales.centre_mem_plaqCells (mem_bondsIn.1 hb).1
      have hb₂ : (C.cells j hj).centre (b.2 + unit _ b.1) ∈ C.plaqCells hj p := Scales.centre_mem_plaqCells (mem_bondsIn.1 hb).2
      rw [dataPlaqField_apply_of_mem 𝔟.hr _ _ hj (Or.inl (hΩ le_rfl hb₁))]
      refine Data.piecewise_apply_of_mem hj (((h𝒳.chainNewSeq hL).mem_layerBonds).2 ⟨Or.inl ?_, ?_, ?_⟩)
      · rw [chainNewSeq_Ω, chainNewΩ, ite_eq_left le_rfl]
        exact mem_union_right _ (unionSites_subset_treatedRegion hX (hpX hb₁))
      · rw [h𝒳.chainNewSeq_Ω_succ]; exact notMem_empty _
      · rw [h𝒳.chainNewSeq_Ω_succ]; exact notMem_empty _
    · exact CubeGrid.mem_pointsIn.2 (hpX (Scales.centre_mem_plaqCells hy))
  · -- the blocks miss the boxes: the data are the averages of `U`
    have hΛx {x : Site C.size} (hx : x ∈ C.plaqCells hj p) : x ∉ ℓ.treatedBoxRegion P.toOperationParams 𝒳 := fun h ↦ by
      obtain ⟨X, hX', hxX⟩ := mem_treatedBoxRegion.1 h
      exact hX ⟨X, hX', x, hx, hxX⟩
    refine (hU.plaqDev_le_of_eqOn_plaqCells hp hpW (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ id) fun i hi _ b hb ↦ ?_).trans (le_max_left _ _)
    obtain ⟨hb₁, hb₂⟩ := Scales.mem_bondsWithin.1 hb
    have hbΛ : b ∉ C.bondsMeeting i hi (ℓ.treatedBoxRegion P.toOperationParams 𝒳) := fun h ↦ (Scales.mem_bondsMeeting.1 h).elim (hΛx hb₁) (hΛx hb₂)
    by_cases hbℓ : b ∈ (h𝒳.chainNewSeq hL).layerBonds i hi
    · exact (Data.piecewise_apply_of_mem hi hbℓ).trans (chainBoxData_of_notMem hi hbΛ)
    · exact Data.piecewise_apply_of_notMem hi hbℓ

/-- **The data of the second link are regular** (Core, `def:chain-pair`(iv), `lem:third-exists`), on `Y₂ ∩ W` for a set `W` outside `𝒲₂`: let the averages of the first configuration be regular with the constant `a`, and let them be the averages of `U` on the bonds of the layers of the
new sequence with no end in a box. In the components `X ⊆ Y₂` let the field of the boxes be as in `isRegularData_firstLink_of_averages`, and let the reference data of the boxes be within `δ` of it. Then the data of the second link are regular with the constant `max a (η + 4δ)`. -/
theorem AreSmallOld.isRegularData_secondLink_of_averages (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) {Y₂ : Finset (C.pi n ℓ.ord_le).Idx} (hY₂ : ℓ.IsConfigDomain 𝒳 Y₂) {W : Finset (Site C.size)} (hW : W ⊆ ℓ.chainOuterRegion P.toOperationParams 𝒳)
    (hRM : 2 * C.L ≤ 27 * C.L ^ 𝔟.eMc) (hcol : outerSeq[h𝒳, hL, 𝔟].HasCollar W) {Z : ℓ.ChainCentre G} {a η δ : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ)
    (hF : IsRegularData 𝔟.hr (h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y₂)) ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ W) (Data.averages 𝔟.hr Z.field₃) a)
    (havg : ∀ i hi, ∀ b ∈ (h𝒳.chainNewSeq hL).layerBonds i hi, b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ W) → b ∉ C.bondsMeeting i hi (ℓ.treatedBoxRegion P.toOperationParams 𝒳) →
      Data.averages 𝔟.hr Z.base i b.1 b.2 = Data.averages 𝔟.hr Z.field₃ i b.1 b.2)
    (hΛ : ∀ X ∈ 𝒳, X ⊆ Y₂ → C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) η (ℓ.chainBoxData P.toOperationParams 𝒳 (Data.averages 𝔟.hr Z.base) Z.boxField n))
    (hnear : ℓ.IsNearBoxFields P.toOperationParams 𝒳 Z.cutReference Z.boxField δ) :
    IsRegularData 𝔟.hr (h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y₂)) ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ W) (h𝒳.secondLink 𝔟 hL Z).data (max a (η + 4 * δ)) := by
  intro j hj p hp hpW
  obtain ⟨hlt, ⟨x₀, hx₀, hx₀Ω⟩, -⟩ := (DomainSeq.mem_layerPlaquettes _).1 hp
  have hjn : j ≤ n := DomainSeq.le_of_mem_Ω (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hx₀Ω
  have hsub : DomainSeq.plaqCornerSites j hj p ⊆ C.plaqCells hj p := C.plaqCornerSites_subset_plaqCells hj p
  have hpW' : DomainSeq.plaqCornerSites j hj p ⊆ W := hpW.trans inter_subset_right
  have hΩsub : (h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Ω j ⊆ outerSeq[h𝒳, hL, 𝔟].Ω j := DomainSeq.localisedSeq_Ω_subset j
  have hcells : C.plaqCells hj p ⊆ W := hcol.plaqCells_subset_of_plaqCornerSites_subset hRM hlt.ne hpW' hx₀ (hΩsub hx₀Ω)
  by_cases hX : ∃ X ∈ 𝒳, ∃ x ∈ C.plaqCells hj p, x ∈ ℓ.treatedBox P.toOperationParams X
  swap
  · -- the blocks miss the boxes: the data are the averages of the first configuration
    have hΛx {x : Site C.size} (hx : x ∈ C.plaqCells hj p) : x ∉ ℓ.treatedBoxRegion P.toOperationParams 𝒳 := fun h ↦ by
      obtain ⟨X, hX', hxX⟩ := mem_treatedBoxRegion.1 h
      exact hX ⟨X, hX', x, hx, hxX⟩
    have hcellsY : C.plaqCells hj p ⊆ (C.pi n ℓ.ord_le).unionSites Y₂ :=
      (Scales.plaqCells_subset_iff ((CubeGrid.isUnion_unionSites Y₂).of_dvd ((Scales.cells_side_dvd_cells hj ℓ.ord_le hjn).trans (C.cells_side_dvd_pi _)))).2 (hpW.trans inter_subset_left)
    refine (hF.plaqDev_le_of_eqOn_plaqCells hp hpW (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ id) fun i hi _ b hb ↦ ?_).trans (le_max_left _ _)
    obtain ⟨hb₁, hb₂⟩ := Scales.mem_bondsWithin.1 hb
    have hbΛ : b ∉ C.bondsMeeting i hi (ℓ.treatedBoxRegion P.toOperationParams 𝒳) := fun h ↦ (Scales.mem_bondsMeeting.1 h).elim (hΛx hb₁) (hΛx hb₂)
    by_cases hbℓ : b ∈ outerSeq[h𝒳, hL, 𝔟].layerBonds i hi
    · exact ((Data.piecewise_apply_of_mem hi hbℓ).trans (h𝒳.chainCutData_of_notMem hi hbΛ)).trans
        (havg i hi b (h𝒳.mem_layerBonds_chainNewSeq_of_chainOuterSeq hL _ _ hbℓ hbΛ) (Scales.bondsWithin_mono (subset_inter hcellsY hcells) hb) hbΛ)
    · exact Data.piecewise_apply_of_notMem hi hbℓ
  -- a block meets the box of `X`
  obtain ⟨X, hX, x, hx, hxΛ⟩ := hX
  have hpX : C.plaqCells hj p ⊆ (C.pi n ℓ.ord_le).unionSites X := (h𝒳 X hX).plaqCells_subset_unionSites hjn hlt.ne hx hxΛ
  have hXY : X ⊆ Y₂ := hY₂.subset_of_nonempty_inter.subset_of_mem_unionSites hX (hpX (hsub hx₀)) (mem_inter.1 (hpW hx₀)).1
  -- at the corners the localised sequence, the outer sequence, and the cut sequence have the same points
  have hΩ (i : ℕ) (hi : i ≤ n + 1) (y : Site C.size) (hy : y ∈ DomainSeq.plaqCornerSites j hj p) : y ∈ (h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Ω i ↔ y ∈ outerSeq[h𝒳, hL, 𝔟].Ω i := by
    rcases hi.lt_or_eq with h | rfl
    · have hin : i ≤ n := Nat.lt_succ_iff.1 h
      rw [outerSeqOn, DomainSeq.localisedSeq_Ω_of_le hin]
      exact ⟨fun h ↦ (mem_inter.1 h).1, fun h ↦ mem_inter.2 ⟨h, h𝒳.mem_minimalDomain_of_mem_plaqCells hL hX hXY hjn hlt.ne hx hxΛ (hsub hy) hin⟩⟩
    · rw [outerSeqOn, DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self, h𝒳.chainOuterSeq_Ω_succ]
  have hΩc (i : ℕ) (y : Site C.size) (hy : y ∈ DomainSeq.plaqCornerSites j hj p) : y ∈ outerSeq[h𝒳, hL, 𝔟].Ω i ↔ y ∈ cutSeq[h𝒳, hL, 𝔟].Ω i :=
    h𝒳.mem_chainOuterSeq_Ω_iff_mem_chainCutSeq_Ω hL _ _ (hW (hpW' hy)) i
  have hpo : p ∈ outerSeq[h𝒳, hL, 𝔟].layerPlaquettes j hj :=
    DomainSeq.mem_layerPlaquettes_of_iff hp (hΩ j (by omega)) fun y hy ↦ (hΩ (j + 1) (by omega) y hy).2
  have hpc : p ∈ cutSeq[h𝒳, hL, 𝔟].layerPlaquettes j hj :=
    DomainSeq.mem_layerPlaquettes_of_iff hpo (hΩc j) fun y hy ↦ (hΩc (j + 1) y hy).2
  have hdata : (plaqDev (dataPlaqField 𝔟.hr (h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y₂)) (h𝒳.secondLink 𝔟 hL Z).data j hj) p : ℝ) =
      plaqDev (dataPlaqField 𝔟.hr cutSeq[h𝒳, hL, 𝔟] (ℓ.chainCutData P.toOperationParams 𝒳 (Data.averages 𝔟.hr Z.base) Z.cutReference) j hj) p := by
    refine congrArg _ (plaqDev_congr (eqOnBondsIn_toConfig_iff.2 fun b hb ↦ ?_))
    have hb₁ : (C.cells j hj).centre b.2 ∈ DomainSeq.plaqCornerSites j hj p := DomainSeq.centre_mem_plaqCornerSites_of_mem hj (mem_bondsIn.1 hb).1
    have hb₂ : (C.cells j hj).centre (b.2 + unit _ b.1) ∈ DomainSeq.plaqCornerSites j hj p := DomainSeq.centre_mem_plaqCornerSites_of_mem hj (mem_bondsIn.1 hb).2
    refine (dataPlaqField_apply_congr_of_iff 𝔟.hr _ hj (or_congr (hΩ j (by omega) _ hb₁) (hΩ j (by omega) _ hb₂))).trans (.trans ?_
      (dataPlaqField_apply_congr_of_iff 𝔟.hr _ hj (or_congr (hΩc j _ hb₁) (hΩc j _ hb₂))))
    exact dataPlaqField_apply_congr_of_eqOn_layerBonds (D := outerSeq[h𝒳, hL, 𝔟]) hRM (hcol.containsPlaquetteBlocks hRM) hpo hpW' hb (fun h ↦ Data.piecewise_apply_of_mem hj h) fun i hi _ c hc _ _ ↦ Data.piecewise_apply_of_mem hi hc
  rw [hdata]
  rcases hjn.eq_or_lt with rfl | hjn'
  · exact (h𝒳.plaqDev_chainCutData_self_le hL hX hδ (hΛ X hX hXY) hnear hpc hpX).trans (le_max_right _ _)
  -- in the layers below `n` the data are trivial
  refine le_trans ?_ (le_max_left _ _)
  have hhn : P.oldOrder n < n := (h𝒳 X hX).oldOrder_lt
  obtain ⟨-, -, hno⟩ := (DomainSeq.mem_layerPlaquettes _).1 hpc
  have hpZ : C.plaqCells hj p ⊆ ℓ.reducedRegion P.toOperationParams X n := by
    have hU : (C.cells j hj).IsUnion (ℓ.reducedRegion P.toOperationParams X n) :=
      ((h𝒳 X hX).isUnion_reducedRegion hhn le_rfl).of_dvd ((Scales.cells_side_dvd_cells hj ℓ.ord_le hjn'.le).trans (C.cells_side_dvd_pi _))
    refine (Scales.plaqCells_subset_iff hU).2 fun y hy ↦ ?_
    refine (h𝒳.notMem_chainOldΩ_iff_of_mem_unionSites hX hhn (hpX (hsub hy))).1 fun hyΩ ↦ ?_
    refine hno y hy ((h𝒳.mem_chainCutΩ_iff hL 𝔟.M₁_le 𝔟.eMc_add_two_le (Or.inr fun h ↦ ?_) (j + 1)).2 ((h𝒳.chainOldSeq hL).Ω_anti hjn' hyΩ))
    obtain ⟨Y, hY, hyY⟩ := mem_chainReducedRegion.1 (h𝒳.chainNbhd_three_subset_chainReducedRegion h)
    exact (h𝒳.notMem_chainOldΩ_iff_of_mem_unionSites hY (h𝒳 Y hY).oldOrder_lt ((h𝒳 Y hY).treatedBox_subset_unionSites ((h𝒳 Y hY).reducedRegion_self_subset_treatedBox hyY))).2 hyY hyΩ
  have hpZ' : C.plaqCells hj p ⊆ ℓ.chainReducedRegion P.toOperationParams 𝒳 := fun y hy ↦ mem_chainReducedRegion.2 ⟨X, hX, hpZ hy⟩
  have hW₁ {y : Site C.size} (hy : y ∈ C.plaqCells hj p) : y ∉ ℓ.chainNbhd P.toOperationParams 𝒳 1 := fun h ↦
    mem_compl.1 (hW (hcells hy)) (chainNbhd_mono (by norm_num) h)
  refine ((isRegularData_one _ _ univ).mono ha).plaqDev_le_of_eqOn_plaqCells hpc (subset_univ _) (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ id) fun i hi hij b hb ↦ ?_
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
  exact chainCutData_eq_one_of_mem_bondsWithin hi (hij.trans_lt hjn') hpZ' hb fun h ↦ (Scales.mem_bondsMeeting.1 h).elim (hW₁ h₁) (hW₁ h₂)

omit [NeZero N] [CompactSpace G.carrier] in
/-- **Off the sets `X^{∼-2}` the new sequence is that of the label** (Core, `def:chain-sequences`(i), the proof of `lem:third-exists`), as `X \ X^{∼-2} ⊂ Ω_n`. -/
theorem AreSmallOld.mem_chainNewSeq_Ω_iff_of_notMem_componentInterior (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) {x : Site C.size} (hx : ∀ X ∈ 𝒳, x ∉ ℓ.componentInterior X 2) (i : ℕ) :
    x ∈ (h𝒳.chainNewSeq hL).Ω i ↔ x ∈ ℓ.Ω i := by
  rw [chainNewSeq_Ω]
  refine ⟨fun h ↦ ?_, fun h ↦ chainOldΩ_subset_chainNewΩ i (h𝒳.Ω_subset_chainOldΩ i h)⟩
  rw [chainNewΩ] at h
  split_ifs at h with hi
  swap
  · exact absurd h (notMem_empty x)
  by_cases hxZ : x ∈ ℓ.treatedRegion 𝒳
  · obtain ⟨X, hX, hxX⟩ := mem_treatedRegion.1 hxZ
    have hxn : x ∈ ℓ.Ω n := by
      by_contra hxn
      exact hx X hX ((h𝒳 X hX).unionSites_sdiff_Ω_eq_componentInterior_two ▸ mem_sdiff.2 ⟨hxX, hxn⟩)
    exact ℓ.toDomainSeq.Ω_anti hi hxn
  · have hold : x ∈ ℓ.chainOldΩ P.toOperationParams 𝒳 i := (mem_union.1 h).resolve_right hxZ
    rcases mem_union.1 hold with h' | h'
    · exact (mem_sdiff.1 h').1
    · obtain ⟨X, hX, hxX⟩ := mem_biUnion.1 h'
      exact absurd (mem_treatedRegion.2 ⟨X, hX, (mem_inter.1 hxX).2⟩) hxZ

/-- **The three links have regular data and centres** (Core, `lem:third-exists` and the last sentence of `def:chain-pair`), for a chain over any gauge field `U` whose averages are regular with the constant `a` on `Y₃ ∩ (W' ∪ 𝒵)`. The fields of the boxes, their reference data, the old field, and the data of the label are given,
the last regular with the constant `ε`, equal to the old field near the old region, and equal to the averages of `U` off `X^{∼-2}`. With `a₃ = max a η`, `a₂ = max (2L²B₃a₃) (η + 4δ)` and `2L²B₃a₂ ≤ ε` the data of the three links are regular with the constant `ε`, for configurations which are the minimal configurations of these data. -/
theorem AreSmallOld.exists_regularCentres_of_averages {K : MinimiserConstants G 𝔟.r C.L} (h𝔟 : 𝔟.IsOfMinimiser K) (hK : K.IsMinimalOrbit 𝔟.hr 𝔟.hG) (Kd : BackgroundFieldNumbers) (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) {D : ℓ.ChainDomains}
    (hD : ℓ.IsChainDomains 𝔟 𝒳 D.Y₁ ((C.pi n ℓ.ord_le).unionSites D.Y₂) ((C.pi n ℓ.ord_le).unionSites D.Y₃) ((C.pi n ℓ.ord_le).unionSites D.Y)) (hY₂ : ℓ.IsConfigDomain 𝒳 D.Y₂) (hY₃ : ℓ.IsConfigDomain 𝒳 D.Y₃)
    (Z₀ : ℓ.ChainCentre G) {a η δ ε : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ)
    (hU : IsRegularData 𝔟.hr (h𝒳.newSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites D.Y₃)) ((C.pi n ℓ.ord_le).unionSites D.Y₃ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) (Data.averages 𝔟.hr Z₀.base) a)
    (hΛ : ∀ X ∈ 𝒳, X ⊆ D.Y₃ → C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) η (ℓ.chainBoxData P.toOperationParams 𝒳 (Data.averages 𝔟.hr Z₀.base) Z₀.boxField n))
    (hnear : ℓ.IsNearBoxFields P.toOperationParams 𝒳 Z₀.cutReference Z₀.boxField δ)
    (hlabel : ∀ X ∈ ℓ.componentsIn 𝒳 D.Y₁, IsRegularData 𝔟.hr (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)) (ℓ.componentSupport X) (Z₀.labelData X) ε)
    (hold : ∀ X ∈ ℓ.componentsIn 𝒳 D.Y₁, ∀ i hi, ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi, b ∈ C.bondsWithin i hi (ℓ.componentInterior X) → b ∈ C.bondsMeeting i hi (ℓ.chainNbhd P.toOperationParams (ℓ.componentsIn 𝒳 D.Y₁) 1) → Z₀.oldField i b.1 b.2 = Z₀.labelData X i b.1 b.2)
    (hshell : ∀ X ∈ ℓ.componentsIn 𝒳 D.Y₁, ∀ i hi, ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi, b ∈ C.bondsWithin i hi (ℓ.componentInterior X) → b ∉ C.bondsMeeting i hi (ℓ.componentInterior X 2) → Z₀.labelData X i b.1 b.2 = Data.averages 𝔟.hr Z₀.base i b.1 b.2)
    (hε : 2 * ((C.L : ℝ) ^ 2 * (K.B₃ * max (2 * ((C.L : ℝ) ^ 2 * (K.B₃ * max a η))) (η + 4 * δ))) ≤ ε) (hε₁ : ε ≤ 𝔟.a₁v) :
    ∃ Z : ℓ.ChainCentre G, (Z.base = Z₀.base ∧ Z.boxField = Z₀.boxField ∧ Z.cutReference = Z₀.cutReference ∧ Z.oldField = Z₀.oldField ∧ Z.labelData = Z₀.labelData) ∧
      (IsRegularData 𝔟.hr (h𝒳.newSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites D.Y₃)) ((C.pi n ℓ.ord_le).unionSites D.Y₃ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) (h𝒳.firstLink 𝔟 hL Z).data ε ∧
        (h𝒳.newSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites D.Y₃)).IsCentreAt 𝔟.hr 𝔟.hG ((C.pi n ℓ.ord_le).unionSites D.Y₃ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) 𝔟.a₀v 𝔟.a₁v Kd ε (h𝒳.firstLink 𝔟 hL Z).data (h𝒳.firstLink 𝔟 hL Z)) ∧
      (IsRegularData 𝔟.hr (h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites D.Y₂)) ((C.pi n ℓ.ord_le).unionSites D.Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport)) (h𝒳.secondLink 𝔟 hL Z).data ε ∧
        (h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites D.Y₂)).IsCentreAt 𝔟.hr 𝔟.hG ((C.pi n ℓ.ord_le).unionSites D.Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport)) 𝔟.a₀v 𝔟.a₁v Kd ε (h𝒳.secondLink 𝔟 hL Z).data (h𝒳.secondLink 𝔟 hL Z)) ∧
      IsRegularData 𝔟.hr (ℓ.labelSeqOn 𝔟 D.Y₁) (D.Y₁ ∩ ℓ.linkSupport) (ℓ.thirdLink P.toOperationParams 𝒳 𝔟 D.Y₁ Z).data ε ∧
        (ℓ.labelSeqOn 𝔟 D.Y₁).IsCentreAt 𝔟.hr 𝔟.hG (D.Y₁ ∩ ℓ.linkSupport) 𝔟.a₀v 𝔟.a₁v Kd ε (ℓ.thirdLink P.toOperationParams 𝒳 𝔟 D.Y₁ Z).data (ℓ.thirdLink P.toOperationParams 𝒳 𝔟 D.Y₁ Z) := by
  have hM₁ : 0 < 𝔟.M₁ := h𝔟.M₁_eq.symm ▸ K.M₁_pos
  -- the hypotheses of the minimiser on the three supports
  obtain ⟨Wl, hWl⟩ := h𝔟.exists_support_toDomainSeq_eq_linkSupport ℓ
  have H₃ : (h𝒳.newSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites D.Y₃)).MinimiserHyp 𝔟.hr ((C.pi n ℓ.ord_le).unionSites D.Y₃ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) 𝔟.hG 𝔟.a₀v 𝔟.a₁v K.B₃ :=
    h𝔟.minimiserHyp hK le_rfl _ (isSupport_firstSetting (h𝒳 := h𝒳) (𝔟 := 𝔟) (hL := hL) (Y := D.Y₃) hM₁ h𝔟.eM₁_le_eM h𝔟.R₂_mul_M₁_le).toSupport
  have Ho : outerSeq[h𝒳, hL, 𝔟].MinimiserHyp 𝔟.hr (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport) 𝔟.hG 𝔟.a₀v 𝔟.a₁v K.B₃ :=
    hWl ▸ h𝔟.minimiserHyp hK le_rfl _ (h𝒳.chainOuterInterSupport hL 𝔟.M₁_le 𝔟.eMc_add_two_le hM₁ h𝔟.eM₁_le_eM h𝔟.R₂_mul_M₁_le Wl)
  have H₂ : (h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites D.Y₂)).MinimiserHyp 𝔟.hr ((C.pi n ℓ.ord_le).unionSites D.Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport)) 𝔟.hG 𝔟.a₀v 𝔟.a₁v K.B₃ :=
    hWl ▸ h𝔟.minimiserHyp_localisedSeq_inter hK (h𝒳.chainOuterInterSupport hL 𝔟.M₁_le 𝔟.eMc_add_two_le hM₁ h𝔟.eM₁_le_eM h𝔟.R₂_mul_M₁_le Wl) le_rfl ℓ.ord_le (𝔟.isUnion_grid_of_isUnion_pi hD.isUnion₂)
  have H₁ : (ℓ.labelSeqOn 𝔟 D.Y₁).MinimiserHyp 𝔟.hr (D.Y₁ ∩ ℓ.linkSupport) 𝔟.hG 𝔟.a₀v 𝔟.a₁v K.B₃ :=
    hWl ▸ h𝔟.minimiserHyp_localisedSeq_inter hK Wl 𝔟.eMc_le_eM ℓ.ord_le (hg := by have := 𝔟.eMc_add_one_add_le ℓ.ord_le; omega) (hD.toHasChainCollars.isUnion₁.of_dvd (Scales.grid_side_dvd _ _ (by omega)))
  -- the numbers
  have hE {t : ℝ} (ht : 0 ≤ t) : t ≤ 2 * ((C.L : ℝ) ^ 2 * (K.B₃ * t)) := by
    have h₁ : t ≤ K.B₃ * t := le_mul_of_one_le_left ht K.one_le_B₃
    have h₂ : K.B₃ * t ≤ (C.L : ℝ) ^ 2 * (K.B₃ * t) := le_mul_of_one_le_left (mul_nonneg K.B₃_nonneg ht) (one_le_pow₀ (by exact_mod_cast C.L_pos))
    linarith only [h₁, h₂, ht]
  obtain ⟨a₃, ha₃⟩ : ∃ a₃ : ℝ, a₃ = max a η := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ a₂ : ℝ, a₂ = max (2 * ((C.L : ℝ) ^ 2 * (K.B₃ * a₃))) (η + 4 * δ) := ⟨_, rfl⟩
  rw [← ha₃, ← ha₂] at hε
  have ha₃₀ : 0 ≤ a₃ := ha₃ ▸ ha.trans (le_max_left a η)
  have ha₃₂ : 2 * ((C.L : ℝ) ^ 2 * (K.B₃ * a₃)) ≤ a₂ := ha₂ ▸ le_max_left _ _
  have ha₂₀ : 0 ≤ a₂ := ha₃₀.trans ((hE ha₃₀).trans ha₃₂)
  have ha₂ε : a₂ ≤ ε := (hE ha₂₀).trans hε
  have ha₃ε : a₃ ≤ ε := ((hE ha₃₀).trans ha₃₂).trans ha₂ε
  -- the three configurations
  let V₃ : Data G C.toScales := (h𝒳.chainNewSeq hL).realLinkData 𝔟.hr (ℓ.chainBoxData P.toOperationParams 𝒳 (Data.averages 𝔟.hr Z₀.base) Z₀.boxField) Z₀.base
  let c₃ : GField G C.size := (axialMinimiser 𝔟.hr (h𝒳.newSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites D.Y₃)) ((C.pi n ℓ.ord_le).unionSites D.Y₃ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) 𝔟.hG (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) 𝔟.a₀v 𝔟.a₁v V₃).extend 1
  let V₂ : Data G C.toScales := outerSeq[h𝒳, hL, 𝔟].realLinkData 𝔟.hr (ℓ.chainCutData P.toOperationParams 𝒳 (Data.averages 𝔟.hr Z₀.base) Z₀.cutReference) c₃
  let c₂ : GField G C.size := (axialMinimiser 𝔟.hr (h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites D.Y₂)) ((C.pi n ℓ.ord_le).unionSites D.Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport)) 𝔟.hG (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) 𝔟.a₀v 𝔟.a₁v V₂).extend 1
  let Z₂ : ℓ.ChainCentre G := { Z₀ with field₃ := c₃, field₂ := c₂, radius := Kd.Cd * ε, bound := Kd.B₆ }
  let c₁ : GField G C.size := (axialMinimiser 𝔟.hr (ℓ.labelSeqOn 𝔟 D.Y₁) (D.Y₁ ∩ ℓ.linkSupport) 𝔟.hG (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) 𝔟.a₀v 𝔟.a₁v (ℓ.thirdLink P.toOperationParams 𝒳 𝔟 D.Y₁ Z₂).data).extend 1
  have hc₃ : restrict ((C.pi n ℓ.ord_le).unionSites D.Y₃ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) c₃ = axialMinimiser 𝔟.hr (h𝒳.newSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites D.Y₃)) ((C.pi n ℓ.ord_le).unionSites D.Y₃ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) 𝔟.hG (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) 𝔟.a₀v 𝔟.a₁v V₃ := restrict_extend _ _
  have hc₂ : restrict ((C.pi n ℓ.ord_le).unionSites D.Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport)) c₂ = axialMinimiser 𝔟.hr (h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites D.Y₂)) ((C.pi n ℓ.ord_le).unionSites D.Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport)) 𝔟.hG (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) 𝔟.a₀v 𝔟.a₁v V₂ := restrict_extend _ _
  -- the first link
  have hreg₃ : IsRegularData 𝔟.hr (h𝒳.newSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites D.Y₃)) ((C.pi n ℓ.ord_le).unionSites D.Y₃ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) V₃ a₃ :=
    ha₃ ▸ h𝒳.isRegularData_firstLink_of_averages hL hY₃ (Z := Z₂) hU hΛ
  have hY₂₃ : (C.pi n ℓ.ord_le).unionSites D.Y₂ ⊆ (C.pi n ℓ.ord_le).unionSites D.Y₃ := hD.toHasChainCollars.subset₂₃
  obtain ⟨hU₃, hF₃⟩ := averages_at_link (D := h𝒳.newSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites D.Y₃)) (D' := h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites D.Y₂)) h𝔟 H₃ H₂ (h𝒳.outerSeqOn_Ω_subset_newSeqOn_Ω hY₂₃)
    (inter_subset_inter hY₂₃ (inter_subset_right.trans subset_union_left)) ha₃₀ (ha₃ε.trans hε₁) ((ha₃₂.trans ha₂ε).trans hε₁) hreg₃ (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) hc₃
  -- the second link
  have hmin₃ {x : Site C.size} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites D.Y₂) {i : ℕ} (hi : i ≤ n) : x ∈ minimalDomain C.toScales 𝔟.eMc 𝔟.M₁ ((C.pi n ℓ.ord_le).unionSites D.Y₃) i :=
    CubeSystem.mem_minimalDomain_of_enlargeSites_subset (by omega) 𝔟.M₁_le 𝔟.eMc_add_two_le hD.second hx (by rw [Blocks.dinf_self]; exact Nat.zero_le _) hi
  have hreg₂ : IsRegularData 𝔟.hr (h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites D.Y₂)) ((C.pi n ℓ.ord_le).unionSites D.Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport)) V₂ a₂ := by
    rw [ha₂]
    refine h𝒳.isRegularData_secondLink_of_averages hL hY₂ inter_subset_left Ho.two_mul_L_le Ho.hasCollar (Z := Z₂) (ha₃₀.trans (hE ha₃₀)) hδ hF₃ (fun i hi b hb hbW hbΛ ↦ ?_) (fun X hX hXY ↦ hΛ X hX (hXY.trans (CubeGrid.unionSites_subset_unionSites.1 hY₂₃))) hnear
    obtain ⟨hb₁, hb₂⟩ := Scales.mem_bondsWithin.1 hbW
    have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds h𝒳.chainNewSeq_Ω_succ hb
    have hb' : b ∈ (h𝒳.newSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites D.Y₃)).layerBonds i hi := by
      refine (DomainSeq.mem_layerBonds_congr fun m x _ hx ↦ ?_).1 hb
      have hxY : x ∈ (C.pi n ℓ.ord_le).unionSites D.Y₂ := by
        rcases hx with rfl | rfl
        exacts [(mem_inter.1 hb₁).1, (mem_inter.1 hb₂).1]
      rcases le_or_gt m n with hm | hm
      · rw [newSeqOn, DomainSeq.localisedSeq_Ω_of_le hm]
        exact ⟨fun h ↦ mem_inter.2 ⟨h, hmin₃ hxY hm⟩, fun h ↦ (mem_inter.1 h).1⟩
      · rw [newSeqOn, DomainSeq.localisedSeq_Ω_of_lt hm, chainNewSeq_Ω, chainNewΩ, ite_eq_right (by omega)]
    have hsub : (C.pi n ℓ.ord_le).unionSites D.Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport) ⊆ (C.pi n ℓ.ord_le).unionSites D.Y₃ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳) :=
      inter_subset_inter hY₂₃ (inter_subset_right.trans subset_union_left)
    exact ((hU₃.layer i hi b hb' (hsub hb₁) (hsub hb₂)).trans ((Data.piecewise_apply_of_mem hi hb).trans (chainBoxData_of_notMem hi hbΛ))).symm
  have hα : 0 ≤ K.B₃ * a₂ := mul_nonneg K.B₃_nonneg ha₂₀
  have hreg : restrict ((C.pi n ℓ.ord_le).unionSites D.Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport)) c₂ ∈ regularFields (h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites D.Y₂)) ((C.pi n ℓ.ord_le).unionSites D.Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport)) 𝔟.hG (K.B₃ * a₂) :=
    hc₂.symm ▸ H₂.axialMinimiser_mem_regularFields (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) ha₂₀ (ha₂ε.trans hε₁) hreg₂
  have hU₂ : (Data.averages 𝔟.hr c₂).EqOnLayers (h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites D.Y₂)) ((C.pi n ℓ.ord_le).unionSites D.Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport)) V₂ :=
    (averages_at_link (D := h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites D.Y₂)) (D' := h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites D.Y₂)) h𝔟 H₂ H₂ (fun _ ↦ Subset.rfl) Subset.rfl ha₂₀ (ha₂ε.trans hε₁) (hε.trans hε₁) hreg₂ (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) hc₂).1
  -- the points of `Y₁` off the sets `X^{∼-2}`
  have hoff {x : Site C.size} (hxY : x ∈ D.Y₁) (hx : ∀ X ∈ ℓ.componentsIn 𝒳 D.Y₁, x ∉ ℓ.componentInterior X 2) : ∀ X ∈ 𝒳, x ∉ ℓ.componentInterior X 2 := fun X hX h ↦
    hx X (mem_componentsIn.2 ⟨hX, hD.unionSites_subset X hX ⟨x, mem_inter.2 ⟨componentInterior_subset _ h, hxY⟩⟩⟩) h
  have hbox {x : Site C.size} (hx : ∀ X ∈ 𝒳, x ∉ ℓ.componentInterior X 2) : x ∉ ℓ.treatedBoxRegion P.toOperationParams 𝒳 := fun h ↦ by
    obtain ⟨X, hX, hxX⟩ := mem_treatedBoxRegion.1 h
    exact hx X hX ((h𝒳 X hX).treatedBox_subset_componentInterior_two hxX)
  have hout {x : Site C.size} (hx : ∀ X ∈ 𝒳, x ∉ ℓ.componentInterior X 2) : x ∈ ℓ.chainOuterRegion P.toOperationParams 𝒳 := mem_compl.2 fun h ↦ by
    obtain ⟨X, hX, hxX⟩ := h𝒳.exists_mem_componentInterior_two (chainNbhd_mono (by norm_num) h)
    exact hx X hX hxX
  have hseq {x : Site C.size} (hx : ∀ X ∈ 𝒳, x ∉ ℓ.componentInterior X 2) (i : ℕ) : x ∈ outerSeq[h𝒳, hL, 𝔟].Ω i ↔ x ∈ ℓ.Ω i :=
    (h𝒳.mem_chainOuterSeq_Ω_iff hL _ _ (hbox hx) i).trans (h𝒳.mem_chainNewSeq_Ω_iff_of_notMem_componentInterior hL hx i)
  have hseqOn {x : Site C.size} (hxY : x ∈ D.Y₁) (hx : ∀ X ∈ 𝒳, x ∉ ℓ.componentInterior X 2) (i : ℕ) : x ∈ (h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites D.Y₂)).Ω i ↔ x ∈ ℓ.Ω i := by
    rcases le_or_gt i n with hi | hi
    · rw [outerSeqOn, DomainSeq.localisedSeq_Ω_of_le hi, mem_inter, hseq hx i]
      exact and_iff_left (hD.toHasChainCollars.mem_minimalDomain (by omega) hxY (by rw [Blocks.dinf_self]; exact Nat.zero_le _) hi)
    · rw [outerSeqOn, DomainSeq.localisedSeq_Ω_of_lt hi, ℓ.Ω_of_lt _ hi]
  have hsupp {x : Site C.size} (hxY : x ∈ D.Y₁ ∩ ℓ.linkSupport) (hx : ∀ X ∈ 𝒳, x ∉ ℓ.componentInterior X 2) : x ∈ (C.pi n ℓ.ord_le).unionSites D.Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport) :=
    mem_inter.2 ⟨hD.toHasChainCollars.subset₁₂ (mem_inter.1 hxY).1, mem_inter.2 ⟨hout hx, (mem_inter.1 hxY).2⟩⟩
  -- the third link
  have hreg₁ : IsRegularData 𝔟.hr (ℓ.labelSeqOn 𝔟 D.Y₁) (D.Y₁ ∩ ℓ.linkSupport) (ℓ.thirdLink P.toOperationParams 𝒳 𝔟 D.Y₁ Z₂).data ε := by
    refine h𝒳.isRegularData_thirdLink (W' := ℓ.linkSupport) (Z := Z₂) (α₂ := K.B₃ * a₂) h𝔟 hK hL ℓ.linkSupport_subset_supportPlus H₁.hasCollar H₁.two_mul_L_le hlabel hold hshell (fun i hi b hb hbY hbI ↦ ?_) hα
      (h𝔟.le_regAvgSmallConst_of_two_mul_le (hε.trans hε₁)) hε fun j hj x μ ν hx hxI ↦ ?_
    · obtain ⟨hb₁, hb₂⟩ := Scales.mem_bondsWithin.1 hbY
      have h₁ : ∀ X ∈ 𝒳, (C.cells i hi).centre b.2 ∉ ℓ.componentInterior X 2 := hoff (mem_inter.1 hb₁).1 fun X hX h ↦ hbI X hX (Scales.mem_bondsMeeting.2 (.inl h))
      have h₂ : ∀ X ∈ 𝒳, (C.cells i hi).centre (b.2 + unit _ b.1) ∉ ℓ.componentInterior X 2 := hoff (mem_inter.1 hb₂).1 fun X hX h ↦ hbI X hX (Scales.mem_bondsMeeting.2 (.inr h))
      have hbo : b ∈ outerSeq[h𝒳, hL, 𝔟].layerBonds i hi := (DomainSeq.mem_layerBonds_congr fun m x _ hx ↦ by
        rcases hx with rfl | rfl
        exacts [hseq h₁ m, hseq h₂ m]).2 hb
      have hbo' : b ∈ (h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites D.Y₂)).layerBonds i hi := (DomainSeq.mem_layerBonds_congr fun m x _ hx ↦ by
        rcases hx with rfl | rfl
        exacts [hseqOn (mem_inter.1 hb₁).1 h₁ m, hseqOn (mem_inter.1 hb₂).1 h₂ m]).2 hb
      have hbΛ : b ∉ C.bondsMeeting i hi (ℓ.treatedBoxRegion P.toOperationParams 𝒳) := fun h ↦ (Scales.mem_bondsMeeting.1 h).elim (hbox h₁) (hbox h₂)
      exact ((hU₂.layer i hi b hbo' (hsupp hb₁ h₁) (hsupp hb₂ h₂)).trans ((Data.piecewise_apply_of_mem hi hbo).trans (h𝒳.chainCutData_of_notMem hi hbΛ))).symm
    · refine DomainSeq.HasSmallPlaquettesOn.of_restrict_mem_regularFields hα hreg j (hj.trans ℓ.ord_le) x μ ν fun y hy ↦ ?_
      obtain ⟨hyY, hyΩ⟩ := mem_inter.1 (hx hy)
      have h₁ : ∀ X ∈ 𝒳, y ∉ ℓ.componentInterior X 2 := hoff (mem_inter.1 hyY).1 fun X hX h ↦ disjoint_left.1 (hxI X hX) hy h
      exact mem_inter.2 ⟨hsupp hyY h₁, (hseqOn (mem_inter.1 hyY).1 h₁ j).2 (DomainSeq.localisedSeq_Ω_subset j hyΩ)⟩
  exact ⟨{ Z₂ with field₁ := c₁ }, ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨hreg₃.mono ha₃ε, rfl, hc₃, rfl, rfl⟩, ⟨hreg₂.mono ha₂ε, rfl, hc₂, rfl, rfl⟩, hreg₁, rfl, restrict_extend _ _, rfl, rfl⟩

end CoreLean.WilsonLoop.Label

end
