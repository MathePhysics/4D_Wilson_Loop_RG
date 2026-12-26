module

public import CoreLean.WilsonLoop.Core.LevelBlockMap
public import CoreLean.WilsonLoop.Core.LevelCurvatureJet
public import CoreLean.WilsonLoop.Core.LevelGammaBounds
public import CoreLean.WilsonLoop.Core.UnitLocalOperators

/-!
# The map `C` and the gauge-fixing term of a step to the first order in the background

At the background `U(B)` of a field `B` of the top lattice, the map `C(V)` of the star bonds of a
step (Core `def:unit-average`(iii)) and the operator of the gauge-fixing term `𝐆^{(2)}(V)` of its
form (Core `eq:unit-gauge-fixing`), `V = M^j(U(B))`, are to the first order in `B` vertex families
with one-loop bounds, of the degree `0` and the cost `0` of an insertion, with a constant which
depends on `G` and `L` only (Supplement `S-prop:current-terms`(d)).  Both are built from local maps
between the levels `j` and `j + 1` (`levelBlockMap`), by transposes, products and sums.

## Main statements

* `ZeroCouplingSetting.exists_eventually_isOneLoopJet_levelStarProjAt`: **the map `C` of the star
  bonds**.
* `ZeroCouplingSetting.exists_eventually_isOneLoopJet_unitFormGauge`: **the gauge-fixing term**.

Each statement gives also that the family is smooth in `B` at `0` on the large tori.

## References

* Supplement `S-prop:current-terms`(d), `S-sec:symbols` ("Symbols").
* Core `def:unit-average`(ii), (iii), `def:unit-form`(i), `eq:unit-gauge-fixing`.
-/

@[expose] public section

open Filter Representation AddAction
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting

open GaugeGroup LatticePaths MultiscaleAverages RelativeAverage
open scoped TowerAction LevelAction LinearMap.ModuleTopology Topology

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) (Φ : LocalBlockMap N L) {n j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤

/-! ### Local maps on the forms of the unit lattice of a level -/

/-- **A local map from the forms of the unit lattice of the level `j`** to those of the level
`j + 1` of the tower. -/
def levelFineBlockMap (n m j : ℕ) (hj : j ≤ n) (V : Config N (P.levelSize n m j)) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j)) →L[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m (j + 1))) :=
  LinearMap.toContinuousLinearMap (P.levelBlockMap Φ n m j hj V) ∘L
    LinearMap.toContinuousLinearMap (P.levelUnitForm1L2 n m j hj).toLinearMap

/-- The values are those of the local map of the unit lattice. -/
theorem levelFineBlockMap_apply (m : ℕ) (hj : j ≤ n) (V : Config N (P.levelSize n m j))
    (f : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j)))
    (b : Fin 4 × Site (P.levelSize n m (j + 1))) :
    (P.levelFineBlockMap Φ n m j hj V f).ofLp b =
      (LocalBlockMap.bondMap (L := (P.chainScales n m).L) G.lieInput_of_compactSpace Φ
        (V.cast (P.levelSize_eq_L_mul_cellNum n m j hj)) f).ofLp (Site.bondCastEquiv
          (Scales.cellNum_eq_nn (P.le_chainScales_k m (Nat.succ_le_succ hj))).symm b) := by
  have hf : LieSpace.castForm1L2 h𝔤 (P.levelSize_eq_L_mul_cellNum n m j hj)
      (P.levelUnitForm1L2 n m j hj f) = f := by
    simpa only [LieSpace.castForm1L2_symm] using (P.levelUnitForm1L2 n m j hj).symm_apply_apply f
  exact congrArg (fun f ↦ (LocalBlockMap.bondMap (L := (P.chainScales n m).L) h𝔤 Φ
    (V.cast (P.levelSize_eq_L_mul_cellNum n m j hj)) f).ofLp (Site.bondCastEquiv
      (Scales.cellNum_eq_nn (P.le_chainScales_k m (Nat.succ_le_succ hj))).symm b)) hf

/-- **The local maps on the forms of the unit lattice of a level to the first order in the field of
the top lattice** (Supplement `S-prop:current-terms`(d)), and their smoothness. -/
theorem exists_eventually_isOneLoopJet_levelFineBlockMap [ConnectedSpace G.carrier] [NeZero L] :
    ∃ M ≥ (0 : ℝ), ∀ᶠ P in regime G L, ∀ n j (hj : j ≤ n),
      IsOneLoopJet atTop (fun m ↦ P.levelBondChart n m j hj)
        (fun m ↦ P.towerBondChart n m (j + 1) (Nat.succ_le_succ hj)) 𝔤ᵣ 𝔤ᵣ
        (fun m ↦ P.levelFineBondRep n m j) (fun m ↦ P.levelBondRep n m (.id _) (j + 1))
        (fun m _ B ↦ P.levelFineBlockMap Φ n m j hj
          (P.chainLevelConfig n m (P.chainLandauConfig n m B) j)) 0 0 M ∧
      ∀ᶠ m in atTop, ∀ k : WithTop ℕ∞, ContDiffAt ℝ k (fun B ↦ P.levelFineBlockMap Φ n m j hj
        (P.chainLevelConfig n m (P.chainLandauConfig n m B) j)) 0 := by
  obtain ⟨M, hM0, hM⟩ := exists_eventually_isOneLoopJet_levelBlockMap (G := G) Φ
  refine ⟨6 * M * 1, by positivity, ?_⟩
  filter_upwards [hM, eventually_contDiffAt_levelBlockMap (G := G) Φ] with P hP hd n j hj
  exact ⟨(hP n j hj).comp (P.isOneLoopVertexFamily_levelUnitForm1L2 hj 0).isOneLoopJet le_rfl
    le_rfl (add_zero 0), (hd n j hj).mono fun m hm k ↦ (hm k).clm_comp contDiffAt_const⟩

/-! ### The configurations of a level near `1` -/

/-- **The configurations near `1` at which the operators of the level `j` are local maps**: at the
average `M^j(U)`, the loops of the bonds lie in the ball of the averages of the setting and in that
of radius `1`, so that the averages do not depend on the radius, and the transports of the blocks
preserve `𝔤`. -/
structure HasLocalLevelMaps (m : ℕ) (hj : j ≤ n) (U : Config N (P.chainScales n m).size) :
    Prop where
  avgLoopsLtAt : ∀ c : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)),
    ((P.chainLevelConfig n m U j).cast (P.levelSize_eq_L_mul_cellNum n m j hj)).AvgLoopsLtAt
      P.r (P.chainScales n m).L c.1 c.2
  avgLoopsLtAt_radius_one : ∀ c : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)),
    ((P.chainLevelConfig n m U j).cast (P.levelSize_eq_L_mul_cellNum n m j hj)).AvgLoopsLtAt
      1 (P.chainScales n m).L c.1 c.2
  unitTransportsPreserveLie : UnitTransportsPreserveLie G (P.chainScales n m).L
    ((P.chainLevelConfig n m U j).cast (P.levelSize_eq_L_mul_cellNum n m j hj)) Finset.univ

/-- **The backgrounds `U(B)`, `B` near `0`, have local maps** on the large tori. -/
theorem eventually_hasLocalLevelMaps_chainLandauConfig [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n j (hj : j ≤ n), ∀ᶠ m in atTop, ∀ᶠ B in 𝓝 0,
      P.HasLocalLevelMaps m hj (P.chainLandauConfig n m B) := by
  filter_upwards [eventually_analyticAt_chainLandauConfig] with P han n j hj
  have hj' := hj.trans n.le_succ
  refine .of_forall fun m ↦ ?_
  have hm := P.eventually_chainLevelConfig_eq_expField n m j hj'
  have h1 := (han n m).1
  have hV (σ w) : ContinuousAt (fun B ↦ (((P.chainLevelConfig n m (P.chainLandauConfig n m B)
      j).cast (P.levelSize_eq_L_mul_cellNum n m j hj) σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
        Matrix (Fin N) (Fin N) ℂ)) 0 := by
    simp only [Config.cast_apply_eq]
    exact (P.analyticAt_chainLevelConfig_apply hj' h1 (han n m).2 σ _).continuousAt
  have hV1 : (P.chainLevelConfig n m (P.chainLandauConfig n m 0) j).cast
      (P.levelSize_eq_L_mul_cellNum n m j hj) = 1 := by
    rw [h1, P.chainLevelConfig_one hj', Config.cast_one]
  have hl {r : ℝ} (hr : 0 < r) (c : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1))) :=
    Config.eventually_avgLoopsLtAt hV (r := r) (L := (P.chainScales n m).L) (μ := c.1) (y := c.2)
      (by rw [hV1]; exact Config.avgLoopsLtAt_one hr)
  have hG : ∀ᶠ B in 𝓝 0, LatticeKappa.IsGField G ((P.chainLevelConfig n m
      (P.chainLandauConfig n m B) j).cast (P.levelSize_eq_L_mul_cellNum n m j hj)) := by
    filter_upwards [hm] with B hB
    rw [hB]
    exact fun μ x ↦ by
      rw [Config.cast_apply_eq]
      exact GField.isGField_toConfig _ _ _
  filter_upwards [eventually_all.2 (hl P.isLogRadius.pos), eventually_all.2 (hl one_pos),
    eventually_unitTransportsPreserveLie G.isClosed_mats hV hV1 hG Finset.univ] with B h h' h''
  exact ⟨h, h', h''⟩

/-! ### The map `C` of the star bonds -/

/-- **The map `C(V)` on the unit lattice of a level** (Core `def:unit-average`(iii)), where the
maps are local: the identity minus the transpose of the reading at the central bonds
after the local map `(L q_c)⁻¹ (L Q̃ B)(c)`, formed at the radius `1`. -/
theorem bondProj_levelUnitData_eq (m : ℕ) (hj : j ≤ n) (U : Config N (P.chainScales n m).size)
    (hU : P.HasLocalLevelMaps m hj U) :
    LinearMap.toContinuousLinearMap
        ((P.levelUnitData n m j hj U).bondProj G.lieInput_of_compactSpace) =
      1 - ContinuousLinearMap.adjoint
        (P.levelFineSlotLinear (centralSlotFormula G L) n m j hj) ∘L
          P.levelFineBlockMap (LocalBlockMap.starAverage N one_pos le_rfl P.odd_L) n m j hj
            (P.chainLevelConfig n m U j) := by
  have hc : P.levelSize n m (j + 1) = (P.chainScales n m).cellNum (j + 1) :=
    (Scales.cellNum_eq_nn (P.le_chainScales_k m (Nat.succ_le_succ hj))).symm
  have hh : (P.chainScales n m).blockRadius = L / 2 := by
    have := P.odd_L
    rw [Scales.blockRadius, chainScales_L]
    grind
  have hh' : ((P.chainScales n m).blockRadius : ℤ) = ((L / 2 : ℕ) : ℤ) := congrArg _ hh
  have hs : (P.levelUnitData n m j hj U).sets.coarse = Finset.univ := P.coarse_levelSets n m j hj
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_right ℝ fun g ↦ ?_
  have hC : (P.levelUnitData n m j hj U).bondProj h𝔤 f =
      LieSpace.compressForm1L2 h𝔤 ((unitProj P.r (P.chainScales n m).L
        ((P.chainLevelConfig n m U j).cast (P.levelSize_eq_L_mul_cellNum n m j hj))
          Finset.univ).toLinearMap.restrictScalars ℝ) f := by
    rw [UnitFormData.bondProj, UnitFormData.proj, hs]
    rfl
  rw [LinearMap.coe_toContinuousLinearMap', hC, inner_compressForm1L2_unitProj h𝔤
    P.isLogRadius.pos P.isLogRadius.lt_one.le (P.chainScales n m).odd_L, sub_apply, inner_sub_left,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply
      (x := P.levelFineBlockMap _ n m j hj _ _)]
  refine congrArg (⟪f, g⟫ - ·)
    (((Site.bondCastEquiv hc).sum_comp _).symm.trans (Finset.sum_congr rfl fun b _ ↦ ?_))
  rw [P.unitCentralBond_bondCastEquiv m hj, levelFineBlockMap_apply]
  refine congrArg₂ (⟪·, ·⟫) ?_ ?_
  · exact congrArg (fun T ↦ LieSpace.proj h𝔤 (T (LieSpace.valForm1L2 h𝔤 _ f)))
      (LocalBlockMap.starAverage_eq_of_avgLoopsLtAt P.isLogRadius.pos P.isLogRadius.lt_one.le
        one_pos le_rfl (P.chainScales n m).odd_L (hU.avgLoopsLtAt _) (hU.avgLoopsLtAt_radius_one _))
  · rw [hh']
    exact (P.levelUnitForm1L2_apply_ofs_up m hj g _ _ _).symm

/-- **The map `C(V)` of the star bonds of a step to the first order in the background** (Supplement
`S-prop:current-terms`(d); Core `def:unit-average`(iii)): at `V = M^j(U(B))`, with a constant which
depends on `G` and `L` only, and smooth in `B` at `0` on the large tori. -/
theorem exists_eventually_isOneLoopJet_levelStarProjAt [ConnectedSpace G.carrier] :
    ∃ M ≥ (0 : ℝ), ∀ᶠ P in regime G L, ∀ n j (hj : j ≤ n),
      IsOneLoopJet atTop (fun m ↦ P.levelStarChart n m j hj) (fun m ↦ P.levelBondChart n m j hj)
        𝔤ᵣ 𝔤ᵣ (fun m ↦ P.levelStarRep n m j hj (P.levelTranslationHom n m j))
        (fun m ↦ P.levelFineBondRep n m j)
        (fun m _ B ↦ LinearMap.toContinuousLinearMap (P.levelStarProjAt n m j hj
          (P.towerConfig n m (P.chainLandauConfig n m B)))) 0 0 M ∧
      ∀ᶠ m in atTop, ∀ k : WithTop ℕ∞, ContDiffAt ℝ k (fun B ↦ LinearMap.toContinuousLinearMap
        (P.levelStarProjAt n m j hj (P.towerConfig n m (P.chainLandauConfig n m B)))) 0 := by
  by_cases hL : Odd L
  swap
  · exact ⟨0, le_rfl, .of_forall fun P ↦ (hL P.odd_L).elim⟩
  have : NeZero L := ⟨hL.pos.ne'⟩
  obtain ⟨M, hM0, hM⟩ := exists_eventually_isOneLoopJet_levelFineBlockMap (G := G)
    (LocalBlockMap.starAverage N one_pos le_rfl hL)
  have hc0 := slotLinearConst_nonneg (g := centralSlotFormula G L) (3 * (L / 2) + 1)
  refine ⟨6 * (1 + 6 * (6 * slotLinearConst (centralSlotFormula G L) (3 * (L / 2) + 1) * 1) * M) *
    1, by positivity, ?_⟩
  filter_upwards [hM, eventually_hasLocalLevelMaps_chainLandauConfig] with P hP hU n j hj
  obtain ⟨hF, hFd⟩ := hP n j hj
  have hR := P.isOneLoopVertexFamily_levelFineSlotLinear hj (g := centralSlotFormula G L)
    (fun μ F F' h ↦ h _ (setOf_inR_subset_offsetBox (L / 2) (inR_single _ _))) 0
  have hid := IsOneLoopVertexFamily.id (l := atTop) (c := fun m ↦ P.levelBondChart n m j hj)
    (e₀ := 𝔤ᵣ) (E := LieSpace h𝔤) (ρ := fun m ↦ P.levelFineBondRep n m j)
    (fun m ↦ isComplexification_bondTranslationRep (P.levelFineSiteHom n m j) h𝔤) 0
  have hC := (hid.isOneLoopJet.sub
    (hR.isOneLoopJet.adjoint.comp hF le_rfl le_rfl (add_zero 0))).comp
    (P.isOneLoopVertexFamily_extendL2_starBonds hj 0).isOneLoopJet le_rfl le_rfl (add_zero 0)
  have he (m : ℕ) {U : Config N (P.chainScales n m).size} (h : P.HasLocalLevelMaps m hj U) :
      LinearMap.toContinuousLinearMap (P.levelStarProjAt n m j hj (P.towerConfig n m U)) =
        (1 - ContinuousLinearMap.adjoint
          (P.levelFineSlotLinear (centralSlotFormula G L) n m j hj) ∘L
            P.levelFineBlockMap (LocalBlockMap.starAverage N one_pos le_rfl hL) n m j hj
              (P.chainLevelConfig n m U j)) ∘L
          LinearMap.toContinuousLinearMap (LieSpace.extendL2 h𝔤
            ((↑) : (P.levelSets n m j hj).starBonds → Fin 4 × Site (P.levelFineSize n m j))) := by
    rw [levelStarProjAt_def, levelUnitDataAt_towerConfig, UnitFormData.lieFormProj_proj,
      ← P.bondProj_levelUnitData_eq m hj _ h]
    rfl
  refine ⟨hC.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [hU n j hj] with m hm _
    filter_upwards [hm] with B hB using he m hB
  · filter_upwards [hU n j hj, hFd] with m hm hd k
    exact ((contDiffAt_const.sub (contDiffAt_const.clm_comp (hd k))).clm_comp
      contDiffAt_const).congr_of_eventuallyEq (hm.mono fun B hB ↦ he m hB)

/-! ### The gauge-fixing term -/

/-- **The gauge-fixing term of the form of a step as a sum of Gram operators** (Core
`eq:unit-gauge-fixing`), where the transports preserve `𝔤`. -/
theorem levelReFormOperatorAt_unitFormGauge_eq (m : ℕ) (hj : j ≤ n)
    (U : Config N (P.chainScales n m).size)
    (hU : P.HasLocalLevelMaps m hj U) :
    LinearMap.toContinuousLinearMap
        (P.levelReFormOperatorAt unitFormGauge n m j hj (P.towerConfig n m U)) =
      ∑ x : ↥(blockPtsNonCentre L), ContinuousLinearMap.adjoint
        (P.levelFineBlockMap (LocalBlockMap.transport N P.odd_L (x : blockPts L)) n m j hj
          (P.chainLevelConfig n m U j)) ∘L
        P.levelFineBlockMap (LocalBlockMap.transport N P.odd_L (x : blockPts L)) n m j hj
          (P.chainLevelConfig n m U j) := by
  have hc : P.levelSize n m (j + 1) = (P.chainScales n m).cellNum (j + 1) :=
    (Scales.cellNum_eq_nn (P.le_chainScales_k m (Nat.succ_le_succ hj))).symm
  have hs : (P.levelUnitData n m j hj U).gaugeSites = Finset.univ := gaugeSites_torusUnitData ..
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_right ℝ fun g ↦ ?_
  rw [LinearMap.coe_toContinuousLinearMap', levelReFormOperatorAt_def, levelUnitDataAt_towerConfig,
    unitFormGauge, hs]
  refine (inner_reFormL2Operator_unitGaugeForm h𝔤 (P.chainScales n m).odd_L
    hU.unitTransportsPreserveLie f g).trans ?_
  rw [sum_apply, sum_inner]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply,
    PiLp.inner_apply]
  refine ((Site.bondCastEquiv hc).sum_comp _).symm.trans (Finset.sum_congr rfl fun b _ ↦ ?_)
  rw [levelFineBlockMap_apply, levelFineBlockMap_apply]
  rfl

/-- **The gauge-fixing term of the form of a step to the first order in the background** (Supplement
`S-prop:current-terms`(d); Core `eq:unit-gauge-fixing`): at `V = M^j(U(B))`, with a constant which
depends on `G` and `L` only, and smooth in `B` at `0` on the large tori. -/
theorem exists_eventually_isOneLoopJet_unitFormGauge [ConnectedSpace G.carrier] :
    ∃ M ≥ (0 : ℝ), ∀ᶠ P in regime G L, ∀ n j (hj : j ≤ n),
      IsOneLoopJet atTop (fun m ↦ P.levelBondChart n m j hj) (fun m ↦ P.levelBondChart n m j hj)
        𝔤ᵣ 𝔤ᵣ (fun m ↦ P.levelFineBondRep n m j) (fun m ↦ P.levelFineBondRep n m j)
        (fun m _ B ↦ LinearMap.toContinuousLinearMap (P.levelReFormOperatorAt unitFormGauge n m j hj
          (P.towerConfig n m (P.chainLandauConfig n m B)))) 0 0 M ∧
      ∀ᶠ m in atTop, ∀ k : WithTop ℕ∞, ContDiffAt ℝ k (fun B ↦ LinearMap.toContinuousLinearMap
        (P.levelReFormOperatorAt unitFormGauge n m j hj
          (P.towerConfig n m (P.chainLandauConfig n m B)))) 0 := by
  by_cases hL : Odd L ∧ 49 ≤ L
  swap
  · exact ⟨0, le_rfl, .of_forall fun P ↦ (hL ⟨P.odd_L, P.fortyNine_le_L⟩).elim⟩
  have : NeZero L := ⟨hL.1.pos.ne'⟩
  choose M hM0 hM using fun x : ↥(blockPtsNonCentre L) ↦
    exists_eventually_isOneLoopJet_levelFineBlockMap (G := G)
      (LocalBlockMap.transport N hL.1 (x : blockPts L))
  refine ⟨∑ x, 6 * M x * M x, Finset.sum_nonneg fun x _ ↦ by have := hM0 x; positivity, ?_⟩
  filter_upwards [eventually_all.2 hM, eventually_hasLocalLevelMaps_chainLandauConfig]
    with P hP hU n j hj
  have hS := IsOneLoopJet.sum Finset.univ (nonempty_blockPtsNonCentre hL.2) fun x _ ↦
    ((hP x n j hj).1.adjoint.comp (hP x n j hj).1 le_rfl le_rfl (add_zero 0))
  refine ⟨hS.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [hU n j hj] with m hm _
    filter_upwards [hm] with B hB using P.levelReFormOperatorAt_unitFormGauge_eq m hj _ hB
  · filter_upwards [hU n j hj, eventually_all.2 fun x ↦ (hP x n j hj).2] with m hm hd k
    exact (ContDiffAt.sum fun x _ ↦ (((ContinuousLinearMap.adjoint (𝕜 := ℝ)
      ).toContinuousLinearEquiv.contDiff.contDiffAt.comp 0 (hd x k)).clm_comp
        (hd x k))).congr_of_eventuallyEq
          (hm.mono fun B hB ↦ P.levelReFormOperatorAt_unitFormGauge_eq m hj _ hB)

end ZeroCouplingSetting

end CoreLean.WilsonLoop
