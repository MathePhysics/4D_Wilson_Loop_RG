module

public import CoreLean.WilsonLoop.Core.LevelAverageJet
public import CoreLean.WilsonLoop.Core.LevelUnitLocalBounds
public import CoreLean.WilsonLoop.Core.LocalBlockMap

/-!
# Local maps between two levels to the first order in the field of the top lattice

A local map of the unit lattice (`LocalBlockMap`), read between the levels `j` and `j + 1` of the
tower at the averaged configuration `M^j(U(B))` of the background `U(B)`, is to the first order in
the field `B` of the top lattice a vertex family with one-loop bounds, with a constant which depends
on the map, `G` and `L` only, not on the level or the torus (Supplement `S-prop:current-terms`(d);
Core `prop:relative-average`(viii), "One function for all scales").  At `U = 1` it is the map with
one formula on all the levels (`levelSlotLinear`), and its change is that of a stencil in the
logarithm of `M^j(U(B))`, which is bounded to the first order.

## Main definitions and statements

* `ZeroCouplingSetting.levelBlockMap`: a local map from the level `j` to the level `j + 1`.
* `ZeroCouplingSetting.isDecimatedBondLocalStencil_levelBlockMap`: it is a decimated stencil.
* `ZeroCouplingSetting.levelBlockMap_one`: its formula at `U = 1`.
* `ZeroCouplingSetting.exists_eventually_isOneLoopJet_levelBlockMap`: **its one-loop jet along the
  background**.
* `ZeroCouplingSetting.eventually_contDiffAt_levelBlockMap`: it is smooth in the field at `0`.

## References

* Supplement `S-prop:current-terms`(d), `S-sec:symbols` ("Symbols").
* Core `prop:relative-average`(viii), `def:unit-average`, `def:unit-form`(i).
-/

@[expose] public section

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup RelativeAverage

/-- **The formula of a local map at `U = 1`** in the values of a `𝔤`-valued form at the integer
offsets of the box (Core `prop:relative-average`(viii)): the map of the torus of two blocks per side
at the form with these values (`RelativeAverage.offsetForm`), projected to `𝔤`. -/
def LocalBlockMap.oneFormula {N L : ℕ} [NeZero L] {G : GaugeGroup N} (hG : G.LieInput)
    (Φ : LocalBlockMap N L) (μ : Fin 4) :
    (Fin 4 × (Fin 4 → ℤ) → LieSpace hG) →ₗ[ℝ] LieSpace hG :=
  lieSlotFormula hG (Φ.toFun (1 : Config N (L * 2)) (μ, 0) ∘ₗ offsetForm (L / 2) 0)

theorem LocalBlockMap.dependsOn_oneFormula {N L : ℕ} [NeZero L] {G : GaugeGroup N}
    (hG : G.LieInput) (Φ : LocalBlockMap N L) (μ : Fin 4) :
    DependsOn (Φ.oneFormula hG μ) (offsetBox (Fin 4) (3 * (L / 2) + 1)) :=
  ((dependsOn_comp_offsetForm _ _ _).lieSlotFormula hG).mono (setOf_inR_subset_offsetBox (L / 2))

namespace ZeroCouplingSetting

open LatticePaths MultiscaleAverages
open scoped TowerAction LinearMap.ModuleTopology Topology

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) (Φ : LocalBlockMap N L) {n j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤

/-- **A local map of the unit lattice from the level `j` to the level `j + 1`** of the tower, at a
configuration `V` of the level `j`. -/
def levelBlockMap (n m j : ℕ) (hj : j ≤ n) (V : Config N (P.levelSize n m j)) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m (j + 1))) :=
  (LieSpace.castForm1L2 G.lieInput_of_compactSpace
      (Scales.cellNum_eq_nn (P.le_chainScales_k m (Nat.succ_le_succ hj)))).toLinearMap ∘ₗ
    LocalBlockMap.bondMap (L := (P.chainScales n m).L) G.lieInput_of_compactSpace Φ
        (V.cast (P.levelSize_eq_L_mul_cellNum n m j hj)) ∘ₗ
      (LieSpace.castForm1L2 G.lieInput_of_compactSpace
        (P.levelSize_eq_L_mul_cellNum n m j hj)).toLinearMap

/-- **The local map between two levels is a decimated stencil** in the field `z` of the
configuration `e^{iz}` (`LocalBlockMap.isDecimatedBondLocalStencil_bondMap`). -/
theorem isDecimatedBondLocalStencil_levelBlockMap [NeZero L] (m : ℕ) (hj : j ≤ n) :
    IsDecimatedBondLocalStencil
      ((FundamentalChart.self (Site (P.levelSize n m j))).prodSnd (Fin 4))
      ((FundamentalChart.self (Site (P.levelSize n m (j + 1)))).prodSnd (Fin 4))
      (up (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k j)
      (up (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k j)
      (fun x : Site (L * 2) ↦ AxialReference.rep 0 (L / 2) x) Prod.fst
      (fun b : Fin 4 × Site (L * 2) ↦ AxialReference.rep 0 (L / 2) b.2) (Φ.coeff h𝔤)
      (bareMapFamily h𝔤 (P.levelBlockMap Φ n m j hj)) :=
  LocalBlockMap.isDecimatedBondLocalStencil_bondMap (L := (P.chainScales n m).L) h𝔤 Φ
    (P.chainScales n m).odd_L ((P.chainScales n m).two_le_cellNum _)
    (P.levelSize_eq_L_mul_cellNum n m j hj)
    (Scales.cellNum_eq_nn (P.le_chainScales_k m (Nat.succ_le_succ hj))).symm fun y ↦ by
      rw [up_eq_cast_scaleSite (P.chainScales n m).L_eq_two_mul_blockRadius_add_one
        (by rw [chainScales_k]; omega) ((congrArg ((P.chainScales n m).L * ·) (Scales.cellNum_eq_nn
          (P.le_chainScales_k m (Nat.succ_le_succ hj))).symm).trans
            (P.levelSize_eq_L_mul_cellNum n m j hj).symm), scaleSite_cast, Site.cast_cast]

/-- **At `U = 1` the local map has one formula on all the levels** (Core
`prop:relative-average`(viii)). -/
theorem levelBlockMap_one [NeZero L] (m : ℕ) (hj : j ≤ n) :
    P.levelBlockMap Φ n m j hj 1 = P.levelSlotLinear (Φ.oneFormula h𝔤) n m j := by
  have hc : P.levelSize n m (j + 1) = (P.chainScales n m).cellNum (j + 1) :=
    (Scales.cellNum_eq_nn (P.le_chainScales_k m (Nat.succ_le_succ hj))).symm
  refine LinearMap.ext fun A ↦ PiLp.ext fun b ↦ ?_
  obtain ⟨f, rfl⟩ := (P.levelUnitForm1L2 n m j hj).surjective A
  have hf : LieSpace.castForm1L2 h𝔤 (P.levelSize_eq_L_mul_cellNum n m j hj)
      (P.levelUnitForm1L2 n m j hj f) = f := by
    simpa only [LieSpace.castForm1L2_symm] using (P.levelUnitForm1L2 n m j hj).symm_apply_apply f
  rw [levelSlotLinear_apply]
  refine Eq.trans ?_ (congrArg _ (funext fun s ↦ P.levelUnitForm1L2_apply_ofs_up m hj f _ _ _)).symm
  change LieSpace.proj h𝔤 (LocalBlockMap.toFun (L := (P.chainScales n m).L) Φ
    ((1 : Config N (P.levelSize n m j)).cast (P.levelSize_eq_L_mul_cellNum n m j hj))
      (b.1, b.2.cast hc) (LieSpace.valForm1L2 h𝔤 _ (LieSpace.castForm1L2 h𝔤 _ _))) = _
  rw [hf, Config.cast_one, LocalBlockMap.apply_eq_of_forall_inR (L := (P.chainScales n m).L) Φ
    ((P.chainScales n m).two_le_cellNum _) le_rfl (V' := 1) (y' := 0) b.1 fun _ _ _ ↦ rfl,
    scaleSite_zero, boxTransport_eq_offsetForm]
  rfl

/-- **The local maps between two levels at `U = 1` have one-loop bounds**, as constant families. -/
theorem isOneLoopLevelBond_levelBlockMap_one [NeZero L] (hj : j ≤ n) (κ : ℝ) :
    P.IsOneLoopLevelBond n (hj.trans n.le_succ) (Nat.succ_le_succ hj)
      (fun m _ ↦ LinearMap.toContinuousLinearMap (P.levelBlockMap Φ n m j hj 1)) 0 κ
      (slotLinearConst (Φ.oneFormula h𝔤) (3 * (L / 2) + 1)) := by
  have hodd := Nat.odd_iff.1 P.odd_L
  exact (P.isOneLoopLevelBond_levelSlotLinear hj (Φ.dependsOn_oneFormula h𝔤) (by omega) κ).congr
    fun m _ _ ↦ congrArg LinearMap.toContinuousLinearMap (P.levelBlockMap_one Φ m hj).symm

/-- **The local maps between two levels to the first order in the field of the top lattice**
(Supplement `S-prop:current-terms`(d)): at the averages `M^j(U(B))` of the background, with a
constant which depends on the map, `L` and `G` only. -/
theorem exists_eventually_isOneLoopJet_levelBlockMap [ConnectedSpace G.carrier] [NeZero L] :
    ∃ M ≥ (0 : ℝ), ∀ᶠ P in regime G L, ∀ n j (hj : j ≤ n),
      IsOneLoopJet atTop (fun m ↦ P.towerBondChart n m j (hj.trans n.le_succ))
        (fun m ↦ P.towerBondChart n m (j + 1) (Nat.succ_le_succ hj)) 𝔤ᵣ 𝔤ᵣ
        (fun m ↦ P.levelBondRep n m (.id _) j) (fun m ↦ P.levelBondRep n m (.id _) (j + 1))
        (fun m _ B ↦ LinearMap.toContinuousLinearMap (P.levelBlockMap Φ n m j hj
          (P.chainLevelConfig n m (P.chainLandauConfig n m B) j))) 0 0 M := by
  obtain ⟨M, hM0, hM⟩ :=
    exists_eventually_isBoundedFieldMap_fderiv_chainLevelLogField (G := G) (L := L)
  have hc0 : 0 ≤ slotLinearConst (Φ.oneFormula h𝔤) (3 * (L / 2) + 1) := slotLinearConst_nonneg _
  have hs0 : 0 ≤ stencilJetConst 𝔤ᵣ 𝔤ᵣ 𝔤ᵣ (Φ.coeff h𝔤) (2 * L) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ⟨slotLinearConst (Φ.oneFormula h𝔤) (3 * (L / 2) + 1) +
    stencilJetConst 𝔤ᵣ 𝔤ᵣ 𝔤ᵣ (Φ.coeff h𝔤) (2 * L) * M, by positivity, ?_⟩
  filter_upwards [hM, eventually_analyticAt_chainLandauConfig] with P hP han n j hj
  have h1 (m) := (han n m).1
  have hj' := hj.trans n.le_succ
  have hd := P.isOneLoopJet_smul_sub_of_isDecimatedBondLocalStencil hj
    (v := fun x : Site (L * 2) ↦ AxialReference.rep 0 (L / 2) x) (κ := Prod.fst)
    (w := fun b : Fin 4 × Site (L * 2) ↦ AxialReference.rep 0 (L / 2) b.2) (C := Φ.coeff h𝔤)
    (A := fun m ↦ bareMapFamily h𝔤 (P.levelBlockMap Φ n m j hj))
    (LocalBlockMap.abs_rep_le P.odd_L) (fun b ↦ LocalBlockMap.abs_rep_le P.odd_L b.2)
    (fun x μ ν ↦ (Φ.analyticAt_coeff h𝔤 x μ ν).contDiffAt)
    (fun m ↦ P.isDecimatedBondLocalStencil_levelBlockMap Φ m hj) (hP n j hj')
    (fun m ↦ P.chainLevelLogField_zero hj') (.of_forall fun m ↦ ⟨_,
      (P.analyticAt_chainLevelLogField hj' (h1 m) (han n m).2).differentiableAt.hasFDerivAt, rfl⟩)
  have hd' := P.isOneLoopJet_chainLevelConfig_sub (A := fun m ↦ P.levelBlockMap Φ n m j hj) hj' h1
    (.of_forall fun m ↦ P.eventually_chainLevelConfig_eq_expField n m j hj') hd
  refine (((P.isOneLoopLevelBond_levelBlockMap_one Φ hj 0).isOneLoopJet.add hd').congr
    fun m _ B ↦ ?_).mono ?_
  · beta_reduce
    rw [h1, P.chainLevelConfig_one hj', add_sub_cancel]
  · have h1L : (1 : ℝ) ≤ L := by exact_mod_cast P.odd_L.pos
    exact add_le_add_right (mul_le_of_le_one_left (mul_nonneg hs0 hM0)
      (inv_le_one_of_one_le₀ (one_le_pow₀ h1L))) _

/-- **The local maps between two levels are smooth in the field of the top lattice at `0`.** -/
theorem eventually_contDiffAt_levelBlockMap [ConnectedSpace G.carrier] [NeZero L] :
    ∀ᶠ P in regime G L, ∀ n j (hj : j ≤ n), ∀ᶠ m in atTop, ∀ k : WithTop ℕ∞,
      ContDiffAt ℝ k (fun B ↦ LinearMap.toContinuousLinearMap (P.levelBlockMap Φ n m j hj
          (P.chainLevelConfig n m (P.chainLandauConfig n m B) j))) 0 := by
  filter_upwards [eventually_analyticAt_chainLandauConfig] with P han n j hj
  have hj' := hj.trans n.le_succ
  refine .of_forall fun m k ↦ ?_
  have hS := P.analyticAt_chainLevelLogField hj' (han n m).1 (han n m).2
  have hA : ContDiffAt ℝ k (bareMapFamily h𝔤 (P.levelBlockMap Φ n m j hj)) 0 :=
    (P.isDecimatedBondLocalStencil_levelBlockMap Φ m hj).contDiffAt
      fun x μ ν ↦ (Φ.analyticAt_coeff h𝔤 x μ ν).contDiffAt
  rw [← P.chainLevelLogField_zero (n := n) (m := m) hj'] at hA
  refine (hA.comp (0 : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤)
    hS.contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [P.eventually_chainLevelConfig_eq_expField n m j hj'] with B hB
  exact congrArg (fun V ↦ LinearMap.toContinuousLinearMap (P.levelBlockMap Φ n m j hj V)) hB

end ZeroCouplingSetting

end CoreLean.WilsonLoop
