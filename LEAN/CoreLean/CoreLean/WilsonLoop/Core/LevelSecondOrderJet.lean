module

public import CoreLean.WilsonLoop.Core.BoundedFieldJet
public import CoreLean.WilsonLoop.Core.LevelLocalOperatorJets
public import CoreLean.WilsonLoop.Core.LevelSlotBilinearJet
public import CoreLean.WilsonLoop.Core.LevelUnitSecondOrderVertices
public import CoreLean.WilsonLoop.Core.UnitSecondOrderLocalMap

/-!
# The pairing of `h C̃^{(2)}` with a field of the background and the current

The current term of the form of a step contains the operator of the bilinear form
`(B', B) ↦ ⟨w, h C̃^{(2)}(B', B)⟩` at `V = M^j(U(x))` for a field `w(x, y)` of the background `x`
and the current `y` (Core `eq:unit-form`, Supplement `S-prop:current-terms`(d)).  It is a finite
sum of products `Rᵀ w F(V)`: `F(V)` is a local map between the levels `j` and `j + 1`
(`LocalBlockMap.secondOrderSlot`), `w` the multiplication by the field at the central bonds and `R`
the reading at a bond of the box of a block.  So it has a one-loop mixed jet of the degree `0` if
`w` has a bounded mixed jet (`IsBoundedFieldJet`), and the constant is that of `w` times one which
depends on `G` and `L` only.

## Main statements

* `ZeroCouplingSetting.exists_isCellReindex_levelCentralBond`: the reading of a field at the central
  bonds, in the charts of the cells.
* `ZeroCouplingSetting.pairingOperator_levelUnitSecondOrderAt_eq`: the operator as a sum of
  products.
* `ZeroCouplingSetting.exists_eventually_isOneLoopMixedJet_pairingOperator_levelUnitSecondOrderAt`:
  **the mixed jet of the pairing**.

## References

* Supplement `S-prop:current-terms`(d), `S-eq:vertex-symbols`, `S-sec:symbols` ("Symbols").
* Core `def:unit-average`(i), (ii), `eq:unit-form`.
-/

@[expose] public section

open Filter Representation AddAction
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### Products with a vector -/

/-- **The operator `X ↦ ⟨W, X⟩ e`**, bilinear in `W` and `X`: `InnerProductSpace.rankOne ℝ e W`. -/
def innerSMulRight {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e : E) :
    E →L[ℝ] E →L[ℝ] E :=
  (ContinuousLinearMap.smulRightL ℝ E E).flip e ∘L innerSL ℝ

@[simp]
theorem innerSMulRight_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e W X : E) : innerSMulRight e W X = ⟪W, X⟫ • e :=
  rfl

namespace ZeroCouplingSetting

open GaugeGroup LatticePaths MultiscaleAverages RelativeAverage
open scoped TowerAction LevelAction LinearMap.ModuleTopology Topology

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤

/-! ### The central bonds in the charts of the cells -/

/-- The central bonds (Core `def:unit-average`(ii)) on the unit lattice of a level are those of the
tower. -/
theorem unitCentralBond_eq_bondCastEquiv_levelCentralBond (m : ℕ) (hj : j ≤ n)
    (b : Fin 4 × Site (P.levelSize n m (j + 1))) :
    unitCentralBond (P.chainScales n m).L (Site.bondCastEquiv
        (Scales.cellNum_eq_nn (P.le_chainScales_k m (Nat.succ_le_succ hj))).symm b) =
      Site.bondCastEquiv (P.levelSize_eq_L_mul_cellNum n m j hj) (P.levelCentralBond n m j b) := by
  rw [P.unitCentralBond_bondCastEquiv m hj]
  refine Prod.ext rfl ?_
  rw [levelCentralBond, Site.bondCastEquiv_apply, Site.cast_ofs, up_eq_cast_scaleSite
    (P.chainScales n m).L_eq_two_mul_blockRadius_add_one (by rw [chainScales_k]; omega)
    ((congrArg ((P.chainScales n m).L * ·) (Scales.cellNum_eq_nn
      (P.le_chainScales_k m (Nat.succ_le_succ hj))).symm).trans
        (P.levelSize_eq_L_mul_cellNum n m j hj).symm), scaleSite_cast, Site.cast_cast]

/-- **The central bonds in the charts of the cells** (Supplement `S-sec:symbols`, "Cosets"): the
cells and the components are the same on all the tori, and the cells are at a distance of at most
`L + 1`.  The central bond in the direction `μ` is the bond of one reading
(`exists_isCellReindex_levelSlot`). -/
theorem exists_isCellReindex_levelCentralBond (hj : j ≤ n) :
    ∃ (k : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (j + 1)))) → Fin 4 → ℤ)
      (δ : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (j + 1)))) → Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))),
      (∀ b μ, |k b μ| ≤ L + 1) ∧ ∀ m, IsCellReindex (P.levelBondChart n m j hj)
        (P.towerBondChart n m (j + 1) (Nat.succ_le_succ hj)) (fun b ↦ Site.bondCastEquiv
          (P.levelSize_eq_L_mul_cellNum n m j hj) (P.levelCentralBond n m j b)) k δ := by
  choose k δ hk hφ using fun μ : Fin 4 ↦ P.exists_isCellReindex_levelSlot (R := L) hj μ
    (w := Pi.single μ (((L - 1) / 2 : ℕ) : ℤ)) fun i ↦ by
      by_cases h : i = μ
      · subst h
        rw [Pi.single_eq_same, Nat.abs_cast]
        exact_mod_cast (Nat.div_le_self _ 2).trans (Nat.sub_le L 1)
      · rw [Pi.single_eq_of_ne h, abs_zero]
        exact Int.natCast_nonneg _
  refine ⟨fun d ↦ k d.1 d, fun d ↦ δ d.1 d, fun d ↦ hk d.1 d, fun m g d ↦ ?_⟩
  rw [levelBondChart_eq_map_towerBondChart]
  exact congrArg (Site.bondCastEquiv (P.levelSize_eq_L_mul_cellNum n m j hj)) (hφ d.1 m g d)

/-! ### The operator of the pairing -/

/-- The formula of the reading at the bond `(ν, v)` from the first end of a block. -/
def bondSlotFormula (G : GaugeGroup N) [CompactSpace G.carrier] (ν : Fin 4) (v : Fin 4 → ℤ)
    (_ : Fin 4) : (Fin 4 × (Fin 4 → ℤ) → LieSpace G.lieInput_of_compactSpace) →ₗ[ℝ]
      LieSpace G.lieInput_of_compactSpace :=
  LinearMap.proj (ν, v)

/-- **The pairing of `h C̃^{(2)}` with a field `w`** (Core `eq:unit-form`), at a configuration with
local maps: the sum over the bonds of the box of a block and an orthonormal basis `e` of `𝔤` of the
products of the local maps `LocalBlockMap.secondOrderSlot`, the operators `X ↦ ⟨w(b), X⟩ e` at the
central bonds `b` and the transposes of the readings at the bonds of the box. -/
theorem pairingOperator_levelUnitSecondOrderAt_eq [NeZero L] (m : ℕ) (hj : j ≤ n)
    {U : Config N (P.chainScales n m).size} (hU : P.HasLocalLevelMaps m hj U)
    (w : Fin 4 × Site (P.levelFineSize n m j) → LieSpace G.lieInput_of_compactSpace) :
    LinearMap.toContinuousLinearMap ((P.levelUnitSecondOrderAt n m j hj
        (P.towerConfig n m U)).pairingOperator (WithLp.toLp 2 w)) =
      ∑ i : (Fin 4 × Site (L * 2)) ×
          Fin (Module.finrank ℝ (LieSpace G.lieInput_of_compactSpace)),
        ContinuousLinearMap.adjoint (P.levelFineSlotLinear
          (bondSlotFormula G i.1.1 (AxialReference.rep 0 (L / 2) i.1.2)) n m j hj) ∘L
        (pointwiseMul (P.towerBondChart n m (j + 1) (Nat.succ_le_succ hj))
          (fun _ ↦ innerSMulRight (stdOrthonormalBasis ℝ _ i.2))
            (fun b ↦ w (Site.bondCastEquiv (P.levelSize_eq_L_mul_cellNum n m j hj)
              (P.levelCentralBond n m j b))) ∘L
          P.levelFineBlockMap (LocalBlockMap.secondOrderSlot N one_pos le_rfl P.odd_L i.1.1
            (LocalBlockMap.inR_rep P.odd_L i.1.2) (LieSpace.val (stdOrthonormalBasis ℝ _ i.2)))
              n m j hj (P.chainLevelConfig n m U j)) := by
  have hc : P.levelSize n m (j + 1) = (P.chainScales n m).cellNum (j + 1) :=
    (Scales.cellNum_eq_nn (P.le_chainScales_k m (Nat.succ_le_succ hj))).symm
  refine ContinuousLinearMap.ext fun g ↦ ext_inner_right ℝ fun f ↦ ?_
  rw [LinearMap.coe_toContinuousLinearMap', LinearMap.inner_pairingOperator_left, real_inner_comm,
    levelUnitSecondOrderAt, levelUnitDataAt_towerConfig]
  refine (inner_unitSecondOrderL2 (L := (P.chainScales n m).L) h𝔤 P.isLogRadius.pos
    P.isLogRadius.lt_one.le (P.chainScales n m).odd_L ((P.chainScales n m).two_le_cellNum _)
      _ f g (WithLp.toLp 2 w)).trans ?_
  rw [_root_.sum_apply, sum_inner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply]
  refine ((Site.bondCastEquiv hc).sum_comp _).symm.trans (Finset.sum_congr rfl fun b _ ↦ ?_)
  rw [ContinuousLinearMap.comp_apply, pointwiseMul_apply_apply, innerSMulRight_apply,
    real_inner_smul_left, mul_comm, levelFineBlockMap_apply,
    ← P.unitCentralBond_eq_bondCastEquiv_levelCentralBond m hj]
  refine congrArg₂ (· * ·) ((real_inner_comm _ _).trans (congrArg (⟪w _, ·⟫) ?_))
    (congrArg (⟪stdOrthonormalBasis ℝ _ i.2, ·⟫)
      (P.levelUnitForm1L2_apply_ofs_up m hj f _ _ _).symm)
  exact congrArg (fun T ↦ LieSpace.proj h𝔤 (T (LieSpace.valForm1L2 h𝔤 _ g)))
    (LocalBlockMap.secondOrderSlot_eq_of_avgLoopsLtAt P.isLogRadius.pos P.isLogRadius.lt_one.le
      one_pos le_rfl (P.chainScales n m).odd_L _ (LocalBlockMap.inR_rep P.odd_L i.1.2) _
        (hU.avgLoopsLtAt _) (hU.avgLoopsLtAt_radius_one _))

/-! ### The mixed jet -/

/-- **A product `Rᵀ w F(V)`** (Supplement `S-prop:current-terms`(d)): a local map `F` between the
levels `j` and `j + 1` at `V = M^j(U(x))`, the multiplication by a field `w(x, y)` at the central
bonds through a bilinear map `β` of `𝔤`, and the transpose of the reading `R` at a bond of the box.
If `w` has a mixed jet bounded by `M₀`, the product has a one-loop mixed jet of the degree `0`,
bounded by `C M₀`, where `C` depends on `F`, `β`, `G` and `L` only. -/
theorem exists_eventually_isOneLoopMixedJet_adjoint_pointwiseMul_levelFineBlockMap
    [ConnectedSpace G.carrier] [NeZero L] (Φ : LocalBlockMap N L) (ν : Fin 4) {v : Fin 4 → ℤ}
    (hv : InR (L / 2) v) (β : LieSpace h𝔤 →L[ℝ] LieSpace h𝔤 →L[ℝ] LieSpace h𝔤) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ P in regime G L, ∀ n j (hj : j ≤ n)
      {w : ∀ m, (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) ×
        (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) →
          Fin 4 × Site (P.levelFineSize n m j) → LieSpace h𝔤} {M₀ : ℝ},
      IsBoundedFieldJet atTop (fun m ↦ P.levelBondChart n m j hj) 𝔤ᵣ 𝔤ᵣ w M₀ →
      IsOneLoopMixedJet atTop (fun m ↦ P.levelBondChart n m j hj)
        (fun m ↦ P.levelBondChart n m j hj) 𝔤ᵣ 𝔤ᵣ (fun m ↦ P.levelFineBondRep n m j)
        (fun m ↦ P.levelFineBondRep n m j)
        (fun m _ p ↦ ContinuousLinearMap.adjoint
            (P.levelFineSlotLinear (bondSlotFormula G ν v) n m j hj) ∘L
          (pointwiseMul (P.towerBondChart n m (j + 1) (Nat.succ_le_succ hj)) (fun _ ↦ β)
            (fun b ↦ w m p (Site.bondCastEquiv (P.levelSize_eq_L_mul_cellNum n m j hj)
              (P.levelCentralBond n m j b))) ∘L
            P.levelFineBlockMap Φ n m j hj
              (P.chainLevelConfig n m (P.chainLandauConfig n m p.1) j))) 0 0 (C * M₀) := by
  obtain ⟨M, hM0, hM⟩ := exists_eventually_isOneLoopJet_levelFineBlockMap (G := G) Φ
  have hg0 := slotLinearConst_nonneg (g := bondSlotFormula G ν v) (3 * (L / 2) + 1)
  refine ⟨6 * (6 * slotLinearConst (bondSlotFormula G ν v) (3 * (L / 2) + 1) * 1) *
    (6 * (2 * ‖(𝔤ᵣ).valueL₂ 𝔤ᵣ 𝔤ᵣ (complexDerivMap 𝔤ᵣ 𝔤ᵣ 𝔤ᵣ β)‖ * (1 + 2 * (L + 1))) * M),
    by positivity, ?_⟩
  filter_upwards [hM] with P hP n j hj w M₀ hw
  obtain ⟨k, δ, hk, hφ⟩ := P.exists_isCellReindex_levelCentralBond hj
  have hw' := hw.funLeft hφ (r := L + 1) (by positivity) fun d μ ↦ by exact_mod_cast hk d μ
  have hR := (P.isOneLoopVertexFamily_levelFineSlotLinear hj (g := bondSlotFormula G ν v)
    (fun μ F F' h ↦ h _ (setOf_inR_subset_offsetBox (L / 2) hv)) 0).isOneLoopJet
  have hF := (hP n j hj).1.isOneLoopMixedJet_fst ((hP n j hj).2.mono fun m hm _ ↦ hm 2)
  exact ((hR.isOneLoopMixedJet_fst (.of_forall fun m _ ↦ contDiffAt_const)).adjoint.comp
    ((hw'.isOneLoopMixedJet_pointwiseMul (e₀ := 𝔤ᵣ) (e₀' := 𝔤ᵣ) (β := fun _ ↦ β) (norm_nonneg _)
      fun _ ↦ le_rfl).comp hF le_rfl le_rfl (add_zero 0)) le_rfl le_rfl (add_zero 0)).mono
        (le_of_eq (by ring))

/-- **The pairing of `h C̃^{(2)}` with a field of the background and the current** (Supplement
`S-prop:current-terms`(d), `S-eq:vertex-symbols`; Core `eq:unit-form`): if the field `w(x, y)` on
the bonds of the unit lattice of the level has a mixed jet bounded by `M₀`, the operator of
`(B', B) ↦ ⟨w(x, y), h C̃^{(2)}(B', B)⟩` at `V = M^j(U(x))` has a one-loop mixed jet of the degree
`0` and the cost `0` of an insertion, bounded by `C M₀`, where `C` depends on `G` and `L` only. -/
theorem exists_eventually_isOneLoopMixedJet_pairingOperator_levelUnitSecondOrderAt
    [ConnectedSpace G.carrier] :
    ∃ C ≥ (0 : ℝ), ∀ᶠ P in regime G L, ∀ n j (hj : j ≤ n)
      {w : ∀ m, (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) ×
        (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) →
          Fin 4 × Site (P.levelFineSize n m j) → LieSpace h𝔤} {M₀ : ℝ},
      IsBoundedFieldJet atTop (fun m ↦ P.levelBondChart n m j hj) 𝔤ᵣ 𝔤ᵣ w M₀ →
      IsOneLoopMixedJet atTop (fun m ↦ P.levelBondChart n m j hj)
        (fun m ↦ P.levelBondChart n m j hj) 𝔤ᵣ 𝔤ᵣ (fun m ↦ P.levelFineBondRep n m j)
        (fun m ↦ P.levelFineBondRep n m j)
        (fun m _ p ↦ LinearMap.toContinuousLinearMap ((P.levelUnitSecondOrderAt n m j hj
          (P.towerConfig n m (P.chainLandauConfig n m p.1))).pairingOperator
            (WithLp.toLp 2 (w m p)))) 0 0 (C * M₀) := by
  by_cases hL : Odd L
  swap
  · exact ⟨0, le_rfl, .of_forall fun P ↦ (hL P.odd_L).elim⟩
  have : NeZero L := ⟨hL.pos.ne'⟩
  choose C hC0 hC using fun i : (Fin 4 × Site (L * 2)) × Fin (Module.finrank ℝ (LieSpace h𝔤)) ↦
    exists_eventually_isOneLoopMixedJet_adjoint_pointwiseMul_levelFineBlockMap (G := G)
      (LocalBlockMap.secondOrderSlot N one_pos le_rfl hL i.1.1 (LocalBlockMap.inR_rep hL i.1.2)
        (LieSpace.val (stdOrthonormalBasis ℝ (LieSpace h𝔤) i.2))) i.1.1
      (LocalBlockMap.inR_rep hL i.1.2) (innerSMulRight (stdOrthonormalBasis ℝ (LieSpace h𝔤) i.2))
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ ↦ hC0 i, ?_⟩
  filter_upwards [eventually_all.2 hC, eventually_hasLocalLevelMaps_chainLandauConfig]
    with P hP hU n j hj w M₀ hw
  rcases isEmpty_or_nonempty (Fin (Module.finrank ℝ (LieSpace h𝔤))) with hI | hI
  · have hid := IsOneLoopVertexFamily.id (l := atTop) (c := fun m ↦ P.levelBondChart n m j hj)
      (e₀ := 𝔤ᵣ) (E := LieSpace h𝔤) (ρ := fun m ↦ P.levelFineBondRep n m j)
      (fun m ↦ isComplexification_bondTranslationRep (P.levelFineSiteHom n m j) h𝔤) 0
    have h0 := (hid.isOneLoopJet.isOneLoopMixedJet_fst
      (.of_forall fun m _ ↦ contDiffAt_const)).const_smul 0
    refine (h0.congr_of_eventuallyEq ?_).mono (by simp)
    filter_upwards [hU n j hj] with m hm _
    filter_upwards [hm.prod_inl_nhds 0] with p hp
    exact (P.pairingOperator_levelUnitSecondOrderAt_eq m hj hp (w m p)).trans
      ((Finset.sum_of_isEmpty _).trans (zero_smul ℝ _).symm)
  · have hS := IsOneLoopMixedJet.sum Finset.univ_nonempty fun i _ ↦ hP i n j hj hw
    refine (hS.congr_of_eventuallyEq ?_).mono (Finset.sum_mul ..).ge
    filter_upwards [hU n j hj] with m hm _
    filter_upwards [hm.prod_inl_nhds 0] with p hp
    exact P.pairingOperator_levelUnitSecondOrderAt_eq m hj hp (w m p)

end ZeroCouplingSetting

end CoreLean.WilsonLoop
