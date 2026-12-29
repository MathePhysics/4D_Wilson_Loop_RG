module

public import CoreLean.WilsonLoop.Core.LevelCurrentTermBounds
public import CoreLean.WilsonLoop.Core.LevelGaugeFormSymbol
public import CoreLean.WilsonLoop.Core.LevelSlotLinear
public import CoreLean.WilsonLoop.Core.UnitBondProjOne

/-!
# Bounds of the gauge-fixing term and of the map `C` at `U = 1`

The gauge-fixing map of the unit lattice of a level and the average `L Q̃` are at the trivial
configuration given by one formula each, which does not depend on the level or on the torus (Core
`prop:relative-average`(viii)).  So the gauge-fixing term `M_gauge(1) = Aᵀ A` of the form of a step
and the map `C(1) = 1 - h L Q̃(1)` of its variables have symbols which are bounded with their
derivatives by constants which depend on `G` and `L` only.

## Main definitions and statements

* `lieSlotFormula`: a formula for the matrix-valued forms on the `𝔤`-valued ones.
* `ZeroCouplingSetting.inner_levelReFormOperatorAt_unitFormGauge_one`, `inner_bondProj_one`: the
  two operators through local maps between the levels `j` and `j + 1`.
* `ZeroCouplingSetting.isOneLoopFineBond_unitFormGauge_one`,
  `isOneLoopFineBond_bondProj_one`: the bounds.

## References

* Core `def:unit-average`(ii), (iii), `def:unit-form`(i), `eq:unit-gauge-fixing`,
  `prop:relative-average`(viii).  Supplement `S-sec:symbols` ("Symbols"),
  `S-prop:current-terms`(d).
-/

@[expose] public section

open Filter Representation AddAction
open scoped RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup RelativeAverage

/-! ### Formulas on the `𝔤`-valued forms -/

section Formula

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {ι : Type*}

/-- **A formula for the values of a matrix-valued form on the `𝔤`-valued forms**, projected
to `𝔤`. -/
def lieSlotFormula (F : (ι → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ) :
    (ι → LieSpace hG) →ₗ[ℝ] LieSpace hG :=
  LieSpace.proj hG ∘ₗ F.restrictScalars ℝ ∘ₗ LinearMap.compLeft LieSpace.val ι

theorem lieSlotFormula_apply (F : (ι → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (X : ι → LieSpace hG) :
    lieSlotFormula hG F X = LieSpace.proj hG (F fun i ↦ LieSpace.val (X i)) :=
  rfl

theorem _root_.DependsOn.lieSlotFormula
    {F : (ι → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ} {s : Set ι}
    (hF : DependsOn F s) : DependsOn (CoreLean.WilsonLoop.lieSlotFormula hG F) s := fun _ _ h ↦
  congrArg (LieSpace.proj hG) (hF fun i hi ↦ congrArg LieSpace.val (h i hi))

variable {r : ℝ} {L : ℕ} [NeZero L]

/-- The formula of `L Q̃(1)` does not depend on the radius of the logarithms. -/
theorem unitQOneFormula_eq (hr : 0 < r) (hL : Odd L) (μ : Fin 4) :
    unitQOneFormula N r L μ = unitQOneFormula N 1 L μ := by
  refine LinearMap.ext fun F ↦ ?_
  simp only [unitQOneFormula, LinearMap.smul_apply, LinearMap.comp_apply]
  exact (smul_unitQ_one_apply hr hL _ μ 0).trans (smul_unitQ_one_apply one_pos hL _ μ 0).symm

/-- **The map `C(1)` in the pairings** (Core `def:unit-average`(iii)): the identity minus `L³` times
the average `L Q̃(1)` put at the central bonds. -/
theorem inner_compressForm1L2_unitProj_one {m : ℕ} [NeZero m] [NeZero (L * m)] (hr : 0 < r)
    (hL : Odd L) (hm : 2 ≤ m) (f X : LieSpace.L2 hG (Fin 4 × Site (L * m))) :
    ⟪LieSpace.compressForm1L2 hG ((unitProj r L 1 Finset.univ).toLinearMap.restrictScalars ℝ) f,
        X⟫ = ⟪f, X⟫ - (L : ℝ) ^ 3 * ∑ c : Fin 4 × Site m,
      ⟪lieSlotFormula hG (unitQOneFormula N 1 L c.1) fun b ↦ f.ofLp (b.1,
          scaleSite L c.2 + fun σ ↦ (b.2 σ : ZMod (L * m))), X.ofLp (unitCentralBond L c)⟫ := by
  have h : LieSpace.compressForm1L2 hG
      ((unitProj r L 1 Finset.univ).toLinearMap.restrictScalars ℝ) f = f -
        LieSpace.projForm1L2 hG (L * m) (unitH r L 1 Finset.univ
          ((L : ℂ) • unitQ r L 1 (LieSpace.valForm1L2 hG _ f))) :=
    (map_sub (LieSpace.projForm1L2 hG (L * m)) _ _).trans
      (congrArg (· - _) (LieSpace.projForm1L2_valForm1L2 f))
  rw [h, inner_sub_left, inner_projForm1L2_unitH_one hG hr hL hm]
  refine congrArg (fun a : ℝ ↦ ⟪f, X⟫ - (L : ℝ) ^ 3 * a) (Finset.sum_congr rfl fun c _ ↦ ?_)
  rw [Pi.smul_apply, Pi.smul_apply, smul_unitQ_one_apply_eq_formula hL hm,
    unitQOneFormula_eq hr hL]
  rfl

end Formula

namespace ZeroCouplingSetting

open LatticePaths MultiscaleAverages
open scoped TowerAction LevelAction LinearMap.ModuleTopology

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤

/-! ### Local maps from the unit lattice of a level -/

/-- **The local map with the formula `g` on the forms of the unit lattice of the level `j`.** -/
def levelFineSlotLinear (g : Fin 4 → (Fin 4 × (Fin 4 → ℤ) → LieSpace G.lieInput_of_compactSpace)
      →ₗ[ℝ] LieSpace G.lieInput_of_compactSpace) (n m j : ℕ) (hj : j ≤ n) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j)) →L[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m (j + 1))) :=
  LinearMap.toContinuousLinearMap (P.levelSlotLinear g n m j) ∘L
    LinearMap.toContinuousLinearMap (P.levelUnitForm1L2 n m j hj).toLinearMap

/-- The bounds of a local map from the unit lattice of a level, as a constant family. -/
theorem isOneLoopVertexFamily_levelFineSlotLinear (hj : j ≤ n)
    {g : Fin 4 → (Fin 4 × (Fin 4 → ℤ) → LieSpace G.lieInput_of_compactSpace) →ₗ[ℝ]
      LieSpace G.lieInput_of_compactSpace}
    (hg : ∀ μ, DependsOn (g μ) (offsetBox (Fin 4) (3 * (L / 2) + 1))) (κ : ℝ) :
    IsOneLoopVertexFamily atTop (fun m ↦ P.levelBondChart n m j hj)
      (fun m ↦ P.towerBondChart n m (j + 1) (Nat.succ_le_succ hj)) 𝔤ᵣ 𝔤ᵣ
      (fun m ↦ P.levelFineBondRep n m j) (fun m ↦ P.levelBondRep n m (.id _) (j + 1))
      (fun m _ (_ : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
          LieSpace G.lieInput_of_compactSpace) ↦ P.levelFineSlotLinear g n m j hj) 0 κ
      (6 * slotLinearConst g (3 * (L / 2) + 1) * 1) := by
  have hodd := Nat.odd_iff.1 P.odd_L
  exact (P.isOneLoopLevelBond_levelSlotLinear hj hg (by omega) κ).comp
    (P.isOneLoopVertexFamily_levelUnitForm1L2 hj κ) le_rfl le_rfl (add_zero 0)

/-! ### The gauge-fixing term -/

section Gauge

/-- **The formula of the gauge-fixing map at a point of a block** (Core `def:unit-form`(i)), read
at the bonds in the first direction. -/
def transportSlotFormula (x : blockPts L) (μ : Fin 4) :
    (Fin 4 × (Fin 4 → ℤ) → LieSpace G.lieInput_of_compactSpace) →ₗ[ℝ]
      LieSpace G.lieInput_of_compactSpace :=
  if μ = 0 then lieSlotFormula G.lieInput_of_compactSpace (unitTransportOneFormula N L x) else 0

omit [NeZero N] in
theorem dependsOn_transportSlotFormula (x : blockPts L) (μ : Fin 4) :
    DependsOn (transportSlotFormula (G := G) x μ) (offsetBox (Fin 4) (3 * (L / 2) + 1)) := by
  rw [transportSlotFormula]
  split_ifs
  · exact ((dependsOn_unitTransportOneFormula x).lieSlotFormula h𝔤).mono
      (setOf_inR_subset_offsetBox (L / 2))
  · exact fun _ _ _ ↦ rfl

/-- **The gauge-fixing term in the pairings** (Core `eq:unit-gauge-fixing` at `U = 1`): the sum
over the points of a block of the products of the local maps with the formulas of the
transports. -/
theorem inner_levelReFormOperatorAt_unitFormGauge_one (m : ℕ) (hj : j ≤ n)
    (f g : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j))) :
    ⟪P.levelReFormOperatorAt unitFormGauge n m j hj 1 f, g⟫ = ∑ x : ↥(blockPtsNonCentre L),
      ⟪P.levelFineSlotLinear (transportSlotFormula (x : blockPts L)) n m j hj f,
        P.levelFineSlotLinear (transportSlotFormula (x : blockPts L)) n m j hj g⟫ := by
  have h (f : LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelFineSize n m j))) (x : ↥(blockPtsNonCentre L))
      (y : Site (P.levelSize n m (j + 1))) (μ : Fin 4) :
      (P.levelFineSlotLinear (transportSlotFormula (x : blockPts L)) n m j hj f).ofLp (μ, y) =
        if μ = 0 then (P.levelGaugeFixingMapOne n m j hj f).ofLp (x, y) else 0 := by
    refine (P.levelSlotLinear_apply n m j _ _).trans ?_
    rw [transportSlotFormula]
    split_ifs
    · refine (congrArg _ (funext fun s ↦ P.levelUnitForm1L2_apply_ofs_up m hj f _ _ _)).trans ?_
      rw [lieSlotFormula_apply, ofLp_levelGaugeFixingMapOne_apply]
      exact congrArg _ (unitTransportLin_one_apply_eq_formula (P.chainScales n m).odd_L
        ((P.chainScales n m).two_le_cellNum _) (LieSpace.valForm1L2 h𝔤 _ f) _ (x : blockPts L)).symm
    · rfl
  rw [levelReFormOperatorAt_unitFormGauge_one, LinearMap.comp_apply, LinearMap.adjoint_inner_left,
    PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine ((Finset.sum_eq_single 0 (fun μ _ hμ ↦ ?_) (by simp)).trans ?_).symm
  · simp only [h, hμ, ite_false, inner_zero_left, Finset.sum_const_zero]
  · simp only [h, ite_true]

/-- **The gauge-fixing term as a sum of Gram operators** of local maps. -/
theorem toContinuousLinearMap_unitFormGauge_one (m : ℕ) (hj : j ≤ n) :
    LinearMap.toContinuousLinearMap (P.levelReFormOperatorAt unitFormGauge n m j hj 1) =
      ∑ x : ↥(blockPtsNonCentre L), ContinuousLinearMap.adjoint
        (P.levelFineSlotLinear (transportSlotFormula (x : blockPts L)) n m j hj) ∘L
          P.levelFineSlotLinear (transportSlotFormula (x : blockPts L)) n m j hj := by
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_right ℝ fun g ↦ ?_
  refine (P.inner_levelReFormOperatorAt_unitFormGauge_one m hj f g).trans ?_
  rw [sum_apply, sum_inner]
  exact Finset.sum_congr rfl fun x _ ↦ (ContinuousLinearMap.adjoint_inner_left _ _ _).symm

variable (G L) in
/-- The constant of the bounds of the gauge-fixing term. -/
def gaugeTermConst : ℝ :=
  ∑ x : ↥(blockPtsNonCentre L),
    6 * (6 * slotLinearConst (transportSlotFormula (G := G) (x : blockPts L))
      (3 * (L / 2) + 1) * 1) * (6 * slotLinearConst (transportSlotFormula (G := G)
        (x : blockPts L)) (3 * (L / 2) + 1) * 1)

theorem nonempty_blockPtsNonCentre (h49 : 49 ≤ L) :
    (Finset.univ : Finset ↥(blockPtsNonCentre L)).Nonempty := by
  refine Finset.univ_nonempty_iff.2 ⟨⟨fun _ ↦ ⟨0, by omega⟩, ?_⟩⟩
  rw [mem_blockPtsNonCentre]
  intro h
  have := congrFun h 0
  simp only [BlockPaths.offP, Pi.zero_apply] at this
  omega

/-- **The gauge-fixing term of the form of a step at `U = 1` has one-loop bounds** (Core
`eq:unit-gauge-fixing`; Supplement `S-prop:current-terms`(d)), as a constant family. -/
theorem isOneLoopFineBond_unitFormGauge_one (hj : j ≤ n) (κ : ℝ) :
    P.IsOneLoopFineBond n j hj (fun m _ ↦ LinearMap.toContinuousLinearMap
      (P.levelReFormOperatorAt unitFormGauge n m j hj 1)) 0 κ (gaugeTermConst G L) := by
  have hne := nonempty_blockPtsNonCentre P.fortyNine_le_L
  have hA (x : ↥(blockPtsNonCentre L)) := P.isOneLoopVertexFamily_levelFineSlotLinear hj
    (dependsOn_transportSlotFormula (G := G) (x : blockPts L)) κ
  have hB (x : ↥(blockPtsNonCentre L)) := (hA x).adjoint.comp (hA x) le_rfl le_rfl (add_zero 0)
  have hS := IsOneLoopVertexFamily.sum Finset.univ hne fun x _ ↦ hB x
  exact (hS.congr fun m _ _ ↦ (P.toContinuousLinearMap_unitFormGauge_one m hj).symm).mono
    (le_of_eq (by rw [gaugeTermConst]))

end Gauge

/-! ### The map `C` of the star bonds -/

section Projection

/-- The formula of the reading at the central bonds. -/
def centralSlotFormula (G : GaugeGroup N) [CompactSpace G.carrier] (L : ℕ) (μ : Fin 4) :
    (Fin 4 × (Fin 4 → ℤ) → LieSpace G.lieInput_of_compactSpace) →ₗ[ℝ]
      LieSpace G.lieInput_of_compactSpace :=
  LinearMap.proj (μ, Pi.single μ ((L / 2 : ℕ) : ℤ))

variable [NeZero L]

/-- **The map `C(1)` in the pairings** on the unit lattice of a level (Core
`def:unit-average`(iii)). -/
theorem inner_bondProj_one (m : ℕ) (hj : j ≤ n)
    (f g : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j))) :
    ⟪(P.levelUnitData n m j hj 1).bondProj G.lieInput_of_compactSpace f, g⟫ = ⟪f, g⟫ -
      (L : ℝ) ^ 3 * ⟪P.levelFineSlotLinear (fun μ ↦ lieSlotFormula G.lieInput_of_compactSpace
          (unitQOneFormula N 1 L μ)) n m j hj f,
        P.levelFineSlotLinear (centralSlotFormula G L) n m j hj g⟫ := by
  have hc : P.levelSize n m (j + 1) = (P.chainScales n m).cellNum (j + 1) :=
    (Scales.cellNum_eq_nn (P.le_chainScales_k m (Nat.succ_le_succ hj))).symm
  have hh : (P.chainScales n m).blockRadius = L / 2 := by
    have := P.odd_L
    rw [Scales.blockRadius, chainScales_L]
    grind
  have hh' : ((P.chainScales n m).blockRadius : ℤ) = ((L / 2 : ℕ) : ℤ) := congrArg _ hh
  have hC : (P.levelUnitData n m j hj 1).bondProj G.lieInput_of_compactSpace f =
      LieSpace.compressForm1L2 h𝔤 ((unitProj P.r (P.chainScales n m).L 1
        Finset.univ).toLinearMap.restrictScalars ℝ) f := by
    have hs : (P.levelUnitData n m j hj 1).sets.coarse = Finset.univ := P.coarse_levelSets n m j hj
    rw [UnitFormData.bondProj, UnitFormData.proj, P.config_levelUnitData_one n m j hj, hs]
    rfl
  rw [hC, inner_compressForm1L2_unitProj_one h𝔤 P.isLogRadius.pos (P.chainScales n m).odd_L
    ((P.chainScales n m).two_le_cellNum _),
    PiLp.inner_apply (x := P.levelFineSlotLinear _ n m j hj _)]
  refine congrArg (fun a : ℝ ↦ ⟪f, g⟫ - (L : ℝ) ^ 3 * a)
    (((Site.bondCastEquiv hc).sum_comp _).symm.trans (Finset.sum_congr rfl fun b _ ↦ ?_))
  rw [P.unitCentralBond_bondCastEquiv m hj]
  refine congrArg₂ (⟪·, ·⟫) (congrArg _ (funext fun s ↦
    (P.levelUnitForm1L2_apply_ofs_up m hj f _ _ _).symm)) ?_
  rw [hh']
  exact (P.levelUnitForm1L2_apply_ofs_up m hj g _ _ _).symm

variable (G L) in
/-- The constant of the bounds of the map `C(1)`. -/
def bondProjConst : ℝ :=
  1 + L ^ 3 * (6 * (6 * slotLinearConst (centralSlotFormula G L) (3 * (L / 2) + 1) * 1) *
    (6 * slotLinearConst (fun μ ↦ lieSlotFormula G.lieInput_of_compactSpace
      (unitQOneFormula N 1 L μ)) (3 * (L / 2) + 1) * 1))

/-- **The map `C(1)` of the variables of a step has one-loop bounds** (Core
`def:unit-average`(iii); Supplement `S-prop:current-terms`(d)), as a constant family. -/
theorem isOneLoopFineBond_bondProj_one (hj : j ≤ n) (κ : ℝ) :
    P.IsOneLoopFineBond n j hj (fun m _ ↦ LinearMap.toContinuousLinearMap
      ((P.levelUnitData n m j hj 1).bondProj G.lieInput_of_compactSpace)) 0 κ
      (bondProjConst G L) := by
  have hS (g : Fin 4 → (Fin 4 × (Fin 4 → ℤ) → LieSpace h𝔤) →ₗ[ℝ] LieSpace h𝔤)
      (hg : ∀ μ, DependsOn (g μ) {b | InR (L / 2) b.2}) :=
    P.isOneLoopVertexFamily_levelFineSlotLinear hj
      (fun μ ↦ (hg μ).mono (setOf_inR_subset_offsetBox (L / 2))) κ
  have hQ := hS _ fun μ ↦ (dependsOn_unitQOneFormula (N := N) (r := 1) (L := L) μ).lieSlotFormula h𝔤
  have hR := hS (centralSlotFormula G L) fun μ F F' h ↦ h _ (inR_single _ _)
  have h1 := IsOneLoopVertexFamily.id (l := atTop) (c := fun m ↦ P.levelBondChart n m j hj)
    (e₀ := 𝔤ᵣ) (E := LieSpace h𝔤) (ρ := fun m ↦ P.levelFineBondRep n m j)
    (fun m ↦ isComplexification_bondTranslationRep (P.levelFineSiteHom n m j) h𝔤) κ
  refine ((h1.sub ((hR.adjoint.comp hQ le_rfl le_rfl (add_zero 0)).const_smul
    ((L : ℝ) ^ 3))).congr fun m _ _ ↦ ?_).mono (le_of_eq ?_)
  · refine ContinuousLinearMap.ext fun f ↦ ext_inner_right ℝ fun g ↦ ?_
    refine Eq.trans ?_ (P.inner_bondProj_one m hj f g).symm
    rw [sub_apply, inner_sub_left, smul_apply, real_inner_smul_left,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
    rfl
  · rw [bondProjConst, abs_of_nonneg (by positivity)]

end Projection

end ZeroCouplingSetting

end CoreLean.WilsonLoop
