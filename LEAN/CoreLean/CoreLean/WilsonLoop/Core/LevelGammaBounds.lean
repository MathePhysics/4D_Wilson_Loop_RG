module

public import CoreLean.WilsonLoop.Core.LevelBlockTermBounds
public import CoreLean.WilsonLoop.Core.LevelRegularGammaOne
public import CoreLean.WilsonLoop.Core.LevelUnitLocalBounds
public import CoreLean.WilsonLoop.Core.VertexFamilyGerm

/-!
# The form of a step at `U = 1` in the current of a coarse field has one-loop bounds

`B ↦ Γ̃^{(j)}(1, c(B))`, with `c(B) = L^{2(n+1)} Q̄_{n+1}ᵀ B` the current of a field `B` of the top
lattice, has symbols of the degree `0` at every order and the cost `1` of an insertion, with a
constant uniform in the levels and the tori (Supplement `S-prop:current-terms`(d)).  The three
terms of Core `eq:unit-form` have these bounds, and so has the map `C` of the star bonds, which is
the map `C` on all the bonds after the extension by zero.

## Main definitions

* `ZeroCouplingSetting.IsOneLoopStarBond`: one-loop families of operators on the star bonds of a
  level.

## Main statements

* `ZeroCouplingSetting.IsLevelStepFactors.isOneLoopFineBond_levelUnitFormOne`: the sum of the
  three terms.
* `ZeroCouplingSetting.isOneLoopVertexFamily_levelStarProjAt_one`: the map `C(1)` of the star bonds.
* `ZeroCouplingSetting.IsLevelStepFactors.isOneLoopStarBond_levelRegularGamma`: the operator of the
  step.

## References

* Core `def:unit-form`, `eq:unit-form`, `def:unit-walks`(iii).  Supplement
  `S-prop:current-terms`(b), (d), `S-eq:step-form`, `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter Representation AddAction Topology

noncomputable section

/-- **The extension by zero from a subset has norm at most `1`** on the Hilbert spaces of the cells,
that is `ℓ²` of the subset is a subspace. -/
theorem RealForm.norm_cellL_extendByZero_le {D E V : Type*} [Fintype D] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [AddCommGroup V] [Module ℂ V]
    (e : RealForm E V) (q : D → Prop) [Fintype (Subtype q)] :
    ‖e.cellL e (Function.ExtendByZero.linearMap ℂ V (Subtype.val : Subtype q → D))‖ ≤ 1 := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [one_mul, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine le_of_eq ?_
  have h (d : D) : ‖(e.cellL e (Function.ExtendByZero.linearMap ℂ V Subtype.val) f) d‖ ^ 2 =
      if hd : q d then ‖f ⟨d, hd⟩‖ ^ 2 else 0 := by
    rw [cellL_apply, cellEquiv_apply]
    split_ifs with hd
    · rw [show Function.ExtendByZero.linearMap ℂ V Subtype.val ((e.cellEquiv _).symm f) d =
        (e.cellEquiv _).symm f ⟨d, hd⟩ from Function.extend_val_apply hd,
        cellEquiv_symm_apply, LinearEquiv.apply_symm_apply]
    · rw [show Function.ExtendByZero.linearMap ℂ V Subtype.val ((e.cellEquiv _).symm f) d = 0 from
        Function.extend_val_apply' hd, map_zero, norm_zero, zero_pow two_ne_zero]
  rw [Finset.sum_congr rfl fun d _ ↦ h d, Finset.sum_dite, Finset.sum_const_zero, add_zero]
  exact Finset.sum_bij (fun x _ ↦ ⟨x.1, (Finset.mem_filter.1 x.2).2⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun x _ y _ hxy ↦ Subtype.ext (Subtype.mk.inj hxy))
    (fun x _ ↦ ⟨⟨x.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, x.2⟩⟩, Finset.mem_attach _ _, rfl⟩)
    fun _ _ ↦ rfl

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction LevelAction LinearMap.ModuleTopology

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  [NeZero L] (P : ZeroCouplingSetting G L) {n j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᶜ" => G.lieCSubmodule h𝔤
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤
local notation "cellForm " D => RealForm.piLp (fun _ : D ↦ LieSpace.realForm h𝔤) 2

/-! ### The three terms -/

/-- The constant of the bounds of the operator of the three terms. -/
def _root_.CoreLean.WilsonLoop.unitFormOneConst (G : GaugeGroup N) [CompactSpace G.carrier]
    (L : ℕ) (M : ℝ) : ℝ :=
  6 * 1 * (6 * stepCovarianceInvConst G L M * 1) + 1 +
    2 * (6 * 1 *
      (6 * slotPairingConst (unitLogSecond G.lieInput_of_compactSpace ((L - 1) / 2)) * 1)) +
    gaugeTermConst G L

omit [NeZero L] in
/-- **The operator of the three terms has one-loop bounds** (Supplement
`S-prop:current-terms`(d)). -/
theorem IsLevelStepFactors.isOneLoopFineBond_levelUnitFormOne {P : ZeroCouplingSetting G L} {M : ℝ}
    (h : P.IsLevelStepFactors n j M) (hj : j ≤ n) :
    P.IsOneLoopFineBond n j hj (fun m B ↦ LinearMap.toContinuousLinearMap
      (P.levelUnitFormOne n m j hj (WithLp.toLp 2 (P.currentAverageField n m B)))) 0 1
      (unitFormOneConst G L M) := by
  have hc := ((P.isOneLoopFineBond_levelCurrentTermOne hj).const_smul 2).mono_degree zero_le_one
  refine (((h.isOneLoopFineBond_levelBlockTermOne hj).sub hc).add
    (P.isOneLoopFineBond_unitFormGauge_one hj 1)).congr (fun m _ B ↦ ?_) |>.mono (le_of_eq ?_)
  · beta_reduce
    rw [levelUnitFormOne.eq_def, map_add, map_sub, map_smul]
  · rw [unitFormOneConst, abs_two]

/-! ### The map of the star bonds -/

omit [NeZero L] in
/-- **The extension by zero from the star bonds of a level has one-loop bounds**, as a constant
family. -/
theorem isOneLoopVertexFamily_extendL2_starBonds (hj : j ≤ n) (κ : ℝ) :
    IsOneLoopVertexFamily (E := LieSpace G.lieInput_of_compactSpace) atTop
      (fun m ↦ P.levelStarChart n m j hj) (fun m ↦ P.levelBondChart n m j hj) 𝔤ᵣ 𝔤ᵣ
      (fun m ↦ P.levelStarRep n m j hj (P.levelTranslationHom n m j))
      (fun m ↦ P.levelFineBondRep n m j)
      (fun m _ _ ↦ LinearMap.toContinuousLinearMap (LieSpace.extendL2 G.lieInput_of_compactSpace
        ((↑) : (P.levelSets n m j hj).starBonds →
          Fin 4 × Site (P.levelFineSize n m j)))) 0 κ 1 := by
  refine .const (fun m ↦ (P.levelSets n m j hj).isComplexification_starRep
      (P.isTranslationInvariant_levelSets n m j hj) (P.levelTranslationHom n m j) _)
    (fun m ↦ isComplexification_bondTranslationRep (P.levelFineSiteHom n m j) h𝔤)
    (C := fun m _ ↦ LinearMap.toContinuousLinearMap (LieSpace.extendL2 h𝔤
      ((↑) : (P.levelSets n m j hj).starBonds → Fin 4 × Site (P.levelFineSize n m j))))
    (fun m _ ↦ ⟨fun g f ↦ ?_⟩)
    (c₀ := fun _ ↦ Function.ExtendByZero.linearMap ℂ 𝔤ᶜ (Subtype.val :
      {d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) // ¬IsCentralCellBond L _ d} → _)) ?_
    ((isSingularFactor_const _).mono (RealForm.norm_cellL_extendByZero_le 𝔤ᵣ _))
  · let := (P.levelSets n m j hj).starAddAction
      (P.isTranslationInvariant_levelSets n m j hj) (P.levelTranslationHom n m j)
    let := bondAddAction (P.levelFineSiteHom n m j)
    exact LinearMap.congr_fun (LieSpace.extendL2_comp_translationL2 h𝔤
      (f := ((↑) : (P.levelSets n m j hj).starBonds → Fin 4 × Site (P.levelFineSize n m j)))
      Subtype.val_injective (fun g b ↦ Prod.ext rfl (add_comm _ _)) g) f
  · have h1 : HasFibreSymbol atTop (fun m ↦ P.levelBondChart n m j hj)
        (fun m ↦ P.levelBondChart n m j hj)
        (fun m ↦ (LinearMap.id : Module.End ℂ (Fin 4 × Site (P.levelFineSize n m j) → 𝔤ᶜ)))
        fun _ ↦ LinearMap.id := .of_forall fun m q ↦ blochFibre_id _ _
    have h2 : HasFibreSymbol atTop (fun m ↦ P.levelStarChart n m j hj)
        (fun m ↦ P.levelBondChart n m j hj) (fun m ↦ LinearMap.id ∘ₗ
          Function.ExtendByZero.linearMap ℂ 𝔤ᶜ (Subtype.val :
            (P.levelSets n m j hj).starBonds → Fin 4 × Site (P.levelFineSize n m j)))
        fun _ ↦ LinearMap.id ∘ₗ Function.ExtendByZero.linearMap ℂ 𝔤ᶜ (Subtype.val :
          {d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) // ¬IsCentralCellBond L _ d} → _) :=
      h1.comp_extendByZero_subtype
    refine (HasFibreSymbol.isTorusSymbolAlong_of_continuousOn h2 (fun _ _ _ ↦ rfl) {0}
      continuousOn_const).congr (fun m q' _ ↦ ?_) fun _ _ ↦ rfl
    refine congrArg (blochFibre _ _ (planeWave q')) ?_
    exact ((RealForm.piLp_extendHom_withLpMap _ _ 2
      (Function.ExtendByZero.linearMap ℝ _ Subtype.val)).trans
        (RealForm.pi_extendHom_extendByZero _ _)).symm

/-- **The map `C(1)` of the star bonds of a level has one-loop bounds** (Core
`def:unit-average`(iii), `def:unit-walks`(iii); Supplement `S-prop:current-terms`(d)), as a constant
family. -/
theorem isOneLoopVertexFamily_levelStarProjAt_one (hj : j ≤ n) (κ : ℝ) :
    IsOneLoopVertexFamily (E := LieSpace G.lieInput_of_compactSpace) atTop
      (fun m ↦ P.levelStarChart n m j hj) (fun m ↦ P.levelBondChart n m j hj) 𝔤ᵣ 𝔤ᵣ
      (fun m ↦ P.levelStarRep n m j hj (P.levelTranslationHom n m j))
      (fun m ↦ P.levelFineBondRep n m j)
      (fun m _ _ ↦ LinearMap.toContinuousLinearMap (P.levelStarProjAt n m j hj 1)) 0 κ
      (6 * bondProjConst G L * 1) := by
  refine ((P.isOneLoopFineBond_bondProj_one hj κ).comp
    (P.isOneLoopVertexFamily_extendL2_starBonds hj κ) le_rfl le_rfl (add_zero 0)).congr
      fun m _ _ ↦ ?_
  rw [levelStarProjAt_def, levelUnitDataAt, Config.cast_one, UnitFormData.lieFormProj_proj]
  rfl

/-! ### The operator of the step -/

/-- **A family of operators on the star bonds of the level `j` with one-loop bounds**
(`IsOneLoopVertexFamily`), in a field of the top lattice, for the translations of the top
lattice. -/
abbrev IsOneLoopStarBond (n j : ℕ) (hj : j ≤ n)
    (A : ∀ m, (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
        LieSpace G.lieInput_of_compactSpace) →
      LieSpace.L2 G.lieInput_of_compactSpace (P.levelSets n m j hj).starBonds →L[ℝ]
        LieSpace.L2 G.lieInput_of_compactSpace (P.levelSets n m j hj).starBonds)
    (w κ M : ℝ) : Prop :=
  IsOneLoopVertexFamily atTop (fun m ↦ P.levelStarChart n m j hj)
    (fun m ↦ P.levelStarChart n m j hj) 𝔤ᵣ 𝔤ᵣ
    (fun m ↦ P.levelStarRep n m j hj (P.levelTranslationHom n m j))
    (fun m ↦ P.levelStarRep n m j hj (P.levelTranslationHom n m j)) (fun m _ B ↦ A m B) w κ M

/-- The constant of the bounds of the operator of the step. -/
def _root_.CoreLean.WilsonLoop.levelGammaConst (G : GaugeGroup N) [CompactSpace G.carrier]
    (L : ℕ) [NeZero L] (M : ℝ) : ℝ :=
  6 * (6 * bondProjConst G L * 1) * (6 * unitFormOneConst G L M * (6 * bondProjConst G L * 1))

/-- **`Γ(1, c)` has one-loop bounds** in the current of a coarse field (Supplement
`S-prop:current-terms`(d)). -/
theorem IsLevelStepFactors.isOneLoopStarBond_levelGammaOne {P : ZeroCouplingSetting G L} {M : ℝ}
    (h : P.IsLevelStepFactors n j M) (hj : j ≤ n) :
    P.IsOneLoopStarBond n j hj (fun m B ↦ LinearMap.toContinuousLinearMap
      (P.levelGammaOne n m j hj (WithLp.toLp 2 (P.currentAverageField n m B)))) 0 1
      (levelGammaConst G L M) := by
  have hC := P.isOneLoopVertexFamily_levelStarProjAt_one hj 1
  have hM := h.isOneLoopFineBond_levelUnitFormOne hj
  have hS := ((hM.add hM.adjoint).const_smul (2 : ℝ)⁻¹).mono
    (M' := unitFormOneConst G L M) (le_of_eq (by rw [abs_of_pos (by positivity)]; ring))
  exact (hC.adjoint.comp (hS.comp hC le_rfl le_rfl (add_zero 0)) le_rfl le_rfl
    (add_zero 0)).congr fun m _ B ↦ ContinuousLinearMap.ext fun f ↦ rfl

/-- **`B ↦ Γ̃^{(j)}(1, c(B))` has one-loop bounds** (Supplement `S-prop:current-terms`(d)): the
operator of the step in a free current, built with the regular gauge parameter, in the current of a
field of the top lattice. -/
theorem IsLevelStepFactors.isOneLoopStarBond_levelRegularGamma {P : ZeroCouplingSetting G L} {M : ℝ}
    (h : P.IsLevelStepFactors n j M) (hj : j ≤ n) :
    P.IsOneLoopStarBond n j hj (fun m B ↦ LinearMap.toContinuousLinearMap
      (P.levelRegularGamma n m j hj (WithLp.toLp 2 (P.currentAverageField n m B)))) 0 1
      (levelGammaConst G L M) := by
  refine (h.isOneLoopStarBond_levelGammaOne hj).congr_of_eventuallyEq ?_
  filter_upwards [P.eventually_levelRegularGamma_eq_levelGammaOne n j hj] with m hm _
  have ht : Tendsto (P.currentAverageField n m) (𝓝 0) (𝓝 0) := by
    simpa using (P.currentAverageField n m).continuous.tendsto 0
  exact (ht.eventually hm).mono fun B hB ↦ congrArg _ hB.symm

end CoreLean.WilsonLoop.ZeroCouplingSetting
