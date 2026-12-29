module

public import CoreLean.WilsonLoop.Core.FibreSymbolAdjoint
public import CoreLean.WilsonLoop.Core.FibreSymbolSubtype
public import CoreLean.WilsonLoop.Core.LevelBlockFormSymbol
public import CoreLean.WilsonLoop.Core.LevelBondProjSymbol
public import CoreLean.WilsonLoop.Core.LevelFormOperators
public import CoreLean.WilsonLoop.Core.LevelGaugeFormSymbol
public import CoreLean.WilsonLoop.Core.UnitBondGammaTranslation

/-!
# The symbol of the form `Γ(1)` of a step

Supplement `S-sec:symbols`, "Symbols": at `U = 1` the fibres of the local operators of a step are
their infinite-volume symbols.  The form `Γ(1) = C(1)^* Δ^{(j)}(1) C(1)` of the level `j` acts on
the `𝔤`-valued functions on the star bonds `𝖻^*(𝕋)` (`UnitFormData.starGamma`), and it is the
compression to the star bonds of the same operator on all the bonds of the fine lattice
`L · T^{(j+1)}` of the step (`UnitFormData.bondGamma`, `UnitFormData.piLp_extend_starGamma`,
`LinearMap.piCompress`).  The bonds are charted by the cells of the top lattice `T^{(n+1)}`
(`levelBondChart`), and the star bonds are the bonds which are not central, read on
the cells (`levelStarChart`).  So the symbol of `Γ(1)` on the star bonds is the compression of the
symbol on all the bonds (`HasFibreSymbol.piCompress`), continuous and periodic with it:
`exists_hasFibreSymbol_extend_starGamma_levelUnitData_one`.

## Main statements

* `ZeroCouplingSetting.isInvariant_levelUnitData_one`: at `U = 1` the data of a level are invariant
  under all the translations of the block lattice.
* `ZeroCouplingSetting.isIntertwiningMap_bondGamma_levelUnitData_one`,
  `ZeroCouplingSetting.isIntertwiningMap_extend_bondGamma_levelUnitData_one`: `Γ(1)` on all the
  bonds, and its complex extension, commute with the translations of `T^{(n+1)}`.
* `ZeroCouplingSetting.bondGamma_levelUnitData_one`: `Γ(1)` on all the bonds is `C_ℝᵀ M_Δ(1) C_ℝ`;
  `ZeroCouplingSetting.levelFormOperatorAt_one`: `M_Δ(1) = ½(M + Mᵀ)` with
  `M = M_block(1) + M_gauge(1)`, the term of the current vanishing, and
  `ZeroCouplingSetting.levelFormOperatorAt_one_eq_add`: `M_Δ(1) = M_block(1) + M_gauge(1)`, both
  terms being symmetric.
* `ZeroCouplingSetting.isIntertwiningMap_bondProj_levelUnitData_one`,
  `ZeroCouplingSetting.isIntertwiningMap_levelFormOperatorAt_one`: `C(1)` and `M_Δ(1)` commute with
  the translations of `T^{(n+1)}`.
* `ZeroCouplingSetting.exists_hasFibreSymbol_extend_bondGamma_levelUnitData_one`: the fibres of
  `Γ(1)` on all the bonds have a continuous periodic symbol along the chain, from the symbols of
  `C(1)` (`Core/LevelBondProjSymbol.lean`) and of the two terms of `M_Δ(1)`
  (`Core/LevelBlockFormSymbol.lean`, `Core/LevelGaugeFormSymbol.lean`).  It rests on one leaf which
  is **sorried**, the symbol of the gauge-fixing map
  (`ZeroCouplingSetting.exists_hasFibreSymbol_extend_levelGaugeFixingMapOne`).
* `ZeroCouplingSetting.exists_hasFibreSymbol_extend_starGamma_levelUnitData_one`: the fibres of
  `Γ(1)` on the star bonds have a continuous periodic symbol along the chain.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-lem:coercive-step`.
* Core (`BALABAN_CORE.tex`) `def:unit-form`, `def:unit-walks`(iii).
-/

@[expose] public section

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting

open GaugeGroup
open scoped LevelAction LinearMap.ModuleTopology

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- The real form `PiLp 2 (D → 𝔤)` of the `𝔤^c`-valued functions on `D`. -/
local notation "cellForm" D =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

/-- The complexified Lie algebra `𝔤^c`, the values of the complex fields. -/
local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace

/-! ### `Γ(1)` on all the bonds commutes with the translations -/

/-- **At `U = 1` the data of a level are invariant under all the translations of the block
lattice** (Supplement `S-sec:symbols`, "Cosets"; Core `lem:permuted-grid-maps`,
`def:grid-maps`(iii); `isInvariant_torusUnitData_liftTranslation`): the configuration `1` is fixed
by the lifts of the translations. -/
theorem isInvariant_levelUnitData_one (n m j : ℕ) (hj : j ≤ n)
    (b : Site ((P.chainScales n m).cellNum (j + 1))) :
    (P.levelUnitData n m j hj 1).IsInvariant G.lieInput_of_compactSpace
      (LatticeSymm.translation b) :=
  isInvariant_torusUnitData_liftTranslation G.lieInput_of_compactSpace P.isLogRadius
    (fun _ _ ↦ G.carrier.one_mem) (funext fun _ ↦ funext fun _ ↦ Config.val_one _)

/-- **`Γ(1)` on all the bonds commutes with the translations of the top lattice** (Supplement
`S-sec:symbols`, "Cosets"): the translations `a +ᵥ (μ, x) = (μ, L ψ a + x)` of `T^{(n+1)}` on the
bonds of the fine lattice of a step (`levelFineSiteHom`) are translations by `L` times
translations of the block lattice, under which the data at `U = 1` are invariant
(`isInvariant_levelUnitData_one`, `UnitFormData.bondGamma_commute_bondTranslationRep`). -/
theorem isIntertwiningMap_bondGamma_levelUnitData_one (n m j : ℕ) (hj : j ≤ n) :
    (bondTranslationRep (P.levelFineSiteHom n m j) G.lieInput_of_compactSpace).IsIntertwiningMap
      (bondTranslationRep (P.levelFineSiteHom n m j) G.lieInput_of_compactSpace)
      ((P.levelUnitData n m j hj 1).bondGamma G.lieInput_of_compactSpace) :=
  Representation.isIntertwiningMap_iff_commute.2 fun _ ↦
    UnitFormData.bondGamma_commute_bondTranslationRep (P.isTranslationInvariant_levelSets n m j hj)
      (P.chainScales n m).odd_L (P.isInvariant_levelUnitData_one n m j hj _) _ rfl

/-- **The complex extension of `Γ(1)` on all the bonds commutes with the translations of the top
lattice** (`isIntertwiningMap_bondGamma_levelUnitData_one`,
`RealForm.IsComplexification.isIntertwiningMap_extend`).  This is the commutation hypothesis
that `HasFibreSymbol.comp`, `HasFibreSymbol.ringInverse` and the uniqueness of symbols require of
their operators. -/
theorem isIntertwiningMap_extend_bondGamma_levelUnitData_one (n m j : ℕ) (hj : j ≤ n) :
    (Representation.translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1)))
      ).IsIntertwiningMap
      (Representation.translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1))))
      ((cellForm (Fin 4 × Site ((P.chainScales n m).L *
          (P.chainScales n m).cellNum (j + 1)))).extend
        ((P.levelUnitData n m j hj 1).bondGamma G.lieInput_of_compactSpace)) :=
  (RealForm.isComplexification_translationL2 _ _
    (LieSpace.realForm G.lieInput_of_compactSpace)).isIntertwiningMap_extend
    (P.isIntertwiningMap_bondGamma_levelUnitData_one n m j hj)

/-! ### `Γ(1) = C_ℝᵀ M_Δ(1) C_ℝ` -/

/-- **`Γ(1)` on all the bonds is `C_ℝᵀ M_Δ(1) C_ℝ`** (Core `def:unit-walks`(iii),
`Γ = C^* Δ^{(j)} C`): at `U = 1` the average of the data is real
(`isRealUnitAverage_levelUnitData_one`), so that `Γ(1)` is the operator `M_Δ(1)` of
`Re Δ^{(j)}(1)` (`levelFormOperatorAt`) between the projection `C_ℝ` and its transpose
(`UnitFormData.bondGamma_eq_adjoint_comp`). -/
theorem bondGamma_levelUnitData_one (n m j : ℕ) (hj : j ≤ n) :
    (P.levelUnitData n m j hj 1).bondGamma G.lieInput_of_compactSpace =
      ((P.levelUnitData n m j hj 1).bondProj G.lieInput_of_compactSpace).adjoint ∘ₗ
        P.levelFormOperatorAt n m j hj 1 ∘ₗ
          (P.levelUnitData n m j hj 1).bondProj G.lieInput_of_compactSpace := by
  rw [UnitFormData.bondGamma_eq_adjoint_comp _ (P.isRealUnitAverage_levelUnitData_one n m j hj),
    levelFormOperatorAt, levelReFormOperatorAt_def, levelUnitDataAt, Config.cast_one]

/-- **`M_Δ(1) = ½(M + Mᵀ)` with `M = M_block(1) + M_gauge(1)`** (Core `def:unit-form`(ii),
`eq:unit-form`; Supplement `S-prop:current-terms`(c)): the operator of the form of the step at
`U = 1` is the symmetrisation of the operator of the sum of its terms
(`levelReFormOperatorAt_unitForm`, `levelReFormOperatorAt_unitFormSum`), in which the term of the
current vanishes (`levelReFormOperatorAt_unitFormCurrent_one`).  The symbol of `Γ(1)` is therefore
read from the symbols of the first and the third terms, `⟨B, ((Q G_1 Q^*)^{-1} - 𝖺) B⟩` and
`𝐆^{(2)}(B)`, and of `C`. -/
theorem levelFormOperatorAt_one (n m j : ℕ) (hj : j ≤ n) :
    P.levelFormOperatorAt n m j hj 1 = (2 : ℝ)⁻¹ •
      ((P.levelReFormOperatorAt (unitFormBlock G.lieInput_of_compactSpace) n m j hj 1 +
          P.levelReFormOperatorAt unitFormGauge n m j hj 1) +
        (P.levelReFormOperatorAt (unitFormBlock G.lieInput_of_compactSpace) n m j hj 1 +
          P.levelReFormOperatorAt unitFormGauge n m j hj 1).adjoint) := by
  rw [levelReFormOperatorAt_unitForm, levelReFormOperatorAt_unitFormSum]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    P.levelReFormOperatorAt_unitFormCurrent_one n m j hj, smul_zero, sub_zero]

/-- **`C(1)` on all the bonds commutes with the translations of the top lattice**
(`UnitFormData.bondProj_commute_bondTranslationRep`). -/
theorem isIntertwiningMap_bondProj_levelUnitData_one (n m j : ℕ) (hj : j ≤ n) :
    (P.levelFineBondRep n m j).IsIntertwiningMap (P.levelFineBondRep n m j)
      ((P.levelUnitData n m j hj 1).bondProj G.lieInput_of_compactSpace) :=
  Representation.isIntertwiningMap_iff_commute.2 fun _ ↦
    UnitFormData.bondProj_commute_bondTranslationRep (P.isTranslationInvariant_levelSets n m j hj)
      (P.chainScales n m).odd_L (P.isInvariant_levelUnitData_one n m j hj _)
      _ rfl

/-- **`M_Δ(1)` commutes with the translations of the top lattice**
(`reFormL2Operator_commute_bondTranslationRep`, `IsInvariant.unitForm_formPullback`). -/
theorem isIntertwiningMap_levelFormOperatorAt_one (n m j : ℕ) (hj : j ≤ n) :
    (P.levelFineBondRep n m j).IsIntertwiningMap (P.levelFineBondRep n m j)
      (P.levelFormOperatorAt n m j hj 1) := by
  rw [levelFormOperatorAt, levelReFormOperatorAt_def, levelUnitDataAt, Config.cast_one]
  exact Representation.isIntertwiningMap_iff_commute.2 fun _ ↦
    reFormL2Operator_commute_bondTranslationRep
      (P.isInvariant_levelUnitData_one n m j hj _).unitForm_formPullback _ rfl

/-- **`M_Δ(1) = M_block(1) + M_gauge(1)`** (Core `def:unit-form`(ii), `eq:unit-form`): both terms
are symmetric (`isSymmetric_levelReFormOperatorAt_unitFormBlock_one`,
`levelReFormOperatorAt_unitFormGauge_one`), so the symmetrisation of `levelFormOperatorAt_one` is
their sum. -/
theorem levelFormOperatorAt_one_eq_add (n m j : ℕ) (hj : j ≤ n) :
    P.levelFormOperatorAt n m j hj 1 =
      P.levelReFormOperatorAt (unitFormBlock G.lieInput_of_compactSpace) n m j hj 1 +
        P.levelReFormOperatorAt unitFormGauge n m j hj 1 := by
  have h : (P.levelReFormOperatorAt (unitFormBlock G.lieInput_of_compactSpace) n m j hj 1 +
      P.levelReFormOperatorAt unitFormGauge n m j hj 1).IsSymmetric :=
    (P.isSymmetric_levelReFormOperatorAt_unitFormBlock_one n m j hj).add <|
      P.levelReFormOperatorAt_unitFormGauge_one n m j hj ▸ LinearMap.isSymmetric_adjoint_comp_self _
  rw [P.levelFormOperatorAt_one n m j hj, h.adjoint_eq, ← two_smul ℝ, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul]

/-! ### The symbol of `Γ(1)` -/

/-- **The fibres of the form `Γ(1)` of a step on all the bonds have a continuous symbol along the
chain** (Supplement `S-sec:symbols`, "Symbols": "for `N` larger than the ranges of the local
operators the fibre of each operator at `U = 1` is its infinite-volume symbol"): for every step
`n + 1` and level `j ≤ n`, the fibres on the cells of `T^{(n+1)}` (`levelBondChart`) of the
complex extension of `Γ(1) = C(1)^* Δ^{(j)}(1) C(1)` on all the bonds of the fine lattice
(`UnitFormData.bondGamma`), at the plane waves of all the labels, are on the tori of the chain of
large side a function `g(p')` of the momentum alone (`HasFibreSymbol`), continuous and periodic on
the whole torus, `p' ≡ 0` included.

`Γ(1)` on all the bonds commutes with the translations of `T^{(n+1)}`
(`isIntertwiningMap_extend_bondGamma_levelUnitData_one`), and it is `C_ℝᵀ M_Δ(1) C_ℝ`
(`bondGamma_levelUnitData_one`) with `M_Δ(1) = M_block(1) + M_gauge(1)`, the current vanishing at
`U = 1` (`levelFormOperatorAt_one_eq_add`).  With the continuous periodic symbols `c`, `b`, `a` of
`C(1)` (`exists_hasFibreSymbol_extend_bondProj_levelUnitData_one`), of `M_block(1)`
(`exists_hasFibreSymbol_extend_levelReFormOperatorAt_unitFormBlock_one`) and of `M_gauge(1)`
(`exists_hasFibreSymbol_extend_levelReFormOperatorAt_unitFormGauge_one`), its symbol is
`c(p)^* (b(p) + a(p)) c(p)` (`HasFibreSymbol.exists_adjoint_comp_comp`). -/
theorem exists_hasFibreSymbol_extend_bondGamma_levelUnitData_one (n j : ℕ) (hj : j ≤ n) :
    ∃ g : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ),
      Continuous g ∧ MomentumPeriodic g ∧
      HasFibreSymbol atTop (fun m ↦ P.levelBondChart n m j hj)
        (fun m ↦ P.levelBondChart n m j hj)
        (fun m ↦ (cellForm (Fin 4 × Site ((P.chainScales n m).L *
            (P.chainScales n m).cellNum (j + 1)))).extend
          ((P.levelUnitData n m j hj 1).bondGamma G.lieInput_of_compactSpace)) g := by
  obtain ⟨c, hc, hcp, hsc⟩ := P.exists_hasFibreSymbol_extend_bondProj_levelUnitData_one n j hj
  obtain ⟨b, hb, hbp, hsb⟩ :=
    P.exists_hasFibreSymbol_extend_levelReFormOperatorAt_unitFormBlock_one n j hj
  obtain ⟨a, ha, hap, hsa⟩ :=
    P.exists_hasFibreSymbol_extend_levelReFormOperatorAt_unitFormGauge_one n j hj
  have hC := fun m ↦ P.isIntertwiningMap_bondProj_levelUnitData_one n m j hj
  have hM := hsb.add hsa
  simp only [← RealForm.extend_add, ← P.levelFormOperatorAt_one_eq_add n _ j hj] at hM
  simpa only [P.bondGamma_levelUnitData_one n _ j hj] using
    hsc.exists_adjoint_comp_comp _ _ hM hc hcp (hb.add ha)
      (fun ℓ hℓ ↦ (hbp ℓ hℓ).add (hap ℓ hℓ)) (.of_forall hC)
      (.of_forall fun m ↦ P.isIntertwiningMap_levelFormOperatorAt_one n m j hj)

/-- **The fibres of the form `Γ(1)` of a step on the star bonds have a continuous symbol along the
chain** (Supplement `S-sec:symbols`, "Symbols"): for every step `n + 1` and level `j ≤ n`, the
fibres on the cells of `T^{(n+1)}` (`levelStarChart`) of the complex extension of `Γ(1)` on the
star bonds (`UnitFormData.starGamma`) are on the tori of the chain of large side a function `g₀(p')`
of the momentum alone, continuous and periodic on the whole torus, `p' ≡ 0` included: the
compression to the bonds which are not central of the symbol of `Γ(1)` on all the bonds
(`exists_hasFibreSymbol_extend_bondGamma_levelUnitData_one`, `UnitFormData.piLp_extend_starGamma`,
`HasFibreSymbol.piCompress`). -/
theorem exists_hasFibreSymbol_extend_starGamma_levelUnitData_one (n j : ℕ) (hj : j ≤ n) :
    ∃ g₀ : EuclideanSpace ℝ (Fin 4) →
        Module.End ℂ ({d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) //
          ¬IsCentralCellBond L (L ^ (n + 1 - j)) d} → 𝔤ᶜ),
      Continuous g₀ ∧ MomentumPeriodic g₀ ∧
      HasFibreSymbol atTop (fun m ↦ P.levelStarChart n m j hj) (fun m ↦ P.levelStarChart n m j hj)
        (fun m ↦ (cellForm (P.levelSets n m j hj).starBonds).extend
          ((P.levelUnitData n m j hj 1).starGamma G.lieInput_of_compactSpace)) g₀ := by
  obtain ⟨g, hg, hgp, hs⟩ := P.exists_hasFibreSymbol_extend_bondGamma_levelUnitData_one n j hj
  let C := LinearMap.piCompress ℂ 𝔤ᶜ 𝔤ᶜ
    (Subtype.val : {d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) //
      ¬IsCentralCellBond L (L ^ (n + 1 - j)) d} → _)
    (Subtype.val : {d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) //
      ¬IsCentralCellBond L (L ^ (n + 1 - j)) d} → _)
  refine ⟨C ∘ g, C.continuous_of_finiteDimensional.comp hg, hgp.comp C, ?_⟩
  have key : ∀ m, (cellForm (P.levelSets n m j hj).starBonds).extend
      ((P.levelUnitData n m j hj 1).starGamma G.lieInput_of_compactSpace) =
        LinearMap.piCompress ℂ 𝔤ᶜ 𝔤ᶜ Subtype.val Subtype.val
          ((cellForm (Fin 4 × Site ((P.chainScales n m).L *
            (P.chainScales n m).cellNum (j + 1)))).extend
              ((P.levelUnitData n m j hj 1).bondGamma G.lieInput_of_compactSpace)) := fun m ↦
    (P.levelUnitData n m j hj 1).piLp_extend_starGamma _
  simp only [key]
  exact hs.piCompress

end ZeroCouplingSetting

end CoreLean.WilsonLoop
