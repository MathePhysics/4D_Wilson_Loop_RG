module

public import CoreLean.WilsonLoop.Core.BareMapFamilyLinear
public import CoreLean.WilsonLoop.Core.CosetOperatorTranslation
public import CoreLean.WilsonLoop.Core.FineBondBlochFamily
public import CoreLean.WilsonLoop.Core.LandauOperatorVertices
public import CoreLean.WilsonLoop.Core.LevelDeltaAOneSymbol
public import CoreLean.WilsonLoop.Core.LevelLayerAverageSymbols
public import CoreLean.WilsonLoop.Core.LevelSiteAverageSymbols
public import CoreLean.WilsonLoop.Core.SequenceOperatorsNearOne
public import CoreLean.WilsonLoop.Core.TowerStencilVertices

/-!
# The vertices of the operators `G'`, `R` and `Δ_𝖺` of a level

Supplement `S-sec:symbols` ("The operators", "Symbols"), `S-eq:vertex-symbols`.  The operators `G'`,
`R` and `Δ_𝖺` of Core `def:operators`(ii)–(iv) of the old sequence of a level `j`, at the
configurations `e^{iz}` of the fine lattices of the chain, are Bloch vertex families.

The four maps from which they are formed are Bloch vertex families: the Hessian `𝐇` and the
covariant derivative `D` as bond-local stencils, and the averages `Q'`, `Q` of the sequence, here in
the units of the levels.  Their symbols at `0` form a setting of the Landau operators at every
momentum (`isLandauGaugeSetting_levelSymbols`), so the inverses in `G'` and `R` may be taken
fibrewise.  The rules of `Core/LandauOperatorVertices.lean` give the families of the abstract
operators, which near `z = 0` are the real compressions of `G'`, `R` and `Δ_𝖺`
(`Core/FullSeqOperators.lean`): there the averages preserve the `𝔤`-valued forms
(`Core/SequenceOperatorsNearOne.lean`).

All statements hold for every setting of the zero-coupling limit, outside the regime too.

## Main statements

* `ZeroCouplingSetting.exists_isBlochFibreFamilyAlong_bareCovariantDerivative`,
  `ZeroCouplingSetting.exists_isBlochFibreFamilyAlong_bareLevelHessian`: the families of `D` and
  `𝐇`.
* `ZeroCouplingSetting.exists_landauVertexFamilies`: the families of `𝐇`, `D`, `L^{2j} Q` and
  `L^{2j} Q'`, with symbols at `0` in a setting of the Landau operators
  (`ZeroCouplingSetting.IsLandauVertexFamilies`).
* `ZeroCouplingSetting.IsLandauVertexFamilies.landauOperators`: the families of `Δ'_𝖺⁻¹`, `R` and
  `Δ_𝖺` formed from them.
* `ZeroCouplingSetting.compressL2_Gp_levelSeq`, `ZeroCouplingSetting.compressL2_Rs_levelSeq`,
  `ZeroCouplingSetting.compressL2_DeltaA_levelSeq`: `G'`, `R` and `Δ_𝖺` of the old sequence are the
  abstract operators of these maps.
* `ZeroCouplingSetting.bareMapFamily_eventuallyEq_of_hasTransportsIn`: the transfer of such an
  identity to the germs of the bare families at `z = 0`.
* `ZeroCouplingSetting.exists_isBlochFibreFamilyAlong_bareLevelGp`,
  `ZeroCouplingSetting.exists_isBlochFibreFamilyAlong_bareLevelRs`: **the families of `G'` and
  `R`**.
* `ZeroCouplingSetting.hasFineBondBlochFibres_bareLevelDeltaA`: **the family of `Δ_𝖺`**.

## References

* Core `def:operators`(i)–(iv); Supplement `S-sec:symbols`, `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter Representation
open scoped LinearMap.ModuleTopology Topology

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup GaugeGroup.LieSpace Lattices MultiscaleAverages PairConcrete SequenceAverages
  SequenceOperators
open scoped TowerAction LevelAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤
local notation "𝔤ᶜ" => G.lieCSubmodule h𝔤
local notation "cellForm " D:max => RealForm.piLp (fun _ : D ↦ 𝔤ᵣ) 2

/-- The currying `Fin 4 × Site n → M_N(ℂ) ≃ Form1 N n` of the `1`-forms. -/
local notation "curryF " n:max => LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4) (Site n)

/-! ### The families of the four maps -/

/-- **The family of the covariant derivative `D` of the fine lattice** (Core `def:differences`(i),
Supplement `S-eq:vertex-symbols`), with the symbol of the gradient at `0`. -/
theorem exists_isBlochFibreFamilyAlong_bareCovariantDerivative (n : ℕ) :
    ∃ s : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ, s.f₀ = P.levelGaugeSymbol n 0 ∧
      IsBlochFibreFamilyAlong atTop (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Site (P.levelSize n m 0)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelSiteRep n m (.id _) 0)
        (fun m ↦ P.levelBondRep n m (.id _) 0)
        (fun m _ ↦ bareCovariantDerivativeFamily h𝔤 (K := P.levelSize n m 0)) s := by
  refine P.exists_isBlochFibreFamilyAlong_bareMapFamily
    (fun m ↦ isComplexification_siteTranslationRep (P.towerTranslationHom n m 0) _)
    (fun m ↦ isComplexification_bondTranslationRep (P.towerTranslationHom n m 0) _)
    (fun m ↦ (isTranslationCovariant_covariantDerivative h𝔤 (P.towerTranslationHom n m 0)
      1).isGaugeTranslationCovariant)
    (.of_forall fun m ↦
      (analyticAt_bareCovariantDerivativeFamily h𝔤 (P.levelSize n m 0)).contDiffAt) ?_
    (P.continuous_levelGaugeSymbol n 0)
    (fun _ hℓ q ↦ P.levelGaugeSymbol_add_of_mem_cubicLattice n 0 q hℓ)
    (P.hasStencilBlochVertexSymbolsAlong_bareCovariantDerivativeFamily n 0
      (Nat.zero_le _)).hasBlochVertexFibresAlong
  convert P.hasFibreSymbol_chainLevelGaugeAction_one n 0 (Nat.zero_le _) using 2 with m
  exact congrArg ((cellForm (Site (P.levelSize n m 0))).extendHom
    (cellForm (Fin 4 × Site (P.levelSize n m 0))))
      (P.covariantDerivative_levelSeq_one n m 0 n.zero_le)

/-- **The family of the Hessian `𝐇` of the fine lattice** (Core `def:hessian`, Supplement
`S-eq:vertex-symbols`), with a given continuous periodic symbol of `𝐇(1)` at `0`. -/
theorem exists_isBlochFibreFamilyAlong_bareLevelHessian {n : ℕ}
    {g : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ)}
    (hc : Continuous g) (hp : MomentumPeriodic g)
    (hg : HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.complexChainGaugeInvariantHessian n m 1) g) :
    ∃ s : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ, s.f₀ = g ∧
      IsBlochFibreFamilyAlong atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelBondRep n m (.id _) 0)
        (fun m ↦ P.levelBondRep n m (.id _) 0)
        (fun m _ ↦ bareLevelHessianFamily h𝔤 (K := P.levelSize n m 0)) s := by
  refine P.exists_isBlochFibreFamilyAlong_bareMapFamily
    (fun m ↦ isComplexification_bondTranslationRep (P.towerTranslationHom n m 0) _)
    (fun m ↦ isComplexification_bondTranslationRep (P.towerTranslationHom n m 0) _)
    (fun m ↦ (isTranslationCovariant_levelHessian h𝔤
      (P.towerTranslationHom n m 0)).isGaugeTranslationCovariant)
    (.of_forall fun m ↦ contDiffAt_bareLevelHessianFamily h𝔤 (P.levelSize n m 0)) ?_ hc hp
    (P.hasStencilBlochVertexSymbolsAlong_bareLevelHessianFamily n 0
      (Nat.zero_le _)).hasBlochVertexFibresAlong
  exact hg.mono fun m hm q ↦ (congrArg (fun A ↦ blochFibre _ _ _
    ((cellForm (Fin 4 × Site (P.levelSize n m 0))).extend A))
      (P.levelHessian_levelSeq_one n m 0 n.zero_le)).trans (hm q)

/-- **The families from which `G'`, `R` and `Δ_𝖺` of the level `j` are formed** (Core
`def:operators`, Supplement `S-sec:symbols`): the Hessian `𝐇`, the covariant derivative `D` and the
averages `L^{2j} Q`, `L^{2j} Q'` in the units of the levels are Bloch vertex families with the
symbols `sh`, `sD`, `sQ`, `sP`, and at every momentum the symbols at `0` form a setting of the
Landau operators. -/
structure IsLandauVertexFamilies {n j : ℕ} (hj : j ≤ n)
    (sh : BlochVertexSymbols (Fin 4 × (Fin 4 → Fin (L ^ (n + 1)))) 𝔤ᶜ
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1)))) 𝔤ᶜ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1)))) 𝔤ᶜ)
    (sD : BlochVertexSymbols (Fin 4 × (Fin 4 → Fin (L ^ (n + 1)))) 𝔤ᶜ
      (Fin 4 → Fin (L ^ (n + 1))) 𝔤ᶜ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1)))) 𝔤ᶜ)
    (sQ : BlochVertexSymbols (Fin 4 × (Fin 4 → Fin (L ^ (n + 1)))) 𝔤ᶜ
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1)))) 𝔤ᶜ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) 𝔤ᶜ)
    (sP : BlochVertexSymbols (Fin 4 × (Fin 4 → Fin (L ^ (n + 1)))) 𝔤ᶜ
      (Fin 4 → Fin (L ^ (n + 1))) 𝔤ᶜ (Fin 4 → Fin (L ^ (n + 1 - j))) 𝔤ᶜ) : Prop where
  hessian : IsBlochFibreFamilyAlong atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
    (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
    (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
    (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
    (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
    (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ)
    (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelBondRep n m (.id _) 0)
    (fun m ↦ P.levelBondRep n m (.id _) 0)
    (fun m _ ↦ bareLevelHessianFamily h𝔤 (K := P.levelSize n m 0)) sh
  covariantDeriv : IsBlochFibreFamilyAlong atTop
    (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
    (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
    (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
    (fun m ↦ cellForm (Site (P.levelSize n m 0)))
    (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
    (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ)
    (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelSiteRep n m (.id _) 0)
    (fun m ↦ P.levelBondRep n m (.id _) 0)
    (fun m _ ↦ bareCovariantDerivativeFamily h𝔤 (K := P.levelSize n m 0)) sD
  layerAverage : IsBlochFibreFamilyAlong atTop
    (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
    (fun m ↦ P.levelBondChart n m j hj) (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
    (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
    (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
    (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ)
    (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelBondRep n m (.id _) 0)
    (fun m ↦ P.levelFineBondRep n m j)
    (fun m _ ↦ bareMapFamily h𝔤 ((L : ℝ) ^ (2 * j) • P.levelLayerAverageAt n m j hj)) sQ
  siteAverage : IsBlochFibreFamilyAlong atTop (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
    (fun m ↦ P.towerChart n m j (hj.trans n.le_succ))
    (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
    (fun m ↦ cellForm (Site (P.levelSize n m 0)))
    (fun m ↦ cellForm (Site (P.levelSize n m j)))
    (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ)
    (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelSiteRep n m (.id _) 0)
    (fun m ↦ P.levelSiteRep n m (.id _) j)
    (fun m _ ↦ bareMapFamily h𝔤 ((L : ℝ) ^ (2 * j) • P.levelSiteAverageAt n m j hj)) sP
  isLandauGaugeSetting (p : EuclideanSpace ℝ (Fin 4)) :
    (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))))).IsLandauGaugeSetting
      (cellForm (Fin 4 → Fin (L ^ (n + 1)))) (cellForm (Fin 4 → Fin (L ^ (n + 1 - j))))
      (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))))) (sD.f₀ p) (sh.f₀ p) (sQ.f₀ p)
      (sP.f₀ p) (P.levelGaugeSymbol n j p)

/-- **`𝐇`, `D`, `L^{2j} Q` and `L^{2j} Q'` are the families of a setting of the Landau operators**
(Core `def:operators`, Supplement `S-sec:symbols`), for every setting of the limit and every level;
the setting of the symbols at `0` is `isLandauGaugeSetting_levelSymbols`. -/
theorem exists_landauVertexFamilies (n j : ℕ) (hj : j ≤ n) :
    ∃ sh sD sQ sP, P.IsLandauVertexFamilies hj sh sD sQ sP := by
  have ht := hj.trans n.le_succ
  obtain ⟨S, κ, -, hh⟩ := P.exists_hasFibreSymbol_chainGaugeInvariantHessian_one n
  obtain ⟨gQ, hQ, hQc, hQp, -⟩ := P.exists_hasFibreSymbol_seqComp_chainLevelStep_one n j ht
  obtain ⟨gP, hP, hPc, hPp⟩ := P.exists_hasFibreSymbol_seqComp_chainLevelGaugeAverage_one n j ht
  have hhc := continuous_kernelSymbol (V := 𝔤ᶜ) (W := 𝔤ᶜ) S κ
  have hhp : MomentumPeriodic (kernelSymbol (V := 𝔤ᶜ) (W := 𝔤ᶜ) S κ) := fun ℓ hℓ p ↦
    kernelSymbol_add_of_mem_cubicLattice S κ p hℓ
  have hS := P.isLandauGaugeSetting_levelSymbols n j ht hh hQ hP hhc hQc hPc hhp hQp hPp
  obtain ⟨sh, hsh, fh⟩ := P.exists_isBlochFibreFamilyAlong_bareLevelHessian hhc hhp hh
  obtain ⟨sD, hsD, fD⟩ := P.exists_isBlochFibreFamilyAlong_bareCovariantDerivative n
  obtain ⟨sQ, hsQ, fQ⟩ :=
    P.exists_isBlochFibreFamilyAlong_smul_bareLevelLayerAverage hj hQ hQc hQp
  obtain ⟨sP, hsP, fP⟩ :=
    P.exists_isBlochFibreFamilyAlong_smul_bareLevelSiteAverage hj hP hPc hPp
  exact ⟨sh, sD, sQ, sP, fh, fD, fQ, fP, by simpa only [hsh, hsD, hsQ, hsP] using hS⟩

/-! ### The base point on the tori -/

/-- At the zero field `Δ'_𝖺` of the families is `levelDeltaPOne`. -/
private theorem constraintLaplacian_expField_zero (n m j : ℕ) (hj : j ≤ n) :
    constraintLaplacian (covariantDerivative h𝔤 1 (expField h𝔤 1 0).toConfig)
      ((L : ℝ) ^ (2 * j) • P.levelSiteAverageAt n m j hj (expField h𝔤 1 0).toConfig)
      (aseq 1 L j / (L : ℝ) ^ (2 * j)) = P.levelDeltaPOne n m j := by
  rw [expField_zero, GField.toConfig_one, smul_levelSiteAverageAt_one, levelDeltaPOne,
    ← P.covariantDerivative_levelSeq_one n m 0 n.zero_le]
  rfl

/-- `Δ'_𝖺` of the families is invertible at the zero field of every torus (Core
`def:operators`(ii); `isUnit_levelDeltaPOne`). -/
private theorem isUnit_constraintLaplacian_expField_zero (n m j : ℕ) (hj : j ≤ n) :
    IsUnit (constraintLaplacian (covariantDerivative h𝔤 1 (expField h𝔤 1 0).toConfig)
      ((L : ℝ) ^ (2 * j) • P.levelSiteAverageAt n m j hj (expField h𝔤 1 0).toConfig)
      (aseq 1 L j / (L : ℝ) ^ (2 * j))) := by
  rw [constraintLaplacian_expField_zero]
  exact P.isUnit_levelDeltaPOne n m j

/-- `P G'² Pᵀ` of the families is invertible at the zero field of every torus (Core
`def:operators`(iii)). -/
private theorem isUnit_averageInverseSq_expField_zero (n m j : ℕ) (hj : j ≤ n) :
    IsUnit (LinearMap.averageInverseSq
      (constraintLaplacian (covariantDerivative h𝔤 1 (expField h𝔤 1 0).toConfig)
        ((L : ℝ) ^ (2 * j) • P.levelSiteAverageAt n m j hj (expField h𝔤 1 0).toConfig)
        (aseq 1 L j / (L : ℝ) ^ (2 * j)))
      ((L : ℝ) ^ (2 * j) • P.levelSiteAverageAt n m j hj (expField h𝔤 1 0).toConfig)) := by
  rw [constraintLaplacian_expField_zero, expField_zero, GField.toConfig_one,
    smul_levelSiteAverageAt_one]
  exact isSymmetric_constraintLaplacian.isUnit_averageInverseSq (P.isUnit_levelDeltaPOne n m j)
    (P.isLandauGaugeSetting_one (m := m) (hj.trans n.le_succ)).surjective_P

/-! ### The operators of a level at a general configuration -/

section Level

variable {n m j : ℕ} (hj : j ≤ n) {U : Config N (P.levelSize n m 0)}
  (hV : LatticeKappa.IsGField G U)
  (hU : HasTransportsIn G (P.levelSeq n m j hj) (Average.InBall P.r) Average.logU U)

include hV hU

/-- **`G'(U) = a₀² (DᵀD + 𝖺_j L^{-2j} P̃ᵀP̃)⁻¹`** for the old sequence of the level `j` (Core
`def:operators`(ii)), with `P̃ = L^{2j} Q'(U)` on the lattice of the level `j`
(`Lattices.SeqDom.IsFull.compressL2_Gp_eq`). -/
theorem compressL2_Gp_levelSeq :
    compressL2 h𝔤 ((Gp (P.levelSeq n m j hj) h𝔤 (Average.InBall P.r) Average.logU U 1
      Set.univ).restrictScalars ℝ) =
      (P.chainScales n m).spacing 0 ^ 2 • Ring.inverse
        (constraintLaplacian (covariantDerivative h𝔤 1 U)
          ((L : ℝ) ^ (2 * j) • P.levelSiteAverageAt n m j hj U)
          (aseq 1 L j / (L : ℝ) ^ (2 * j))) := by
  have h := (P.isFull_levelSeq n m j hj).compressL2_Gp_eq h𝔤 hV hU 1
  rw [a0_levelSeq] at h
  exact h

/-- **`R(U)` of the old sequence of the level `j` is the abstract projection** (Core
`def:operators`(iii); `Lattices.SeqDom.IsFull.compressL2_Rs_eq`). -/
theorem compressL2_Rs_levelSeq :
    compressL2 h𝔤 ((Rs (P.levelSeq n m j hj) h𝔤 (Average.InBall P.r) Average.logU U 1
      Set.univ).restrictScalars ℝ) =
      landauProjection (covariantDerivative h𝔤 1 U)
        ((L : ℝ) ^ (2 * j) • P.levelSiteAverageAt n m j hj U)
        (aseq 1 L j / (L : ℝ) ^ (2 * j)) :=
  (P.isFull_levelSeq n m j hj).compressL2_Rs_eq h𝔤 hV hU 1

/-- **`Δ_𝖺(U) = a₀⁻² (𝐇 + D R Dᵀ + L^{-2j} Q̃ᵀQ̃)`** for the old sequence of the level `j` (Core
`def:operators`(iv)), with `Q̃ = L^{2j} Q(U)` on the unit lattice of the level; the relabelling of
its bonds is an isometry, which drops out (`landauOperator_isometry_comp`,
`Lattices.SeqDom.IsFull.compressL2_DeltaA_eq`). -/
theorem compressL2_DeltaA_levelSeq
    (hQ : G.PreservesLie (Qseq (P.levelSeq n m j hj) (Average.InBall P.r) Average.logU U ∘ₗ
      (curryF (P.levelSize n m 0)).toLinearMap)) :
    compressL2 h𝔤 (((curryF (P.levelSize n m 0)).symm.conj
      (DeltaA (P.levelSeq n m j hj) h𝔤 (Average.InBall P.r) Average.logU U 1 Set.univ
        (aC_ne _))).restrictScalars ℝ) =
      ((P.chainScales n m).spacing 0 ^ 2)⁻¹ • landauOperator (levelHessian h𝔤 U)
        (covariantDerivative h𝔤 1 U) ((L : ℝ) ^ (2 * j) • P.levelLayerAverageAt n m j hj U)
        ((L : ℝ) ^ (2 * j) • P.levelSiteAverageAt n m j hj U)
        (aseq 1 L j / (L : ℝ) ^ (2 * j)) (1 / (L : ℝ) ^ (2 * j)) := by
  have h := (P.isFull_levelSeq n m j hj).compressL2_DeltaA_eq h𝔤 hV hU hQ 1 (aC_ne _)
  rw [a0_levelSeq] at h
  have he : (L : ℝ) ^ (2 * j) • P.levelLayerAverageAt n m j hj U =
      (P.levelUnitForm1L2 n m j hj).symm.toLinearIsometry.toLinearMap ∘ₗ
        (P.isFull_levelSeq n m j hj).bondAverageL2 h𝔤 (Average.InBall P.r) Average.logU U := by
    rw [levelLayerAverageAt_eq]
    exact LinearMap.ext fun f ↦ (map_smul (P.levelUnitForm1L2 n m j hj).symm _ _).symm
  rw [he]
  exact h.trans (congrArg (_ • ·) (landauOperator_isometry_comp _ _ _ _ _ _ _).symm)

end Level

/-! ### The families of the operators -/

/-- **The families of `Δ'_𝖺⁻¹`, `R` and `Δ_𝖺` of the level `j`** (Core `def:operators`(ii)–(iv),
Supplement `S-sec:symbols`, `S-eq:vertex-symbols`) formed from `𝐇`, `D`, `L^{2j} Q` and `L^{2j} Q'`,
with the parameters `𝖺_j L^{-2j}` and `L^{-2j}`.  The inverses exist: on the tori at `z = 0` by
`isUnit_levelDeltaPOne`, for the symbols at every momentum by the setting of the Landau operators
(`RealForm.IsLandauGaugeSetting.isUnit_constraintLaplacian`, `….isUnit_averageInverseSq`). -/
theorem IsLandauVertexFamilies.landauOperators {n j : ℕ} {hj : j ≤ n}
    {sh : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ} {sD : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ}
    {sQ : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ} {sP : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ}
    (h : P.IsLandauVertexFamilies hj sh sD sQ sP) :
    IsBlochFibreFamilyAlong atTop (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Site (P.levelSize n m 0)))
        (fun m ↦ cellForm (Site (P.levelSize n m 0)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelSiteRep n m (.id _) 0)
        (fun m ↦ P.levelSiteRep n m (.id _) 0)
        (fun m _ ↦ bareMapFamily h𝔤 fun U ↦ Ring.inverse
          (constraintLaplacian (covariantDerivative h𝔤 1 U)
            ((L : ℝ) ^ (2 * j) • P.levelSiteAverageAt n m j hj U) (aseq 1 L j / (L : ℝ) ^ (2 * j))))
        (BlochVertexSymbols.constraintLaplacian 𝔤ᵣ 𝔤ᵣ 𝔤ᵣ 𝔤ᵣ sD sP
          (aseq 1 L j / (L : ℝ) ^ (2 * j))).ringInverse ∧
      IsBlochFibreFamilyAlong atTop (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Site (P.levelSize n m 0)))
        (fun m ↦ cellForm (Site (P.levelSize n m 0)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelSiteRep n m (.id _) 0)
        (fun m ↦ P.levelSiteRep n m (.id _) 0)
        (fun m _ ↦ bareMapFamily h𝔤 fun U ↦ landauProjection (covariantDerivative h𝔤 1 U)
          ((L : ℝ) ^ (2 * j) • P.levelSiteAverageAt n m j hj U) (aseq 1 L j / (L : ℝ) ^ (2 * j)))
        (BlochVertexSymbols.landauProjection 𝔤ᵣ 𝔤ᵣ 𝔤ᵣ 𝔤ᵣ sD sP
          (aseq 1 L j / (L : ℝ) ^ (2 * j))) ∧
      IsBlochFibreFamilyAlong atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelBondRep n m (.id _) 0)
        (fun m ↦ P.levelBondRep n m (.id _) 0)
        (fun m _ ↦ bareMapFamily h𝔤 fun U ↦ landauOperator (levelHessian h𝔤 U)
          (covariantDerivative h𝔤 1 U) ((L : ℝ) ^ (2 * j) • P.levelLayerAverageAt n m j hj U)
          ((L : ℝ) ^ (2 * j) • P.levelSiteAverageAt n m j hj U)
          (aseq 1 L j / (L : ℝ) ^ (2 * j)) (1 / (L : ℝ) ^ (2 * j)))
        (BlochVertexSymbols.landauOperator 𝔤ᵣ 𝔤ᵣ 𝔤ᵣ 𝔤ᵣ 𝔤ᵣ sh sD sQ sP
          (aseq 1 L j / (L : ℝ) ^ (2 * j)) (1 / (L : ℝ) ^ (2 * j))) := by
  have ha := P.aseq_div_L_pow_pos j
  have hΔ := Eventually.of_forall (f := atTop) fun m
    (_ : Site ((P.chainScales n m).cellNum (n + 1))) ↦
      P.isUnit_constraintLaplacian_expField_zero n m j hj
  have hM := Eventually.of_forall (f := atTop) fun m
    (_ : Site ((P.chainScales n m).cellNum (n + 1))) ↦
      P.isUnit_averageInverseSq_expField_zero n m j hj
  have hΔs (p : EuclideanSpace ℝ (Fin 4)) :=
    (h.isLandauGaugeSetting p).isUnit_constraintLaplacian ha
  have hMs (p : EuclideanSpace ℝ (Fin 4)) := (h.isLandauGaugeSetting p).isUnit_averageInverseSq ha
  have hR := isShiftReading_univ (ι := Fin 4) fun m ↦ (P.chainScales n m).cellNum (n + 1)
  exact ⟨h.covariantDeriv.ringInverse_constraintLaplacian hR h.siteAverage hΔ fun x _ ↦ hΔs x.1,
    h.covariantDeriv.landauProjection hR h.siteAverage hΔ (fun x _ ↦ hΔs x.1) hM
      fun x _ ↦ hMs x.1,
    h.covariantDeriv.landauOperator hR h.siteAverage hΔ (fun x _ ↦ hΔs x.1) hM
      (fun x _ ↦ hMs x.1) h.hessian h.layerAverage _⟩

/-- **Transfer along the germ at the zero field**: two families of maps which agree at the gauge
fields with transports in `G` have the same germ of bare families at `z = 0`, where these conditions
hold (`SequenceOperators.eventually_hasTransportsIn_expField`).  The agreement may use further
conditions which hold near `z = 0`. -/
theorem bareMapFamily_eventuallyEq_of_hasTransportsIn {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {n m j : ℕ} (hj : j ≤ n)
    {A B : Config N (P.levelSize n m 0) → V →ₗ[ℝ] W}
    (h : ∀ᶠ z in 𝓝 0, LatticeKappa.IsGField G (expField h𝔤 1 z).toConfig →
      HasTransportsIn G (P.levelSeq n m j hj) (Average.InBall P.r) Average.logU
        (expField h𝔤 1 z).toConfig → A (expField h𝔤 1 z).toConfig = B (expField h𝔤 1 z).toConfig) :
    bareMapFamily h𝔤 A =ᶠ[𝓝 0] bareMapFamily h𝔤 B := by
  filter_upwards [h, eventually_hasTransportsIn_expField h𝔤 P.isLogRadius (P.levelSeq n m j hj)]
    with z hz hT
  exact congrArg LinearMap.toContinuousLinearMap (hz (GField.isGField_toConfig _) hT)

/-- **The family of `G'(e^{iz}) = Δ'_𝖺(e^{iz})⁻¹`** of the old sequence of the level `j` on the
torus (Core `def:operators`(ii), Supplement `S-eq:vertex-symbols`). -/
theorem exists_isBlochFibreFamilyAlong_bareLevelGp (n j : ℕ) (hj : j ≤ n) :
    ∃ s : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ,
      IsBlochFibreFamilyAlong atTop (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Site (P.levelSize n m 0)))
        (fun m ↦ cellForm (Site (P.levelSize n m 0)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelSiteRep n m (.id _) 0)
        (fun m ↦ P.levelSiteRep n m (.id _) 0)
        (fun m _ ↦ bareMapFamily h𝔤 fun U : Config N (P.levelSize n m 0) ↦
          compressL2 h𝔤 ((Gp (P.levelSeq n m j hj) h𝔤 (Average.InBall P.r) Average.logU U 1
            Set.univ).restrictScalars ℝ)) s := by
  obtain ⟨_, _, _, _, h⟩ := P.exists_landauVertexFamilies n j hj
  refine ⟨_, (h.landauOperators.1.const_smul
    ((P.chainScales n 0).spacing 0 ^ 2)).congr_of_eventuallyEq
      (.of_forall fun _ _ ↦ (LinearMap.continuous_of_finiteDimensional _).continuousAt)
      (.of_forall fun m _ ↦ ?_)⟩
  rw [P.chainScales_spacing_eq n 0 m 0]
  exact ((P.bareMapFamily_eventuallyEq_of_hasTransportsIn hj
    (.of_forall fun _ ↦ P.compressL2_Gp_levelSeq hj)).trans
      (.of_eq (bareMapFamily_smul _ _ _)))

/-- **The family of the projection `R(e^{iz})`** of the old sequence of the level `j` on the torus
(Core `def:operators`(iii), Supplement `S-eq:vertex-symbols`). -/
theorem exists_isBlochFibreFamilyAlong_bareLevelRs (n j : ℕ) (hj : j ≤ n) :
    ∃ s : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ,
      IsBlochFibreFamilyAlong atTop (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Site (P.levelSize n m 0)))
        (fun m ↦ cellForm (Site (P.levelSize n m 0)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelSiteRep n m (.id _) 0)
        (fun m ↦ P.levelSiteRep n m (.id _) 0)
        (fun m _ ↦ bareMapFamily h𝔤 fun U : Config N (P.levelSize n m 0) ↦
          compressL2 h𝔤 ((Rs (P.levelSeq n m j hj) h𝔤 (Average.InBall P.r) Average.logU U 1
            Set.univ).restrictScalars ℝ)) s := by
  obtain ⟨_, _, _, _, h⟩ := P.exists_landauVertexFamilies n j hj
  exact ⟨_, h.landauOperators.2.1.congr_of_eventuallyEq
    (.of_forall fun _ _ ↦ (LinearMap.continuous_of_finiteDimensional _).continuousAt)
    (.of_forall fun m _ ↦ (P.bareMapFamily_eventuallyEq_of_hasTransportsIn hj
      (.of_forall fun _ ↦ P.compressL2_Rs_levelSeq hj)))⟩

/-- **The family of `Δ_𝖺(e^{iz}) = 𝐇 + D R D^* + Q^*𝖺Q`** of the old sequence of the level `j` on
the torus (Core `def:operators`(iv), Supplement `S-eq:vertex-symbols`), the `1`-forms read through
the currying. -/
theorem hasFineBondBlochFibres_bareLevelDeltaA (n j : ℕ) (hj : j ≤ n) :
    P.HasFineBondBlochFibres n fun m ↦
      bareMapFamily h𝔤 fun U : Config N (P.levelSize n m 0) ↦
        compressL2 h𝔤 (((curryF (P.levelSize n m 0)).symm.conj
          (DeltaA (P.levelSeq n m j hj) h𝔤 (Average.InBall P.r) Average.logU U 1 Set.univ
            (aC_ne _))).restrictScalars ℝ) := by
  obtain ⟨_, _, _, _, h⟩ := P.exists_landauVertexFamilies n j hj
  refine HasFineBondBlochFamilyOn.congr ⟨_, h.landauOperators.2.2.const_smul
    ((P.chainScales n 0).spacing 0 ^ 2)⁻¹⟩ (.of_forall fun m ↦ ?_)
  rw [P.chainScales_spacing_eq n 0 m 0]
  exact ((P.bareMapFamily_eventuallyEq_of_hasTransportsIn hj
    ((eventually_preservesLie_Qseq_expField h𝔤 P.isLogRadius (P.levelSeq n m j hj) fun _ hi ↦
      (P.chainScales n m).four_mul_blockRadius_add_four_le_nn hi).mono fun _ hQ hV hT ↦
        P.compressL2_DeltaA_levelSeq hj hV hT hQ)).trans (.of_eq (bareMapFamily_smul _ _ _))).symm

end CoreLean.WilsonLoop.ZeroCouplingSetting
