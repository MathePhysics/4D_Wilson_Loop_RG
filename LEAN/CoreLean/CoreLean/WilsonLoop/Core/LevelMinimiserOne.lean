module

public import CoreLean.WilsonLoop.Core.FibreSymbolConstrainedMinimiser
public import CoreLean.WilsonLoop.Core.LevelDeltaAOneSymbol
public import CoreLean.WilsonLoop.Core.LevelLayerAverageSymbols

/-!
# The minimiser of a level at the trivial configuration

The operator `H = G_π Q^* (Q G_π Q^*)⁻¹` of Core `def:landau-operators`(ii) at the pair `(1, 0)`,
where `G_π = Δ_𝖺(1)⁻¹`: the minimiser of the form of `Δ_𝖺(1)` with a given average.  It commutes
with the translations of the top lattice, and has a continuous periodic fibre symbol on the whole
torus.

## Main definitions

* `ZeroCouplingSetting.levelMinimiserOne`: the operator, from the fields on the bonds of the level
  to the fine `1`-forms.

## Main statements

* `ZeroCouplingSetting.exists_hasFibreSymbol_levelMinimiserOne`: its symbol.
* `ZeroCouplingSetting.isIntertwiningMap_levelMinimiserOne`: its covariance.

## References

Core `def:landau-operators`(ii), `def:operators`(iv).  Supplement `S-sec:symbols` ("Symbols"),
`S-eq:g-one-inverse`.
-/

@[expose] public section

open Filter Representation AddAction
open scoped LinearMap.ModuleTopology

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction LevelAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n m j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᶜ" => G.lieCSubmodule h𝔤
local notation "cellForm " D => RealForm.piLp (fun _ : D ↦ LieSpace.realForm h𝔤) 2

variable (n m j) in
/-- **The operator `H` of the level `j` at the trivial configuration** (Core
`def:landau-operators`(ii) at `(1, 0)`): `Δ_𝖺(1)⁻¹ Qᵀ (Q Δ_𝖺(1)⁻¹ Qᵀ)⁻¹`, from the fields on the
bonds of the level to the fine `1`-forms. -/
def levelMinimiserOne (hj : j ≤ n) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) :=
  LinearMap.constrainedMinimiser (P.levelDeltaAOne n m j) (P.levelLayerAverageAt n m j hj 1)

/-- The average `Q(1)` of the old sequence commutes with the translations of the top lattice. -/
theorem isIntertwiningMap_levelLayerAverageAt_one (hj : j ≤ n) :
    (P.levelBondRep n m (.id _) 0).IsIntertwiningMap (P.levelFineBondRep n m j)
      (P.levelLayerAverageAt n m j hj 1) := by
  rw [levelLayerAverageAt_one, levelUnitForm1L2, LieSpace.castForm1L2_symm]
  have h1 := P.isIntertwiningMap_castForm1L2_levelBondRep n m j hj
  have h2 := h1.comp (P.isIntertwiningMap_seqComp_chainLevelStep_one (hj.trans n.le_succ))
  exact h2.smul ((L : ℝ) ^ (2 * j))⁻¹

/-- The average `Q(1)` of the old sequence is onto. -/
theorem surjective_levelLayerAverageAt_one (hj : j ≤ n) :
    Function.Surjective (P.levelLayerAverageAt n m j hj 1) := by
  rw [levelLayerAverageAt_one, LinearMap.coe_smul]
  exact (MulAction.surjective₀ (inv_ne_zero (P.L_pow_pos _).ne')).comp
    ((P.levelUnitForm1L2 n m j hj).symm.surjective.comp
      (P.surjective_seqComp_chainLevelStep_one m (hj.trans n.le_succ)))

/-- **`Q H = 1`** at the trivial configuration. -/
theorem levelLayerAverageAt_one_comp_levelMinimiserOne (hj : j ≤ n) :
    P.levelLayerAverageAt n m j hj 1 ∘ₗ P.levelMinimiserOne n m j hj = LinearMap.id :=
  (P.isPositive_levelDeltaAOne (hj.trans n.le_succ)).comp_constrainedMinimiser
    (P.isUnit_levelDeltaAOne (hj.trans n.le_succ)) (P.surjective_levelLayerAverageAt_one hj)

/-- **`H` commutes with the translations of the top lattice** at the trivial configuration. -/
theorem isIntertwiningMap_levelMinimiserOne (hj : j ≤ n) :
    (P.levelFineBondRep n m j).IsIntertwiningMap (P.levelBondRep n m (.id _) 0)
      (P.levelMinimiserOne n m j hj) := by
  have h1 := isComplexification_bondTranslationRep
    ((P.towerTranslationHom n m 0).comp (AddMonoidHom.id _)) h𝔤
  have h2 := isComplexification_bondTranslationRep (P.levelFineSiteHom n m j) h𝔤
  refine (h2.isIntertwiningMap_extendHom_iff h1).1 ?_
  rw [levelMinimiserOne, RealForm.extendHom_constrainedMinimiser]
  exact (P.isIntertwiningMap_translation_extend_levelDeltaAOne
    (hj.trans n.le_succ)).realFormConstrainedMinimiser
      (h1.isIntertwiningMap_extendHom h2 (P.isIntertwiningMap_levelLayerAverageAt_one hj))
      (RealForm.isUnitary_translation _ _ _) (RealForm.isUnitary_translation _ _ _)

/-- **The symbol of the average `Q(1)` of the old sequence** (Core `def:operators`(i), Supplement
`S-sec:symbols`, "Symbols"), continuous, periodic and onto at every momentum: `L^{-2j}` times that
of the composite of the steps. -/
theorem exists_hasFibreSymbol_surjective_levelLayerAverageAt_one (n j : ℕ) (hj : j ≤ n) :
    ∃ q : EuclideanSpace ℝ (Fin 4) →
        (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → G.lieCSubmodule G.lieInput_of_compactSpace) →ₗ[ℂ]
          (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → G.lieCSubmodule G.lieInput_of_compactSpace),
      Continuous q ∧ MomentumPeriodic q ∧ (∀ p, Function.Surjective (q p)) ∧
      HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.levelBondChart n m j hj)
        (fun m ↦ (cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
          (cellForm (Fin 4 × Site (P.levelFineSize n m j))) (P.levelLayerAverageAt n m j hj 1))
        q := by
  obtain ⟨q', hq', hqc', hqp', hqs'⟩ :=
    P.exists_hasFibreSymbol_seqComp_chainLevelStep_one n j (hj.trans n.le_succ)
  have hL : (((L : ℝ) ^ (2 * j))⁻¹ : ℂ) ≠ 0 := by
    exact_mod_cast inv_ne_zero (P.L_pow_pos (2 * j)).ne'
  refine ⟨fun p ↦ (((L : ℝ) ^ (2 * j))⁻¹ : ℂ) • q' p,
    hqc'.const_smul (((L : ℝ) ^ (2 * j))⁻¹ : ℂ), fun ℓ hℓ p ↦ by simp only [hqp' ℓ hℓ p],
    fun p ↦ (MulAction.surjective₀ hL).comp (hqs' p), ?_⟩
  refine ((P.hasFibreSymbol_smul_levelLayerAverageAt_one hj hq').smul
    (((L : ℝ) ^ (2 * j))⁻¹ : ℂ)).mono fun m hm k ↦ ?_
  refine Eq.trans (congrArg (blochFibre _ _ (planeWave k)) ?_) (hm k)
  beta_reduce
  rw [map_smul, ← Complex.coe_smul, smul_smul, Complex.ofReal_pow,
    inv_mul_cancel₀ (inv_eq_zero.not.1 hL), one_smul]

/-- **The symbol of `H` at the trivial configuration** (Supplement `S-sec:symbols`, "Symbols"),
continuous and periodic on the whole torus. -/
theorem exists_hasFibreSymbol_levelMinimiserOne (n j : ℕ) (hj : j ≤ n) :
    ∃ t : EuclideanSpace ℝ (Fin 4) →
        (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → G.lieCSubmodule G.lieInput_of_compactSpace) →ₗ[ℂ]
          (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → G.lieCSubmodule G.lieInput_of_compactSpace),
      Continuous t ∧ MomentumPeriodic t ∧
      HasFibreSymbol atTop (fun m ↦ P.levelBondChart n m j hj)
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ (cellForm (Fin 4 × Site (P.levelFineSize n m j))).extendHom
          (cellForm (Fin 4 × Site (P.levelSize n m 0))) (P.levelMinimiserOne n m j hj)) t := by
  have ht := hj.trans n.le_succ
  obtain ⟨g, hgc, hgp, hgpos, hg⟩ := P.exists_hasFibreSymbol_levelDeltaAOne n j ht
  obtain ⟨q, hqc, hqp, hqs, hq⟩ :=
    P.exists_hasFibreSymbol_surjective_levelLayerAverageAt_one n j hj
  have hM (p) := ((hgpos p).averageCovariance (e' := cellForm (Fin 4 ×
    (Fin 4 → Fin (L ^ (n + 1 - j))))) (hqs p)).isUnit
  refine ⟨_, hgc.realFormConstrainedMinimiser hqc (fun p ↦ (hgpos p).isUnit) hM,
    fun ℓ hℓ p ↦ by simp only [hgp ℓ hℓ p, hqp ℓ hℓ p], ?_⟩
  simp only [levelMinimiserOne, RealForm.extendHom_constrainedMinimiser]
  refine hg.realFormConstrainedMinimiser (LieSpace.realForm h𝔤) (LieSpace.realForm h𝔤) hq
    (.of_forall fun _ ↦ P.isIntertwiningMap_translation_extend_levelDeltaAOne ht)
    (.of_forall fun m ↦ (isComplexification_bondTranslationRep
      ((P.towerTranslationHom n m 0).comp (AddMonoidHom.id _)) h𝔤).isIntertwiningMap_extendHom
        (isComplexification_bondTranslationRep (P.levelFineSiteHom n m j) h𝔤)
          (P.isIntertwiningMap_levelLayerAverageAt_one hj))
    (.of_forall fun m ↦ ?_) (.of_forall fun m ↦ ?_)
  · rw [← RealForm.extendAlgHom_apply]
    exact (P.isUnit_levelDeltaAOne ht).map _
  · rw [← RealForm.extend_averageCovariance, ← RealForm.extendAlgHom_apply]
    exact ((P.isPositive_levelDeltaAOne (m := m) ht).isUnit_averageCovariance
      (P.isUnit_levelDeltaAOne ht) (P.surjective_levelLayerAverageAt_one hj)).map _

end CoreLean.WilsonLoop.ZeroCouplingSetting
