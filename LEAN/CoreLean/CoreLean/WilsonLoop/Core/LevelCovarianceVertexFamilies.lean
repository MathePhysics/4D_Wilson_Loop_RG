module

public import CoreLean.WilsonLoop.Core.LevelAverageVertexFamilies
public import CoreLean.WilsonLoop.Core.LevelFibreIntegrand
public import CoreLean.WilsonLoop.Core.LevelFeynmanVertexFamilies
public import CoreLean.WilsonLoop.Core.LevelSplitFormSymbol
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochComponent

/-!
# The covariance and the ghost operator of the cosets of a level are vertex families

Supplement `S-eq:two-brackets`, `S-prop:top-level` (b)–(d), `S-lem:top-taylor`, `S-sec:symbols`
("Cosets", "Symbols"): along the configuration `U(B)` in the Landau gauge of the top level of the
chain, the covariance of the cosets `S̃_j = Q_j Δ̃⁻¹ Q_jᵀ` (`levelCovarianceFamily`) and the ghost
operator of the cosets `Γ̃_j = D̄_jᵀ S̃_j⁻¹ D̄_j + P₀` (`levelGhostFamily`) of the level `j ≤ n + 1`
are vertex families along the chain (`IsVertexFamilyAlong`), built by the rules of the vertex
families from four families:

* the composite `Q_j(U(B))` of the averages of the levels (`levelAverageFamily`,
  `eventually_exists_isVertexFamilyAlong_levelAverageFamily`);
* the transpose `Q_j(U(B))ᵀ`, by the adjoint rule (`IsVertexFamilyAlong.adjoint`);
* the Feynman operator of the cosets `Δ̃(U(B))` on the fine lattice
  (`eventually_exists_isVertexFamilyAlong_chainCosetFeynmanFamily`);
* the coarse gauge action `D̄_j(U(B))` and its transpose
  (`eventually_exists_isVertexFamilyAlong_levelGaugeActionFamily`).

The inverses `Δ̃⁻¹` and `S̃_j⁻¹` are vertex families by the rule for inverses with the inverse
symbol at `0` (`IsVertexFamilyAlong.ringInverse_of_isUnit`): the symbols at `0` are the symbol
`F(p')` of `Δ̃(1)`, positive definite off `p' ≡ 0` (`levelFeynmanSymbol`), and the symbol `s(p')`
of `S̃_j(1)`, positive definite there too (`exists_isTorusSymbolAlong_cosetLevelCovariance_one`).

## Main statements

* `ZeroCouplingSetting.eventually_exists_isVertexFamilyAlong_levelCovarianceFamily`: **`S̃_j(U(B))`
  is a vertex family**, with a symbol at `0` positive definite off `p' ≡ 0`; its vertices have
  symbols (`eventually_exists_hasVertexSymbolsAlong_cosetLevelCovarianceFamily`).
* `ZeroCouplingSetting.eventually_exists_isVertexFamilyAlong_levelGhostFamily`: **`Γ̃_j(U(B))` is a
  vertex family**, with a symbol at `0` invertible off `p' ≡ 0`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-eq:two-brackets`, `S-prop:top-level` (b)–(d),
  `S-eq:top-vertices`, `S-lem:top-taylor`, `S-sec:symbols` ("Cosets", "Symbols").
-/

@[expose] public section

open Filter Representation
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting

open GaugeGroup MultiscaleAverages
open scoped TowerAction LinearMap.ModuleTopology

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- The real form `PiLp 2 (D → 𝔤)` of the `𝔤^c`-valued functions on `D`. -/
local notation "cellForm" D =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

/-- The complexified Lie algebra `𝔤^c`, the values of the complex fields. -/
local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace

/-! ### The covariance and the ghost operator of the cosets -/

/-- **The family of the covariance of the cosets is `B ↦ Q_j Δ̃⁻¹ Q_jᵀ`**
(`cosetLevelCovariance`, `coe_ringInverse_configFamily`). -/
theorem levelCovarianceFamily_eq_comp (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (j : ℕ) (b : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
      LieSpace G.lieInput_of_compactSpace) :
    P.levelCovarianceFamily n m q j b = (P.levelAverageFamily n m j b).comp
      ((Ring.inverse (P.chainCosetFeynmanFamily n m q b)).comp
        (ContinuousLinearMap.adjoint (P.levelAverageFamily n m j b))) := by
  refine ContinuousLinearMap.coe_injective ?_
  rw [ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
    ← ContinuousLinearMap.adjoint_toLinearMap, coe_ringInverse_configFamily]
  rfl

/-- **The covariance of the cosets `S̃_j(U(B)) = Q_j Δ̃⁻¹ Q_jᵀ` is a vertex family along the
chain** (Supplement `S-eq:two-brackets`, `S-sec:symbols`, "Symbols"), with a symbol at `0`
positive definite off `p' ≡ 0` (`exists_isTorusSymbolAlong_cosetLevelCovariance_one`): the
families of `Q_j(U(B))` and `Δ̃(U(B))` are vertex families
(`eventually_exists_isVertexFamilyAlong_levelAverageFamily`,
`eventually_exists_isVertexFamilyAlong_chainCosetFeynmanFamily`), so are the transpose of the
first (`IsVertexFamilyAlong.adjoint`), the inverse of the second, whose symbol at `0` is positive
definite off `p' ≡ 0` (`isPosDef_levelFeynmanSymbol`, `IsVertexFamilyAlong.ringInverse_of_isUnit`),
and their composite (`IsVertexFamilyAlong.comp`). -/
theorem eventually_exists_isVertexFamilyAlong_levelCovarianceFamily [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n + 1,
      ∃ s : VertexSymbols (LieSpace G.lieInput_of_compactSpace)
          (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) 𝔤ᶜ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) 𝔤ᶜ,
        (∀ p, 0 < momentumDist p →
          (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))))).IsPosDef (s.f₀ p)) ∧
        IsVertexFamilyAlong atTop (fun m ↦ P.towerBondChart n m j hj)
          (fun m ↦ P.towerBondChart n m j hj) (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m j)))
          (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m j)))
          (fun m ↦ bondTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
          (fun m ↦ bondTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
          (fun m q ↦ P.levelCovarianceFamily n m q j) s := by
  filter_upwards [eventually_exists_isVertexFamilyAlong_levelAverageFamily,
    eventually_exists_isVertexFamilyAlong_chainCosetFeynmanFamily] with P hQ hF n j hj
  obtain ⟨t, -, hvQ⟩ := hQ n j hj
  obtain ⟨u, hu, hvF⟩ := hF n
  obtain ⟨s, hs, hpos⟩ := P.exists_isTorusSymbolAlong_cosetLevelCovariance_one n j hj
  -- the inverse of the Feynman operator of the cosets
  have hvFi := hvF.ringInverse_of_isUnit
    (.of_forall fun m _ ↦ isUnit_chainConfigFamily_zero_iff.2
      (isUnit_chainCosetFeynmanOperator_one _ _))
    fun p hp ↦ hu ▸ P.isUnit_levelFeynmanSymbol n hp
  have hvQt := hvQ.adjoint
  have hv := hvQ.comp (U' := 𝔤ᶜ) (hvFi.comp (U' := 𝔤ᶜ) hvQt)
  simp only [← levelCovarianceFamily_eq_comp] at hv
  exact ⟨_, fun p hp ↦ by rw [VertexSymbols.withSymbolZero_f₀]; exact hpos p hp,
    hv.withSymbolAtOne (g₀ := s) (by simpa only [RealForm.extendHom_self])⟩

/-- **The vertices of the covariance of the cosets `S̃_j(U(B))` have symbols along the chain**
(Supplement `S-eq:two-brackets`, `S-prop:top-level` (b), `S-sec:symbols`, "Symbols"): the vertex
part of `eventually_exists_isVertexFamilyAlong_levelCovarianceFamily`. -/
theorem eventually_exists_hasVertexSymbolsAlong_cosetLevelCovarianceFamily
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n + 1,
      ∃ s₁ s₁' s₂, HasVertexSymbolsAlong atTop (fun m ↦ P.towerBondChart n m j hj)
        (fun m ↦ P.towerBondChart n m j hj) (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m j)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m j)))
        (fun m q ↦ P.levelCovarianceFamily n m q j) s₁ s₁' s₂ := by
  filter_upwards [eventually_exists_isVertexFamilyAlong_levelCovarianceFamily] with P h n j hj
  obtain ⟨s, -, hv⟩ := h n j hj
  exact ⟨_, _, _, hv.hasVertexSymbols⟩

/-- **The family of the ghost operator of the cosets is `B ↦ D̄_jᵀ S̃_j⁻¹ D̄_j + P₀`**
(`cosetLevelGhostOperator`, `coe_ringInverse_configFamily`). -/
theorem levelGhostFamily_eq_comp (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (j : ℕ) (b : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
      LieSpace G.lieInput_of_compactSpace) :
    P.levelGhostFamily n m q j b = (P.levelAdjointGaugeActionFamily n m j b).comp
      ((Ring.inverse (P.levelCovarianceFamily n m q j b)).comp (P.levelGaugeActionFamily n m j b)) +
      LinearMap.toContinuousLinearMap ((siteTranslationRep (P.towerTranslationHom n m j)
        G.lieInput_of_compactSpace).realBlochProj (planeWave q) ((planeWave q).blochPair 0)) := by
  refine ContinuousLinearMap.coe_injective ?_
  rw [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearMap.toLinearMap_comp, coe_ringInverse_configFamily]
  simp only [coe_configFamily, cosetLevelGhostOperator, levelSiteRep_id,
    LinearMap.coe_toContinuousLinearMap]

/-- **The ghost operator of the cosets `Γ̃_j(U(B)) = D̄_jᵀ S̃_j⁻¹ D̄_j + P₀` is a vertex family
along the chain** (Supplement `S-eq:two-brackets`, `S-sec:symbols`, "Symbols"), with a symbol at `0`
invertible off `p' ≡ 0`, `σ^* s⁻¹ σ`: `S̃_j(U(B))` is a vertex family whose symbol at `0` is
positive definite there (`eventually_exists_isVertexFamilyAlong_levelCovarianceFamily`), so is its
inverse (`IsVertexFamilyAlong.ringInverse_of_isUnit`), its composite with `D̄_j(U(B))` and the
transpose (`IsVertexFamilyAlong.comp`), and the regularisation `P₀` keeps the symbols
(`IsVertexFamilyAlong.add_realBlochProj`); `σ(p')` is injective at `p' ≢ 0`
(`levelGaugeSymbol_injective`). -/
theorem eventually_exists_isVertexFamilyAlong_levelGhostFamily [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n + 1,
      ∃ s : VertexSymbols (LieSpace G.lieInput_of_compactSpace) (Fin 4 → Fin (L ^ (n + 1 - j))) 𝔤ᶜ
          (Fin 4 → Fin (L ^ (n + 1 - j))) 𝔤ᶜ,
        (∀ p, 0 < momentumDist p → IsUnit (s.f₀ p)) ∧
        IsVertexFamilyAlong atTop (fun m ↦ P.towerChart n m j hj)
          (fun m ↦ P.towerChart n m j hj) (fun m ↦ cellForm (Site (P.levelSize n m j)))
          (fun m ↦ cellForm (Site (P.levelSize n m j)))
          (fun m ↦ siteTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
          (fun m ↦ siteTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
          (fun m q ↦ P.levelGhostFamily n m q j) s := by
  filter_upwards [eventually_exists_isVertexFamilyAlong_levelCovarianceFamily,
    eventually_exists_isVertexFamilyAlong_levelGaugeActionFamily,
    eventually_exists_isVertexFamilyAlong_levelAdjointGaugeActionFamily] with P hS hD hDa n j hj
  obtain ⟨s, hpos, hvS⟩ := hS n j hj
  obtain ⟨d, hd, hvD⟩ := hD n j hj
  obtain ⟨da, hda, hvDa⟩ := hDa n j hj
  have hvSi := hvS.ringInverse_of_isUnit
    (.of_forall fun m _ ↦ isUnit_chainConfigFamily_zero_iff.2
      (isUnit_cosetLevelCovariance_one _ _ hj))
    fun p hp ↦ (hpos p hp).isUnit
  have hv := (hvDa.comp (U' := 𝔤ᶜ) (hvSi.comp (U' := 𝔤ᶜ) hvD)).add_realBlochProj
  simp only [← levelGhostFamily_eq_comp] at hv
  refine ⟨_, fun p hp ↦ ?_, hv⟩
  simp only [VertexSymbols.comp_f₀, VertexSymbols.inverse_f₀, hd, hda]
  exact ((hpos p hp).ringInverse.adjoint_comp_comp (e := cellForm (Fin 4 → Fin (L ^ (n + 1 - j))))
    (P.levelGaugeSymbol_injective n j (momentumDist_pos_iff.1 hp))).isUnit

end ZeroCouplingSetting

end CoreLean.WilsonLoop
