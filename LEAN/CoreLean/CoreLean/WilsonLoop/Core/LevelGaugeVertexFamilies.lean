module

public import CoreLean.WilsonLoop.Core.LandauLogCoordinates
public import CoreLean.WilsonLoop.Core.LevelCosetCovariance
public import CoreLean.WilsonLoop.Core.LevelLogTaylorSymbols
public import CoreLean.WilsonLoop.Core.LevelTopSplitIntegrand
public import CoreLean.WilsonLoop.Core.TowerPropagatorSymbol
public import CoreLean.WilsonLoop.Core.TowerStencilVertices
public import CoreLean.WilsonLoop.Core.VertexFamilyAdjoint
public import CoreLean.WilsonLoop.Core.VertexChainRule
public import CoreLean.WilsonLoop.Core.VertexFamilyConst

/-!
# The coarse gauge action of a level along the chain is a vertex family

Supplement `S-prop:top-level` (b)–(d), `S-eq:top-vertices`, `S-lem:top-taylor`; `S-sec:symbols`,
"Symbols".  Along the configuration `U(B)` in the Landau gauge of the top level of the chain
(`chainLandauConfig`), the coarse gauge action `D̄_j(U(B))` of the level `j ≤ n + 1` and its
transpose are families of the fields `B` of the top lattice (`levelGaugeActionFamily`,
`levelAdjointGaugeActionFamily`).  They are vertex families (`IsVertexFamilyAlong`) on the tori of
the chain (`IsVertexFamilyAlong.of_chainConfigFamily`): they complexify the translations of the
forms of the level, `D̄_j` is covariant at every configuration, analytic along `U(B)`
(`analyticAt_chainLevelGaugeAction_apply`), with the symbol `σ(p')` of the gradient of the level at
`U = 1` (`levelGaugeSymbol`); the symbols of the vertices of `D̄_j`
(`eventually_exists_hasVertexSymbolsAlong_levelGaugeActionFamily`) are those of the chain rule
along the logarithms of `U(B)` and of its averages `M^j(U(B))`, and those of the transpose follow
by the adjoint rule (`IsVertexFamilyAlong.adjoint`).

By the rules of the vertex families, the Laplacian of the cosets `Γ₀(U(B)) = D̄_jᵀ D̄_j + P₀`
(`levelLaplacianFamily`) is a vertex family
(`eventually_exists_isVertexFamilyAlong_levelLaplacianFamily`), one of the three families of the
split of the top level.

## Main definitions

* `ZeroCouplingSetting.levelGaugeActionFamily`, `ZeroCouplingSetting.levelAdjointGaugeActionFamily`:
  `B ↦ D̄_j(U(B))` and `B ↦ D̄_j(U(B))ᵀ`.

## Main statements

* `ZeroCouplingSetting.eventually_exists_isVertexFamilyAlong_levelGaugeActionFamily`,
  `ZeroCouplingSetting.eventually_exists_isVertexFamilyAlong_levelAdjointGaugeActionFamily`: they
  are vertex families on the tori of the chain.
* `ZeroCouplingSetting.eventually_exists_isVertexFamilyAlong_levelLaplacianFamily`: so is the
  Laplacian of the cosets, with the symbol `σ^* σ` at `0`.

## The symbols of the vertices

* `ZeroCouplingSetting.eventually_exists_hasVertexSymbolsAlong_levelGaugeActionFamily_zero`: the
  symbols of the vertices of `D̄_0(U(B))`, by the chain rule along the logarithm of `U(B)`.
* `ZeroCouplingSetting.eventually_exists_hasVertexSymbolsAlong_levelGaugeActionFamily_succ`: those
  of `D̄_{j+1}(U(B)) = L^{-(j+1)} D_{M^{j+1}(U(B))}(1)`, by the chain rule along the logarithm of
  `M^{j+1}(U(B))`.
* `ZeroCouplingSetting.eventually_exists_hasVertexSymbolsAlong_levelGaugeActionFamily`: those of
  `D̄_j(U(B))` for every level.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-prop:top-level` (b)–(d), `S-eq:top-vertices`,
  `S-lem:top-taylor`, `S-sec:symbols` ("Cosets", "Symbols").
-/

@[expose] public section

open Filter Representation
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction LinearMap.ModuleTopology

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- The real form `PiLp 2 (D → 𝔤)` of the `𝔤^c`-valued functions on `D`. -/
local notation "cellForm" D =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

/-- The complexified Lie algebra `𝔤^c`, the values of the complex fields. -/
local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace

/-! ### The families -/

/-- **The family of the coarse gauge action of the level `j`** (Supplement `S-prop:top-level` (d),
the operator `D̄_V` at `V = M^k(U(τ))`; `S-sec:symbols`, "Symbols"): `B ↦ D̄_j(U(B))`, along the
configuration `U(B)` in the Landau gauge (`chainLandauConfig`). -/
abbrev levelGaugeActionFamily (n m j : ℕ) :
    (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) →
      LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m j)) →L[ℝ]
        LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) :=
  configFamily (P.chainLandauConfig n m) (P.chainLevelGaugeAction n m · j)

/-- **The family of the transpose of the coarse gauge action of the level `j`** (Supplement
`S-prop:top-level` (d), `S-sec:symbols`, "Symbols"): `B ↦ D̄_j(U(B))ᵀ`. -/
abbrev levelAdjointGaugeActionFamily (n m j : ℕ) :
    (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) →
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) →L[ℝ]
        LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m j)) :=
  configFamily (P.chainLandauConfig n m) fun U ↦ (P.chainLevelGaugeAction n m U j).adjoint

/-! ### The symbols of the vertices -/

/-- **The vertices of `D̄_0(U(B))` have symbols along the chain** (Supplement `S-prop:top-level`
(b)–(d), `S-eq:top-vertices`; `S-sec:symbols`, "Symbols"): at the level `0` the coarse gauge
action is the covariant derivative `D_{U(B)}` of the fine lattice (`levelGaugeAction_zero`), and
near `B = 0` on the large tori `D_{U(B)} = G(Φ(B))` for the logarithm `Φ(B)` of `U(B)`
(`eventually_nhds_towerConfig_chainLandauConfig_eq_expField`) and the bond-local stencil
`G(z) = D_{e^{iz}}`, whose vertices at the Bloch waves of the top lattice have symbols
(`hasStencilBlochVertexSymbolsAlong_bareCovariantDerivativeFamily`); the chain rule
(`hasVertexSymbolsAlong_chainConfigFamily`) gives the symbols from those of the Taylor coefficients
of `Φ` (`eventually_exists_hasTaylorSymbolsAlong_chainLogField`). -/
theorem eventually_exists_hasVertexSymbolsAlong_levelGaugeActionFamily_zero
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n : ℕ,
      ∃ s₁ s₁' s₂, HasVertexSymbolsAlong atTop (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Site (P.levelSize n m 0)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fun m _ ↦ P.levelGaugeActionFamily n m 0) s₁ s₁' s₂ := by
  filter_upwards [eventually_exists_hasTaylorSymbolsAlong_chainLogField] with P hT n
  obtain ⟨φ₁, φ₁', φ₂, hT⟩ := hT n
  have e (m : ℕ) : P.levelGaugeActionFamily n m 0 = configFamily (P.chainLandauConfig n m)
      fun U ↦ covariantDerivative G.lieInput_of_compactSpace 1 (P.towerConfig n m U) :=
    congrArg (configFamily _) (funext fun _ ↦ levelGaugeAction_zero ..)
  simp only [e]
  exact ⟨_, _, _, P.hasVertexSymbolsAlong_chainConfigFamily hT
    (P.hasStencilBlochVertexSymbolsAlong_bareCovariantDerivativeFamily n 0
      (Nat.zero_le _)).hasBlochVertexSymbolsAlong
    fun _ ↦ (isBondLocalStencil_bareCovariantDerivativeFamily _ _).contDiffAt
      fun r d' d ↦ contDiffAt_covariantDerivativeCoeff _ r d' d⟩

/-- **The vertices of `D̄_{j+1}(U(B))` have symbols along the chain** (Supplement
`S-prop:top-level` (b)–(d), `S-eq:top-vertices`, with the Taylor coefficients `B_{k,1}`, `B_{k,2}`
of `S-lem:top-taylor` (i); `S-sec:symbols`, "Symbols"): the levels `j + 1 ≤ n + 1` above the fine
lattice.  The coarse gauge action is `D̄_{j+1}(U) = L^{-(j+1)} D_{M^{j+1}(U)}(1)`
(`chainLevelGaugeAction_eq_smul`), and near `B = 0` on every torus
`M^{j+1}(U(B)) = e^{iΦ_{j+1}(B)}` for the logarithm `Φ_{j+1}` of the averaged configuration
(`eventually_chainLevelConfig_eq_expField`), so that `D̄_{j+1}(U(B)) = L^{-(j+1)} G(Φ_{j+1}(B))`
for the bond-local stencil `G(z) = D_{e^{iz}}` of `T^{(j+1)}`, whose vertices at the Bloch waves of
the top lattice have symbols
(`hasStencilBlochVertexSymbolsAlong_bareCovariantDerivativeFamily`).  The chain rule
(`hasVertexSymbolsAlong_chainLevelConfigFamily`) gives the symbols from those of the Taylor
coefficients of `Φ_{j+1}` (`eventually_exists_hasTaylorSymbolsAlong_chainLevelLogField`), and the
constant `L^{-(j+1)}` multiplies them (`HasVertexSymbolsAlong.const_smul`). -/
theorem eventually_exists_hasVertexSymbolsAlong_levelGaugeActionFamily_succ
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n j : ℕ, ∀ hj : j + 1 ≤ n + 1,
      ∃ s₁ s₁' s₂, HasVertexSymbolsAlong atTop (fun m ↦ P.towerChart n m (j + 1) hj)
        (fun m ↦ P.towerBondChart n m (j + 1) hj)
        (fun m ↦ cellForm (Site (P.levelSize n m (j + 1))))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m (j + 1))))
        (fun m _ ↦ P.levelGaugeActionFamily n m (j + 1)) s₁ s₁' s₂ := by
  filter_upwards [eventually_exists_hasTaylorSymbolsAlong_chainLevelLogField] with P hT n j hj
  obtain ⟨φ₁, φ₁', φ₂, hT⟩ := hT n (j + 1) hj
  have e (m : ℕ) : P.levelGaugeActionFamily n m (j + 1) = fun B ↦ ((L : ℝ) ^ (j + 1))⁻¹ •
      configFamily (P.chainLandauConfig n m) (fun U ↦ covariantDerivative
        G.lieInput_of_compactSpace 1 (P.chainLevelConfig n m U (j + 1))) B := by
    funext B
    simp only [levelGaugeActionFamily, configFamily, chainLevelGaugeAction_eq_smul, map_smul]
  simp only [e]
  exact ⟨_, _, _, (P.hasVertexSymbolsAlong_chainLevelConfigFamily hj hT
    (P.hasStencilBlochVertexSymbolsAlong_bareCovariantDerivativeFamily n (j + 1)
      hj).hasBlochVertexSymbolsAlong
    fun _ ↦ (isBondLocalStencil_bareCovariantDerivativeFamily _ _).contDiffAt
      fun r d' d ↦ contDiffAt_covariantDerivativeCoeff _ r d' d).const_smul _⟩

/-- **The vertices of `D̄_j(U(B))` have symbols along the chain** (Supplement `S-prop:top-level`
(b)–(d), `S-eq:top-vertices`, with the Taylor coefficients of `S-lem:top-taylor` (i);
`S-sec:symbols`, "Symbols"): in the regime, for every step `n + 1` and level `j ≤ n + 1`, the
vertices of first and second order of `B ↦ D̄_j(U(B))` at the plane waves of the labels have
fibres on the cells of `T^{(n+1)}` which are, on the tori of the chain of large side, functions of
the momenta alone, periodic and continuous off their singular points (`HasVertexSymbolsAlong`).
Those of the transpose follow by the adjoint rule
(`eventually_exists_isVertexFamilyAlong_levelAdjointGaugeActionFamily`).  The level `0` is
`eventually_exists_hasVertexSymbolsAlong_levelGaugeActionFamily_zero`, the others
`eventually_exists_hasVertexSymbolsAlong_levelGaugeActionFamily_succ`. -/
theorem eventually_exists_hasVertexSymbolsAlong_levelGaugeActionFamily
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n + 1,
      ∃ s₁ s₁' s₂, HasVertexSymbolsAlong atTop (fun m ↦ P.towerChart n m j hj)
        (fun m ↦ P.towerBondChart n m j hj) (fun m ↦ cellForm (Site (P.levelSize n m j)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m j)))
        (fun m _ ↦ P.levelGaugeActionFamily n m j) s₁ s₁' s₂ := by
  filter_upwards [eventually_exists_hasVertexSymbolsAlong_levelGaugeActionFamily_zero,
    eventually_exists_hasVertexSymbolsAlong_levelGaugeActionFamily_succ] with P h0 hs n j hj
  rcases j with _ | j
  · exact h0 n
  · exact hs n j hj

/-! ### The vertex families -/

/-- **`D̄_j(U(B))` is a vertex family along the chain** (Supplement `S-sec:symbols`, "Symbols";
`S-prop:top-level` (d)): its symbol at `0` is the symbol `σ(p')` of the gradient of the level
(`levelGaugeSymbol`, `hasFibreSymbol_chainLevelGaugeAction_one`); it is analytic at `0`
(`analyticAt_chainLevelGaugeAction_apply`), covariant near `0` since `D̄_j` is covariant at every
configuration (`isTranslationCovariant_chainLevelGaugeAction`), and its vertices have symbols
(`eventually_exists_hasVertexSymbolsAlong_levelGaugeActionFamily`;
`IsVertexFamilyAlong.of_chainConfigFamily`). -/
theorem eventually_exists_isVertexFamilyAlong_levelGaugeActionFamily [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n + 1,
      ∃ s : VertexSymbols (LieSpace G.lieInput_of_compactSpace) (Fin 4 → Fin (L ^ (n + 1 - j))) 𝔤ᶜ
          (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) 𝔤ᶜ,
        s.f₀ = P.levelGaugeSymbol n j ∧
        IsVertexFamilyAlong atTop (fun m ↦ P.towerChart n m j hj)
          (fun m ↦ P.towerBondChart n m j hj) (fun m ↦ cellForm (Site (P.levelSize n m j)))
          (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m j)))
          (fun m ↦ siteTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
          (fun m ↦ bondTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
          (fun m _ ↦ P.levelGaugeActionFamily n m j) s := by
  filter_upwards [eventually_chainLandauConfig_translation,
    eventually_exists_hasVertexSymbolsAlong_levelGaugeActionFamily] with P hτ hvert n j hj
  obtain ⟨s₁, s₁', s₂, hv⟩ := hvert n j hj
  exact ⟨⟨P.levelGaugeSymbol n j, s₁, s₁', s₂⟩, rfl, .of_chainConfigFamily (hτ n)
    (fun _ ↦ isComplexification_siteTranslationRep _ _)
    (fun _ ↦ isComplexification_bondTranslationRep _ _)
    (fun _ _ ↦ P.isTranslationCovariant_chainLevelGaugeAction (AddMonoidHom.id _) hj)
    (fun m _ ↦ analyticAt_chainLevelGaugeAction_apply (P.analyticAt_chainLandauConfig n m)
      (P.chainLandauConfig_zero n m) hj)
    ((P.hasFibreSymbol_chainLevelGaugeAction_one n j hj).isTorusSymbolAlong
      (fun ℓ hℓ p ↦ P.levelGaugeSymbol_add_of_mem_cubicLattice n j p hℓ)
      (P.continuous_levelGaugeSymbol n j).continuousOn) hv⟩

/-- **`D̄_j(U(B))ᵀ` is a vertex family along the chain** (Supplement `S-sec:symbols`, "Symbols";
`S-prop:top-level` (d)), with the symbol `σ(p')^*` at `0`: the transposes of the vertex family
`D̄_j(U(B))` (`eventually_exists_isVertexFamilyAlong_levelGaugeActionFamily`), the translations
being unitary (`IsVertexFamilyAlong.adjoint`). -/
theorem eventually_exists_isVertexFamilyAlong_levelAdjointGaugeActionFamily
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n + 1,
      ∃ s : VertexSymbols (LieSpace G.lieInput_of_compactSpace)
          (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) 𝔤ᶜ (Fin 4 → Fin (L ^ (n + 1 - j))) 𝔤ᶜ,
        s.f₀ = (fun p ↦ (cellForm (Fin 4 → Fin (L ^ (n + 1 - j)))).adjoint
          (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))))) (P.levelGaugeSymbol n j p)) ∧
        IsVertexFamilyAlong atTop (fun m ↦ P.towerBondChart n m j hj)
          (fun m ↦ P.towerChart n m j hj) (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m j)))
          (fun m ↦ cellForm (Site (P.levelSize n m j)))
          (fun m ↦ bondTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
          (fun m ↦ siteTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
          (fun m _ ↦ P.levelAdjointGaugeActionFamily n m j) s := by
  filter_upwards [eventually_exists_isVertexFamilyAlong_levelGaugeActionFamily] with P hD n j hj
  obtain ⟨s, hs, hv⟩ := hD n j hj
  refine ⟨_, funext fun p ↦ ?_, hv.adjoint⟩
  rw [VertexSymbols.adjoint_f₀, hs]

/-- **The Laplacian of the cosets `Γ₀(U(B)) = D̄_jᵀ D̄_j + P₀` is a vertex family along the
chain** (Supplement `S-prop:top-level` (d), `S-sec:symbols`, "Symbols"), with the symbol
`σ(p')^* σ(p')` at `0` (`levelLaplacianSymbol`): `D̄_j(U(B))` and its transpose are vertex families
(`eventually_exists_isVertexFamilyAlong_levelGaugeActionFamily`,
`eventually_exists_isVertexFamilyAlong_levelAdjointGaugeActionFamily`), so is their composite
(`IsVertexFamilyAlong.comp`), and the projection `P₀` onto the coset `ℤp` keeps the symbols
(`IsVertexFamilyAlong.add_realBlochProj`). -/
theorem eventually_exists_isVertexFamilyAlong_levelLaplacianFamily [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n + 1,
      ∃ s : VertexSymbols (LieSpace G.lieInput_of_compactSpace) (Fin 4 → Fin (L ^ (n + 1 - j))) 𝔤ᶜ
          (Fin 4 → Fin (L ^ (n + 1 - j))) 𝔤ᶜ,
        s.f₀ = P.levelLaplacianSymbol n j ∧
        IsVertexFamilyAlong atTop (fun m ↦ P.towerChart n m j hj)
          (fun m ↦ P.towerChart n m j hj) (fun m ↦ cellForm (Site (P.levelSize n m j)))
          (fun m ↦ cellForm (Site (P.levelSize n m j)))
          (fun m ↦ siteTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
          (fun m ↦ siteTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
          (fun m q ↦ P.levelLaplacianFamily n m q j) s := by
  filter_upwards [eventually_exists_isVertexFamilyAlong_levelGaugeActionFamily,
    eventually_exists_isVertexFamilyAlong_levelAdjointGaugeActionFamily] with P hD hDa n j hj
  obtain ⟨s, hs, hv⟩ := hD n j hj
  obtain ⟨t, ht, hvt⟩ := hDa n j hj
  refine ⟨t.comp s, funext fun p ↦ ?_, ?_⟩
  · rw [VertexSymbols.comp_f₀, hs, ht]
    rfl
  convert (hvt.comp (U' := 𝔤ᶜ) hv).add_realBlochProj using 1
  funext m q b
  refine ContinuousLinearMap.coe_injective ?_
  simp only [levelLaplacianFamily, cosetLevelLaplacian, levelSiteRep_id, coe_configFamily,
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.coe_toContinuousLinearMap]

end ZeroCouplingSetting

end CoreLean.WilsonLoop
