module

public import CoreLean.WilsonLoop.Core.LevelGaugeVertexFamilies
public import CoreLean.WilsonLoop.Core.TowerFeynmanSymbol
public import CoreLean.WilsonLoop.Core.TowerRangeProjSymbol
public import CoreLean.WilsonLoop.Core.TowerStencilVertices

/-!
# The projection and the Feynman operator of the cosets are vertex families

Supplement `S-eq:two-brackets`, `S-prop:top-level` (a), (d), `S-lem:top-taylor`, `S-sec:symbols`
("The operators", "Cosets", "Symbols"): along the configuration `U(B)` in the Landau gauge of the
top level of the chain, the projection of the cosets `Q = D̄_j Γ₀⁻¹ D̄_jᵀ` of the level
`j ≤ n + 1` (`levelRangeProjFamily`) and the Feynman operator of the cosets on the fine lattice

`Δ̃ = (1 - Π̃)ᵀ 𝐇 (1 - Π̃) + D Dᵀ + Q₀`, `Π̃ = D Γ̃⁻¹ Dᵀ`

(`chainCosetFeynmanFamily`) are vertex families along the chain (`IsVertexFamilyAlong`).  At the
fine level `j = 0` the coarse gauge action is the covariant derivative, `D̄_0 = D_U`
(`chainLevelGaugeAction_zero`), and the projection of the cosets is `Π̃`
(`cosetLevelRangeProj_zero`), so `Δ̃` is built by the rules of the vertex families from the
families of `D̄_0`, `D̄_0ᵀ`, `Π̃` and of the Hessian `𝐇(U(B))` of the fine lattice
(`chainHessianFamily`): `1 - Π̃` is symmetric, and `Q₀` keeps the symbols
(`IsVertexFamilyAlong.add_realBlochProj`).  The symbols at `0` are those of the operators at
`U = 1`: the orthogonal projection `R(p')` onto the range of the symbol `σ(p')` of the gradient
(`levelRangeProjSymbol`) and the Laplacian `F(p')` of the components (`levelFeynmanSymbol`).

## Main definitions

* `ZeroCouplingSetting.levelRangeProjFamily`: `B ↦ Q(U(B))`.
* `ZeroCouplingSetting.chainHessianFamily`: `B ↦ 𝐇(U(B))` on the fine lattice.
* `ZeroCouplingSetting.chainCosetFeynmanFamily`: `B ↦ Δ̃(U(B))`.

## Main statements

* `ZeroCouplingSetting.chainLevelGaugeAction_zero`, `ZeroCouplingSetting.cosetLevelRangeProj_zero`:
  the coarse gauge action and the projection of the cosets of the level `0`.
* `ZeroCouplingSetting.levelRangeProjFamily_eq_comp`,
  `ZeroCouplingSetting.chainCosetFeynmanFamily_eq_comp`: the families as composites.
* `ZeroCouplingSetting.eventually_exists_isVertexFamilyAlong_chainHessianFamily`: `𝐇(U(B))` is a
  vertex family.
* `ZeroCouplingSetting.eventually_exists_isVertexFamilyAlong_levelRangeProjFamily`,
  `ZeroCouplingSetting.eventually_exists_isVertexFamilyAlong_chainCosetFeynmanFamily`: **the
  projection and the Feynman operator of the cosets are vertex families**, with the symbols
  `R(p')` and `F(p')` at `0`.

## The symbols of the vertices of the Hessian

* `ZeroCouplingSetting.eventually_exists_hasVertexSymbolsAlong_chainHessianFamily`: the symbols of
  the vertices of `𝐇(U(B))`, by the chain rule along the logarithm of `U(B)`
  (`hasVertexSymbolsAlong_chainConfigFamily`), from the symbols of the Taylor coefficients of the
  logarithm (`eventually_exists_hasTaylorCellSymbolsAlong_chainLogField`, sorried).

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-eq:two-brackets`, `S-prop:top-level` (a), (d),
  `S-eq:top-vertices`, `S-lem:top-taylor`, `S-sec:symbols` ("The operators", "Cosets", "Symbols").
-/

@[expose] public section

open Filter Representation
open scoped Topology Ring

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

/-! ### The operators of the level `0` -/

section Zero

variable {n m : ℕ} {H : Type*} [AddCommGroup H] [Fintype H]
  (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))) (ψ₀ : AddChar H ℂ)
  (U : Config N (P.chainScales n m).size)

/-- **The coarse gauge action of the level `0` is the covariant derivative** `D_U` of the fine
lattice (`levelGaugeAction_zero`). -/
theorem chainLevelGaugeAction_zero :
    P.chainLevelGaugeAction n m U 0 =
      covariantDerivative G.lieInput_of_compactSpace 1 (P.towerConfig n m U) :=
  levelGaugeAction_zero ..

/-- **The projection of the cosets of the level `0` is the projection of the cosets `Π̃`** of the
fine lattice (`cosetRangeProj`; `chainLevelGaugeAction_zero`). -/
theorem cosetLevelRangeProj_zero :
    P.cosetLevelRangeProj n m θ ψ₀ U 0 = cosetRangeProj G.lieInput_of_compactSpace
      ((P.towerTranslationHom n m 0).comp θ) ψ₀ (P.towerConfig n m U) := by
  rw [cosetLevelRangeProj, cosetLevelLaplacian, chainLevelGaugeAction_zero]
  rfl

end Zero

/-! ### The families -/

/-- **The family of the projection of the cosets of the level `j` at `q`** (Supplement
`S-prop:top-level` (a), the projection `1 - Π_V` onto the range of `D̄_V`): `B ↦ Q(U(B))`
(`cosetLevelRangeProj`). -/
abbrev levelRangeProjFamily (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : ℕ) :
    (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) →
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) →L[ℝ]
        LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) :=
  configFamily (P.chainLandauConfig n m)
    (P.cosetLevelRangeProj n m (AddMonoidHom.id _) (planeWave q) · j)

/-- **The family of the Hessian of the fine lattice** (Supplement `S-sec:symbols`, "The
operators": `𝐇 = Δ(U)`, Core `def:hessian`): `B ↦ 𝐇(U(B))` on the `1`-forms of the fine lattice,
along the configuration `U(B)` in the Landau gauge (`levelHessian`, `chainLandauConfig`). -/
abbrev chainHessianFamily (n m : ℕ) :
    (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) →
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) →L[ℝ]
        LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) :=
  configFamily (P.chainLandauConfig n m) fun U ↦
    levelHessian G.lieInput_of_compactSpace (P.towerConfig n m U)

/-- **The family of the Feynman operator of the cosets at `q`** (Supplement `S-eq:two-brackets`,
`S-sec:symbols`, "Cosets"): `B ↦ Δ̃(U(B))` on the `1`-forms of the fine lattice
(`chainCosetFeynmanOperator`), for the cosets of the plane wave of `q`. -/
abbrev chainCosetFeynmanFamily (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) :
    (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) →
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) →L[ℝ]
        LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) :=
  configFamily (P.chainLandauConfig n m)
    (P.chainCosetFeynmanOperator n m (AddMonoidHom.id _) (planeWave q))

/-- **The family of the projection of the cosets is `B ↦ D̄_j Γ₀⁻¹ D̄_jᵀ`**
(`cosetLevelRangeProj`, `coe_ringInverse_configFamily`). -/
theorem levelRangeProjFamily_eq_comp (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (j : ℕ) (b : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
      LieSpace G.lieInput_of_compactSpace) :
    P.levelRangeProjFamily n m q j b = (P.levelGaugeActionFamily n m j b).comp
      ((Ring.inverse (P.levelLaplacianFamily n m q j b)).comp
        (P.levelAdjointGaugeActionFamily n m j b)) := by
  refine ContinuousLinearMap.coe_injective ?_
  rw [ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
    coe_ringInverse_configFamily]
  rfl

/-- **The family of the Feynman operator of the cosets is
`B ↦ (1 - Π̃) 𝐇 (1 - Π̃) + D Dᵀ + Q₀`** (`cosetFeynmanOperator`), with `Π̃` the projection of the
cosets of the level `0` (`cosetLevelRangeProj_zero`), `(1 - Π̃)ᵀ = 1 - Π̃`
(`isSymmetric_one_sub_cosetRangeProj`), and `D = D̄_0` (`chainLevelGaugeAction_zero`). -/
theorem chainCosetFeynmanFamily_eq_comp (n m : ℕ)
    (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (b : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
      LieSpace G.lieInput_of_compactSpace) :
    P.chainCosetFeynmanFamily n m q b =
      (1 - P.levelRangeProjFamily n m q 0 b).comp
          ((P.chainHessianFamily n m b).comp (1 - P.levelRangeProjFamily n m q 0 b)) +
        (P.levelGaugeActionFamily n m 0 b).comp (P.levelAdjointGaugeActionFamily n m 0 b) +
        LinearMap.toContinuousLinearMap ((bondTranslationRep (P.towerTranslationHom n m 0)
          G.lieInput_of_compactSpace).realBlochProj (planeWave q) ((planeWave q).blochPair 0)) := by
  refine ContinuousLinearMap.coe_injective ?_
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_one, coe_configFamily,
    LinearMap.coe_toContinuousLinearMap, cosetLevelRangeProj_zero, chainLevelGaugeAction_zero,
    AddMonoidHom.comp_id]
  rw [chainCosetFeynmanOperator, cosetFeynmanOperator,
    (isSymmetric_one_sub_cosetRangeProj _ _ _ _).adjoint_eq, AddMonoidHom.comp_id]

/-! ### The symbols of the vertices of the Hessian -/

/-- **The vertices of the Hessian `𝐇(U(B))` of the fine lattice have symbols along the chain**
(Supplement `S-sec:symbols`, "The operators", "Symbols"; `S-eq:top-vertices`, with the Taylor
coefficients of `S-lem:top-taylor` (i)): in the regime, for every step `n + 1`, the vertices of
first and second order of `B ↦ 𝐇(U(B))` (`chainHessianFamily`) at the plane waves of the labels
have fibres on the cells of `T^{(n+1)}` which are, on the tori of the chain of large side,
functions of the momenta alone, periodic and continuous off their singular points
(`HasVertexSymbolsAlong`).

The proof is the chain rule for the symbols of the vertices
(`hasVertexSymbolsAlong_chainConfigFamily`,
`HasBlochVertexSymbolsAlong.hasVertexSymbolsAlong_comp`): near `B = 0` on the large tori,
`𝐇(U(B)) = G(Φ(B))` for the logarithm `Φ(B)` of `U(B)`
(`eventually_nhds_towerConfig_chainLandauConfig_eq_expField`) and the bond-local stencil
`G(z) = 𝐇(e^{iz})` (`Core/HessianBondStencil.lean`), whose vertices at the Bloch waves of the top
lattice have symbols (`hasStencilBlochVertexSymbolsAlong_bareLevelHessianFamily`), and the Taylor
coefficients of `Φ` have symbols (`eventually_exists_hasTaylorSymbolsAlong_chainLogField`; the
values on a cell are `S-lem:top-taylor` (i)–(ii), sorried in
`eventually_exists_hasTaylorCellSymbolsAlong_chainLogField`). -/
theorem eventually_exists_hasVertexSymbolsAlong_chainHessianFamily [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n : ℕ,
      ∃ s₁ s₁' s₂, HasVertexSymbolsAlong atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fun m _ ↦ P.chainHessianFamily n m) s₁ s₁' s₂ := by
  filter_upwards [eventually_exists_hasTaylorSymbolsAlong_chainLogField] with P hT n
  obtain ⟨φ₁, φ₁', φ₂, hT⟩ := hT n
  exact ⟨_, _, _, P.hasVertexSymbolsAlong_chainConfigFamily hT
    (P.hasStencilBlochVertexSymbolsAlong_bareLevelHessianFamily n 0
      (Nat.zero_le _)).hasBlochVertexSymbolsAlong
    fun _ ↦ contDiffAt_bareLevelHessianFamily _ _⟩

/-! ### The vertex families -/

/-- **The Hessian `𝐇(U(B))` of the fine lattice is a vertex family along the chain** (Supplement
`S-sec:symbols`, "Symbols"), with the symbol of `𝐇(1)` at `0`, the symbol of a kernel of finite
range (`exists_hasLimitKernel_levelHessian_one`): `𝐇` is covariant at every configuration
(`isTranslationCovariant_levelHessian`), analytic along `U(B)` (`analyticAt_levelHessian_apply`),
and its vertices have symbols (`eventually_exists_hasVertexSymbolsAlong_chainHessianFamily`;
`IsVertexFamilyAlong.of_chainConfigFamily`). -/
theorem eventually_exists_isVertexFamilyAlong_chainHessianFamily [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n : ℕ,
      ∃ s : VertexSymbols (LieSpace G.lieInput_of_compactSpace)
          (Fin 4 × (Fin 4 → Fin (L ^ (n + 1)))) 𝔤ᶜ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1)))) 𝔤ᶜ,
        IsVertexFamilyAlong atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
          (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
          (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
          (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
          (fun m ↦ bondTranslationRep (P.towerTranslationHom n m 0) G.lieInput_of_compactSpace)
          (fun m ↦ bondTranslationRep (P.towerTranslationHom n m 0) G.lieInput_of_compactSpace)
          (fun m _ ↦ P.chainHessianFamily n m) s := by
  filter_upwards [eventually_chainLandauConfig_translation,
    eventually_exists_hasVertexSymbolsAlong_chainHessianFamily] with P hτ hvert n
  obtain ⟨s₁, s₁', s₂, hv⟩ := hvert n
  obtain ⟨S, κ, hS, hκ⟩ := P.exists_hasLimitKernel_levelHessian_one n
  have hf₀ := (hκ.hasFibreSymbol (P.tendsto_chainScales_cellNum n (n + 1)) hS).isTorusSymbolAlong
    (fun ℓ hℓ p ↦ kernelSymbol_add_of_mem_cubicLattice S κ p hℓ)
    (continuous_kernelSymbol S κ).continuousOn
  exact ⟨⟨kernelSymbol S κ, s₁, s₁', s₂⟩, .of_chainConfigFamily (hτ n)
    (fun _ ↦ isComplexification_bondTranslationRep _ _)
    (fun _ ↦ isComplexification_bondTranslationRep _ _)
    (fun _ _ ↦ (isTranslationCovariant_levelHessian G.lieInput_of_compactSpace _).comp_towerConfig
      (AddMonoidHom.id _))
    (fun m _ ↦ analyticAt_levelHessian_apply _ (P.analyticAt_towerConfig_chainLandauConfig n m))
    (hf₀.congr (fun m _ _ ↦ by rw [RealForm.extendHom_self, towerConfig, Config.cast_one])
      fun _ _ ↦ rfl) hv⟩

/-- **The projection of the cosets `Q(U(B)) = D̄_j Γ₀⁻¹ D̄_jᵀ` is a vertex family along the
chain** (Supplement `S-prop:top-level` (a), (d), `S-sec:symbols`, "Symbols"), with the symbol
`R(p')` at `0` (`levelRangeProjSymbol`,
`isTorusSymbolAlong_blochFibre_extend_cosetLevelRangeProj_one`):
`D̄_j(U(B))`, its transpose and `Γ₀(U(B))` are vertex families
(`Core/LevelGaugeVertexFamilies.lean`), the symbol `σ^* σ` of `Γ₀(1)` is invertible off `p' ≡ 0`
(`isUnit_levelLaplacianSymbol`, `IsVertexFamilyAlong.ringInverse_of_isUnit`), and the composite is a
vertex family (`IsVertexFamilyAlong.comp`). -/
theorem eventually_exists_isVertexFamilyAlong_levelRangeProjFamily [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n + 1,
      ∃ s : VertexSymbols (LieSpace G.lieInput_of_compactSpace)
          (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) 𝔤ᶜ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) 𝔤ᶜ,
        s.f₀ = P.levelRangeProjSymbol n j ∧
        IsVertexFamilyAlong atTop (fun m ↦ P.towerBondChart n m j hj)
          (fun m ↦ P.towerBondChart n m j hj) (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m j)))
          (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m j)))
          (fun m ↦ bondTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
          (fun m ↦ bondTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
          (fun m q ↦ P.levelRangeProjFamily n m q j) s := by
  filter_upwards [eventually_exists_isVertexFamilyAlong_levelGaugeActionFamily,
    eventually_exists_isVertexFamilyAlong_levelAdjointGaugeActionFamily,
    eventually_exists_isVertexFamilyAlong_levelLaplacianFamily] with P hD hDa hΓ n j hj
  obtain ⟨d, -, hvD⟩ := hD n j hj
  obtain ⟨da, -, hvDa⟩ := hDa n j hj
  obtain ⟨g, hg, hvΓ⟩ := hΓ n j hj
  have hvΓi := hvΓ.ringInverse_of_isUnit
    (.of_forall fun m _ ↦ isUnit_chainConfigFamily_zero_iff.2
      (isUnit_cosetLevelLaplacian_one _ _ hj))
    fun p hp ↦ hg ▸ P.isUnit_levelLaplacianSymbol n j hp
  have hv := hvD.comp (U' := 𝔤ᶜ) (hvΓi.comp (U' := 𝔤ᶜ) hvDa)
  simp only [← levelRangeProjFamily_eq_comp] at hv
  exact ⟨_, rfl, hv.withSymbolAtOne (g₀ := P.levelRangeProjSymbol n j) (by
    simpa only [RealForm.extendHom_self] using
      P.isTorusSymbolAlong_blochFibre_extend_cosetLevelRangeProj_one n j hj)⟩

/-- **The Feynman operator of the cosets `Δ̃(U(B)) = (1 - Π̃)ᵀ 𝐇 (1 - Π̃) + D Dᵀ + Q₀` is a vertex
family along the chain** (Supplement `S-eq:two-brackets`, `S-sec:symbols`, "Cosets", "Symbols"),
with the symbol `F(p')` of `Δ̃(1)` at `0` (`levelFeynmanSymbol`,
`isTorusSymbolAlong_blochFibre_extend_chainCosetFeynmanOperator_one`): at the level `0`, `Π̃` is the
projection of the cosets `Q(U(B))` and `D = D̄_0` (`chainCosetFeynmanFamily_eq_comp`), whose
families are vertex families (`eventually_exists_isVertexFamilyAlong_levelRangeProjFamily`,
`eventually_exists_isVertexFamilyAlong_levelGaugeActionFamily`,
`eventually_exists_isVertexFamilyAlong_levelAdjointGaugeActionFamily`), so is the Hessian
(`eventually_exists_isVertexFamilyAlong_chainHessianFamily`), and the composites, sums and the
regularisation `Q₀` keep the vertex families (`IsVertexFamilyAlong.one_sub`,
`IsVertexFamilyAlong.comp`, `IsVertexFamilyAlong.add`, `IsVertexFamilyAlong.add_realBlochProj`). -/
theorem eventually_exists_isVertexFamilyAlong_chainCosetFeynmanFamily [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n : ℕ,
      ∃ s : VertexSymbols (LieSpace G.lieInput_of_compactSpace)
          (Fin 4 × (Fin 4 → Fin (L ^ (n + 1)))) 𝔤ᶜ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1)))) 𝔤ᶜ,
        s.f₀ = P.levelFeynmanSymbol n ∧
        IsVertexFamilyAlong atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
          (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
          (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
          (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
          (fun m ↦ bondTranslationRep (P.towerTranslationHom n m 0) G.lieInput_of_compactSpace)
          (fun m ↦ bondTranslationRep (P.towerTranslationHom n m 0) G.lieInput_of_compactSpace)
          (fun m q ↦ P.chainCosetFeynmanFamily n m q) s := by
  filter_upwards [eventually_exists_isVertexFamilyAlong_chainHessianFamily,
    eventually_exists_isVertexFamilyAlong_levelRangeProjFamily,
    eventually_exists_isVertexFamilyAlong_levelGaugeActionFamily,
    eventually_exists_isVertexFamilyAlong_levelAdjointGaugeActionFamily] with P hH hR hD hDa n
  obtain ⟨h, hvH⟩ := hH n
  obtain ⟨r, -, hvR⟩ := hR n 0 (Nat.zero_le _)
  obtain ⟨d, -, hvD⟩ := hD n 0 (Nat.zero_le _)
  obtain ⟨da, -, hvDa⟩ := hDa n 0 (Nat.zero_le _)
  have hvT := hvR.one_sub
  have hv := ((hvT.comp (U' := 𝔤ᶜ) (hvH.comp (U' := 𝔤ᶜ) hvT)).add
    (hvD.comp (U' := 𝔤ᶜ) hvDa)).add_realBlochProj
  simp only [← chainCosetFeynmanFamily_eq_comp] at hv
  exact ⟨_, rfl, hv.withSymbolAtOne (g₀ := P.levelFeynmanSymbol n) (by
    simpa only [RealForm.extendHom_self] using
      P.isTorusSymbolAlong_blochFibre_extend_chainCosetFeynmanOperator_one n)⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop
