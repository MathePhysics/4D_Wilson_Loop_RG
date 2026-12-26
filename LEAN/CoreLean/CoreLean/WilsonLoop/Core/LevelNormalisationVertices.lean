module

public import CoreLean.WilsonLoop.Core.ExpFieldChart
public import CoreLean.WilsonLoop.Core.LevelBlockOperators
public import CoreLean.WilsonLoop.Core.LevelFormBlochFamilies
public import CoreLean.WilsonLoop.Core.LevelLogTaylorSymbols
public import CoreLean.WilsonLoop.Core.LevelStarProjectionSymbols
public import CoreLean.WilsonLoop.Core.StarGammaFactor
public import CoreLean.WilsonLoop.Core.UnitCentralMapStencil
public import CoreLean.WilsonLoop.GaugeGroup.LieComplexificationConj

/-!
# The vertices of the operators of the normalisation of a step

Supplement `S-sec:symbols` ("Symbols", `S-eq:vertex-symbols`), for the normalisation `Z^{(j)}` of
the step `j + 1` in the form `-log det (L q) - ½ log det Γ + const` of [WL]
`eq:gaussian-normalisation`: the vertices of the map of the central bonds `B ↦ L q(U(B))` and of
the form `B ↦ Γ(U(B))` along the configuration `U(B)` in the Landau gauge (`levelCentralOperator`,
`levelGammaOperator`) have symbols along the chain, by the chain rule for the symbols of the
vertices (`HasBlochVertexSymbolsAlong.hasVertexSymbolsAlong_comp`) from the symbols of the Taylor
coefficients of the logarithmic coordinates and the symbols of the vertices of the bare maps at the
Bloch waves of the top lattice.

* The map of the central bonds is a function of the averaged configuration `V = M^j(U)` of the
  level `j` alone (`levelCentralOperator_eq_configFamily`): `ν ↦ (L q_c(V) ν(c))_c`
  (`unitCentralMap`, `levelCentralMapAt`), analytic at `V = 1` (`analyticAt_unitCentralMap`), so
  `L q(U(B)) = L q(e^{iΦ_j(B)})` with the logarithm `Φ_j` of `M^j(U(B))`, and the chain rule along
  the averaged configurations (`hasVertexSymbolsAlong_chainLevelConfigFamily`) applies.
* The form `Γ = C^* Δ^{(j)} C` is not a function of `M^j(U)` alone: the form `Δ^{(j)}` of the unit
  lattice reads the pair `(U, J(U))` through the operators `G_1`, `H_1` of the old sequence, which
  depend on all the averages `M^i(U)`, `i ≤ j`, and on the current `J(U)` of the fine
  configuration.  It is a function of the fine configuration (`levelGammaOperator_eq_configFamily`,
  `levelGammaAt`), so the chain rule along the logarithm `Φ` of `U(B)` applies, the bare map
  `z ↦ Γ(e^{iz})` being analytic at `0` on every torus
  (`analyticAt_bareMapFamily_levelGammaAt`).

## Main definitions

* `ZeroCouplingSetting.levelCentralMapAt`, `ZeroCouplingSetting.levelGammaAt`: the map of the
  central bonds at a configuration of `T^{(j)}`, and the form `Γ` at a fine configuration.
* `ZeroCouplingSetting.levelStarProjAt`: the factor `C` of `Γ = Cᵀ M_Δ C`, the `𝔤`-valued
  `1`-forms of the fine lattice read on the star bonds; the factor `M_Δ` is
  `ZeroCouplingSetting.levelFormOperatorAt` (the operator of `Re Δ^{(j)}`, in
  `CoreLean.WilsonLoop.Core.LevelFormOperators`).

## Main statements

* `ZeroCouplingSetting.levelGammaAt_eq_adjoint_comp`: `Γ = Cᵀ M_Δ C` at a fine configuration
  where the average of the data is real, `M_Δ` the operator of `Re Δ`.
* `ZeroCouplingSetting.exists_hasBlochVertexSymbolsAlong_bareLevelCentralMap`: the vertices of the
  bare map `z ↦ L q(e^{iz})` at the Bloch waves have symbols: it is a decimated bond-local stencil.
* `ZeroCouplingSetting.eventually_exists_hasVertexSymbolsAlong_levelCentralOperator`,
  `ZeroCouplingSetting.eventually_exists_hasVertexSymbolsAlong_levelGammaOperator`: **the vertices
  of `L q(U(B))` and of `Γ(U(B))` have symbols along the chain**.
* `ZeroCouplingSetting.levelStarProjAt_translate`: `C` is covariant at the gauge fields
  (`lieFormProj_comp_starRep`, in `CoreLean.WilsonLoop.Core.TranslatedDataOperators`).
* `ZeroCouplingSetting.analyticAt_bareMapFamily_levelStarProjAt` and
  `contDiffAt_bareLevelStarProjAt` give analyticity and hence `C²` regularity of the bare map
  `z ↦ C(e^{iz})` at `0` for every setting and torus.
* `ZeroCouplingSetting.eventually_isRealUnitAverage_levelUnitDataAt_expField` gives a real
  invertible average near zero on each torus, hence the `_atTop` statement along the chain.
* `ZeroCouplingSetting.bareMapFamily_levelGammaAt_eq_adjoint_comp` gives the factorisation of
  the bare form near zero. Its analyticity (`analyticAt_bareMapFamily_levelGammaAt`) follows
  from `analyticAt_starGamma_levelUnitData` in the exponential chart.
* `ZeroCouplingSetting.exists_blochVertexSymbols_bareLevelStarProjAt` gives the fibre symbol of
  `C(1)` and the vertex symbols of `z ↦ C(e^{iz})` along the chain of tori.
* `ZeroCouplingSetting.eventually_exists_isBlochVertexFamilyAlong_bareLevelStarProjAt`: the bare
  map `z ↦ C(e^{iz})` is a Bloch vertex family (`isBlochVertexFamilyAlong_bareMapFamily`); so is
  `z ↦ M_Δ(e^{iz})` (`eventually_isLevelBlochForm_unitForm`, in
  `CoreLean.WilsonLoop.Core.LevelFormBlochFamilies`).
* `ZeroCouplingSetting.eventually_exists_hasBlochVertexSymbolsAlong_bareLevelGamma`: the vertices
  of the bare form `z ↦ Γ(e^{iz})` at the Bloch waves have symbols, by the rules for adjoints and
  composites of Bloch vertex families (`IsBlochVertexFamilyAlong.adjoint`,
  `IsBlochVertexFamilyAlong.comp`) applied to `Γ = Cᵀ M_Δ C` near `0`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`,
  `S-lem:top-taylor`.
* [WL] `eq:gaussian-normalisation`; Core `lem:unit-average-bond`, `def:unit-form`,
  `thm:unit-lattice`.
-/

@[expose] public section

open Filter Representation
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace ZeroCouplingSetting

attribute [local instance] AddAction.prodSnd

open scoped TowerAction LevelAction LinearMap.ModuleTopology

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- The real form `PiLp 2 (D → 𝔤)` of the `𝔤^c`-valued functions on `D`. -/
local notation "cellForm" D =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

/-- The complexified Lie algebra `𝔤^c`, the values of the complex fields. -/
local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace

/-! ### The operators as functions of the configurations -/

/-- **The map of the central bonds of the step `j + 1` at a configuration `V` of `T^{(j)}`**: the
map of the central bonds (`unitCentralMap`) at `V`, read on the unit lattice of `T^{(j+1)}`
(`levelSize_eq_L_mul_cellNum`), on the `ℓ²` functions on the bonds `𝖼(𝕋)`.  The map of the central
bonds of the data of the step at `U` is its value at the averaged configuration `M^j(U)`
(`levelCentralOperator_eq_configFamily`). -/
def levelCentralMapAt (n m j : ℕ) (hj : j ≤ n) (V : Config N (P.levelSize n m j)) :
    Module.End ℝ (PiLp 2 fun _ : (P.levelSets n m j hj).coarse ↦
      LieSpace G.lieInput_of_compactSpace) :=
  unitCentralMap G.lieInput_of_compactSpace P.r (P.chainScales n m).L
    (V.cast (P.levelSize_eq_L_mul_cellNum n m j hj)) (P.levelSets n m j hj).coarse

/-- **The map of the central bonds of a step is a function of the averaged configuration**: the
data of the step at `U` have the average `M^j(U)` (`levelUnitData_config`), so `L q(U(B))` is
`levelCentralMapAt` at `M^j(U(B))` (`chainLevelConfig`). -/
theorem levelCentralOperator_eq_configFamily (n m : ℕ) (j : Fin (n + 1)) :
    P.levelCentralOperator n m j = configFamily (P.chainLandauConfig n m)
      fun U ↦ P.levelCentralMapAt n m j j.is_le (P.chainLevelConfig n m U j) :=
  rfl

/-- **The form `Γ` of the step `j + 1` at a fine configuration `V`**, read on the lattice `T^{(0)}`
of the tower: the form `Γ` of the data of the step at `V`, read on the fine lattice of the torus
(`UnitFormData.starGamma`, `levelUnitData`).  The form `Γ` of the step along `U(B)` is its value at
the fine configuration `U(B)` (`levelGammaOperator_eq_configFamily`). -/
def levelGammaAt (n m j : ℕ) (hj : j ≤ n) (V : Config N (P.levelSize n m 0)) :
    Module.End ℝ (PiLp 2 fun _ : (P.levelSets n m j hj).starBonds ↦
      LieSpace G.lieInput_of_compactSpace) :=
  (P.levelUnitDataAt n m j hj V).starGamma G.lieInput_of_compactSpace

/-- The form `Γ` at a configuration of the fine lattice of the chain read on `T^{(0)}` is the form
of the data of the step at it. -/
@[simp]
theorem levelGammaAt_towerConfig (n m j : ℕ) (hj : j ≤ n) (U : Config N (P.chainScales n m).size) :
    P.levelGammaAt n m j hj (P.towerConfig n m U) =
      (P.levelUnitData n m j hj U).starGamma G.lieInput_of_compactSpace := by
  change (P.levelUnitData n m j hj ((P.towerConfig n m U).cast _)).starGamma _ = _
  rw [towerConfig, Config.cast_cast, Config.cast_rfl]

/-- **The form `Γ` of a step is a function of the fine configuration** (`levelGammaAt`, read on
the lattice `T^{(0)}` of the tower, `towerConfig`). -/
theorem levelGammaOperator_eq_configFamily (n m : ℕ) (j : Fin (n + 1)) :
    P.levelGammaOperator n m j = configFamily (P.chainLandauConfig n m)
      fun U ↦ P.levelGammaAt n m j j.is_le (P.towerConfig n m U) := by
  funext B
  rw [configFamily, levelGammaAt_towerConfig]
  rfl

/-- **The map `C` of the star bonds of the step `j + 1` at a fine configuration `V`**: the map
`C` of the data of the step at `V` (`levelUnitDataAt`), from the `𝔤`-valued `ℓ²` functions on the
star bonds `𝖻^*(𝕋)` to the `𝔤`-valued `ℓ²` `1`-forms of `T^{(j)}` (`lieFormProj`). -/
irreducible_def levelStarProjAt (n m j : ℕ) (hj : j ≤ n) (V : Config N (P.levelSize n m 0)) :
    LieSpace.L2 G.lieInput_of_compactSpace (P.levelSets n m j hj).starBonds →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace
        (Fin 4 × Site (P.levelFineSize n m j)) :=
  lieFormProj G.lieInput_of_compactSpace (P.levelUnitDataAt n m j hj V).proj
    (P.levelSets n m j hj).starBonds

/-- **The form `Γ` of a step at a fine configuration is `Cᵀ M_Δ C`** (Core `def:unit-walks`(iii),
`Γ = C^* Δ^{(j)} C`) where the average of the data of the step is real and invertible: the map `C`
of the star bonds of the data (`levelStarProjAt`), the operator of `Re Δ^{(j)}` on the
`𝔤`-valued `ℓ²` `1`-forms of `T^{(j)}` (`levelFormOperatorAt`), and the transpose of `C`
(`UnitFormData.starGamma_eq_adjoint_comp`).  It writes the bare form `z ↦ Γ(e^{iz})` as a
composite of families of maps of `ℓ²` spaces of fields, to which the rules of the symbols of the
vertices of composites and transposes apply. -/
theorem levelGammaAt_eq_adjoint_comp (n m j : ℕ) (hj : j ≤ n) (V : Config N (P.levelSize n m 0))
    (hV : IsRealUnitAverage G P.r (P.chainScales n m).L (P.levelUnitDataAt n m j hj V).config
      (P.levelSets n m j hj).coarse) :
    P.levelGammaAt n m j hj V = (P.levelStarProjAt n m j hj V).adjoint ∘ₗ
      P.levelFormOperatorAt n m j hj V ∘ₗ P.levelStarProjAt n m j hj V := by
  rw [levelStarProjAt_def, levelFormOperatorAt, levelReFormOperatorAt_def]
  exact UnitFormData.starGamma_eq_adjoint_comp G.lieInput_of_compactSpace _ hV

/-! ### The bare maps -/

/-- **The bare map of the central bonds is analytic at `0`** (`analyticAt_unitCentralMap`): the
configurations `e^{iz}` of `T^{(j)}` are real analytic in `z` (`analyticFamilyAt_expField`), `1` at
`z = 0`. -/
theorem analyticAt_bareMapFamily_levelCentralMapAt (n m j : ℕ) (hj : j ≤ n) :
    AnalyticAt ℝ (bareMapFamily G.lieInput_of_compactSpace (P.levelCentralMapAt n m j hj)) 0 :=
  analyticAt_unitCentralMap (V := fun z ↦ ((expField G.lieInput_of_compactSpace 1 z).toConfig).cast
      (P.levelSize_eq_L_mul_cellNum n m j hj)) P.isLogRadius.pos P.isLogRadius.lt_one.le
    (P.chainScales n m).odd_L ((analyticFamilyAt_expField _ 1 0).cast _)
    (by rw [expField_zero, GField.toConfig_one, Config.cast_one]) _

/-! ### The symbols of the vertices of the bare map of the central bonds -/

/-- **The vertices of the bare map of the central bonds at the Bloch waves of the top lattice have
symbols** (Supplement `S-sec:symbols`, "Symbols": "for `N` larger than the ranges of the local
operators the fibre of each operator at `U = 1` is its infinite-volume symbol";
`S-eq:vertex-symbols`): for every step `n + 1` and level `j ≤ n`, the family of the maps of the
central bonds `L q(e^{iz})` at the configurations `e^{iz}` of the lattice `T^{(j)}`
(`bareMapFamily`, `levelCentralMapAt`), read in the chart of the bonds `𝖼(𝕋)` of `T^{(j+1)}`
(`levelCoarseChart`) and in that of the bonds of `T^{(j)}` (`towerBondChart`) by the cells of
`T^{(n+1)}`, has symbols of its vertices at the Bloch waves (`HasBlochVertexSymbolsAlong`).

The proof is that of the steps `Q̃(e^{iz})` of the averages: `L q_c(V)` at the bond `c` of
`T^{(j+1)}` is the derivative of the logarithm of the relative average over the block of the
central bond of `c` (Core `lem:unit-average-bond`), a function of the configuration on the bonds of
the box of that block alone, the same function on all the tori of at least two blocks per side
(`unitQcLie_eq_unitCentralCoeff`).  So `z ↦ L q(e^{iz})`, read in the chart of `𝖼(𝕋)` itself and
in that of the bonds of `T^{(j)}` along the translations `ψ_j = L^{n+1-j} ·` of the top lattice
(`towerTranslationHom_intCast`), is a decimated bond-local stencil
(`isDecimatedBondLocalStencil_unitCentralMap`) with real analytic coefficients
(`analyticAt_unitCentralStencilCoeff`), so its vertices have the symbols `stencilBlochSymbol`,
`stencilBlochSymbol₂` of the stencil
(`hasStencilBlochVertexSymbolsAlong_of_isDecimatedBondLocalStencil`).
-/
theorem exists_hasBlochVertexSymbolsAlong_bareLevelCentralMap (n j : ℕ) (hj : j ≤ n) :
    ∃ g₁ g₁' g₁₀ g₂, HasBlochVertexSymbolsAlong atTop
      (fun m ↦ P.levelCoarseChart n m j hj) (fun m ↦ P.levelCoarseChart n m j hj)
      (fun m ↦ P.towerBondChart n m j (hj.trans n.le_succ))
      (fun m ↦ cellForm (P.levelSets n m j hj).coarse)
      (fun m ↦ cellForm (P.levelSets n m j hj).coarse)
      (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m j) ↦
        LieSpace.realForm G.lieInput_of_compactSpace)
      (fun m _ ↦ bareMapFamily G.lieInput_of_compactSpace (P.levelCentralMapAt n m j hj))
      g₁ g₁' g₁₀ g₂ := by
  have : NeZero L := ⟨P.odd_L.pos.ne'⟩
  refine ⟨_, _, _, _, (hasStencilBlochVertexSymbolsAlong_of_isDecimatedBondLocalStencil
    (s := 1) (s' := 1) (L₀ := 1) (L := L ^ (n + 1 - j)) (v := fun _ : Unit ↦ 0)
    (κ := fun x : (Fin 4 × (Fin 4 → Fin (L ^ (n - j)))) × Fin 4 × Site (L * 2) ↦ x.2.1)
    (w := fun x ↦
      (L : ℤ) • (fun i ↦ blockOffset (L ^ (n - j)) (x.1.2 i)) + AxialReference.rep 0 (L / 2) x.2.2)
    (C := unitCentralStencilCoeff G.lieInput_of_compactSpace P.r L Prod.fst)
    (ι₀ := fun _ ↦ id) (ι := fun m ↦ P.towerTranslationHom n m j)
    (P.tendsto_chainScales_cellNum n (n + 1)) (fun _ ↦ one_mul _)
    (fun m ↦ P.pow_mul_cellNum_eq_levelSize n m j (hj.trans n.le_succ))
    (fun _ ↦ AddAction.FundamentalChart.isAffineIntOver_refl _)
    (fun _ ↦ AddAction.FundamentalChart.isAffineIntOver_refl _)
    (fun m ↦ (P.towerChart_isAffineIntChart n m j _).prodSnd_isAffineIntOver _)
    ?_ ?_ ?_ ?_ _ _ _).hasBlochVertexSymbolsAlong⟩
  · exact .of_forall fun _ z ↦ by simp
  · exact .of_forall fun _ z ↦ P.towerTranslationHom_intCast (hj.trans n.le_succ) z
  · exact fun t d' d ↦ (analyticAt_unitCentralStencilCoeff P.isLogRadius.pos
      P.isLogRadius.lt_one.le P.odd_L _ t d' d).contDiffAt
  · filter_upwards [(P.tendsto_chainScales_cellNum n (j + 1)).eventually_ge_atTop 2] with m hm q
    exact isDecimatedBondLocalStencil_unitCentralMap (P.levelSize_eq_L_mul_cellNum n m j hj)
      P.odd_L hm (P.coe_levelCoarseChart_equiv_apply n m j hj) (P.cast_towerTranslationHom hj)

/-! ### The factors of `Γ`

The bare form `z ↦ Γ(e^{iz})` is, near `z = 0`, the composite `Cᵀ M_Δ C` of the bare families of
the map `C` of the star bonds and of the operator `M_Δ` of `Re Δ^{(j)}`
(`levelGammaAt_eq_adjoint_comp`, at the configurations `e^{iz}` where the average of the data is
real, `eventually_isRealUnitAverage_levelUnitDataAt_expField`).  Each factor is a Bloch vertex
family (`IsBlochVertexFamilyAlong`): it is covariant under the translations of `T^{(n+1)}` and of
class `C²` at `0`, its value at `0` has a fibre symbol, and its vertices at the Bloch waves have
symbols.  The rules for composites and transposes then give the symbols of `Γ`. -/

/-- **The average at `e^{iz}` is real and invertible near zero on every torus**
(Core `prop:unit-linearising`(iv), `lem:unit-average-bond`(i)). -/
theorem eventually_isRealUnitAverage_levelUnitDataAt_expField (n m j : ℕ) (hj : j ≤ n) :
    ∀ᶠ z in 𝓝 0, IsRealUnitAverage G P.r (P.chainScales n m).L
      (P.levelUnitDataAt n m j hj (expField G.lieInput_of_compactSpace 1 z).toConfig).config
      (P.levelSets n m j hj).coarse :=
  eventually_isRealUnitAverage_levelUnitData hj
    (P.analyticFamilyAt_expField_cast n m).continuousFamilyAt (P.expField_cast_zero n m)
    (.of_forall (P.isGField_expField_cast n m))

/-- **The bare form factors as `Cᵀ M_Δ C`** whenever the average is real and invertible
(Core `def:unit-walks`(iii)). This is `levelGammaAt_eq_adjoint_comp` in the exponential chart,
with the operators read as continuous linear maps. -/
theorem bareMapFamily_levelGammaAt_eq_adjoint_comp (n m j : ℕ) (hj : j ≤ n)
    (z : Fin 4 × Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace)
    (hz : IsRealUnitAverage G P.r (P.chainScales n m).L
      (P.levelUnitDataAt n m j hj (expField G.lieInput_of_compactSpace 1 z).toConfig).config
      (P.levelSets n m j hj).coarse) :
    bareMapFamily G.lieInput_of_compactSpace (P.levelGammaAt n m j hj) z =
      (ContinuousLinearMap.adjoint
        (bareMapFamily G.lieInput_of_compactSpace (P.levelStarProjAt n m j hj) z)).comp
        ((bareMapFamily G.lieInput_of_compactSpace (P.levelFormOperatorAt n m j hj) z).comp
          (bareMapFamily G.lieInput_of_compactSpace (P.levelStarProjAt n m j hj) z)) := by
  refine ContinuousLinearMap.coe_injective ?_
  simp only [bareMapFamily, LinearMap.coe_toContinuousLinearMap,
    ← LinearMap.adjoint_toContinuousLinearMap, P.levelGammaAt_eq_adjoint_comp n m j hj _ hz]
  rfl

/-- **The map `C` of the star bonds is covariant at the gauge fields** (Core
`thm:unit-lattice`(iv); Supplement `S-sec:symbols`, "Cosets": "every operator above is a
translation-covariant function of the background"): for every step `n + 1`, level `j ≤ n`, torus
`𝕋_m` of the chain and translation `g` of `T^{(n+1)}`, at a fine configuration `V` with values in
`G`, `C(θ_{-ψ_0 g} V) = σ(g) C(V) ρ(g)⁻¹` (`IsGaugeTranslationCovariant`), `ρ` the translations
of the star bonds (`levelStarRep`) and `σ` those of the bonds of `T^{(j)}` (`levelFineBondRep`).

The translate `θ_{-ψ_0 g} V` is the lift of the translation by `ψ_{j+1} g`, at which the data of
the step are the translate of the data (`isTranslate_levelUnitDataAt_translate`), whose projections
`C` commute with the translation of the forms by `L ψ_{j+1} g`
(`UnitFormData.IsTranslate.proj_translateForm`); so the maps of the star bonds are intertwined by
the translations (`lieFormProj_comp_starRep`). -/
theorem levelStarProjAt_translate (n m j : ℕ) (hj : j ≤ n) :
    IsGaugeTranslationCovariant G (P.towerTranslationHom n m 0)
      (P.levelStarRep n m j hj (P.levelTranslationHom n m j)) (P.levelFineBondRep n m j)
      (P.levelStarProjAt n m j hj) := by
  refine ⟨fun g V hV ↦ ?_⟩
  rw [levelStarProjAt_def, levelStarProjAt_def, eq_linHom_apply_iff]
  exact lieFormProj_comp_starRep _ _ _ _ g
    ((P.isTranslate_levelUnitDataAt_translate n m j hj g.toAdd hV).proj_translateForm
      (P.isTranslationInvariant_levelSets n m j hj) (P.chainScales n m).odd_L)

/-- **The bare map of the star bonds is real analytic at zero** (Core `def:unit-average`(iii),
`lem:unit-average-bond`(i), `thm:unit-lattice`(iii)). The projection `C` is analytic along the
exponential chart. Extension by zero from the star bonds and projection to Lie algebra values
are fixed linear maps (`analyticAt_bareMapFamily_lieFormProj`). -/
theorem analyticAt_bareMapFamily_levelStarProjAt (n m j : ℕ) (hj : j ≤ n) :
    AnalyticAt ℝ (bareMapFamily G.lieInput_of_compactSpace (P.levelStarProjAt n m j hj)) 0 := by
  rw [funext (P.levelStarProjAt_def n m j hj)]
  exact P.analyticAt_bareMapFamily_lieFormProj n m j hj _

/-- **The bare map `z ↦ C(e^{iz})` is of class `C²` at zero** for every setting and every torus
of the chain (Core `thm:unit-lattice`(iii)). -/
theorem contDiffAt_bareLevelStarProjAt (n m j : ℕ) (hj : j ≤ n) :
    ContDiffAt ℝ 2 (bareMapFamily G.lieInput_of_compactSpace (P.levelStarProjAt n m j hj)) 0 :=
  (P.analyticAt_bareMapFamily_levelStarProjAt n m j hj).contDiffAt

/-- **The symbols of the bare map `C` of the star bonds** (Supplement `S-sec:symbols`, "Symbols",
`S-eq:vertex-symbols`): in the regime, for every step `n + 1` and level `j ≤ n`, the fibres of the
complex extension of `C(1)` from the star bonds (`levelStarChart`) to the bonds of `T^{(j)}`
(`levelBondChart`) have a symbol, and the vertices of `z ↦ C(e^{iz})` at the Bloch waves of the
top lattice (`towerBondChart`) have symbols. The fibre symbol comes from extending the star field
by zero. The vertices use the stencil of the projection on one reference torus large enough for
both the field and the averaged configuration (`isDecimatedBondLocalStencil_lieFormProj`). -/
theorem exists_blochVertexSymbols_bareLevelStarProjAt [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ, ∀ j : Fin (n + 1), ∃ s : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ,
      IsTorusSymbolAlong atTop (fun m ↦ (P.chainScales n m).cellNum (n + 1)) {0}
        (fun m q' _ ↦ blochFibre (P.levelStarChart n m j j.is_le) (P.levelBondChart n m j j.is_le)
          (planeWave q') ((cellForm (P.levelSets n m j j.is_le).starBonds).extendHom
            (cellForm (Fin 4 × Site (P.levelFineSize n m j)))
            (bareMapFamily G.lieInput_of_compactSpace (P.levelStarProjAt n m j j.is_le) 0 :
              LieSpace.L2 G.lieInput_of_compactSpace (P.levelSets n m j j.is_le).starBonds →ₗ[ℝ]
                LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j)))))
        (fun p' _ ↦ s.f₀ p') ∧
      HasBlochVertexSymbolsAlong atTop (fun m ↦ P.levelStarChart n m j j.is_le)
        (fun m ↦ P.levelBondChart n m j j.is_le) (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (P.levelSets n m j j.is_le).starBonds)
        (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦
          LieSpace.realForm G.lieInput_of_compactSpace)
        (fun m _ ↦ bareMapFamily G.lieInput_of_compactSpace (P.levelStarProjAt n m j j.is_le))
        s.g₁ s.g₁' s.g₁₀ s.g₂ := by
  refine .of_forall fun P n j ↦ ?_
  obtain ⟨g₀, hc, hp, h₀⟩ :=
    P.exists_hasFibreSymbol_extend_lieFormProj_levelUnitData_one n j j.is_le
  obtain ⟨g₁, g₁', g₁₀, g₂, h⟩ := P.exists_hasBlochVertexSymbolsAlong_lieFormProj n j j.is_le
  refine ⟨{ f₀ := g₀, g₁, g₁', g₁₀, g₂ }, ?_, ?_⟩
  · simp only [bareMapFamily_zero, LinearMap.coe_toContinuousLinearMap, levelStarProjAt_def,
      levelUnitDataAt_eq, Config.cast_one]
    exact h₀.isTorusSymbolAlong hp hc.continuousOn
  · simp only [fun m ↦ funext (P.levelStarProjAt_def n m j j.is_le)]
    exact h

/-- **The bare map `C` of the star bonds is a Bloch vertex family** (`IsBlochVertexFamilyAlong`):
the translations complexify (`RealForm.isComplexification_translation`,
`isComplexification_starRep`, `isComplexification_bondTranslationRep`), and the covariance, the
smoothness and the symbols are `levelStarProjAt_translate`,
`contDiffAt_bareLevelStarProjAt` and `exists_blochVertexSymbols_bareLevelStarProjAt`;
the assembly is `isBlochVertexFamilyAlong_bareMapFamily`, shared with the forms of the step. -/
theorem eventually_exists_isBlochVertexFamilyAlong_bareLevelStarProjAt [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ, ∀ j : Fin (n + 1), ∃ s : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ,
      IsBlochVertexFamilyAlong atTop (fun m ↦ P.levelStarChart n m j j.is_le)
        (fun m ↦ P.levelBondChart n m j j.is_le) (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (P.levelSets n m j j.is_le).starBonds)
        (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦
          LieSpace.realForm G.lieInput_of_compactSpace)
        (fun m ↦ P.towerFieldRep n m 0)
        (fun m ↦ P.levelStarRep n m j j.is_le (P.levelTranslationHom n m j))
        (fun m ↦ P.levelFineBondRep n m j)
        (fun m _ ↦ bareMapFamily G.lieInput_of_compactSpace (P.levelStarProjAt n m j j.is_le))
        s := by
  filter_upwards [exists_blochVertexSymbols_bareLevelStarProjAt] with P hs n j
  obtain ⟨s, h₀, h⟩ := hs n j
  exact ⟨s, P.isBlochVertexFamilyAlong_bareMapFamily
    (fun m ↦ (P.levelSets n m j j.is_le).isComplexification_starRep
      (P.isTranslationInvariant_levelSets n m j j.is_le) (P.levelTranslationHom n m j) _)
    (fun m ↦ isComplexification_bondTranslationRep (P.levelFineSiteHom n m j) _)
    (fun m ↦ P.levelStarProjAt_translate n m j j.is_le)
    (.of_forall fun m ↦ P.contDiffAt_bareLevelStarProjAt n m j j.is_le) h₀ h⟩

/-! ### Analyticity and vertex symbols of `Γ` -/

/-- **The bare form `Γ` is analytic at zero on every torus** (Core `thm:unit-lattice`(iii),
`def:unit-walks`(iii)). Apply `analyticAt_starGamma_levelUnitData` in the exponential chart. -/
theorem analyticAt_bareMapFamily_levelGammaAt (n m j : ℕ) (hj : j ≤ n) :
    AnalyticAt ℝ (bareMapFamily G.lieInput_of_compactSpace (P.levelGammaAt n m j hj)) 0 :=
  analyticAt_starGamma_levelUnitData hj (P.analyticFamilyAt_expField_cast n m)
    (P.expField_cast_zero n m)

/-- **The vertices of the bare form `Γ` at the Bloch waves of the top lattice have symbols**
(Supplement `S-sec:symbols`, "Symbols", `S-eq:vertex-symbols`): in the regime, for every step
`n + 1` and level `j ≤ n`, the family of the forms `Γ(e^{iz})` at the configurations `e^{iz}` of
the fine lattice (`bareMapFamily`, `levelGammaAt`), read in the chart of the star bonds
(`levelStarChart`) and in that of the bonds of the fine lattice (`towerBondChart`) by the cells of
`T^{(n+1)}`, has symbols of its vertices at the Bloch waves (`HasBlochVertexSymbolsAlong`).

Near `z = 0` the form is `Γ = Cᵀ M_Δ C` (`bareMapFamily_levelGammaAt_eq_adjoint_comp` and
`eventually_isRealUnitAverage_levelUnitDataAt_expField`), a composite of the Bloch vertex
families `C` and `M_Δ` (`eventually_exists_isBlochVertexFamilyAlong_bareLevelStarProjAt`,
`eventually_isLevelBlochForm_unitForm`) and of the transpose of `C`:
its symbols are given by the rules for composites and transposes
(`IsBlochVertexFamilyAlong.comp`, `IsBlochVertexFamilyAlong.adjoint`), and the symbols depend only
on the germs at `0` (`HasBlochVertexSymbolsOn.congr_of_eventuallyEq`). The vertex symbols of
`Cᵀ` are the adjoints of those of `C` at the conjugate cell values. In `𝔤^c` this conjugation
is the matrix adjoint (`GaugeGroup.LieSpace.coe_realForm_conjₛₗ_apply`). -/
theorem eventually_exists_hasBlochVertexSymbolsAlong_bareLevelGamma [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ, ∀ j : Fin (n + 1),
      ∃ g₁ g₁' g₁₀ g₂, HasBlochVertexSymbolsAlong (V' := 𝔤ᶜ) (W' := 𝔤ᶜ) (Z' := 𝔤ᶜ) atTop
        (fun m ↦ P.levelStarChart n m j j.is_le) (fun m ↦ P.levelStarChart n m j j.is_le)
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (P.levelSets n m j j.is_le).starBonds)
        (fun m ↦ cellForm (P.levelSets n m j j.is_le).starBonds)
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦
          LieSpace.realForm G.lieInput_of_compactSpace)
        (fun m _ ↦ bareMapFamily G.lieInput_of_compactSpace (P.levelGammaAt n m j j.is_le))
        g₁ g₁' g₁₀ g₂ := by
  filter_upwards [eventually_exists_isBlochVertexFamilyAlong_bareLevelStarProjAt,
    eventually_isLevelBlochForm_unitForm] with P hC hM n j
  obtain ⟨s, hs⟩ := hC n j
  obtain ⟨t, ht⟩ := hM n j
  refine ⟨_, _, _, _, (hs.adjoint.comp (ht.comp hs)).hasBlochVertexSymbols.congr_of_eventuallyEq ?_⟩
  refine .of_forall fun m _ ↦ ?_
  filter_upwards [P.eventually_isRealUnitAverage_levelUnitDataAt_expField n m j j.is_le]
    with z hz using
    P.bareMapFamily_levelGammaAt_eq_adjoint_comp n m j j.is_le z hz

/-! ### The symbols of the vertices -/

/-- **The vertices of the map of the central bonds have symbols along the chain** (Supplement
`S-sec:symbols`, "Symbols"; Core `lem:unit-average-bond`(i): `L q_c` is a local analytic function
of the average `V = M^j(U)` near `1`): in the regime, for every step `n + 1` and level `j ≤ n`, the
vertices of first and second order of `B ↦ L q(U(B))` at the plane waves of the labels have fibres
on the cells of `T^{(n+1)}` (`levelCoarseChart`) which are, on the tori of the chain of large side,
functions of the momenta alone, periodic and continuous off their singular points
(`HasVertexSymbolsAlong`).  `L q(U(B))` is the bare map `G(z) = L q(e^{iz})` at the logarithm
`z = Φ_j(B)` of `M^j(U(B))` (`levelCentralOperator_eq_configFamily`,
`eventually_chainLevelConfig_eq_expField`), analytic at `0`
(`analyticAt_bareMapFamily_levelCentralMapAt`), so the chain rule
(`hasVertexSymbolsAlong_chainLevelConfigFamily`) gives the symbols from those of the Taylor
coefficients of `Φ_j` (`eventually_exists_hasTaylorSymbolsAlong_chainLevelLogField`) and of the
vertices of `G` (`exists_hasBlochVertexSymbolsAlong_bareLevelCentralMap`). -/
theorem eventually_exists_hasVertexSymbolsAlong_levelCentralOperator [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ, ∀ j : Fin (n + 1),
      ∃ s₁ s₁' s₂, HasVertexSymbolsAlong atTop (fun m ↦ P.levelCoarseChart n m j j.is_le)
        (fun m ↦ P.levelCoarseChart n m j j.is_le)
        (fun m ↦ cellForm (P.levelSets n m j j.is_le).coarse)
        (fun m ↦ cellForm (P.levelSets n m j j.is_le).coarse)
        (fun m _ ↦ P.levelCentralOperator n m j) s₁ s₁' s₂ := by
  filter_upwards [eventually_exists_hasTaylorSymbolsAlong_chainLevelLogField] with P hT n j
  obtain ⟨φ₁, φ₁', φ₂, hT⟩ := hT n j (j.is_le.trans n.le_succ)
  obtain ⟨g₁, g₁', g₁₀, g₂, hS⟩ :=
    P.exists_hasBlochVertexSymbolsAlong_bareLevelCentralMap n j j.is_le
  simp only [levelCentralOperator_eq_configFamily]
  exact ⟨_, _, _, P.hasVertexSymbolsAlong_chainLevelConfigFamily _ hT hS
    fun m ↦ (P.analyticAt_bareMapFamily_levelCentralMapAt n m j j.is_le).contDiffAt⟩

/-- **The vertices of the form `Γ` of a step have symbols along the chain** (Supplement
`S-sec:symbols`, "Symbols"; Core `thm:unit-lattice`(iii): the form of the unit lattice is analytic
in the configuration near `1`): in the regime, for every step `n + 1` and level `j ≤ n`, the
vertices of first and second order of `B ↦ Γ(U(B))` at the plane waves of the labels have fibres
on the cells of `T^{(n+1)}` (`levelStarChart`) which are, on the tori of the chain of large side,
functions of the momenta alone, periodic and continuous off their singular points
(`HasVertexSymbolsAlong`).  `Γ(U(B))` is the bare form `G(z) = Γ(e^{iz})` at the logarithm
`z = Φ(B)` of `U(B)` (`levelGammaOperator_eq_configFamily`,
`eventually_nhds_towerConfig_chainLandauConfig_eq_expField`), analytic at `0`
(`analyticAt_bareMapFamily_levelGammaAt`), so the chain rule
(`HasBlochVertexSymbolsAlong.hasVertexSymbolsAlong_comp`) gives the symbols from those of the
Taylor coefficients of `Φ` (`eventually_exists_hasTaylorSymbolsAlong_chainLogField`) and of the
vertices of `G` (`eventually_exists_hasBlochVertexSymbolsAlong_bareLevelGamma`). -/
theorem eventually_exists_hasVertexSymbolsAlong_levelGammaOperator [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ, ∀ j : Fin (n + 1),
      ∃ s₁ s₁' s₂, HasVertexSymbolsAlong atTop (fun m ↦ P.levelStarChart n m j j.is_le)
        (fun m ↦ P.levelStarChart n m j j.is_le)
        (fun m ↦ cellForm (P.levelSets n m j j.is_le).starBonds)
        (fun m ↦ cellForm (P.levelSets n m j j.is_le).starBonds)
        (fun m _ ↦ P.levelGammaOperator n m j) s₁ s₁' s₂ := by
  filter_upwards [eventually_exists_hasTaylorSymbolsAlong_chainLogField,
    eventually_exists_hasBlochVertexSymbolsAlong_bareLevelGamma] with P hT hS n j
  obtain ⟨φ₁, φ₁', φ₂, hT⟩ := hT n
  obtain ⟨g₁, g₁', g₁₀, g₂, hS⟩ := hS n j
  refine ⟨_, _, _, hS.hasVertexSymbolsAlong_comp hT ?_ ?_
    (Eventually.of_forall fun m ↦ (P.analyticAt_chainLogField n m).contDiffAt)
    (Eventually.of_forall (P.chainLogField_zero n))⟩
  · refine .of_forall fun m _ ↦ ?_
    filter_upwards [P.eventually_nhds_towerConfig_chainLandauConfig_eq_expField n m] with B hB
    rw [levelGammaOperator_eq_configFamily, configFamily, hB]
    rfl
  · exact .of_forall fun m _ ↦ (P.analyticAt_bareMapFamily_levelGammaAt n m j j.is_le).contDiffAt

end ZeroCouplingSetting

end CoreLean.WilsonLoop
