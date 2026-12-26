module

public import CoreLean.WilsonLoop.Core.ConstraintJacobian
public import CoreLean.WilsonLoop.Core.GaugeFixedParametrisation
public import CoreLean.WilsonLoop.Core.LevelBlochGaugeFixing
public import CoreLean.WilsonLoop.Core.LevelBlochParametrisation
public import CoreLean.WilsonLoop.Core.LevelBlochPlainParametrisation
public import CoreLean.WilsonLoop.Core.LevelOperatorsCast
public import CoreLean.WilsonLoop.Core.StepGammaCosets
public import CoreLean.WilsonLoop.Core.StepHessianBridge
public import CoreLean.WilsonLoop.Core.LevelCurrents
public import CoreLean.WilsonLoop.Core.LevelLandauInvertible
public import CoreLean.WilsonLoop.Core.LevelUnitGaugeAverage
public import CoreLean.WilsonLoop.Core.LevelUnitLattice
public import CoreLean.WilsonLoop.Core.OneLoopFactorComparison
public import CoreLean.WilsonLoop.Core.UnitGaugeFixingMap

/-!
# The term of the current as a determinant, at the levels of the chain

Supplement `S-prop:current-terms`, step (b) of its proof, on the tori of the chain.  On the
torus `𝕋_m` of the chain for the step `n + 1`, at the level `j ≤ n` and on the Bloch block `O`
of a coset `𝒪 ≠ ℤp`, the restriction of `log Z^{(j)}` to the block is that of the normalisation
of the form of the step at the current `0`, `log Z_𝒪[Δ^{(j)}(U, 0)]`
(`levelStepBlochLogNormalisation`), plus `𝓕_𝒪(U, J(U))`
(`UnitFormData.blochLogNormalisation_eq_add_currentLogDet`).  This file states the two facts on
the levels at `U(B)` which the source's step (b) adds to it:

* the form of `Γ^{(j)}(U(B), 0)` is positive definite on the blocks of the cosets `𝒪 ≠ ℤp` near
  `B = 0` (`eventually_isBlochPosDef_stepGamma_zero_levelUnitData_windowConfig`), as it is at
  `B = 0`, where it is the form of the unit lattice at `U = 1`;
* `log Z_𝒪[Δ^{(j)}(U(B), 0)] - log Z^{(j)}[h]_𝒪(U(B))` is constant near `B = 0`
  (`eventuallyConst_levelStepBlochLogNormalisation_sub_log_levelBlochOneLoopFactor`: "at `j = 0`
  the argument of `S-lem:top-representation` gives `⟨B', Δ^{(k)}(U, 0) B'⟩ = ⟨B', Δ_k B'⟩ +
  𝐆^{(2)}(B')` … the integral … is `Z^{(k)}[h]` up to a constant");

and the plain parametrisation of the blocks of the step
(`eventually_exists_hasBlochPlainParametrisation_windowConfig`), assembled from the identities of
`LevelBlochPlainSetting` and the open steps of `LevelBlochPlainParametrisation`.  The blocks
`Γ^{(j)}(U, 0)_O`, `(L q)_O` (`levelBlochStepGamma`, `levelBlochCentralMap`) and the current of the
data of the levels at a gauge field (`valForm1L2_levelCurrent`) are in
`LevelBlochPlainParametrisation`.

## Main definitions

* `ZeroCouplingSetting.levelStepBlochLogNormalisation`: `log Z^{(j)}_𝒪[Δ^{(j)}(U, 0)]`.
* `ZeroCouplingSetting.HasBlochGaugeFixedParametrisation`: `Γ^{(j)}(U, 0)_O` is the gauge-fixed
  form of the level `j` on the block, with the Jacobian `c`.

## Main statements

* `ZeroCouplingSetting.eventually_isBlochPosDef_stepGamma_zero_levelUnitData_windowConfig`:
  the form of `Γ^{(j)}(U(B), 0)` is positive definite on the blocks of the cosets `𝒪 ≠ ℤp` near
  `B = 0`, from the regularity of these blocks in `B` (`Core/StepGammaCosets.lean`, sorried there).
* `ZeroCouplingSetting.eventuallyConst_levelBlochConstraintJacobian_windowConfig`:
  `2 log |det (L q)_O| + log det Γ^{(j)}(U(B), 0)_O + 2 log Z^{(j)}[h]_𝒪(U(B))` is constant near
  `B = 0`, from the plain parametrisation of the blocks.
* `ZeroCouplingSetting.eventually_exists_isGaugeFixedParametrisation_levelBlochStepGamma`: near
  `B = 0` the block of `Γ^{(j)}(U(B), 0)` is the gauge-fixed form of the level with a Jacobian
  `c` which does not depend on `B`, from the previous statement and the congruence of positive
  definite forms (`IsLinearGaugeSetting.exists_isGaugeFixedParametrisation`).
* `eventuallyConst_levelStepBlochLogNormalisation_sub_log_levelBlochOneLoopFactor`
  (in `ZeroCouplingSetting`):
  `log Z_𝒪[Δ^{(j)}(U(B), 0)] - log Z^{(j)}[h]_𝒪(U(B))` is constant near `B = 0`, from the two
  statements above and the Gaussian calculus of the gauge fixing
  (`IsLinearGaugeSetting.log_oneLoopFactor_of_isGaugeFixedParametrisation`).

## References

* Supplement `S-prop:current-terms` (step (b)), `S-eq:current-term-determinant`,
  `S-lem:top-representation`, `S-cor:one-step`, `S-sec:symbols` ("Cosets").
-/

@[expose] public section

open Filter Finset
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup Lattices

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- **The blocks of the translations on the star bonds depend only on the sets**: equal sets of
coordinates have blocks of the same dimension, whatever the proofs of their invariance under the
translations. -/
theorem CoordinateSets.finrank_blochBlock_starRep_congr {L m : ℕ} [NeZero m]
    {S S' : CoordinateSets L m} (h : S = S') (hS : S.IsTranslationInvariant)
    (hS' : S'.IsTranslationInvariant) {H : Type*} [AddCommGroup H] [Fintype H]
    (φ : H →+ Site m) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ₀ : AddChar H ℂ) (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    Module.finrank ℝ ((S.starRep hS φ E).blochBlock ψ₀ O) =
      Module.finrank ℝ ((S'.starRep hS' φ E).blochBlock ψ₀ O) := by
  subst h
  rfl

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-! ### The normalisation of the form of the step at the current `0` -/

/-- **`log Z^{(j)}_𝒪[Δ^{(j)}(U, 0)]`** (Supplement `S-prop:current-terms`(b)): the restriction to
the Bloch block `O` of the normalisation of the form of the step `j + 1` at the current `0`
(`UnitFormData.stepBlochLogNormalisation` at the data `levelUnitData`), the translations of
`T^{(j+1)}` being indexed by `H` through `φ`. -/
abbrev levelStepBlochLogNormalisation (n m j : ℕ) (hj : j ≤ n) {H : Type*} [AddCommGroup H]
    [Fintype H] (φ : H →+ Site ((P.chainScales n m).cellNum (j + 1))) (ψ₀ : AddChar H ℂ)
    (U : Config N (P.chainScales n m).size)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) : ℝ :=
  (P.levelUnitData n m j hj U).stepBlochLogNormalisation G.lieInput_of_compactSpace
    (isTranslationInvariant_sets_torusUnitData _ U) φ ψ₀ O 0

/-- **The form of the step `j + 1` at the current `0` is, on the block `O`, the gauge-fixed form
of the level `j`, with the Jacobian `c`** (Supplement `S-prop:current-terms`(b)): there are a map
`C` from the functions of the coset `O` on the star bonds onto the kernel of the block `Q̃_{j,O}`
of the step and a gauge fixing `A` of the residual gauge directions on the block with
`Γ^{(j)}(U, 0)_O = Cᵀ (Δ_{j,O} + Aᵀ A) C` (`IsGaugeFixedParametrisation`, `levelBlochStepGamma`,
`levelBlochForm`), and their Jacobians
`2 log |det (L q)_O| + log det(Cᵀ C) + log det((A D_0)ᵀ (A D_0)) - log det(Q̃_{j,O} Q̃_{j,O}ᵀ)`
(`levelBlochCentralMap`, `faddeevPopovOperator`) are `c`.  The translations of the level `i` are
indexed through `ψ i`, and those of `T^{(j+1)}` on the coordinates of the step through `φ`. -/
def HasBlochGaugeFixedParametrisation (n m j : ℕ) (hj : j ≤ n) {H : Type*} [AddCommGroup H]
    [Fintype H] (ψ : ∀ i, H →+ Site (P.levelSize n m i))
    (φ : H →+ Site ((P.chainScales n m).cellNum (j + 1))) (ψ₀ : AddChar H ℂ)
    (U : Config N (P.chainScales n m).size)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) (c : ℝ) : Prop :=
  ∃ (C : ((P.levelUnitData n m j hj U).sets.starRep
      (isTranslationInvariant_sets_torusUnitData _ U) φ
      (LieSpace G.lieInput_of_compactSpace)).blochBlock ψ₀ O →ₗ[ℝ]
      (bondTranslationRep (ψ j) G.lieInput_of_compactSpace).blochBlock ψ₀ O)
    (A : (bondTranslationRep (ψ j) G.lieInput_of_compactSpace).blochBlock ψ₀ O →ₗ[ℝ]
      LinearMap.ker (P.levelBlochGaugeAverage n m ψ ψ₀ U j O)),
    -- `V` is given: unified from the type of `A`, it carries the `Module` instance of a submodule,
    -- which the elaborator does not match with that of its `InnerProductSpace` instance
    IsGaugeFixedParametrisation (V := LinearMap.ker (P.levelBlochGaugeAverage n m ψ ψ₀ U j O))
      (P.levelBlochGaugeAction n m ψ ψ₀ U j O) (P.levelBlochForm n m ψ ψ₀ U j O)
      (P.levelBlochStep n m ψ ψ₀ U j O) (P.levelBlochGaugeAverage n m ψ ψ₀ U j O) C A
      (P.levelBlochStepGamma n m j hj φ ψ₀ U O) ∧
    2 * Real.log |LinearMap.det (P.levelBlochCentralMap n m j hj φ ψ₀ U O)| +
        Real.log (LinearMap.det (C.adjoint ∘ₗ C)) +
        Real.log (LinearMap.det (faddeevPopovOperator
          (V := LinearMap.ker (P.levelBlochGaugeAverage n m ψ ψ₀ U j O))
          (P.levelBlochGaugeAction n m ψ ψ₀ U j O) (P.levelBlochGaugeAverage n m ψ ψ₀ U j O) A)) -
        Real.log (LinearMap.det (P.levelBlochStep n m ψ ψ₀ U j O ∘ₗ
          (P.levelBlochStep n m ψ ψ₀ U j O).adjoint)) = c

/-- **The plain setting of the step on a Bloch block, with the parametrisation of its constraint
by the star bonds** (Supplement `S-prop:current-terms`(b), with §2.1 and `S-sec:symbols` (ii),
"Cosets"; Core `def:unit-average`(iii), `prop:relative-average`(iii), (iv)), with the
normalisations `s`, `c`, `c'`, `a`: on the block `O` at `U` there are *some* maps `M`, `P'`, `C`,
`ι`, `k`, `A` and an isometry `e` satisfying the nine identities below.  The definition does not
pin them down; the source's choices, which the proof of
`eventually_exists_hasBlochPlainParametrisation_windowConfig` is to supply, are `M` the block of
the plain constraint `L Q^{pl}` of the step, `P'` the restriction to the sites of `T^{(j+1)}`,
`C` the block of the parametrisation `𝒫` of Core `def:unit-average`(iii), `ι`, `k` the
inclusions of the star and central bonds, `e` the relabelling of the central bonds as the bonds of
`T^{(j+1)}`, and `A` the unit gauge fixing (`levelGaugeFixingMap`, `unitGaugeFixingMap`) on the
block, each up to the normalisations.  The identities are:

* `(D̄_{j,O}, Δ_{j,O}, M, P', c' D̄_{j+1,O})` is a linear gauge setting
  (`IsLinearGaugeSetting`), the plain setting of the step, and `Q̃_{j,O} - M` takes values in
  `ran D̄_{j+1,O}` (`S-sec:symbols` (ii): `Q^{pl} = Q - D̄ Λ`); for the source's `P'` the
  residual gauge directions `ker P'` are the axial ones;
* `C` parametrises `ker M` by the star bonds `𝖻^*`: `ι ⊕ k` is an orthogonal splitting of the
  bonds of `T^{(j)}` (`ι†ι = 1`, `k†k = 1`, `ιι† + kk† = 1`), `C` is a graph over `ι`
  (`ι†C = 1`), and the solved block `M k` is the block `(L q)_O` of the central map
  (`levelBlochCentralMap`) up to `c` and `e`;
* `A` has constant norm `|A D̄_j ω| = a |ω|` on the residual gauge parameters `ker P'`;
* `s Γ^{(j)}(U, 0)_O = Cᵀ (Δ_{j,O} + Aᵀ A) C` (`IsGaugeFixedParametrisation`): the top
  representation `⟨B', Δ^{(k)}(U, 0) B'⟩ = ⟨B', Δ_k B'⟩ + 𝐆^{(2)}(B')`
  (`S-lem:top-representation`) on the block, with `𝐆^{(2)}(B') = |A B'|²`.

The translations of the level `i` are indexed through `ψ i`, and those of `T^{(j+1)}` on the
coordinates of the step through `φ`. -/
def HasBlochPlainParametrisation (n m j : ℕ) (hj : j ≤ n) {H : Type*} [AddCommGroup H]
    [Fintype H] (ψ : ∀ i, H →+ Site (P.levelSize n m i))
    (φ : H →+ Site ((P.chainScales n m).cellNum (j + 1))) (ψ₀ : AddChar H ℂ)
    (U : Config N (P.chainScales n m).size)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) (s c c' a : ℝ) : Prop :=
  ∃ (M : (bondTranslationRep (ψ j) G.lieInput_of_compactSpace).blochBlock ψ₀ O →ₗ[ℝ]
      (bondTranslationRep (ψ (j + 1)) G.lieInput_of_compactSpace).blochBlock ψ₀ O)
    (P' : (siteTranslationRep (ψ j) G.lieInput_of_compactSpace).blochBlock ψ₀ O →ₗ[ℝ]
      (siteTranslationRep (ψ (j + 1)) G.lieInput_of_compactSpace).blochBlock ψ₀ O)
    (C ι : ((P.levelUnitData n m j hj U).sets.starRep
      (isTranslationInvariant_sets_torusUnitData _ U) φ
      (LieSpace G.lieInput_of_compactSpace)).blochBlock ψ₀ O →ₗ[ℝ]
      (bondTranslationRep (ψ j) G.lieInput_of_compactSpace).blochBlock ψ₀ O)
    (A : (bondTranslationRep (ψ j) G.lieInput_of_compactSpace).blochBlock ψ₀ O →ₗ[ℝ]
      LinearMap.ker P')
    (k : ((P.levelUnitData n m j hj U).sets.coarseRep
      (isTranslationInvariant_sets_torusUnitData _ U) φ
      (LieSpace G.lieInput_of_compactSpace)).blochBlock ψ₀ O →ₗ[ℝ]
      (bondTranslationRep (ψ j) G.lieInput_of_compactSpace).blochBlock ψ₀ O)
    (e : ((P.levelUnitData n m j hj U).sets.coarseRep
      (isTranslationInvariant_sets_torusUnitData _ U) φ
      (LieSpace G.lieInput_of_compactSpace)).blochBlock ψ₀ O ≃ₗᵢ[ℝ]
      (bondTranslationRep (ψ (j + 1)) G.lieInput_of_compactSpace).blochBlock ψ₀ O),
    IsLinearGaugeSetting (P.levelBlochGaugeAction n m ψ ψ₀ U j O)
      (P.levelBlochForm n m ψ ψ₀ U j O) M P' (c' • P.levelBlochGaugeAction n m ψ ψ₀ U (j + 1) O) ∧
    (∀ x, P.levelBlochStep n m ψ ψ₀ U j O x - M x ∈
      LinearMap.range (P.levelBlochGaugeAction n m ψ ψ₀ U (j + 1) O)) ∧
    -- `V` is given, as in `HasBlochGaugeFixedParametrisation`
    IsGaugeFixedParametrisation (V := LinearMap.ker P') (P.levelBlochGaugeAction n m ψ ψ₀ U j O)
      (P.levelBlochForm n m ψ ψ₀ U j O) M P' C A (s • P.levelBlochStepGamma n m j hj φ ψ₀ U O) ∧
    ι.adjoint ∘ₗ ι = 1 ∧ k.adjoint ∘ₗ k = 1 ∧ ι ∘ₗ ι.adjoint + k ∘ₗ k.adjoint = 1 ∧
    ι.adjoint ∘ₗ C = 1 ∧
    M ∘ₗ k = c • (e.toLinearMap ∘ₗ P.levelBlochCentralMap n m j hj φ ψ₀ U O) ∧
    ∀ ω ∈ LinearMap.ker P', ‖A (P.levelBlochGaugeAction n m ψ ψ₀ U j O ω)‖ = a * ‖ω‖

/-- **The form of the step at the current `0` is positive definite on the cosets near `B = 0`**
(Supplement `S-sec:symbols`, "Cosets": "On a nonzero fibre at `U = 1`, `D` and `D̄` are
injective … for `T_p`-invariant `U` near `1` these properties persist", with
`S-prop:current-terms`(c): "`𝒫^* Δ^{(k)}(1, 0) 𝒫 = C^{(k)}(1)⁻¹` is invertible"): in the regime, on
every torus of the chain, at every level `j ≤ n`, every label `q` of
`T^{(n+1)}` and every coset `𝒪 ≠ ℤp` of `q`, the form of `Γ^{(j)}(U(B), 0)` is positive definite
on the block `X_𝒪` of the star bonds (`Representation.IsBlochPosDef`) for the fields `U(B)` of the
cosets of `q` near `B = 0`, which are invariant under `T_p`.

The statement is on the blocks of the cosets `𝒪 ≠ ℤp`, not on all the star bonds: `Γ(U, 0)` is
built from `h`, which contains `Π_D = D φ` with `φ` the Drazin inverse of the compressed `DᵀD`, and
at `U = 1` the constants lie in the kernel of `D`, so that `h(U(B))` has no limit at `B = 0` on the
block of `ℤp` (its limit along a ray depends on the direction).

This is `eventually_isBlochPosDef_stepGamma_zero_levelUnitData_chainLandauConfig` along the average
`planeWaveAverage` over `T_p`, whose values are fixed by `T_p`
(`fieldEquiv_translation_planeWaveAverage`): at `B = 0` the configuration is `1`, whose current is
`0`, so that `Γ(1, 0) = Γ(1)` (`eventually_stepGamma_zero_levelUnitData_one`), which is positive
definite in the real regime; on a block of a coset `𝒪 ≠ ℤp`, which `U(B)` preserves, the block of
`Γ(U(B), 0)` is real analytic at `B = 0`
(`eventually_analyticAt_blochBlockMap_stepGamma_zero_levelUnitData_chainLandauConfig`, sorried:
`D(U(B))` is injective on the block near `B = 0` as `D(1)` is, so that the Drazin inverses there
are the inverses of the blocks); and positive definiteness on a fixed finite-dimensional block is
an open condition (`Representation.IsBlochPosDef.eventually_nhds_of_blochBlockMap`). -/
theorem eventually_isBlochPosDef_stepGamma_zero_levelUnitData_windowConfig
    [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ j (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1))),
          ∀ O ∈ (planeWave q).nonzeroBlochPairs, ∀ᶠ B in 𝓝 0,
            ((P.levelUnitData n m j hj (P.windowConfig n m q B)).sets.starRep
                (isTranslationInvariant_sets_torusUnitData _ _) (P.levelTranslationHom n m j)
                (LieSpace G.lieInput_of_compactSpace)).IsBlochPosDef (planeWave q)
              ((P.levelUnitData n m j hj (P.windowConfig n m q B)).stepGamma
                G.lieInput_of_compactSpace 0) O := by
  filter_upwards [eventually_isBlochPosDef_stepGamma_zero_levelUnitData_chainLandauConfig]
    with P h n m j hj q O hO
  exact h n m (planeWaveAverage _ q) (AddMonoidHom.id _) (planeWave q)
    (fun B _ hy ↦ fieldEquiv_translation_planeWaveAverage hy B) O hO j hj

/-- **The plain parametrisation of the blocks near `B = 0`** (Supplement
`S-prop:current-terms`(b), with §2.1, `S-sec:symbols` (ii) and "Cosets", `S-lem:top-representation`;
Core `def:unit-average`(iii), `prop:relative-average`(iii), (iv), `eq:unit-gauge-fixing`): in the
regime, on every torus of the chain, at every level `j ≤ n`, every label `q` of `T^{(n+1)}` and
every coset `𝒪 ≠ ℤp` of `q`, there are normalisations `s > 0`, `c`, `c' ≠ 0`, `a` such that the
blocks at the fields `U(B)` near `B = 0` have the plain parametrisation of these normalisations
(`HasBlochPlainParametrisation`): the plain setting `(D̄_j, Δ_j, L Q^{pl}, restriction, D̄_{j+1})`
of the step, the parametrisation `𝒫` of its constraint by the star bonds with
`Γ_O ∝ 𝒫_Oᵀ (Δ_{j,O} + A_Oᵀ A_O) 𝒫_O`, the solved block `L q`, and the axial gauge fixing of
constant norm.  The normalisations are the powers of `L` and of the spacing which relate the units
of the step to those of the levels; only their independence of `B` matters.

The witnesses are the source's (`LevelBlochPlainSetting`): `M_O` the block of `L · L Q^{pl}`
(`levelBlochPlainStep`), `P'_O` the restriction (`levelBlochRestriction`), `𝒫_O`
(`levelBlochPlainParametrisation`), `ι_O`, `k_O`, `e_O` (`levelBlochStarInclusion`,
`levelBlochCentralInclusion`, `levelBlochCoarseBondsEquiv`) and `t A_O` the axial gauge fixing
(`levelBlochAxialGaugeFixing`), with `c = L`, `c' = L²`, `a = |t| L^{-j}`.  The identities which
do not involve the field hold on the whole torus and pass to the blocks
(`adjoint_levelBlochStarInclusion_comp_levelBlochStarInclusion`, …,
`levelBlochPlainStep_comp_levelBlochCentralInclusion`); the rest is in
`LevelBlochPlainParametrisation`: the plain setting
(`eventually_isLinearGaugeSetting_levelBlochPlain_windowConfig`), the comparison of the plain and
the relative constraints
(`eventually_levelBlochStep_sub_levelBlochPlainStep_mem_range_windowConfig`), the gauge-fixed
parametrisation (`eventually_exists_isGaugeFixedParametrisation_levelBlochPlainParametrisation`)
and the axial Faddeev–Popov determinant
(`eventually_norm_levelBlochAxialGaugeFixing_levelBlochGaugeAction_windowConfig`). -/
theorem eventually_exists_hasBlochPlainParametrisation_windowConfig [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ j (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1))),
          ∀ O ∈ (planeWave q).nonzeroBlochPairs, ∃ s c c' a : ℝ, 0 < s ∧ c' ≠ 0 ∧
            ∀ᶠ B in 𝓝 0, P.HasBlochPlainParametrisation n m j hj (P.towerTranslationHom n m)
              (P.levelTranslationHom n m j) (planeWave q) (P.windowConfig n m q B) O s c c' a := by
  filter_upwards [eventually_isLinearGaugeSetting_levelBlochPlain_windowConfig,
    eventually_levelBlochStep_sub_levelBlochPlainStep_mem_range_windowConfig,
    eventually_exists_isGaugeFixedParametrisation_levelBlochPlainParametrisation,
    eventually_norm_levelBlochAxialGaugeFixing_levelBlochGaugeAction_windowConfig]
    with P hpl hdiff hgf hax n m j hj q O hO
  obtain ⟨s, t, hs, ht, hgf⟩ := hgf n m j hj q O hO
  refine ⟨s, L, (L : ℝ) ^ 2, |t| * ((L : ℝ) ^ j)⁻¹, hs,
    pow_ne_zero 2 (Nat.cast_ne_zero.2 (P.chainScales n m).odd_L.pos.ne'), ?_⟩
  filter_upwards [hpl n m j hj q O hO, hdiff n m j hj q O hO, hgf, hax n m j hj q O hO]
    with B hplB hdiffB hgfB haxB
  set U := P.windowConfig n m q B
  refine ⟨P.levelBlochPlainStep n m j hj (planeWave q) O U,
    P.levelBlochRestriction n m j hj (planeWave q) O,
    P.levelBlochPlainParametrisation n m j hj (planeWave q) O U,
    P.levelBlochStarInclusion n m j hj (planeWave q) O,
    t • P.levelBlochAxialGaugeFixing n m j hj (planeWave q) O U,
    P.levelBlochCentralInclusion n m j hj (planeWave q) O,
    P.levelBlochCoarseBondsEquiv n m j hj (planeWave q) O, hplB, hdiffB, hgfB,
    P.adjoint_levelBlochStarInclusion_comp_levelBlochStarInclusion n m j hj (planeWave q) O,
    P.adjoint_levelBlochCentralInclusion_comp_levelBlochCentralInclusion n m j hj (planeWave q) O,
    P.levelBlochStarInclusion_comp_adjoint_add_levelBlochCentralInclusion_comp_adjoint n m j hj
      (planeWave q) O,
    P.adjoint_levelBlochStarInclusion_comp_levelBlochPlainParametrisation n m j hj (planeWave q) O
      U, P.levelBlochPlainStep_comp_levelBlochCentralInclusion n m j hj (planeWave q) O U,
    fun ω hω ↦ ?_⟩
  rw [LinearMap.smul_apply, norm_smul, haxB ω hω, Real.norm_eq_abs, mul_assoc]

/-- **The Jacobian of the constraint of the step against the one-loop factor is constant near
`B = 0`** (Supplement `S-prop:current-terms`(b): "the integral
`∫ δ(Q̃B') exp[-½ ⟨B', Δ^{(k)}(U, 0) B'⟩] dB'`, which carries the same Jacobian `𝔧(U)`, is
`Z^{(k)}[h]` up to a constant"): in the regime, on every torus of the chain, at every level
`j ≤ n`, every label `q` of `T^{(n+1)}` and every coset `𝒪 ≠ ℤp` of `q`,
`2 log |det (L q)_O| + log det Γ^{(j)}(U(B), 0)_O + 2 log Z^{(j)}[h]_𝒪(U(B))`
(`levelBlochCentralMap`, `levelBlochStepGamma`, `levelBlochOneLoopFactor`) does not depend on `B`
near `0`.  With the Gaussian integral of the block, `Z_𝒪[Δ^{(j)}(U(B), 0)]` is `Z^{(j)}[h]_𝒪(U(B))`
up to a constant factor; every gauge-fixed parametrisation of the block then has a constant
Jacobian (`eventually_exists_isGaugeFixedParametrisation_levelBlochStepGamma`).

This is the source's sentence itself, per Bloch block and in logs: `Z^{(k)}(U) = 𝔧(U)
det(𝒫^* Δ^{(k)} 𝒫)^{-1/2}` with `𝔧(U) = (2π)^{N/2} ∏_c |det(L q_c)|⁻¹`, and the integral at the
current `0`, "which carries the same Jacobian `𝔧(U)`, is `Z^{(k)}[h]` up to a constant", reads
`-log |det (L q)_O| - ½ log det Γ_O = log Z^{(j)}[h]_𝒪 + const` on the block.

**Status: proved from the plain parametrisation of the blocks**
(`eventually_exists_hasBlochPlainParametrisation_windowConfig`), in which the source's
argument takes place: in the plain setting the graph Jacobian, the one-loop factor from the
gauge-fixed parametrisation and the axial Faddeev–Popov determinant give the plain one-loop
factor, and the comparison of the plain and the relative settings gives `Z^{(j)}[h]_𝒪`, all up
to constants fixed by the dimensions of the blocks and the normalisations
(`IsLinearGaugeSetting.two_mul_log_abs_det_add_log_det_add_two_mul_log_oneLoopFactor`). -/
theorem eventuallyConst_levelBlochConstraintJacobian_windowConfig [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ j (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1))),
          ∀ O ∈ (planeWave q).nonzeroBlochPairs,
            EventuallyConst (fun B ↦
              2 * Real.log |LinearMap.det (P.levelBlochCentralMap n m j hj
                  (P.levelTranslationHom n m j) (planeWave q) (P.windowConfig n m q B) O)| +
                Real.log (LinearMap.det (P.levelBlochStepGamma n m j hj
                  (P.levelTranslationHom n m j) (planeWave q) (P.windowConfig n m q B) O)) +
                2 * Real.log (P.levelBlochOneLoopFactor n m (P.towerTranslationHom n m)
                  (planeWave q) (P.windowConfig n m q B) j O)) (𝓝 0) := by
  filter_upwards [eventually_exists_hasBlochPlainParametrisation_windowConfig,
    eventually_isLinearGaugeSetting_levelBlochStep_windowConfig] with P hpl hset n m j hj q O hO
  obtain ⟨s, c, c', a, hs, hc', hB⟩ := hpl n m j hj q O hO
  -- the constant: the dimensions of the blocks do not depend on `B`
  refine eventuallyConst_iff_exists_eventuallyEq.2
    ⟨((Module.finrank ℝ ((siteTranslationRep (P.towerTranslationHom n m j)
        G.lieInput_of_compactSpace).blochBlock (planeWave q) O) : ℝ) -
      Module.finrank ℝ ((siteTranslationRep (P.towerTranslationHom n m (j + 1))
        G.lieInput_of_compactSpace).blochBlock (planeWave q) O)) * Real.log (a ^ 2) -
      Module.finrank ℝ ((bondTranslationRep (P.towerTranslationHom n m (j + 1))
        G.lieInput_of_compactSpace).blochBlock (planeWave q) O) * Real.log (c ^ 2) -
      Module.finrank ℝ (((P.levelSets n m j hj).starRep
        (P.isTranslationInvariant_levelSets n m j hj) (P.levelTranslationHom n m j)
        (LieSpace G.lieInput_of_compactSpace)).blochBlock (planeWave q) O) * Real.log s +
      Module.finrank ℝ ((siteTranslationRep (P.towerTranslationHom n m (j + 1))
        G.lieInput_of_compactSpace).blochBlock (planeWave q) O) * Real.log (c' ^ 2), ?_⟩
  filter_upwards [hB, hset n m j hj q O hO] with B hB hS
  obtain ⟨M, P', C, ι, A, k, e, hM, hQM, hC, hι, hk, hιk, hιC, hMk, hA⟩ := hB
  -- `P'` is onto, so that its kernel has the dimension of the difference of the blocks
  have hr := LinearMap.finrank_range_add_finrank_ker P'
  rw [LinearMap.range_eq_top.2 hM.surjective_P, finrank_top] at hr
  have hP := congrArg (Nat.cast (R := ℝ)) hr
  push_cast at hP
  have key := hS.two_mul_log_abs_det_add_log_det_add_two_mul_log_oneLoopFactor hM hc' hQM hs hC
    hι hk hιk hιC hMk hA
  have hd := CoordinateSets.finrank_blochBlock_starRep_congr (P.levelUnitData_sets n m j hj
    (P.windowConfig n m q B)) (isTranslationInvariant_sets_torusUnitData _ _)
    (P.isTranslationInvariant_levelSets n m j hj) (P.levelTranslationHom n m j)
    (LieSpace G.lieInput_of_compactSpace) (planeWave q) O
  rw [levelBlochOneLoopFactor, key, eq_sub_of_add_eq' hP, hd]

/-- **The form of the step at the current `0` is the gauge-fixed form of the level on the kernel
of the step, with a constant Jacobian** (Supplement `S-prop:current-terms`(b): "At `j = 0` the
argument of `S-lem:top-representation` gives `⟨B', Δ^{(k)}(U, 0) B'⟩ = ⟨B', Δ_k B'⟩ + 𝐆^{(2)}(B')`.
On `{Q̃ B' = 0}` the gauge directions of `Δ_k` are the `ω` which vanish at the sites of `T^{(k+1)}`
… and they shift the linear part `B̃'(y, x)` … by `-i Ad(V^{(k)}(y, x)) ω(x)`, which is orthogonal
at real `V^{(k)}`; so the Gaussian integral over these directions against `e^{-½ 𝐆^{(2)}}` is a
constant, the axial slice has the Faddeev–Popov determinant one, and the integral
`∫ δ(Q̃B') exp[-½ ⟨B', Δ^{(k)}(U, 0) B'⟩] dB'`, which carries the same Jacobian `𝔧(U)`, is
`Z^{(k)}[h]` up to a constant"; the factor `i` of the shift is a source error, see
`eventuallyConst_levelBlochConstraintJacobian_windowConfig`):
in the regime, on every torus of the chain, at every level `j ≤ n`,
every label `q` of `T^{(n+1)}` and every coset `𝒪 ≠ ℤp` of `q`,
there is a number `c` such that for the fields `U(B)` of the cosets of `q` near `B = 0`, the block
`Γ^{(j)}(U(B), 0)_O` (`levelBlochStepGamma`) has a gauge-fixed parametrisation
(`IsGaugeFixedParametrisation`) by the blocks of the operators of the level `j` at `U(B)`
(`levelBlochGaugeAction`, `levelBlochForm`, `levelBlochStep`, `levelBlochGaugeAverage`): a map
`C` from the functions of the coset on the star bonds onto the kernel of the step `Q̃_{j,O}` and a
gauge fixing `A` of the residual gauge directions with `Γ_O = Cᵀ (Δ_{j,O} + Aᵀ A) C`, whose
Jacobians
`2 log |det (L q)_O| + log det(Cᵀ C) + log det((A D_0)ᵀ (A D_0)) - log det(Q̃_{j,O} Q̃_{j,O}ᵀ)`
are `c` (`faddeevPopovOperator`).

**Status: proved from the constancy of the Jacobian against the one-loop factor**
(`eventuallyConst_levelBlochConstraintJacobian_windowConfig`).  With `C` existential, the
identity `Γ_O = Cᵀ (Δ_{j,O} + Aᵀ A) C` is no constraint beyond positivity: the step of the blocks
is a linear setting (`eventually_isLinearGaugeSetting_levelBlochStep_windowConfig`), its
gauge-fixed form is positive definite on `ker Q̃_{j,O}` for every gauge fixing `A` of the residual
gauge directions (`ZeroCouplingSetting.exists_levelBlochGaugeFixing`), `Γ_O` is positive definite
(`eventually_isBlochPosDef_stepGamma_zero_levelUnitData_windowConfig`), and the block of the star
bonds has the dimension of `ker Q̃_{j,O}` (`finrank_blochBlock_levelSets_starRep_add`), so that a
`C` exists by the congruence of positive definite forms
(`IsLinearGaugeSetting.exists_isGaugeFixedParametrisation`).  The Jacobians of every such pair
are then forced by the one-loop factor
(`IsLinearGaugeSetting.log_oneLoopFactor_of_isGaugeFixedParametrisation`):
`log det(Cᵀ C) + log det((A D_0)ᵀ (A D_0)) - log det(Q̃_{j,O} Q̃_{j,O}ᵀ) =
log det Γ_O + 2 log Z^{(j)}[h]_𝒪`, and their constancy in `B` is that of
`2 log |det (L q)_O| + log det Γ_O + 2 log Z^{(j)}[h]_𝒪`.  In particular the constancy of the
Faddeev–Popov determinant of the gauge fixing on `ker P̃_{j,O}`
(`eventually_levelBlochFaddeevPopovDet_windowConfig`) is not needed here: the Faddeev–Popov
determinant of the source, that of the axial slice, enters the plain setting
(`eventually_exists_hasBlochPlainParametrisation_windowConfig`). -/
theorem eventually_exists_isGaugeFixedParametrisation_levelBlochStepGamma
    [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ j (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1))),
          ∀ O ∈ (planeWave q).nonzeroBlochPairs, ∃ c : ℝ, ∀ᶠ B in 𝓝 0,
            P.HasBlochGaugeFixedParametrisation n m j hj (P.towerTranslationHom n m)
              (P.levelTranslationHom n m j) (planeWave q) (P.windowConfig n m q B) O c := by
  filter_upwards [eventuallyConst_levelBlochConstraintJacobian_windowConfig,
    eventually_isLinearGaugeSetting_levelBlochStep_windowConfig,
    eventually_isBlochPosDef_stepGamma_zero_levelUnitData_windowConfig,
    eventually_isTopTranslationInvariant_windowConfig,
    eventually_isBlockRegular_levelUnitData_windowConfig]
    with P hJ hset hpos hinv hreg n m j hj q O hO
  obtain ⟨c, hc⟩ := eventuallyConst_iff_exists_eventuallyEq.1 (hJ n m j hj q O hO)
  refine ⟨c, ?_⟩
  filter_upwards [hc, hset n m j hj q O hO, hpos n m j hj q O hO, hinv n m q, hreg n m q]
    with B hB hS hposB hU hV
  obtain ⟨A, -, hAb⟩ := P.exists_levelBlochGaugeFixing_towerTranslationHom hj hU (hV j hj) O
  have hd := P.finrank_blochBlock_levelSets_starRep_towerTranslationHom_add hj (planeWave q) O
  have hr := LinearMap.finrank_range_add_finrank_ker
    (P.levelBlochStep n m (P.towerTranslationHom n m) (planeWave q) (P.windowConfig n m q B) j O)
  rw [LinearMap.range_eq_top.2 hS.surjective_Q, finrank_top] at hr
  -- `V` is given: unified from the type of `A`, it carries the `Module` instance of a submodule
  obtain ⟨C, hC⟩ := hS.exists_isGaugeFixedParametrisation (V := LinearMap.ker
      (P.levelBlochGaugeAverage n m (P.towerTranslationHom n m) (planeWave q)
        (P.windowConfig n m q B) j O)) hAb
    ((UnitFormData.isSymmetric_stepGamma _).blochBlockMap O)
    (fun _ hx ↦ Representation.inner_blochBlockMap_apply_self_pos hposB hx)
    (by rw [CoordinateSets.finrank_blochBlock_starRep_congr (P.levelUnitData_sets n m j hj _) _
      (P.isTranslationInvariant_levelSets n m j hj)]; omega)
  refine ⟨C, A, hC, ?_⟩
  rw [levelBlochOneLoopFactor, hS.log_oneLoopFactor_of_isGaugeFixedParametrisation hC] at hB
  linarith

/-- **The normalisation of the form at the current `0` is the one-loop factor up to a constant**
(Supplement `S-prop:current-terms`(b): "At `j = 0` the argument of `S-lem:top-representation`
gives `⟨B', Δ^{(k)}(U, 0) B'⟩ = ⟨B', Δ_k B'⟩ + 𝐆^{(2)}(B')` … so the Gaussian integral over these
directions against `e^{-½ 𝐆^{(2)}}` is a constant, the axial slice has the Faddeev–Popov
determinant one, and the integral `∫ δ(Q̃B') exp[-½ ⟨B', Δ^{(k)}(U, 0) B'⟩] dB'`, which carries the
same Jacobian `𝔧(U)`, is `Z^{(k)}[h]` up to a constant"): in the regime, on every torus of the
chain, at every level `j ≤ n`, every label `q` of `T^{(n+1)}` and
every coset `𝒪 ≠ ℤp` of `q`, `log Z^{(j)}_𝒪[Δ^{(j)}(U(B), 0)] - log Z^{(j)}[h]_𝒪(U(B))`
(`levelStepBlochLogNormalisation`, `levelBlochOneLoopFactor`) is constant near `B = 0`.

The Gaussian integral of the block of `Γ(U, 0)` (`log_blochGaussianIntegral_eq_of_isBlochPosDef`,
`eventually_isBlochPosDef_stepGamma_zero_levelUnitData_windowConfig`) is compared with
`Z^{(j)}[h]_𝒪` (`oneLoopFactor`) through the gauge-fixed parametrisation of the block
(`eventually_exists_isGaugeFixedParametrisation_levelBlochStepGamma`,
`IsLinearGaugeSetting.log_oneLoopFactor_of_isGaugeFixedParametrisation`): the two differ by
`d/2 log 2π - c/2`, where the dimension `d` of the block does not depend on `B`.  The step is a
linear gauge setting on the block at the fields `U(B)`
(`eventually_isLinearGaugeSetting_levelBlochStep_windowConfig`). -/
theorem eventuallyConst_levelStepBlochLogNormalisation_sub_log_levelBlochOneLoopFactor
    [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ j (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1))),
          ∀ O ∈ (planeWave q).nonzeroBlochPairs,
            EventuallyConst (fun B ↦ P.levelStepBlochLogNormalisation n m j hj
                (P.levelTranslationHom n m j) (planeWave q) (P.windowConfig n m q B) O -
              Real.log (P.levelBlochOneLoopFactor n m (P.towerTranslationHom n m) (planeWave q)
                (P.windowConfig n m q B) j O)) (𝓝 0) := by
  -- The statement also follows from (★) and `log_blochGaussianIntegral_eq_of_isBlochPosDef`
  -- directly; the proof goes through the gauge-fixed parametrisation of the block, as the source.
  filter_upwards [eventually_exists_isGaugeFixedParametrisation_levelBlochStepGamma,
    eventually_isBlochPosDef_stepGamma_zero_levelUnitData_windowConfig,
    eventually_isLinearGaugeSetting_levelBlochStep_windowConfig]
    with P hgap hpos hset n m j hj q O hO
  obtain ⟨c, hc⟩ := hgap n m j hj q O hO
  refine eventuallyConst_iff_exists_eventuallyEq.2 ⟨(Module.finrank ℝ
      (((P.levelSets n m j hj).starRep (P.isTranslationInvariant_levelSets n m j hj)
        (P.levelTranslationHom n m j) (LieSpace G.lieInput_of_compactSpace)).blochBlock
          (planeWave q) O) : ℝ) / 2 *
      Real.log (2 * Real.pi) - c / 2, ?_⟩
  filter_upwards [hc, hpos n m j hj q O hO, hset n m j hj q O hO] with B hcB hposB hstep
  obtain ⟨C, A, hC, hJ⟩ := hcB
  -- the Gaussian integral of the block, and the one-loop factor from the parametrisation
  rw [levelStepBlochLogNormalisation, UnitFormData.stepBlochLogNormalisation,
    Representation.log_blochGaussianIntegral_eq_of_isBlochPosDef
      (UnitFormData.isSymmetric_stepGamma _) hposB,
    CoordinateSets.finrank_blochBlock_starRep_congr (P.levelUnitData_sets n m j hj _) _
      (P.isTranslationInvariant_levelSets n m j hj), levelBlochOneLoopFactor,
    hstep.log_oneLoopFactor_of_isGaugeFixedParametrisation hC]
  linear_combination (-1 / 2 : ℝ) * hJ

end ZeroCouplingSetting

end CoreLean.WilsonLoop
