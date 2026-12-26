module

public import CoreLean.WilsonLoop.Core.ConstraintJacobian
public import CoreLean.WilsonLoop.Core.FullSeqReFormOperator
public import CoreLean.WilsonLoop.Core.GaugeFixedParametrisation
public import CoreLean.WilsonLoop.Core.LevelBlochGaugeFixing
public import CoreLean.WilsonLoop.Core.LevelBlochParametrisation
public import CoreLean.WilsonLoop.Core.LevelBlochPlainKernel
public import CoreLean.WilsonLoop.Core.LevelBlochPlainSetting
public import CoreLean.WilsonLoop.Core.LevelOperatorsCast
public import CoreLean.WilsonLoop.Core.StepGammaCosets
public import CoreLean.WilsonLoop.Core.StepHessianBridge
public import CoreLean.WilsonLoop.Core.LevelCurrents
public import CoreLean.WilsonLoop.Core.LevelFormLandauOperator
public import CoreLean.WilsonLoop.Core.LevelLandauInvertible
public import CoreLean.WilsonLoop.Core.LevelOperatorsChainOne
public import CoreLean.WilsonLoop.Core.LevelStepBlockOperator
public import CoreLean.WilsonLoop.Core.LevelUnitGaugeAverage
public import CoreLean.WilsonLoop.Core.LevelUnitLattice
public import CoreLean.WilsonLoop.Core.OneLoopFactorComparison
public import CoreLean.WilsonLoop.Core.LevelTwoLinearParts
public import CoreLean.WilsonLoop.Core.LevelTopRepresentation
public import CoreLean.WilsonLoop.Core.PlainCovariance
public import CoreLean.WilsonLoop.Core.UnitGaugeFixingMap
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochBlockGram

/-!
# The plain parametrisation of the blocks of the step: the open steps

Supplement `S-prop:current-terms`(b) computes the Jacobian of the constraint of the step `j + 1`
in the plain setting `(D̄_j, Δ_j, L Q^{pl}, restriction, D̄_{j+1})`, on the Bloch blocks of the
cosets `𝒪 ≠ ℤp` (`S-sec:symbols`, "Cosets").  The maps of this setting on a block are
`LevelBlochPlainSetting`'s; the identities among them which hold on the whole torus are proved
there.  This file states, near `B = 0` at the fields `U(B)` of the window
(`windowConfig`), the steps of the source which involve the field:

* the plain constraint is covariant, `M_O D̄_{j,O} = L² D̄_{j+1,O} P'_O`
  (`eventually_levelBlochPlainStep_comp_levelBlochGaugeAction_windowConfig`; Core
  `prop:relative-average`(iv));
* the plain and the relative constraints differ by coarse gauge directions
  (`eventually_levelBlochStep_sub_levelBlochPlainStep_mem_range_windowConfig`; Core
  `prop:relative-average`(iii), `Q^{pl} = Q - D̄ Λ`);
* the block `(L q)_O` of the map of the central bonds is invertible
  (`eventually_bijective_levelBlochCentralMap_windowConfig`), so that the plain constraint is onto
  on the block (`eventually_surjective_levelBlochPlainStep_windowConfig`);
* the parametrisation `𝒫_O` covers the kernel of the plain constraint
  (`eventually_range_levelBlochPlainParametrisation_windowConfig`);
* with the axial gauge fixing `A_O` it gives
  `Γ^{(j)}(U, 0)_O = 𝒫_Oᵀ (L^{2j} Δ_{j,O} + A_Oᵀ A_O) 𝒫_O`
  (`eventually_levelBlochStepGamma_eq_windowConfig`; `S-lem:top-representation`), that is
  `s Γ^{(j)}(U, 0)_O = 𝒫_Oᵀ (Δ_{j,O} + (t A_O)ᵀ (t A_O)) 𝒫_O` with `s = L^{-2j}`, `t = L^{-j}`
  (`eventually_exists_smul_levelBlochStepGamma_eq_windowConfig`);
* the axial gauge fixing has the constant norm `|A_O D̄_{j,O} ω| = L^{-j} |ω|` on the residual
  gauge parameters (`eventually_norm_levelBlochAxialGaugeFixing_levelBlochGaugeAction_windowConfig`;
  "the axial slice has the Faddeev–Popov determinant one").

The covariance is proved from the identity at a fixed field
(`levelBlochPlainStep_comp_levelBlochGaugeAction`, in `PlainCovariance`), and so are the difference
of the constraints (`levelBlochStep_sub_levelBlochPlainStep`, in `LevelTwoLinearParts`) and the
range of `𝒫_O` (`range_levelBlochPlainParametrisation`, in `LevelBlochPlainKernel`); the
invertibility of `(L q)_O` from the value `L⁻³` of `L q` at `B = 0` and its continuity; the norm of
the axial gauge fixing from the identity at a fixed field
(`norm_levelBlochAxialGaugeFixing_levelBlochGaugeAction`, in `LevelBlochPlainSetting`); the top
representation on the block from the one on the whole torus (`stepGamma_zero_levelUnitData_eq`, in
`LevelTopRepresentation`) by taking blocks (`levelBlochStepGamma_eq_of_stepGamma_eq`).  From them
the file
proves that the plain setting is a linear setting on the block
(`eventually_isLinearGaugeSetting_levelBlochPlain_windowConfig`) and that `𝒫_O`, `t A_O` are a
gauge-fixed parametrisation of it
(`eventually_exists_isGaugeFixedParametrisation_levelBlochPlainParametrisation`); with the
identities of `LevelBlochPlainSetting` they give the plain parametrisation of the blocks
(`eventually_exists_hasBlochPlainParametrisation_windowConfig`, in
`CurrentTermDeterminant`).  The file also holds the blocks `Γ^{(j)}(U, 0)_O`
(`levelBlochStepGamma`) and `(L q)_O` (`levelBlochCentralMap`), and the facts on the data of the
levels at a gauge field (`valForm1L2_levelCurrent`, `gaugeInvariantHessian_levelUnitData`), moved
from `CurrentTermDeterminant`.

## Main definitions

* `ZeroCouplingSetting.levelBlochStepGamma`, `ZeroCouplingSetting.levelBlochCentralMap`: the
  blocks of `Γ^{(j)}(U, 0)` and of the central map `L q`.

## References

* Supplement `S-prop:current-terms` (step (b)), `S-lem:top-representation`, `S-sec:symbols`
  ("Cosets").
* Core `prop:relative-average`(iii), (iv), `def:unit-average`, `eq:unit-gauge-fixing`.
-/

@[expose] public section

open Filter Finset Function Representation
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup Lattices

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-! ### The data of the levels at a gauge field -/

variable {P} in
/-- **The real current of a level reads back as the current of its data** at a gauge field with
values in `G`, whose current has its values in `𝔤` (`current_mem_lie_of_isGField`). -/
theorem valForm1L2_levelCurrent {n m j : ℕ} (hj : j ≤ n) {U : Config N (P.chainScales n m).size}
    (hU : LatticeKappa.IsGField G U) :
    LieSpace.valForm1L2 _ _ (P.levelCurrent n m j hj U) = (P.levelUnitData n m j hj U).J := by
  refine LieSpace.valForm1L2_projForm1L2_of_mem fun μ x ↦ ?_
  rw [levelUnitData_J]
  exact current_mem_lie_of_isGField _ (by simp) ((LatticeKappa.isGField_cast _).2 hU) μ x

variable {P} in
/-- **The real `h` of the data of a level is the `h` of the chain, transported** (Supplement
`S-eq:gauge-invariant-hessian`): the fine lattice of the data of the level `j`
(`SequenceAverages.N0 (levelSeq n m j hj)`) and the lattice `T^{(0)}` of upstream's tower on which
`chainGaugeInvariantHessian` is built (`levelSize n m 0`) are the fine lattice of the torus, with
sizes equal only propositionally (`levelSize_zero_eq_N0_levelSeq`), and `h` at the configuration of
the data is `h(U)` conjugated by the transport of the `𝔤`-valued forms
(`gaugeInvariantHessian_cast`). -/
theorem gaugeInvariantHessian_levelUnitData {n m j : ℕ} (hj : j ≤ n)
    (U : Config N (P.chainScales n m).size) :
    gaugeInvariantHessian G.lieInput_of_compactSpace (P.levelUnitData n m j hj U).U =
      (LieSpace.castForm1L2 G.lieInput_of_compactSpace
          (P.levelSize_zero_eq_N0_levelSeq n m j hj)).toLinearEquiv.conj
        (P.chainGaugeInvariantHessian n m U) := by
  rw [levelUnitData_U, chainGaugeInvariantHessian, towerConfig, ← gaugeInvariantHessian_cast,
    Config.cast_cast]
  -- the two sides differ only in the size `N0 (levelUnitData …).S = N0 (levelSeq …)`
  -- (`levelUnitData_S`), which holds by definition
  rfl


/-! ### The blocks of the operators of the step -/

/-- **The block `Γ^{(j)}(U, 0)_O`** of the operator of the form of the step `j + 1` at the current
`0` (`UnitFormData.stepGamma`) on the functions of the coset `O` on the star bonds, the operator of
the Gaussian integral of `levelStepBlochLogNormalisation`. -/
abbrev levelBlochStepGamma (n m j : ℕ) (hj : j ≤ n) {H : Type*} [AddCommGroup H] [Fintype H]
    (φ : H →+ Site ((P.chainScales n m).cellNum (j + 1))) (ψ₀ : AddChar H ℂ)
    (U : Config N (P.chainScales n m).size)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :=
  Representation.blochBlockMap ((P.levelUnitData n m j hj U).sets.starRep
      (isTranslationInvariant_sets_torusUnitData _ U) φ (LieSpace G.lieInput_of_compactSpace))
    ((P.levelUnitData n m j hj U).sets.starRep
      (isTranslationInvariant_sets_torusUnitData _ U) φ (LieSpace G.lieInput_of_compactSpace))
    ψ₀ ((P.levelUnitData n m j hj U).stepGamma G.lieInput_of_compactSpace 0) O

/-- **The block `(L q)_O` of the map of the central bonds** of the step `j + 1`
(`UnitFormData.centralMap`) on the functions of the coset `O` on the bonds `𝖼'`, whose determinant
is the Jacobian of the constraint in `levelStepBlochLogNormalisation`. -/
abbrev levelBlochCentralMap (n m j : ℕ) (hj : j ≤ n) {H : Type*} [AddCommGroup H] [Fintype H]
    (φ : H →+ Site ((P.chainScales n m).cellNum (j + 1))) (ψ₀ : AddChar H ℂ)
    (U : Config N (P.chainScales n m).size)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :=
  Representation.blochBlockMap ((P.levelUnitData n m j hj U).sets.coarseRep
      (isTranslationInvariant_sets_torusUnitData _ U) φ (LieSpace G.lieInput_of_compactSpace))
    ((P.levelUnitData n m j hj U).sets.coarseRep
      (isTranslationInvariant_sets_torusUnitData _ U) φ (LieSpace G.lieInput_of_compactSpace))
    ψ₀ ((P.levelUnitData n m j hj U).centralMap G.lieInput_of_compactSpace) O

/-! ### The open steps near `B = 0` -/

/-- **The plain constraint is covariant on the block** (Core `prop:relative-average`(iv): the
plain average is covariant, `Q^{pl} D λ = D̄ (λ|_{T^{(j+1)}})`; Supplement
`S-prop:current-terms`(b)): in the regime, on every torus of the chain, at every level `j ≤ n`,
every label `q` of `T^{(n+1)}` and every coset `𝒪 ≠ ℤp` of `q`, near `B = 0`,
`M_O D̄_{j,O} = L² D̄_{j+1,O} P'_O`, the factor `L²` being that of the normalisation `L² Q` of the
steps of the levels (`levelPlainStep`).

The fields of the window are invariant under `T_p`, and the configurations of their levels have
their values in `G` and the loops of their bonds strictly inside the ball
(`eventually_isTopTranslationInvariant_windowConfig`,
`eventually_isBlockRegular_levelUnitData_windowConfig`,
`eventually_isRealRegime_levelUnitData_chainLandauConfig`); at such a field the covariance holds on
the whole torus (`levelPlainStep_comp_chainLevelGaugeAction`, from upstream's
`RelativeAverage.Qpl_D`) and on the blocks (`levelBlochPlainStep_comp_levelBlochGaugeAction`). -/
theorem eventually_levelBlochPlainStep_comp_levelBlochGaugeAction_windowConfig
    [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ j (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1))),
          ∀ O ∈ (planeWave q).nonzeroBlochPairs, ∀ᶠ B in 𝓝 0,
            P.levelBlochPlainStep n m j hj (planeWave q) O (P.windowConfig n m q B) ∘ₗ
                P.levelBlochGaugeAction n m (P.towerTranslationHom n m) (planeWave q)
                  (P.windowConfig n m q B) j O =
              ((L : ℝ) ^ 2 •
                  P.levelBlochGaugeAction n m (P.towerTranslationHom n m) (planeWave q)
                    (P.windowConfig n m q B) (j + 1) O) ∘ₗ
                P.levelBlochRestriction n m j hj (planeWave q) O := by
  filter_upwards [eventually_isTopTranslationInvariant_windowConfig,
    eventually_isBlockRegular_levelUnitData_windowConfig,
    eventually_isRealRegime_levelUnitData_chainLandauConfig] with P hinv hreg hR n m j hj q O _
  filter_upwards [hinv n m q, hreg n m q, (tendsto_planeWaveAverage_nhds_zero _ q).eventually
    (hR n m ⟨j, Nat.lt_succ_of_le hj⟩)] with B hU hV hRB
  exact levelBlochPlainStep_comp_levelBlochGaugeAction hU hRB.avgLoopsLtIn (hV j hj).isGField O

/-- **The plain and the relative constraints differ by coarse gauge directions on the block**
(Core `prop:relative-average`(iii): `Q^{pl} = Q - D̄ Λ`; Supplement `S-sec:symbols` (ii)): in the
regime, on every torus of the chain, at every level `j ≤ n`, every label `q` of `T^{(n+1)}` and
every coset `𝒪 ≠ ℤp` of `q`, near `B = 0`, `Q̃_{j,O} x - M_O x ∈ ran D̄_{j+1,O}` for every `x`.

At a fixed field this is `levelBlochStep_sub_levelBlochPlainStep`: on the whole torus
`Q̃_j - M = D̄_{j+1} (L^{j+2} Λ(M^j(U)))` (`chainLevelStep_sub_levelPlainStep`, from
`RelativeAverage.two_linear_parts`), and `D̄_{j+1}` commutes with `T_p`.  Its conditions hold near
`B = 0`: `U(B)` is invariant under `T_p` (`eventually_isTopTranslationInvariant_windowConfig`),
its averaged configurations are regular at their steps
(`eventually_isRegularStep_Mpow_chainLandauConfig`) and have their loops strictly inside the ball of
radius `r` (`eventually_isRealRegime_levelUnitData_chainLandauConfig`), and it has its values in `G`
(`eventually_isGField_levelLandauConfig`), hence so do its averages
(`MultiscaleAverages.isGField_Mpow_inBall`). -/
theorem eventually_levelBlochStep_sub_levelBlochPlainStep_mem_range_windowConfig
    [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ j (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1))),
          ∀ O ∈ (planeWave q).nonzeroBlochPairs, ∀ᶠ B in 𝓝 0, ∀ x,
            P.levelBlochStep n m (P.towerTranslationHom n m) (planeWave q)
                (P.windowConfig n m q B) j O x -
              P.levelBlochPlainStep n m j hj (planeWave q) O (P.windowConfig n m q B) x ∈
              LinearMap.range (P.levelBlochGaugeAction n m (P.towerTranslationHom n m)
                (planeWave q) (P.windowConfig n m q B) (j + 1) O) := by
  filter_upwards [eventually_isTopTranslationInvariant_windowConfig,
    eventually_isRealRegime_levelUnitData_chainLandauConfig,
    eventually_isRegularStep_Mpow_chainLandauConfig] with P hinv hR hreg n m j hj q O _
  filter_upwards [hinv n m q,
    (tendsto_planeWaveAverage_nhds_zero _ q).eventually (hR n m ⟨j, Nat.lt_succ_of_le hj⟩),
    (tendsto_planeWaveAverage_nhds_zero _ q).eventually (hreg n m),
    (tendsto_planeWaveAverage_nhds_zero _ q).eventually
      (P.eventually_isGField_levelLandauConfig n m n le_rfl)]
    with B hU hRB hregB hGB x
  exact ⟨_, (LinearMap.congr_fun (levelBlochStep_sub_levelBlochPlainStep hU (hregB j hj)
    hRB.avgLoopsLtIn (MultiscaleAverages.isGField_Mpow_inBall P.isLogRadius
      (P.le_chainScales_k m (Nat.succ_le_succ hj)) ((LatticeKappa.isGField_cast _).2 hGB)) O)
    x).symm⟩

/-- **The block `(L q)_O` of the map of the central bonds is invertible near `B = 0`**
(Supplement `S-sec:symbols`, "Cosets": the plain constraint is onto on the block): in the regime,
on every torus of the chain, at every level `j ≤ n`, every label `q` of `T^{(n+1)}` and every
coset `𝒪 ≠ ℤp` of `q`, the block `(L q)_O` (`levelBlochCentralMap`) is bijective near `B = 0`.

At `B = 0` the average is trivial and `L q = L⁻³` (`eventually_levelCentralOperator_zero`), which
is invertible and commutes with `T_p`; `L q` is analytic, hence continuous, in the field
(`eventually_analyticAt_levelCentralOperator`), and so are the averages over `T_p`, so that near
`B = 0` the blocks of `L q` at the fields of the window are invertible
(`Representation.eventually_isUnit_blochBlockMapL`). -/
theorem eventually_bijective_levelBlochCentralMap_windowConfig [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ j (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1))),
          ∀ O ∈ (planeWave q).nonzeroBlochPairs, ∀ᶠ B in 𝓝 0,
            Bijective (P.levelBlochCentralMap n m j hj (P.levelTranslationHom n m j) (planeWave q)
              (P.windowConfig n m q B) O) := by
  filter_upwards [eventually_analyticAt_levelCentralOperator, eventually_levelCentralOperator_zero]
    with P hA h0 n m j hj q O _
  let j' : Fin (n + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  let ρ := P.levelCoarseRep n m j hj (P.levelTranslationHom n m j)
  have hc : ContinuousAt (fun B ↦ P.levelCentralOperator n m j' (planeWaveAverage _ q B)) 0 :=
    (hA n m j').continuousAt.comp_of_eq (planeWaveAverage _ q).continuous.continuousAt
      (map_zero _)
  have hL : ((L : ℝ) ^ 3)⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (P.chainScales n m).odd_L.pos.ne'))
  have hk : ρ.IsKerIntertwining ρ (planeWave q)
      (P.levelCentralOperator n m j' (planeWaveAverage _ q 0) : _ →ₗ[ℝ] _) := by
    rw [map_zero, h0 n m j', ContinuousLinearMap.toLinearMap_smul,
      ContinuousLinearMap.toLinearMap_one]
    exact isKerIntertwining_iff_commute.2 fun y _ ↦ (Commute.one_left _).smul_left _
  have hu : IsUnit (P.levelCentralOperator n m j' (planeWaveAverage _ q 0)) := by
    rw [map_zero, h0 n m j', ← Algebra.algebraMap_eq_smul_one]
    exact (isUnit_iff_ne_zero.2 hL).map _
  filter_upwards [eventually_isUnit_blochBlockMapL hc hk hu O] with B hB
  exact (Module.End.isUnit_iff _).1 (hB.map (Module.End.toContinuousLinearMap _).symm)

/-! ### The plain setting on the block -/

/-- **The plain constraint is onto on the block near `B = 0`** (Supplement `S-sec:symbols`,
"Cosets"): its solved block `M_O k_O` is `L e_O (L q)_O`
(`levelBlochPlainStep_comp_levelBlochCentralInclusion`), `e_O` is an isometry and `(L q)_O` is
invertible (`eventually_bijective_levelBlochCentralMap_windowConfig`). -/
theorem eventually_surjective_levelBlochPlainStep_windowConfig [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ j (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1))),
          ∀ O ∈ (planeWave q).nonzeroBlochPairs, ∀ᶠ B in 𝓝 0,
            Surjective
              (P.levelBlochPlainStep n m j hj (planeWave q) O (P.windowConfig n m q B)) := by
  filter_upwards [eventually_bijective_levelBlochCentralMap_windowConfig]
    with P hcen n m j hj q O hO
  filter_upwards [hcen n m j hj q O hO] with B hcenB z
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (P.chainScales n m).odd_L.pos.ne'
  obtain ⟨y, hy⟩ := hcenB.2
    ((P.levelBlochCoarseBondsEquiv n m j hj (planeWave q) O).symm ((L : ℝ)⁻¹ • z))
  refine ⟨P.levelBlochCentralInclusion n m j hj (planeWave q) O y, (LinearMap.congr_fun
    (P.levelBlochPlainStep_comp_levelBlochCentralInclusion n m j hj (planeWave q) O _) y).trans ?_⟩
  change (L : ℝ) • P.levelBlochCoarseBondsEquiv n m j hj (planeWave q) O
    (P.levelBlochCentralMap n m j hj (P.levelTranslationHom n m j) (planeWave q)
      (P.windowConfig n m q B) O y) = z
  rw [hy, LinearIsometryEquiv.apply_symm_apply, smul_inv_smul₀ hL]

/-- **The plain setting of the step is a linear setting on the block near `B = 0`** (Supplement
`S-prop:current-terms`(b), §2.1: the plain linear setting `(D̄_j, Δ_j, L Q^{pl}, restriction,
D̄_{j+1})`; `S-eq:linear-setting`): in the regime, on every torus of the chain, at every level
`j ≤ n`, every label `q` of `T^{(n+1)}` and every coset `𝒪 ≠ ℤp` of `q`, near `B = 0`,
`(D̄_{j,O}, Δ_{j,O}, M_O, P'_O, L² D̄_{j+1,O})` satisfies `S-eq:linear-setting`
(`IsLinearGaugeSetting`).  The parts which do not involve the constraint are those of the relative
setting of the step (`eventually_isLinearGaugeSetting_levelBlochStep_windowConfig`);
`P'_O P'_Oᵀ = 1` (`levelBlochRestriction_comp_adjoint`); the plain constraint is covariant
(`eventually_levelBlochPlainStep_comp_levelBlochGaugeAction_windowConfig`) and onto
(`eventually_surjective_levelBlochPlainStep_windowConfig`). -/
theorem eventually_isLinearGaugeSetting_levelBlochPlain_windowConfig [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ j (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1))),
          ∀ O ∈ (planeWave q).nonzeroBlochPairs, ∀ᶠ B in 𝓝 0,
            IsLinearGaugeSetting
              (P.levelBlochGaugeAction n m (P.towerTranslationHom n m) (planeWave q)
                (P.windowConfig n m q B) j O)
              (P.levelBlochForm n m (P.towerTranslationHom n m) (planeWave q)
                (P.windowConfig n m q B) j O)
              (P.levelBlochPlainStep n m j hj (planeWave q) O (P.windowConfig n m q B))
              (P.levelBlochRestriction n m j hj (planeWave q) O)
              ((L : ℝ) ^ 2 • P.levelBlochGaugeAction n m (P.towerTranslationHom n m) (planeWave q)
                (P.windowConfig n m q B) (j + 1) O) := by
  filter_upwards [eventually_isLinearGaugeSetting_levelBlochStep_windowConfig,
    eventually_levelBlochPlainStep_comp_levelBlochGaugeAction_windowConfig,
    eventually_surjective_levelBlochPlainStep_windowConfig] with P hS hcov hsurj n m j hj q O hO
  filter_upwards [hS n m j hj q O hO, hcov n m j hj q O hO, hsurj n m j hj q O hO]
    with B hSB hcovB hsurjB
  have hL : (L : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.2 (P.chainScales n m).odd_L.pos.ne')
  exact
    { isPositive_h := hSB.isPositive_h
      h_comp_D := hSB.h_comp_D
      P_comp_adjoint := P.levelBlochRestriction_comp_adjoint n m j hj (planeWave q) O
      Q_comp_D := hcovB
      injective_D := hSB.injective_D
      injective_Dbar := fun _ _ hxy ↦ hSB.injective_Dbar (smul_right_injective _ hL hxy)
      inner_pos := hSB.inner_pos
      surjective_Q := hsurjB }

/-- **The parametrisation covers the kernel of the plain constraint on the block** (Core
`def:unit-average`(iii): `C` maps the functions on the star bonds onto the solutions of the linear
constraint; Supplement `S-prop:current-terms`(b)): in the regime, on every torus of the chain, at
every level `j ≤ n`, every label `q` of `T^{(n+1)}` and every coset `𝒪 ≠ ℤp` of `q`, near
`B = 0`, `range 𝒫_O = ker M_O`.

Near `B = 0` the field `U(B)` of the window is invariant under `T_p`
(`eventually_isTopTranslationInvariant_windowConfig`) and has its values in `G`
(`eventually_isGField_levelLandauConfig`), and the average of the data of the level at `U(B)` is
real (`eventually_isRealRegime_levelUnitData_chainLandauConfig`, its field `isRealUnitAverage`); at
such a field `range 𝒫_O = ker M_O` (`range_levelBlochPlainParametrisation`: `M_O 𝒫_O = 0`, `𝒫_O` is
a graph over the star bonds, and `M_O` is injective on the central bonds, where it is the invertible
block `(L q)_O`). -/
theorem eventually_range_levelBlochPlainParametrisation_windowConfig [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ j (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1))),
          ∀ O ∈ (planeWave q).nonzeroBlochPairs, ∀ᶠ B in 𝓝 0,
            LinearMap.range (P.levelBlochPlainParametrisation n m j hj (planeWave q) O
                (P.windowConfig n m q B)) =
              LinearMap.ker (P.levelBlochPlainStep n m j hj (planeWave q) O
                (P.windowConfig n m q B)) := by
  filter_upwards [eventually_isTopTranslationInvariant_windowConfig,
    eventually_isRealRegime_levelUnitData_chainLandauConfig] with P hinv hR n m j hj q O _
  filter_upwards [hinv n m q,
    (tendsto_planeWaveAverage_nhds_zero _ q).eventually
      (P.eventually_isGField_levelLandauConfig n m n le_rfl),
    (tendsto_planeWaveAverage_nhds_zero _ q).eventually (hR n m ⟨j, Nat.lt_succ_of_le hj⟩)]
    with B hU hGB hRB
  exact range_levelBlochPlainParametrisation O hGB hU hRB.isRealUnitAverage

/-! ### The top representation on the block -/

/-- The normalisations of the top representation: for `t² = c⁻¹`,
`c⁻¹ fᵀ (c Δ + Aᵀ A) f = fᵀ (Δ + (t A)ᵀ (t A)) f`. -/
private theorem smul_adjoint_comp_add_adjoint_comp {E F W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {f : E →ₗ[ℝ] F} {Δ : F →ₗ[ℝ] F} {A : F →ₗ[ℝ] W} {c t : ℝ} (hc : c ≠ 0) (ht : t * t = c⁻¹) :
    c⁻¹ • (f.adjoint ∘ₗ (c • Δ + A.adjoint ∘ₗ A) ∘ₗ f) =
      f.adjoint ∘ₗ (Δ + (t • A).adjoint ∘ₗ (t • A)) ∘ₗ f := by
  rw [map_smulₛₗ, starRingEnd_apply, star_trivial, LinearMap.smul_comp, LinearMap.comp_smul,
    smul_smul, ht, ← LinearMap.comp_smul, ← LinearMap.smul_comp, smul_add, smul_smul,
    inv_mul_cancel₀ hc, one_smul]

variable {P} in
/-- **The blocks of the top representation** (Supplement `S-lem:top-representation`,
`S-sec:symbols`, "Cosets"): at a gauge field `U` with values in `G` invariant under the translations
`T_p` of the kernel of a character `ψ₀` of the top lattice, the identity
`Γ^{(j)}(U, 0) = 𝒫ᵀ (L^{2j} B̃(U) + Aᵀ A) 𝒫` of the whole torus
(`stepGamma_zero_levelUnitData_eq`) gives on every block `O`

`Γ^{(j)}(U, 0)_O = 𝒫_Oᵀ (L^{2j} B̃(U)_O + A_Oᵀ A_O) 𝒫_O`:

`𝒫`, `B̃(U)` and `A` commute with `T_p` (`isKerIntertwining_levelPlainParametrisation`,
`isKerIntertwining_levelBlockOperator`, `isKerIntertwining_levelAxialGaugeFixing`), so the block of
the composite is the composite of the blocks
(`Representation.IsKerIntertwining.blochBlockMap_comp`, `Representation.adjoint_blochBlockMap`),
and the block of `A` takes its values in the residual gauge parameters `ker P'_O`
(`coe_levelBlochAxialGaugeFixing_apply`), on which `A_O` is read; the inclusion of `ker P'_O`
being an isometry, the Gram operators agree. -/
theorem levelBlochStepGamma_eq_of_stepGamma_eq {n m j : ℕ} (hj : j ≤ n)
    {ψ₀ : AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ}
    {U : Config N (P.chainScales n m).size} (hUG : LatticeKappa.IsGField G U)
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U y)
    (hΓ : (P.levelUnitData n m j hj U).stepGamma G.lieInput_of_compactSpace 0 =
      (P.levelPlainParametrisation n m j hj U).adjoint ∘ₗ
        ((L : ℝ) ^ (2 * j) • P.levelBlockOperator n m j U +
          (P.levelAxialGaugeFixing n m j hj U).adjoint ∘ₗ P.levelAxialGaugeFixing n m j hj U) ∘ₗ
        P.levelPlainParametrisation n m j hj U)
    (O : Finset (AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ ⧸
      AddSubgroup.zmultiples ψ₀)) :
    P.levelBlochStepGamma n m j hj (P.levelTranslationHom n m j) ψ₀ U O =
      (P.levelBlochPlainParametrisation n m j hj ψ₀ O U).adjoint ∘ₗ
        ((L : ℝ) ^ (2 * j) •
            blochBlockMap (bondTranslationRep (P.towerTranslationHom n m j)
                G.lieInput_of_compactSpace)
              (bondTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace) ψ₀
              (P.levelBlockOperator n m j U) O +
          LinearMap.adjoint (F := LinearMap.ker (P.levelBlochRestriction n m j hj ψ₀ O))
            (P.levelBlochAxialGaugeFixing n m j hj ψ₀ O U) ∘ₗ
            P.levelBlochAxialGaugeFixing n m j hj ψ₀ O U) ∘ₗ
        P.levelBlochPlainParametrisation n m j hj ψ₀ O U := by
  have h𝒫 := isKerIntertwining_levelPlainParametrisation (hj := hj) hUG hU
  have hA : (bondTranslationRep (P.towerTranslationHom n m j)
      G.lieInput_of_compactSpace).IsKerIntertwining
        (siteTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace) ψ₀
        (P.levelAxialGaugeFixing n m j hj U) :=
    P.isKerIntertwining_levelAxialGaugeFixing n m j hj (θ := AddMonoidHom.id _) hU
  have hB : (bondTranslationRep (P.towerTranslationHom n m j)
      G.lieInput_of_compactSpace).IsKerIntertwining
        (bondTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace) ψ₀
        (P.levelBlockOperator n m j U) :=
    isKerIntertwining_levelBlockOperator (θ := AddMonoidHom.id _) hU (by omega)
  -- the block of `A` is `A_O` followed by the inclusion of `ker P'_O`, an isometry
  have hAO : blochBlockMap (bondTranslationRep (P.towerTranslationHom n m j)
      G.lieInput_of_compactSpace)
        (siteTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace) ψ₀
        (P.levelAxialGaugeFixing n m j hj U) O =
      (LinearMap.ker (P.levelBlochRestriction n m j hj ψ₀ O)).subtypeₗᵢ.toLinearMap ∘ₗ
        P.levelBlochAxialGaugeFixing n m j hj ψ₀ O U :=
    LinearMap.ext fun x ↦ (coe_levelBlochAxialGaugeFixing_apply hU x).symm
  unfold levelBlochStepGamma
  rw [hΓ]
  change blochBlockMap (P.levelStarRep n m j hj (P.levelTranslationHom n m j))
    (P.levelStarRep n m j hj (P.levelTranslationHom n m j)) ψ₀ _ O = _
  exact h𝒫.blochBlockMap_adjoint_comp_smul_add_adjoint_comp_comp hB hA isUnitary_bondTranslationRep
    isUnitary_siteTranslationRep _ hAO

/-- **The top representation on the block** (Supplement `S-lem:top-representation`,
`S-prop:current-terms`(b): "`⟨B', Δ^{(k)}(U, 0) B'⟩ = ⟨B', Δ_k B'⟩ + 𝐆^{(2)}(B')`"; Core
`def:unit-average`(iii), `eq:unit-gauge-fixing`): in the regime, on every torus of the chain, at
every level `j ≤ n`, every label `q` of `T^{(n+1)}` and every coset `𝒪 ≠ ℤp` of `q`, near `B = 0`

`Γ^{(j)}(U, 0)_O = 𝒫_Oᵀ (L^{2j} Δ_{j,O} + A_Oᵀ A_O) 𝒫_O`.

The factor `L^{2j} = (a_j / a₀)²` converts the units of the level, in which `Δ_j` is the form of
the chain on the `ℓ²` fields, to those of the unit lattice of the step: the block operator
`(Q G₁ Q^*)⁻¹ - 𝖺` of the step is `a₀⁻²` times that of the chain
(`compressL2_blockOperator_levelUnitData_one_eq_levelBlockOperatorOne` at `U = 1`), the embedding
of the unit lattice into the layer `T^{(j)}` is `a_j⁻¹` times an isometry
(`projL2_levelUnitData_embed_valForm1L2`), and the pairing of the layer carries `a_j⁴`.  The
gauge-fixing form `𝐆^{(2)}` is read on the unit lattice itself, without a factor.

The first term `⟨B', ((Q G₁ Q^*)⁻¹ - 𝖺) B'⟩` of the form at the current `0` (`stepUnitForm`,
`stepUnitForm_zero`) is `L^{2j}` times the block operator `(Q̃ Δ_𝖺(U)ᴰ Q̃ᵀ)ᴰ - L^{-2j}` of the
chain on the whole torus, with Drazin inverses `ᴰ`
(`eventually_compressL2_blockOperatorOf_stepG1_zero_windowConfig`), whose block on `O ≠ ℤp` is the
level form `Δ_{j,O}`: there the Drazin inverses are the inverses, the operators being a linear
gauge setting
(`eventually_levelBlochForm_eq_blochBlockMap_levelBlockOperator_windowConfig`; the source applies
the representation on the whole torus, where its hypotheses `S-eq:linear-setting` fail on `ℤp`),
through the bridges between the
complex operators of the step and the real ones of the chain
(`PairConcrete.Data.gaugeParameter_valForm1L2`, …, `gaugeInvariantHessian_levelUnitData`,
`hessianDifference_cast`), and the gauge-fixing form `𝐆^{(2)}` (`unitGaugeForm`, all the sites of
`T^{(j+1)}` by `gaugeSites_torusUnitData`) is `|A B'|²` where the transports preserve `𝔤`
(`unitGaugeForm_valForm1L2_self`, `exists_unitTransportsPreserveLie_of_regularField`), which is
`|A_O B'|²` on the block (`coe_levelBlochAxialGaugeFixing_apply`); the blocks of the composites are
the composites of the blocks.  In Lean: the identity on the whole torus
(`eventually_stepGamma_zero_levelUnitData_windowConfig`) taken on the block
(`levelBlochStepGamma_eq_of_stepGamma_eq`), whose block operator is the level form
(`eventually_levelBlochForm_eq_blochBlockMap_levelBlockOperator_windowConfig`). -/
theorem eventually_levelBlochStepGamma_eq_windowConfig [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ j (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1))),
          ∀ O ∈ (planeWave q).nonzeroBlochPairs, ∀ᶠ B in 𝓝 0,
            P.levelBlochStepGamma n m j hj (P.levelTranslationHom n m j) (planeWave q)
                (P.windowConfig n m q B) O =
              (P.levelBlochPlainParametrisation n m j hj (planeWave q) O
                  (P.windowConfig n m q B)).adjoint ∘ₗ
                ((L : ℝ) ^ (2 * j) • P.levelBlochForm n m (P.towerTranslationHom n m) (planeWave q)
                    (P.windowConfig n m q B) j O +
                  LinearMap.adjoint (F := LinearMap.ker
                      (P.levelBlochRestriction n m j hj (planeWave q) O))
                    (P.levelBlochAxialGaugeFixing n m j hj (planeWave q) O
                      (P.windowConfig n m q B)) ∘ₗ
                    P.levelBlochAxialGaugeFixing n m j hj (planeWave q) O
                      (P.windowConfig n m q B)) ∘ₗ
                P.levelBlochPlainParametrisation n m j hj (planeWave q) O
                  (P.windowConfig n m q B) := by
  filter_upwards [eventually_stepGamma_zero_levelUnitData_windowConfig,
    eventually_levelBlochForm_eq_blochBlockMap_levelBlockOperator_windowConfig,
    eventually_isTopTranslationInvariant_windowConfig] with P hΓ hF hinv n m j hj q O hO
  filter_upwards [hΓ n m j hj q, hF n m j hj q O hO, hinv n m q,
    (tendsto_planeWaveAverage_nhds_zero _ q).eventually
      (P.eventually_isGField_levelLandauConfig n m n le_rfl)] with B hΓB hFB hU hGB
  rw [hFB]
  exact levelBlochStepGamma_eq_of_stepGamma_eq hj hGB hU hΓB O

/-- **The top representation on the block, with normalisations** (Supplement
`S-lem:top-representation`, `S-prop:current-terms`(b)): there are `s > 0` and `t ≠ 0` such that near
`B = 0` `s Γ^{(j)}(U, 0)_O = 𝒫_Oᵀ (Δ_{j,O} + (t A_O)ᵀ (t A_O)) 𝒫_O`, the form of a gauge-fixed
parametrisation (`eventually_exists_isGaugeFixedParametrisation_levelBlochPlainParametrisation`):
`s = L^{-2j}` and `t = L^{-j}` (`eventually_levelBlochStepGamma_eq_windowConfig`). -/
theorem eventually_exists_smul_levelBlochStepGamma_eq_windowConfig [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ j (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1))),
          ∀ O ∈ (planeWave q).nonzeroBlochPairs, ∃ s t : ℝ, 0 < s ∧ t ≠ 0 ∧ ∀ᶠ B in 𝓝 0,
            s • P.levelBlochStepGamma n m j hj (P.levelTranslationHom n m j) (planeWave q)
                (P.windowConfig n m q B) O =
              (P.levelBlochPlainParametrisation n m j hj (planeWave q) O
                  (P.windowConfig n m q B)).adjoint ∘ₗ
                (P.levelBlochForm n m (P.towerTranslationHom n m) (planeWave q)
                    (P.windowConfig n m q B) j O +
                  LinearMap.adjoint (F := LinearMap.ker
                      (P.levelBlochRestriction n m j hj (planeWave q) O))
                    (t • P.levelBlochAxialGaugeFixing n m j hj (planeWave q) O
                      (P.windowConfig n m q B)) ∘ₗ
                    (t • P.levelBlochAxialGaugeFixing n m j hj (planeWave q) O
                      (P.windowConfig n m q B))) ∘ₗ
                P.levelBlochPlainParametrisation n m j hj (planeWave q) O
                  (P.windowConfig n m q B) := by
  filter_upwards [eventually_levelBlochStepGamma_eq_windowConfig] with P hP n m j hj q O hO
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (by have := P.three_le_L; omega)
  refine ⟨((L : ℝ) ^ (2 * j))⁻¹, ((L : ℝ) ^ j)⁻¹, by positivity, by positivity, ?_⟩
  filter_upwards [hP n m j hj q O hO] with B hB
  rw [hB]
  exact smul_adjoint_comp_add_adjoint_comp (by positivity) (by rw [← mul_inv, ← pow_add, two_mul])

/-- **The axial gauge fixing has constant norm on the residual gauge parameters of the block**
(Supplement `S-prop:current-terms`(b): "the gauge directions of `Δ_k` are the `ω` which vanish at
the sites of `T^{(k+1)}` … the axial slice has the Faddeev–Popov determinant one"): in the regime,
on every torus of the chain, at every level `j ≤ n`, every label `q` of `T^{(n+1)}` and every
coset `𝒪 ≠ ℤp` of `q`, near `B = 0`, `|A_O D̄_{j,O} ω| = L^{-j} |ω|` for `ω ∈ ker P'_O`, `L^j` the
spacing of the level.

The fields of the window are block-regular and invariant under the translations of the top lattice
(`eventually_isBlockRegular_levelUnitData_windowConfig`,
`eventually_isTopTranslationInvariant_windowConfig`), and at such a field the identity holds on
every block (`norm_levelBlochAxialGaugeFixing_levelBlochGaugeAction`): on the block the maps are
restrictions of the maps of the torus, and there `A D̄_j ω` is the gauge fixing of the unit lattice
at `D_{L^j} ω`, whose norm on the gauge parameters which vanish at the centres is `L^{-j} |ω|`. -/
theorem eventually_norm_levelBlochAxialGaugeFixing_levelBlochGaugeAction_windowConfig
    [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ j (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1))),
          ∀ O ∈ (planeWave q).nonzeroBlochPairs, ∀ᶠ B in 𝓝 0,
            ∀ ω ∈ LinearMap.ker (P.levelBlochRestriction n m j hj (planeWave q) O),
              ‖P.levelBlochAxialGaugeFixing n m j hj (planeWave q) O (P.windowConfig n m q B)
                  (P.levelBlochGaugeAction n m (P.towerTranslationHom n m) (planeWave q)
                    (P.windowConfig n m q B) j O ω)‖ = ((L : ℝ) ^ j)⁻¹ * ‖ω‖ := by
  filter_upwards [eventually_isTopTranslationInvariant_windowConfig,
    eventually_isBlockRegular_levelUnitData_windowConfig] with P hinv hreg n m j hj q O _
  filter_upwards [hinv n m q, hreg n m q] with B hU hV ω hω
  exact norm_levelBlochAxialGaugeFixing_levelBlochGaugeAction hU (hV j hj) hω

/-- **The gauge-fixed parametrisation of the plain constraint on the block** (Supplement
`S-lem:top-representation`, `S-prop:current-terms`(b); Core `def:unit-average`(iii),
`eq:unit-gauge-fixing`): in the regime, on every torus of the chain, at every level `j ≤ n`, every
label `q` of `T^{(n+1)}` and every coset `𝒪 ≠ ℤp` of `q`, there are normalisations `s > 0` and
`t ≠ 0` such that near `B = 0` the parametrisation `𝒫_O` and the axial gauge fixing `t A_O` are a
gauge-fixed parametrisation of the plain constraint `M_O` with the operator `s Γ^{(j)}(U, 0)_O`
(`IsGaugeFixedParametrisation`).

`𝒫_O` is injective, a graph over the star bonds
(`adjoint_levelBlochStarInclusion_comp_levelBlochPlainParametrisation`), with range `ker M_O`
(`eventually_range_levelBlochPlainParametrisation_windowConfig`); `t A_O D̄_{j,O}` is injective on
`ker P'_O`, `|t A_O D̄_{j,O} ω| = |t| L^{-j} |ω|`
(`eventually_norm_levelBlochAxialGaugeFixing_levelBlochGaugeAction_windowConfig`), hence bijective,
an endomorphism of `ker P'_O`; and `s Γ_O = 𝒫_Oᵀ (Δ_{j,O} + t² A_Oᵀ A_O) 𝒫_O`
(`eventually_exists_smul_levelBlochStepGamma_eq_windowConfig`). -/
theorem eventually_exists_isGaugeFixedParametrisation_levelBlochPlainParametrisation
    [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ j (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1))),
          ∀ O ∈ (planeWave q).nonzeroBlochPairs, ∃ s t : ℝ, 0 < s ∧ t ≠ 0 ∧ ∀ᶠ B in 𝓝 0,
            IsGaugeFixedParametrisation
              (V := LinearMap.ker (P.levelBlochRestriction n m j hj (planeWave q) O))
              (P.levelBlochGaugeAction n m (P.towerTranslationHom n m) (planeWave q)
                (P.windowConfig n m q B) j O)
              (P.levelBlochForm n m (P.towerTranslationHom n m) (planeWave q)
                (P.windowConfig n m q B) j O)
              (P.levelBlochPlainStep n m j hj (planeWave q) O (P.windowConfig n m q B))
              (P.levelBlochRestriction n m j hj (planeWave q) O)
              (P.levelBlochPlainParametrisation n m j hj (planeWave q) O (P.windowConfig n m q B))
              (t • P.levelBlochAxialGaugeFixing n m j hj (planeWave q) O (P.windowConfig n m q B))
              (s • P.levelBlochStepGamma n m j hj (P.levelTranslationHom n m j) (planeWave q)
                (P.windowConfig n m q B) O) := by
  filter_upwards [eventually_range_levelBlochPlainParametrisation_windowConfig,
    eventually_exists_smul_levelBlochStepGamma_eq_windowConfig,
    eventually_norm_levelBlochAxialGaugeFixing_levelBlochGaugeAction_windowConfig]
    with P hran hΓ hax n m j hj q O hO
  obtain ⟨s, t, hs, ht, hΓ⟩ := hΓ n m j hj q O hO
  refine ⟨s, t, hs, ht, ?_⟩
  filter_upwards [hran n m j hj q O hO, hΓ, hax n m j hj q O hO] with B hranB hΓB haxB
  have hL : ((L : ℝ) ^ j)⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (P.chainScales n m).odd_L.pos.ne'))
  have hinj : Injective ((t • P.levelBlochAxialGaugeFixing n m j hj (planeWave q) O
      (P.windowConfig n m q B)) ∘ₗ residualGauge (P.levelBlochGaugeAction n m
        (P.towerTranslationHom n m) (planeWave q) (P.windowConfig n m q B) j O)
        (P.levelBlochRestriction n m j hj (planeWave q) O)) := by
    refine (injective_iff_map_eq_zero _).2 fun ω hω ↦ Subtype.ext (norm_eq_zero.1 ?_)
    have h := congrArg Norm.norm hω
    rw [LinearMap.comp_apply, residualGauge_apply, LinearMap.smul_apply, norm_smul,
      haxB _ ω.2, norm_zero] at h
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (norm_ne_zero_iff.2 ht))).resolve_left hL
  exact ⟨LeftInverse.injective (g := (P.levelBlochStarInclusion n m j hj (planeWave q) O).adjoint)
      fun x ↦ LinearMap.congr_fun
        (P.adjoint_levelBlochStarInclusion_comp_levelBlochPlainParametrisation n m j hj
          (planeWave q) O _) x,
    hranB, ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩, hΓB⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop
