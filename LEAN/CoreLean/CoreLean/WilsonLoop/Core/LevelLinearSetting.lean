module

public import CoreLean.WilsonLoop.Core.FaceSpread
public import CoreLean.WilsonLoop.Core.HessianNearOne
public import CoreLean.WilsonLoop.Core.LevelOperatorsNearOne
public import CoreLean.WilsonLoop.Core.LevelOperatorsOne
public import CoreLean.WilsonLoop.Core.LevelBlochTranslations
public import CoreLean.WilsonLoop.Core.LevelGaugeAverage
public import CoreLean.WilsonLoop.Core.LevelStepLie
public import CoreLean.WilsonLoop.Core.RegularStepNearOne
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.PositiveOpen
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.OpenConditions

/-!
# The hypotheses of the exact decomposition on the cosets at `U(B)`

Supplement `S-sec:symbols`, "Cosets", and Step 1 of `S-prop:one-loop-window`: at the configuration
`U(B)` in the Landau gauge, for `B` near `0`, the operators of the levels of the chain (the gauge
invariant Hessian `h`, the steps `Q̃_j`, the coarse gauge actions `D̄_j` and the coarse gauge
averages `P̃_j`) satisfy the hypotheses `S-eq:linear-setting` on every Bloch block `𝒪 ≠ ℤp` of a
momentum `p` fixed by `B`, so that the term of the current of every level is the defect of the
one-loop factor of its step (`S-eq:current-term` with `S-cor:one-step`).

Of the hypotheses, the identities hold on the whole torus and are proved: `h D = 0` and the
symmetry of `h` (`Core/LevelOperators.lean`), `P_j P_jᵀ = 1` and `Q_j D = D̄_j P_j`
(`Core/LevelGaugeAverage.lean`), at averaged configurations regular at their steps.  The open
conditions are the source's claims, stated as named theorems; they hold at `U = 1` and pass to
`U(B)` for `B` near `0`, because the averaged configurations of `U(B)` tend to `1`
(`ZeroCouplingSetting.tendsto_Mpow_chainLandauConfig`) and the conditions are open in finite
dimension
(`ForMathlib/Analysis/Normed/Module/OpenConditions.lean`):

* `eventually_isRegularStep_Mpow_chainLandauConfig`: the averaged configurations of `U(B)` are
  regular at their steps for `B` near `0` (`MultiscaleAverages.eventually_isRegularStep_nhds_one`);
* `eventually_injOn_chainLevelGaugeAction_blochBlock_chainLandauConfig`,
  `eventually_inner_chainGaugeInvariantHessian_pos_chainLandauConfig`: **the "Cosets"
  paragraph**: on the blocks `𝒪 ≠ ℤp`, `D̄_j` is injective and `h` is positive definite
  transversally to `D`, with one neighbourhood of `B = 0` for all the blocks (the first from the
  kernel of `D̄_j(1)`, the second from the harmonic `1`-forms at `U = 1`, both translation
  invariant);
* `eventually_surjective_seqComp_chainLevelStep_chainLandauConfig`: `Q_j` is onto (from its
  surjectivity at `U = 1` on every torus,
  `ZeroCouplingSetting.surjective_seqComp_chainLevelStep_one`, implicit in Core
  `prop:momentum-space`(iv), by the face spread).

## Main definitions

* `ZeroCouplingSetting.chainLevelGaugeAverage`: `P̃_j` on the levels of the chain.
* `ZeroCouplingSetting.levelBlochGaugeAction`, `levelBlochForm`, `levelBlochStep`,
  `levelBlochGaugeAverage`: the blocks of `D̄_j`, `Δ_j`, `Q̃_j` and `P̃_j`.
* `ZeroCouplingSetting.levelBlochOneLoopFactor`: **`Z^{(j)}[h]_𝒪(U)`**, the one-loop factor of the
  step `j` on the block `𝒪` (`S-eq:one-loop-factor` for the setting of `S-cor:one-step`).
* `ZeroCouplingSetting.IsLevelBlochLinearSetting`: the hypotheses `S-eq:linear-setting` of the
  level `j` on a Bloch block, at the operators of the levels.

## Main statements

* `ZeroCouplingSetting.isKerIntertwining_chainLevelGaugeAverage`: `P̃_j` commutes with `T_p`.
* `ZeroCouplingSetting.surjective_seqComp_chainLevelStep_one`: **`Q_j(1)` is onto** on every
  torus of the chain, by the face spread.
* `eventually_isLinearGaugeSetting_chainLandauConfig`: **the hypotheses `S-eq:linear-setting` on
  the blocks `𝒪 ≠ ℤp` at `U(B)`**, at every level `j ≤ n + 1`.
* `eventually_levelBlochCurrentTerm_eq_sub_log_levelBlochOneLoopFactor`: **the term of the current
  is the defect of the one-loop factor**, `𝒥^{(j)}_𝒪 = log Z^{(j)}_𝒪 - log Z^{(j)}[h]_𝒪` at `U(B)`.

## References

* Supplement `S-sec:symbols` ("Cosets"), `S-eq:linear-setting`, `S-def:level-functionals`,
  `S-cor:one-step`, `S-eq:current-term`, `S-prop:one-loop-window` (Step 1).
* Core `prop:relative-average`, `lem:average-domain`.
-/

@[expose] public section

open Filter Finset Representation
open scoped Topology RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup MultiscaleAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-- **The coarse gauge average `P̃_j`** from the level `j` of the chain to the level `j + 1` at
`M^j(U)` (`levelGaugeAverage`), with the averages of the setting. -/
abbrev chainLevelGaugeAverage (n m : ℕ) (U : Config N (P.chainScales n m).size) (j : ℕ) :
    LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m j)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m (j + 1))) :=
  levelGaugeAverage G.lieInput_of_compactSpace (P.chainScales n m).blockRadius
    (P.chainScales n m).mT (P.chainScales n m).k (Average.InBall P.r) Average.logU
    (P.towerConfig n m U) j

variable {P}

/-- **`P̃_j` at an invariant configuration commutes with `T_p`** (Supplement `S-sec:symbols`,
"Cosets"; `isIntertwiningMap_levelGaugeAverage`), as `isKerIntertwining_chainLevelStep`. -/
theorem isKerIntertwining_chainLevelGaugeAverage {n m : ℕ} {H : Type*} [AddCommGroup H]
    {θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))} {ψ₀ : AddChar H ℂ}
    {U : Config N (P.chainScales n m).size}
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y)) {j : ℕ} (hj : j ≤ n) :
    (siteTranslationRep ((P.towerTranslationHom n m j).comp θ)
        G.lieInput_of_compactSpace).IsKerIntertwining
      (siteTranslationRep ((P.towerTranslationHom n m (j + 1)).comp θ) G.lieInput_of_compactSpace)
      ψ₀ (P.chainLevelGaugeAverage n m U j) :=
  isIntertwiningMap_levelGaugeAverage (fun j ↦ (P.towerTranslationHom n m j).comp θ) _
    (Nat.lt_succ_of_le hj) (fun g ↦ P.up_towerTranslationHom hj (θ g))
    fun k ↦ P.translate_Mpow_towerTranslationHom _ _ (hU _ (Multiplicative.toAdd k).2)
      (Nat.le_succ_of_le hj)

/-- **The composite `Q'` of the averages of the `0`-forms at an invariant configuration commutes
with `T_p`**, `j ≤ n + 1` (`isKerIntertwining_chainLevelGaugeAverage` along the steps). -/
theorem isKerIntertwining_seqComp_chainLevelGaugeAverage {n m : ℕ} {H : Type*} [AddCommGroup H]
    {θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))} {ψ₀ : AddChar H ℂ}
    {U : Config N (P.chainScales n m).size}
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y)) {j : ℕ} (hj : j ≤ n + 1) :
    (P.levelSiteRep n m θ 0).IsKerIntertwining (P.levelSiteRep n m θ j) ψ₀
      (seqComp (P.chainLevelGaugeAverage n m U) j) :=
  isIntertwiningMap_seqComp (ρ := fun i ↦ (P.levelSiteRep n m θ i).comp
      ψ₀.ker.subtype.toMultiplicative) fun i hi ↦
    isKerIntertwining_chainLevelGaugeAverage hU (by omega)

variable (P)

section Blocks

variable (n m : ℕ) {H : Type*} [AddCommGroup H] [Fintype H]
  (ψ : ∀ j, H →+ Site (P.levelSize n m j)) (ψ₀ : AddChar H ℂ)
  (U : Config N (P.chainScales n m).size)
  (j : ℕ) (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀))

/-- **The block `D̄_{j,O}` of the coarse gauge action of the level `j`** at `U`, the translations of
the level `i` being indexed through `ψ i`. -/
abbrev levelBlochGaugeAction :
    (siteTranslationRep (ψ j) G.lieInput_of_compactSpace).blochBlock ψ₀ O →ₗ[ℝ]
      (bondTranslationRep (ψ j) G.lieInput_of_compactSpace).blochBlock ψ₀ O :=
  blochBlockMap (siteTranslationRep (ψ j) G.lieInput_of_compactSpace)
    (bondTranslationRep (ψ j) G.lieInput_of_compactSpace) ψ₀ (P.chainLevelGaugeAction n m U j) O

/-- **The form `Δ_{j,O}` of the level `j` on the block `O`** (Supplement `S-eq:level-form`, on the
block as in `S-sec:symbols`, "Cosets"): `levelForm` of the blocks of `h`, of the composite `Q_j`
of the steps and of `D̄_j` at `U`. -/
abbrev levelBlochForm :
    (bondTranslationRep (ψ j) G.lieInput_of_compactSpace).blochBlock ψ₀ O →ₗ[ℝ]
      (bondTranslationRep (ψ j) G.lieInput_of_compactSpace).blochBlock ψ₀ O :=
  levelForm
    (blochBlockMap (bondTranslationRep (ψ 0) G.lieInput_of_compactSpace)
      (bondTranslationRep (ψ 0) G.lieInput_of_compactSpace) ψ₀
      (P.chainGaugeInvariantHessian n m U) O)
    (blochBlockMap (bondTranslationRep (ψ 0) G.lieInput_of_compactSpace)
      (bondTranslationRep (ψ j) G.lieInput_of_compactSpace) ψ₀
      (seqComp (P.chainLevelStep n m U) j) O)
    (P.levelBlochGaugeAction n m ψ ψ₀ U j O)

/-- **The block `Q̃_{j,O}` of the step `j`** at `U`. -/
abbrev levelBlochStep :
    (bondTranslationRep (ψ j) G.lieInput_of_compactSpace).blochBlock ψ₀ O →ₗ[ℝ]
      (bondTranslationRep (ψ (j + 1)) G.lieInput_of_compactSpace).blochBlock ψ₀ O :=
  blochBlockMap (bondTranslationRep (ψ j) G.lieInput_of_compactSpace)
    (bondTranslationRep (ψ (j + 1)) G.lieInput_of_compactSpace) ψ₀ (P.chainLevelStep n m U j) O

/-- **The block `P̃_{j,O}` of the coarse gauge average `j`** at `U`. -/
abbrev levelBlochGaugeAverage :
    (siteTranslationRep (ψ j) G.lieInput_of_compactSpace).blochBlock ψ₀ O →ₗ[ℝ]
      (siteTranslationRep (ψ (j + 1)) G.lieInput_of_compactSpace).blochBlock ψ₀ O :=
  blochBlockMap (siteTranslationRep (ψ j) G.lieInput_of_compactSpace)
    (siteTranslationRep (ψ (j + 1)) G.lieInput_of_compactSpace) ψ₀
    (P.chainLevelGaugeAverage n m U j) O

/-- **The one-loop factor `Z^{(j)}[h]_𝒪(U)` of the step `j` on the Bloch block `O`** (Supplement
`S-eq:one-loop-factor` for the setting `(Z_j, Δ_j, Ȳ_j, D̄_j, Q̃_j, P̃_j, D̄_{j+1})` of
`S-cor:one-step`, on the block as in `S-sec:symbols`, "Cosets"): `oneLoopFactor` of the blocks on
`O` of `D̄_j` (`levelBlochGaugeAction`), of the form `Δ_j` of the level `j` (`levelBlochForm`), of
`Q̃_j` (`levelBlochStep`) and of `P̃_j` (`levelBlochGaugeAverage`), at the operators of the levels
at `U`. -/
def levelBlochOneLoopFactor : ℝ :=
  oneLoopFactor (P.levelBlochGaugeAction n m ψ ψ₀ U j O) (P.levelBlochForm n m ψ ψ₀ U j O)
    (P.levelBlochStep n m ψ ψ₀ U j O) (P.levelBlochGaugeAverage n m ψ ψ₀ U j O)

end Blocks

/-- **The hypotheses `S-eq:linear-setting` of the level `j` on the Bloch block `O`** (Supplement
`S-sec:symbols`, "Cosets"): `IsLinearGaugeSetting` of the blocks on `O` of `D = D̄_0`, of the gauge
invariant Hessian `h`, of the composites `Q_j` and `P_j` of the steps and of the coarse gauge
averages, and of `D̄_j`, at the operators of the levels at `U`, the translations of the level `i`
being indexed through `ψ i`.  It is the hypothesis of `blochCurrentTerm_eq_sub_log_oneLoopFactor`
at the levels `j` and `j + 1`. -/
abbrev IsLevelBlochLinearSetting (n m : ℕ) {H : Type*} [AddCommGroup H] [Fintype H]
    (ψ : ∀ j, H →+ Site (P.levelSize n m j)) (ψ₀ : AddChar H ℂ)
    (U : Config N (P.chainScales n m).size) (j : ℕ)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) : Prop :=
  IsLinearGaugeSetting
    (blochBlockMap (siteTranslationRep (ψ 0) G.lieInput_of_compactSpace)
      (bondTranslationRep (ψ 0) G.lieInput_of_compactSpace) ψ₀ (P.chainLevelGaugeAction n m U 0) O)
    (blochBlockMap (bondTranslationRep (ψ 0) G.lieInput_of_compactSpace)
      (bondTranslationRep (ψ 0) G.lieInput_of_compactSpace) ψ₀
      (P.chainGaugeInvariantHessian n m U) O)
    (blochBlockMap (bondTranslationRep (ψ 0) G.lieInput_of_compactSpace)
      (bondTranslationRep (ψ j) G.lieInput_of_compactSpace) ψ₀
      (seqComp (P.chainLevelStep n m U) j) O)
    (blochBlockMap (siteTranslationRep (ψ 0) G.lieInput_of_compactSpace)
      (siteTranslationRep (ψ j) G.lieInput_of_compactSpace) ψ₀
      (seqComp (P.chainLevelGaugeAverage n m U) j) O)
    (blochBlockMap (siteTranslationRep (ψ j) G.lieInput_of_compactSpace)
      (bondTranslationRep (ψ j) G.lieInput_of_compactSpace) ψ₀ (P.chainLevelGaugeAction n m U j) O)

/-- **At `U = 1` the step of a level of the chain is the compression of `L² Q(1)`** (Core
`prop:momentum-space`(i)): the configuration of the tower of `1` is trivial and so are its averages
(`levelStep_inBall_one`). -/
theorem chainLevelStep_one {n j : ℕ} (m : ℕ) (hj : j ≤ n + 1) :
    P.chainLevelStep n m 1 j =
      LieSpace.compressForm1L2 G.lieInput_of_compactSpace
        (((((2 * (P.chainScales n m).blockRadius + 1 : ℕ) : ℂ) ^ 2) •
          Qstep (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k j
            (1 : Config N (P.levelSize n m j))).restrictScalars ℝ) := by
  rw [chainLevelStep, towerConfig, Config.cast_one]
  exact levelStep_inBall_one _ _ (P.le_chainScales_k m hj)

/-- **At `U = 1` the `j`-fold averages of the chain are onto** (Supplement `S-eq:linear-setting`,
"`Q` is onto"; implicit in Core `prop:momentum-space`(iv), which minimises over `{Q_k A = B}` for
every `B`): on every torus of the chain, for every `j ≤ n + 1`, the composite
`Q_j(1) = Q̃_{j-1}(1) ⋯ Q̃_0(1)` of the steps of the levels is onto, each step being the compression
of `L² Q(1)` (`chainLevelStep_one`), which the face spread inverts on the right
(`surjective_compressForm1L2_Qstep_one`, `MultiscaleAverages.Qstep_one_faceSpread`).  No
hypothesis on the setting or the torus is needed. -/
theorem surjective_seqComp_chainLevelStep_one {n j : ℕ} (m : ℕ) (hj : j ≤ n + 1) :
    Function.Surjective (seqComp (P.chainLevelStep n m 1) j) := by
  induction j with
  | zero => exact fun f ↦ ⟨f, by rw [seqComp_zero, LinearMap.id_apply]⟩
  | succ j ih =>
    rw [seqComp_succ, LinearMap.coe_comp, P.chainLevelStep_one m (by omega)]
    exact (surjective_compressForm1L2_Qstep_one _ (by rw [P.chainScales_k]; omega)).comp
      (ih (by omega))

end ZeroCouplingSetting

/-! ### The open conditions at `U(B)` -/

/-- **The averaged configurations of `U(B)` are regular at their steps for `B` near `0`** (Core
`prop:relative-average`, `def:average`, `lem:average-domain`(ii); the paragraph before Supplement
`S-lem:top-taylor`: `U(τ) = e^{ia₀𝓗_k(τB)}` with `𝓗_k(0) = 0`): in the regime, on every torus of
the chain, for the real fields `B` of `T^{(n+1)}` near `0`, every
averaged configuration `M^j(U(B))`, `j ≤ n`, is regular at its step (`IsRegularStep`).  The
averaged configurations tend to `1` as `B → 0`
(`ZeroCouplingSetting.tendsto_Mpow_chainLandauConfig`), the configurations with values in `G` near
`1` are regular at their steps
(`MultiscaleAverages.eventually_isRegularStep_nhds_one`), and the averages of a configuration
with values in `G` have values in `G` (`isGField_Mpow_inBall`), as `U(B)` has
(`ZeroCouplingSetting.eventually_isGField_levelLandauConfig`). -/
theorem eventually_isRegularStep_Mpow_chainLandauConfig :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ᶠ B in 𝓝 0, ∀ j ≤ n,
        IsRegularStep G (Average.InBall P.r) (P.chainScales n m).blockRadius j
          (Mpow (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k
            (Average.InBall P.r) Average.logU
            (P.towerConfig n m (P.chainLandauConfig n m B)) j) := by
  refine .of_forall fun P n m ↦ ?_
  filter_upwards [P.eventually_isGField_levelLandauConfig n m n le_rfl,
    eventually_all.2 fun j : Fin (n + 1) ↦
    (P.tendsto_Mpow_chainLandauConfig n m j (by omega)).eventually
      (eventually_isRegularStep_nhds_one G G.isClosed_mats P.isLogRadius.pos _ _ _ j)]
    with B hGB hB j hj
  exact hB ⟨j, by omega⟩ (isGField_Mpow_inBall P.isLogRadius (show j ≤ n + 1 by omega)
    ((LatticeKappa.isGField_cast _).2 hGB))

/-- **The coarse gauge actions at `U(B)` are injective on the cosets `𝒪 ≠ ℤp`** (Supplement
`S-sec:symbols`, "Cosets": "On a nonzero fibre at `U = 1`, `D` and `D̄` are injective … so for
`T_p`-invariant `U` near `1` these properties persist"; the hypotheses "`D`, `D̄` injective" of
`S-eq:linear-setting`): in the regime, on every torus of the chain,
for the real fields `B` of `T^{(n+1)}` near `0`, for every finite group `H` acting on `T^{(n+1)}` by
the translations `θ` and every character `ψ₀` of `H` whose kernel `T_p` fixes `B`, on every block
`O = {𝒪, -𝒪}` with `𝒪 ≠ ℤp`, the coarse gauge action `D̄_j`, `j ≤ n + 1`, at `U(B)` is injective
on the block of the `0`-forms, the translations of the level `j` being `ψ_j ∘ θ`.

**The order of the quantifiers.**  One neighbourhood of `0` serves all `H`, `θ`, `ψ₀` and `O`.
At `U = 1`, `D̄_j` is the forward difference, whose kernel consists of the translation invariant
forms (`ker_compressForm01L2_D0L_one_le_invariants`), which are orthogonal to every block of a
pair `𝒪 ≠ ℤp` (`Representation.IsUnitary.isOrtho_invariants_blochBlock`).  So every such block
lies in the orthogonal complement `K` of the kernel of `D̄_j(1)`, a subspace independent of `H`,
`θ`, `ψ₀` and `O`.  `D̄_j(1)` is injective on `K`, `D̄_j(U(B)) → D̄_j(1)` as `B → 0`
(`ZeroCouplingSetting.tendsto_Mpow_chainLandauConfig`, `tendsto_compressForm01L2_D0L_apply`), and
injectivity on a fixed subspace is an open condition
(`LinearMap.eventually_injOn_orthogonal_ker_of_tendsto`); the neighbourhood is the finite
intersection over `j ≤ n + 1`. -/
theorem eventually_injOn_chainLevelGaugeAction_blochBlock_chainLandauConfig
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ᶠ B in 𝓝 0, ∀ {H : Type*} [AddCommGroup H] [Fintype H]
        (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))) (ψ₀ : AddChar H ℂ),
        (∀ y ∈ ψ₀.ker, (LatticeSymm.translation (θ y)).fieldEquiv _ B = B) →
          ∀ O ∈ ψ₀.nonzeroBlochPairs, ∀ j ≤ n + 1,
            Set.InjOn (P.chainLevelGaugeAction n m (P.chainLandauConfig n m B) j)
              ((siteTranslationRep ((P.towerTranslationHom n m j).comp θ)
                G.lieInput_of_compactSpace).blochBlock ψ₀ O) := by
  refine .of_forall fun P n m ↦ ?_
  -- the coarse gauge action at `U = 1`, the limit of those at `U(B)`
  let D₁ : ∀ j : ℕ, LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m j)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) := fun j ↦
    LieSpace.compressForm01L2 G.lieInput_of_compactSpace
      ((SequenceOperators.D0L ((((2 * (P.chainScales n m).blockRadius + 1 : ℕ) : ℝ) ^ j : ℝ) : ℂ)
        (1 : Config N (P.levelSize n m j))).restrictScalars ℝ)
  have hD : ∀ j ≤ n + 1, ∀ᶠ B in 𝓝 0,
      Set.InjOn (P.chainLevelGaugeAction n m (P.chainLandauConfig n m B) j)
        (LinearMap.ker (D₁ j))ᗮ :=
    fun j hj ↦ LinearMap.eventually_injOn_orthogonal_ker_of_tendsto fun f ↦ by
      simp only [D₁, Complex.ofReal_pow, Complex.ofReal_natCast]
      exact tendsto_compressForm01L2_D0L_apply G.lieInput_of_compactSpace
        (P.tendsto_Mpow_chainLandauConfig n m j hj) _ f
  filter_upwards [eventually_all.2 fun j : Fin (n + 2) ↦ hD j (by omega)]
    with B hB H _ _ θ ψ₀ _ O hO j hj
  refine (hB ⟨j, by omega⟩).mono fun w hw ↦ (Submodule.mem_orthogonal _ _).2 fun u hu ↦ ?_
  exact (isUnitary_siteTranslationRep.isOrtho_invariants_blochBlock ψ₀
    (ψ₀.mem_nonzeroBlochPairs.1 hO).1).inner_eq
      (ker_compressForm01L2_D0L_one_le_invariants _ (by positivity) _ hu) hw

/-- **The gauge invariant Hessian at `U(B)` is positive transversally to `D` on the cosets
`𝒪 ≠ ℤp`** (Supplement `S-sec:symbols`, "Cosets": "`h` is positive on `(ran D)^⊥`, since its
kernel there consists of harmonic `1`-forms, which are constant. … so for `T_p`-invariant `U` near
`1` these properties persist"; the hypothesis "`h > 0` on `(ran D)^⊥`" of `S-eq:linear-setting`):
in the regime, on every torus of the chain, for the real fields `B`
of `T^{(n+1)}` near `0`, for every finite group `H` acting on `T^{(n+1)}` by the translations `θ`
and every character `ψ₀` of `H` whose kernel `T_p` fixes `B`, on every block `O = {𝒪, -𝒪}` with
`𝒪 ≠ ℤp`, `⟪x, h(U(B)) x⟫ > 0` for every nonzero `1`-form `x` of the block orthogonal to
`D(Y_O)`, the translations of the fine lattice being `ψ_0 ∘ θ`.

**The order of the quantifiers.**  One neighbourhood of `0` serves all `H`, `θ`, `ψ₀` and `O`.
A form `x` of the block orthogonal to `D(Y_O)` is orthogonal to the whole range of `D = D(U(B))`,
which commutes with `T_p` (`IsKerIntertwining.mem_orthogonal_range_of_mem_blochBlock`); there
`D^ᵀ x = 0` and `⟪x, h x⟫ = ⟪x, 𝐇 x⟫ = ⟪x, (𝐇 + D Dᵀ) x⟫`.  At `U = 1`, `𝐇(1) = D^*D` is
positive (`isPositive_levelHessian_one`) and the common kernel of `𝐇(1)` and `D(1)ᵀ` consists of
the harmonic `1`-forms, which are translation invariant
(`ker_levelHessian_one_inf_ker_adjoint_le_invariants`), hence orthogonal to every block of a pair
`𝒪 ≠ ℤp` (`Representation.IsUnitary.isOrtho_invariants_blochBlock`).  So every such block lies
in the orthogonal complement `K` of that kernel, a subspace independent of `H`, `θ`, `ψ₀` and
`O`, on which `𝐇(1) + D(1) D(1)ᵀ` is positive definite.  As `𝐇(U(B)) → 𝐇(1)` and
`D(U(B)) → D(1)` (`tendsto_levelHessian_apply`, `tendsto_compressForm01L2_D0L_apply`),
positivity of `𝐇(U(B))` on `K ∩ (ran D(U(B)))ᗮ` holds for `B` near `0`
(`LinearMap.eventually_inner_apply_pos_of_tendsto`). -/
theorem eventually_inner_chainGaugeInvariantHessian_pos_chainLandauConfig
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ᶠ B in 𝓝 0, ∀ {H : Type*} [AddCommGroup H] [Fintype H]
        (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))) (ψ₀ : AddChar H ℂ),
        (∀ y ∈ ψ₀.ker, (LatticeSymm.translation (θ y)).fieldEquiv _ B = B) →
          ∀ O ∈ ψ₀.nonzeroBlochPairs,
            ∀ x ∈ (bondTranslationRep ((P.towerTranslationHom n m 0).comp θ)
                G.lieInput_of_compactSpace).blochBlock ψ₀ O,
              (∀ y ∈ (siteTranslationRep ((P.towerTranslationHom n m 0).comp θ)
                  G.lieInput_of_compactSpace).blochBlock ψ₀ O,
                ⟪P.chainLevelGaugeAction n m (P.chainLandauConfig n m B) 0 y, x⟫ = 0) → x ≠ 0 →
                0 < ⟪x, P.chainGaugeInvariantHessian n m (P.chainLandauConfig n m B) x⟫ := by
  filter_upwards [eventually_isKerIntertwining_chainLevelOperators_chainLandauConfig]
      with P hint n m
  -- the Hessian and the gauge action of the fine lattice at `U(B)` tend to those at `U = 1`
  have hV := P.tendsto_Mpow_chainLandauConfig n m 0 (Nat.zero_le _)
  have hH : ∀ f, Tendsto (fun B ↦ levelHessian G.lieInput_of_compactSpace
      (P.towerConfig n m (P.chainLandauConfig n m B)) f) (𝓝 0)
      (𝓝 (levelHessian G.lieInput_of_compactSpace 1 f)) :=
    tendsto_levelHessian_apply _ hV
  have hD : ∀ f, Tendsto (fun B ↦ P.chainLevelGaugeAction n m (P.chainLandauConfig n m B) 0 f)
      (𝓝 0) (𝓝 (LieSpace.compressForm01L2 G.lieInput_of_compactSpace
        ((SequenceOperators.D0L 1 1).restrictScalars ℝ) f)) := fun f ↦ by
    have h := tendsto_compressForm01L2_D0L_apply _ hV
      (((2 * (P.chainScales n m).blockRadius + 1 : ℕ) : ℂ) ^ 0) f
    rw [pow_zero] at h
    exact h
  filter_upwards [LinearMap.eventually_inner_apply_pos_of_tendsto hH hD
    (isPositive_levelHessian_one _), hint n m] with B hB hBint H _ _ θ ψ₀ hθ O hO x hx hxD hx0
  -- `x` is orthogonal to the range of `D`, where `h` has the form of the Hessian
  have hxD' := ((hBint θ ψ₀ hθ).2.2 0 (Nat.zero_le _)).mem_orthogonal_range_of_mem_blochBlock
    isUnitary_bondTranslationRep hx hxD
  rw [ZeroCouplingSetting.chainLevelGaugeAction, levelGaugeAction_zero] at hxD'
  rw [ZeroCouplingSetting.chainGaugeInvariantHessian, gaugeInvariantHessian,
    LinearMap.inner_projCompress_apply_of_mem _ _ hxD']
  -- and orthogonal to the harmonic forms, which are translation invariant
  refine hB x (Submodule.orthogonal_le (ker_levelHessian_one_inf_ker_adjoint_le_invariants _
    ((P.towerTranslationHom n m 0).comp θ)) ?_) hxD' hx0
  exact (isUnitary_bondTranslationRep.isOrtho_invariants_blochBlock ψ₀
    (ψ₀.mem_nonzeroBlochPairs.1 hO).1).symm hx

/-- **The `j`-fold averages at `U(B)` are onto for `B` near `0`** (Supplement
`S-eq:linear-setting`, "`Q` is onto", claimed on the cosets in `S-sec:symbols`, "Cosets"): in the
regime, on every torus of the chain, for the real fields `B` of
`T^{(n+1)}` near `0`, the composite `Q_j = Q̃_{j-1} ⋯ Q̃_0` of the steps of the levels at `U(B)` is
onto, `j ≤ n + 1`.  At `U = 1` it is onto on every torus
(`ZeroCouplingSetting.surjective_seqComp_chainLevelStep_one`); the steps at
`U(B)` tend to those at `1` as `B → 0` (`ZeroCouplingSetting.tendsto_Mpow_chainLandauConfig`,
`tendsto_compressForm1L2_Qstep_apply`, the trivial configuration being regular at its steps), and
surjectivity is an open condition (`LinearMap.eventually_surjective_of_tendsto`). -/
theorem eventually_surjective_seqComp_chainLevelStep_chainLandauConfig
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ᶠ B in 𝓝 0, ∀ j ≤ n + 1,
        Function.Surjective (seqComp (P.chainLevelStep n m (P.chainLandauConfig n m B)) j) := by
  refine .of_forall fun P n m ↦ ?_
  -- the steps at `U(B)` tend to those at the trivial configuration
  have hk : n + 1 ≤ (P.chainScales n m).k := P.le_chainScales_k m le_rfl
  have hstep : ∀ i ≤ n, ∀ f, Tendsto (fun B ↦ P.chainLevelStep n m (P.chainLandauConfig n m B) i f)
      (𝓝 0) (𝓝 (P.chainLevelStep n m 1 i f)) := fun i hi f ↦ by
    rw [P.chainLevelStep_one m (by omega)]
    exact tendsto_compressForm1L2_Qstep_apply G.lieInput_of_compactSpace (by omega)
      (P.tendsto_Mpow_chainLandauConfig n m i (by omega))
      ((eventually_isRegularStep_nhds_one G G.isClosed_mats
        P.isLogRadius.pos _ _ _ i).self_of_nhds fun _ _ ↦ G.carrier.one_mem) _ f
  have hcomp : ∀ j ≤ n + 1, ∀ f, Tendsto
      (fun B ↦ seqComp (P.chainLevelStep n m (P.chainLandauConfig n m B)) j f) (𝓝 0)
      (𝓝 (seqComp (P.chainLevelStep n m 1) j f)) := by
    intro j
    induction j with
    | zero => exact fun _ f ↦ by simpa only [seqComp_zero] using tendsto_const_nhds
    | succ j ih =>
      intro hj f
      simp only [seqComp_succ]
      exact LinearMap.tendsto_comp_apply (hstep j (by omega)) (ih (by omega)) f
  -- and those are onto at `U = 1`, an open condition
  filter_upwards [eventually_all.2 fun j : Fin (n + 2) ↦
    LinearMap.eventually_surjective_of_tendsto (hcomp j (by omega))
      (P.surjective_seqComp_chainLevelStep_one m (by omega))]
    with B hB j hj
  exact hB ⟨j, by omega⟩

/-! ### The setting on the cosets, and the terms of the current -/

/-- **The hypotheses `S-eq:linear-setting` on the cosets `𝒪 ≠ ℤp` at `U(B)`** (Supplement
`S-sec:symbols`, "Cosets": "the hypotheses (`S-eq:linear-setting`) hold on `𝒪` with
`Y = Y_𝒪`"): in the regime, on every torus of the chain, for the real
fields `B` of `T^{(n+1)}` near `0`, for every finite group `H` acting on `T^{(n+1)}` by the
translations `θ` and every character `ψ₀` of `H` whose kernel `T_p` fixes `B`, on every block
`O = {𝒪, -𝒪}` with `𝒪 ≠ ℤp` and at every level `j ≤ n + 1`, the blocks of `D = D̄_0`, `h`,
`Q_j`, `P_j` and `D̄_j` at `U(B)` satisfy the hypotheses (`isLinearGaugeSetting_blochBlockMap`):
the identities hold on the whole torus (`seqComp_levelGaugeAverage_comp_adjoint`,
`seqComp_levelStep_comp_levelGaugeAction`), the maps commute with `T_p`, and the open conditions
are those of the source (`eventually_injOn_chainLevelGaugeAction_blochBlock_chainLandauConfig`,
`eventually_inner_chainGaugeInvariantHessian_pos_chainLandauConfig`,
`eventually_surjective_seqComp_chainLevelStep_chainLandauConfig`). -/
theorem eventually_isLinearGaugeSetting_chainLandauConfig [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ᶠ B in 𝓝 0, ∀ {H : Type*} [AddCommGroup H] [Fintype H]
        (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))) (ψ₀ : AddChar H ℂ),
        (∀ y ∈ ψ₀.ker, (LatticeSymm.translation (θ y)).fieldEquiv _ B = B) →
          ∀ O ∈ ψ₀.nonzeroBlochPairs, ∀ j ≤ n + 1,
            P.IsLevelBlochLinearSetting n m (fun j ↦ (P.towerTranslationHom n m j).comp θ) ψ₀
              (P.chainLandauConfig n m B) j O := by
  filter_upwards [eventually_act_levelLandauConfig_eq_self,
    eventually_isKerIntertwining_chainLevelOperators_chainLandauConfig,
    eventually_isRegularStep_Mpow_chainLandauConfig,
    eventually_injOn_chainLevelGaugeAction_blochBlock_chainLandauConfig,
    eventually_inner_chainGaugeInvariantHessian_pos_chainLandauConfig,
    eventually_surjective_seqComp_chainLevelStep_chainLandauConfig]
    with P hinv hint hreg hinj hpos hsurj n m
  filter_upwards [hinv n m n le_rfl, hint n m, hreg n m, hinj n m, hpos n m,
    hsurj n m] with B hB hBint hBreg hBinj hBpos hBsurj H _ _ θ ψ₀ hθ O hO j hj
  have hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m (P.chainLandauConfig n m B) (θ y) :=
    fun y hy ↦ hB (θ y) (hθ y hy)
  obtain ⟨hh, hQ, hD⟩ := hBint θ ψ₀ hθ
  have hk : j ≤ (P.chainScales n m).k := P.le_chainScales_k m hj
  have hQj := isIntertwiningMap_seqComp (j := j)
    (f := P.chainLevelStep n m (P.chainLandauConfig n m B))
    (ρ := fun i ↦ (bondTranslationRep ((P.towerTranslationHom n m i).comp θ)
      G.lieInput_of_compactSpace).comp ψ₀.ker.subtype.toMultiplicative) fun i hi ↦ hQ i (by omega)
  have hPj := ZeroCouplingSetting.isKerIntertwining_seqComp_chainLevelGaugeAverage hU hj
  exact isLinearGaugeSetting_blochBlockMap isUnitary_siteTranslationRep
    isUnitary_siteTranslationRep (hD 0 (Nat.zero_le _)) hQj hPj (hD j hj)
    (isSymmetric_gaugeInvariantHessian _ _)
    (gaugeInvariantHessian_comp_levelGaugeAction _ _ _ _ _ _ _) (hBsurj j hj)
    (seqComp_levelGaugeAverage_comp_adjoint hk fun i hi ↦ hBreg i (by omega))
    (seqComp_levelStep_comp_levelGaugeAction hk (fun i hi ↦ hBreg i (by omega))
      fun _ _ ↦ rfl)
    (hBinj θ ψ₀ hθ O hO 0 (Nat.zero_le _)) (hBinj θ ψ₀ hθ O hO j hj) (hBpos θ ψ₀ hθ O hO)

/-- **The term of the current is the defect of the one-loop factor at `U(B)`** (Supplement
`S-eq:current-term` with `S-cor:one-step`, on the cosets as in Step 1 of
`S-prop:one-loop-window`): in the regime, on every torus of the chain,
for the real fields `B` of `T^{(n+1)}` near `0`, for every finite group `H` acting on
`T^{(n+1)}` by the translations `θ` and every character `ψ₀` of `H` whose kernel `T_p` fixes `B`,
on every block `O = {𝒪, -𝒪}` with `𝒪 ≠ ℤp` and at every level `j ≤ n`,
`𝒥^{(j)}_𝒪(U(B)) = log Z^{(j)}_𝒪(U(B)) - log Z^{(j)}[h]_𝒪(U(B))`, the term of the current
(`levelBlochCurrentTerm`) and the one-loop factor of the step (`levelBlochOneLoopFactor`) being
formed with the operators of the levels at `U(B)` and the translations of the top lattice
(`blochCurrentTerm_eq_sub_log_oneLoopFactor` on the setting of
`eventually_isLinearGaugeSetting_chainLandauConfig`). -/
theorem eventually_levelBlochCurrentTerm_eq_sub_log_levelBlochOneLoopFactor
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ᶠ B in 𝓝 0, ∀ {H : Type*} [AddCommGroup H] [Fintype H]
        (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))) (ψ₀ : AddChar H ℂ),
        (∀ y ∈ ψ₀.ker, (LatticeSymm.translation (θ y)).fieldEquiv _ B = B) →
          ∀ O ∈ ψ₀.nonzeroBlochPairs, ∀ j (hj : j ≤ n),
            P.levelBlochCurrentTerm n m (fun j ↦ (P.levelTranslationHom n m j).comp θ)
                (fun j ↦ (P.towerTranslationHom n m j).comp θ) ψ₀ (P.chainLandauConfig n m B)
                j O =
              P.levelBlochLogNormalisation n m j hj ((P.levelTranslationHom n m j).comp θ) ψ₀
                  (P.chainLandauConfig n m B) O -
                Real.log (P.levelBlochOneLoopFactor n m
                  (fun j ↦ (P.towerTranslationHom n m j).comp θ) ψ₀ (P.chainLandauConfig n m B)
                  j O) := by
  filter_upwards [eventually_act_levelLandauConfig_eq_self,
    eventually_isKerIntertwining_chainLevelOperators_chainLandauConfig,
    eventually_isLinearGaugeSetting_chainLandauConfig]
    with P hinv hint hset n m
  filter_upwards [hinv n m n le_rfl, hint n m, hset n m]
    with B hB hBint hBset H _ _ θ ψ₀ hθ O hO j hj
  have hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m (P.chainLandauConfig n m B) (θ y) :=
    fun y hy ↦ hB (θ y) (hθ y hy)
  have e := blochCurrentTerm_eq_sub_log_oneLoopFactor
    (Ps := P.chainLevelGaugeAverage n m (P.chainLandauConfig n m B)) (j := j)
    (fun j O ↦ if hj : j ≤ n then P.levelBlochLogNormalisation n m j hj
      ((P.levelTranslationHom n m j).comp θ) ψ₀ (P.chainLandauConfig n m B) O else 0)
    (fun i hi ↦ (hBint θ ψ₀ hθ).2.1 i (by omega))
    (fun i hi ↦ ZeroCouplingSetting.isKerIntertwining_chainLevelGaugeAverage hU (by omega))
    (hBset θ ψ₀ hθ O hO j (by omega)) (hBset θ ψ₀ hθ O hO (j + 1) (by omega))
  simp only [hj, ↓reduceDIte] at e
  exact e

end CoreLean.WilsonLoop
