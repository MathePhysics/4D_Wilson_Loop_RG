import CoreLean.WilsonLoop.Core.LevelOperatorsCast
import CoreLean.WilsonLoop.Core.StepHessianBridge
import CoreLean.WilsonLoop.Core.LevelCurrents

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

and the facts on the data of the levels at a gauge field which the identity needs: the
configuration lies in `G^c`, the current is upstream's current of the configuration, and the
real current `J(U)` of the level reads back as the current of the data, and the real `h` of the
data is the `h` of the chain, transported (`levelUnitData_U_mem_complexified`, `levelUnitData_J`,
`valForm1L2_levelCurrent`, `gaugeInvariantHessian_levelUnitData`).

## Main definitions

* `ZeroCouplingSetting.levelStepBlochLogNormalisation`: `log Z^{(j)}_𝒪[Δ^{(j)}(U, 0)]`.

## Main statements

* `ZeroCouplingSetting.eventually_isBlochPosDef_stepGamma_zero_levelUnitData_windowConfig`:
  the form of `Γ^{(j)}(U(B), 0)` is positive definite on the blocks of the cosets `𝒪 ≠ ℤp` near
  `B = 0`; **sorried**.
* `eventuallyConst_levelStepBlochLogNormalisation_sub_log_levelBlochOneLoopFactor`
  (in `ZeroCouplingSetting`):
  `log Z_𝒪[Δ^{(j)}(U(B), 0)] - log Z^{(j)}[h]_𝒪(U(B))` is constant near `B = 0`; **sorried**.

## References

* Supplement `S-prop:current-terms` (step (b)), `S-eq:current-term-determinant`,
  `S-lem:top-representation`, `S-cor:one-step`, `S-sec:symbols` ("Cosets").
-/

open Filter Finset
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup Lattices

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-! ### The data of the levels at a gauge field -/

variable {P} in
/-- **The configuration of the data of a level lies in `G^c`** at a gauge field with values in
`G`, which lies in `G^c` for a connected `G` (`GaugeGroup.carrier_le_complexified`). -/
theorem levelUnitData_U_mem_complexified [ConnectedSpace G.carrier] {n m j : ℕ} (hj : j ≤ n)
    {U : Config N (P.chainScales n m).size} (hU : LatticeKappa.IsGField G U) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 (P.levelSeq n m j hj))) :
    (P.levelUnitData n m j hj U).U μ x ∈ G.complexified :=
  G.carrier_le_complexified ((LatticeKappa.isGField_cast _).2 hU μ x)

/-- **The current of the data of a level is upstream's current of its configuration** (Core
`def:unit-form`(ii)), at its spacing `PairConcrete.aC` (`DomainSeq.cast_current_spacing_zero`). -/
theorem levelUnitData_J (n m j : ℕ) (hj : j ≤ n) (U : Config N (P.chainScales n m).size) :
    (P.levelUnitData n m j hj U).J = current (PairConcrete.aC (P.levelSeq n m j hj))
      G.lieInput_of_compactSpace (P.levelUnitData n m j hj U).U :=
  DomainSeq.cast_current_spacing_zero _ _ j U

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
sizes equal only propositionally, and `h` at the configuration of the data is `h(U)` conjugated by
the transport of the `𝔤`-valued forms (`gaugeInvariantHessian_cast`). -/
theorem gaugeInvariantHessian_levelUnitData {n m j : ℕ} (hj : j ≤ n)
    (U : Config N (P.chainScales n m).size) :
    gaugeInvariantHessian G.lieInput_of_compactSpace (P.levelUnitData n m j hj U).U =
      (LieSpace.castForm1L2 G.lieInput_of_compactSpace
          ((P.chainScales n m).size_eq_nn.symm.trans (P.size_eq_N0_levelSeqDom hj) :
            P.levelSize n m 0 = SequenceAverages.N0 (P.levelSeq n m j hj))).toLinearEquiv.conj
        (P.chainGaugeInvariantHessian n m U) := by
  rw [chainGaugeInvariantHessian, towerConfig, ← gaugeInvariantHessian_cast, Config.cast_cast]
  rfl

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

/-- **The form of the step at the current `0` is positive definite on the cosets near `B = 0`**
(Supplement `S-sec:symbols`, "Cosets": "On a nonzero fibre at `U = 1`, `D` and `D̄` are
injective … for `T_p`-invariant `U` near `1` these properties persist", with
`S-prop:current-terms`(c): "`𝒫^* Δ^{(k)}(1, 0) 𝒫 = C^{(k)}(1)⁻¹` is invertible"): in the regime, on
every torus of the chain which admits the step `n + 1`, at every level `j ≤ n`, every label `q` of
`T^{(n+1)}` and every coset `𝒪 ≠ ℤp` of `q`, the form of `Γ^{(j)}(U(B), 0)` is positive definite
on the block `X_𝒪` of the star bonds (`Representation.IsBlochPosDef`) for the fields `U(B)` of the
cosets of `q` near `B = 0`, which are invariant under `T_p`.

The statement is on the blocks of the cosets `𝒪 ≠ ℤp`, not on all the star bonds: `Γ(U, 0)` is
built from `h`, which contains `Π_D = D φ` with `φ` the Drazin inverse of the compressed `DᵀD`, and
at `U = 1` the constants lie in the kernel of `D`, so that `h(U(B))` has no limit at `B = 0` on the
block of `ℤp` (its limit along a ray depends on the direction).  On a block of a coset `𝒪 ≠ ℤp`,
which `U(B)` preserves, `D(U(B))` is injective near `B = 0` as `D(1)` is
(`eventually_injOn_chainLevelGaugeAction_blochBlock_chainLandauConfig`), so that the Drazin inverses
there are the inverses of the blocks and continuous at `B = 0`.  At `B = 0` the configuration is
`1`, whose current is `0`, so that `Γ(1, 0)_𝒪 = Γ(1)_𝒪` (`stepUnitForm_current_eq_unitForm`,
`eventually_landauInvertible_levelUnitData_chainLandauConfig`), which is positive definite in the
real regime (`eventually_isRealRegime_levelUnitData_chainLandauConfig`); and positive definiteness
on a fixed finite-dimensional block is an open condition.  The proof needs that `Γ(U, 0)`
commutes with the translations of `T_p`
(`PairConcrete.Data.Transport.compress_gaugeInvariantHessian_map`, `Transport.stepG1_eq`,
`Transport.stepH1_eq`). -/
theorem eventually_isBlochPosDef_stepGamma_zero_levelUnitData_windowConfig
    [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ j (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1))),
          ∀ O ∈ (planeWave q).nonzeroBlochPairs, ∀ᶠ B in 𝓝 0,
            ((P.levelUnitData n m j hj (P.windowConfig n m q B)).sets.starRep
                (isTranslationInvariant_sets_torusUnitData _ _) (P.levelTranslationHom n m j)
                (LieSpace G.lieInput_of_compactSpace)).IsBlochPosDef (planeWave q)
              ((P.levelUnitData n m j hj (P.windowConfig n m q B)).stepGamma
                G.lieInput_of_compactSpace 0) O := by
  have _ := @eventually_landauInvertible_levelUnitData_chainLandauConfig
  have _ := @eventually_isRealRegime_levelUnitData_chainLandauConfig
  have _ := @stepUnitForm_current_eq_unitForm
  have _ := @eventually_injOn_chainLevelGaugeAction_blochBlock_chainLandauConfig.{0}
  have _ := @PairConcrete.Data.Transport.compress_gaugeInvariantHessian_map
  have _ := @PairConcrete.Data.Transport.stepG1_eq
  have _ := @PairConcrete.Data.Transport.stepH1_eq
  sorry

/-- **The normalisation of the form at the current `0` is the one-loop factor up to a constant**
(Supplement `S-prop:current-terms`(b): "At `j = 0` the argument of `S-lem:top-representation`
gives `⟨B', Δ^{(k)}(U, 0) B'⟩ = ⟨B', Δ_k B'⟩ + 𝐆^{(2)}(B')` … so the Gaussian integral over these
directions against `e^{-½ 𝐆^{(2)}}` is a constant, the axial slice has the Faddeev–Popov
determinant one, and the integral `∫ δ(Q̃B') exp[-½ ⟨B', Δ^{(k)}(U, 0) B'⟩] dB'`, which carries the
same Jacobian `𝔧(U)`, is `Z^{(k)}[h]` up to a constant"): in the regime, on every torus of the
chain which admits the step `n + 1`, at every level `j ≤ n`, every label `q` of `T^{(n+1)}` and
every coset `𝒪 ≠ ℤp` of `q`, `log Z^{(j)}_𝒪[Δ^{(j)}(U(B), 0)] - log Z^{(j)}[h]_𝒪(U(B))`
(`levelStepBlochLogNormalisation`, `levelBlochOneLoopFactor`) is constant near `B = 0`.

This is the open part of step (b).  The Gaussian integral of the block of `Γ(U, 0)` is formed on
the parametrisation `B' = C B̃` of the constraint, with the Jacobian `|det (L q)_𝒪|⁻¹`, and
`Z^{(j)}[h]_𝒪` with the operators of the levels (`oneLoopFactor`); the claim is that the two
differ by a quantity which does not depend on `B` on each block, the dimensions of the blocks and
the volumes of the gauge directions being the same at every `B`.  On the blocks of the cosets
`𝒪 ≠ ℤp` this is consistent with the Lean objects, and its proof needs six bridges between them:

* (i) the parametrisation of the constraint (`unitConstraint`, `PairConcrete.Data.proj`,
  `unitQcLie`) and the steps of the levels (`chainLevelStep`): `ran C = ker Q̃_j` on the block;
* (ii) the complex operators of the step, built with the Drazin inverse `φ`, and the real ones,
  built with the pseudo-inverse `D⁺`, agree on the `𝔤`-valued forms up to powers of the spacing:
  `φ`, `Π_D`, `h` and `K(U, j)` do on the whole torus at a configuration with values in `G`
  (`PairConcrete.Data.gaugeParameter_valForm1L2`, `PairConcrete.Data.gaugeProjection_valForm1L2`,
  `PairConcrete.Data.piF1_gaugeInvariantHessian_valForm1L2`,
  `PairConcrete.Data.piF1_hessianDifference_valForm1L2`), as `U(B)` has near `B = 0`
  (`eventually_isGField_levelLandauConfig`), and the real `h` of the data of the level is
  `chainGaugeInvariantHessian` transported from `T^{(0)}` (`gaugeInvariantHessian_levelUnitData`);
* (iii) the averages `Qseq`/`embed` on the bonds `LBond` and the composites
  `seqComp chainLevelStep j` (`eventually_surjective_seqComp_chainLevelStep_chainLandauConfig`);
* (iv) `S-lem:top-representation` on the block: `(Q 𝐆 Q^*)⁻¹ - 𝖺 = levelForm`, the sites of
  `𝐆^{(2)}` being all of `T^{(n+1)}` (`gaugeSites_torusUnitData`);
* (v) `g ∘ D̄_j` is an isometry up to a constant on `ker P̃`, the Faddeev–Popov determinant of the
  axial slice;
* (vi) `Γ(U, 0)` commutes with the translations of `T_p`
  (`PairConcrete.Data.Transport.compress_gaugeInvariantHessian_map`, `Transport.stepG1_eq`,
  `Transport.stepH1_eq`), so that its blocks are those of its restriction to `X_𝒪`.

The linear setting holds on the cosets (`eventually_isLinearGaugeSetting_chainLandauConfig`,
`eventually_inner_chainGaugeInvariantHessian_pos_chainLandauConfig`), where the inverses of the
step exist (`eventually_landauInvertible_levelUnitData_chainLandauConfig`). -/
theorem eventuallyConst_levelStepBlochLogNormalisation_sub_log_levelBlochOneLoopFactor
    [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ j (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1))),
          ∀ O ∈ (planeWave q).nonzeroBlochPairs,
            EventuallyConst (fun B ↦ P.levelStepBlochLogNormalisation n m j hj
                (P.levelTranslationHom n m j) (planeWave q) (P.windowConfig n m q B) O -
              Real.log (P.levelBlochOneLoopFactor n m (P.towerTranslationHom n m) (planeWave q)
                (P.windowConfig n m q B) j O)) (𝓝 0) := by
  have _ := @eventually_landauInvertible_levelUnitData_chainLandauConfig
  have _ := @eventually_isLinearGaugeSetting_chainLandauConfig.{0}
  have _ := @eventually_inner_chainGaugeInvariantHessian_pos_chainLandauConfig.{0}
  have _ := @eventually_surjective_seqComp_chainLevelStep_chainLandauConfig
  have _ := @gaugeSites_torusUnitData
  have _ := @PairConcrete.Data.Transport.compress_gaugeInvariantHessian_map
  have _ := @PairConcrete.Data.Transport.stepG1_eq
  have _ := @PairConcrete.Data.Transport.stepH1_eq
  filter_upwards [eventually_isGField_levelLandauConfig] with P hU n m hm j hj q O hO
  let hG := G.lieInput_of_compactSpace
  have ht : Tendsto (planeWaveAverage (LieSpace G.lieInput_of_compactSpace) q) (𝓝 0) (𝓝 0) := by
    simpa using (planeWaveAverage (LieSpace G.lieInput_of_compactSpace) q).continuous.tendsto 0
  -- `EventuallyConst` near `0` is: eventually the value at `0`
  refine EventuallyConst.of_tendsto (x := P.levelStepBlochLogNormalisation n m j hj
      (P.levelTranslationHom n m j) (planeWave q) (P.windowConfig n m q 0) O -
    Real.log (P.levelBlochOneLoopFactor n m (P.towerTranslationHom n m) (planeWave q)
      (P.windowConfig n m q 0) j O)) (tendsto_pure.2 ?_)
  filter_upwards [ht.eventually (hU n m hm n le_rfl)] with B hB
  -- bridge (ii): near `B = 0` the configuration of the level has values in `G`, where `φ`, `Π_D`,
  -- `h` and `K(U, j)` of the step are those of the `𝔤`-valued forms
  have hUB : LatticeKappa.IsGField G (P.levelUnitData n m j hj (P.windowConfig n m q B)).pair.U :=
    (LatticeKappa.isGField_cast _).2 hB
  have hΩ := UnitFormData.pair_ΩD (P.levelUnitData n m j hj (P.windowConfig n m q B))
  have hφ := PairConcrete.Data.gaugeParameter_valForm1L2 hG hΩ hUB
  have hPi := PairConcrete.Data.gaugeProjection_valForm1L2 hG hΩ hUB
  have hh := PairConcrete.Data.piF1_gaugeInvariantHessian_valForm1L2 hG hΩ hUB
  have hK := PairConcrete.Data.piF1_hessianDifference_valForm1L2 hG hΩ hUB
  have hhc := gaugeInvariantHessian_levelUnitData hj (P.windowConfig n m q B)
  sorry

end ZeroCouplingSetting

end CoreLean.WilsonLoop
