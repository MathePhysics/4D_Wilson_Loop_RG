module

public import CoreLean.WilsonLoop.Core.StepGammaAnalytic

/-!
# The form of the step at the current `0` on the Bloch cosets near `U = 1`

Supplement `S-prop:current-terms`, steps (b)–(c), with `S-sec:symbols` ("Cosets").  On the torus
`𝕋_m` of the chain for the step `n + 1`, at the level `j ≤ n`, the restriction of `log Z^{(j)}` to
the Bloch block `X_𝒪` of a coset `𝒪 ≠ ℤp` contains the Gaussian integral of the block of
`Γ^{(j)}(U, 0) = C^* Δ^{(j)}(U, 0) C` (`UnitFormData.stepGamma` at the current `0`), at the fields
`U(B)` in the Landau gauge invariant under the translations `T_p`.  The Gaussian integral is that
of a positive definite form where the form of `Γ^{(j)}(U(B), 0)` is positive definite on `X_𝒪`
(`Representation.IsBlochPosDef`).  This file reduces that positivity near `B = 0` to its value at
`B = 0` and to the regularity of the blocks in `B`:

* **at `B = 0`.**  The configuration is `1`, whose current is `J(1) = 0`, so that
  `Γ^{(j)}(1, 0) = Γ^{(j)}(1, J(1))` is the operator `Γ` of the form of the unit lattice
  (`UnitFormData.stepGamma_current`, where the inverses of Core `def:landau-operators`(iv) exist,
  `landauInvertible_levelUnitData_one`), positive definite in the real regime
  (`eventually_isRealRegime_levelUnitData_one`); so its form is positive definite on every block
  (`eventually_isBlochPosDef_stepGamma_zero_levelUnitData_one`);
* **near `B = 0`.**  On a coset `𝒪 ≠ ℤp` the blocks of `Γ^{(j)}(U(B), 0)` are real analytic in `B`
  at `0` ("the operators are real-analytic functions of the link variables";
  `eventually_analyticAt_blochBlockMap_stepGamma_zero_levelUnitData_chainLandauConfig`, from the
  analyticity of `Γ^{(j)}(U, c)` on the block, sorried in `Core/StepGammaAnalytic.lean`), and
  positive definiteness on a fixed finite-dimensional block is an open condition
  (`Representation.IsBlochPosDef.eventually_nhds_of_blochBlockMap`).

The block of `ℤp` is excluded: `Γ(U, 0)` is built from `h = (1 - Π_D) 𝐇 (1 - Π_D)`, and at `U = 1`
the constants lie in the kernel of `D`, so that `Π_D(U(B))` has no limit at `B = 0` on that block.

## Main statements

* `ZeroCouplingSetting.levelUnitData_U_mem_complexified`, `ZeroCouplingSetting.levelUnitData_J`:
  at a gauge field the configuration of the data of a level lies in `G^c`, and the current of the
  data is upstream's current of the configuration.
* `ZeroCouplingSetting.eventually_isRealRegime_levelUnitData_one`:
  at `U = 1` the data of every level are in the real regime (the inverses of Core
  `def:landau-operators`(iv) exist there: `ZeroCouplingSetting.landauInvertible_levelUnitData_one`).
* `ZeroCouplingSetting.eventually_stepGamma_zero_levelUnitData_one`:
  **`Γ^{(j)}(1, 0) = Γ^{(j)}(1)`**.
* `ZeroCouplingSetting.eventually_isBlochPosDef_stepGamma_zero_levelUnitData_one`: the form of
  `Γ^{(j)}(1, 0)` is positive definite on every block.
* `eventually_analyticAt_blochBlockMap_stepGamma_zero_levelUnitData_chainLandauConfig` (in
  `ZeroCouplingSetting`): **the blocks of `Γ^{(j)}(U(B), 0)` on the cosets `𝒪 ≠ ℤp` are real
  analytic at `B = 0`**.
* `eventually_isBlochPosDef_stepGamma_zero_levelUnitData_chainLandauConfig` (in
  `ZeroCouplingSetting`): **the form of `Γ^{(j)}(U(B), 0)` is positive definite on the cosets
  `𝒪 ≠ ℤp` near `B = 0`**, along every continuous linear family of fields fixed by `T_p`.

## References

* Supplement `S-sec:symbols` ("Cosets"), `S-prop:current-terms` (steps (b), (c)).
* Core `def:landau-operators`(iv), `def:unit-form`.
-/

@[expose] public section

open Filter Representation
open scoped Topology RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

/-! ### The data of the levels at a gauge field -/

section GaugeField

variable (P : ZeroCouplingSetting G L)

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

end GaugeField

/-! ### At `U = 1` -/

/-- **At `U = 1` the data of every level are in the real regime**, in the regime, on every torus of
the chain: `1` is the moved minimiser `U_{j+1}(e^{i0})`
(`levelMinimiser_zero`), at which the data are in the real regime near `B = 0`
(`eventually_isRealRegime_levelUnitData_levelMinimiser`). -/
theorem eventually_isRealRegime_levelUnitData_one [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m : ℕ,
      ∀ j (hj : j ≤ n), (P.levelUnitData n m j hj 1).IsRealRegime G.lieInput_of_compactSpace := by
  filter_upwards [eventually_isRealRegime_levelUnitData_levelMinimiser] with P hR n m j hj
  have h := (hR n m j hj).self_of_nhds
  rwa [P.levelMinimiser_zero m hj] at h

/-- **`Γ^{(j)}(1, 0) = Γ^{(j)}(1)`** (Supplement `S-prop:current-terms`(c): "`𝒫^* Δ^{(k)}(1, 0) 𝒫 =
C^{(k)}(1)⁻¹`"), in the regime, on every torus of the chain, at every
level `j ≤ n`: the current of `1` is `J(1) = 0` (`levelUnitData_one_J`), so that the form of the
step at the current `0` is that at the current `J(1)`, the form of the unit lattice
(`UnitFormData.stepGamma_current`), the inverses of Core `def:landau-operators`(iv) existing at `1`
(`landauInvertible_levelUnitData_one`). -/
theorem eventually_stepGamma_zero_levelUnitData_one [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m : ℕ,
      ∀ j (hj : j ≤ n), (P.levelUnitData n m j hj 1).stepGamma G.lieInput_of_compactSpace 0 =
        (P.levelUnitData n m j hj 1).starGamma G.lieInput_of_compactSpace := by
  filter_upwards with P n m j hj
  have h := UnitFormData.stepGamma_current
    (levelUnitData_U_mem_complexified hj (fun _ _ ↦ G.carrier.one_mem))
    (P.levelUnitData_J n m j hj 1) (P.landauInvertible_levelUnitData_one n m j hj)
  rwa [levelUnitData_one_J] at h

/-- **The form of `Γ^{(j)}(1, 0)` is positive definite on every block** (Supplement
`S-prop:current-terms`(c): "`𝒫^* Δ^{(k)}(1, 0) 𝒫 = C^{(k)}(1)⁻¹` is invertible"), in the regime, on
every torus of the chain, at every level `j ≤ n`, for every finite
group `H` acting by the translations `φ` of `T^{(j+1)}`, every character `ψ₀` of `H` and every
block `O`: `Γ^{(j)}(1, 0)` is the operator `Γ` of the form of the unit lattice
(`eventually_stepGamma_zero_levelUnitData_one`), positive and invertible in the real regime
(`eventually_isRealRegime_levelUnitData_one`, `UnitFormData.isPositive_starGamma`). -/
theorem eventually_isBlochPosDef_stepGamma_zero_levelUnitData_one [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m : ℕ,
      ∀ j (hj : j ≤ n) {H : Type*} [AddCommGroup H] [Fintype H]
        (φ : H →+ Site ((P.chainScales n m).cellNum (j + 1))) (ψ₀ : AddChar H ℂ)
        (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)),
        ((P.levelSets n m j hj).starRep (P.isTranslationInvariant_levelSets n m j hj) φ
          (LieSpace G.lieInput_of_compactSpace)).IsBlochPosDef ψ₀
          ((P.levelUnitData n m j hj 1).stepGamma G.lieInput_of_compactSpace 0) O := by
  filter_upwards [eventually_stepGamma_zero_levelUnitData_one,
    eventually_isRealRegime_levelUnitData_one] with P hΓ hR n m j hj H _ _ φ ψ₀ O
  rw [hΓ n m j hj]
  exact (UnitFormData.isPositive_starGamma (hR n m j hj).posDef).isBlochPosDef
    (UnitFormData.isUnit_starGamma (hR n m j hj).posDef) O

/-! ### Near `U = 1`, on the cosets `𝒪 ≠ ℤp` -/

/-- **The blocks of `Γ^{(j)}(U(B), 0)` on the cosets `𝒪 ≠ ℤp` are real analytic at `B = 0`**
(Supplement `S-sec:symbols`, "Cosets": "On a nonzero fibre at `U = 1`, `D` and `D̄` are injective
… The spaces are finite-dimensional, a `T_p`-invariant background preserves them, and the
operators are real-analytic functions of the link variables"; `S-prop:current-terms`(c): "On
`X_𝒪`, `𝓕` is real-analytic in `(t, j)` near `(0, 0)`"), in the regime, on every torus of the
chain: for every continuous linear map `ℓ` into the fields of
`T^{(n+1)}`, every finite group `H` acting on `T^{(n+1)}` by the translations `θ` and every
character `ψ₀` of `H` whose kernel `T_p` fixes every `ℓ x`, on every block `O = {𝒪, -𝒪}` with
`𝒪 ≠ ℤp` and at every level `j ≤ n`, the block on `O` of `Γ^{(j)}(U(ℓ x), 0)`
(`UnitFormData.stepGamma` at the current `0`) is real analytic in `x` at `0`, the translations of
the level being `ψ_j ∘ θ` (`levelTranslationHom`).

This is `eventually_analyticAt_levelStepGamma_chainLandauConfig` at the current `0`:
the block of an operator sees it only on the block (`analyticAt_blochBlockMap_apply_of_mem`). -/
theorem eventually_analyticAt_blochBlockMap_stepGamma_zero_levelUnitData_chainLandauConfig
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m : ℕ,
      ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
        (ℓ : F →L[ℝ] (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
          LieSpace G.lieInput_of_compactSpace))
        {H : Type*} [AddCommGroup H] [Fintype H]
        (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))) (ψ₀ : AddChar H ℂ),
        (∀ x, ∀ y ∈ ψ₀.ker, (LatticeSymm.translation (θ y)).fieldEquiv _ (ℓ x) = ℓ x) →
          ∀ O ∈ ψ₀.nonzeroBlochPairs, ∀ j (hj : j ≤ n)
            (w : ((P.levelSets n m j hj).starRep (P.isTranslationInvariant_levelSets n m j hj)
              ((P.levelTranslationHom n m j).comp θ)
              (LieSpace G.lieInput_of_compactSpace)).blochBlock ψ₀ O),
            AnalyticAt ℝ (fun x ↦ blochBlockMap
              ((P.levelSets n m j hj).starRep (P.isTranslationInvariant_levelSets n m j hj)
                ((P.levelTranslationHom n m j).comp θ) (LieSpace G.lieInput_of_compactSpace))
              ((P.levelSets n m j hj).starRep (P.isTranslationInvariant_levelSets n m j hj)
                ((P.levelTranslationHom n m j).comp θ) (LieSpace G.lieInput_of_compactSpace))
              ψ₀ ((P.levelUnitData n m j hj (P.chainLandauConfig n m (ℓ x))).stepGamma
                G.lieInput_of_compactSpace 0) O w) 0 := by
  filter_upwards [eventually_analyticAt_levelStepGamma_chainLandauConfig]
    with P h n m F _ _ ℓ H _ _ θ ψ₀ hℓ O hO j hj w
  refine analyticAt_blochBlockMap_apply_of_mem (fun v hv ↦ ?_) w
  simpa only [zero_apply, levelStepGamma_zero] using
    h n m ℓ θ ψ₀ hℓ O hO j hj 0 (fun _ _ _ _ _ ↦ rfl) v hv

/-- **The form of `Γ^{(j)}(U(B), 0)` is positive definite on the cosets `𝒪 ≠ ℤp` near `B = 0`**
(Supplement `S-sec:symbols`, "Cosets", with `S-prop:current-terms`(c)), in the regime, on every
torus of the chain: for every continuous linear map `ℓ` into the
fields of `T^{(n+1)}`, every finite group `H` acting on `T^{(n+1)}` by the translations `θ` and
every character `ψ₀` of `H` whose kernel `T_p` fixes every `ℓ x`, on every block `O = {𝒪, -𝒪}`
with `𝒪 ≠ ℤp` and at every level `j ≤ n`, the form of `Γ^{(j)}(U(ℓ x), 0)` is positive definite
on the block for `x` near `0`.  At `x = 0` it is positive definite on every block
(`eventually_isBlochPosDef_stepGamma_zero_levelUnitData_one`, `U(0) = 1`), the block on `O` is
continuous at `0`
(`eventually_analyticAt_blochBlockMap_stepGamma_zero_levelUnitData_chainLandauConfig`), and
positive definiteness on a block is an open condition
(`Representation.IsBlochPosDef.eventually_nhds_of_blochBlockMap`). -/
theorem eventually_isBlochPosDef_stepGamma_zero_levelUnitData_chainLandauConfig
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m : ℕ,
      ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
        (ℓ : F →L[ℝ] (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
          LieSpace G.lieInput_of_compactSpace))
        {H : Type*} [AddCommGroup H] [Fintype H]
        (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))) (ψ₀ : AddChar H ℂ),
        (∀ x, ∀ y ∈ ψ₀.ker, (LatticeSymm.translation (θ y)).fieldEquiv _ (ℓ x) = ℓ x) →
          ∀ O ∈ ψ₀.nonzeroBlochPairs, ∀ j (hj : j ≤ n), ∀ᶠ x in 𝓝 0,
            ((P.levelSets n m j hj).starRep (P.isTranslationInvariant_levelSets n m j hj)
              ((P.levelTranslationHom n m j).comp θ)
              (LieSpace G.lieInput_of_compactSpace)).IsBlochPosDef ψ₀
              ((P.levelUnitData n m j hj (P.chainLandauConfig n m (ℓ x))).stepGamma
                G.lieInput_of_compactSpace 0) O := by
  filter_upwards
    [eventually_analyticAt_blochBlockMap_stepGamma_zero_levelUnitData_chainLandauConfig,
      eventually_isBlochPosDef_stepGamma_zero_levelUnitData_one]
    with P hA h1 n m F _ _ ℓ H _ _ θ ψ₀ hθ O hO j hj
  refine IsBlochPosDef.eventually_nhds_of_blochBlockMap ?_ fun w ↦
    (hA n m ℓ θ ψ₀ hθ O hO j hj w).continuousAt
  rw [map_zero, P.chainLandauConfig_zero n m]
  exact h1 n m j hj _ ψ₀ O

end ZeroCouplingSetting

end CoreLean.WilsonLoop
