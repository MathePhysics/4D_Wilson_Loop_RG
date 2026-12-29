module

public import CoreLean.WilsonLoop.Core.StepFormTermsAnalytic

/-!
# The operator of the step on the Bloch cosets is real analytic near `(U, j) = (1, 0)`

Supplement `S-sec:symbols` ("Cosets") and `S-prop:current-terms`(c).  On the torus `𝕋_m` of the
chain for the step `n + 1`, at the level `j ≤ n`, the operator `Γ^{(j)}(U, c) = C^* Δ^{(j)}(U, c) C`
of the form of the step with the current `c` (`UnitFormData.stepGamma`) is, on the Bloch block
`X_𝒪` of a coset `𝒪 ≠ ℤp`, a real analytic function of the fields and of the currents invariant
under the translations `T_p`, near `(U, c) = (1, 0)`: "On a nonzero fibre at `U = 1`, `D` and `D̄`
are injective … The spaces are finite-dimensional, a `T_p`-invariant background preserves them,
and the operators are real-analytic functions of the link variables".

This file proves that analyticity once, along continuous linear families of fields and currents
(`eventually_analyticAt_levelStepGamma_chainLandauConfig`), from that of the matrix elements of
`Γ^{(j)}` on the block, the real parts of the form of the step on the chart
(`eventually_isCosetAnalyticForm_stepUnitForm`, from the three terms of the form,
`Core/StepFormTermsAnalytic.lean`: the gauge-fixing term and the current term are proved, the
latter from the analyticity of the operator `H₁` of the pair, `analyticAt_stepH1_levelUnitData`,
and the term of the block is sorried): near `(1, 0)` the operator commutes with `T_p` and so
preserves the block (`isKerIntertwining_levelStepGamma`).  It reads off its two uses:

* at the current `0`, the blocks of `Γ^{(j)}(U(B), 0)` on the cosets `𝒪 ≠ ℤp` are real analytic at
  `B = 0` (`eventually_analyticAt_blochBlockMap_stepGamma_zero_levelUnitData_chainLandauConfig`),
  which gives their positive definiteness near `B = 0`;
* with an invariant current, the blocks of `Γ^{(j)}(U(B), c)` are real analytic in `(B, c)` at `0`
  (`eventually_analyticAt_blochBlockMap_levelStepGamma_windowConfig`), which gives the
  analyticity of `𝓕_𝒪(U(B), c)` (`S-prop:current-terms`(c)).

The analyticity of the first term of the form is that of the composites of compressed Drazin
inverses on the subspaces which the operators of the step preserve near `U = 1`
(`AnalyticAtMapsTo.cdrazin`): on the block of a coset `𝒪 ≠ ℤp`, the compressed operators are
injective at `U = 1`, so that their Drazin inverses are there the inverses of analytic families of
invertible blocks.  The second term leaves the block, and reads the operator `H₁(U)` of the pair,
built from global inverses.

## Main statements

* `ZeroCouplingSetting.eventually_analyticAt_levelStepGamma_chainLandauConfig`:
  **`Γ^{(j)}(U(ℓ x), κ x)` is real analytic in `x` at `0` on the block of a coset `𝒪 ≠ ℤp`**,
  for continuous linear families `ℓ` of fields and `κ` of currents invariant under `T_p`.
* `ZeroCouplingSetting.eventually_analyticAt_blochBlockMap_levelStepGamma_windowConfig`:
  the blocks of `Γ^{(j)}(U(B), c)` are real analytic in `(B, c)` at `0` along the invariant
  currents.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`), `S-sec:symbols` ("Cosets"), `S-prop:current-terms`(c).
* Core `def:landau-operators`(iv), `def:unit-form`.
-/

@[expose] public section

open Filter Representation
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

/-- **`Γ^{(j)}(U(ℓ x), κ x)` is real analytic in `x` at `0` on the block of a coset `𝒪 ≠ ℤp`**
(Supplement `S-sec:symbols`, "Cosets": "On a nonzero fibre at `U = 1`, `D` and `D̄` are injective
… The spaces are finite-dimensional, a `T_p`-invariant background preserves them, and the
operators are real-analytic functions of the link variables"; `S-prop:current-terms`(c): "On
`X_𝒪`, `𝓕` is real-analytic in `(t, j)` near `(0, 0)`"), in the regime, on every torus of the
chain: for continuous linear maps `ℓ` into the fields of `T^{(n+1)}`
and `κ` into the currents of the level `j ≤ n`, a finite group `H` acting on `T^{(n+1)}` by the
translations `θ` and a character `ψ₀` of `H` whose kernel `T_p` fixes every `ℓ x` and every
`κ x`, and every block `O = {𝒪, -𝒪}` with `𝒪 ≠ ℤp`, the operator `Γ^{(j)}(U(ℓ x), κ x)`
(`levelStepGamma`) applied to a
vector of the block on `O` is real analytic in `x` at `0`, the translations of the level being
`ψ_j ∘ θ` (`levelTranslationHom`) on the star bonds and `levelFineTranslationHom ∘ θ` on the
currents.

Near `0` the operator commutes with `T_p` (`isKerIntertwining_levelStepGamma`: the configuration
`U(ℓ x)` is invariant under the lifts of `T_p`, `eventually_act_levelLandauConfig_eq_self`, and in
the regime), so it preserves the block (`IsKerIntertwining.mem_blochBlock`), which is
finite-dimensional; its matrix elements on the block are the real parts of the form of the step on
the chart (`UnitFormData.inner_starGammaOf_toLp`), analytic by
`eventually_isCosetAnalyticForm_stepUnitForm`, and a family with values in a
finite-dimensional subspace is analytic where its matrix elements are
(`AnalyticAt.of_inner_of_eventually_mem`). -/
theorem eventually_analyticAt_levelStepGamma_chainLandauConfig
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m : ℕ,
      ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
        (ℓ : F →L[ℝ] (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
          LieSpace G.lieInput_of_compactSpace))
        {H : Type*} [AddCommGroup H] [Fintype H]
        (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))) (ψ₀ : AddChar H ℂ),
        (∀ x, ∀ y ∈ ψ₀.ker, (LatticeSymm.translation (θ y)).fieldEquiv _ (ℓ x) = ℓ x) →
          ∀ O ∈ ψ₀.nonzeroBlochPairs, ∀ j (hj : j ≤ n) (κ : F →L[ℝ] P.LevelCurrents n m j hj),
            (∀ x, ∀ y ∈ ψ₀.ker, ∀ μ z,
              (κ x).ofLp (μ, P.levelFineTranslationHom n m j hj (θ y) + z) = (κ x).ofLp (μ, z)) →
            ∀ v : PiLp 2 (fun _ : (P.levelSets n m j hj).starBonds ↦
                LieSpace G.lieInput_of_compactSpace),
              v ∈ ((P.levelSets n m j hj).starRep (P.isTranslationInvariant_levelSets n m j hj)
                ((P.levelTranslationHom n m j).comp θ)
                (LieSpace G.lieInput_of_compactSpace)).blochBlock ψ₀ O →
            AnalyticAt ℝ (fun x ↦
              P.levelStepGamma n m j hj (P.chainLandauConfig n m (ℓ x)) (κ x) v) 0 := by
  filter_upwards [eventually_act_levelLandauConfig_eq_self,
    eventually_isRealRegime_levelUnitData_chainLandauConfig,
    eventually_isCosetAnalyticForm_stepUnitForm G L]
    with P hP hPR hF n m F _ _ ℓ H _ _ θ ψ₀ hℓ O hO j hj κ hκ v hv
  -- near `0`, `Γ^{(j)}(U(ℓ x), κ x)` commutes with the translations of `T_p`, so it preserves the
  -- Bloch blocks (`IsKerIntertwining.mem_blochBlock`)
  have hint : ∀ᶠ x in 𝓝 (0 : F),
      ((P.levelSets n m j hj).starRep (P.isTranslationInvariant_levelSets n m j hj)
        ((P.levelTranslationHom n m j).comp θ)
          (LieSpace G.lieInput_of_compactSpace)).IsKerIntertwining
        ((P.levelSets n m j hj).starRep (P.isTranslationInvariant_levelSets n m j hj)
          ((P.levelTranslationHom n m j).comp θ) (LieSpace G.lieInput_of_compactSpace)) ψ₀
        (P.levelStepGamma n m j hj (P.chainLandauConfig n m (ℓ x)) (κ x)) := by
    have h0 : Tendsto ℓ (𝓝 0) (𝓝 0) := by simpa using ℓ.continuous.tendsto 0
    filter_upwards [h0.eventually (hP n m n le_rfl),
      h0.eventually (P.eventually_isGField_chainLandauConfig n m),
      h0.eventually (hPR n m ⟨j, Nat.lt_succ_of_le hj⟩)] with x hx hxG hxR
    exact isKerIntertwining_levelStepGamma hj hxG
      (fun y hy ↦ hx (θ y) (hℓ x y hy))
      fun y hy ↦ LieSpace.translateForm_valForm1L2_eq_self (hκ x y hy)
  -- the matrix elements on the block are the real parts of the form of the step on the chart
  refine AnalyticAt.of_inner_of_eventually_mem (hint.mono fun x hx ↦ hx.mem_blochBlock hv)
    fun w hw ↦ (hF n m ℓ θ ψ₀ hℓ O hO j hj κ hκ v hv w hw).congr (Eventually.of_forall
      fun x ↦ ?_)
  beta_reduce
  rw [real_inner_comm]
  exact (UnitFormData.inner_starGammaOf_toLp (isSymm_stepUnitForm _ _ _) _ _).symm

/-- **The blocks of `Γ^{(j)}(U(B), c)` on a coset `𝒪 ≠ ℤp` are real analytic in `(B, c)` at `0`
along the currents invariant under `T_p`** (Supplement `S-prop:current-terms`(c): "On `X_𝒪`, `𝓕`
is real-analytic in `(t, j)` near `(0, 0)`"), in the regime, on every torus of the chain,
at every level `j ≤ n`, every label `q` and every coset `𝒪 ≠ ℤp` of `q`:
`eventually_analyticAt_levelStepGamma_chainLandauConfig` along the average over `T_p`
(`planeWaveAverage`), whose values are fixed by `T_p`, and along the invariant currents
(`mem_invariantLevelCurrents`). -/
theorem eventually_analyticAt_blochBlockMap_levelStepGamma_windowConfig
    [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in regime G L, ∀ n m : ℕ,
      ∀ j (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1))),
        ∀ O ∈ (planeWave q).nonzeroBlochPairs,
          ∀ w : ((P.levelSets n m j hj).starRep (P.isTranslationInvariant_levelSets n m j hj)
            (P.levelTranslationHom n m j) (LieSpace G.lieInput_of_compactSpace)).blochBlock
              (planeWave q) O,
          AnalyticAt ℝ (fun p : (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
              LieSpace G.lieInput_of_compactSpace) × P.invariantLevelCurrents n m j hj q ↦
            blochBlockMap
              ((P.levelSets n m j hj).starRep (P.isTranslationInvariant_levelSets n m j hj)
                (P.levelTranslationHom n m j) (LieSpace G.lieInput_of_compactSpace))
              ((P.levelSets n m j hj).starRep (P.isTranslationInvariant_levelSets n m j hj)
                (P.levelTranslationHom n m j) (LieSpace G.lieInput_of_compactSpace))
              (planeWave q)
              (P.levelStepGamma n m j hj (P.windowConfig n m q p.1) p.2) O w) 0 := by
  filter_upwards [eventually_analyticAt_levelStepGamma_chainLandauConfig]
    with P h n m j hj q O hO w
  set C := P.invariantLevelCurrents n m j hj q
  have h' := h n m ((planeWaveAverage _ q).comp (ContinuousLinearMap.fst ℝ _ C))
    (AddMonoidHom.id _) (planeWave q) (fun p _ hy ↦ fieldEquiv_translation_planeWaveAverage hy p.1)
    O hO j hj (C.subtypeL.comp (ContinuousLinearMap.snd ℝ _ C))
    (fun p y hy μ z ↦ P.mem_invariantLevelCurrents.1 p.2.2 y hy μ z)
  rw [AddMonoidHom.comp_id] at h'
  exact analyticAt_blochBlockMap_apply_of_mem h' w

end ZeroCouplingSetting

end CoreLean.WilsonLoop
