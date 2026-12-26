module

public import CoreLean.WilsonLoop.Core.LevelBlochClosedForm
public import CoreLean.WilsonLoop.Core.LevelOperatorsAnalytic
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochAnalytic

/-!
# The functionals of the levels on the Bloch cosets are analytic at `U(B)`

Supplement `S-prop:one-loop-window`, Step 1, and `S-sec:symbols`, "Cosets": on a Bloch block
`O = {𝒪, -𝒪}` with `𝒪 ≠ ℤp`, the functional `F_{j,𝒪}` of the level `j` at the configuration
`U(B)` in the Landau gauge is the closed form `-½ log det S - ½ log det(D̄_jᵀ S⁻¹ D̄_j)` of
`S-eq:two-brackets` (`eventually_levelBlochFunctional_chainLandauConfig_eq`).  This file shows that
the closed form is real analytic in `B` at `0`, along the fields fixed by the translations `T_p`:
`U(B)` is real analytic in `B` (the Landau-gauge field of the rows is holomorphic), the blocks of
`D`, `Q_j`, `D̄_j` and `𝐇` at `U(B)` are then real analytic
(`Core/LevelOperatorsAnalytic.lean`), and so is the block of `h = (1 - Π_D) 𝐇 (1 - Π_D)`, which is
`(1 - Π_{D_𝒪}) 𝐇_𝒪 (1 - Π_{D_𝒪})` (`IsKerIntertwining.blochBlockMap_projCompress_orthogonal_range`)
with `D_𝒪` injective at `B = 0`.

## Main statements

* `ZeroCouplingSetting.towerConfig_chainLandauConfig_zero` and
  `analyticAt_towerConfig_chainLandauConfig`: `U(B)` read on the tower is `1` at `B = 0` and real
  analytic there.
* `eventually_analyticAt_levelBlochFeynmanFunctional_chainLandauConfig`: **the closed form of
  `F_{j,𝒪}(U(B))` is real analytic in `B` at `0`**, along every continuous linear family of fields
  fixed by `T_p`.

## References

* Supplement `S-sec:symbols` ("Cosets"), `S-eq:two-brackets`, `S-prop:one-loop-window` (Step 1).
* Core `thm:background-field`(ii), `eq:moved-minimiser`.
-/

@[expose] public section

open Filter Representation
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup MultiscaleAverages SequenceIndex RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L) (n m : ℕ)

/-- `U(B)` read on the tower is `1` at `B = 0` (Core `eq:moved-minimiser`). -/
theorem towerConfig_chainLandauConfig_zero :
    P.towerConfig n m (P.chainLandauConfig n m 0) = 1 := by
  rw [P.chainLandauConfig_zero, towerConfig, Config.cast_one]

/-- `U(B)` read on the tower is real analytic in `B` at `0` (Core `thm:background-field`(ii)): the
tower reads the configuration through `(P.chainScales n m).size_eq_nn`. -/
theorem analyticAt_towerConfig_chainLandauConfig :
    Config.AnalyticFamilyAt (fun B ↦ P.towerConfig n m (P.chainLandauConfig n m B)) 0 :=
  (P.analyticAt_chainLandauConfig n m).cast _

end ZeroCouplingSetting

/-- The value and the analyticity of `U(B)` at `0`, stated in the regime (Supplement
`S-lem:top-taylor`). They hold for every setting:
`ZeroCouplingSetting.chainLandauConfig_zero`, `ZeroCouplingSetting.analyticAt_chainLandauConfig`. -/
theorem eventually_analyticAt_chainLandauConfig :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      P.chainLandauConfig n m 0 = 1 ∧
        ∀ σ w, AnalyticAt ℝ (fun B ↦ ((P.chainLandauConfig n m B σ w : GLN) : Mat)) 0 :=
  .of_forall fun P n m ↦ ⟨P.chainLandauConfig_zero n m, P.analyticAt_chainLandauConfig n m⟩

/-- **The closed form of the functional of a level on a coset is real analytic at `U(B)`**
(Supplement `S-prop:one-loop-window`, Step 1, with `S-eq:two-brackets`): in the regime, on every
torus of the chain, along every continuous real linear family
`x ↦ ℓ x` of fields of `T^{(n+1)}`, for every finite group `H` acting on `T^{(n+1)}` by the
translations `θ` and every character `ψ₀` of `H` whose kernel `T_p` fixes every `ℓ x`, on every
block `O = {𝒪, -𝒪}` with `𝒪 ≠ ℤp` and at every level `j ≤ n + 1`,
`x ↦ -½ log det S - ½ log det(D̄_jᵀ S⁻¹ D̄_j)` at `U(ℓ x)` (`levelBlochFeynmanFunctional`) is real
analytic at `0`.

The blocks of `D`, `Q_j`, `D̄_j` and `𝐇` at `U(ℓ x)` are analytic
(`analyticAt_levelGaugeAction_apply`, `analyticAt_seqComp_levelStep_apply`,
`analyticAt_levelHessian_apply`, `Representation.analyticAt_blochBlockMap_apply`); near `0` the
block of `h` is `(1 - Π_{D_𝒪}) 𝐇_𝒪 (1 - Π_{D_𝒪})`, `𝐇` and `D` commuting with `T_p`
(`IsKerIntertwining.blochBlockMap_projCompress_orthogonal_range`), which is analytic since `D_𝒪`
is injective at `0` (`AnalyticAt.projCompress_orthogonal_range`); and at `0` the blocks are in the
setting `S-eq:linear-setting` (`eventually_isLinearGaugeSetting_chainLandauConfig`), where the
closed form is analytic (`analyticAt_feynmanLevelFunctional`). -/
theorem eventually_analyticAt_levelBlochFeynmanFunctional_chainLandauConfig
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
          (ℓ : F →L[ℝ] (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
            LieSpace G.lieInput_of_compactSpace))
          {H : Type*} [AddCommGroup H] [Fintype H]
          (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))) (ψ₀ : AddChar H ℂ),
          (∀ x, ∀ y ∈ ψ₀.ker, (LatticeSymm.translation (θ y)).fieldEquiv _ (ℓ x) = ℓ x) →
            ∀ O ∈ ψ₀.nonzeroBlochPairs, ∀ j ≤ n + 1,
              AnalyticAt ℝ (fun x ↦ P.levelBlochFeynmanFunctional n m
                (fun j ↦ (P.towerTranslationHom n m j).comp θ) ψ₀
                (P.chainLandauConfig n m (ℓ x)) j O) 0 := by
  filter_upwards [eventually_isLinearGaugeSetting_chainLandauConfig,
    eventually_act_levelLandauConfig_eq_self,
    eventually_isKerIntertwining_chainLevelOperators_chainLandauConfig]
    with P hset hinv hint n m F _ _ ℓ H _ _ θ ψ₀ hθ O hO j hj
  have hℓ : Tendsto ℓ (𝓝 0) (𝓝 0) := ℓ.continuous.tendsto' 0 0 (map_zero ℓ)
  -- the configuration `U(ℓ x)` read on the tower: analytic, `1` at `0`
  set U : F → Config N (P.levelSize n m 0) := fun x ↦
    P.towerConfig n m (P.chainLandauConfig n m (ℓ x))
  have hU : ∀ σ w, AnalyticAt ℝ (fun x ↦ ((U x σ w : GLN) : Mat)) 0 := fun σ w ↦
    (P.analyticAt_towerConfig_chainLandauConfig n m σ w).comp_of_eq (ℓ.analyticAt 0) (map_zero ℓ)
  have h1 : U 0 = 1 := by
    simp only [U, map_zero]
    exact P.towerConfig_chainLandauConfig_zero n m
  have hr := P.isLogRadius.pos
  have hr₁ := P.isLogRadius.lt_one.le
  -- the operators of the levels at `U(ℓ x)` and their blocks
  have hD : ∀ i ≤ n + 1, ∀ f, AnalyticAt ℝ (fun x ↦ P.chainLevelGaugeAction n m
      (P.chainLandauConfig n m (ℓ x)) i f) 0 := fun i hi ↦
    analyticAt_levelGaugeAction_apply _ hr hr₁ hU h1 (P.le_chainScales_k m hi)
  have hQ : ∀ f, AnalyticAt ℝ (fun x ↦ seqComp (P.chainLevelStep n m
      (P.chainLandauConfig n m (ℓ x))) j f) 0 :=
    analyticAt_seqComp_levelStep_apply _ hr hr₁ hU h1 (P.le_chainScales_k m hj)
  have hH : ∀ f, AnalyticAt ℝ (fun x ↦ levelHessian G.lieInput_of_compactSpace (U x) f) 0 :=
    analyticAt_levelHessian_apply _ hU
  -- at `0`: the setting `S-eq:linear-setting` on the block
  have hS : P.IsLevelBlochLinearSetting n m (fun j ↦ (P.towerTranslationHom n m j).comp θ) ψ₀
      (P.chainLandauConfig n m (ℓ 0)) j O :=
    (hℓ.eventually (hset n m)).self_of_nhds θ ψ₀ (hθ 0) O hO j hj
  -- near `0`: the operators commute with `T_p`, so the block of `h` is analytic
  have hint' : ∀ᶠ x in 𝓝 0,
      (siteTranslationRep ((P.towerTranslationHom n m 0).comp θ)
        G.lieInput_of_compactSpace).IsKerIntertwining
        (bondTranslationRep ((P.towerTranslationHom n m 0).comp θ) G.lieInput_of_compactSpace) ψ₀
        (P.chainLevelGaugeAction n m (P.chainLandauConfig n m (ℓ x)) 0) ∧
      (bondTranslationRep ((P.towerTranslationHom n m 0).comp θ)
        G.lieInput_of_compactSpace).IsKerIntertwining
        (bondTranslationRep ((P.towerTranslationHom n m 0).comp θ) G.lieInput_of_compactSpace) ψ₀
        (levelHessian G.lieInput_of_compactSpace (U x)) := by
    filter_upwards [hℓ.eventually (hinv n m n le_rfl), hℓ.eventually (hint n m)]
      with x hxinv hxint
    refine ⟨(hxint θ ψ₀ (hθ x)).2.2 0 (Nat.zero_le _), isIntertwiningMap_levelHessian _ fun k ↦
      P.translate_towerConfig_towerTranslationHom (hxinv _ (hθ x _ (Multiplicative.toAdd k).2))⟩
  have hh := analyticAt_blochBlockMap_projCompress_apply isUnitary_bondTranslationRep
    (hD 0 (by omega)) hH hint' hS.injective_D
  exact analyticAt_feynmanLevelFunctional (analyticAt_blochBlockMap_apply (hD 0 (by omega)) O) hh
    (analyticAt_blochBlockMap_apply hQ O) (analyticAt_blochBlockMap_apply (hD j hj) O) hS

end CoreLean.WilsonLoop
