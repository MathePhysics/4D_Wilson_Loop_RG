import CoreLean.WilsonLoop.Core.LevelBlochClosedForm
import CoreLean.WilsonLoop.Core.LevelOperatorsAnalytic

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

* `Representation.analyticAt_blochBlockMap_apply`: the blocks of an analytic family of linear
  maps are analytic.
* `eventually_analyticAt_towerConfig_chainLandauConfig`: `U(B)` is real analytic in `B` at `0`,
  where it is `1`.
* `eventually_analyticAt_levelBlochFeynmanFunctional_chainLandauConfig`: **the closed form of
  `F_{j,𝒪}(U(B))` is real analytic in `B` at `0`**, along every continuous linear family of fields
  fixed by `T_p`.

## References

* Supplement `S-sec:symbols` ("Cosets"), `S-eq:two-brackets`, `S-prop:one-loop-window` (Step 1).
* Core `thm:background-field`(ii), `eq:moved-minimiser`.
-/

open Filter Representation
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace Representation

variable {H V W E : Type*} [AddCommGroup H] [Fintype H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ρ : Representation ℝ (Multiplicative H) V} {σ : Representation ℝ (Multiplicative H) W}
  {ψ₀ : AddChar H ℂ} {t₀ : E}

omit [FiniteDimensional ℝ V] in
/-- **The blocks of an analytic family of linear maps are analytic**: the block
`ι_{W_j}^* f ι_{V_j}` is a continuous linear function of `f`. -/
theorem analyticAt_blochBlockMap_apply {f : E → V →ₗ[ℝ] W}
    (hf : ∀ v, AnalyticAt ℝ (fun t ↦ f t v) t₀)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) (v : ρ.blochBlock ψ₀ j) :
    AnalyticAt ℝ (fun t ↦ blochBlockMap ρ σ ψ₀ (f t) j v) t₀ :=
  ((σ.blochBlock ψ₀ j).subtype.adjoint.toContinuousLinearMap.analyticAt _).comp (hf _)

end Representation

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup MultiscaleAverages SequenceIndex RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **`U(B)` is real analytic in `B` at `0`, where it is `1`** (the paragraph before Supplement
`S-lem:top-taylor`: `U(τ) = e^{ia₀𝓗_k(τB)}` with `𝓗_k` holomorphic and `𝓗_k(0) = 0`; Core
`thm:background-field`(ii)): in the regime, on every torus of the chain for the step `n + 1`, the
configuration `U(B)` read on the tower is `1` at `B = 0` and its values are real analytic in the
real field `B` of `T^{(n+1)}` at `0`.  The Landau-gauge field of the rows is holomorphic at `0` with
the value `0` (`exists_trivialLandauField_spec`), and the rows of `B` are a continuous real linear
function of `B` (`DomainSeq.layerRows`). -/
theorem eventually_analyticAt_towerConfig_chainLandauConfig [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      P.towerConfig n m (P.chainLandauConfig n m 0) = 1 ∧
        ∀ σ w, AnalyticAt ℝ
          (fun B ↦ ((P.towerConfig n m (P.chainLandauConfig n m B) σ w : GLN) : Mat)) 0 := by
  obtain ⟨Mc, _, _, hspec⟩ := exists_trivialLandauField_spec G.lieInput_of_compactSpace
    G.isClosed_mats G.isConnected_carrier L
  filter_upwards [ZeroCouplingSetting.eventually_regime_iff.2 ⟨1, one_pos, Mc, fun P _ h ↦ h⟩]
    with P hMc n m
  set D := DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (n + 1)
    (Nat.succ_le_succ le_rfl)
  obtain ⟨⟨han, h0, -⟩, -, -⟩ := hspec D.toSeqDom rfl hMc P.twentySeven_le_R
  -- the configuration in the Landau gauge of the rows `Y`, read on the tower
  let W : (LBond D.toSeqDom → Mat) → Config N (P.levelSize n m 0) := fun Y ↦
    P.towerConfig n m ((trivialLandauConfig D.toSeqDom G.lieInput_of_compactSpace Y).cast
      D.size_eq_N0.symm)
  have hW : ∀ σ w, AnalyticAt ℂ (fun Y ↦ ((W Y σ w : GLN) : Mat)) 0 := fun σ w ↦ by
    simp only [W, ZeroCouplingSetting.towerConfig, Config.cast_cast, Config.cast_apply,
      trivialLandauConfig]
    exact (RelativeAverage.moveC_analyticAt _ _ σ _).comp
      (han.const_smul (c := PairConcrete.aC D.toSeqDom))
  refine ⟨?_, fun σ w ↦ ?_⟩
  · change W (D.layerRows G.lieInput_of_compactSpace (n + 1) 0) = 1
    simp only [map_zero, W, ZeroCouplingSetting.towerConfig, trivialLandauConfig, h0, smul_zero,
      AverageHolo.moveC_zero, RelativeAverage.oneC_eq_one, Config.cast_one]
  · exact ((hW σ w).restrictScalars (𝕜 := ℝ)).comp_of_eq
      ((D.layerRows G.lieInput_of_compactSpace (n + 1)).analyticAt 0) (map_zero _)

/-- **The closed form of the functional of a level on a coset is real analytic at `U(B)`**
(Supplement `S-prop:one-loop-window`, Step 1, with `S-eq:two-brackets`): in the regime, on every
torus of the chain which admits the step `n + 1`, along every continuous real linear family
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
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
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
  filter_upwards [eventually_analyticAt_towerConfig_chainLandauConfig,
    eventually_isLinearGaugeSetting_chainLandauConfig, eventually_act_levelLandauConfig_eq_self,
    eventually_isKerIntertwining_chainLevelOperators_chainLandauConfig]
    with P hA hset hinv hint n m hm F _ _ ℓ H _ _ θ ψ₀ hθ O hO j hj
  have hℓ : Tendsto ℓ (𝓝 0) (𝓝 0) := ℓ.continuous.tendsto' 0 0 (map_zero ℓ)
  -- the configuration `U(ℓ x)` read on the tower: analytic, `1` at `0`
  set U : F → Config N (P.levelSize n m 0) := fun x ↦
    P.towerConfig n m (P.chainLandauConfig n m (ℓ x))
  have hU : ∀ σ w, AnalyticAt ℝ (fun x ↦ ((U x σ w : GLN) : Mat)) 0 := fun σ w ↦
    ((hA n m).2 σ w).comp_of_eq (ℓ.analyticAt 0) (map_zero ℓ)
  have h1 : U 0 = 1 := by
    simp only [U, map_zero]
    exact (hA n m).1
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
    (hℓ.eventually (hset n m hm)).self_of_nhds θ ψ₀ (hθ 0) O hO j hj
  -- near `0`: the block of `h` is the compression of the block of `𝐇`
  have hh : ∀ v, AnalyticAt ℝ (fun x ↦ blochBlockMap
      (bondTranslationRep ((P.towerTranslationHom n m 0).comp θ) G.lieInput_of_compactSpace)
      (bondTranslationRep ((P.towerTranslationHom n m 0).comp θ) G.lieInput_of_compactSpace) ψ₀
      (P.chainGaugeInvariantHessian n m (P.chainLandauConfig n m (ℓ x))) O v) 0 := fun v ↦ by
    refine (AnalyticAt.projCompress_orthogonal_range
      (analyticAt_blochBlockMap_apply hH O) (analyticAt_blochBlockMap_apply (hD 0 (by omega)) O)
      hS.injective_D v).congr ?_
    filter_upwards [hℓ.eventually (hinv n m hm n le_rfl), hℓ.eventually (hint n m hm)]
      with x hxinv hxint
    have hUx : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m (P.chainLandauConfig n m (ℓ x))
        (θ y) := fun y hy ↦ hxinv (θ y) (hθ x y hy)
    have hHx : (bondTranslationRep ((P.towerTranslationHom n m 0).comp θ)
        G.lieInput_of_compactSpace).IsKerIntertwining
        (bondTranslationRep ((P.towerTranslationHom n m 0).comp θ) G.lieInput_of_compactSpace) ψ₀
        (levelHessian G.lieInput_of_compactSpace (U x)) :=
      isIntertwiningMap_levelHessian _ fun k ↦
        P.translate_towerConfig_towerTranslationHom (hUx _ (Multiplicative.toAdd k).2)
    have hDx := (hxint θ ψ₀ (hθ x)).2.2 0 (Nat.zero_le _)
    have hρ := isUnitary_bondTranslationRep (hG := G.lieInput_of_compactSpace)
      (φ := (P.towerTranslationHom n m 0).comp θ)
    exact (LinearMap.congr_fun
      (hHx.blochBlockMap_projCompress_orthogonal_range hDx hρ O) v).symm
  exact analyticAt_feynmanLevelFunctional (analyticAt_blochBlockMap_apply (hD 0 (by omega)) O) hh
    (analyticAt_blochBlockMap_apply hQ O) (analyticAt_blochBlockMap_apply (hD j hj) O) hS

end CoreLean.WilsonLoop
