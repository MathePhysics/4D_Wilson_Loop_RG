module

public import CoreLean.WilsonLoop.Core.LevelFibreIntegrand
public import CoreLean.WilsonLoop.Core.LevelTopSplit

/-!
# The one-loop integrand of the split of the functional of a level

Supplement `S-prop:top-level` (a), `S-eq:top-split`, and `S-sec:symbols` ("Symbols"): on the
torus `𝕋_m` of the chain of the step `n + 1`, at the label `q` of a momentum `p` of the top
lattice `T^{(n+1)}`, the coset sum of the functional of the level `j ≤ n + 1` at the configuration
`U(B)` in the Landau gauge of the fields `B` averaged over `T_p` is near `B = 0`

`½ Σ_𝒪 log det A₁(U(B))_𝒪 - ½ Σ_𝒪 log det A₂(U(B))_𝒪 - ½ Σ_𝒪 log det Γ₀(U(B))_𝒪`,

the sums over the cosets `𝒪 ≠ ℤp`, with the operators of the split on the fixed transverse
space `T₀` (`levelBlochFeynmanFunctional_eq_log_det_split`): `A₁ = P_T Δ̃_j P_T + Q(1)`
(`cosetLevelSplitForm`), `A₂ = P_T (1 - Q) P_T + Q(1)` (`cosetLevelSplitProj`) and
`Γ₀ = D̄_jᵀ D̄_j + P₀` (`cosetLevelLaplacian`).  The three are analytic families along `U(B)`,
invertible at `B = 0`, which commute with `T_p` at the fields fixed by `T_p`, so the coset sum has
the sum over the fibres of the combination `levelSplitIntegrand` of their one-loop integrands
(`eventually_hasPlaneWaveFibreSum_sum_levelBlochFeynmanFunctional_split`).  The symbol of a
function is unique (`HasPlaneWaveFibreSum.sum_eq`), so these sums are those of the integrand
`levelFibreIntegrand` of the representative `S-eq:two-brackets`
(`eventually_sum_levelSplitIntegrand_eq_sum_levelFibreIntegrand`).

Unlike `levelFibreIntegrand`, `levelSplitIntegrand` is the integrand of the source's
representative: its propagators are those of the transverse form `P_T Δ_j P_T` on `T₀`, of the
projection `P_T Π_V P_T` and of `D̄_jᵀ D̄_j`.  By `S-prop:top-level` (c)–(e) these are bounded
below by `|p̂'|²` and its singularities are of degree at most `2`; in Lean the symbol is
`eventually_exists_isTorusSymbolAlong_levelSplitIntegrand` (`Core/LevelSplitSymbol.lean`), and the
bounds are the sorried
`eventually_isUniformInfiniteVolumeIntegrand_of_isTorusSymbolAlong_levelSplitIntegrand`.

## Main definitions

* `ZeroCouplingSetting.levelSplitFormFamily`, `levelSplitProjFamily`, `levelLaplacianFamily`:
  the families `B ↦ A(U(B))` (`configFamily`) of the three operators of the split.
* `ZeroCouplingSetting.levelSplitIntegrand P n m q j χ`: the one-loop integrand
  `½ 𝓜_{A₁} - ½ 𝓜_{A₂} - ½ 𝓜_{Γ₀}` of the split at the fibre `χ`.

## Main statements

* `ZeroCouplingSetting.eventually_hasPlaneWaveFibreSum_sum_levelBlochFeynmanFunctional_split`:
  the coset sum of the functional of the level `j` has the sum `levelSplitIntegrand` over the
  fibres.
* `ZeroCouplingSetting.eventually_sum_levelSplitIntegrand_eq_sum_levelFibreIntegrand`: the sums
  over the fibres of `levelSplitIntegrand` and `levelFibreIntegrand` agree.

## References

* Supplement `S-prop:top-level` (a), `S-eq:top-split`, `S-eq:two-brackets`, `S-sec:symbols`
  ("Cosets", "Symbols").
-/

@[expose] public section

open Filter Finset LinearMap Representation
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup MultiscaleAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-! ### The families of the split -/

/-- **The family of the transverse form of the split of the level `j` at `q`**:
`B ↦ A₁(U(B)) = P_T Δ̃_j(U(B)) P_T + Q(1)` (`cosetLevelSplitForm`), along the configuration
`U(B)` in the Landau gauge (`chainLandauConfig`), for the cosets of the plane wave of `q`. -/
abbrev levelSplitFormFamily (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : ℕ) :
    (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) →
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) →L[ℝ]
        LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) :=
  configFamily (P.chainLandauConfig n m)
    (P.cosetLevelSplitForm n m (AddMonoidHom.id _) (planeWave q) · j)

/-- **The family of the transverse projection of the split of the level `j` at `q`**:
`B ↦ A₂(U(B)) = P_T (1 - Q(U(B))) P_T + Q(1)` (`cosetLevelSplitProj`). -/
abbrev levelSplitProjFamily (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : ℕ) :
    (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) →
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) →L[ℝ]
        LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) :=
  configFamily (P.chainLandauConfig n m)
    (P.cosetLevelSplitProj n m (AddMonoidHom.id _) (planeWave q) · j)

/-- **The family of the Laplacian of the cosets of the level `j` at `q`**:
`B ↦ Γ₀(U(B)) = D̄_jᵀ D̄_j + P₀` (`cosetLevelLaplacian`). -/
abbrev levelLaplacianFamily (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : ℕ) :
    (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) →
      LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m j)) →L[ℝ]
        LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m j)) :=
  configFamily (P.chainLandauConfig n m)
    (P.cosetLevelLaplacian n m (AddMonoidHom.id _) (planeWave q) · j)

/-- **The one-loop integrand of the split of the functional of the level `j`** at the plane wave
of `q` and the fibre `χ` (Supplement `S-eq:top-split`, `S-sec:symbols`, "Symbols"):
`½ 𝓜_{A₁}(χ) - ½ 𝓜_{A₂}(χ) - ½ 𝓜_{Γ₀}(χ)`, the combination of the one-loop integrands
(`blochFibreIntegrand`) of the families of the transverse form and of the transverse projection
of the split and of the Laplacian of the cosets, with the inverses of their values at `B = 0` as
block inverses, on the complex fields of the level `j` with the translations `ψ_j` of
`T^{(n+1)}`.  It has the sums over the fibres of `levelFibreIntegrand`
(`eventually_sum_levelSplitIntegrand_eq_sum_levelFibreIntegrand`).  By `S-prop:top-level`
(c)–(e) its singularities are of degree at most `2`, with symbols along the chain
(`eventually_exists_isTorusSymbolAlong_levelSplitIntegrand`,
`exists_isTorusSymbolAlong_levelSplitIntegrand`). -/
def levelSplitIntegrand (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : ℕ)
    (χ : AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 2 : ℝ) • blochFibreIntegrand
      (complexBondTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
      (RealForm.piLp (fun _ : Fin 4 × Site (P.levelSize n m j) ↦
        LieSpace.realForm G.lieInput_of_compactSpace) 2)
      (Ring.inverse (P.levelSplitFormFamily n m q j 0)) (P.levelSplitFormFamily n m q j) q χ +
    (-1 / 2 : ℝ) • blochFibreIntegrand
      (complexBondTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
      (RealForm.piLp (fun _ : Fin 4 × Site (P.levelSize n m j) ↦
        LieSpace.realForm G.lieInput_of_compactSpace) 2)
      (Ring.inverse (P.levelSplitProjFamily n m q j 0)) (P.levelSplitProjFamily n m q j) q χ +
    (-1 / 2 : ℝ) • blochFibreIntegrand
      (complexSiteTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
      (RealForm.piLp (fun _ : Site (P.levelSize n m j) ↦
        LieSpace.realForm G.lieInput_of_compactSpace) 2)
      (Ring.inverse (P.levelLaplacianFamily n m q j 0)) (P.levelLaplacianFamily n m q j) q χ

/-! ### The sums over the fibres -/

/-- **The coset sum of the functional of a level has the one-loop integrand of the split as sum
over the fibres** (Supplement `S-prop:top-level` (a), `S-eq:top-split`, and `S-sec:symbols`,
"Symbols"): in the regime, on every torus of the chain, at every
label `q` of `T^{(n+1)}` and every level `j ≤ n + 1`, `B ↦ Σ_{𝒪 ≠ ℤp} F_{j,𝒪}(U(P_q B))` has the
symbol `K⁻⁴ Σ_{χ ∉ ℤψ_q} 𝓜(χ)` at `q` for `𝓜 = levelSplitIntegrand`.

Near `0` it is `½ Σ_𝒪 log det A₁ - ½ Σ_𝒪 log det A₂ - ½ Σ_𝒪 log det Γ₀` at `U(P_q B)`
(`levelBlochFeynmanFunctional_eq_log_det_split`, the operators being invertible near `0`,
`eventually_isUnit_comp_planeWaveAverage`), and the three families have their integrands as sums
over the fibres (`hasPlaneWaveFibreSum_sum_log_det_configFamily`). -/
theorem eventually_hasPlaneWaveFibreSum_sum_levelBlochFeynmanFunctional_split
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), ∀ j ≤ n + 1,
          HasPlaneWaveFibreSum (fun B ↦ ∑ O ∈ (planeWave q).nonzeroBlochPairs,
            P.levelBlochFeynmanFunctional n m
              (P.towerTranslationHom n m) (planeWave q)
              (P.chainLandauConfig n m
                (planeWaveAverage (LieSpace G.lieInput_of_compactSpace) q B)) j O) q
            (P.levelSplitIntegrand n m q j) := by
  filter_upwards [eventually_act_levelLandauConfig_eq_self] with P hinv n m q j hj
  set θ := AddMonoidHom.id (Site ((P.chainScales n m).cellNum (n + 1)))
  have h1 := P.chainLandauConfig_zero n m
  have hV := P.analyticAt_chainLandauConfig n m
  have hU : ∀ᶠ B in 𝓝 0, ∀ y ∈ (planeWave q).ker, P.IsTopTranslationInvariant n m
      (P.chainLandauConfig n m (planeWaveAverage (LieSpace G.lieInput_of_compactSpace) q B))
      (θ y) :=
    eventually_isTopTranslationInvariant_chainLandauConfig_planeWaveAverage (hinv n m n le_rfl) q
  -- the three families have their integrands as sums over the fibres
  have hA₁ := hasPlaneWaveFibreSum_sum_log_det_configFamily
    (isComplexification_bondTranslationRep ((P.towerTranslationHom n m j).comp θ)
      G.lieInput_of_compactSpace) (c := P.chainLandauConfig n m)
    (A := (P.cosetLevelSplitForm n m θ (planeWave q) · j))
    (analyticAt_cosetLevelSplitForm_apply θ (planeWave q) hV h1 hj)
    (by rw [h1]; exact isUnit_cosetLevelSplitForm_one θ (planeWave q) hj)
    (hU.mono fun _ hB ↦ isKerIntertwining_cosetLevelSplitForm hB hj)
  have hA₂ := hasPlaneWaveFibreSum_sum_log_det_configFamily
    (isComplexification_bondTranslationRep ((P.towerTranslationHom n m j).comp θ)
      G.lieInput_of_compactSpace) (c := P.chainLandauConfig n m)
    (A := (P.cosetLevelSplitProj n m θ (planeWave q) · j))
    (analyticAt_cosetLevelSplitProj_apply θ (planeWave q) hV h1 hj)
    (by rw [h1]; exact isUnit_cosetLevelSplitProj_one θ (planeWave q) hj)
    (hU.mono fun _ hB ↦ isKerIntertwining_cosetLevelSplitProj hB hj)
  have hΓ₀ := hasPlaneWaveFibreSum_sum_log_det_configFamily
    (isComplexification_siteTranslationRep ((P.towerTranslationHom n m j).comp θ)
      G.lieInput_of_compactSpace) (c := P.chainLandauConfig n m)
    (A := (P.cosetLevelLaplacian n m θ (planeWave q) · j))
    (analyticAt_cosetLevelLaplacian_apply θ (planeWave q) hV h1 hj)
    (by rw [h1]; exact isUnit_cosetLevelLaplacian_one θ (planeWave q) hj)
    (hU.mono fun _ hB ↦ isKerIntertwining_cosetLevelLaplacian hB hj)
  refine (((hA₁.const_mul (1 / 2)).add (hA₂.const_mul (-1 / 2))).add
    (hΓ₀.const_mul (-1 / 2))).congr ?_
  -- near `0`, the functional is the combination of the three coset sums
  filter_upwards [hU,
    eventually_isUnit_comp_planeWaveAverage
      (f := fun B ↦ P.chainCosetGhostOperator n m θ (planeWave q) (P.chainLandauConfig n m B))
      (analyticAt_chainCosetGhostOperator_apply θ (planeWave q) hV)
      (by rw [h1]; exact isUnit_chainCosetGhostOperator_one θ (planeWave q)) q,
    eventually_isUnit_comp_planeWaveAverage
      (f := fun B ↦ P.chainCosetFeynmanOperator n m θ (planeWave q) (P.chainLandauConfig n m B))
      (analyticAt_chainCosetFeynmanOperator_apply θ (planeWave q) hV h1)
      (by rw [h1]; exact isUnit_chainCosetFeynmanOperator_one θ (planeWave q)) q,
    eventually_isUnit_comp_planeWaveAverage
      (f := fun B ↦ P.cosetLevelCovariance n m θ (planeWave q) (P.chainLandauConfig n m B) j)
      (analyticAt_cosetLevelCovariance_apply θ (planeWave q) hV h1 hj)
      (by rw [h1]; exact isUnit_cosetLevelCovariance_one θ (planeWave q) hj) q,
    eventually_isUnit_comp_planeWaveAverage
      (f := fun B ↦ P.cosetLevelGhostOperator n m θ (planeWave q) (P.chainLandauConfig n m B) j)
      (analyticAt_cosetLevelGhostOperator_apply θ (planeWave q) hV h1 hj)
      (by rw [h1]; exact isUnit_cosetLevelGhostOperator_one θ (planeWave q) hj) q,
    eventually_isUnit_comp_planeWaveAverage
      (f := fun B ↦ P.cosetLevelLaplacian n m θ (planeWave q) (P.chainLandauConfig n m B) j)
      (analyticAt_cosetLevelLaplacian_apply θ (planeWave q) hV h1 hj)
      (by rw [h1]; exact isUnit_cosetLevelLaplacian_one θ (planeWave q) hj) q,
    eventually_isUnit_comp_planeWaveAverage
      (f := fun B ↦ P.cosetLevelSplitProj n m θ (planeWave q) (P.chainLandauConfig n m B) j)
      (analyticAt_cosetLevelSplitProj_apply θ (planeWave q) hV h1 hj)
      (by rw [h1]; exact isUnit_cosetLevelSplitProj_one θ (planeWave q) hj) q]
    with B hB hu hΔ hSu hΓ' hΓ hA
  refine (Finset.sum_congr rfl fun O hO ↦ levelBlochFeynmanFunctional_eq_log_det_split hB hj hu hΔ
    hSu hΓ' hΓ hA ((planeWave q).mem_nonzeroBlochPairs.1 hO).1).trans ?_
  simp only [Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun O _ ↦ by ring

/-- **The integrands of the two representatives have the same sums over the fibres**
(Supplement `S-prop:top-level` (a)): in the regime, on every torus of the chain,
at every label `q` of `T^{(n+1)}` and every level `j ≤ n + 1`, the sums over the
fibres `χ ∉ ℤψ_q` of the integrand `levelSplitIntegrand` of `S-eq:top-split` and of the integrand
`levelFibreIntegrand` of `S-eq:two-brackets` agree: both are sums over the fibres of the coset sum
of the functional of the level `j` (`HasPlaneWaveFibreSum.sum_eq`). -/
theorem eventually_sum_levelSplitIntegrand_eq_sum_levelFibreIntegrand [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), ∀ j ≤ n + 1,
          ∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave q), P.levelSplitIntegrand n m q j χ =
            ∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave q), P.levelFibreIntegrand n m q j χ := by
  filter_upwards [eventually_hasPlaneWaveFibreSum_sum_levelBlochFeynmanFunctional_split,
    eventually_hasPlaneWaveFibreSum_sum_levelBlochFeynmanFunctional] with P hs hf n m q j hj
  exact (hs n m q j hj).sum_eq (hf n m q j hj)

end ZeroCouplingSetting

end CoreLean.WilsonLoop
