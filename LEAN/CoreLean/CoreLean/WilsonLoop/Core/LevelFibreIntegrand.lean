module

public import CoreLean.WilsonLoop.Core.ConfigFamily
public import CoreLean.WilsonLoop.Core.FieldComplexification
public import CoreLean.WilsonLoop.Core.LevelCosetOperators

/-!
# The one-loop integrand of the functionals of the levels

Supplement `S-sec:symbols` ("Symbols") and `S-prop:top-level`: on the torus `𝕋_m` of the chain of
the step `n + 1`, at the label `q` of a momentum `p` of the top lattice `T^{(n+1)}`, the coset sum
of the functional of the level `j ≤ n + 1`, `Σ_{𝒪 ≠ ℤp} F_{j,𝒪}(U(B))` at the configuration
`U(B)` in the Landau gauge (`chainLandauConfig`) of the fields `B` averaged over `T_p`, is near
`B = 0` the combination

`-½ Σ_{𝒪 ≠ ℤp} log det S̃_j(U(B))_𝒪 - ½ Σ_{𝒪 ≠ ℤp} log det Γ̃_j(U(B))_𝒪`

of coset sums of `log det` of the covariance and the ghost operator of the cosets
(`cosetLevelCovariance`, `cosetLevelGhostOperator`, `levelBlochFeynmanFunctional_eq_log_det`).
Both are analytic families of operators of `B` along `U(B)` (`configFamily`), invertible at
`B = 0`, which commute with `T_p` at the fields fixed by `T_p`
(`eventually_isTopTranslationInvariant_chainLandauConfig_planeWaveAverage`).  For such a family
the coset sum of `log det` has its one-loop integrand as sum over the fibres
(`hasPlaneWaveFibreSum_sum_log_det_configFamily`).  So the coset sum of the functional of the
level `j` has the sum over the fibres `χ ∉ ℤψ_q` of the combination `levelFibreIntegrand` of the
integrands of the two families
(`eventually_hasPlaneWaveFibreSum_sum_levelBlochFeynmanFunctional`): the symbol of `S-sec:symbols`,
`Π^N(p) = N^{-4} Σ_{p' ∉ ℤp} 𝓜(p', p)`, with an explicit integrand.

## Main definitions

* `ZeroCouplingSetting.levelCovarianceFamily`, `ZeroCouplingSetting.levelGhostFamily`: the
  families `B ↦ A(U(B))` (`configFamily`) of the covariance and the ghost operator of the cosets of
  the level `j`.
* `ZeroCouplingSetting.levelFibreIntegrand P n m q j χ`: the one-loop integrand of the functional
  of the level `j` at the fibre `χ`.

## Main statements

* `ZeroCouplingSetting.eventually_isTopTranslationInvariant_chainLandauConfig_planeWaveAverage`:
  the configurations `U(P_q B)` are fixed by `T_p` for `B` near `0`.
* `ZeroCouplingSetting.eventually_hasPlaneWaveFibreSum_sum_levelBlochFeynmanFunctional`:
  **`Π̂_{F_j}(q) = K⁻⁴ Σ_{χ ∉ ℤψ_q} 𝓜_j(χ)`** for the coset sum of the functional of the level
  `j`, `𝓜_j = levelFibreIntegrand`; `_of_subset`: the same pair by pair, for the sum over a set of
  pairs, with the integrand on the characters of these pairs.

## Implementation notes

* `levelFibreIntegrand` is read off the Bloch forms of the representative `S̃_j`, `Γ̃_j` of the
  closed form `S-eq:two-brackets`, not symmetrised.  It is not the source's integrand fibre by
  fibre.  By a hand estimate, not checked in Lean: the block of `Γ̃_j(1)` vanishes to order `4`
  at the fibre `p' → 0` (the block of `S̃_j(1)⁻¹` is of order `|p'|²` and that of `D̄_j(1)` of
  order `|p'|`), while the first derivative `D̄¹[B]ω(c) = i[B(c), ω(c₊)]` of `D̄_j` contains no
  difference, so that the vertex and the bubble of `Γ̃_j` carry the terms
  `D̄¹ᵀ (S̃⁻¹ - S̃⁻¹ D̄ Γ̃⁻¹ D̄ᵀ S̃⁻¹) D̄¹` against `Γ̃_j(1)⁻¹`, of order `|p'|⁻⁴`, which need not
  cancel fibre by fibre.  The source's integrand (from
  `S-eq:top-split` of `S-prop:top-level`, on the fixed transverse space `T₀ = (ran D̄₀)^⊥`, where
  the coarse term is `-Tr(P_T D̄¹ (D̄₀ᵀ D̄₀)⁻¹ D̄¹ᵀ P_T)`) has the same sum over the fibres and
  singularities of degree at most `2`, so the statements about the means over the momenta are
  about the sums, as for the bare functional (`Core/BareFibreIntegrand.lean`).

## References

* Supplement `S-sec:symbols` ("Cosets", "Symbols"), `S-eq:two-brackets`, `S-prop:top-level`,
  `S-prop:one-loop-window` (Step 1), `S-lem:infinite-volume`.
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

/-! ### The translations of the averaged fields -/

variable {P}

/-- **The configurations `U(P_q B)` of the averaged fields are fixed by the translations `T_p`**
for `B` near `0`, when `U(B)` is fixed by the translations of `T^{(n+1)}` which fix `B`: `P_q B`
is fixed by `T_p` (`fieldEquiv_translation_planeWaveAverage`).  In the regime the condition on
`U` holds (`eventually_act_levelLandauConfig_eq_self`). -/
theorem eventually_isTopTranslationInvariant_chainLandauConfig_planeWaveAverage {n m : ℕ}
    (hinv : ∀ᶠ B in 𝓝 0, ∀ a : Site ((P.chainScales n m).cellNum (n + 1)),
      (LatticeSymm.translation a).fieldEquiv (LieSpace G.lieInput_of_compactSpace) B = B →
        P.IsTopTranslationInvariant n m (P.chainLandauConfig n m B) a)
    (q : Site ((P.chainScales n m).cellNum (n + 1))) :
    ∀ᶠ B in 𝓝 0, ∀ y ∈ (planeWave q).ker, P.IsTopTranslationInvariant n m
      (P.chainLandauConfig n m (planeWaveAverage (LieSpace G.lieInput_of_compactSpace) q B)) y := by
  filter_upwards [(tendsto_planeWaveAverage_nhds_zero _ q).eventually hinv] with B hB y hy
  exact hB y (fieldEquiv_translation_planeWaveAverage hy B)

/-! ### The families of the levels -/

variable (P)

/-- **The covariance family of the level `j` at `q`**: `B ↦ S̃_j(U(B))`, the family
(`configFamily`) along the configuration `U(B)` in the Landau gauge (`chainLandauConfig`) of the
covariance of the cosets of the plane wave of `q`
(`cosetLevelCovariance`). -/
abbrev levelCovarianceFamily (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : ℕ) :
    (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) →
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) →L[ℝ]
        LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) :=
  configFamily (P.chainLandauConfig n m)
    (P.cosetLevelCovariance n m (AddMonoidHom.id _) (planeWave q) · j)

/-- **The ghost family of the level `j` at `q`**: `B ↦ Γ̃_j(U(B))`, the family
(`configFamily`) along `U(B)` of the ghost operator of the cosets of the plane wave of `q`
(`cosetLevelGhostOperator`). -/
abbrev levelGhostFamily (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : ℕ) :
    (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) →
      LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m j)) →L[ℝ]
        LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m j)) :=
  configFamily (P.chainLandauConfig n m)
    (P.cosetLevelGhostOperator n m (AddMonoidHom.id _) (planeWave q) · j)

/-- **The one-loop integrand of the functional of the level `j`** at the plane wave of `q` and
the fibre `χ` (Supplement `S-sec:symbols`, "Symbols", `S-eq:two-brackets`):
`-½ 𝓜_{S̃_j}(χ) - ½ 𝓜_{Γ̃_j}(χ)`, the combination of the one-loop integrands
(`blochFibreIntegrand`) of the covariance and ghost families of the level `j`, with the inverses of
their values at `B = 0` as block inverses, on the complex fields of the level `j` with the
translations `ψ_j` of `T^{(n+1)}`.

It is the integrand of the representative `S̃_j`, `Γ̃_j` of `S-eq:two-brackets`, not symmetrised;
only its sum over the fibres `χ ∉ ℤψ_q` is canonical (see the implementation notes of the
module). -/
def levelFibreIntegrand (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : ℕ)
    (χ : AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (-1 / 2 : ℝ) • blochFibreIntegrand
      (complexBondTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
      (RealForm.piLp (fun _ : Fin 4 × Site (P.levelSize n m j) ↦
        LieSpace.realForm G.lieInput_of_compactSpace) 2)
      (Ring.inverse (P.levelCovarianceFamily n m q j 0)) (P.levelCovarianceFamily n m q j) q χ +
    (-1 / 2 : ℝ) • blochFibreIntegrand
      (complexSiteTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
      (RealForm.piLp (fun _ : Site (P.levelSize n m j) ↦
        LieSpace.realForm G.lieInput_of_compactSpace) 2)
      (Ring.inverse (P.levelGhostFamily n m q j 0)) (P.levelGhostFamily n m q j) q χ

/-- **The coset sum of the functional of a level over a set of pairs has its one-loop integrand on
the characters of these pairs as sum over the fibres** (Supplement `S-sec:symbols`, "Symbols", pair
by pair: "the second-order coefficient in `t` of each quantity of this section, restricted to
`X_𝒪`, is `Σ_{p' ∈ 𝒪 ∪ (-𝒪)} 𝓜(p', p)`", for the functionals of the levels of
`S-eq:two-brackets`): in the regime, on every torus of the chain, at
every label `q` of `T^{(n+1)}`, every level `j ≤ n + 1` and every set `s` of pairs `𝒪 ≠ ℤp`,
`B ↦ Σ_{𝒪 ∈ s} F_{j,𝒪}(U(P_q B))`, with `F_{j,𝒪}` in the closed form
`-½ log det S - ½ log det(D̄_jᵀ S⁻¹ D̄_j)` (`levelBlochFeynmanFunctional`), is of class `C²` at
`0` and its symbol at `q` is `K⁻⁴ Σ_χ 𝓜_j(χ)` over the characters `χ` of the pairs of `s`, for
`𝓜_j = levelFibreIntegrand`.

Near `0` it is `-½ Σ_𝒪 log det S̃_{j,𝒪} - ½ Σ_𝒪 log det Γ̃_{j,𝒪}` at `U(P_q B)`
(`levelBlochFeynmanFunctional_eq_log_det`, the operators of the cosets being invertible near `0`,
`eventually_isUnit_comp_planeWaveAverage`), and both families have their integrands on the
characters of the pairs of `s` as sums over the fibres
(`hasPlaneWaveFibreSum_sum_log_det_configFamily_of_subset`). -/
theorem eventually_hasPlaneWaveFibreSum_sum_levelBlochFeynmanFunctional_of_subset
    [ConnectedSpace G.carrier] :
    ∀ᶠ P : ZeroCouplingSetting G L in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), ∀ j ≤ n + 1,
          ∀ s ⊆ (planeWave q).nonzeroBlochPairs,
          HasPlaneWaveFibreSum (fun B ↦ ∑ O ∈ s,
            P.levelBlochFeynmanFunctional n m
              (P.towerTranslationHom n m) (planeWave q)
              (P.chainLandauConfig n m
                (planeWaveAverage (LieSpace G.lieInput_of_compactSpace) q B)) j O) q
            ({χ | (planeWave q).blochPair χ ∈ s}.indicator (P.levelFibreIntegrand n m q j)) := by
  filter_upwards [eventually_act_levelLandauConfig_eq_self] with P hinv n m q j hj s hs
  set θ := AddMonoidHom.id (Site ((P.chainScales n m).cellNum (n + 1)))
  have h1 := P.chainLandauConfig_zero n m
  have hV := P.analyticAt_chainLandauConfig n m
  have hU : ∀ᶠ B in 𝓝 0, ∀ y ∈ (planeWave q).ker, P.IsTopTranslationInvariant n m
      (P.chainLandauConfig n m (planeWaveAverage (LieSpace G.lieInput_of_compactSpace) q B))
      (θ y) :=
    eventually_isTopTranslationInvariant_chainLandauConfig_planeWaveAverage (hinv n m n le_rfl) q
  -- the two families have their integrands as sums over the fibres
  have hS := hasPlaneWaveFibreSum_sum_log_det_configFamily_of_subset
    (isComplexification_bondTranslationRep ((P.towerTranslationHom n m j).comp θ)
      G.lieInput_of_compactSpace) (c := P.chainLandauConfig n m)
    (A := (P.cosetLevelCovariance n m θ (planeWave q) · j))
    (analyticAt_cosetLevelCovariance_apply θ (planeWave q) hV h1 hj)
    (by rw [h1]; exact isUnit_cosetLevelCovariance_one θ (planeWave q) hj)
    (hU.mono fun _ hB ↦ isKerIntertwining_cosetLevelCovariance hB hj) hs
  have hΓ := hasPlaneWaveFibreSum_sum_log_det_configFamily_of_subset
    (isComplexification_siteTranslationRep ((P.towerTranslationHom n m j).comp θ)
      G.lieInput_of_compactSpace) (c := P.chainLandauConfig n m)
    (A := (P.cosetLevelGhostOperator n m θ (planeWave q) · j))
    (analyticAt_cosetLevelGhostOperator_apply θ (planeWave q) hV h1 hj)
    (by rw [h1]; exact isUnit_cosetLevelGhostOperator_one θ (planeWave q) hj)
    (hU.mono fun _ hB ↦ isKerIntertwining_cosetLevelGhostOperator hB hj) hs
  refine (((hS.const_mul (-1 / 2)).add (hΓ.const_mul (-1 / 2))).congr ?_).congr_integrand
    fun χ _ ↦ ?_
  swap
  · simp only [← Set.indicator_const_smul', ← Set.indicator_add']
    rfl
  -- near `0`, the functional is the combination of the two coset sums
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
      (by rw [h1]; exact isUnit_cosetLevelCovariance_one θ (planeWave q) hj) q]
    with B hB hu hΔ hSu
  refine (Finset.sum_congr rfl fun O hO ↦ levelBlochFeynmanFunctional_eq_log_det hB hj hu hΔ hSu
    ((planeWave q).mem_nonzeroBlochPairs.1 (hs hO)).1).trans ?_
  simp only [Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun O _ ↦ by ring

/-- **The coset sum of the functional of a level has its one-loop integrand as sum over the
fibres** (Supplement `S-sec:symbols`, "Symbols": `Π^N(p) = N^{-4} Σ_{p' ∉ ℤp} 𝓜(p', p)`, for the
functionals of the levels of `S-eq:two-brackets`): in the regime, on every torus of the chain,
at every label `q` of `T^{(n+1)}` and every level `j ≤ n + 1`,
`B ↦ Σ_{𝒪 ≠ ℤp} F_{j,𝒪}(U(P_q B))`, with `F_{j,𝒪}` in the closed form
`-½ log det S - ½ log det(D̄_jᵀ S⁻¹ D̄_j)` (`levelBlochFeynmanFunctional`), is of class `C²` at
`0` and its symbol at `q` is `K⁻⁴ Σ_{χ ∉ ℤψ_q} 𝓜_j(χ)` for `𝓜_j = levelFibreIntegrand`
(`eventually_hasPlaneWaveFibreSum_sum_levelBlochFeynmanFunctional_of_subset` on all the pairs
`𝒪 ≠ ℤp`). -/
theorem eventually_hasPlaneWaveFibreSum_sum_levelBlochFeynmanFunctional
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), ∀ j ≤ n + 1,
          HasPlaneWaveFibreSum (fun B ↦ ∑ O ∈ (planeWave q).nonzeroBlochPairs,
            P.levelBlochFeynmanFunctional n m
              (P.towerTranslationHom n m) (planeWave q)
              (P.chainLandauConfig n m
                (planeWaveAverage (LieSpace G.lieInput_of_compactSpace) q B)) j O) q
            (P.levelFibreIntegrand n m q j) := by
  filter_upwards [eventually_hasPlaneWaveFibreSum_sum_levelBlochFeynmanFunctional_of_subset]
    with P hP n m q j hj
  exact (hP n m q j hj _ subset_rfl).of_indicator_nonzeroBlochPairs

end ZeroCouplingSetting

end CoreLean.WilsonLoop
