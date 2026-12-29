module

public import CoreLean.WilsonLoop.Core.LevelBlockOperators
public import CoreLean.WilsonLoop.Core.LevelFibreIntegrand
public import CoreLean.WilsonLoop.Core.LevelStarGammaAnalytic
public import CoreLean.WilsonLoop.Core.LevelStepTranslation

/-!
# The one-loop integrand of the normalisations of the levels on the cosets

Supplement `S-sec:symbols` ("Symbols") for the normalisations `Z^{(j)}` of the steps, and
`S-eq:current-term`, `S-prop:current-terms`: on the torus `𝕋_m` of the chain of the step `n + 1`,
at the label `q` of a momentum `p` of the top lattice `T^{(n+1)}`, the coset sum of the
restrictions of `log Z^{(j)}` to the cosets `𝒪 ≠ ℤp`, at the configuration `U(B)` in the Landau
gauge (`chainLandauConfig`) of the fields `B` averaged over `T_p`, is

`Σ_{𝒪 ≠ ℤp} log Z^{(j)}_𝒪 = -Σ_𝒪 log det (L q)_𝒪 + Σ_𝒪 log ∫_{X_𝒪} e^{-⟨B̃, Γ_𝒪 B̃⟩/2} dB̃`

(`levelBlochLogNormalisation_chainLandauConfig`), with the map `L q` of the central bonds and the
form `Γ = C^* Δ^{(j)} C` of the step (`levelCentralOperator`, `levelGammaOperator`).  Near
`B = 0` the Gaussian integral of the block of `Γ` is `(2π)^{dim X_𝒪 / 2} det(Γ_𝒪)^{-1/2}`, so the
coset sum is `-Σ_𝒪 log det (L q)_𝒪 - ½ Σ_𝒪 log det Γ_𝒪` up to a constant.  Both families are
analytic at `B = 0` (`eventually_analyticAt_levelCentralOperator`,
`analyticAt_levelGammaOperator`), invertible at `B = 0` (the data at `U(0) = 1` are in
the real regime), and commute with `T_p` at the configurations `U(P_q B)`, whose data are invariant
under the translations of the level which lift those of `T_p`
(`isKerIntertwining_levelUnitData_of_isTopTranslationInvariant`).  So the coset sum has the sum
over the fibres of the combination `levelNormalisationFibreIntegrand` of the integrands of the two
families (`eventually_hasPlaneWaveFibreSum_sum_levelBlochLogNormalisation`), as the coset sums of
the functionals of the levels have that of `levelFibreIntegrand`
(`eventually_hasPlaneWaveFibreSum_sum_levelBlochFeynmanFunctional`); together they give the sums
over the fibres of the terms of the current `𝒥^{(j)}_𝒪 = log Z^{(j)}_𝒪 - (F_{j+1,𝒪} - F_{j,𝒪})`
(`Core/CurrentWindowLimit.lean`).

## Main definitions

* `CoordinateSets.complexStarRep`, `CoordinateSets.complexCoarseRep`: the translations on the
  `𝔤^c`-valued functions on the star bonds and on the bonds of the block lattice, which complexify
  `CoordinateSets.starRep` and `CoordinateSets.coarseRep`.
* `ZeroCouplingSetting.levelNormalisationFibreIntegrand P n m q j χ`: the one-loop integrand of
  the normalisation of the step `j + 1` at the fibre `χ`.

## Main statements

* `ZeroCouplingSetting.isKerIntertwining_levelUnitData_of_isTopTranslationInvariant`: the map of
  the central bonds and the form `Γ` then commute with `T_p`.
* `ZeroCouplingSetting.eventually_hasPlaneWaveFibreSum_sum_levelBlochLogNormalisation`:
  **`Π̂(q) = K⁻⁴ Σ_{χ ∉ ℤψ_q} 𝓜(χ)`** for the coset sum of `log Z^{(j)}`,
  `𝓜 = levelNormalisationFibreIntegrand`; `_of_subset`: the same pair by pair, for the sum over a
  set of pairs, with the integrand on the characters of these pairs.

## Implementation notes

* As `levelFibreIntegrand`, `levelNormalisationFibreIntegrand` is read off the Bloch forms of one
  representative and is not symmetrised; only its sum over the fibres `χ ∉ ℤψ_q` is canonical.

## References

* Supplement `S-sec:symbols` ("Cosets", "Symbols"), `S-eq:current-term`, `S-prop:current-terms`,
  `S-prop:one-loop-window` (Steps 1, 2).
* [WL] `lem:zero-coupling-family`, `eq:gaussian-normalisation`; Core `def:unit-form`.
-/

@[expose] public section

open Filter Finset LinearMap Representation
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

/-! ### The complex translations on the coordinates of a level -/

namespace CoordinateSets

variable {L m : ℕ} [NeZero m] (S : CoordinateSets L m) (hS : S.IsTranslationInvariant)
  {H : Type*} [AddCommGroup H] (φ : H →+ Site m) {G : GaugeGroup N} (hG : G.LieInput)

/-- **The translations on the `𝔤^c`-valued functions on the star bonds** `𝖻'^*`
(`Representation.translation`), which complexify `CoordinateSets.starRep`
(`CoordinateSets.isComplexification_starRep`).  Like `complexSiteTranslationRep`, this is
`Representation.translation` for an action (`CoordinateSets.starAddAction`) which is not an
instance; the definition only fixes that action. -/
def complexStarRep : Representation ℂ (Multiplicative H) (S.starBonds → G.lieCSubmodule hG) :=
  letI := S.starAddAction hS φ
  Representation.translation ℂ (G.lieCSubmodule hG) H S.starBonds

/-- **The translations on the `𝔤^c`-valued functions on the bonds `𝖼'` of the block lattice**
(`Representation.translation`), which complexify `CoordinateSets.coarseRep`
(`CoordinateSets.isComplexification_coarseRep`). -/
def complexCoarseRep : Representation ℂ (Multiplicative H) (S.coarse → G.lieCSubmodule hG) :=
  letI := S.coarseAddAction hS φ
  Representation.translation ℂ (G.lieCSubmodule hG) H S.coarse

variable {hS φ hG}

@[simp]
theorem complexStarRep_apply (g : Multiplicative H) (f : S.starBonds → G.lieCSubmodule hG)
    (b : S.starBonds) :
    S.complexStarRep hS φ hG g f b =
      f ⟨(b.1.1, b.1.2 + scaleSite L (φ g.toAdd)), (hS.add_mem_starBonds_iff _ _).2 b.2⟩ :=
  rfl

omit [NeZero m] in
@[simp]
theorem complexCoarseRep_apply (g : Multiplicative H) (f : S.coarse → G.lieCSubmodule hG)
    (c : S.coarse) :
    S.complexCoarseRep hS φ hG g f c =
      f ⟨(c.1.1, c.1.2 + φ g.toAdd), (hS.add_mem_coarse_iff _ _).2 c.2⟩ :=
  rfl

variable (hS φ hG)

/-- **The complex translations on the star bonds complexify the real ones**, along the real form
`RealForm.piLp` of `LieSpace.realForm` (`RealForm.isComplexification_translationL2`). -/
theorem isComplexification_starRep :
    (RealForm.piLp (fun _ : S.starBonds ↦ LieSpace.realForm hG) 2).IsComplexification
      (S.starRep hS φ (LieSpace hG)) (S.complexStarRep hS φ hG) :=
  letI := S.starAddAction hS φ
  RealForm.isComplexification_translationL2 H S.starBonds (LieSpace.realForm hG)

omit [NeZero m] in
/-- **The complex translations on the bonds of the block lattice complexify the real ones**, along
the real form `RealForm.piLp` of `LieSpace.realForm`
(`RealForm.isComplexification_translationL2`). -/
theorem isComplexification_coarseRep :
    (RealForm.piLp (fun _ : S.coarse ↦ LieSpace.realForm hG) 2).IsComplexification
      (S.coarseRep hS φ (LieSpace hG)) (S.complexCoarseRep hS φ hG) :=
  letI := S.coarseAddAction hS φ
  RealForm.isComplexification_translationL2 H S.coarse (LieSpace.realForm hG)

end CoordinateSets

namespace ZeroCouplingSetting

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-! ### The operators of the steps commute with `T_p` -/

/-- **The map of the central bonds and the form `Γ` of a level commute with `T_p`** (Supplement
`S-sec:symbols`, "Cosets"): on the torus `𝕋_m` of the chain of the step `n + 1`, at a
configuration `U` with values in `G` which is invariant under the lifts of the translations
`T_p = ker ψ₀` of `T^{(n+1)}`, both commute
with `T_p` acting through `levelTranslationHom` (`UnitFormData.isKerIntertwining_centralMap`,
`UnitFormData.isKerIntertwining_starGamma`, `IsTopTranslationInvariant.isInvariant_levelUnitData`).
-/
theorem isKerIntertwining_levelUnitData_of_isTopTranslationInvariant {n m : ℕ} (j : Fin (n + 1))
    {ψ₀ : AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ}
    {U : Config N (P.chainScales n m).size} (hU : LatticeKappa.IsGField G U)
    (hinv : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U y) :
    (P.levelCoarseRep n m j j.is_le (P.levelTranslationHom n m j)).IsKerIntertwining
        (P.levelCoarseRep n m j j.is_le (P.levelTranslationHom n m j)) ψ₀
        ((P.levelUnitData n m j j.is_le U).centralMap G.lieInput_of_compactSpace) ∧
      (P.levelStarRep n m j j.is_le (P.levelTranslationHom n m j)).IsKerIntertwining
        (P.levelStarRep n m j j.is_le (P.levelTranslationHom n m j)) ψ₀
        ((P.levelUnitData n m j j.is_le U).starGamma G.lieInput_of_compactSpace) := by
  have hS := P.isTranslationInvariant_levelSets n m j j.is_le
  have hVG := isGField_config_torusUnitData G.lieInput_of_compactSpace P.isLogRadius hU
    (S := P.chainScales n m) (e := P.e) (he := Scales.le_mT_torusChain) (R := P.R) (n := j)
    (hn := Nat.succ_le_succ j.is_le)
  have hinv' : ∀ y ∈ ψ₀.ker, (P.levelUnitData n m j j.is_le U).IsInvariant
      G.lieInput_of_compactSpace (LatticeSymm.translation (P.levelTranslationHom n m j y)) :=
    fun y hy ↦ (hinv y hy).isInvariant_levelUnitData j.is_le hU
  constructor
  · exact UnitFormData.isKerIntertwining_centralMap (d := P.levelUnitData n m j j.is_le U)
      (hS := hS) (φ := P.levelTranslationHom n m j) P.isLogRadius hVG (P.chainScales n m).odd_L
      hinv'
  · exact UnitFormData.isKerIntertwining_starGamma (d := P.levelUnitData n m j j.is_le U)
      (hS := hS) (φ := P.levelTranslationHom n m j) (P.chainScales n m).odd_L hinv'

/-! ### The integrand -/

/-- **The one-loop integrand of the normalisation of the step `j + 1`** at the plane wave of `q`
and the fibre `χ` (Supplement `S-sec:symbols`, "Symbols", for `log Z^{(j)}` in the form
`-log det (L q) - ½ log det Γ + const` of [WL] `eq:gaussian-normalisation`):
`-𝓜_{L q}(χ) - ½ 𝓜_Γ(χ)`, the combination of the one-loop integrands (`blochFibreIntegrand`) of
the families of the map of the central bonds and of the form `Γ` of the level
(`levelCentralOperator`, `levelGammaOperator`), with the inverses of their values at `B = 0` as
block inverses, on the complex functions on the bonds of the block lattice and on the star bonds
with the translations `levelTranslationHom` of `T^{(n+1)}`.

It is the integrand of one representative, not symmetrised; only its sum over the fibres
`χ ∉ ℤψ_q` is canonical. -/
def levelNormalisationFibreIntegrand (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (j : Fin (n + 1)) (χ : AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  -blochFibreIntegrand
      ((P.levelSets n m j j.is_le).complexCoarseRep
        (P.isTranslationInvariant_levelSets n m j j.is_le) (P.levelTranslationHom n m j)
        G.lieInput_of_compactSpace)
      (RealForm.piLp (fun _ : (P.levelSets n m j j.is_le).coarse ↦
        LieSpace.realForm G.lieInput_of_compactSpace) 2)
      (Ring.inverse (P.levelCentralOperator n m j 0)) (P.levelCentralOperator n m j) q χ +
    (-1 / 2 : ℝ) • blochFibreIntegrand
      ((P.levelSets n m j j.is_le).complexStarRep
        (P.isTranslationInvariant_levelSets n m j j.is_le) (P.levelTranslationHom n m j)
        G.lieInput_of_compactSpace)
      (RealForm.piLp (fun _ : (P.levelSets n m j j.is_le).starBonds ↦
        LieSpace.realForm G.lieInput_of_compactSpace) 2)
      (Ring.inverse (P.levelGammaOperator n m j 0)) (P.levelGammaOperator n m j) q χ

/-- **The coset sum of the normalisation of a step over a set of pairs has its one-loop integrand
on the characters of these pairs as sum over the fibres** (Supplement `S-sec:symbols`, "Symbols",
pair by pair: "the second-order coefficient in `t` of each quantity of this section, restricted to
`X_𝒪`, is `Σ_{p' ∈ 𝒪 ∪ (-𝒪)} 𝓜(p', p)`", for the restrictions `log Z^{(j)}_𝒪` of the
normalisations to the cosets, `S-prop:one-loop-window`, Step 1): in the regime, on every torus of
the chain, at every label `q` of `T^{(n+1)}`, every level
`j + 1 ≤ n + 1` and every set `s` of pairs `𝒪 ≠ ℤp`, `B ↦ Σ_{𝒪 ∈ s} log Z^{(j)}_𝒪(U(P_q B))`
(`levelBlochLogNormalisation`) is of class `C²` at `0` and its symbol at `q` is `K⁻⁴ Σ_χ 𝓜(χ)`
over the characters `χ` of the pairs of `s`, for `𝓜 = levelNormalisationFibreIntegrand`.

Near `0` it is `-Σ_𝒪 log det (L q)_𝒪 - ½ Σ_𝒪 log det Γ_𝒪` at `U(P_q B)` plus a constant
(`levelBlochLogNormalisation_chainLandauConfig`, `log_blochGaussianIntegral_eq_of_isUnit`, the
blocks of `Γ` being positive and invertible), and both families have their integrands on the
characters of the pairs of `s` as sums over the fibres
(`hasPlaneWaveFibreSum_sum_log_det_of_isUnit_of_subset`): they are analytic at `0`, invertible at
`0`, where the data are in the real regime, and they commute with `T_p` at `U(P_q B)`
(`isKerIntertwining_levelUnitData_of_isTopTranslationInvariant`). -/
theorem eventually_hasPlaneWaveFibreSum_sum_levelBlochLogNormalisation_of_subset
    [ConnectedSpace G.carrier] :
    ∀ᶠ P : ZeroCouplingSetting G L in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : Fin (n + 1)),
        ∀ s ⊆ (planeWave q).nonzeroBlochPairs,
        HasPlaneWaveFibreSum (fun B ↦ ∑ O ∈ s,
          P.levelBlochLogNormalisation n m j j.is_le (P.levelTranslationHom n m j) (planeWave q)
            (P.chainLandauConfig n m
              (planeWaveAverage (LieSpace G.lieInput_of_compactSpace) q B)) O) q
          ({χ | (planeWave q).blochPair χ ∈ s}.indicator
            (P.levelNormalisationFibreIntegrand n m q j)) := by
  filter_upwards [eventually_analyticAt_levelCentralOperator,
    eventually_isPositive_levelGammaOperator,
    eventually_isRealRegime_levelUnitData_chainLandauConfig,
    eventually_act_levelLandauConfig_eq_self]
    with P hC hpos hR hinv n m q j s hs
  have ht := tendsto_planeWaveAverage_nhds_zero (LieSpace G.lieInput_of_compactSpace) q
  -- at `U(P_q B)`, `B` near `0`: the data are in the real regime and the operators commute with
  -- `T_p`
  have hk : ∀ᶠ B in 𝓝 0, (P.levelUnitData n m j j.is_le
      (P.chainLandauConfig n m (planeWaveAverage _ q B))).IsRealRegime
        G.lieInput_of_compactSpace ∧
      (P.levelCoarseRep n m j j.is_le (P.levelTranslationHom n m j)).IsKerIntertwining
        (P.levelCoarseRep n m j j.is_le (P.levelTranslationHom n m j)) (planeWave q)
        (P.levelCentralOperator n m j (planeWaveAverage _ q B)) ∧
      (P.levelStarRep n m j j.is_le (P.levelTranslationHom n m j)).IsKerIntertwining
        (P.levelStarRep n m j j.is_le (P.levelTranslationHom n m j)) (planeWave q)
        (P.levelGammaOperator n m j (planeWaveAverage _ q B)) := by
    filter_upwards [ht.eventually (hR n m j),
      ht.eventually (P.eventually_isGField_chainLandauConfig n m),
      eventually_isTopTranslationInvariant_chainLandauConfig_planeWaveAverage
        (hinv n m n le_rfl) q] with B hRB hGB hTB
    exact ⟨hRB, P.isKerIntertwining_levelUnitData_of_isTopTranslationInvariant j hGB hTB⟩
  -- at `B = 0` the operators are invertible
  have hR₀ := (hk.self_of_nhds).1
  rw [map_zero] at hR₀
  have huC : IsUnit (P.levelCentralOperator n m j 0) :=
    isUnit_configFamily_iff.2 (hR₀.isRealUnitAverage.isUnit_centralMap _)
  have huΓ : IsUnit (P.levelGammaOperator n m j 0) :=
    isUnit_configFamily_iff.2 (UnitFormData.isUnit_starGamma hR₀.posDef)
  -- the two families have their integrands as sums over the fibres
  have hSC := hasPlaneWaveFibreSum_sum_log_det_of_isUnit_of_subset
    ((P.levelSets n m j j.is_le).isComplexification_coarseRep
      (P.isTranslationInvariant_levelSets n m j j.is_le) (P.levelTranslationHom n m j)
      G.lieInput_of_compactSpace)
    (hC n m j).contDiffAt (hk.mono fun _ h ↦ h.2.1) huC hs
  have hSΓ := hasPlaneWaveFibreSum_sum_log_det_of_isUnit_of_subset
    ((P.levelSets n m j j.is_le).isComplexification_starRep
      (P.isTranslationInvariant_levelSets n m j j.is_le) (P.levelTranslationHom n m j)
      G.lieInput_of_compactSpace)
    (P.analyticAt_levelGammaOperator n m j).contDiffAt (hk.mono fun _ h ↦ h.2.2) huΓ hs
  refine (((hSC.neg.add (hSΓ.const_mul (-1 / 2))).add_const
    (∑ O ∈ s, (Module.finrank ℝ
      ((P.levelStarRep n m j j.is_le (P.levelTranslationHom n m j)).blochBlock (planeWave q) O) :
        ℝ) / 2 * Real.log (2 * Real.pi))).congr ?_).congr_integrand fun χ _ ↦ ?_
  · -- near `0`, `log Z_𝒪 = -log det (L q)_𝒪 + (dim X_𝒪 / 2) log 2π - ½ log det Γ_𝒪`
    filter_upwards [hk, ht.eventually (hpos n m j)] with B ⟨hRB, _, hΓB⟩ hposB
    simp only [Pi.add_apply, Pi.neg_apply, ← sum_neg_distrib, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun O _ ↦ ?_
    rw [levelBlochLogNormalisation_chainLandauConfig, log_blochGaussianIntegral_eq_of_isUnit
      (isPositive_blochBlockMap hposB O)
      (hΓB.isUnit_blochBlockMap (UnitFormData.isUnit_starGamma hRB.posDef) O)]
    ring
  · simp only [← Set.indicator_neg', ← Set.indicator_const_smul', ← Set.indicator_add']
    rfl

/-- **The coset sum of the normalisation of a step has its one-loop integrand as sum over the
fibres** (Supplement `S-sec:symbols`, "Symbols": `Π^N(p) = N^{-4} Σ_{p' ∉ ℤp} 𝓜(p', p)`, for the
restrictions `log Z^{(j)}_𝒪` of the normalisations to the cosets, `S-prop:one-loop-window`,
Step 1): in the regime, on every torus of the chain, at every label
`q` of `T^{(n+1)}` and every level `j + 1 ≤ n + 1`, `B ↦ Σ_{𝒪 ≠ ℤp} log Z^{(j)}_𝒪(U(P_q B))`
(`levelBlochLogNormalisation`) is of class `C²` at `0` and its symbol at `q` is
`K⁻⁴ Σ_{χ ∉ ℤψ_q} 𝓜(χ)` for `𝓜 = levelNormalisationFibreIntegrand`
(`eventually_hasPlaneWaveFibreSum_sum_levelBlochLogNormalisation_of_subset` on all the pairs
`𝒪 ≠ ℤp`). -/
theorem eventually_hasPlaneWaveFibreSum_sum_levelBlochLogNormalisation
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : Fin (n + 1)),
        HasPlaneWaveFibreSum (fun B ↦ ∑ O ∈ (planeWave q).nonzeroBlochPairs,
          P.levelBlochLogNormalisation n m j j.is_le (P.levelTranslationHom n m j) (planeWave q)
            (P.chainLandauConfig n m
              (planeWaveAverage (LieSpace G.lieInput_of_compactSpace) q B)) O) q
          (P.levelNormalisationFibreIntegrand n m q j) := by
  filter_upwards [eventually_hasPlaneWaveFibreSum_sum_levelBlochLogNormalisation_of_subset]
    with P hP n m q j
  exact (hP n m q j _ subset_rfl).of_indicator_nonzeroBlochPairs

end ZeroCouplingSetting

end CoreLean.WilsonLoop
