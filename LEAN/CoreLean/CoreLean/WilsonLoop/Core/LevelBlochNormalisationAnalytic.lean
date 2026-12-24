module

public import CoreLean.WilsonLoop.Core.LandauBlochNormalisation
public import CoreLean.WilsonLoop.Core.LevelBlochAnalytic
public import CoreLean.WilsonLoop.Core.ZeroCouplingAnalytic

@[expose] public section

/-!
# The normalisations of the levels on the Bloch cosets are analytic at `U(B)`

Supplement `S-prop:one-loop-window`, Step 1: the window identity is formed with the restrictions
`log Z^{(j)}_𝒪` of the normalisations of the steps to the Bloch blocks
(`ZeroCouplingSetting.levelBlochLogNormalisation`), and Step 2 reads their polarisations, the
second derivatives in the field `B` at `0` of `log Z^{(j)}_𝒪(U(B))`.  In the chart of [WL]
`lem:zero-coupling-family`,

`log Z^{(j)}_𝒪 = -log |det (L q)_𝒪| + log ∫_{X_𝒪} e^{-⟨B̃, Γ_𝒪 B̃⟩/2} dB̃`,

with the blocks of the map `ν ↦ (L q_c ν(c))_c` of the central bonds and of the form
`Γ = C^* Δ^{(j)} C` ([WL] `eq:gaussian-normalisation`, Core `def:unit-form`).  Both are analytic in
the configuration near `U = 1` (Core `lem:unit-average-bond`(i), `thm:unit-lattice`(iii):
`ZeroCouplingSetting.analyticAt_unitQcLie_levelUnitData`,
`ZeroCouplingSetting.analyticAt_unitRealForm_levelUnitData`), so their blocks are
(`Representation.analyticAt_blochBlockMap_apply`,
`Representation.analyticAt_blochGaussianIntegral`).
At `U = 1` the form `Γ` is positive definite and the map of the central bonds is invertible and
commutes with every translation, so its blocks are invertible
(`Representation.IsKerIntertwining.isUnit_blochBlockMap`); the logarithms are then analytic.

## Main statements

* `ZeroCouplingSetting.analyticAt_levelBlochLogNormalisation`: **`log Z^{(j)}_𝒪` is analytic along
  every analytic family of configurations through `1`** with values in `G`, on every block of the
  pairs `{𝒪, -𝒪}`, for every finite group of translations and every character.
* `ZeroCouplingSetting.eventually_analyticAt_levelBlochLogNormalisation_chainLandauConfig`: so is
  `x ↦ log Z^{(j)}_𝒪(U(ℓ x))` at `0`, for the configurations `U(B)` in the Landau gauge and every
  continuous linear map `ℓ` into the fields.

## Implementation notes

The restrictions are compressions, so that they are defined at every configuration; the analyticity
holds without any invariance of the configuration under the translations `T_p`, which enters only
at `U = 1`, where it is automatic.

## References

* Supplement `S-prop:one-loop-window` (Step 1), `S-sec:symbols` ("Cosets").
* [WL] `lem:zero-coupling-family`, `eq:gaussian-normalisation`.
* Core `def:unit-form`, `thm:unit-lattice`(iii), `lem:unit-average-bond`(i).
-/

open Filter Finset Representation
open scoped Topology RealInnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

/-- **The restriction of `log Z^{(j)}` to a Bloch block is analytic in the configuration near
`1`** (Supplement `S-prop:one-loop-window`, Step 1, with [WL] `lem:zero-coupling-family`: the
restriction `log Z^{(j)}_𝒪 = -log |det (L q)_𝒪| + log ∫_{X_𝒪} e^{-⟨B̃, Γ_𝒪 B̃⟩/2} dB̃` of the
logarithm of the Gaussian normalisation of the step `j + 1`, [WL] `eq:gaussian-normalisation`), in
the regime, at every level `j + 1 ≤ n + 1` of every torus of the chain which admits the step
`n + 1`: along a family `U(p)` of configurations of the torus, with values in `G` near `p₀`, whose
values on the positive bonds are analytic at `p₀`, with `U(p₀) = 1`, for every finite group `H`
acting by the translations `φ` of `T^{(j+1)}`, every character `ψ₀` of `H` and every block `O` of
a pair `{𝒪, -𝒪}`, `p ↦ log Z^{(j)}_O(U(p))` (`levelBlochLogNormalisation`) is analytic at `p₀`.

The maps `L q_c` and the form `Γ` are analytic along the family
(`analyticAt_unitQcLie_levelUnitData`, `analyticAt_unitRealForm_levelUnitData`), hence so are the
determinant of the block of the map of the central bonds and the Gaussian integral of the block of
`Γ` (`Representation.analyticAt_blochGaussianIntegral`).  At `U = 1` the data are in the real
regime (`eventually_isRealRegime_levelUnitData_levelMinimiser` at `B = 0`): `Γ` is positive
definite, so the Gaussian integral is positive, and the map of the central bonds is invertible and
commutes with every translation, the data at `1` being invariant
(`UnitFormData.isKerIntertwining_centralMap`), so that its block is invertible. -/
theorem analyticAt_levelBlochLogNormalisation [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
      ∀ j (hj : j ≤ n) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        (U : E → Config N (P.chainScales n m).size) (p₀ : E),
        (∀ᶠ p in 𝓝 p₀, ∀ σ w, U p σ w ∈ G.carrier) →
        U p₀ = 1 → (∀ σ w, AnalyticAt ℝ (fun p ↦ ((U p σ w : Mat))) p₀) →
        ∀ {H : Type*} [AddCommGroup H] [Fintype H]
          (φ : H →+ Site ((P.chainScales n m).cellNum (j + 1))) (ψ₀ : AddChar H ℂ),
          ∀ O ∈ univ.image ψ₀.blochPair,
            AnalyticAt ℝ (fun p ↦ P.levelBlochLogNormalisation n m j hj φ ψ₀ (U p) O) p₀ := by
  filter_upwards [analyticAt_unitRealForm_levelUnitData, analyticAt_unitQcLie_levelUnitData,
    eventually_isRealRegime_levelUnitData_levelMinimiser]
    with P hΓ hq hR n m hm j hj E _ _ U p₀ hUG h1 hU H _ _ φ ψ₀ O _
  -- the data at `U(p₀) = 1` are in the real regime
  have hR₀ : (P.levelUnitData n m j hj (U p₀)).IsRealRegime G.lieInput_of_compactSpace := by
    have h := (hR n m hm j hj).self_of_nhds
    rwa [P.levelMinimiser_zero hm hj, ← h1] at h
  -- the restriction on the sets of the level, which do not depend on the configuration
  have hS := isTranslationInvariant_sets_torusUnitData (n := j) (hn := Nat.succ_le_succ hj)
    G.lieInput_of_compactSpace (S := P.chainScales n m) (e := P.e) (he := Scales.le_mT_torusChain)
    (R := P.R) (r := P.r) (U p₀)
  set ρc := (P.levelSets n m j hj).coarseRep hS φ (LieSpace G.lieInput_of_compactSpace)
  set ρs := (P.levelSets n m j hj).starRep hS φ (LieSpace G.lieInput_of_compactSpace)
  have e : ∀ p, P.levelBlochLogNormalisation n m j hj φ ψ₀ (U p) O =
      -Real.log |LinearMap.det (blochBlockMap ρc ρc ψ₀
        ((P.levelUnitData n m j hj (U p)).centralMap G.lieInput_of_compactSpace) O)| +
      Real.log (ρs.blochGaussianIntegral ψ₀
        ((P.levelUnitData n m j hj (U p)).starGamma G.lieInput_of_compactSpace) O) :=
    fun _ ↦ rfl
  simp only [e]
  -- the Gaussian integral of the block of `Γ`, whose form is `Γ_{U(p)}`
  have hform : ∀ p (v : PiLp 2 fun _ : (P.levelSets n m j hj).starBonds ↦
      LieSpace G.lieInput_of_compactSpace),
      ⟪v, (P.levelUnitData n m j hj (U p)).starGamma G.lieInput_of_compactSpace v⟫ =
        unitRealForm G.lieInput_of_compactSpace (P.levelUnitData n m j hj (U p))
          (P.levelSets n m j hj).starBonds v.ofLp := fun p v ↦
    UnitFormData.inner_toLp_starGamma_toLp (d := P.levelUnitData n m j hj (U p)) v.ofLp
  have hΓ₀ : ∀ v ≠ 0,
      0 < ⟪v, (P.levelUnitData n m j hj (U p₀)).starGamma G.lieInput_of_compactSpace v⟫ :=
    fun v hv ↦ (hR₀.posDef _ fun h ↦ hv (WithLp.ofLp_injective 2 (by simpa using h))).trans_eq
      (hform p₀ v).symm
  have hI := analyticAt_blochGaussianIntegral (ρ := ρs) (ψ₀ := ψ₀) (j := O)
    (A := fun p ↦ (P.levelUnitData n m j hj (U p)).starGamma G.lieInput_of_compactSpace)
    (fun v _ ↦ (hΓ n m hm j hj U p₀ hUG h1 hU v.ofLp).congr
      (Eventually.of_forall fun p ↦ (hform p v).symm)) fun v _ ↦ hΓ₀ v
  have hIpos := blochGaussianIntegral_pos (ρ := ρs) (ψ₀ := ψ₀) (j := O) fun v _ ↦ hΓ₀ v
  -- the determinant of the block of the map of the central bonds
  have hcf : ∀ p (f : PiLp 2 fun _ : (P.levelSets n m j hj).coarse ↦
      LieSpace G.lieInput_of_compactSpace),
      (P.levelUnitData n m j hj (U p)).centralMap G.lieInput_of_compactSpace f =
        WithLp.toLp 2 fun c : (P.levelSets n m j hj).coarse ↦ unitQcLie G.lieInput_of_compactSpace
          P.r (P.chainScales n m).L (P.levelUnitData n m j hj (U p)).config c (f.ofLp c) :=
    fun _ _ ↦ rfl
  have hqc : ∀ (f : PiLp 2 fun _ : (P.levelSets n m j hj).coarse ↦
      LieSpace G.lieInput_of_compactSpace), AnalyticAt ℝ
        (fun p (c : (P.levelSets n m j hj).coarse) ↦ unitQcLie G.lieInput_of_compactSpace P.r
          (P.chainScales n m).L (P.levelUnitData n m j hj (U p)).config c (f.ofLp c)) p₀ :=
    fun f ↦ analyticAt_pi_iff.2 fun c ↦ hq n m hm j hj U p₀ hUG h1 hU c c.2 (f.ofLp c)
  have hdet := AnalyticAt.linearMap_det (analyticAt_blochBlockMap_apply (ρ := ρc) (σ := ρc)
    (ψ₀ := ψ₀) (f := fun p ↦ (P.levelUnitData n m j hj (U p)).centralMap G.lieInput_of_compactSpace)
    (fun f ↦ (((PiLp.continuousLinearEquiv 2 ℝ fun _ : (P.levelSets n m j hj).coarse ↦
      LieSpace G.lieInput_of_compactSpace).symm.analyticAt _).comp (hqc f)).congr
        (Eventually.of_forall fun p ↦ (hcf p f).symm)) O)
  -- at `U(p₀) = 1` the map of the central bonds is invertible and commutes with the translations
  have hU₁ : LatticeKappa.IsGField G (U p₀) := fun μ x ↦ by
    rw [h1]
    exact G.carrier.one_mem
  have hD : ρc.IsKerIntertwining ρc ψ₀
      ((P.levelUnitData n m j hj (U p₀)).centralMap G.lieInput_of_compactSpace) :=
    UnitFormData.isKerIntertwining_centralMap (hS := hS) P.isLogRadius
      (isGField_config_torusUnitData _ P.isLogRadius hU₁) hR₀.avgLoopsLtIn
      (P.chainScales n m).odd_L ((P.chainScales n m).three_le_cellNum_succ (Nat.succ_le_succ hj))
      fun y _ ↦ isInvariant_torusUnitData _ P.isLogRadius hU₁ hR₀.avgLoopsLtIn
        hR₀.hasMeanTransports (by rw [h1]; funext μ x; simp [AverageHolo.act])
  have hunit :
      IsUnit ((P.levelUnitData n m j hj (U p₀)).centralMap G.lieInput_of_compactSpace) := by
    have h := hR₀.isRealUnitAverage.centralFactor_pos G.lieInput_of_compactSpace
    rw [UnitFormData.centralFactor_eq_inv_abs_det_centralMap] at h
    exact (LinearMap.isUnit_iff_isUnit_det _).2 (abs_pos.1 (inv_pos.1 h)).isUnit
  have hne := ((LinearMap.isUnit_iff_isUnit_det _).1 (hD.isUnit_blochBlockMap hunit O)).ne_zero
  exact ((analyticAt_log (abs_pos.2 hne)).comp_of_eq (hdet.abs hne) rfl).neg.add
    ((analyticAt_log hIpos).comp_of_eq hI rfl)

/-- **`log Z^{(j)}_𝒪(U(B))` is analytic at `B = 0`** (Supplement `S-prop:one-loop-window`, Step 1,
and `S-sec:symbols`, "Cosets": the restrictions of the normalisations to the cosets are
real-analytic near `U = 1`), in the regime, at every level `j + 1 ≤ n + 1` of every torus of the
chain which admits the step `n + 1`: for every continuous linear map `ℓ` into the fields of the
last level, every finite group `H` acting by the translations `φ` of `T^{(j+1)}`, every character
`ψ₀` of `H` and every block `O` of a pair `{𝒪, -𝒪}`, `x ↦ log Z^{(j)}_O(U(ℓ x))` is analytic at
`0`.

The configuration `U(B)` in the Landau gauge (`chainLandauConfig`) is `1` at `0`, analytic, and
with values in `G` near `0` (`eventually_analyticAt_chainLandauConfig`,
`eventually_isGField_levelLandauConfig`), so this is `analyticAt_levelBlochLogNormalisation`. -/
theorem eventually_analyticAt_levelBlochLogNormalisation_chainLandauConfig
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
      ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
        (ℓ : F →L[ℝ] (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
          LieSpace G.lieInput_of_compactSpace)) (j : ℕ) (hj : j ≤ n)
        {H : Type*} [AddCommGroup H] [Fintype H]
        (φ : H →+ Site ((P.chainScales n m).cellNum (j + 1))) (ψ₀ : AddChar H ℂ),
        ∀ O ∈ univ.image ψ₀.blochPair, AnalyticAt ℝ (fun x ↦
          P.levelBlochLogNormalisation n m j hj φ ψ₀ (P.chainLandauConfig n m (ℓ x)) O) 0 := by
  filter_upwards [analyticAt_levelBlochLogNormalisation, eventually_isGField_levelLandauConfig,
    eventually_analyticAt_chainLandauConfig] with P hL hG hA n m hm F _ _ ℓ j hj H _ _ φ ψ₀ O hO
  refine hL n m hm j hj (fun x ↦ P.chainLandauConfig n m (ℓ x)) 0 ?_ ?_
    (fun σ w ↦ ((hA n m).2 σ w).comp_of_eq (ℓ.analyticAt 0) (map_zero ℓ)) φ ψ₀ O hO
  · exact (ℓ.continuous.tendsto' 0 0 (map_zero ℓ)).eventually (hG n m hm n le_rfl) |>.mono
      fun x hx σ w ↦ hx σ w
  · simp only [map_zero]
    exact (hA n m).1

end ZeroCouplingSetting

end CoreLean.WilsonLoop
