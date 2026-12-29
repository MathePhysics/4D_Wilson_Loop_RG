module

public import CoreLean.WilsonLoop.Core.LevelBlochNormalisationAnalytic
public import CoreLean.WilsonLoop.Core.PolarisationSum
public import CoreLean.WilsonLoop.Core.UnitAverageNearOne
public import CoreLean.WilsonLoop.Core.UnitCentralMapAnalytic
public import CoreLean.WilsonLoop.Core.UnitProjOne
public import CoreLean.WilsonLoop.Core.LevelBlochAnalytic
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.RealCauchyEstimates

/-!
# The operators of the levels as families in the field of the top level

The restriction `log Z^{(j)}_𝒪` of the normalisation of the step `j + 1` to a Bloch block
(`ZeroCouplingSetting.levelBlochLogNormalisation`) is formed from two operators of the data of the
step at the configuration `U(B)` in the Landau gauge (`chainLandauConfig`): the map
`ν ↦ (L q_c ν(c))_c` of the central bonds (`UnitFormData.centralMap`) and the form
`Γ = C^* Δ^{(j)} C` (`UnitFormData.starGamma`),

`log Z^{(j)}_𝒪(U(B)) = -log |det (L q)_𝒪| + log ∫_{X_𝒪} e^{-⟨B̃, Γ_𝒪 B̃⟩/2} dB̃`.

As functions of the field `B` of the top lattice `T^{(n+1)}` they are families of operators on the
`ℓ²` spaces of the bonds `𝖼(𝕋)` and `𝖻^*(𝕋)` of the level
(`ZeroCouplingSetting.levelCentralOperator`, `ZeroCouplingSetting.levelGammaOperator`).  Supplement
`S-prop:one-loop-window`, Step 2, bounds the polarisation of the block of the cosets `ℤp` by the
dimension of the block times the norms of the inverses of the blocks at `B = 0` and of the first
two derivatives of these families at `0`
(`Representation.norm_fderiv_fderiv_log_det_blochBlockMapL_le`).  This file supplies these
inputs:

* the families are analytic at `0` (`eventually_analyticAt_levelCentralOperator`, and
  `analyticAt_levelGammaOperator` in `Core.LevelStarGammaAnalytic`, which holds on every torus
  of every setting);
* at `B = 0` the map of the central bonds is `L⁻³` (`eventually_levelCentralOperator_zero`, from
  `q_c = L⁻⁴` at the trivial field, `unitQcLie_one`) and the form is coercive with a constant
  uniform in the torus (`exists_mul_sq_le_inner_levelGammaOperator_zero`, Core
  `thm:unit-lattice`(i), the inequality of `S-lem:coercive-step`); near `0` the form is positive
  (`eventually_isPositive_levelGammaOperator`);
* the statement of the bounds of the first two derivatives of the families at `0`
  (`LevelOperatorBounds`); that they hold uniformly in the torus is
  `exists_levelOperatorBounds`, in `Core.LevelOperatorBounds`.

The dimensions of the blocks of the cosets `ℤp` are counted in `Core.LevelBlockFinrank`
(`ZeroCouplingSetting.exists_finrank_levelBlock_le`).

## Main definitions

* `ZeroCouplingSetting.levelCentralOperator`, `ZeroCouplingSetting.levelGammaOperator`: the map of
  the central bonds and the form `Γ` of the level `j + 1` at `U(B)`, as functions of `B`.
* `ZeroCouplingSetting.levelCoarseRep`, `ZeroCouplingSetting.levelStarRep`: the translations of
  the lattice of the level on the `ℓ²` functions on its bonds `𝖼(𝕋)` and `𝖻^*(𝕋)`.
* `ZeroCouplingSetting.LevelOperatorBounds`: the bounds of the first two derivatives at `0` of
  the two families.

## Main statements

* `unitQcLie_one`: `L q_c = L⁻³` at the trivial field.
* `ZeroCouplingSetting.isRealUnitAverage_levelUnitData_one`: at `U = 1` the average of the data of
  a level is real and invertible.
* `ZeroCouplingSetting.levelBlochLogNormalisation_chainLandauConfig`: `log Z^{(j)}_𝒪(U(B))` in
  terms of the two families.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-prop:one-loop-window` (Step 2), `S-lem:top-taylor`,
  `S-lem:coercive-step`.
* [WL] `lem:zero-coupling-family`, `eq:gaussian-normalisation`.
* Core `def:unit-form`, `thm:unit-lattice`, `lem:unit-average-bond`.
-/

@[expose] public section

open Filter Finset Module Representation
open scoped Topology RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

/-! ### The map of the central bonds at the trivial field -/

section Trivial

variable {G : GaugeGroup N} (hG : G.LieInput) {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)]

/-- **`L q_c = L⁻³` at the trivial field** (Core, the remark before `lem:unit-average-bond`;
`smul_unitQc_one`): for an odd `L`, a block lattice with at least two points per side and `r > 0`,
the real map `L q_c` of `𝔤` at `V = 1` is `L⁻³` times the identity. -/
theorem unitQcLie_one (hr : 0 < r) (hL : Odd L) (hm : 2 ≤ m) (c : Fin 4 × Site m) :
    unitQcLie hG r L (1 : Config N (L * m)) c = ((L : ℝ) ^ 3)⁻¹ • 1 := by
  have h : (((L : ℂ) • unitQc r L (1 : Config N (L * m)) c).toLinearMap.restrictScalars ℝ) =
      ((L : ℝ) ^ 3)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ) := by
    ext1 Z
    rw [smul_unitQc_one hr hL hm c]
    simp only [LinearMap.restrictScalars_apply, ContinuousLinearMap.coe_coe, smul_apply,
      one_apply_eq_self, LinearMap.smul_apply]
    rw [← Complex.coe_smul]
    norm_num
  rw [unitQcLie, h, LieSpace.compress_smul, LieSpace.compress_one]

end Trivial

/-- **At a trivial average, the map of the central bonds is `L⁻³`** (`unitQcLie_one`). -/
theorem UnitFormData.centralMap_eq_smul_one {G : GaugeGroup N} (hG : G.LieInput) {L m : ℕ}
    [NeZero (L * m)] {d : UnitFormData N L m} (hd : d.config = 1) (hr : 0 < d.r) (hL : Odd L)
    (hm : 2 ≤ m) : d.centralMap hG = ((L : ℝ) ^ 3)⁻¹ • 1 := by
  refine LinearMap.ext fun f ↦ WithLp.ofLp_injective 2 (funext fun c ↦ ?_)
  rw [UnitFormData.centralMap_apply, hd, unitQcLie_one hG hr hL hm]
  rfl

/-- **The data of a step at the trivial configuration have the trivial average**
(`unitConfig_one`). -/
theorem DomainSeq.config_stepData_one {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
    (D : DomainSeq S e he R) (r : ℝ) (n : ℕ) (hn : n + 1 ≤ S.k) (J : Form1 N S.size) :
    (D.stepData r n hn 1 J).config = 1 := by
  rw [DomainSeq.config_stepData, Config.cast_one]
  exact unitConfig_one (by change n ≤ S.k; omega)

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-! ### The families of the operators of the levels -/

/-- **The map of the central bonds of the level `j + 1` at `U(B)`**, `ν ↦ (L q_c ν(c))_c` on the
`ℓ²` functions on the bonds `𝖼(𝕋)` of `T^{(j+1)}` (`UnitFormData.centralMap`), at the data of
the step at the configuration `U(B)` in the Landau gauge (`chainLandauConfig`), as a function of
the field `B` of the top lattice `T^{(n+1)}`. -/
def levelCentralOperator (n m : ℕ) (j : Fin (n + 1))
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    (PiLp 2 fun _ : (P.levelSets n m j j.is_le).coarse ↦ LieSpace G.lieInput_of_compactSpace) →L[ℝ]
      PiLp 2 fun _ : (P.levelSets n m j j.is_le).coarse ↦ LieSpace G.lieInput_of_compactSpace :=
  LinearMap.toContinuousLinearMap
    ((P.levelUnitData n m j j.is_le (P.chainLandauConfig n m B)).centralMap
      G.lieInput_of_compactSpace)

/-- **The form `Γ = C^* Δ^{(j)} C` of the level `j + 1` at `U(B)`**, on the `ℓ²` functions on the
star bonds `𝖻^*(𝕋)` (`UnitFormData.starGamma`), at the data of the step at the configuration
`U(B)` in the Landau gauge (`chainLandauConfig`), as a function of the field `B` of the top lattice
`T^{(n+1)}`. -/
def levelGammaOperator (n m : ℕ) (j : Fin (n + 1))
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    (PiLp 2 fun _ : (P.levelSets n m j j.is_le).starBonds ↦ LieSpace G.lieInput_of_compactSpace)
      →L[ℝ]
      PiLp 2 fun _ : (P.levelSets n m j j.is_le).starBonds ↦ LieSpace G.lieInput_of_compactSpace :=
  LinearMap.toContinuousLinearMap
    ((P.levelUnitData n m j j.is_le (P.chainLandauConfig n m B)).starGamma
      G.lieInput_of_compactSpace)

/-- **At the trivial configuration the average of the data of every level is trivial**
(`DomainSeq.config_stepData_one`). -/
theorem config_levelUnitData_one (n m j : ℕ) (hj : j ≤ n) :
    (P.levelUnitData n m j hj 1).config = 1 :=
  DomainSeq.config_stepData_one _ _ _ _ _

/-- **At `U = 1` the average of the data of a level is real and invertible** on its coarse bonds
(`isRealUnitAverage_one`): the average is `1` (`config_levelUnitData_one`). -/
theorem isRealUnitAverage_levelUnitData_one (n m j : ℕ) (hj : j ≤ n) :
    IsRealUnitAverage G P.r (P.chainScales n m).L (P.levelUnitData n m j hj 1).config
      (P.levelSets n m j hj).coarse := by
  rw [P.config_levelUnitData_one n m j hj]
  exact isRealUnitAverage_one G.lieInput_of_compactSpace P.isLogRadius (P.chainScales n m).odd_L
    ((P.chainScales n m).two_le_cellNum _) _

/-- The sets of the coordinates of a level are invariant under the translations of its lattice. -/
theorem isTranslationInvariant_levelSets (n m j : ℕ) (hj : j ≤ n) :
    (P.levelSets n m j hj).IsTranslationInvariant :=
  isTranslationInvariant_sets_torusUnitData (n := j) (hn := Nat.succ_le_succ hj)
    G.lieInput_of_compactSpace (S := P.chainScales n m) (e := P.e) (he := Scales.le_mT_torusChain)
    (R := P.R) (r := P.r) 1

/-- **The translations of the lattice of the level `j + 1` on the `ℓ²` functions on its bonds
`𝖼(𝕋)`**, indexed by `H` through `φ` (`CoordinateSets.coarseRep`). -/
abbrev levelCoarseRep (n m j : ℕ) (hj : j ≤ n) {H : Type*} [AddCommGroup H]
    (φ : H →+ Site ((P.chainScales n m).cellNum (j + 1))) :
    Representation ℝ (Multiplicative H)
      (PiLp 2 fun _ : (P.levelSets n m j hj).coarse ↦ LieSpace G.lieInput_of_compactSpace) :=
  (P.levelSets n m j hj).coarseRep (P.isTranslationInvariant_levelSets n m j hj) φ _

/-- **The translations of the lattice of the level `j + 1` on the `ℓ²` functions on its star bonds
`𝖻^*(𝕋)`**, indexed by `H` through `φ` (`CoordinateSets.starRep`). -/
abbrev levelStarRep (n m j : ℕ) (hj : j ≤ n) {H : Type*} [AddCommGroup H]
    (φ : H →+ Site ((P.chainScales n m).cellNum (j + 1))) :
    Representation ℝ (Multiplicative H)
      (PiLp 2 fun _ : (P.levelSets n m j hj).starBonds ↦ LieSpace G.lieInput_of_compactSpace) :=
  (P.levelSets n m j hj).starRep (P.isTranslationInvariant_levelSets n m j hj) φ _

/-- **`log Z^{(j)}_𝒪(U(B))` in terms of the operators of the level**: `-log det` of the block of
the map of the central bonds plus the logarithm of the Gaussian integral of the block of `Γ`. -/
theorem levelBlochLogNormalisation_chainLandauConfig (n m : ℕ) (j : Fin (n + 1)) {H : Type*}
    [AddCommGroup H] [Fintype H] (φ : H →+ Site ((P.chainScales n m).cellNum (j + 1)))
    (ψ₀ : AddChar H ℂ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    P.levelBlochLogNormalisation n m j j.is_le φ ψ₀ (P.chainLandauConfig n m B) O =
      -Real.log (LinearMap.det (blochBlockMap (P.levelCoarseRep n m j j.is_le φ)
        (P.levelCoarseRep n m j j.is_le φ) ψ₀ (P.levelCentralOperator n m j B : _ →ₗ[ℝ] _) O)) +
      Real.log ((P.levelStarRep n m j j.is_le φ).blochGaussianIntegral ψ₀
        (P.levelGammaOperator n m j B : _ →ₗ[ℝ] _) O) := by
  rw [← Real.log_abs (LinearMap.det _)]
  rfl

/-! ### Analyticity -/

/-- **The map of the central bonds of the level is analytic in `B` at `0`** (Core,
`lem:unit-average-bond`(i): the maps `L q_c` are analytic in the configuration near `1`,
`analyticAt_unitQcLie_levelUnitData`, and `U(B)` is analytic, `1` at `0`,
`analyticAt_chainLandauConfig`; `analyticAt_unitCentralMap_of_forall`). -/
theorem eventually_analyticAt_levelCentralOperator :
    ∀ᶠ P in regime G L, ∀ n m : ℕ,
      ∀ j : Fin (n + 1), AnalyticAt ℝ (P.levelCentralOperator n m j) 0 := by
  filter_upwards [analyticAt_unitQcLie_levelUnitData] with P hq n m j
  exact analyticAt_unitCentralMap_of_forall
    (hq n m j j.is_le (P.chainLandauConfig n m) 0 (P.eventually_isGField_chainLandauConfig n m)
      (P.chainLandauConfig_zero n m) (P.analyticAt_chainLandauConfig n m))

/-! ### The operators at `B = 0` -/

/-- **At `B = 0` the map of the central bonds of every level is `L⁻³`**
(`UnitFormData.centralMap_eq_smul_one`): `U(0) = 1`, whose average is trivial. -/
theorem eventually_levelCentralOperator_zero [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m : ℕ,
      ∀ j : Fin (n + 1), P.levelCentralOperator n m j 0 = ((L : ℝ) ^ 3)⁻¹ • 1 := by
  refine .of_forall fun P n m j ↦ ?_
  -- the configuration `U(0) = 1` is generalised, its type depending on it
  have key : ∀ U, U = 1 → LinearMap.toContinuousLinearMap
      ((P.levelUnitData n m j j.is_le U).centralMap G.lieInput_of_compactSpace) =
        ((L : ℝ) ^ 3)⁻¹ • 1 := by
    rintro U rfl
    rw [UnitFormData.centralMap_eq_smul_one _ (P.config_levelUnitData_one n m j j.is_le)
      P.isLogRadius.pos (P.chainScales n m).odd_L
      (((P.chainScales n m).three_le_cellNum_succ (Nat.succ_le_succ j.is_le)).trans'
        (by norm_num)), show ((P.chainScales n m).L : ℝ) = L from congrArg _ (P.chainScales_L n m)]
    rfl
  exact key _ (P.chainLandauConfig_zero n m)

/-- **At `B = 0` the form `Γ` of every level is coercive with a constant uniform in the torus**
(Core, `thm:unit-lattice`(i) at `U = 1`, the inequality in the proof of Supplement
`S-lem:coercive-step`; `exists_eventually_mul_sum_norm_sq_le_unitRealForm`):
`γ₀ ‖v‖² ≤ ⟪v, Γ v⟫` with `γ₀ > 0` depending on `L` and `G` only. -/
theorem exists_mul_sq_le_inner_levelGammaOperator_zero [ConnectedSpace G.carrier] :
    ∃ γ₀ > (0 : ℝ), ∀ᶠ P in regime G L, ∀ n m : ℕ,
      ∀ (j : Fin (n + 1)) v,
        γ₀ * ‖v‖ ^ 2 ≤ ⟪v, P.levelGammaOperator n m j 0 v⟫ := by
  obtain ⟨γ₀, hγ₀, h⟩ := exists_eventually_mul_sum_norm_sq_le_unitRealForm (G := G) (L := L)
  refine ⟨γ₀, hγ₀, ?_⟩
  filter_upwards [h] with P hP n m j v
  have h0 := (hP n m j j.is_le).self_of_nhds
  rw [P.levelMinimiser_zero m j.is_le] at h0
  -- the configuration `U(0) = 1` is generalised, its type depending on it
  have key : ∀ U, U = 1 → γ₀ * ‖v‖ ^ 2 ≤
      ⟪v, (P.levelUnitData n m j j.is_le U).starGamma G.lieInput_of_compactSpace v⟫ := by
    rintro U rfl
    exact UnitFormData.mul_norm_sq_le_inner_starGamma (d := P.levelUnitData n m j j.is_le 1) h0 v
  exact key _ (P.chainLandauConfig_zero n m)

/-- **Near `B = 0` the form `Γ` of every level is positive**: the data are in the real regime
(`eventually_isRealRegime_levelUnitData_chainLandauConfig`), where the form is positive
definite. -/
theorem eventually_isPositive_levelGammaOperator [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m : ℕ,
      ∀ j : Fin (n + 1), ∀ᶠ B in 𝓝 0,
        (P.levelGammaOperator n m j B).toLinearMap.IsPositive := by
  filter_upwards [eventually_isRealRegime_levelUnitData_chainLandauConfig] with P hR n m j
  filter_upwards [hR n m j] with B hB
  exact UnitFormData.isPositive_starGammaOf hB.posDef

/-! ### The bounds of the derivatives of the families -/

/-- **The bounds of the operators of a level**: the first derivative and the polarisation (the
second derivative) at `B = 0` of the map of the central bonds and of the form `Γ` of the level
`j + 1` on the torus `𝕋_m`, as functions of the field `B` of `T^{(n+1)}` into the operators on
`ℓ²`, have norm at most `C`.  These are the inputs, with the inverses at `0` and the dimensions of
the blocks, of the bound of the polarisation of `log Z^{(j)}_𝒪`
(`norm_polarisation_levelBlochLogNormalisation_le`). -/
structure LevelOperatorBounds (P : ZeroCouplingSetting G L) (n m : ℕ) (j : Fin (n + 1)) (C : ℝ) :
    Prop where
  /-- The first derivative of the map of the central bonds. -/
  norm_fderiv_central_le : ‖fderiv ℝ (P.levelCentralOperator n m j) 0‖ ≤ C
  /-- The polarisation of the map of the central bonds. -/
  norm_polarisation_central_le : ‖polarisation (P.levelCentralOperator n m j)‖ ≤ C
  /-- The first derivative of the form `Γ`. -/
  norm_fderiv_gamma_le : ‖fderiv ℝ (P.levelGammaOperator n m j) 0‖ ≤ C
  /-- The polarisation of the form `Γ`. -/
  norm_polarisation_gamma_le : ‖polarisation (P.levelGammaOperator n m j)‖ ≤ C

namespace LevelOperatorBounds

variable {P : ZeroCouplingSetting G L} {n m : ℕ} {j : Fin (n + 1)} {C C' : ℝ}

/-- The constant of the bounds is nonnegative. -/
theorem nonneg (h : P.LevelOperatorBounds n m j C) : 0 ≤ C :=
  (norm_nonneg _).trans h.norm_fderiv_central_le

/-- The bounds hold with any larger constant. -/
theorem mono (h : P.LevelOperatorBounds n m j C) (hC : C ≤ C') :
    P.LevelOperatorBounds n m j C' :=
  ⟨h.1.trans hC, h.2.trans hC, h.3.trans hC, h.4.trans hC⟩

end LevelOperatorBounds

end ZeroCouplingSetting

end CoreLean.WilsonLoop
