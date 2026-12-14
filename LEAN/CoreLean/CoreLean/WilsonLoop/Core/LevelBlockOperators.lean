import CoreLean.WilsonLoop.Core.LevelBlochNormalisationAnalytic
import CoreLean.WilsonLoop.Core.PolarisationSum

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

* the families are analytic at `0` (`eventually_analyticAt_levelCentralOperator`,
  `eventually_analyticAt_levelGammaOperator`; the second from the analyticity of the form, through
  `analyticAt_iff_inner_of_isSymmetric`);
* at `B = 0` the map of the central bonds is `L⁻³` (`eventually_levelCentralOperator_zero`, from
  `q_c = L⁻⁴` at the trivial field, `unitQcLie_one`) and the form is coercive with a constant
  uniform in the torus (`exists_mul_sq_le_inner_levelGammaOperator_zero`, Core
  `thm:unit-lattice`(i), the inequality of `S-lem:coercive-step`); near `0` the form is positive
  (`eventually_isPositive_levelGammaOperator`);
* **the bounds of the first two derivatives of the families at `0`, uniform in the torus**
  (`LevelOperatorBounds`, `exists_levelOperatorBounds`, by the method of Supplement
  `S-lem:top-taylor`(ii); the source does not state it), **sorried**;
* **the dimensions of the blocks of the cosets `ℤp`**, a constant times the number of the fibres
  (`exists_finrank_levelBlock_le`), **sorried**.

## Main definitions

* `ZeroCouplingSetting.levelCentralOperator`, `ZeroCouplingSetting.levelGammaOperator`: the map of
  the central bonds and the form `Γ` of the level `j + 1` at `U(B)`, as functions of `B`.
* `ZeroCouplingSetting.levelCoarseRep`, `ZeroCouplingSetting.levelStarRep`: the translations of
  the lattice of the level on the `ℓ²` functions on its bonds `𝖼(𝕋)` and `𝖻^*(𝕋)`.
* `ZeroCouplingSetting.LevelOperatorBounds`: the bounds of the first two derivatives at `0` of
  the two families.

## Main statements

* `unitQcLie_one`: `L q_c = L⁻³` at the trivial field.
* `ZeroCouplingSetting.levelBlochLogNormalisation_chainLandauConfig`: `log Z^{(j)}_𝒪(U(B))` in
  terms of the two families.
* `ZeroCouplingSetting.exists_levelOperatorBounds`: the bounds of the operators of the levels,
  uniform in the torus, by the method of Supplement `S-lem:top-taylor`(ii), **sorried**.
* `ZeroCouplingSetting.exists_finrank_levelBlock_le`: the dimensions of the blocks of `ℤp`,
  **sorried**.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-prop:one-loop-window` (Step 2), `S-lem:top-taylor`,
  `S-lem:coercive-step`.
* [WL] `lem:zero-coupling-family`, `eq:gaussian-normalisation`.
* Core `def:unit-form`, `thm:unit-lattice`, `lem:unit-average-bond`.
-/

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
`unitQc_one`): for an odd `L`, a block lattice with at least two points per side and `r > 0`,
the real map `L q_c` of `𝔤` at `V = 1` is `L⁻³` times the identity. -/
theorem unitQcLie_one (hr : 0 < r) (hL : Odd L) (hm : 2 ≤ m) (c : Fin 4 × Site m) :
    unitQcLie hG r L (1 : Config N (L * m)) c = ((L : ℝ) ^ 3)⁻¹ • 1 := by
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.pos.ne'
  have h : (((L : ℂ) • unitQc r L (1 : Config N (L * m)) c).toLinearMap.restrictScalars ℝ) =
      ((L : ℝ) ^ 3)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ) := by
    ext1 Z
    rw [unitQc_one hr hL hm c]
    simp only [LinearMap.restrictScalars_apply, ContinuousLinearMap.coe_coe, smul_apply,
      one_apply_eq_self, LinearMap.smul_apply, smul_smul]
    rw [← Complex.coe_smul]
    congr 1
    push_cast
    field_simp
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
`eventually_analyticAt_chainLandauConfig`). -/
theorem eventually_analyticAt_levelCentralOperator [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
      ∀ j : Fin (n + 1), AnalyticAt ℝ (P.levelCentralOperator n m j) 0 := by
  filter_upwards [analyticAt_unitQcLie_levelUnitData, eventually_isGField_levelLandauConfig,
    eventually_analyticAt_chainLandauConfig] with P hq hG hA n m hm j
  have hUG : ∀ᶠ B in 𝓝 0, ∀ σ w, P.chainLandauConfig n m B σ w ∈ G.carrier :=
    (hG n m hm n le_rfl).mono fun _ hB σ w ↦ hB σ w
  refine analyticAt_toContinuousLinearMap_iff.2 fun f ↦ ?_
  have h : AnalyticAt ℝ (fun B (c : (P.levelSets n m j j.is_le).coarse) ↦
      unitQcLie G.lieInput_of_compactSpace P.r (P.chainScales n m).L
        (P.levelUnitData n m j j.is_le (P.chainLandauConfig n m B)).config c (f.ofLp c)) 0 :=
    analyticAt_pi_iff.2 fun c ↦
      hq n m hm j j.is_le (P.chainLandauConfig n m) 0 hUG (hA n m).1 (hA n m).2 c c.2 (f.ofLp c)
  have e : ∀ B, P.levelCentralOperator n m j B f =
      WithLp.toLp 2 fun c : (P.levelSets n m j j.is_le).coarse ↦
        unitQcLie G.lieInput_of_compactSpace P.r (P.chainScales n m).L
          (P.levelUnitData n m j j.is_le (P.chainLandauConfig n m B)).config c (f.ofLp c) :=
    fun _ ↦ rfl
  exact (((PiLp.continuousLinearEquiv 2 ℝ fun _ : (P.levelSets n m j j.is_le).coarse ↦
    LieSpace G.lieInput_of_compactSpace).symm.analyticAt _).comp h).congr
      (Eventually.of_forall fun B ↦ (e B).symm)

/-- **The form `Γ` of the level is analytic in `B` at `0`** (Core `thm:unit-lattice`(iii): the
form is analytic in the configuration near `1`, `analyticAt_unitRealForm_levelUnitData`, and
`U(B)` is analytic, `1` at `0`): `Γ` is symmetric, and its quadratic form is the form of the
level (`UnitFormData.inner_toLp_starGamma_toLp`,
`analyticAt_iff_inner_of_isSymmetric`). -/
theorem eventually_analyticAt_levelGammaOperator [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
      ∀ j : Fin (n + 1), AnalyticAt ℝ (P.levelGammaOperator n m j) 0 := by
  filter_upwards [analyticAt_unitRealForm_levelUnitData, eventually_isGField_levelLandauConfig,
    eventually_analyticAt_chainLandauConfig] with P hΓ hG hA n m hm j
  have hUG : ∀ᶠ B in 𝓝 0, ∀ σ w, P.chainLandauConfig n m B σ w ∈ G.carrier :=
    (hG n m hm n le_rfl).mono fun _ hB σ w ↦ hB σ w
  -- the quadratic form of `Γ` is the form of the level
  have hform : ∀ B (v : PiLp 2 fun _ : (P.levelSets n m j j.is_le).starBonds ↦
      LieSpace G.lieInput_of_compactSpace),
      ⟪v, (P.levelUnitData n m j j.is_le (P.chainLandauConfig n m B)).starGamma
        G.lieInput_of_compactSpace v⟫ =
        unitRealForm G.lieInput_of_compactSpace
          (P.levelUnitData n m j j.is_le (P.chainLandauConfig n m B))
          (P.levelSets n m j j.is_le).starBonds v.ofLp := fun B v ↦
    UnitFormData.inner_toLp_starGamma_toLp
      (d := P.levelUnitData n m j j.is_le (P.chainLandauConfig n m B)) v.ofLp
  refine (analyticAt_iff_inner_of_isSymmetric ?_).2 fun v ↦ ?_
  · exact Eventually.of_forall fun _ ↦ UnitFormData.isSymmetric_starGamma
  · have h := hΓ n m hm j j.is_le (P.chainLandauConfig n m) 0 hUG (hA n m).1 (hA n m).2 v.ofLp
    have e : ∀ B, ⟪v, P.levelGammaOperator n m j B v⟫ =
        ⟪v, (P.levelUnitData n m j j.is_le (P.chainLandauConfig n m B)).starGamma
          G.lieInput_of_compactSpace v⟫ := fun _ ↦ rfl
    exact h.congr (Eventually.of_forall fun B ↦ ((e B).trans (hform B v)).symm)

/-! ### The operators at `B = 0` -/

/-- **At `B = 0` the map of the central bonds of every level is `L⁻³`**
(`UnitFormData.centralMap_eq_smul_one`): `U(0) = 1`, whose average is trivial. -/
theorem eventually_levelCentralOperator_zero [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
      ∀ j : Fin (n + 1), P.levelCentralOperator n m j 0 = ((L : ℝ) ^ 3)⁻¹ • 1 := by
  filter_upwards [eventually_analyticAt_chainLandauConfig] with P hA n m hm j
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
  exact key _ (hA n m).1

/-- **At `B = 0` the form `Γ` of every level is coercive with a constant uniform in the torus**
(Core, `thm:unit-lattice`(i) at `U = 1`, the inequality in the proof of Supplement
`S-lem:coercive-step`; `exists_eventually_mul_sum_norm_sq_le_unitRealForm`):
`γ₀ ‖v‖² ≤ ⟪v, Γ v⟫` with `γ₀ > 0` depending on `L` and `G` only. -/
theorem exists_mul_sq_le_inner_levelGammaOperator_zero [ConnectedSpace G.carrier] :
    ∃ γ₀ > (0 : ℝ), ∀ᶠ P in regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ (j : Fin (n + 1)) v,
        γ₀ * ‖v‖ ^ 2 ≤ ⟪v, P.levelGammaOperator n m j 0 v⟫ := by
  obtain ⟨γ₀, hγ₀, h⟩ := exists_eventually_mul_sum_norm_sq_le_unitRealForm (G := G) (L := L)
  refine ⟨γ₀, hγ₀, ?_⟩
  filter_upwards [h, eventually_analyticAt_chainLandauConfig] with P hP hA n m hm j v
  have h0 := (hP n m hm j j.is_le).self_of_nhds
  rw [P.levelMinimiser_zero hm j.is_le] at h0
  -- the configuration `U(0) = 1` is generalised, its type depending on it
  have key : ∀ U, U = 1 → γ₀ * ‖v‖ ^ 2 ≤
      ⟪v, (P.levelUnitData n m j j.is_le U).starGamma G.lieInput_of_compactSpace v⟫ := by
    rintro U rfl
    exact UnitFormData.mul_norm_sq_le_inner_starGamma (d := P.levelUnitData n m j j.is_le 1) h0 v
  exact key _ (hA n m).1

/-- **Near `B = 0` the form `Γ` of every level is positive**: the data are in the real regime
(`eventually_isRealRegime_levelUnitData_chainLandauConfig`), where the form is positive
definite. -/
theorem eventually_isPositive_levelGammaOperator [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
      ∀ j : Fin (n + 1), ∀ᶠ B in 𝓝 0,
        (P.levelGammaOperator n m j B).toLinearMap.IsPositive := by
  filter_upwards [eventually_isRealRegime_levelUnitData_chainLandauConfig] with P hR n m hm j
  filter_upwards [hR n m hm j] with B hB
  exact UnitFormData.isPositive_starGammaOf hB.posDef

/-! ### The estimates of the families, uniform in the torus -/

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

/-- **The first two derivatives of the operators of the levels at `B = 0` are bounded uniformly in
the torus**: in the regime, for every step `n + 1` there is a constant `C` such that on every torus
`𝕋_m` of the chain which admits the step, at every level `j + 1 ≤ n + 1`, the first derivative and
the polarisation (the second derivative) at `0` of the map of the central bonds and of the form
`Γ`, as functions of the field `B` of `T^{(n+1)}` with the supremum norm into the operators on
`ℓ²`, have norm at most `C` (`LevelOperatorBounds`).

**The source does not state this.**  It reconstructs what Supplement `S-prop:one-loop-window`,
Step 2, asserts in the words "the block of the cosets `ℤp₀` is regular", by the method of the
proof of `S-lem:top-taylor`(ii): the operators of the levels are holomorphic in the field on a
ball `‖B‖_∞ < ρ₀` of the supremum norm (Core `thm:background-field`(ii) for `U(B)`), with kernels
which decay exponentially at the unit scale with constants uniform in the field and the torus
(Core `thm:unit-lattice`, `lem:unit-average-bond`), so that their norms on `ℓ²` are bounded
uniformly by the test of Schur, and Cauchy's estimate on the discs `t ↦ tB`, `‖B‖_∞ ≤ 1`, bounds
the derivatives at `0`.  `S-lem:top-taylor` itself states the coefficients along a plane wave and
for the top level only; its proof uses only the bound of the supremum norm of the field.  The
constant may depend on `n`. -/
theorem exists_levelOperatorBounds [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ, ∃ C : ℝ, ∀ m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ j : Fin (n + 1),
        P.LevelOperatorBounds n m j C := by
  sorry

/-- **The blocks of the cosets `ℤp` have dimension at most a constant times the number of the
fibres** (Supplement `S-prop:one-loop-window`, Step 2: "its fibres are the points of `ℤp₀` modulo
`2π`, whose number does not depend on `m`"): for every step `n + 1` there is a constant `C` such
that on every torus `𝕋_m` of the chain which admits the step, at every level `j + 1 ≤ n + 1`, for
the translations of `T^{(n+1)}` acting on the level (`levelTranslationHom`) and every label `q`,
the real Bloch blocks of the coset `ℤψ_q` of the bonds `𝖼(𝕋)` and of the star bonds `𝖻^*(𝕋)` have
dimension at most `C` times the number of the characters of `ℤψ_q`.

The translations act freely on the bonds of the level, so that the isotypic component of each
character has the dimension `|𝖼(𝕋)| dim 𝔤 / |T^{(n+1)}|` (and the same with `𝖻^*(𝕋)`), a number
which depends on `n`, `j`, `L` and `G` only. -/
theorem exists_finrank_levelBlock_le (n : ℕ) :
    ∃ C : ℝ, ∀ m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
      ∀ (j : Fin (n + 1)) (q : Site ((P.chainScales n m).cellNum (n + 1))),
        (finrank ℝ ((P.levelCoarseRep n m j j.is_le (P.levelTranslationHom n m j)).blochBlock
            (planeWave q) ((planeWave q).blochPair 0)) : ℝ) ≤
          C * Nat.card (AddSubgroup.zmultiples (planeWave q)) ∧
        (finrank ℝ ((P.levelStarRep n m j j.is_le (P.levelTranslationHom n m j)).blochBlock
            (planeWave q) ((planeWave q).blochPair 0)) : ℝ) ≤
          C * Nat.card (AddSubgroup.zmultiples (planeWave q)) := by
  sorry

end ZeroCouplingSetting

end CoreLean.WilsonLoop
