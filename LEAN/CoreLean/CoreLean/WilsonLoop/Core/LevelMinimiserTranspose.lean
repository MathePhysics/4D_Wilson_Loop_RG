module

public import CoreLean.WilsonLoop.Core.LevelAverageTranspose
public import CoreLean.WilsonLoop.Core.LevelLandauBackground
public import CoreLean.WilsonLoop.Core.LevelLandauFactors
public import CoreLean.WilsonLoop.Core.LevelMinimiserOne
public import CoreLean.WilsonLoop.Core.LevelStepLie
public import CoreLean.WilsonLoop.Core.LevelDelta2Bounds
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.PiLpColumnCard

/-!
# The transpose of the minimiser of a level along the background, applied to the current

The first term of the operator of a step in a free current `c` pairs the second-order part of the
averages with `a₀⁴ a_j⁻¹ H(U)ᵀ c`, `H` a right inverse of the average `Q(U)` (Supplement
`S-prop:current-terms`(d), `S-eq:current-leg`).  At `U = 1` this is a multiple of the current of the
level.  Along the background `U(x)` the first derivative of `H` does not occur: `Q(U) H(U) = 1`
gives

`H(x)ᵀ c(y) = L^{4j} c_j(y) - H(x)ᵀ (L^{4j} Q(x)ᵀ c_j(y) - c(y))`,

where the bracket vanishes at `x = 0`, so that its mixed derivative only meets the value `H(0)`.
The bracket is bounded by the sum of the changes of the steps
(`hasBoundedMixedPart_adjoint_seqCompFrom`), and `H(0)ᵀ` by the norm of the symbol of `H(0)` at the
momentum `0`.  So the field has a mixed jet bounded in the norm of the supremum, uniformly in the
levels, for every family of right inverses of the averages which begins at `H(1)`.

## Main statements

* `ZeroCouplingSetting.hasFibreSymbol_levelMinimiserOne`: the symbol of `H` at `U = 1`.
* `ZeroCouplingSetting.exists_eventually_norm_cellL_levelMinimiserSymbol_le`: its bound.
* `ZeroCouplingSetting.exists_eventually_hasBoundedMixedPart_currentLeg`,
  `ZeroCouplingSetting.exists_eventually_isBoundedFieldJet_currentLeg`: the field
  `a₀⁴ a_j⁻¹ H(x)ᵀ c(y)`.

## References

* Core `def:landau-operators`(ii).  Supplement `S-prop:current-terms`(d), `S-eq:current-leg`.
-/

@[expose] public section

open Filter Representation AddAction
open scoped RealInnerProductSpace Ring

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction LevelAction LinearMap.ModuleTopology Topology

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n m j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤
local notation "cellForm " D:max => RealForm.piLp (fun _ : D ↦ LieSpace.realForm h𝔤) 2

/-- **The symbol of `H` at `U = 1`** (Core `def:landau-operators`(ii)) is `L^{2j}` times that of
the minimiser in the units of the levels (`levelMinimiserSymbol`). -/
theorem hasFibreSymbol_levelMinimiserOne (hj : j ≤ n) :
    HasFibreSymbol atTop (fun m ↦ P.levelBondChart n m j hj)
      (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ (cellForm (Fin 4 × Site (P.levelFineSize n m j))).extendHom
        (cellForm (Fin 4 × Site (P.levelSize n m 0))) (P.levelMinimiserOne n m j hj))
      fun p ↦ (((L : ℝ) ^ (2 * j) : ℝ) : ℂ) • P.levelMinimiserSymbol n j p := by
  have ht := hj.trans n.le_succ
  have hL := (P.L_pow_pos (2 * j)).ne'
  have hq := P.hasFibreSymbol_smul_levelLayerAverageAt_one hj
    (P.hasFibreSymbol_seqComp_chainLevelStep_one n j ht)
  have hR (m : ℕ) := isComplexification_bondTranslationRep
    ((P.towerTranslationHom n m 0).comp (AddMonoidHom.id _)) h𝔤
  have h := HasFibreSymbol.smul ((P.hasFibreSymbol_levelDeltaAOne ht).realFormConstrainedMinimiser
    (LieSpace.realForm h𝔤) (LieSpace.realForm h𝔤) hq
    (.of_forall fun _ ↦ P.isIntertwiningMap_translation_extend_levelDeltaAOne ht)
    (.of_forall fun m ↦ (hR m).isIntertwiningMap_extendHom
      (isComplexification_bondTranslationRep (P.levelFineSiteHom n m j) h𝔤)
        ((P.isIntertwiningMap_levelLayerAverageAt_one hj).smul _))
    (.of_forall fun m ↦ by
      rw [← RealForm.extendAlgHom_apply]
      exact (P.isUnit_levelDeltaAOne ht).map _)
    (.of_forall fun m ↦ by
      rw [← RealForm.extend_averageCovariance, ← RealForm.extendAlgHom_apply]
      exact ((P.isPositive_levelDeltaAOne (m := m) ht).isUnit_averageCovariance
        (P.isUnit_levelDeltaAOne ht) ((MulAction.surjective₀ hL).comp
          (P.surjective_levelLayerAverageAt_one hj))).map _)) (((L : ℝ) ^ (2 * j) : ℝ) : ℂ)
  convert h using 2 with m
  swap
  · rfl
  rw [← RealForm.extendHom_constrainedMinimiser, ← RealForm.extendHom_real_smul,
    LinearMap.constrainedMinimiser_smul_right hL, smul_smul, mul_inv_cancel₀ hL, one_smul,
    levelMinimiserOne]

variable (G L) in
/-- **The symbols of the minimisers at `U = 1` are bounded** (Supplement `S-prop:current-terms`(d)),
at every momentum and for all the levels, with a constant from `L` and `G`. -/
theorem exists_eventually_norm_cellL_levelMinimiserSymbol_le [ConnectedSpace G.carrier] :
    ∃ M : ℝ, ∀ᶠ P in regime G L, ∀ n j : ℕ, j ≤ n → ∀ p : EuclideanSpace ℝ (Fin 4),
      ‖(𝔤ᵣ).cellL 𝔤ᵣ (P.levelMinimiserSymbol n j p)‖ ≤ M := by
  obtain ⟨c, -, h⟩ := exists_eventually_isUniformLandau (G := G) (L := L)
  refine ⟨c⁻¹ * c⁻¹, h.mono fun P h n j hj p ↦ ?_⟩
  have h1 := (h n j (hj.trans n.le_succ) p).norm_minimiserL_le
  rw [P.minimiserL_unit n j p, norm_phaseTwist] at h1
  exact h1

/-- **The columns of `H` at `U = 1` and the momentum `0`** (Supplement `S-prop:current-terms`(d)):
the norm on the `ℓ¹` functions of the cell. -/
theorem norm_columnL_smul_levelMinimiserSymbol_zero_le {M : ℝ}
    (h : ‖(𝔤ᵣ).cellL 𝔤ᵣ (P.levelMinimiserSymbol n j 0)‖ ≤ M) :
    ‖PiLp.columnL ((𝔤ᵣ).cellL 𝔤ᵣ
      ((((L : ℝ) ^ (2 * j) : ℝ) : ℂ) • P.levelMinimiserSymbol n j 0))‖ ≤
        2 * (L : ℝ) ^ (2 * (n + 1)) * ((L : ℝ) ^ (2 * j) * M) := by
  have hL := P.L_pow_pos (2 * j)
  refine (PiLp.norm_columnL_le_sqrt_card_mul _).trans ?_
  have hc : √(Fintype.card (Fin 4 × (Fin 4 → Fin (L ^ (n + 1)))) : ℝ) =
      2 * (L : ℝ) ^ (2 * (n + 1)) := by
    rw [show (Fintype.card (Fin 4 × (Fin 4 → Fin (L ^ (n + 1)))) : ℝ) =
      (2 * (L : ℝ) ^ (2 * (n + 1))) ^ 2 by simp; ring]
    exact Real.sqrt_sq (by positivity)
  rw [hc, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hL.le]
  gcongr

/-- The factor of the current of the level `j` in `a₀⁴ a_j⁻¹ H(1)ᵀ c`. -/
def currentLegCoeff (L n j : ℕ) : ℝ :=
  (L : ℝ) ^ (3 * j) * ((L : ℝ) ^ (3 * (n + 1)))⁻¹

include P in
theorem abs_currentLegCoeff_le_one (hj : j ≤ n) : |currentLegCoeff L n j| ≤ 1 := by
  rw [currentLegCoeff, abs_of_nonneg (by positivity), ← div_eq_mul_inv,
    div_le_one (P.L_pow_pos _)]
  exact pow_le_pow_right₀ (by exact_mod_cast P.odd_L.pos) (by omega)

/-- The product of the lattice spacings in the current leg (Supplement `S-eq:current-leg`). -/
theorem spacing_zero_pow_mul_inv_spacing (n m j : ℕ) :
    (P.chainScales n m).spacing 0 ^ 4 * ((P.chainScales n m).spacing j)⁻¹ =
      ((L : ℝ) ^ (3 * (n + 1) + j))⁻¹ := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 P.odd_L.pos.ne'
  rw [show (P.chainScales n m).spacing j = (L : ℝ) ^ j * (P.chainScales n m).spacing 0 by
    rw [Scales.spacing_eq_pow_mul, chainScales_L], chainScales_spacing_zero]
  field_simp
  ring

/-- **The current leg `a₀⁴ a_j⁻¹ H(x)ᵀ c(y)` of a level** (Supplement `S-eq:current-leg`,
`S-prop:current-terms`(d)). -/
theorem hasBoundedMixedPart_currentLeg (hj : j ≤ n) {C M : ℝ}
    (hP : ∀ i (hi : i ≤ n + 1), IsBoundedFieldMap atTop (fun m ↦ P.towerBondChart n m i hi) 𝔤ᵣ 𝔤ᵣ
      (fun m ↦ (L : ℝ) ^ (n + 1 - i) • fderiv ℝ (P.chainLevelLogField n m i) 0) C)
    (hid : ∀ i ≤ n + 1, ∀ᶠ m in atTop, ∀ᶠ B in 𝓝 0,
      P.chainLevelConfig n m (P.chainLandauConfig n m B) i =
        (expField h𝔤 1 (P.chainLevelLogField n m i B)).toConfig)
    (hU : ∀ m, ∀ᶠ x in 𝓝 0, seqComp (P.chainLevelStep n m (P.chainLandauConfig n m x)) j =
      LieSpace.compressForm1L2 h𝔤 ((((2 * (P.chainScales n m).blockRadius + 1 : ℕ) : ℂ) ^ (2 * j) •
        MultiscaleAverages.Qcomp (P.chainScales n m).blockRadius (P.chainScales n m).mT
          (P.chainScales n m).k (Average.InBall P.r) Average.logU
            (P.towerConfig n m (P.chainLandauConfig n m x)) j).restrictScalars ℝ))
    (hM : ‖(𝔤ᵣ).cellL 𝔤ᵣ (P.levelMinimiserSymbol n j 0)‖ ≤ M)
    {H : ∀ m, (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) →
      LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelFineSize n m j)) →L[ℝ]
        LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0))}
    (hH : ∀ᶠ m in atTop, ContDiffAt ℝ 2 (H m) 0)
    (h0 : ∀ᶠ m in atTop, (H m 0).toLinearMap = P.levelMinimiserAt n m j hj 1)
    (hQ : ∀ᶠ m in atTop, ∀ᶠ x in 𝓝 0,
      P.levelLayerAverageAt n m j hj (P.towerConfig n m (P.chainLandauConfig n m x)) ∘ₗ
        (H m x).toLinearMap = LinearMap.id) :
    HasBoundedMixedPart atTop (fun m ↦ P.levelBondChart n m j hj) 𝔤ᵣ 𝔤ᵣ
      (fun m p ↦ ((P.chainScales n m).spacing 0 ^ 4 * ((P.chainScales n m).spacing j)⁻¹) •
        ((ContinuousLinearMap.adjoint (H m p.1))
          (WithLp.toLp 2 (P.currentAverageField n m p.2))).ofLp)
      (fun m ↦ currentLegCoeff L n j • (fieldMapL2 h𝔤 (P.levelUnitForm1L2 n m j hj).symm.toLinearMap
        ∘L P.levelCurrentField n m (hj.trans n.le_succ)))
      (2 * M * (48 * (stepTransposeConst G L * C))) := by
  have hL : (0 : ℝ) < L := by simpa using P.L_pow_pos 1
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast P.odd_L.pos
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have ht := hj.trans n.le_succ
  -- the current carried to the fine lattice at the background, minus the current at `1`
  have h1 := P.hasBoundedMixedPart_adjoint_seqCompFrom ht hP hid (r := 1)
    (u := fun m p ↦ P.levelCurrentField n m ht p.2)
    (by simpa only [one_smul] using HasBoundedMixedPart.of_linear _) (Nat.zero_le j)
  have h2 := h1.add ((HasBoundedMixedPart.of_linear (l := atTop) (e := 𝔤ᵣ) (e₁ := 𝔤ᵣ)
    (c := fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      fun m ↦ P.levelCurrentField n m (Nat.zero_le _)).const_smul (-1))
  simp only [one_smul, neg_one_smul, add_neg_cancel, mul_zero, add_zero, zero_add, abs_one,
    mul_one] at h2
  -- the transpose of the family of the minimisers
  let τ (X : Type) [Fintype X] := PiLp.continuousLinearEquiv 2 ℝ fun _ : X ↦ LieSpace h𝔤
  let k (m : ℕ) (x : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) :=
    (τ (Fin 4 × Site (P.levelFineSize n m j))).toContinuousLinearMap ∘L
      ContinuousLinearMap.adjoint (H m x) ∘L
        (τ (Fin 4 × Site (P.levelSize n m 0))).symm.toContinuousLinearMap
  have h3 := h2.comp_adjoint_left_of_zero (c := fun m ↦ P.levelBondChart n m j hj) (e₂ := 𝔤ᵣ)
    (k := k) (R := fun m ↦ P.levelMinimiserOne n m j hj)
    (Rt := fun m ↦ fieldMapL2 h𝔤 (P.levelMinimiserOne n m j hj).adjoint)
    (hH.mono fun m hm ↦ contDiffAt_const.clm_comp (hm.adjoint.clm_comp contDiffAt_const))
    (h0.mono fun m hm ↦ ContinuousLinearMap.ext fun f ↦
      congrArg (fun T ↦ (LinearMap.adjoint T (WithLp.toLp 2 f)).ofLp)
        (hm.trans (P.levelMinimiserAt_one n m j hj)))
    (fun m ↦ P.isIntertwiningMap_levelMinimiserOne hj) (P.hasFibreSymbol_levelMinimiserOne hj)
    (fun _ _ ↦ rfl) (P.norm_columnL_smul_levelMinimiserSymbol_zero_le hM)
  -- the leg from that of the level and the change
  let a : ℝ := ((L : ℝ) ^ (3 * (n + 1) + j))⁻¹
  let T' (m : ℕ) := (L : ℝ) ^ (4 * j) •
    (fieldMapL2 h𝔤 (P.levelUnitForm1L2 n m j hj).symm.toLinearMap ∘L P.levelCurrentField n m ht)
  have h4 := ((HasBoundedMixedPart.of_linear (l := atTop) (e := 𝔤ᵣ) (e₁ := 𝔤ᵣ)
    (c := fun m ↦ P.levelBondChart n m j hj) T').add (h3.const_smul (-1))).const_smul a
  have hT : (fun m ↦ a • (T' m + (-1 : ℝ) • 0)) = fun m ↦ currentLegCoeff L n j •
      (fieldMapL2 h𝔤 (P.levelUnitForm1L2 n m j hj).symm.toLinearMap ∘L
        P.levelCurrentField n m ht) := funext fun m ↦ by
    simp only [smul_zero, add_zero, T', smul_smul, a, currentLegCoeff]
    congr 1
    field_simp
    ring
  rw [← hT]
  refine (h4.congr_of_eventuallyEq ?_).mono ?_
  · filter_upwards [hQ] with m hm
    filter_upwards [(continuous_fst.tendsto (0 : _ × _)).eventually hm,
      (continuous_fst.tendsto (0 : _ × _)).eventually (hU m)] with p hp hUp
    have hS : ((L : ℝ) ^ (2 * j) • seqComp (P.chainLevelStep n m (P.chainLandauConfig n m p.1)) j)
        ∘ₗ (H m p.1).toLinearMap =
          (L : ℝ) ^ (4 * j) • (P.levelUnitForm1L2 n m j hj).toLinearEquiv.toLinearMap := by
      refine LinearMap.ext fun Z ↦ ?_
      have h := LinearMap.congr_fun (P.smul_levelLayerAverageAt_towerConfig (hj := hj) hUp)
        (H m p.1 Z)
      have hZ : P.levelLayerAverageAt n m j hj (P.towerConfig n m (P.chainLandauConfig n m p.1))
          (H m p.1 Z) = Z := LinearMap.congr_fun hp Z
      rw [LinearMap.smul_apply, hZ] at h
      have h' := congrArg (P.levelUnitForm1L2 n m j hj) h
      refine Eq.trans (congrArg ((L : ℝ) ^ (2 * j) • ·) (h'.trans
        ((P.levelUnitForm1L2 n m j hj).apply_symm_apply _)).symm) ?_
      rw [map_smul, smul_smul, ← pow_add, ← two_mul, ← mul_assoc]
      rfl
    have h := congrArg (WithLp.ofLp (p := 2)) (LinearMap.adjoint_adjoint_apply_of_comp_eq_smul hS
      (WithLp.toLp 2 (P.levelCurrentField n m ht p.2)))
    rw [map_smulₛₗ, conj_trivial, LinearMap.smul_apply] at h
    have hk : k m p.1 ((L : ℝ) ^ (2 * (j - 0)) • fieldMapL2 h𝔤 (seqCompFrom (P.chainLevelStep n m
        (P.chainLandauConfig n m p.1)) (Nat.zero_le j)).adjoint (P.levelCurrentField n m ht p.2)) =
          T' m p.2 := by
      rw [seqCompFrom_zero]
      exact h
    rw [P.spacing_zero_pow_mul_inv_spacing]
    refine congrArg (a • ·) ?_
    rw [map_add, map_neg, hk, neg_one_smul, neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add]
    rfl
  · have hb := h2.nonneg
    have hc : a * (2 * (L : ℝ) ^ (2 * (n + 1)) * ((L : ℝ) ^ (2 * j) * M)) ≤ 2 * M := by
      have h : a * ((L : ℝ) ^ (2 * (n + 1)) * (L : ℝ) ^ (2 * j)) ≤ 1 := by
        rw [← pow_add, inv_mul_le_one₀ (by positivity)]
        exact pow_le_pow_right₀ hL1 (by omega)
      calc _ = a * ((L : ℝ) ^ (2 * (n + 1)) * (L : ℝ) ^ (2 * j)) * (2 * M) := by ring
        _ ≤ 1 * (2 * M) := by gcongr
        _ = 2 * M := one_mul _
    rw [abs_neg, abs_one, one_mul, zero_add, abs_of_nonneg (by positivity), ← mul_assoc]
    gcongr

/-- The unit lattice of a level reads the bonds of `T^{(j)}` cell by cell. -/
theorem isCellReindex_levelUnitForm (hj : j ≤ n) (m : ℕ) :
    IsCellReindex (P.towerBondChart n m j (hj.trans n.le_succ)) (P.levelBondChart n m j hj)
      (Site.bondCastEquiv (P.levelSize_eq_L_mul_cellNum n m j hj)).symm 0 id := fun h d ↦ by
  rw [P.levelBondChart_eq_map_towerBondChart n m j hj]
  refine (Equiv.symm_apply_apply _ _).trans (congrArg (P.towerBondChart n m j _).equiv ?_)
  exact Prod.ext (funext fun i ↦ by simp) rfl

/-- The lattice `T^{(j)}` reads the bonds of the unit lattice of the level cell by cell. -/
theorem isCellReindex_bondCastEquiv (hj : j ≤ n) (m : ℕ) :
    IsCellReindex (P.levelBondChart n m j hj) (P.towerBondChart n m j (hj.trans n.le_succ))
      (Site.bondCastEquiv (P.levelSize_eq_L_mul_cellNum n m j hj)) 0 id := fun h d ↦ by
  rw [P.levelBondChart_eq_map_towerBondChart n m j hj]
  refine congrArg (Site.bondCastEquiv _) (congrArg (P.towerBondChart n m j _).equiv ?_)
  exact Prod.ext (funext fun i ↦ by simp) rfl

/-- The identification of the lattices reads the functions along `bondCastEquiv`. -/
theorem toLp_comp_bondCastEquiv (hj : j ≤ n) (m : ℕ)
    (f : LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelFineSize n m j))) :
    WithLp.toLp 2 (fun b ↦ f.ofLp (Site.bondCastEquiv (P.levelSize_eq_L_mul_cellNum n m j hj) b)) =
      P.levelUnitForm1L2 n m j hj f :=
  rfl

theorem fieldMapL2_levelUnitForm1L2_symm (hj : j ≤ n) (m : ℕ) :
    fieldMapL2 h𝔤 (P.levelUnitForm1L2 n m j hj).symm.toLinearMap =
      ContinuousLinearMap.funLeft ℝ (LieSpace h𝔤)
        (Site.bondCastEquiv (P.levelSize_eq_L_mul_cellNum n m j hj)).symm := by
  rw [levelUnitForm1L2, LieSpace.castForm1L2_symm]
  rfl

/-- **The current of a level on its unit lattice is a bounded map of the fields**, with the factor
of the leg. -/
theorem isBoundedFieldMap_currentLeg (hj : j ≤ n) :
    IsBoundedFieldMap atTop (fun m ↦ P.levelBondChart n m j hj) 𝔤ᵣ 𝔤ᵣ
      (fun m ↦ currentLegCoeff L n j •
        (fieldMapL2 h𝔤 (P.levelUnitForm1L2 n m j hj).symm.toLinearMap ∘L
          P.levelCurrentField n m (hj.trans n.le_succ))) 8 := by
  have h := ((P.isBoundedFieldMap_levelCurrentField n (hj.trans n.le_succ)).funLeft
    (P.isCellReindex_levelUnitForm hj) le_rfl (by simp)).const_smul (currentLegCoeff L n j)
  have hc := P.abs_currentLegCoeff_le_one hj
  simp only [P.fieldMapL2_levelUnitForm1L2_symm hj]
  exact h.mono (by linarith)

variable (G L) in
/-- **The current leg `a₀⁴ a_j⁻¹ H(x)ᵀ c(y)` along the background** (Supplement
`S-eq:current-leg`, `S-prop:current-terms`(d)): for every family `H(x)` of right inverses of the
averages `Q(U(x))`, of class `C²` at `0` and with `H(0)` the minimiser at `U = 1`, the field has a
mixed jet with the linear part `L^{3(j-n-1)} c_j(y)` and a mixed part which is bounded with a
constant from `G` and `L`, uniformly in the levels. -/
theorem exists_eventually_hasBoundedMixedPart_currentLeg [ConnectedSpace G.carrier] :
    ∃ M : ℝ, ∀ᶠ P in regime G L, ∀ (n j : ℕ) (hj : j ≤ n)
      (H : ∀ m, (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) →
        LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelFineSize n m j)) →L[ℝ]
          LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0))),
      (∀ᶠ m in atTop, ContDiffAt ℝ 2 (H m) 0) →
      (∀ᶠ m in atTop, (H m 0).toLinearMap = P.levelMinimiserAt n m j hj 1) →
      (∀ᶠ m in atTop, ∀ᶠ x in 𝓝 0,
        P.levelLayerAverageAt n m j hj (P.towerConfig n m (P.chainLandauConfig n m x)) ∘ₗ
          (H m x).toLinearMap = LinearMap.id) →
      HasBoundedMixedPart atTop (fun m ↦ P.levelBondChart n m j hj) 𝔤ᵣ 𝔤ᵣ
        (fun m p ↦ ((P.chainScales n m).spacing 0 ^ 4 * ((P.chainScales n m).spacing j)⁻¹) •
          ((ContinuousLinearMap.adjoint (H m p.1))
            (WithLp.toLp 2 (P.currentAverageField n m p.2))).ofLp)
        (fun m ↦ currentLegCoeff L n j •
          (fieldMapL2 h𝔤 (P.levelUnitForm1L2 n m j hj).symm.toLinearMap ∘L
            P.levelCurrentField n m (hj.trans n.le_succ))) M := by
  obtain ⟨C, -, hC⟩ :=
    exists_eventually_isBoundedFieldMap_fderiv_chainLevelLogField (G := G) (L := L)
  obtain ⟨M, hM⟩ := exists_eventually_norm_cellL_levelMinimiserSymbol_le (G := G) (L := L)
  refine ⟨2 * M * (48 * (stepTransposeConst G L * C)), ?_⟩
  filter_upwards [hC, hM] with P hC hM n j hj H hH h0 hQ
  exact P.hasBoundedMixedPart_currentLeg hj (hC n)
    (fun i hi ↦ .of_forall fun m ↦ P.eventually_chainLevelConfig_eq_expField n m i hi)
    (fun m ↦ (P.eventually_seqComp_chainLevelStep_chainLandauConfig n m).mono fun x hx ↦
      hx j (hj.trans n.le_succ)) (hM n j hj 0) hH h0 hQ

variable (G L) in
/-- **The current leg `a₀⁴ a_j⁻¹ H(x)ᵀ c(y)` is a field with a bounded mixed jet** (Supplement
`S-eq:current-leg`, `S-prop:current-terms`(d)), with a constant from `G` and `L`
(`exists_eventually_hasBoundedMixedPart_currentLeg`). -/
theorem exists_eventually_isBoundedFieldJet_currentLeg [ConnectedSpace G.carrier] :
    ∃ M : ℝ, ∀ᶠ P in regime G L, ∀ (n j : ℕ) (hj : j ≤ n)
      (H : ∀ m, (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) →
        LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelFineSize n m j)) →L[ℝ]
          LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0))),
      (∀ᶠ m in atTop, ContDiffAt ℝ 2 (H m) 0) →
      (∀ᶠ m in atTop, (H m 0).toLinearMap = P.levelMinimiserAt n m j hj 1) →
      (∀ᶠ m in atTop, ∀ᶠ x in 𝓝 0,
        P.levelLayerAverageAt n m j hj (P.towerConfig n m (P.chainLandauConfig n m x)) ∘ₗ
          (H m x).toLinearMap = LinearMap.id) →
      IsBoundedFieldJet atTop (fun m ↦ P.levelBondChart n m j hj) 𝔤ᵣ 𝔤ᵣ
        (fun m p ↦ ((P.chainScales n m).spacing 0 ^ 4 * ((P.chainScales n m).spacing j)⁻¹) •
          ((ContinuousLinearMap.adjoint (H m p.1))
            (WithLp.toLp 2 (P.currentAverageField n m p.2))).ofLp) M := by
  obtain ⟨M, h⟩ := exists_eventually_hasBoundedMixedPart_currentLeg G L
  refine ⟨max M 8, h.mono fun P h n j hj H hH h0 hQ ↦ ?_⟩
  exact ((h n j hj H hH h0 hQ).mono (le_max_left _ _)).isBoundedFieldJet
    ((P.isBoundedFieldMap_currentLeg hj).mono (le_max_right _ _))

end CoreLean.WilsonLoop.ZeroCouplingSetting
