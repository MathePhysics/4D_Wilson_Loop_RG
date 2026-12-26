module

public import CoreLean.WilsonLoop.Core.HessianDifferenceBounds
public import CoreLean.WilsonLoop.Core.LevelLandauFactors
public import CoreLean.WilsonLoop.Core.LevelLandauGaugeParameter

/-!
# The gauge parameters as constant families with one-loop bounds

The insertions of a current in `G₁(1, c)⁻¹` (Supplement `S-eq:g-one-inverse`) contain the gauge
parameter `φ = D⁺` of the fine lattice in `K(1, c)`, and the gauge parameter `λ = G' R Dᵀ` of the
level in `Δ'_π(1, c)`.  In the units of the top lattice, that is, with the factor `L^{-(n+1)}`, the
first is a singular factor of the degree `1` and the second one of the degree `0`; the composites
`D φ` and `D λ` have the degree `0`.  The constants are absolute for `φ`, and depend on `L` and `G`
only for `λ`.  So both corrections, along the current of a field of the top lattice, vanish at `0`
and have one-loop bounds with the cost `1` of an insertion.

## Main statements

* `ZeroCouplingSetting.isOneLoopBondSite_gaugeParameter_one`,
  `ZeroCouplingSetting.isOneLoopBondBond_comp_gaugeParameter_one`: the factors `φ` and `D φ`.
* `ZeroCouplingSetting.levelLandauParameter_one`: `λ` in the units of the level and of the fine
  lattice.
* `ZeroCouplingSetting.IsLevelLandauFactors.isOneLoopBondSite_levelLandauGaugeParameterOne`,
  `ZeroCouplingSetting.IsLevelLandauFactors.isOneLoopBondBond_comp_levelLandauGaugeParameterOne`:
  the factors `λ` and `D λ`.
* `ZeroCouplingSetting.isOneLoopBondBond_hessianDifference_one`: the bounds of `K(1, Qᵀ B)`.
* `ZeroCouplingSetting.IsLevelLandauFactors.isOneLoopBondBond_levelDeltaPiOne`: the bounds of
  `Δ'_π(1, Qᵀ B)`.

## References

* Supplement `S-prop:current-terms`(d), `S-eq:g-one-inverse`, `S-sec:symbols` ("The operators");
  Core `def:landau-operators`(i).
-/

@[expose] public section

open Filter Representation LinearMap

noncomputable section

namespace CoreLean.WilsonLoop

/-- The bounds of a singular factor depend on its values off the period lattice only. -/
theorem IsSingularFactor.congr {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a M : ℝ} {s t : EuclideanSpace ℝ ι → F} (hs : IsSingularFactor a M s) (ht : MomentumPeriodic t)
    (h : ∀ q, 0 < momentumDist q → t q = s q) : IsSingularFactor a M t := by
  have h' (q) (hq : 0 < momentumDist q) : t =ᶠ[nhds q] s :=
    (continuous_momentumDist.continuousAt.eventually_const_lt hq).mono h
  exact ⟨ht, fun q hq ↦ (hs.differentiableAt q hq).congr_of_eventuallyEq (h' q hq),
    fun q hq ↦ h q hq ▸ hs.norm_le q hq, fun q hq ↦ by
      rw [(h' q hq).fderiv_eq]
      exact hs.norm_fderiv_le q hq⟩

namespace ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction LinearMap.ModuleTopology

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᶜ" => G.lieCSubmodule h𝔤
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤

/-- The spacing of the fine lattice of a tower of `n + 1` steps is `L^{-(n+1)}`. -/
theorem chainScales_spacing_zero (n m : ℕ) :
    (P.chainScales n m).spacing 0 = ((L : ℝ) ^ (n + 1))⁻¹ := by
  rw [Scales.spacing, chainScales_L, chainScales_k, Nat.cast_zero, zero_sub, zpow_neg, zpow_natCast]

/-! ### The gauge parameter of the fine lattice -/

variable {P} in
/-- The composite `D Λ` of the gradient of the fine lattice with a constant family has the bounds of
the symbol.  The gradient by itself is not bounded in the units of the top lattice. -/
theorem isOneLoopBondBond_covariantDerivative_comp {n : ℕ}
    {Λ : ∀ m, LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m 0))}
    {s : BlochVertexSymbols (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))))
      (G.lieCSubmodule G.lieInput_of_compactSpace) (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))))
      (G.lieCSubmodule G.lieInput_of_compactSpace) (Fin 4 → Fin (L ^ (n + 1 - 0)))
      (G.lieCSubmodule G.lieInput_of_compactSpace)}
    (hΛ : P.IsBondSiteFamily n (fun m _ ↦ LinearMap.toContinuousLinearMap (Λ m)) s) {w M : ℝ}
    (hM : IsSingularFactor w M fun p ↦
      (𝔤ᵣ).cellL 𝔤ᵣ (P.levelGaugeSymbol n 0 p ∘ₗ s.f₀ p)) (κ : ℝ) :
    P.IsOneLoopBondBond n (fun m _ ↦ LinearMap.toContinuousLinearMap
      (covariantDerivative h𝔤 1 (1 : Config N (P.levelSize n m 0)) ∘ₗ Λ m)) w κ M :=
  by
  have h := (P.isSiteBondFamily_const_covariantDerivative_one n).comp hΛ
  have h' := IsOneLoopVertexFamily.of_isBlochVertexFamilyAlong_const
    (E := LieSpace h𝔤) (κ := κ) h (w := w) (M := M) hM
  exact h'.congr fun _ _ _ ↦ rfl

theorem cellL_fineGaugeParameterSymbol (n : ℕ) {p : EuclideanSpace ℝ (Fin 4)}
    (hp : 0 < momentumDist p) :
    (𝔤ᵣ).cellL 𝔤ᵣ (P.fineGaugeParameterSymbol n p) =
      ((𝔤ᵣ).cellL 𝔤ᵣ (P.levelGaugeSymbol n 0 p)).pinv := by
  have hinj : Function.Injective ((𝔤ᵣ).cellL 𝔤ᵣ (P.levelGaugeSymbol n 0 p)) :=
    ((𝔤ᵣ).cellEquiv _).injective.comp
      ((P.levelGaugeSymbol_injective n 0 (momentumDist_pos_iff.1 hp)).comp
        ((𝔤ᵣ).cellEquiv _).symm.injective)
  rw [ContinuousLinearMap.pinv_eq_ringInverse_comp_adjoint hinj, fineGaugeParameterSymbol,
    leastSquaresSymbol, RealForm.adjoint_cellL, ← RealForm.cellL_comp, ← RealForm.cellL_ringInverse,
    ← RealForm.cellL_comp]

theorem momentumPeriodic_fineGaugeParameterSymbol (n : ℕ) :
    MomentumPeriodic (P.fineGaugeParameterSymbol n) := fun ℓ hℓ p ↦ by
  simp only [fineGaugeParameterSymbol, leastSquaresSymbol,
    P.levelGaugeSymbol_add_of_mem_cubicLattice n 0 p hℓ]

/-- **The gauge parameter `φ = D⁺` of the fine lattice** has the degree `1`, in the units of the
top lattice. -/
theorem isOneLoopBondSite_gaugeParameter_one (n : ℕ) (κ : ℝ) :
    P.IsOneLoopBondSite n (fun m _ ↦ ((L : ℝ) ^ (n + 1))⁻¹ • LinearMap.toContinuousLinearMap
      (gaugeParameter h𝔤 (1 : Config N (P.levelSize n m 0)))) 1 κ
      (5 * (Real.pi / 2 + 4 * Real.pi ^ 2)) := by
  have hL : (0 : ℝ) < (L : ℝ) ^ (n + 1) := pow_pos (by exact_mod_cast P.odd_L.pos) _
  have := P.neZero_pow (n + 1 - 0)
  have h := (isSingularFactor_pinv_boxGradientSymbol (s := L ^ (n + 1 - 0)) 𝔤ᵣ
    (a := L ^ 0) (by simp)).congr
      (t := fun p ↦ (𝔤ᵣ).cellL 𝔤ᵣ (P.fineGaugeParameterSymbol n p))
      (fun ℓ hℓ p ↦ by beta_reduce; rw [P.momentumPeriodic_fineGaugeParameterSymbol n ℓ hℓ p])
      fun p hp ↦ by
        rw [P.cellL_fineGaugeParameterSymbol n hp, levelGaugeSymbol]
  refine ((IsOneLoopVertexFamily.of_isBlochVertexFamilyAlong_const
    (P.isBondSiteFamily_const_gaugeParameter_one n) h).const_smul _).mono (le_of_eq ?_)
  rw [abs_of_pos (inv_pos.2 hL)]
  simp
  field_simp

/-- **The projection `D φ` onto the gradients of the fine lattice** has the degree `0`. -/
theorem isOneLoopBondBond_comp_gaugeParameter_one (n : ℕ) (κ : ℝ) :
    P.IsOneLoopBondBond n (fun m _ ↦ LinearMap.toContinuousLinearMap
      (covariantDerivative h𝔤 1 (1 : Config N (P.levelSize n m 0)) ∘ₗ
        gaugeParameter h𝔤 (1 : Config N (P.levelSize n m 0)))) 0 κ (5 * (1 + 8 * Real.pi)) := by
  have := P.neZero_pow (n + 1 - 0)
  have h := (isSingularFactor_comp_pinv_boxGradientSymbol (s := L ^ (n + 1 - 0)) 𝔤ᵣ
    (a := L ^ 0) (by simp)).congr
      (t := fun p ↦ (𝔤ᵣ).cellL 𝔤ᵣ (P.levelGaugeSymbol n 0 p ∘ₗ P.fineGaugeParameterSymbol n p))
      (fun ℓ hℓ p ↦ by beta_reduce; rw [P.momentumPeriodic_fineGaugeParameterSymbol n ℓ hℓ p,
        P.levelGaugeSymbol_add_of_mem_cubicLattice n 0 p hℓ])
      fun p hp ↦ by
        rw [RealForm.cellL_comp _ 𝔤ᵣ, P.cellL_fineGaugeParameterSymbol n hp, levelGaugeSymbol]
  exact isOneLoopBondBond_covariantDerivative_comp (P.isBondSiteFamily_const_gaugeParameter_one n)
    h κ

/-! ### The gauge parameter of a level -/

/-- **The gauge parameter `λ = G' R Dᵀ` of the level `j` at `U = 1` in the units of the level** is
`L^{-j}` times that in the units of the fine lattice: `D ↦ L^j D` and `𝖺_j L^{-2j} ↦ 𝖺_j`
(`landauGaugeParameter_smul`). -/
theorem levelLandauParameter_one (n m j : ℕ) :
    P.levelLandauParameter n m 1 j = ((L : ℝ) ^ j)⁻¹ • P.levelLandauGaugeParameterOne n m j := by
  have hL : (L : ℝ) ^ j ≠ 0 := (P.L_pow_pos j).ne'
  have ha : SequenceOperators.aseq 1 L j =
      ((L : ℝ) ^ j) ^ 2 * (SequenceOperators.aseq 1 L j / (L : ℝ) ^ (2 * j)) := by
    rw [← pow_mul, mul_comm j 2, mul_div_cancel₀ _ (by rw [pow_mul']; exact pow_ne_zero 2 hL)]
  rw [levelLandauParameter, levelUnitGaugeAction, ha, landauGaugeParameter_smul hL]
  rfl

/-- The symbol of the gauge parameter of the level for the fibres at `U = 1`. -/
theorem isTorusSymbolAlong_levelLandauGaugeParameterOne {n j : ℕ} (hj : j ≤ n) :
    IsTorusSymbolAlong atTop (fun m ↦ (P.chainScales n m).cellNum (n + 1)) {0}
      (fun m q' _ ↦ blochFibre (P.towerBondChart n m 0 (Nat.zero_le _))
        (P.towerChart n m 0 (Nat.zero_le _)) (planeWave q')
        ((RealForm.piLp (fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ) 2).extendHom
          (RealForm.piLp (fun _ : Site (P.levelSize n m 0) ↦ 𝔤ᵣ) 2)
          (LinearMap.toContinuousLinearMap (P.levelLandauGaugeParameterOne n m j)).toLinearMap))
      fun p' _ ↦ P.levelLandauGaugeParameterSymbol n j p' := by
  simp only [LinearMap.coe_toContinuousLinearMap]
  exact HasFibreSymbol.isTorusSymbolAlong_of_continuousOn
    (P.hasFibreSymbol_levelLandauGaugeParameterOne (hj.trans n.le_succ))
    (P.momentumPeriodic_levelLandauGaugeParameterSymbol n j) {0}
    (P.continuous_levelLandauGaugeParameterSymbol (hj.trans n.le_succ)).continuousOn

variable {P} {n j : ℕ} {M : ℝ}

/-- **The gauge parameter `λ = G' R Dᵀ` of a level** has the degree `0`, in the units of the level
and so in those of the top lattice. -/
theorem IsLevelLandauFactors.isOneLoopBondSite_levelLandauGaugeParameterOne
    (h : P.IsLevelLandauFactors n j M) (hj : j ≤ n) (κ : ℝ) :
    P.IsOneLoopBondSite n (fun m _ ↦ ((L : ℝ) ^ (n + 1))⁻¹ • LinearMap.toContinuousLinearMap
      (P.levelLandauGaugeParameterOne n m j)) 0 κ M := by
  have hL : (0 : ℝ) < L := by exact_mod_cast P.odd_L.pos
  have h1 : (1 : ℝ) ≤ L := by exact_mod_cast P.odd_L.pos
  obtain ⟨_, hs⟩ := P.exists_isBondSiteFamily_const_levelLandauGaugeParameterOne n j hj
  have hf : IsSingularFactor 0 (‖((L ^ j : ℝ) : ℂ)‖ * M) fun p ↦
      (𝔤ᵣ).cellL 𝔤ᵣ (P.levelLandauGaugeParameterSymbol n j p) := by
    have h' := h.gaugeParameter.isSingularFactor.const_smul ((L ^ j : ℝ) : ℂ)
    simp only [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (pow_pos hL j).ne',
      Complex.ofReal_one, one_smul] at h'
    exact h'
  refine ((IsOneLoopVertexFamily.of_isBlochVertexFamilyAlong_const (hs.withSymbolZero
    (P.isTorusSymbolAlong_levelLandauGaugeParameterOne hj)) hf).const_smul _).mono ?_
  rw [abs_of_pos (by positivity), Complex.norm_real, Real.norm_of_nonneg (by positivity),
    ← mul_assoc]
  exact mul_le_of_le_one_left h.gaugeParameter.isSingularFactor.nonneg
    ((inv_mul_le_one₀ (by positivity)).2 (pow_le_pow_right₀ h1 (by omega)))

/-- **The projection `D λ` of a level** has the degree `0`. -/
theorem IsLevelLandauFactors.isOneLoopBondBond_comp_levelLandauGaugeParameterOne
    (h : P.IsLevelLandauFactors n j M) (hj : j ≤ n) (κ : ℝ) :
    P.IsOneLoopBondBond n (fun m _ ↦ LinearMap.toContinuousLinearMap
      (covariantDerivative h𝔤 1 (1 : Config N (P.levelSize n m 0)) ∘ₗ
        P.levelLandauGaugeParameterOne n m j)) 0 κ M := by
  obtain ⟨_, hs⟩ := P.exists_isBondSiteFamily_const_levelLandauGaugeParameterOne n j hj
  exact isOneLoopBondBond_covariantDerivative_comp
    (hs.withSymbolZero (P.isTorusSymbolAlong_levelLandauGaugeParameterOne hj))
    h.comp_gaugeParameter.isSingularFactor κ

/-! ### The corrections linear in the current -/

variable (P) in
/-- **`a₀ K(1, c)` along the current `c = Qᵀ B` of a coarse field has one-loop bounds** with an
absolute constant (Supplement `S-prop:current-terms`(d)). -/
theorem isOneLoopBondBond_hessianDifference_one (n : ℕ) :
    P.IsOneLoopBondBond n (fun m B ↦ (P.chainScales n m).spacing 0 •
      LinearMap.toContinuousLinearMap (hessianDifference h𝔤 (1 : Config N (P.levelSize n m 0))
        (WithLp.toLp 2 (P.currentAverageField n m B)))) 0 1
      (hessianDifferenceConst G (5 * (Real.pi / 2 + 4 * Real.pi ^ 2)) (5 * (1 + 8 * Real.pi))) := by
  have hL : (1 : ℝ) ≤ (L : ℝ) ^ (n + 1) := one_le_pow₀ (by exact_mod_cast P.odd_L.pos)
  simp only [chainScales_spacing_zero]
  exact isOneLoopVertexFamily_hessianDifferenceOperator (by positivity) (inv_le_one_of_one_le₀ hL)
    zero_le_one le_rfl (P.isOneLoopBondSite_gaugeParameter_one n 0)
    (P.isOneLoopBondBond_comp_gaugeParameter_one n 0)

/-- **`a₀ Δ'_π(1, c)` along the current `c = Qᵀ B` of a coarse field has one-loop bounds** with a
constant which depends on `L` and `G` only (Supplement `S-prop:current-terms`(d)). -/
theorem IsLevelLandauFactors.isOneLoopBondBond_levelDeltaPiOne
    (h : P.IsLevelLandauFactors n j M) (hj : j ≤ n) :
    P.IsOneLoopBondBond n (fun m B ↦ (P.chainScales n m).spacing 0 •
      LinearMap.toContinuousLinearMap (P.levelDeltaPiOne n m j
        (WithLp.toLp 2 (P.currentAverageField n m B)))) 0 1 (hessianDifferenceConst G M M) := by
  have hL : (1 : ℝ) ≤ (L : ℝ) ^ (n + 1) := one_le_pow₀ (by exact_mod_cast P.odd_L.pos)
  simp only [chainScales_spacing_zero]
  exact isOneLoopVertexFamily_hessianDifferenceOperator (by positivity) (inv_le_one_of_one_le₀ hL)
    le_rfl zero_le_one (h.isOneLoopBondSite_levelLandauGaugeParameterOne hj 0)
    (h.isOneLoopBondBond_comp_levelLandauGaugeParameterOne hj 0)

end ZeroCouplingSetting

end CoreLean.WilsonLoop
