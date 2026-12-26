module

public import CoreLean.WilsonLoop.Core.BondBracketBounds
public import CoreLean.WilsonLoop.Core.LevelCurrentJet
public import CoreLean.WilsonLoop.Core.LevelLandauMixedJet
public import CoreLean.WilsonLoop.Core.LevelRegularGaugeParameterJet
public import CoreLean.WilsonLoop.Core.OneLoopMixedPropagator

/-!
# The propagator `G₁(U(x), c(y))` of a step has a one-loop mixed jet

The operator `G₁(U, c)⁻¹ = Δ_𝖺(U) + a₀ (K_φ̃(U, c - J(U)) - K_λ(U, c)) - Δ^{(2)}_π(U, c)` of the
level `j` (Supplement `S-eq:g-one-inverse`), at the background `U(x)` and at the current
`c(y) = Q_{n+1}ᵀ y` of the field `y`, is in the units of the level the operator `Δ_𝖺(U(x))` of the
Landau gauge and a part `W(x, y)` which vanishes at `(0, 0)`.  The Hessian differences in `W` have
the degree `0`, and an insertion costs `1` (`isOneLoopMixedJet_hessianDifferenceOperator`), so with
the mixed jet of `Δ^{(2)}_π` the propagator `G₁(U(x), c(y))` has a one-loop mixed jet
(`IsOneLoopMixedJet.ringInverse_add_of_apply_zero`; Supplement `S-prop:current-terms`(d)).

## Main definitions

* `ZeroCouplingSetting.stepCurrentPart`: the operator `W(x, y)`.

## Main statements

* `ZeroCouplingSetting.IsRealLevelConfig.smul_levelStepOperatorAt`: the operator of the step in the
  units of the level.
* `ZeroCouplingSetting.exists_eventually_isBondBondMixedJet_stepCurrentPart`.

## References

* Supplement `S-prop:current-terms`(b), (d), `S-eq:g-one-inverse`, `S-eq:hessian-difference`; Core
  `def:landau-operators`(iii), (iv).
-/

@[expose] public section

open Filter ContinuousLinearMap Representation
open scoped Topology InnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) (n m j : ℕ)

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤

/-- **The background `U(x)`** on the fine lattice, for a field `x` of the top lattice. -/
abbrev backgroundConfig (x : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
    LieSpace G.lieInput_of_compactSpace) : Config N (P.levelSize n m 0) :=
  P.towerConfig n m (P.chainLandauConfig n m x)

/-- **The current `c(y) = Q_{n+1}ᵀ y`** of a field `y` of the top lattice (Supplement
`S-eq:current-leg`), on the `1`-forms of the fine lattice. -/
abbrev freeCurrent (y : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
    LieSpace G.lieInput_of_compactSpace) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) :=
  WithLp.toLp 2 (P.currentAverageField n m y)

/-- `a₀ K_φ̃(U(x), c(y) - J(U(x)))` (Supplement `S-eq:hessian-difference`). -/
def regularHessianPart (p : P.TopFieldPair n m) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) →L[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) :=
  (P.chainScales n m).spacing 0 • LinearMap.toContinuousLinearMap
    (hessianDifferenceOperator (covariantDerivative h𝔤 1 (P.backgroundConfig n m p.1))
      (regularGaugeParameter h𝔤 ((P.chainScales n m).spacing 0) (P.backgroundConfig n m p.1))
      (hessianDefect h𝔤 (P.backgroundConfig n m p.1)
        (P.freeCurrent n m p.2 - P.levelCurrentAt n m (P.backgroundConfig n m p.1))))

/-- `a₀ K_λ(U(x), c(y)) = Δ'_π` (Core `def:landau-operators`(i)). -/
def landauHessianPart (hj : j ≤ n) (p : P.TopFieldPair n m) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) →L[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) :=
  (P.chainScales n m).spacing 0 • LinearMap.toContinuousLinearMap
    (hessianDifferenceOperator (covariantDerivative h𝔤 1 (P.backgroundConfig n m p.1))
      (P.levelGaugeParameterAt n m j hj (P.backgroundConfig n m p.1))
      (hessianDefect h𝔤 (P.backgroundConfig n m p.1) (P.freeCurrent n m p.2)))

/-- **The part `W(x, y)` of the operator of the step** which vanishes at `(0, 0)`, in the units of
the level `j` (Supplement `S-eq:g-one-inverse`). -/
def stepCurrentPart (hj : j ≤ n) (p : P.TopFieldPair n m) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) →L[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) :=
  ((L : ℝ) ^ j * (P.chainScales n m).spacing 0) ^ 2 •
    (P.regularHessianPart n m p - P.landauHessianPart n m j hj p -
      LinearMap.toContinuousLinearMap (P.levelDelta2piFreeAt n m j hj (P.backgroundConfig n m p.1)
        (P.freeCurrent n m p.2)))

variable {P n m j}

/-- **The operator of the step in the units of the level**: `a_j² G₁(U(x), c(y))⁻¹` is the operator
`Δ_𝖺(U(x))` of the level and `W(x, y)` (Supplement `S-eq:g-one-inverse`). -/
theorem IsRealLevelConfig.smul_levelStepOperatorAt {hj : j ≤ n} {p : P.TopFieldPair n m}
    (h : P.IsRealLevelConfig hj (P.backgroundConfig n m p.1))
    (hU : seqComp (P.chainLevelStep n m (P.chainLandauConfig n m p.1)) j =
      LieSpace.compressForm1L2 h𝔤 ((((2 * (P.chainScales n m).blockRadius + 1 : ℕ) : ℂ) ^ (2 * j) •
        MultiscaleAverages.Qcomp (P.chainScales n m).blockRadius (P.chainScales n m).mT
          (P.chainScales n m).k (Average.InBall P.r) Average.logU
            (P.backgroundConfig n m p.1) j).restrictScalars ℝ)) :
    ((L : ℝ) ^ j * (P.chainScales n m).spacing 0) ^ 2 • LinearMap.toContinuousLinearMap
        (P.levelStepOperatorAt n m j hj (P.backgroundConfig n m p.1) (P.freeCurrent n m p.2)) =
      P.unitLandauOperator n m j p.1 + P.stepCurrentPart n m j hj p := by
  have ha : (P.chainScales n m).spacing 0 ≠ 0 := ((P.chainScales n m).spacing_pos 0).ne'
  rw [unitLandauOperator, h.landauOperatorL_unitFamilies P hU, levelStepOperatorAt, stepOperatorOf,
    map_sub, map_add, map_smul, map_smul, map_sub, stepCurrentPart, regularHessianPart,
    landauHessianPart]
  match_scalars
  all_goals field_simp

/-! ### The mixed jets of the Hessian differences -/

/-- A property of the background near `0` holds for the pairs of fields near `(0, 0)`. -/
theorem eventually_fst {q : (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
    LieSpace G.lieInput_of_compactSpace) → Prop} (h : ∀ᶠ x in 𝓝 0, q x) :
    ∀ᶠ p : P.TopFieldPair n m in 𝓝 0, q p.1 :=
  (continuous_fst.tendsto (0 : P.TopFieldPair n m)).eventually h

variable (P n m) in
theorem contDiffAt_topRegularGaugeParameter {a : ℝ} (ha : a ≠ 0) :
    ContDiffAt ℝ 2 (P.topRegularGaugeParameter n m a) 0 := by
  have hD : ContDiffAt ℝ 2 (P.unitGradientFamily n m (n + 1)) 0 :=
    (P.analyticAt_unitGradientFamily m).contDiffAt
  rw [funext (P.topRegularGaugeParameter_eq_regPinv a)]
  exact (((hD.adjoint.clm_comp hD).add contDiffAt_const).clm_ringInverse
    (P.isUnit_topLaplacian_zero (P.chainLandauConfig_zero n m) ha)).clm_comp hD.adjoint

/-- **The bracket with `c(y) - J(U(x))` has a one-loop mixed jet** (Supplement
`S-prop:current-terms`(d)): an insertion costs nothing. -/
theorem exists_eventually_isBondBondMixedJet_halfLieL2_sub_levelCurrentAt
    [ConnectedSpace G.carrier] :
    ∃ M ≥ (0 : ℝ), ∀ᶠ P in regime G L, ∀ n : ℕ, P.IsBondBondMixedJet n
      (fun m p ↦ LieSpace.halfLieL2 h𝔤 (Fin 4 × Site (P.levelSize n m 0))
        (P.freeCurrent n m p.2 - P.levelCurrentAt n m (P.backgroundConfig n m p.1))) 0 0 M := by
  obtain ⟨M, hM0, h⟩ := exists_eventually_isOneLoopJet_halfLieL2_levelCurrentAt (G := G) (L := L)
  refine ⟨_, add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8)
    (norm_nonneg (halfBracketC G))) hM0, ?_⟩
  filter_upwards [h, eventually_analyticAt_levelCurrentAt] with P h hJ n
  have h1 := (h n).isOneLoopMixedJet_fst (.of_forall fun m _ ↦
    ((LieSpace.halfLieL2 h𝔤 _).contDiff.contDiffAt.comp _ (hJ n m).2.contDiffAt))
  refine ((P.isOneLoopVertexFamily_halfLieL2_currentAverageField n).isOneLoopMixedJet_snd.sub
    h1).congr_of_eventuallyEq (.of_forall fun m _ ↦ .of_forall fun p ↦ ?_)
  exact map_sub _ _ _

/-- **`a₀ K_φ̃(U(x), c(y) - J(U(x)))` has a one-loop mixed jet** (Supplement
`S-prop:current-terms`(d), `S-eq:hessian-difference`): the degree is `0`, and an insertion costs
`1`. -/
theorem exists_eventually_isBondBondMixedJet_regularHessianPart [ConnectedSpace G.carrier] :
    ∃ M : ℝ, ∀ᶠ P in regime G L, ∀ n : ℕ,
      P.IsBondBondMixedJet n (fun m p ↦ P.regularHessianPart n m p) 0 1 M := by
  obtain ⟨M₀, hM₀, h₀⟩ := exists_eventually_isBondBondMixedJet_halfLieL2_sub_levelCurrentAt
    (G := G) (L := L)
  obtain ⟨M, h⟩ := exists_eventually_isOneLoopJet_topRegularGaugeParameter (G := G) (L := L)
  refine ⟨hessianDifferenceMixedConst M₀ M M, ?_⟩
  filter_upwards [h₀, h, eventually_analyticAt_levelCurrentAt,
    eventually_isRealLevelConfig_chainLandauConfig] with P h₀ h hJ hr n
  have ha (m) : (P.chainScales n m).spacing 0 ≠ 0 := ((P.chainScales n m).spacing_pos 0).ne'
  have hL : (1 : ℝ) ≤ (L : ℝ) ^ (n + 1) := one_le_pow₀ (by exact_mod_cast P.odd_L.pos)
  obtain ⟨h₁, h₂⟩ := h n (fun m ↦ (P.chainScales n m).spacing 0) ha
  have hφ (m) := P.contDiffAt_topRegularGaugeParameter n m (ha m)
  have hD (m) : ContDiffAt ℝ 2 (P.unitGradientFamily n m (n + 1)) 0 :=
    (P.analyticAt_unitGradientFamily m).contDiffAt
  have hΛ := h₁.isOneLoopMixedJet_fst (.of_forall fun m _ ↦ hφ m)
  have hDΛ := h₂.isOneLoopMixedJet_fst (.of_forall fun m _ ↦ (hD m).clm_comp (hφ m))
  have key := isOneLoopMixedJet_hessianDifferenceOperator (P := P) (n := n)
    (U := fun m p ↦ P.backgroundConfig n m p.1)
    (Λ := fun m p ↦ regularGaugeParameter h𝔤 ((P.chainScales n m).spacing 0)
      (P.backgroundConfig n m p.1))
    (c := fun m p ↦ P.freeCurrent n m p.2 - P.levelCurrentAt n m (P.backgroundConfig n m p.1))
    (r := ((L : ℝ) ^ (n + 1))⁻¹) (w := 1) (by positivity) (inv_le_one_of_one_le₀ hL) zero_le_one
    le_rfl hM₀ h₂.nonneg
    ((hr n).mono fun m hm ↦ eventually_fst ((hm 0 (Nat.zero_le _)).mono fun _ h ↦ h.isGField))
    (h₀ n) (.of_forall fun m ↦ ?_) (hΛ.congr_of_eventuallyEq (.of_forall fun m _ ↦
      .of_forall fun p ↦ rfl)) (hDΛ.congr_of_eventuallyEq (.of_forall fun m _ ↦
      .of_forall fun p ↦ ?_))
  · refine key.congr_of_eventuallyEq (.of_forall fun m _ ↦ .of_forall fun p ↦ ?_)
    beta_reduce
    rw [regularHessianPart, chainScales_spacing_zero]
  · rw [Prod.fst_zero, Prod.snd_zero, (hJ n m).1, sub_zero, freeCurrent, map_zero]
    rfl
  · beta_reduce
    rw [topRegularGaugeParameter, unitGradientFamily, comp_smul, smul_comp, smul_smul,
      inv_mul_cancel₀ (P.L_pow_pos _).ne', one_smul, configFamily, configFamily,
      chainLevelGaugeAction_zero]
    rfl

/-- **`a₀ K_λ(U(x), c(y))` has a one-loop mixed jet** (Supplement `S-prop:current-terms`(d)): the
degree is `0`, and an insertion costs `1`. -/
theorem exists_eventually_isBondBondMixedJet_landauHessianPart [ConnectedSpace G.carrier] :
    ∃ M : ℝ, ∀ᶠ P in regime G L, ∀ n j (hj : j ≤ n),
      P.IsBondBondMixedJet n (fun m p ↦ P.landauHessianPart n m j hj p) 0 1 M := by
  obtain ⟨γ, M, h⟩ := exists_eventually_isLevelLandauMixedJets (G := G) (L := L)
  refine ⟨hessianDifferenceMixedConst (8 * ‖halfBracketC G‖) (max M 0) (max M 0), ?_⟩
  filter_upwards [h, eventually_isRealLevelConfig_chainLandauConfig] with P h hr n j hj
  have h := h n j hj
  have hL : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast P.odd_L.pos
  have hLj : (0 : ℝ) < (L : ℝ) ^ j := P.L_pow_pos j
  have hs : (L : ℝ) ^ j * ((L : ℝ) ^ (n + 1))⁻¹ ≤ 1 :=
    mul_inv_le_one_of_le₀ (pow_le_pow_right₀ hL (hj.trans n.le_succ)) (by positivity)
  have hM : M ≤ max M 0 := le_max_left _ _
  have hΛ : P.IsBondSiteMixedJet n (fun m p ↦ ((L : ℝ) ^ (n + 1))⁻¹ •
      LinearMap.toContinuousLinearMap
        (P.levelGaugeParameterAt n m j hj (P.backgroundConfig n m p.1))) 0 1 (max M 0) := by
    refine (((h.gaugeParameter.mono_degree zero_le_one).const_smul
      ((L : ℝ) ^ j * ((L : ℝ) ^ (n + 1))⁻¹)).congr_of_eventuallyEq ((hr n).mono fun m hm _ ↦
        (eventually_fst (hm j hj)).mono fun p hp ↦ ?_)).mono ?_
    · beta_reduce
      rw [unitGaugeParameter, hp.landauGaugeParameterL_unitGradientFamily, smul_smul,
        mul_right_comm, mul_inv_cancel₀ hLj.ne', one_mul]
    · rw [abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left hM (by positivity)).trans
        (mul_le_of_le_one_left (le_max_right _ _) hs)
  have hDΛ : P.IsBondBondMixedJet n (fun m p ↦ LinearMap.toContinuousLinearMap
      (covariantDerivative h𝔤 1 (P.backgroundConfig n m p.1) ∘ₗ
        P.levelGaugeParameterAt n m j hj (P.backgroundConfig n m p.1))) 0 1 (max M 0) := by
    refine ((h.gradient_comp_gaugeParameter.mono_degree zero_le_one).congr_of_eventuallyEq
      ((hr n).mono fun m hm _ ↦ (eventually_fst (hm j hj)).mono fun p hp ↦ ?_)).mono hM
    beta_reduce
    rw [unitGaugeParameter, hp.landauGaugeParameterL_unitGradientFamily, unitGradientFamily,
      comp_smul, smul_comp, smul_smul, inv_mul_cancel₀ hLj.ne', one_smul, configFamily,
      chainLevelGaugeAction_zero]
    rfl
  refine (isOneLoopMixedJet_hessianDifferenceOperator (P := P) (n := n)
    (U := fun m p ↦ P.backgroundConfig n m p.1)
    (Λ := fun m p ↦ P.levelGaugeParameterAt n m j hj (P.backgroundConfig n m p.1))
    (c := fun m p ↦ P.freeCurrent n m p.2) (r := ((L : ℝ) ^ (n + 1))⁻¹) (w := 0)
    (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hL)) le_rfl zero_le_one (by positivity)
    (le_max_right _ _)
    ((hr n).mono fun m hm ↦ eventually_fst ((hm 0 (Nat.zero_le _)).mono fun _ h ↦ h.isGField))
    (P.isOneLoopVertexFamily_halfLieL2_currentAverageField n).isOneLoopMixedJet_snd
    (.of_forall fun m ↦ ?_) hΛ hDΛ).congr_of_eventuallyEq
      (.of_forall fun m _ ↦ .of_forall fun p ↦ ?_)
  · rw [Prod.snd_zero, freeCurrent, map_zero]
    rfl
  · beta_reduce
    rw [landauHessianPart, chainScales_spacing_zero]

/-! ### The propagator of the step -/

variable (P n m) in
/-- `W(0, 0) = 0`. -/
theorem stepCurrentPart_zero (hJ : P.levelCurrentAt n m (P.backgroundConfig n m 0) = 0)
    (hj : j ≤ n) : P.stepCurrentPart n m j hj 0 = 0 := by
  have hc : P.freeCurrent n m 0 = 0 := by
    rw [freeCurrent, map_zero]
    rfl
  have h2 : P.levelDelta2piFreeAt n m j hj (P.backgroundConfig n m 0) 0 = 0 :=
    LinearMap.ext fun A ↦ ext_inner_left ℝ fun B ↦ by
      rw [inner_levelDelta2piFreeAt, inner_zero_right, inner_zero_right, add_zero,
        LinearMap.zero_apply, inner_zero_right]
  rw [stepCurrentPart, regularHessianPart, landauHessianPart, Prod.fst_zero, Prod.snd_zero, hJ, hc,
    h2]
  simp only [sub_zero, map_zero, smul_zero]

/-- `a_j = L^{j - n - 1} ≤ 1` for the levels `j ≤ n`. -/
theorem pow_mul_spacing_zero_le_one (hj : j ≤ n) :
    (L : ℝ) ^ j * (P.chainScales n m).spacing 0 ≤ 1 := by
  rw [chainScales_spacing_zero]
  exact mul_inv_le_one_of_le₀ (pow_le_pow_right₀ (by exact_mod_cast P.odd_L.pos)
    (hj.trans n.le_succ)) (P.L_pow_pos _).le

/-- **The part `W(x, y)` of the operator of the step has a one-loop mixed jet** (Supplement
`S-prop:current-terms`(d)), of the degree `0` and the cost `1` of an insertion, if
`Δ^{(2)}_π(U(x), c(y))` has one.  In the units of the level that part is multiplied by
`L^{-2(n+1-j)}`, so its constant may contain the factor `L^{2(n+1-j)}`. -/
theorem exists_eventually_isBondBondMixedJet_stepCurrentPart [ConnectedSpace G.carrier] :
    ∃ M ≥ (0 : ℝ), ∀ᶠ P in regime G L, ∀ n j (hj : j ≤ n) (M₂ : ℝ),
      P.IsBondBondMixedJet n (fun m p ↦ LinearMap.toContinuousLinearMap
        (P.levelDelta2piFreeAt n m j hj (P.backgroundConfig n m p.1) (P.freeCurrent n m p.2)))
          0 1 ((L : ℝ) ^ (2 * (n + 1 - j)) * M₂) →
      P.IsBondBondMixedJet n (fun m p ↦ P.stepCurrentPart n m j hj p) 0 1 (M + M₂) := by
  obtain ⟨M₁, h₁⟩ := exists_eventually_isBondBondMixedJet_regularHessianPart (G := G) (L := L)
  obtain ⟨M₀, h₀⟩ := exists_eventually_isBondBondMixedJet_landauHessianPart (G := G) (L := L)
  refine ⟨max (M₁ + M₀) 0, le_max_right _ _, ?_⟩
  filter_upwards [h₁, h₀] with P h₁ h₀ n j hj M₂ h₂
  have hs : 0 ≤ ((L : ℝ) ^ j * ((L : ℝ) ^ (n + 1))⁻¹) ^ 2 := sq_nonneg _
  have hs1 : ((L : ℝ) ^ j * ((L : ℝ) ^ (n + 1))⁻¹) ^ 2 ≤ 1 := by
    refine pow_le_one₀ (by positivity) ?_
    rw [← P.chainScales_spacing_zero n 0]
    exact pow_mul_spacing_zero_le_one hj
  have hs2 : ((L : ℝ) ^ j * ((L : ℝ) ^ (n + 1))⁻¹) ^ 2 * (L : ℝ) ^ (2 * (n + 1 - j)) = 1 := by
    have h : (L : ℝ) ^ j * (L : ℝ) ^ (n + 1 - j) = (L : ℝ) ^ (n + 1) := by
      rw [← pow_add, Nat.add_sub_cancel' (hj.trans n.le_succ)]
    rw [mul_comm 2, pow_mul, ← mul_pow, mul_right_comm, h, mul_inv_cancel₀ (P.L_pow_pos _).ne',
      one_pow]
  refine ((((h₁ n).sub (h₀ n j hj)).sub h₂).const_smul
    (((L : ℝ) ^ j * ((L : ℝ) ^ (n + 1))⁻¹) ^ 2)).congr_of_eventuallyEq
      (.of_forall fun m _ ↦ .of_forall fun p ↦ ?_) |>.mono ?_
  · beta_reduce
    rw [stepCurrentPart, chainScales_spacing_zero]
  · rw [abs_of_nonneg hs, mul_add, ← mul_assoc, hs2, one_mul]
    gcongr
    exact (mul_le_mul_of_nonneg_left (le_max_left _ 0) hs).trans
      (mul_le_of_le_one_left (le_max_right _ _) hs1)

/-- **The propagator `G₁(U(x), c(y))` of a step has a one-loop mixed jet** (Supplement
`S-prop:current-terms`(d)), in the units of the level, of the degree `0` and the cost `1` of an
insertion, if `Δ^{(2)}_π(U(x), c(y))` has one. -/
theorem IsLevelLandauMixedJets.isBondBondMixedJet_ringInverse {γ M M' : ℝ} {hj' : j ≤ n + 1}
    (h : P.IsLevelLandauMixedJets n j hj' γ M) (hj : j ≤ n)
    (hJ : ∀ m, P.levelCurrentAt n m (P.backgroundConfig n m 0) = 0)
    (hW : P.IsBondBondMixedJet n (fun m p ↦ P.stepCurrentPart n m j hj p) 0 1 M') :
    P.IsBondBondMixedJet n (fun m p ↦ Ring.inverse
      (P.unitLandauOperator n m j p.1 + P.stepCurrentPart n m j hj p)) 0 1
        (6 * coerciveInverseJetConst 1 (1 + 6 * M * M') * M) :=
  IsOneLoopMixedJet.ringInverse_add_of_apply_zero (P.tendsto_chainScales_cellNum n (n + 1))
    (fun m ↦ P.isComplexification_levelBondRep n m _ 0)
    (h.isUnit.mono fun _ hm _ ↦ eventually_fst hm) (h.propagator.mono_degree zero_le_one) hW
    (.of_forall fun m _ ↦ P.stepCurrentPart_zero n m (hJ m) hj)

/-- **The inverse of the covariance `Q(U(x)) G₁(U(x), c(y)) Q(U(x))ᵀ` of the average of a step has a
one-loop mixed jet** (Supplement `S-prop:current-terms`(d)). -/
theorem IsLevelLandauMixedJets.isOneLoopMixedJet_ringInverse_covariance {γ M M' : ℝ}
    {hj' : j ≤ n + 1} (h : P.IsLevelLandauMixedJets n j hj' γ M) (hj : j ≤ n)
    (hJ : ∀ m, P.levelCurrentAt n m (P.backgroundConfig n m 0) = 0)
    (hW : P.IsBondBondMixedJet n (fun m p ↦ P.stepCurrentPart n m j hj p) 0 1 M') :
    IsOneLoopMixedJet atTop (fun m ↦ P.towerBondChart n m j hj')
      (fun m ↦ P.towerBondChart n m j hj') 𝔤ᵣ 𝔤ᵣ (fun m ↦ P.levelBondRep n m (.id _) j)
      (fun m ↦ P.levelBondRep n m (.id _) j) (fun m _ (p : P.TopFieldPair n m) ↦ Ring.inverse
        (P.levelAverageFamily n m j p.1 ∘L Ring.inverse
          (P.unitLandauOperator n m j p.1 + P.stepCurrentPart n m j hj p) ∘L
            adjoint (P.levelAverageFamily n m j p.1))) 0 1
      (coerciveInverseJetConst γ (6 * M *
        (6 * (6 * coerciveInverseJetConst 1 (1 + 6 * M * M') * M) * M))) :=
  (h.isBondBondMixedJet_ringInverse hj hJ hW).ringInverse_comp_comp_adjoint_of_coercive
    (P.tendsto_chainScales_cellNum n (n + 1)) (h.average.mono_degree zero_le_one) h.pos
    (h.averageCovariance_ge.mono fun m hm _ f ↦ by
      beta_reduce
      rw [P.stepCurrentPart_zero n m (hJ m) hj, add_zero]
      exact hm f)

end CoreLean.WilsonLoop.ZeroCouplingSetting
