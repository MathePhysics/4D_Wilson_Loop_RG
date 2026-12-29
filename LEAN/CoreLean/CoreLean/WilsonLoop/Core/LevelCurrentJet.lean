module

public import CoreLean.WilsonLoop.Core.BondBracketBounds
public import CoreLean.WilsonLoop.Core.BoundedFieldComp
public import CoreLean.WilsonLoop.Core.CurrentLeg
public import CoreLean.WilsonLoop.Core.LandauLiftSymbol
public import CoreLean.WilsonLoop.Core.LevelBlochAnalytic
public import CoreLean.WilsonLoop.Core.LevelCurrentField
public import CoreLean.WilsonLoop.Core.LevelStepOperatorAt

/-!
# The current of the background to the first order

The current `J(U(B))` of the background is `j₁(B) + O(B²)` with `j₁ = Q_{n+1}ᵀ Δ_{n+1} B`
(Supplement `S-eq:current-leg`).  Here this identity is proved for every field `B` of the top
lattice, the operator `Δ_{n+1}` being given by its form `⟨B, Δ_{n+1} B'⟩ = ⟨∂A, ∂A'⟩`, where `A`
is the first order of the background of `B`.  Since the curvature of `A` is bounded in the norm of
the supremum with its first derivative in the momentum, so are `Δ_{n+1}` and `j₁`.

## Main definitions

* `ZeroCouplingSetting.curvatureLift`: the curvature of the first order of the background.
* `ZeroCouplingSetting.topHessianField`: the operator `Δ_{n+1}` on the fields of the top lattice.

## Main statements

* `ZeroCouplingSetting.eventually_fderiv_levelCurrentAt`: `j₁ = Q_{n+1}ᵀ Δ_{n+1}`.
* `ZeroCouplingSetting.exists_eventually_isBoundedFieldMap_fderiv_levelCurrentAt`: `j₁` has a
  bounded symbol, uniformly in the levels.
* `ZeroCouplingSetting.exists_eventually_isOneLoopJet_halfLieL2_levelCurrentAt`: the bracket with
  the current of the background has a one-loop jet of the degree `0`, without a cost.

## References

* Supplement `S-prop:current-terms`(c), (d), `S-eq:current-leg`; Core `def:current`(ii),
  `prop:momentum-space`(iv).
-/

@[expose] public section

open Filter Representation AddAction
open scoped Topology RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup
open LieSpace

attribute [local instance] AddAction.prodSnd

/-- The pairing of the curvatures as a sum over the plaquettes of another presentation of the
lattice. -/
theorem half_sum_inner_bondCurvatureL_formCast {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n n' : ℕ} [NeZero n] [NeZero n'] (h : n = n')
    (A A' : Fin 4 × Site n → E) :
    2⁻¹ * ∑ y, ⟪bondCurvatureL E n' (formCast E h A) y, bondCurvatureL E n' (formCast E h A') y⟫ =
      curvaturePairing E A A' := by
  subst h
  rw [curvaturePairing_apply, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Fintype.sum_prod_type, one_div]
  simp only [bondCurvatureL_apply]
  rfl

namespace ZeroCouplingSetting

open scoped TowerAction

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) (n m : ℕ)

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤

/-- The curvature of the first order of the background, as a map of the fields. -/
def curvatureLift :
    (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace)
      →L[ℝ] ((Fin 4 × Fin 4) × Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace) :=
  bondCurvatureL (LieSpace h𝔤) (P.levelSize n m 0) ∘L fderiv ℝ (P.chainLogField n m) 0

/-- **The operator `Δ_{n+1}` on the fields of the top lattice** (Core `prop:momentum-space`(iv),
Supplement `S-eq:current-leg`): `⟨B, Δ_{n+1} B'⟩` is the pairing of the curvatures of the first
orders of the backgrounds of `B` and `B'` (`sum_inner_topHessianField`). -/
def topHessianField :
    (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace)
      →L[ℝ] (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
        LieSpace G.lieInput_of_compactSpace) :=
  LinearMap.toContinuousLinearMap ((WithLp.linearEquiv 2 ℝ _).toLinearMap ∘ₗ
    ((2 : ℝ)⁻¹ • (((P.curvatureLift n m).toLinearMap.withLpMap 2).adjoint ∘ₗ
      (P.curvatureLift n m).toLinearMap.withLpMap 2)) ∘ₗ
        (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap)

private theorem sum_inner_topHessianField_eq
    (B B' : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
      LieSpace G.lieInput_of_compactSpace) :
    ∑ b, ⟪P.topHessianField n m B b, B' b⟫ =
      2⁻¹ * ∑ y, ⟪P.curvatureLift n m B y, P.curvatureLift n m B' y⟫ := by
  have h := LinearMap.adjoint_inner_left ((P.curvatureLift n m).toLinearMap.withLpMap 2)
    (WithLp.toLp 2 B') ((P.curvatureLift n m).toLinearMap.withLpMap 2 (WithLp.toLp 2 B))
  rw [PiLp.inner_apply, PiLp.inner_apply] at h
  refine Eq.trans ?_ (congrArg ((2 : ℝ)⁻¹ * ·) h)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ real_inner_smul_left _ _ _

/-- **The form of `Δ_{n+1}`** is the pairing of the curvatures of the first orders of the
backgrounds. -/
theorem sum_inner_topHessianField
    (B B' : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
      LieSpace G.lieInput_of_compactSpace) :
    ∑ b, ⟪P.topHessianField n m B b, B' b⟫ = curvaturePairing (LieSpace h𝔤)
      (fderiv ℝ (P.landauLift n m) 0 B) (fderiv ℝ (P.landauLift n m) 0 B') := by
  refine (P.sum_inner_topHessianField_eq n m B B').trans (Eq.trans ?_
    (half_sum_inner_bondCurvatureL_formCast (P.chainScales n m).size_eq_nn _ _))
  simp only [curvatureLift, ContinuousLinearMap.comp_apply, fderiv_chainLogField_apply]

/-- **`Δ_{n+1}` is bounded in the norm of the supremum**, with the first derivative of its symbol in
the momentum, uniformly in the levels. -/
theorem exists_eventually_isBoundedFieldMap_topHessianField [ConnectedSpace G.carrier] :
    ∃ M ≥ (0 : ℝ), ∀ᶠ P in regime G L, ∀ n : ℕ,
      IsBoundedFieldMap atTop (fun m ↦ (FundamentalChart.self
        (Site ((P.chainScales n m).cellNum (n + 1)))).prodSnd (Fin 4)) 𝔤ᵣ 𝔤ᵣ
        (P.topHessianField n) M := by
  obtain ⟨M, hM0, hM⟩ :=
    exists_eventually_isBoundedFieldMap_curvature_fderiv_chainLogField (G := G) (L := L)
  refine ⟨2 * (8 * M) * M, by positivity, ?_⟩
  filter_upwards [hM] with P hP n
  have hL : (L : ℝ) ≠ 0 := (P.L_pow_pos 1).ne' |> fun h ↦ by simpa using h
  refine (hP n).adjoint_comp (hP n) (r := 2⁻¹ * ((L : ℝ) ^ (4 * (n + 1)))⁻¹)
    (by positivity) (le_of_eq ?_) fun m B B' ↦ ?_
  · simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
      Finset.card_univ, Nat.sub_zero]
    push_cast
    rw [← pow_mul, mul_comm (n + 1) 4]
    field_simp
    norm_num
  · rw [sum_inner_topHessianField_eq, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [_root_.smul_apply, Pi.smul_apply, real_inner_smul_left,
      real_inner_smul_right]
    rw [show 4 * (n + 1) = 2 * (n + 1) + 2 * (n + 1) by ring, pow_add]
    field_simp
    rfl

/-- **The first order of the current of the background is `j₁ = Q_{n+1}ᵀ Δ_{n+1}`** (Supplement
`S-prop:current-terms`(c), `S-eq:current-leg`), on all the fields of the top lattice. -/
theorem eventually_fderiv_levelCurrentAt [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m : ℕ,
      ∀ B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤,
        fderiv ℝ (fun x ↦ P.levelCurrentAt n m (P.towerConfig n m (P.chainLandauConfig n m x))) 0
          B = WithLp.toLp 2 (P.currentAverageField n m (P.topHessianField n m B)) := by
  filter_upwards [eventually_toConfig_expField_landauLift, eventually_analyticAt_landauLift,
    eventually_landauLift_zero, eventually_smul_levelAverage_fderiv_landauLift,
    curvaturePairing_fderiv_landauLift_eq_zero] with P hexp hA h0 hQ hcrit n m B
  have hk : n + 1 ≤ (P.chainScales n m).mT + (P.chainScales n m).k :=
    (P.le_chainScales_k m le_rfl).trans (Nat.le_add_left _ _)
  have ha : (P.chainScales n m).spacing 0 = ((L : ℝ) ^ (n + 1))⁻¹ := by
    rw [Scales.spacing, Nat.cast_zero, zero_sub, _root_.zpow_neg, _root_.zpow_natCast]
    rfl
  have hL := P.L_pow_pos (n + 1)
  have he : (fun x ↦ P.levelCurrentAt n m (P.towerConfig n m (P.chainLandauConfig n m x)))
      =ᶠ[𝓝 0] fun x ↦ projForm1L2 h𝔤 (P.levelSize n m 0)
        (current ((P.chainScales n m).spacing 0 : ℂ) h𝔤
          ((expField h𝔤 1 (P.landauLift n m (ContinuousLinearMap.id ℝ _ x))).toConfig.cast
            (P.chainScales n m).size_eq_nn)) := by
    filter_upwards [hexp n m] with x hx
    rw [ContinuousLinearMap.id_apply, hx]
    rfl
  refine ext_inner_right ℝ fun Y ↦ ?_
  apply mul_left_cancel₀ (pow_ne_zero 4 (inv_pos.2 hL).ne')
  have h1 := inner_fderiv_projForm1L2_current_expField h𝔤 (ha ▸ (inv_pos.2 hL).ne')
    (P.chainScales n m).size_eq_nn (hA n m).differentiableAt (h0 n m)
      (ContinuousLinearMap.id ℝ _) B Y
  rw [ContinuousLinearMap.id_apply] at h1
  have h2 := (P.levelCurrentPairing_eq n m n le_rfl _ _).symm.trans
    (P.levelCurrentPairing_currentAverageTranspose n m (P.topHessianField n m B) Y)
  rw [P.a0_levelSeq] at h2
  rw [he.fderiv_eq, ← ha, toLp_currentAverageField]
  refine h1.trans (Eq.trans ?_ h2.symm)
  set X : Fin 4 × Site (P.chainScales n m).size → LieSpace h𝔤 :=
    (formCast (LieSpace h𝔤) (P.chainScales n m).size_eq_nn).symm Y.ofLp
  let Z : Fin 4 × Site (P.chainScales n m).size → LieSpace h𝔤 :=
    fderiv ℝ (P.landauLift n m) 0 ((P.chainScales n m).levelAverage _ (n + 1) hk X)
  have hc := hcrit n m B (X - ((L : ℝ) ^ (n + 1)) • Z) (by
      have h := hQ n m ((P.chainScales n m).levelAverage _ (n + 1) hk X)
      rw [Nat.cast_pow] at h
      rw [map_sub, map_smul, sub_eq_zero]
      exact h.symm)
  have hZ : ∑ b, ⟪P.topHessianField n m B b, (P.chainScales n m).levelAverage _ (n + 1) hk X b⟫ =
      curvaturePairing (LieSpace h𝔤) (fderiv ℝ (P.landauLift n m) 0 B) Z :=
    P.sum_inner_topHessianField n m B _
  rw [map_sub, sub_eq_zero, map_smul, smul_eq_mul] at hc
  refine (congrArg ((P.chainScales n m).spacing 0 * ·)
    (hc.trans (congrArg ((L : ℝ) ^ (n + 1) * ·) hZ.symm))).trans ?_
  beta_reduce
  rw [ha, inv_mul_cancel_left₀ hL.ne']
  exact Finset.sum_congr rfl fun b _ ↦ real_inner_comm _ _

/-- **The first order `j₁` of the current of the background is bounded in the norm of the
supremum**, with the first derivative of its symbol in the momentum, uniformly in the levels
(Supplement `S-prop:current-terms`(d)). -/
theorem exists_eventually_isBoundedFieldMap_fderiv_levelCurrentAt [ConnectedSpace G.carrier] :
    ∃ M ≥ (0 : ℝ), ∀ᶠ P in regime G L, ∀ n : ℕ,
      IsBoundedFieldMap atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _)) 𝔤ᵣ 𝔤ᵣ
        (fun m ↦ (PiLp.continuousLinearEquiv 2 ℝ _).toContinuousLinearMap ∘L
          fderiv ℝ (fun x ↦ P.levelCurrentAt n m
            (P.towerConfig n m (P.chainLandauConfig n m x))) 0) M := by
  obtain ⟨M, hM0, hM⟩ := exists_eventually_isBoundedFieldMap_topHessianField (G := G) (L := L)
  refine ⟨2 * 8 * M, by positivity, ?_⟩
  filter_upwards [hM, eventually_fderiv_levelCurrentAt] with P hP hd n
  have hT : IsBoundedFieldMap atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _)) 𝔤ᵣ 𝔤ᵣ
      (P.currentAverageField n) 8 :=
    ⟨_, P.isBoundedFieldSymbol_levelCurrentSymbol n (Nat.zero_le _),
      fun m ↦ P.isIntertwiningMap_levelCurrentField n m (Nat.zero_le _),
      P.hasFibreSymbol_levelCurrentField n (Nat.zero_le _)⟩
  convert hT.comp (hP n) using 2 with m
  exact ContinuousLinearMap.ext fun B ↦ congrArg WithLp.ofLp (hd n m B)

open scoped Matrix.Norms.L2Operator in
/-- **The current of the background is real analytic in `B` at `0`, where it vanishes.** -/
theorem eventually_analyticAt_levelCurrentAt [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m : ℕ,
      P.levelCurrentAt n m (P.towerConfig n m (P.chainLandauConfig n m 0)) = 0 ∧
        AnalyticAt ℝ (fun x ↦ P.levelCurrentAt n m
          (P.towerConfig n m (P.chainLandauConfig n m x))) 0 := by
  refine .of_forall fun P n m ↦ ⟨?_, ?_⟩
  · rw [P.towerConfig_chainLandauConfig_zero n m, levelCurrentAt, current_one, map_zero]
  · exact ((LinearMap.toContinuousLinearMap (projForm1L2 h𝔤 (P.levelSize n m 0))).analyticAt
      _).comp (Config.analyticAt_comp_of_analyticAt_ofForm (analyticAt_current _ h𝔤 fun μ x ↦
        Config.analyticAt_ofForm_apply_toForm _ μ x)
          (P.analyticAt_towerConfig_chainLandauConfig n m))

/-- **The bracket with the current of the background to the first order** (Supplement
`S-prop:current-terms`(d), `S-eq:hessian-defect`): the operators `½ ⁅J(U(B)), ·⁆` on the `1`-forms
of the fine lattice have the degree `0`, and an insertion costs nothing. -/
theorem exists_eventually_isOneLoopJet_halfLieL2_levelCurrentAt [ConnectedSpace G.carrier] :
    ∃ M ≥ (0 : ℝ), ∀ᶠ P in regime G L, ∀ n : ℕ,
      IsOneLoopJet atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _)) 𝔤ᵣ 𝔤ᵣ
        (fun m ↦ P.levelBondRep n m (.id _) 0) (fun m ↦ P.levelBondRep n m (.id _) 0)
        (fun m _ B ↦ LieSpace.halfLieL2 h𝔤 (Fin 4 × Site (P.levelSize n m 0))
          (P.levelCurrentAt n m (P.towerConfig n m (P.chainLandauConfig n m B)))) 0 0 M := by
  obtain ⟨M, hM0, hM⟩ :=
    exists_eventually_isBoundedFieldMap_fderiv_levelCurrentAt (G := G) (L := L)
  refine ⟨_, mul_nonneg (norm_nonneg (halfBracketC G)) hM0, ?_⟩
  filter_upwards [hM, eventually_analyticAt_levelCurrentAt] with P hP hJ n
  have h := (hP n).isOneLoopVertexFamily_pointwiseMul (e₀ := 𝔤ᵣ) (e₀' := 𝔤ᵣ)
    (β := fun _ ↦ LieSpace.halfAdL h𝔤) (norm_nonneg (halfBracketC G)) (fun _ ↦ le_rfl)
  refine ⟨fun m _ B ↦ LieSpace.halfLieL2 h𝔤 (Fin 4 × Site (P.levelSize n m 0))
    (fderiv ℝ (fun x ↦ P.levelCurrentAt n m (P.towerConfig n m (P.chainLandauConfig n m x))) 0 B),
      h.congr fun _ _ _ ↦ rfl, .of_forall fun m _ ↦ ?_, .of_forall fun m _ ↦ ?_⟩
  · beta_reduce
    rw [(hJ n m).1, map_zero, map_zero, map_zero]
  · exact ⟨_, (LieSpace.halfLieL2 h𝔤 (Fin 4 × Site (P.levelSize n m 0))).hasFDerivAt.comp 0
      (hJ n m).2.differentiableAt.hasFDerivAt,
        (LieSpace.halfLieL2 h𝔤 (Fin 4 × Site (P.levelSize n m 0)) ∘L _).hasFDerivAt⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop
