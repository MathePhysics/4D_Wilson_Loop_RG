module

public import CoreLean.WilsonLoop.Core.CurrentSplit
public import CoreLean.WilsonLoop.Core.CurrentTaylor
public import CoreLean.WilsonLoop.Core.HessianCurvaturePairing
public import CoreLean.WilsonLoop.Core.LandauLift
public import CoreLean.WilsonLoop.Core.LevelOperatorsChainOne
public import CoreLean.WilsonLoop.Core.MinimiserMultiplier
public import CoreLean.WilsonLoop.Lattice.SpacingHomogeneity

/-!
# The current leg on the finite tori

## Main definitions

* `ZeroCouplingSetting.currentAverageTranspose` is the adjoint of the level average
  for the volume-weighted pairing.

## Main statements

* `ZeroCouplingSetting.eventually_levelCurrentPairing_windowCurrentLeg` reads the leg as
  the first variation of the curvature energy.
* `ZeroCouplingSetting.eventually_windowCurrentLeg_planeWaveField` gives
  `j₁ B = Qᵀ Δ B` on each nonzero plane wave by testing against every fine current.

## Implementation notes

The derivative of the Landau lift is in link angles. Its rescaling by `L^{n+1}` is a
critical lift of the coarse field. The factor `a₀⁴` in the current pairing cancels three
inverse powers of the spacing in the current, leaving `a₀` times the derivative in link
angles. This gives the factor `a₀²` for the curvature pairing of the rescaled lift.

The real-linear map `φ` of a complex scalar into the Lie algebra allows both the real and
imaginary parts of the plane wave in each direction. The formula remains valid at a label
equal to its negative.

## References

Supplement `S-prop:current-terms` (c), `S-eq:current-leg`, `S-lem:alias-summability` (i),
`S-sec:symbols`, Core `lem:current-expansion` (i), `prop:momentum-space` (iv).
-/

@[expose] public section

open Filter Matrix
open scoped Topology RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- Pair the derivative of the current in link angles with any fine test current (Core
`lem:current-expansion` (i), Supplement `S-eq:current-leg`). The two fine lattices have
the same side, possibly presented by different expressions. -/
theorem inner_fderiv_projForm1L2_current_expField {d d' : ℕ} [NeZero d] [NeZero d']
    (hG : G.LieInput) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ} (ha : a ≠ 0) (h : d = d')
    {V : E → Fin 4 × Site d → LieSpace hG} (hV : DifferentiableAt ℝ V 0) (h0 : V 0 = 0)
    (T : E →L[ℝ] E) (B : E) (Y : LieSpace.L2 hG (Fin 4 × Site d')) :
    a ^ 4 * ⟪fderiv ℝ (fun b ↦ LieSpace.projForm1L2 hG d' (current (a : ℂ) hG
      ((expField hG 1 (V (T b))).toConfig.cast h))) 0 B, Y⟫ =
      a * curvaturePairing (LieSpace hG) (fderiv ℝ V 0 (T B))
        ((formCast _ h).symm Y.ofLp) := by
  subst d'
  let F := fun b : Fin 4 × Site d → LieSpace hG ↦
    LieSpace.projForm1L2 hG d (current 1 hG (expField hG 1 b).toConfig)
  have hF := hasFDerivAt_projForm1L2_current_expField_one (n := d) hG
  have hF' : DifferentiableAt ℝ F (V 0) := by rw [h0]; exact hF.differentiableAt
  have hVT : DifferentiableAt ℝ V (T 0) := by rw [map_zero]; exact hV
  have hT := hVT.comp 0 T.differentiableAt
  have he : (fun b ↦ LieSpace.projForm1L2 hG d (current (a : ℂ) hG
      ((expField hG 1 (V (T b))).toConfig.cast rfl))) = (a ^ 3)⁻¹ • (F ∘ (V ∘ T)) := by
    funext b
    have hc := current_mul_spacing (a : ℂ) 1 hG (expField hG 1 (V (T b))).toConfig
    rw [mul_one, ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.coe_smul] at hc
    change LieSpace.projForm1L2 hG d (current (a : ℂ) hG (expField hG 1 (V (T b))).toConfig) = _
    rw [hc, map_smul]
    rfl
  have hd : DifferentiableAt ℝ F ((V ∘ T) 0) := by rw [Function.comp_apply, map_zero]; exact hF'
  rw [he, fderiv_const_smul (hd.comp 0 hT), fderiv_comp 0 hd hT, Function.comp_apply,
    map_zero, h0, fderiv_comp 0 hVT T.differentiableAt, map_zero, T.fderiv]
  unfold F
  rw [hF.fderiv, smul_apply, real_inner_smul_left,
    real_inner_comm, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    LinearMap.comp_apply, inner_levelHessian_one_eq_curvaturePairing]
  change a ^ 4 * ((a ^ 3)⁻¹ * curvaturePairing (LieSpace hG) (fderiv ℝ V 0 (T B)) Y.ofLp) =
    a * curvaturePairing (LieSpace hG) (fderiv ℝ V 0 (T B)) Y.ofLp
  field_simp

variable [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

/-- Exponentiating the Landau lift gives the argument of the current near the origin
(`S-prop:current-terms` (c)). -/
theorem eventually_levelCurrent_eq_current_expField [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m j : ℕ, ∀ (hj : j ≤ n)
      (q : Site ((P.chainScales n m).cellNum (n + 1))),
      (fun b ↦ P.levelCurrent n m j hj (P.windowConfig n m q b)) =ᶠ[𝓝 0]
        fun b ↦ LieSpace.projForm1L2 G.lieInput_of_compactSpace _
          (current (PairConcrete.aC (P.levelSeq n m j hj)) G.lieInput_of_compactSpace
            ((expField G.lieInput_of_compactSpace 1 (P.landauLift n m
              (planeWaveAverage _ q b))).toConfig.cast (P.size_eq_N0_levelSeq n m j hj))) := by
  filter_upwards [eventually_toConfig_expField_landauLift] with P hexp n m j hj q
  filter_upwards [(tendsto_planeWaveAverage_nhds_zero (LieSpace G.lieInput_of_compactSpace)
    q).eventually (hexp n m)] with b hb
  rw [levelCurrent_eq_projForm1L2_current, levelUnitData_U, windowConfig, ← hb]
  rfl

/-- The leg paired with a test current is the curvature pairing of the derivative of the
lift with the test field, times the fine spacing (`S-prop:current-terms` (c)). -/
theorem eventually_levelCurrentPairing_windowCurrentLeg [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m j : ℕ, ∀ (hj : j ≤ n)
      (q : Site ((P.chainScales n m).cellNum (n + 1)))
      (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace)
      (Y : P.LevelCurrents n m j hj),
      P.levelCurrentPairing n m j hj (P.windowCurrentLeg n m j hj q B) Y =
        ((L : ℝ) ^ (n + 1))⁻¹ * curvaturePairing (LieSpace G.lieInput_of_compactSpace)
          (fderiv ℝ (P.landauLift n m) 0 (planeWaveAverage _ q B))
          ((formCast _ (P.size_eq_N0_levelSeq n m j hj)).symm Y.ofLp) := by
  filter_upwards [eventually_windowCurrentLeg_eq_hessLin,
    eventually_fderiv_levelCurrent_windowConfig,
    eventually_levelCurrent_eq_current_expField, eventually_analyticAt_landauLift,
    eventually_landauLift_zero] with P hleg hd hexp hA h0 n m j hj q B Y
  let T := planeWaveAverage (LieSpace G.lieInput_of_compactSpace) q
  have he := inner_fderiv_projForm1L2_current_expField G.lieInput_of_compactSpace
    (SequenceAverages.a0_pos (P.levelSeq n m j hj)).ne' (P.size_eq_N0_levelSeq n m j hj)
    (hA n m).differentiableAt (h0 n m) T B Y
  rw [P.levelCurrentPairing_eq, hleg n m j hj q B, ← hd n m j hj q B,
    (hexp n m j hj q).fderiv_eq]
  refine he.trans ?_
  rw [P.a0_levelSeq, Scales.spacing, Nat.cast_zero, zero_sub, _root_.zpow_neg, _root_.zpow_natCast]
  rfl

variable (P : ZeroCouplingSetting G L)

/-- The transpose `Q_{n+1}ᵀ` for the pairing of currents (`S-eq:current-leg`). The chain
operator is `a₀⁻² Q` on unweighted `ℓ²`, so one further factor `a₀⁻²` gives the transpose
from the unit lattice to the fine lattice with volume element `a₀⁴`. With values in the plain
functions on the bonds it is `currentAverageField` (`toLp_currentAverageField`). -/
def currentAverageTranspose (n m : ℕ) :
    (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace)
      →ₗ[ℝ] P.LevelCurrents n m n le_rfl :=
  (L : ℝ) ^ (2 * (n + 1)) • ((P.chainAverageOne n m).adjoint ∘ₗ P.topFieldCast n m)

/-- Adjointness for the volume-weighted pairing of the step (`S-eq:current-leg`). -/
theorem levelCurrentPairing_currentAverageTranspose (n m : ℕ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace)
    (Y : P.LevelCurrents n m n le_rfl) :
    P.levelCurrentPairing n m n le_rfl (P.currentAverageTranspose n m B) Y =
      ∑ b, ⟪(P.chainScales n m).levelAverage _ (n + 1)
        ((P.le_chainScales_k m le_rfl).trans (Nat.le_add_left _ _))
        ((formCast _ (P.size_eq_N0_levelSeq n m n le_rfl)).symm Y.ofLp) b, B b⟫ := by
  let X := (formCast _ (P.size_eq_N0_levelSeq n m n le_rfl)).symm Y.ofLp
  have hY : WithLp.toLp 2 (formCast _ (P.chainScales n m).size_eq_nn X) = Y :=
    congrArg (WithLp.toLp 2) ((formCast _ (P.size_eq_N0_levelSeq n m n le_rfl)).apply_symm_apply _)
  have hQ := P.chainAverageOne_toLp_formCast n m X
  rw [hY, ← topFieldCast_apply] at hQ
  rw [levelCurrentPairing_eq]
  change _ * ⟪(L : ℝ) ^ (2 * (n + 1)) • (P.chainAverageOne n m).adjoint
    (P.topFieldCast n m B), Y⟫ = _
  erw [real_inner_smul_left, LinearMap.adjoint_inner_left, hQ,
    real_inner_smul_right, real_inner_comm, inner_topFieldCast, a0_levelSeq, Scales.spacing,
    Nat.cast_zero, zero_sub, _root_.zpow_neg, _root_.zpow_natCast, Nat.cast_pow]
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (P.chainScales n m).L_pos.ne'
  change ((L : ℝ) ^ (n + 1))⁻¹ ^ 4 * ((L : ℝ) ^ (2 * (n + 1)) *
    ((L : ℝ) ^ (2 * (n + 1)) * _)) = _
  rw [mul_comm 2 (n + 1), pow_mul]
  field_simp
  rfl

/-- **The leg on the tori** (`S-prop:current-terms` (c), `S-eq:current-leg`).
On a plane wave of any nonzero label the derivative of the current is `Qᵀ Δ̂ B`.
The identity holds in the ambient space of fine currents, so in particular the right side
is invariant under `T_p`. -/
theorem eventually_windowCurrentLeg_planeWaveField [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), q ≠ 0 →
      ∀ (c : Fin 4 → ℂ) (φ : ℂ →ₗ[ℝ] LieSpace G.lieInput_of_compactSpace),
        (P.windowCurrentLeg n m n le_rfl q (φ ∘ planeWaveField q c) :
          P.LevelCurrents n m n le_rfl) =
          P.currentAverageTranspose n m (φ ∘ planeWaveField q
            (minimalSymbol (Blocks.half L (n + 1)) (momentum q) *ᵥ c)) := by
  filter_upwards [eventually_levelCurrentPairing_windowCurrentLeg,
    eventually_smul_levelAverage_fderiv_landauLift, curvaturePairing_fderiv_landauLift_eq_zero]
    with P hleg hQ hcrit n m q hq c φ
  let S := P.chainScales n m
  have hk : n + 1 ≤ S.mT + S.k := (P.le_chainScales_k m le_rfl).trans (Nat.le_add_left _ _)
  let B := φ ∘ planeWaveField q c
  have hB : planeWaveAverage _ q B = B := by
    refine fieldMatrixMap_translationAverage_of_forall fun t ht b ↦ ?_
    simp only [B, Function.comp_apply, planeWaveField, AddChar.map_add_eq_mul,
      AddChar.mem_ker.1 ht, mul_one]
  let D : Fin 4 × Site S.size → LieSpace G.lieInput_of_compactSpace :=
    fderiv ℝ (P.landauLift n m) 0 B
  let A := ((L : ℝ) ^ (n + 1)) • D
  have hA : S.levelAverage _ (n + 1) hk A = B := by
    unfold A
    rw [map_smul]
    have he := hQ n m B
    rw [Nat.cast_pow] at he
    exact he
  have hc : ∀ δ, S.levelAverage _ (n + 1) hk δ = 0 →
      curvaturePairing (LieSpace G.lieInput_of_compactSpace) A δ = 0 := by
    intro δ hδ
    unfold A
    have hd : curvaturePairing _ D δ = 0 := hcrit n m B δ hδ
    rw [map_smul, LinearMap.smul_apply, hd, smul_zero]
  refine ext_inner_right ℝ fun Y ↦ ?_
  apply mul_left_cancel₀ (pow_ne_zero 4 (SequenceAverages.a0_pos (P.levelSeq n m n le_rfl)).ne')
  rw [← P.levelCurrentPairing_eq, ← P.levelCurrentPairing_eq,
    hleg n m n le_rfl q B Y, hB, levelCurrentPairing_currentAverageTranspose]
  refine Eq.trans ?_ (S.curvaturePairing_eq_sum_levelAverage_planeWaveField hk hq c φ hA hc
    ((formCast _ (P.size_eq_N0_levelSeq n m n le_rfl)).symm Y.ofLp))
  dsimp only [A]
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (P.chainScales n m).L_pos.ne'
  change _ = ((L : ℝ) ^ (n + 1))⁻¹ ^ 2 * _
  field_simp
  rfl

end ZeroCouplingSetting

end CoreLean.WilsonLoop
