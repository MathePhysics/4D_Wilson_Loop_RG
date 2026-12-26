module

public import CoreLean.WilsonLoop.Core.LevelLogCoordinates
public import CoreLean.WilsonLoop.Core.PlaneWaveTaylorBounds
public import CoreLean.WilsonLoop.Core.TopAverageLog
public import CoreLean.WilsonLoop.Core.TopTaylorLine
public import CoreLean.WilsonLoop.Core.TowerFibres
public import CoreLean.WilsonLoop.Lattice.ConfigCastMove

/-!
# The top logarithm on real waves and its Taylor symbols

## Main statements

* `eventually_hasBoundedHolomorphicExtension_logRel_top` gives a common disc for the logarithm.
* `eventually_norm_fderiv_chainLevelLogField_top_le` bounds the first two derivatives on all fields,
  uniformly in the level and the torus.
* `eventually_hasPlaneWaveTaylorBounds_chainLevelLogField_top` is the case of the real waves of one
  direction (`HasPlaneWaveTaylorBounds`).
* `eventually_norm_chainLevelLogField_top_le` passes it to all three cell symbols.

## References

Supplement `S-lem:top-taylor` (i), `S-prop:top-level` (d).
-/

@[expose] public section

open Filter Representation Metric
open scoped Matrix.Norms.L2Operator Real Topology

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup

/-- In `S-lem:top-taylor` (i) a real dual test of the Lie algebra logarithm inherits a
bounded extension of the matrix logarithm. Reflection costs only the norm of a single bond
projection, independently of the torus. -/
theorem hasBoundedHolomorphicExtension_configLog {N d : ℕ} [NeZero d] {G : GaugeGroup N}
    (hG : G.LieInput)
    {U : ℝ → Config N d} {ρ : ℝ}
    (h : HasBoundedHolomorphicExtension (fun t ↦ RetainedUnit.logRel 1 (U t)) 0 ρ 1)
    (ℓ : StrongDual ℝ (Fin 4 × Site d → LieSpace hG)) (hℓ : ‖ℓ‖ ≤ 1) :
    HasBoundedHolomorphicExtension (fun t ↦ (ℓ (configLog hG (U t)) : ℂ))
      0 ρ ‖LieSpace.projL hG‖ := by
  let T : Form1 N d →L[ℝ] (Fin 4 × Site d → LieSpace hG) :=
    ContinuousLinearMap.pi fun b ↦ (LieSpace.projL hG).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Site d ↦ Matrix (Fin N) (Fin N) ℂ)
        b.2).comp (ContinuousLinearMap.proj b.1))
  have hT : ‖T‖ ≤ ‖LieSpace.projL hG‖ := by
    refine T.opNorm_le_bound (norm_nonneg _) fun Y ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b ↦ ?_
    exact ((LieSpace.projL hG).le_opNorm (Y b.1 b.2)).trans
      (mul_le_mul_of_nonneg_left (Form1.norm_apply_le Y b.1 b.2) (norm_nonneg _))
  have hb : ‖ℓ.comp T‖ * 1 ≤ ‖LieSpace.projL hG‖ := by
    rw [mul_one]
    exact (ℓ.opNorm_comp_le T).trans ((mul_le_of_le_one_left (norm_nonneg _) hℓ).trans hT)
  refine ((h.real_dual (ℓ.comp T)).mono le_rfl hb).congr (.of_forall fun t ↦ ?_)
  apply congrArg Complex.ofReal
  apply congrArg ℓ
  funext b
  exact (configLog_eq_proj_logRel hG (U t) b).symm

namespace ZeroCouplingSetting

open scoped TowerAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

local notation "lie" => G.lieInput_of_compactSpace
local notation "𝔤" => LieSpace lie

/-- The top coarse logarithm before real projection has a bounded extension on one
disc for all tori, levels and unit data (`S-lem:top-taylor` (i)). The factor `L^(n+1)`
in the relative average estimate cancels the fine spacing. -/
theorem eventually_hasBoundedHolomorphicExtension_logRel_top [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∃ ρ > (0 : ℝ), ∀ n m : ℕ,
      ∀ B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → 𝔤, ‖B‖ ≤ 1 →
        HasBoundedHolomorphicExtension (fun t : ℝ ↦ RetainedUnit.logRel 1
          (P.chainLevelConfig n m (P.chainLandauConfig n m (t • B)) (n + 1))) 0 ρ 1 := by
  filter_upwards [exists_isTopTaylorLine] with P h
  obtain ⟨s, hs, havg⟩ :=
    MultiscaleAverages.exists_hasBoundedHolomorphicExtension_logRel_Mpow
      (h := (L - 1) / 2) P.isLogRadius (by have := P.three_le_L; omega)
  have hc : 0 < 1 / (48 * Real.sqrt N) :=
    div_pos one_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))))
  obtain ⟨ρ, hρ, b, -, hb⟩ := h _ (lt_min hs hc) (min_le_right _ _)
  refine ⟨ρ, hρ, fun n m B hB ↦ ?_⟩
  obtain ⟨A, hA⟩ := hb 1 one_pos n m B hB
  rw [div_one] at hA
  let S := P.levelSeqDom n m n le_rfl
  have e : SequenceAverages.N0 S = P.levelSize n m 0 :=
    (P.size_eq_N0_levelSeqDom le_rfl).symm.trans (P.chainScales n m).size_eq_nn
  let X := fun z : ℂ ↦ Form1.cast e (PairConcrete.aC S • A z)
  refine havg (m := P.e + m + 1) (k := n + 1) (by omega) X ?_ ?_
    (fun t ↦ P.towerConfig n m (P.chainLandauConfig n m (t • B))) ?_
  · intro z hz
    exact ((Form1.castL e (N := N)).analyticAt _).comp
      ((hA.analyticOnNhd z hz).fun_const_smul (c := PairConcrete.aC S))
  · intro z hz μ x
    obtain ⟨x, rfl⟩ := Site.cast_surjective e x
    have hL : 2 * ((L - 1) / 2) + 1 = L :=
      (P.chainScales n m).L_eq_two_mul_blockRadius_add_one.symm
    have ha : (L : ℝ) ^ (n + 1) * SequenceAverages.a0 S = 1 :=
      mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr P.odd_L.pos.ne'))
    unfold X
    rw [hL, Form1.cast_apply_cast]
    simp only [Pi.smul_apply, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (SequenceAverages.a0_pos S).le, ← mul_assoc, ha, one_mul]
    exact (Form1.norm_apply_le _ μ x).trans ((hA.field_le z hz).trans (min_le_left _ _))
  · filter_upwards [hA.eventually_chainLandauConfig_eq] with t ht
    rw [towerConfig, ht, Config.cast_cast, AverageHolo.moveC_cast]
    exact congrArg₂ _ (Config.cast_one _) rfl

/-- **Finite-volume estimate** of `S-lem:top-taylor` (i) for the logarithm `Φ` of the last
average. The first two derivatives of `Φ` at `0` are bounded in the operator norms of the supremum
norms, uniformly in the level and the torus. For the real wave `B` of any amplitudes
`b ∈ (𝔤^c)^4` this bounds the coefficients `B_{k,1} = DΦ(0)[B]` and
`B_{k,2} = D²Φ(0)[B, B] / 2` of the source, since `‖B‖ ≤ 2 ‖b‖`. -/
theorem eventually_norm_fderiv_chainLevelLogField_top_le [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∃ C : ℝ, 0 ≤ C ∧ ∀ n m : ℕ,
      ‖fderiv ℝ (P.chainLevelLogField n m (n + 1)) 0‖ ≤ C ∧
        ‖fderiv ℝ (fderiv ℝ (P.chainLevelLogField n m (n + 1))) 0‖ ≤ C := by
  filter_upwards [eventually_hasBoundedHolomorphicExtension_logRel_top] with P h
  obtain ⟨ρ, hρ, h⟩ := h
  let M := ‖LieSpace.projL lie‖
  refine ⟨max (M / ρ) (4 * M / ρ ^ 2), by unfold M; positivity, fun n m ↦ ?_⟩
  let Φ := P.chainLevelLogField n m (n + 1)
  have hφ := (isNormingFamily_closedBall_strongDual ℝ
    (Fin 4 × Site (P.levelSize n m (n + 1)) → 𝔤)).comp_left Complex.ofRealCLM (by simp)
  have he : ∀ B, ‖B‖ ≤ 1 →
      ∀ ℓ : closedBall (0 : StrongDual ℝ (Fin 4 × Site (P.levelSize n m (n + 1)) → 𝔤)) 1,
        HasBoundedHolomorphicExtension
          (fun t : ℝ ↦ (Complex.ofRealCLM.comp ℓ.val) (Φ (0 + t • B))) 0 ρ M := by
    intro B hB ℓ
    simp only [zero_add]
    exact hasBoundedHolomorphicExtension_configLog lie (h n m B hB) ℓ.val
      (mem_closedBall_zero_iff.mp ℓ.property)
  have hf : ContDiffAt ℝ 2 Φ 0 :=
    (P.analyticAt_chainLevelLogField le_rfl).contDiffAt
  exact ⟨(norm_fderiv_le_of_hasBoundedHolomorphicExtension hφ hρ he).trans (le_max_left _ _),
    (norm_fderiv_fderiv_le_of_hasBoundedHolomorphicExtension hφ hf hρ he).trans
      (le_max_right _ _)⟩

/-- The case of `S-lem:top-taylor` (i) read by the symbols of the vertices. On every torus the
first and diagonal second derivatives of the top logarithm on the real waves of one direction have
a common supremum bound, uniform in the level, the torus and the external label
(`eventually_norm_fderiv_chainLevelLogField_top_le`). -/
theorem eventually_hasPlaneWaveTaylorBounds_chainLevelLogField_top
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∃ C : ℝ, 0 ≤ C ∧ ∀ n m : ℕ,
      ∀ q : Site ((P.chainScales n m).cellNum (n + 1)),
        HasPlaneWaveTaylorBounds (P.chainLevelLogField n m (n + 1)) q C := by
  filter_upwards [eventually_norm_fderiv_chainLevelLogField_top_le] with P ⟨C, hC, h⟩
  exact ⟨C, hC, fun n m _ ↦ .of_fderiv_le (h n m).1 (h n m).2⟩

/-- The coarse-field part of `S-lem:top-taylor` (i), in the plane-wave coordinates used
by the chain rule. Only the values on one cell, away from zero external momentum, are
needed. The mixed coefficient is obtained by polarising the quadratic estimate. Passing
from the tori to the symbols uses density at each fixed amplitude, as for the vertices.
Existence of Taylor symbols alone gives no uniform bound in the level. -/
theorem eventually_norm_chainLevelLogField_top_le [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ φ₁ φ₁' φ₂,
      HasTaylorCellSymbolsAlong atTop (fun m ↦ P.towerBondChart n m (n + 1) le_rfl)
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m (n + 1)) ↦
          LieSpace.realForm lie) (fun m ↦ P.chainLevelLogField n m (n + 1)) φ₁ φ₁' φ₂ →
      ∀ p, 0 < momentumDist p → ∀ μ ν X,
        ‖φ₁ p ν X‖ ≤ C * ‖X‖ ∧ ‖φ₁' p μ X‖ ≤ C * ‖X‖ ∧ ‖φ₂ p μ ν X‖ ≤ C * ‖X‖ ^ 2 := by
  filter_upwards [eventually_hasPlaneWaveTaylorBounds_chainLevelLogField_top] with P hb
  obtain ⟨C, hC, hb⟩ := hb
  refine ⟨8 * √N * C, by positivity, fun n φ ψ χ hs p hp μ ν X ↦ ?_⟩
  have hk := P.tendsto_chainScales_cellNum n (n + 1)
  have he (m : ℕ) (z : Fin 4 × Site (P.levelSize n m (n + 1)) → 𝔤) :
      ‖(RealForm.pi fun _ ↦ LieSpace.realForm lie).incl z‖ ≤ √N * ‖z‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    rw [RealForm.pi_incl_apply, ← Submodule.norm_coe, LieSpace.coe_realForm_incl_apply]
    exact (LieSpace.norm_val_le _).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm z i) (by positivity))
  have h1 : 2 * (√N * (C * ‖X‖)) ≤ 8 * √N * C * ‖X‖ := by
    linarith only [show 0 ≤ √N * C * ‖X‖ by positivity]
  refine ⟨IsTorusSymbolAlong.norm_le_of_eventually_norm_le (hs.symbol₁ ν X) hk
      (by positivity) ?_ hp,
    IsTorusSymbolAlong.norm_le_of_eventually_norm_le (hs.symbol₁' μ X) hk
      (by positivity) ?_ hp,
    IsTorusSymbolAlong.norm_le_of_eventually_norm_le (hs.symbol₂ μ ν X) hk
      (by positivity) ?_ hp⟩
  · exact .of_forall fun m q _ ↦ ((hb n m q).norm_complexFieldDeriv_le (he m)
      (by positivity) (ν := ν) (Or.inl rfl) X).trans h1
  · exact .of_forall fun m q _ ↦ ((hb n m q).norm_complexFieldDeriv_le (he m)
      (by positivity) (ν := μ) (Or.inr rfl) X).trans h1
  · refine .of_forall fun m q _ ↦ ?_
    have h := P.analyticAt_chainLevelLogField (n := n) (m := m) le_rfl
    exact ((hb n m q).norm_complexFieldDeriv₂_le h.contDiffAt (he m)
      (by positivity) μ ν X).trans_eq (by ring)

end ZeroCouplingSetting

end CoreLean.WilsonLoop
