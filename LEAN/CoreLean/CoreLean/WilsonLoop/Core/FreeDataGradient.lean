module

public import CoreLean.WilsonLoop.Core.BondVariation
public import CoreLean.WilsonLoop.Core.FreeDataAction
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContDiff.Differentiable
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.CriticalPointFamily
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.PolydiscBounds

/-!
# The least action on the fields of the box

Core `prop:free-data`, "The gradient" and "The second derivative": the least action near `V^e`, as a
function of a field on `𝖻_Λ \ 𝗀_Λ` in Euclidean coordinates and of a field on the outer bonds,
satisfies the hypotheses of the theorem on families of critical points
(`RealForm.IsCoerciveHolomorphic`).

## Main definitions

* `Scales.freeBonds`: the bonds of `𝖻_Λ` which are not in `𝗀_Λ`.
* `CubeTestParams.boxVariation`: the variation `x + y` for `x` on these bonds and `y` on the outer
  bonds.

## Main statements

* `CubeTestParams.IsFreeDataAction.norm_partialDual_le`: the gradient.
* `CubeTestParams.IsFreeDataAction.isCoerciveHolomorphic`: the hypotheses hold, given the lower
  bound of `lem:free-hessian` for the second derivative.

## References

Core, `prop:free-data`, "The gradient", "The second derivative"; `lem:data-action`(ii);
`lem:free-hessian`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup GaugeGroup.LieSpace RetainedVariational

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The bonds on which the critical field is sought** (Core `prop:free-data`, the space `𝖲`): the
bonds of `𝖻_Λ` which are not in `𝗀_Λ`. -/
def Scales.freeBonds (S : Scales) (n : ℕ) (hn : n ≤ S.k) (Λ : Finset (Site S.size)) :
    Finset (Fin 4 × Site (S.cellNum n)) :=
  S.bondsMeeting n hn Λ \ S.entryBonds n hn Λ

variable [NeZero N] [CompactSpace G.carrier] {C : CubeSystem} {P : CubeTestParams C G}
  {𝔱 : TransportRule G C.toScales} {n : ℕ} {hn : n ≤ C.k} {Z Λ : Finset (Site C.size)} {m R₁ : ℕ}
  {V : GField G (C.cellNum n)} {α r Cg κ ρ : ℝ}
  {Φ : (Fin 4 × Site (C.cellNum n) → Matrix (Fin N) (Fin N) ℂ) → ℂ}

variable (P n hn Z Λ) in
/-- The variation `x + y` of the field, for `x` on the bonds of the box in `ℓ²` coordinates and `y`
on the outer bonds. -/
abbrev CubeTestParams.boxVariation :
    (bondForm P.hG (C.freeBonds n hn Λ)).WithInner ×
      (C.outerBonds n hn Z Λ → G.lieCSubmodule P.hG) →L[ℂ]
        (Fin 4 × Site (C.cellNum n) → Matrix (Fin N) (Fin N) ℂ) :=
  glueLieC P.hG (C.freeBonds n hn Λ) (C.outerBonds n hn Z Λ)

namespace CubeTestParams.IsFreeDataAction

omit [CompactSpace G.carrier] in
/-- The variations of norm `ρ` lie in the polydisc of `Φ`. -/
private theorem boxVariation_mem {p} (hp : Real.sqrt (2 * N) * ‖p‖ ≤ r) :
    P.boxVariation n hn Z Λ p ∈ rowPolydiscC G _ r :=
  ⟨glueLieC_mem_lieC p, (norm_glueLieC_le p).trans hp⟩

/-- The derivative in the fields of the box is that of `Φ`. -/
theorem partialDual_comp_boxVariation (h : P.IsFreeDataAction 𝔱 n hn Z Λ m R₁ V α r Cg Φ) {p}
    (hp : Real.sqrt (2 * N) * ‖p‖ ≤ r) (v : (bondForm P.hG (C.freeBonds n hn Λ)).WithInner) :
    RealForm.partialDual (Φ ∘ P.boxVariation n hn Z Λ) p v =
      fderiv ℂ Φ (P.boxVariation n hn Z Λ p) (P.boxVariation n hn Z Λ (v, 0)) := by
  rw [RealForm.partialDual_apply, fderiv_comp p
    (h.analytic _ (boxVariation_mem hp)).differentiableAt
    (P.boxVariation n hn Z Λ).differentiableAt, (P.boxVariation n hn Z Λ).fderiv]
  rfl

/-- **The gradient on the fields of the box** (Core `prop:free-data`, "The gradient"): in `ℓ²`
coordinates it is at most `C_G (α + √(2N) ‖(x, y)‖) √(2N #𝖻)`, by the bound for a single bond and
the Cauchy-Schwarz inequality. -/
theorem norm_partialDual_le (h : P.IsFreeDataAction 𝔱 n hn Z Λ m R₁ V α r Cg Φ) (hCg : 0 ≤ Cg)
    (hα : 0 ≤ α) {p} (hp : Real.sqrt (2 * N) * ‖p‖ ≤ r) :
    ‖RealForm.partialDual (Φ ∘ P.boxVariation n hn Z Λ) p‖ ≤
      Cg * (α + Real.sqrt (2 * N) * ‖p‖) *
        (Real.sqrt #(C.bondsMeeting n hn Λ) * Real.sqrt (2 * N)) := by
  let J := P.boxVariation n hn Z Λ
  have hJ : J p ∈ rowPolydiscC G _ r := boxVariation_mem hp
  let c := Cg * (α + Real.sqrt (2 * N) * ‖p‖)
  have hc : 0 ≤ c := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [h.partialDual_comp_boxVariation hp]
  change ‖fderiv ℂ Φ (J p) (J (v, 0))‖ ≤ _
  have hzero (b) (hb : b ∉ C.freeBonds n hn Λ) : J (v, 0) b = 0 := by
    by_cases hb' : b ∈ C.outerBonds n hn Z Λ
    · exact glueLieC_of_mem_right hb hb'
    · exact glueLieC_of_notMem hb hb'
  -- the bound for a single bond
  have hsingle (b : Fin 4 × Site (C.cellNum n)) :
      ‖fderiv ℂ Φ (J p) (Pi.single b (J (v, 0) b))‖ ≤ c * ‖J (v, 0) b‖ := by
    by_cases hb : b ∈ C.freeBonds n hn Λ
    · refine (h.gradient _ hJ b (mem_sdiff.1 hb).1 _ (fun b' ↦ ?_)
        fun b' hb' ↦ Pi.single_eq_of_ne hb' _).trans ?_
      · by_cases e : b' = b
        · subst e
          rw [Pi.single_eq_same]
          exact glueLieC_mem_lieC _ _
        · rw [Pi.single_eq_of_ne e]
          exact Submodule.zero_mem (G.lieCSubmodule P.hG)
      · rw [Pi.single_eq_same]
        change _ ≤ Cg * (α + Real.sqrt (2 * N) * ‖p‖) * _
        gcongr
        exact norm_glueLieC_le p
    · rw [hzero b hb, Pi.single_zero, map_zero, norm_zero, norm_zero, mul_zero]
  have hsum : ∑ b, ‖J (v, 0) b‖ = ∑ b : C.freeBonds n hn Λ, ‖(v.ofInner b : Mat)‖ := by
    rw [← sum_subset (subset_univ (C.freeBonds n hn Λ)) fun b _ hb ↦ by rw [hzero b hb, norm_zero],
      ← sum_attach]
    exact sum_congr rfl fun b _ ↦ congrArg norm (glueLieC_of_mem b.2)
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ : C.freeBonds n hn Λ ↦ 1)
    fun b ↦ ‖(v.ofInner b : Mat)‖
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul,
    mul_one] at hcs
  calc _ ≤ ∑ b, c * ‖J (v, 0) b‖ := ContinuousLinearMap.norm_apply_le_sum_of_single hsingle
    _ ≤ c * (Real.sqrt #(C.freeBonds n hn Λ) * Real.sqrt (2 * N * ‖v‖ ^ 2)) := by
      rw [← mul_sum, hsum]
      gcongr
      refine hcs.trans ?_
      gcongr
      exact sum_sq_norm_ofInner_le v
    _ ≤ c * (Real.sqrt #(C.bondsMeeting n hn Λ) * (Real.sqrt (2 * N) * ‖v‖)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg v)]
      gcongr
      exact sdiff_subset
    _ = _ := by ring

/-- **The least action on the fields of the box is holomorphic, real and coercive** (Core
`prop:free-data`, "The gradient", "The second derivative"), if the second derivative of
`lem:free-hessian` is at least `κ ‖δ‖²`. -/
theorem isCoerciveHolomorphic (h : P.IsFreeDataAction 𝔱 n hn Z Λ m R₁ V α r Cg Φ) (hCg : 0 ≤ Cg)
    (hα : 0 ≤ α) (hρ₀ : 0 ≤ ρ) (hρ : Real.sqrt (2 * N) * ρ ≤ r)
    (hκ : ∀ δ : Fin 4 × Site (C.cellNum n) → LieSpace P.hG,
      (∀ b, δ b ≠ 0 → b ∈ C.bondsMeeting n hn Λ) → (∀ b ∈ C.entryBonds n hn Λ, δ b = 0) →
      κ * ∑ b, ‖δ b‖ ^ 2 ≤ (P.freeHessian 𝔱 n hn Z m R₁ V δ).re) :
    (bondForm P.hG (C.freeBonds n hn Λ)).IsCoerciveHolomorphic {y | ∀ c, (y c : Mat) ∈ G.lie}
      (Φ ∘ P.boxVariation n hn Z Λ) ρ
      (Cg * (α + Real.sqrt (2 * N) * ρ) *
        (Real.sqrt #(C.bondsMeeting n hn Λ) * Real.sqrt (2 * N))) κ := by
  have hball {p : (bondForm P.hG (C.freeBonds n hn Λ)).WithInner ×
      (C.outerBonds n hn Z Λ → G.lieCSubmodule P.hG)} (hp : p ∈ Metric.ball 0 ρ) :
      Real.sqrt (2 * N) * ‖p‖ ≤ r :=
    (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hp).le (Real.sqrt_nonneg _)).trans hρ
  refine ⟨fun p hp ↦ (h.analytic _ (boxVariation_mem (hball hp))).comp
    ((P.boxVariation n hn Z Λ).analyticAt p), fun p hp ↦ ?_, fun a y hy hp ↦ ?_, fun a ↦ ?_⟩
  · refine (h.norm_partialDual_le hCg hα (hball hp)).trans ?_
    have := (mem_ball_zero_iff.1 hp).le
    gcongr
  · have hB : ∀ b, P.boxVariation n hn Z Λ ((bondForm P.hG _).inclₗᵢ a, y) b ∈ G.lie :=
      glueLieC_mem_lie a hy
    have h₁ := (h.real _ ⟨hB, (boxVariation_mem (hball hp)).2⟩
      (V.move (fun μ x ↦ P.boxVariation n hn Z Λ ((bondForm P.hG _).inclₗᵢ a, y) (μ, x))
        fun μ x ↦ hB (μ, x)) fun b ↦ GField.coe_move_apply ..).2
    exact (congrArg Complex.im h₁).trans (Complex.ofReal_im _)
  · -- the second derivative at `0` in a direction of the box is that of `Φ`
    let J := P.boxVariation n hn Z Λ
    let δ : Fin 4 × Site (C.cellNum n) → LieSpace P.hG := Function.extend Subtype.val a 0
    have hδ (b) (hb : b ∉ C.freeBonds n hn Λ) : δ b = 0 :=
      Function.extend_apply' _ _ _ fun ⟨c, hc⟩ ↦ hb (hc ▸ c.2)
    have hsum : ∑ b, ‖δ b‖ ^ 2 = ‖a‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, ← sum_subset (subset_univ (C.freeBonds n hn Λ)) fun b _ hb ↦ by
        rw [hδ b hb, norm_zero, zero_pow two_ne_zero], ← sum_attach]
      exact sum_congr rfl fun b _ ↦ congrArg (fun X : LieSpace P.hG ↦ ‖X‖ ^ 2)
          (Subtype.val_injective.extend_apply (a : _ → LieSpace P.hG) 0 b)
    have h0 : J 0 ∈ rowPolydiscC G _ r := boxVariation_mem (by
      rw [norm_zero, mul_zero]
      exact (mul_nonneg (Real.sqrt_nonneg _) hρ₀).trans hρ)
    have hJ : J ((bondForm P.hG (C.freeBonds n hn Λ)).inclₗᵢ a,
        (0 : C.outerBonds n hn Z Λ → G.lieCSubmodule P.hG)) = fun b ↦ val (δ b) :=
      glueLieC_inclₗᵢ_zero a
    have hΦ : ContDiffAt ℂ 2 Φ (J 0) := (h.analytic _ h0).contDiffAt
    have hJ₂ : fderiv ℂ (fderiv ℂ J) 0 = 0 := by
      rw [funext fun x ↦ J.fderiv (x := x)]
      exact fderiv_const_apply _
    rw [fderiv_fderiv_comp_apply hΦ J.contDiff.contDiffAt, hJ₂, J.fderiv, hJ, map_zero,
      zero_apply, zero_apply, map_zero, add_zero,
      h.hessian δ fun b hb ↦ hδ b fun hb' ↦ hb (mem_sdiff.1 hb').1, ← hsum]
    exact hκ δ (fun b hb ↦ (mem_sdiff.1 (not_imp_comm.1 (hδ b) hb)).1)
      fun b hb ↦ hδ b fun hb' ↦ (mem_sdiff.1 hb').2 hb

end CubeTestParams.IsFreeDataAction

end CoreLean.WilsonLoop
