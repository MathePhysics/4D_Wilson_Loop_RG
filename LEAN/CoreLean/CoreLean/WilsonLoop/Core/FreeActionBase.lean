module

public import CoreLean.WilsonLoop.Core.BoxActionCritical
public import CoreLean.WilsonLoop.Core.FreeHessianBase
public import CoreLean.WilsonLoop.Core.FreeDataAction

/-!
# The least action is differentiable at a base of the background field

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) uses in Claim A of the proof of
`prop:wilson-terms` that the least action `V ↦ A_Z(U_{n,Z}(V))` of `prop:free-data` is a smooth
function near the background `V^r_Λ` of the box.  `prop:free-data` gives this with the numbers of
`lem:data-action`, which are thresholds for `M₁` and `M_c`.  Here it is proved from
`thm:background-field` alone: if the data of `V` and a continuation `U₀` of `U_{n,Z}(V)` are a base
of the background field of the minimal sequence of `Z`, then `U_{n,Z}(e^{iB}V)` has the action of
`e^{ia₀𝓗(B̂)}U₀`, which is holomorphic in `B`.

## Main statements

* `CoreLean.WilsonLoop.CubeSystem.IsFreeDataRegion.isFreeActionDifferentiableAt`.

## References

* Core, `prop:free-data`, `thm:background-field`(ii), (iii), `prop:wilson-terms` (Claim A).
-/

@[expose] public section

open Finset Filter

open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup GaugeGroup.LieSpace RetainedVariational SequenceIndex

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {C : CubeSystem}
  {P : CubeTestParams C G} {𝔱 : TransportRule G C.toScales} {n : ℕ} {hn : n ≤ C.k}
  {Z Λ : Finset (Site C.size)} {V : GField G (C.cellNum n)}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The least action is differentiable at a base of the background field** (Core,
`prop:free-data`, `thm:background-field`(ii), (iii)): let `Z` be a region of `prop:free-data` with
the hypotheses of `thm:minimiser`, `V` a field whose plaquettes in `Z` are at most `ε < a^v_1`, and
`(M^•(V), U₀)` a base of the background field of the minimal sequence of `Z`.  Then `U_{n,Z}` is
defined at `e^{iB}V` for small `B` with values in `𝔤`, and `B ↦ A_Z(U_{n,Z}(e^{iB}V))` is
differentiable at `0`. -/
theorem CubeSystem.IsFreeDataRegion.isFreeActionDifferentiableAt (hR : C.IsFreeDataRegion n hn Z Λ)
    {B₃ : ℝ} (H : (P.freeSeq n hn Z).MinimiserHyp P.hr Z P.hG P.a₀v P.a₁v B₃) {ε : ℝ}
    (hV : C.PlaqSmallOn n hn Z ε V) (hε : ε < P.a₁v) {U₀ : GField G C.size} {ρ B₆ : ℝ}
    (h : (P.freeSeq n hn Z).IsSupportBackgroundBase P.hG Z P.a₀v (cubeData C P.hr n hn V) U₀ ρ B₆)
    (hρ : 0 < ρ) : P.IsFreeActionDifferentiableAt 𝔱 n hn Z V := by
  set D := P.freeSeq n hn Z with hD
  set V₀ := cubeData C P.hr n hn V with hV₀
  -- the exponent on the bonds of `T^{(n)}`
  let v : (Fin 4 × Site (C.cellNum n) → LieSpace P.hG) → Fin 4 × Site (C.cellNum n) → Mat :=
    fun B b ↦ LieSpace.val (B b)
  have hv₀ : v 0 = 0 := funext fun _ ↦ map_zero LieSpace.val
  have hv : DifferentiableAt ℝ v 0 := differentiableAt_pi.2 fun b ↦
    ((LinearMap.toContinuousLinearMap (LieSpace.val (hG := P.hG))).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 × Site (C.cellNum n) ↦
        LieSpace P.hG) b)).differentiableAt
  have hexp (B : Fin 4 × Site (C.cellNum n) → LieSpace P.hG) (b : Fin 4 × Site (C.cellNum n)) :
      (expField P.hG V B b.1 b.2 : GLN) = expU (Complex.I • v B b) * V b.1 b.2 := by
    rw [expField_apply, Subgroup.coe_mul, LieSpace.coe_expChart]
  have hmem {B : Fin 4 × Site (C.cellNum n) → LieSpace P.hG} {t : ℝ} (hB : ‖v B‖ ≤ t) :
      v B ∈ rowPolydisc G _ t := ⟨fun b ↦ LieSpace.val_mem _, hB⟩
  have hsmall {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ B in 𝓝 0, ‖v B‖ < δ :=
    hv.continuousAt.norm.eventually_lt_const (by simpa only [hv₀, norm_zero] using hδ)
  have hdef : ∀ᶠ B in 𝓝 0, P.IsFreeDefined 𝔱 n hn Z (expField P.hG V B) := by
    filter_upwards [hsmall (δ := (P.a₁v - ε) / 4) (by linarith)] with B hB
    exact hR.isFreeDefined_of_plaqSmallOn H.toMinimiserUniquenessHyp
      (hV.of_expU (hmem hB.le) (hexp B)) (by linarith)
  refine ⟨hdef, ?_⟩
  -- the action of `e^{ia₀𝓗(B̂)}U₀`
  obtain ⟨T, -, hT⟩ := h.hasFDerivAt_complexAxialForm hρ
  have h₀ : D.complexAxialForm P.hG Z V₀ U₀ ρ B₆ (retainedBackgroundMovedData (V₀.toLayer D) 0) =
      0 := by
    have : retainedBackgroundMovedData (V₀.toLayer D) 0 = V₀.toLayer D := by
      funext c
      simp [retainedBackgroundMovedData]
    rw [this, DomainSeq.complexAxialForm_base h]
  have hΨ : DifferentiableAt ℂ (fun β ↦ plaquetteActionOn Z 1 (expMul ((C.spacing 0 : ℝ) : ℂ)
      (D.complexAxialForm P.hG Z V₀ U₀ ρ B₆ (retainedBackgroundMovedData (V₀.toLayer D) β))
        U₀.toConfig)) 0 := by
    have h₁ := (analyticAt_plaquetteActionOn_expMul Z 1 ((C.spacing 0 : ℝ) : ℂ) U₀.toConfig
      (0 : Form1 N C.size)).differentiableAt
    rw [← h₀] at h₁
    exact DifferentiableAt.comp
      (g := fun X ↦ plaquetteActionOn Z 1 (expMul ((C.spacing 0 : ℝ) : ℂ) X U₀.toConfig))
      (f := fun β ↦ D.complexAxialForm P.hG Z V₀ U₀ ρ B₆
        (retainedBackgroundMovedData (V₀.toLayer D) β)) 0 h₁ hT.differentiableAt
  have hℓ : DifferentiableAt ℝ (fun B ↦ D.straightRows n hn (v B)) 0 :=
    ((D.straightRows n hn).restrictScalars ℝ).differentiableAt.comp 0 hv
  have hΨ' := (hΨ.restrictScalars ℝ)
  rw [← map_zero (D.straightRows n hn), ← hv₀] at hΨ'
  refine (Complex.reCLM.differentiableAt.comp 0 (hΨ'.comp 0 hℓ)).congr_of_eventuallyEq ?_
  filter_upwards [hdef, hsmall hρ, hsmall (δ := 1 / 4) (by norm_num),
    hsmall (Real.log_pos one_lt_two)] with B hd h₁ h₂ h₃
  have hΩ : D.Ω (n + 1) = ∅ := P.freeSeq_Ω_succ n hn Z
  have hle := D.norm_straightRows_le n hn (v B)
  have hmoved := retainedBackgroundMovedData_straightRows (hn := hn) P.hr hΩ (hexp B)
  have hrows : D.dataRows (cubeData C P.hr n hn (expField P.hG V B)) V₀ =
      D.straightRows n hn (v B) := by
    rw [← DomainSeq.layerRows_toLayer, ← hmoved,
      DomainSeq.layerRows_retainedBackgroundMovedData (hle.trans_lt h₃)]
  obtain ⟨U, hU, hUval, -⟩ := h.exists_isMinimal_complexAxialMinimiser P.hr H.two_mul_L_le
    H.a₀v_nonneg H.a₀v_le H.hasCollar (V := cubeData C P.hr n hn (expField P.hG V B))
    (hrows ▸ DomainSeq.straightRows_mem_rowPolydisc (hmem h₁.le)) fun c ↦ by
      have hc := ((norm_le_pi_norm (D.straightRows n hn (v B)) c).trans hle).trans h₂.le
      rw [← hmoved, retainedBackgroundMovedData, mul_inv_cancel_right]
      linarith [norm_expU_I_smul_sub_one_le_two_mul (hc.trans (by norm_num))]
  have hmin := (CubeTestParams.freeMinimiser_spec hd).1
  have e : P.freeAction 𝔱 n hn Z (expField P.hG V B) = U.action :=
    le_antisymm (hmin.2 hU.1) (hU.2 hmin.1)
  rw [e]
  refine (Complex.ofReal_re _).symm.trans (congrArg Complex.re ?_)
  rw [DomainSeq.ofReal_action_eq_complexAxialForm hUval, ← hmoved]
  rfl

end CoreLean.WilsonLoop
