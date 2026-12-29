module

public import CoreLean.WilsonLoop.Core.FreeDataAction
public import CoreLean.WilsonLoop.GaugeGroup.LieProductVariation
public import CoreLean.WilsonLoop.GaugeGroup.LogChartContinuity

/-!
# The critical points of the least action near a field

The critical points of `V ↦ A_Z(U_{n,Z}(V))` in Core `prop:free-data` are defined by the variations
`e^{itA} W` with `A` on the bonds which meet the box. Near a field `V` with small plaquettes the
least action is a holomorphic function `Φ` of `B` in `W = e^{iB}V`
(`CubeTestParams.IsFreeDataAction`). Here `W = e^{iB}V` is shown to be critical iff the derivative
of `Φ` at `B` vanishes on the fields of these bonds, since each of them is to first order a
variation `e^{itA}` (`LieSpace.exists_hasDerivAt_psi_smul_left`).

The derivative of `Φ` is continuous, so that the critical `s`-small fields form a closed set as
long as `Φ` exists at the `s`-small fields.

## Main statements

* `GField.eventually_vary_expField`: `e^{itA} e^{iB} V = e^{iΨ(tA, B)} V` for small `t`.
* `CubeTestParams.IsFreeDataAction.hasDerivAt_freeAction_vary`: the derivative of the least action
  along a variation.
* `CubeTestParams.IsFreeDataAction.isCriticalOn_expField_iff`: the critical points.
* `CubeTestParams.isClosed_criticalSmallSet`: the critical small fields form a closed set.

## References

Core, `prop:free-data`(i), `lem:data-action`(i), `lem:product`.
-/

@[expose] public section

open Filter Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup GaugeGroup.LieSpace RetainedVariational

variable {N : ℕ} {G : GaugeGroup N}

namespace GField

variable {m : ℕ} {T : Finset (Fin 4 × Site m)}

/-- A function with values in `𝔤` on the bonds of `T`, continued by `0`. -/
def extendLie (hG : G.LieInput) (A : T → G.lie) : Fin 4 × Site m → LieSpace hG :=
  Function.extend Subtype.val (fun c ↦ LieSpace.mk (A c).1 (A c).2) fun _ ↦ 0

theorem extendLie_of_mem {hG : G.LieInput} (A : T → G.lie) {b : Fin 4 × Site m} (hb : b ∈ T) :
    extendLie hG A b = LieSpace.mk (A ⟨b, hb⟩).1 (A ⟨b, hb⟩).2 :=
  Subtype.val_injective.extend_apply _ _ (⟨b, hb⟩ : T)

theorem extendLie_of_notMem {hG : G.LieInput} (A : T → G.lie) {b : Fin 4 × Site m}
    (hb : b ∉ T) :
    extendLie hG A b = 0 :=
  Function.extend_apply' _ _ _ fun ⟨c, hc⟩ ↦ hb (hc ▸ c.2)

/-- **A variation in exponential coordinates** (Core, `lem:product`): for small `t`,
`e^{itA} e^{iB} V = e^{iΨ(tA, B)} V`, with `A` continued by `0` from the bonds of `T`. -/
theorem eventually_vary_expField (hG : G.LieInput) [NeZero m] (A : T → G.lie)
    {B : Fin 4 × Site m → LieSpace hG} (hB : ∀ b, ‖LieSpace.val (B b)‖ < 1 / 10) (V : GField G m) :
    ∀ᶠ t in 𝓝 (0 : ℝ), vary T A t (expField hG V B) =
      expField hG V fun b ↦ LieSpace.psi hG (t • extendLie hG A b) (B b) := by
  have h (b) : ∀ᶠ t in 𝓝 (0 : ℝ),
      ‖LieSpace.val (t • extendLie hG A b)‖ + ‖LieSpace.val (B b)‖ < 1 / 10 := by
    have : ContinuousAt
        (fun t : ℝ ↦ ‖LieSpace.val (t • extendLie hG A b)‖ + ‖LieSpace.val (B b)‖) 0 :=
      ((LieSpace.continuous_val.comp (continuous_id.smul continuous_const)).norm.add
        continuous_const).continuousAt
    exact this.eventually_lt continuousAt_const (by simpa using hB b)
  filter_upwards [eventually_all.2 h] with t ht
  funext μ x
  rw [expField_apply, expChart_psi (ht (μ, x)), mul_assoc, ← expField_apply]
  by_cases hb : (μ, x) ∈ T
  · rw [vary_of_mem _ _ _ hb]
    congr 1
    refine Subtype.ext ?_
    rw [GaugeGroup.coe_oneParam, coe_expChart, extendLie_of_mem A hb, map_smul, mul_smul]
    rfl
  · rw [vary_of_notMem _ _ _ hb, extendLie_of_notMem A hb, smul_zero, expChart_zero, one_mul]

end GField

variable [CompactSpace G.carrier] [NeZero N] {C : CubeSystem} {P : CubeTestParams C G}
  {𝔱 : TransportRule G C.toScales} {n : ℕ} {hn : n ≤ C.k} {Z Λ : Finset (Site C.size)} {m R₁ : ℕ}
  {V : GField G (C.cellNum n)} {α r Cg s : ℝ}
  {Φ : (Fin 4 × Site (C.cellNum n) → Matrix (Fin N) (Fin N) ℂ) → ℂ}
  {T : Finset (Fin 4 × Site (C.cellNum n))} {B : Fin 4 × Site (C.cellNum n) → LieSpace P.hG}

namespace CubeTestParams

namespace IsFreeDataAction

/-- `Φ(B)` is the increment of the least action from `V` to `e^{iB}V`. -/
theorem freeAction_expField (h : P.IsFreeDataAction 𝔱 n hn Z Λ m R₁ V α r Cg Φ)
    (hB : ‖fun b ↦ val (B b)‖ ≤ r) :
    P.IsFreeDefined 𝔱 n hn Z (expField P.hG V B) ∧
      P.freeAction 𝔱 n hn Z (expField P.hG V B) =
        P.freeAction 𝔱 n hn Z V + (Φ fun b ↦ val (B b)).re := by
  obtain ⟨hd, he⟩ := h.real _ ⟨fun b ↦ LieSpace.val_mem (B b), hB⟩ (expField P.hG V B) fun b ↦ by
    rw [expField_apply, Subgroup.coe_mul, coe_expChart]
  refine ⟨hd, ?_⟩
  rw [he, Complex.ofReal_re, add_sub_cancel]

/-- **The derivative of the least action along a variation** (Core `prop:free-data`(i)): at
`e^{iB}V`, along `e^{itA}`, it is the derivative of `Φ` at `B` in the direction of the derivative of
`Ψ(tA, B)` at `t = 0`. -/
theorem hasDerivAt_freeAction_vary (h : P.IsFreeDataAction 𝔱 n hn Z Λ m R₁ V α r Cg Φ)
    (hB : ‖fun b ↦ val (B b)‖ < r) (hB₁ : ∀ b, ‖val (B b)‖ < 1 / 10) {A : T → G.lie}
    {X : Fin 4 × Site (C.cellNum n) → LieSpace P.hG}
    (hX : ∀ b, HasDerivAt
      (fun t : ℝ ↦ LieSpace.psi P.hG (t • GField.extendLie P.hG A b) (B b)) (X b) 0) :
    HasDerivAt (fun t ↦ P.freeAction 𝔱 n hn Z
        (GField.vary T A t (expField P.hG V B)))
      (fderiv ℂ Φ (fun b ↦ val (B b)) fun b ↦ val (X b)).re 0 := by
  let c : ℝ → Fin 4 × Site (C.cellNum n) → LieSpace P.hG :=
    fun t b ↦ LieSpace.psi P.hG (t • GField.extendLie P.hG A b) (B b)
  have hc₀ : c 0 = B := funext fun b ↦ by
    change LieSpace.psi P.hG ((0 : ℝ) • _) (B b) = B b
    rw [zero_smul, LieSpace.psi_zero_left ((hB₁ b).trans (by norm_num))]
  have hc : HasDerivAt (fun t b ↦ val (c t b)) (fun b ↦ val (X b)) 0 :=
    hasDerivAt_pi.2 fun b ↦ valL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hX b)
  have hΦ : HasFDerivAt Φ (fderiv ℂ Φ fun b ↦ val (B b)) fun b ↦ val (c 0 b) := by
    rw [hc₀]
    exact (h.analytic _ ⟨fun b ↦ lie_subset_lieC (LieSpace.val_mem (B b)), hB.le⟩
      ).differentiableAt.hasFDerivAt
  have hd := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((hΦ.restrictScalars ℝ).comp_hasDerivAt (0 : ℝ) hc)).const_add (P.freeAction 𝔱 n hn Z V)
  refine hd.congr_of_eventuallyEq ?_
  have hr : ∀ᶠ t in 𝓝 (0 : ℝ), ‖fun b ↦ val (c t b)‖ < r :=
    hc.continuousAt.norm.eventually_lt continuousAt_const (by simpa only [hc₀] using hB)
  filter_upwards [hr, GField.eventually_vary_expField P.hG A hB₁ V] with t ht he
  exact (congrArg _ he).trans (h.freeAction_expField ht.le).2

/-- **The critical points in exponential coordinates** (Core `prop:free-data`(i)): `e^{iB}V` is
critical for the variations on `T` iff the derivative of `Φ` at `B` vanishes on the fields on `T`
with values in `𝔤`. -/
theorem isCriticalOn_expField_iff (h : P.IsFreeDataAction 𝔱 n hn Z Λ m R₁ V α r Cg Φ)
    (hB : ‖fun b ↦ val (B b)‖ < r) (hB₁ : ∀ b, ‖val (B b)‖ < 1 / 20) :
    GField.IsCriticalOn T (P.freeAction 𝔱 n hn Z) (expField P.hG V B) ↔
      ∀ X : Fin 4 × Site (C.cellNum n) → LieSpace P.hG, (∀ b ∉ T, X b = 0) →
        (fderiv ℂ Φ (fun b ↦ val (B b)) fun b ↦ val (X b)).re = 0 := by
  have hB₂ (b) : ‖val (B b)‖ < 1 / 10 := (hB₁ b).trans (by norm_num)
  have hconst (A : T → G.lie) {b} (hb : b ∉ T) :
      HasDerivAt (fun t : ℝ ↦ LieSpace.psi P.hG (t • GField.extendLie P.hG A b) (B b)) 0 0 := by
    simp only [GField.extendLie_of_notMem A hb, smul_zero]
    exact hasDerivAt_const _ _
  constructor
  · intro hcrit X hX
    choose A hA using fun c : T ↦ exists_hasDerivAt_psi_smul_left (hB₁ c.1) (X c.1)
    let A' : T → G.lie := fun c ↦ ⟨val (A c), LieSpace.val_mem (A c)⟩
    refine (h.hasDerivAt_freeAction_vary hB hB₂ (A := A') fun b ↦ ?_).unique (hcrit A')
    by_cases hb : b ∈ T
    · rw [GField.extendLie_of_mem A' hb]
      exact hA ⟨b, hb⟩
    · rw [hX b hb]
      exact hconst A' hb
  · intro hcrit A
    have h₁ := h.hasDerivAt_freeAction_vary hB hB₂ (A := A) fun b ↦
      (differentiableAt_psi_smul_left _ ((hB₂ b).trans
        (by linarith [Real.log_two_gt_d9]))).hasDerivAt
    rwa [hcrit _ fun b hb ↦ (hconst A hb).deriv] at h₁

end IsFreeDataAction

/-- **The critical small fields form a closed set** (implicit in Core `prop:free-data`), as long as
the least action near every `s`-small field is a holomorphic function of the variation: its
derivative at the variation is continuous. -/
theorem isClosed_criticalSmallSet (hr : 0 < r)
    (H : ∀ V : GField G (C.cellNum n), C.PlaqSmallOn n hn Z s V →
      ∃ Φ, P.IsFreeDataAction 𝔱 n hn Z Λ m R₁ V α r Cg Φ) :
    IsClosed (P.criticalSmallSet 𝔱 n hn Z Λ s) := by
  refine isClosed_of_closure_subset fun V₀ hV₀ ↦ ?_
  have hsmall : C.PlaqSmallOn n hn Z s V₀ :=
    closure_minimal (fun _ hW ↦ And.left hW) (C.isClosed_setOf_plaqSmallOn n hn Z s) hV₀
  obtain ⟨Φ, h⟩ := H V₀ hsmall
  -- the fields near `V₀` are `e^{iB}V₀` with `B` near `0`
  have hquot (b : Fin 4 × Site (C.cellNum n)) :
      Continuous fun W : GField G (C.cellNum n) ↦ W b.1 b.2 * (V₀ b.1 b.2)⁻¹ := by
    have h₁ : Continuous fun W : GField G (C.cellNum n) ↦ W b.1 b.2 :=
      (_root_.continuous_apply b.2).comp (_root_.continuous_apply b.1)
    exact h₁.mul continuous_const
  have hlog : Tendsto (fun W b ↦ val (logField P.hG V₀ W b)) (𝓝 V₀) (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun b ↦ ?_
    have hc : ContinuousAt (fun W : GField G (C.cellNum n) ↦ val (logField P.hG V₀ W b)) V₀ :=
      continuous_val.continuousAt.comp ((continuousAt_logChart P.hG (by simp)).comp
        (hquot b).continuousAt)
    have e : val (logField P.hG V₀ V₀ b) = 0 := by rw [logField_self, Pi.zero_apply, map_zero]
    exact hc.tendsto.trans_eq (congrArg 𝓝 e)
  have hexp : ∀ᶠ W in 𝓝 V₀, expField P.hG V₀ (logField P.hG V₀ W) = W := by
    have hq (b : Fin 4 × Site (C.cellNum n)) : ∀ᶠ W : GField G (C.cellNum n) in 𝓝 V₀,
        ‖((W b.1 b.2 * (V₀ b.1 b.2)⁻¹ : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) -
          (1 : Matrix (Fin N) (Fin N) ℂ)‖ < P.r := by
      have hc : Continuous fun W : GField G (C.cellNum n) ↦
          ((W b.1 b.2 * (V₀ b.1 b.2)⁻¹ : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) -
            (1 : Matrix (Fin N) (Fin N) ℂ) :=
        (Units.continuous_val.comp (continuous_subtype_val.comp (hquot b))).sub continuous_const
      exact hc.norm.continuousAt.eventually_lt continuousAt_const (by simpa using P.hr.pos)
    filter_upwards [eventually_all.2 hq] with W hW
    exact expField_logField P.hG P.hr fun μ x ↦ (hW (μ, x)).le
  have hr₀ : ∀ᶠ W in 𝓝 V₀, ‖fun b ↦ val (logField P.hG V₀ W b)‖ < min r (1 / 20) :=
    hlog.norm.eventually_lt_const (by rw [norm_zero]; positivity)
  have hzero : (fun b : Fin 4 × Site (C.cellNum n) ↦
      val ((0 : Fin 4 × Site (C.cellNum n) → LieSpace P.hG) b)) = 0 := funext fun _ ↦ map_zero val
  have h0 : ‖fun b : Fin 4 × Site (C.cellNum n) ↦
      val ((0 : Fin 4 × Site (C.cellNum n) → LieSpace P.hG) b)‖ < r := by
    rwa [hzero, norm_zero]
  refine ⟨hsmall, ?_⟩
  rw [← expField_zero P.hG V₀, h.isCriticalOn_expField_iff h0 fun b ↦ by simp]
  intro X hX
  -- the derivative of `Φ` is continuous and vanishes at the critical fields near `V₀`
  have hd : Tendsto (fun W ↦ (fderiv ℂ Φ (fun b ↦ val (logField P.hG V₀ W b))
      fun b ↦ val (X b)).re) (𝓝 V₀) (𝓝 (fderiv ℂ Φ 0 fun b ↦ val (X b)).re) := by
    have hc : ContinuousAt (fderiv ℂ Φ) 0 := (h.analytic.fderiv _
      ⟨fun _ ↦ Submodule.zero_mem (G.lieCSubmodule P.hG), (norm_zero
        (E := Fin 4 × Site (C.cellNum n) → Matrix (Fin N) (Fin N) ℂ)).trans_le hr.le⟩
      ).continuousAt
    exact (Complex.continuous_re.tendsto _).comp
      (((ContinuousLinearMap.apply ℂ ℂ fun b ↦ val (X b)).continuous.tendsto _).comp
        (hc.tendsto.comp hlog))
  rw [hzero]
  refine isClosed_singleton.mem_of_frequently_of_tendsto (s := {(0 : ℝ)}) ?_ hd
  refine ((mem_closure_iff_frequently.1 hV₀).and_eventually (hexp.and hr₀)).mono ?_
  rintro W ⟨hW, he, hn'⟩
  have hW₂ := hW.2
  rw [← he] at hW₂
  exact (h.isCriticalOn_expField_iff (hn'.trans_le (min_le_left _ _)) fun b ↦
    ((norm_le_pi_norm (fun b ↦ val (logField P.hG V₀ W b)) b).trans_lt hn').trans_le
      (min_le_right _ _)).1 hW₂ X hX

end CubeTestParams

end CoreLean.WilsonLoop
