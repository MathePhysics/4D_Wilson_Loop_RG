module

public import CoreLean.RetainedUnitForm
public import CoreLean.RemCubicGen
public import CoreLean.RemGauge
public import Mathlib.Tactic.Monotonicity.Lemmas
public import CoreLean.VW4d1
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

@[expose] public section

/-! # `𝐆 − ½𝐆^{(2)}` vanishes to the third order

`def:fluctuation-remainder`, `𝐆₃ = 𝐆 − ½𝐆^{(2)}`, and the proof of `lem:remainder-local`(i): "`𝐆₃` vanishes to the
third order". Per block and point: with `W(B) = (e^{iB}V)(y, x)V(y, x)⁻¹` (the quotient of the transports, `W(0) = id`),
`a(W) = 1 − tr re W = −½tr((W − id)(id − W⁻¹))`, a bilinear expression in two maps which vanish at `0` and have the
same derivative `W'(0) = iB̃(y, x)` there (`B̃ = (1/i)·(Log ∘ W)'(0)`, `Log'(id) = id`, and the derivative of the
inverse at `id` is `−·`). So by `bilin_derivs` the second derivative of `a(W(Φ))` at `0`, for any map `Φ` with
`Φ(0) = 0`, is `(v, u) ↦ −½tr((iB̃Φ'v)(iB̃Φ'u) + (iB̃Φ'u)(iB̃Φ'v))`, which is that of `½tr(B̃Φ'·)²`; the difference
vanishes to the third order.
* `aTerm_eq_bilin`, `gauge_pair_cubic`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace RemainderLocal

open RelativeAverage AverageHolo RetainedUnit WalkLocal BlockPaths

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The bilinear form `(X, Y) ↦ tr(XY)`. -/
def trBil : Mat →L[ℂ] Mat →L[ℂ] ℂ :=
  (ContinuousLinearMap.compL ℂ Mat Mat ℂ (ntrL (N := N))).comp (ContinuousLinearMap.mul ℂ Mat)

lemma trBil_apply (X Y : Mat) : trBil X Y = ntr (X * Y) := by
  simp [trBil, ntrL_apply]

/-- **`a(W) = −½tr((W − id)(id − W⁻¹))`.** -/
lemma aTerm_eq_bilin (W : GLN) :
    aTerm W = (-(1 / 2) : ℂ) * ntr (((W : Mat) - 1) * (1 - ((W⁻¹ : GLN) : Mat))) := by
  have hWW : (W : Mat) * ((W⁻¹ : GLN) : Mat) = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have e : ((W : Mat) - 1) * (1 - ((W⁻¹ : GLN) : Mat)) = (W : Mat) + ((W⁻¹ : GLN) : Mat) - 1 - 1 := by
    simp only [sub_mul, mul_sub, hWW, mul_one, one_mul]
    abel
  have h1 : ntr (1 : Mat) = 1 := by
    simp only [ntr, Matrix.trace_one, Fintype.card_fin]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne N))
  rw [e, aTerm, reW, ntr_sub, ntr_sub, ntr_smul, h1]
  ring

variable {n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The term of the gauge-fixing function at `(y, x)` minus its part of the second order vanishes to the third
order**: for a map `Φ` holomorphic near `0` with `Φ(0) = 0`, and good transports from `y` at `V`,
`p ↦ a(W(Φ(p))) − ½tr(B̃Φ'(0)p)²` vanishes to the third order at `0` and is twice differentiable there. -/
theorem gauge_pair_cubic {V : Config N n} {y : Site n} {h : ℕ} (hg : GoodAt V y h) (x : Pts h)
    {Φ : E → Form1 N n} (hΦ : ContDiffAt ℂ 2 Φ 0) (hΦ0 : Φ 0 = 0) :
    RetainedPotentialCubic (fun p => aTerm (trans (moveC V (Φ p)) y h x * (trans V y h x)⁻¹) -
        1 / 2 * ntr (Btil V y h x (fderiv ℂ Φ 0 p) * Btil V y h x (fderiv ℂ Φ 0 p))) ∧
      ContDiffAt ℂ 2 (fun p => aTerm (trans (moveC V (Φ p)) y h x * (trans V y h x)⁻¹) -
        1 / 2 * ntr (Btil V y h x (fderiv ℂ Φ 0 p) * Btil V y h x (fderiv ℂ Φ 0 p))) 0 := by
  set u := trans V y h x
  set T : Form1 N n → Mat := fun B => ((trans (moveC V B) y h x : GLN) : Mat)
  have hT : AnalyticAt ℂ T 0 := trans_moveC_analyticAt (B₀ := 0) (by rw [AverageHolo.moveC_zero]; exact hg) x
  have hT0 : T 0 = (u : Mat) := by simp only [T, AverageHolo.moveC_zero, u]
  set T' := fderiv ℂ T 0
  have hTd : HasFDerivAt T T' 0 := hT.differentiableAt.hasFDerivAt
  -- the two maps of `a(W) = −½tr(P·Q)`
  set P : Form1 N n → Mat := fun B => T B * ((u⁻¹ : GLN) : Mat) - 1
  set Q : Form1 N n → Mat := fun B => 1 - (u : Mat) * Ring.inverse (T B)
  have hinv : ∀ B, Ring.inverse (T B) = (((trans (moveC V B) y h x)⁻¹ : GLN) : Mat) := fun B => Ring.inverse_unit _
  have haW : ∀ B, aTerm (trans (moveC V B) y h x * u⁻¹) = (-(1 / 2 : ℂ)) • trBil (P B) (Q B) := fun B => by
    have e1 : ((trans (moveC V B) y h x * u⁻¹ : GLN) : Mat) = T B * ((u⁻¹ : GLN) : Mat) := Units.val_mul _ _
    have e2 : (((trans (moveC V B) y h x * u⁻¹)⁻¹ : GLN) : Mat) = (u : Mat) * Ring.inverse (T B) := by
      rw [hinv, _root_.mul_inv_rev, inv_inv, Units.val_mul]
    rw [aTerm_eq_bilin, smul_eq_mul, trBil_apply, e1, e2]
  have hPa : AnalyticAt ℂ P 0 := (hT.mul analyticAt_const).sub analyticAt_const
  have hQa : AnalyticAt ℂ Q 0 := by
    have : AnalyticAt ℂ (fun B => Ring.inverse (T B)) 0 := by
      have := inv_analyticAt (W := fun B => trans (moveC V B) y h x) hT
      simpa only [hinv] using this
    exact analyticAt_const.sub (analyticAt_const.mul this)
  have hP0 : P 0 = 0 := by
    simp only [P, hT0, ← Units.val_mul, mul_inv_cancel, Units.val_one, sub_self]
  have hQ0 : Q 0 = 0 := by
    simp only [Q, hT0, Ring.inverse_unit, ← Units.val_mul, mul_inv_cancel, Units.val_one, sub_self]
  -- the derivatives of `P`, `Q` at `0` agree and are `iB̃`
  set M' : Form1 N n →L[ℂ] Mat := ((ContinuousLinearMap.mul ℂ Mat).flip ((u⁻¹ : GLN) : Mat)).comp T'
  have hPd : HasFDerivAt P M' 0 := (hTd.mul_const' _).sub_const 1
  have hQd : HasFDerivAt Q M' 0 := by
    have hI : HasFDerivAt (Ring.inverse : Mat → Mat) (-ContinuousLinearMap.mulLeftRight ℂ Mat
        ((u⁻¹ : GLN) : Mat) ((u⁻¹ : GLN) : Mat)) (T 0) := by
      rw [hT0]; exact hasFDerivAt_ringInverse u
    have hc := ((hI.comp 0 hTd).const_mul (u : Mat)).const_sub 1
    refine hc.congr_fderiv ?_
    ext w : 1
    simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
      ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.mulLeftRight_apply, smul_eq_mul,
      mul_neg, neg_neg, M', ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']
    rw [← mul_assoc, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  have hBt : Btil V y h x = (1 / Complex.I : ℂ) • M' := by
    have hM : HasFDerivAt (fun B => T B * ((u⁻¹ : GLN) : Mat)) M' 0 := hTd.mul_const' _
    have hM1 : T 0 * ((u⁻¹ : GLN) : Mat) = 1 := by
      rw [hT0, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hL : HasFDerivAt (LogM (N := N)) (ContinuousLinearMap.id ℂ Mat) (T 0 * ((u⁻¹ : GLN) : Mat)) := by
      rw [hM1]; exact hasFDerivAt_LogM_one
    have hc := ((hL.comp 0 hM).const_smul (1 / Complex.I : ℂ))
    have e : (fun B : Form1 N n => (1 / Complex.I : ℂ) • LogM ((RelativeAverage.trans (moveC V B) y h x *
        (RelativeAverage.trans V y h x)⁻¹ : GLN) : Mat)) =
        (1 / Complex.I : ℂ) • (LogM ∘ fun B => T B * ((u⁻¹ : GLN) : Mat)) := by
      funext B; simp only [Pi.smul_apply, Function.comp_apply, Units.val_mul, T, u]
    unfold Btil
    rw [e, hc.fderiv]
    ext w : 1
    simp
  have hM'B : M' = Complex.I • Btil V y h x := by
    rw [hBt, smul_smul, show (Complex.I * (1 / Complex.I) : ℂ) = 1 by field_simp, one_smul]
  -- the two parts and their derivatives
  set Φ' := fderiv ℂ Φ 0
  set R : E →L[ℂ] Mat := (Btil V y h x).comp Φ'
  have hPa' : ContDiffAt ℂ 2 P (Φ 0) := by rw [hΦ0]; exact hPa.contDiffAt
  have hQa' : ContDiffAt ℂ 2 Q (Φ 0) := by rw [hΦ0]; exact hQa.contDiffAt
  have hPΦ : ContDiffAt ℂ 2 (P ∘ Φ) 0 := hPa'.comp 0 hΦ
  have hQΦ : ContDiffAt ℂ 2 (Q ∘ Φ) 0 := hQa'.comp 0 hΦ
  have hΦd : HasFDerivAt Φ Φ' 0 := (hΦ.differentiableAt (by norm_num)).hasFDerivAt
  have hPd' : HasFDerivAt P M' (Φ 0) := by rw [hΦ0]; exact hPd
  have hQd' : HasFDerivAt Q M' (Φ 0) := by rw [hΦ0]; exact hQd
  have hPΦ' : fderiv ℂ (P ∘ Φ) 0 = M'.comp Φ' := (hPd'.comp 0 hΦd).fderiv
  have hQΦ' : fderiv ℂ (Q ∘ Φ) 0 = M'.comp Φ' := (hQd'.comp 0 hΦd).fderiv
  obtain ⟨h1a, h1b, h1c⟩ := bilin_derivs (trBil (N := N)) hPΦ hQΦ (by simp [hΦ0, hP0]) (by simp [hΦ0, hQ0])
  obtain ⟨h2a, h2b, h2c⟩ := bilin_derivs (trBil (N := N)) (P := R) (Q := R) R.contDiff.contDiffAt
    R.contDiff.contDiffAt (map_zero R) (map_zero R)
  set f₁ : E → ℂ := fun p => trBil ((P ∘ Φ) p) ((Q ∘ Φ) p)
  set f₂ : E → ℂ := fun p => trBil (R p) (R p)
  have hfun : (fun p => aTerm (trans (moveC V (Φ p)) y h x * (trans V y h x)⁻¹) -
      1 / 2 * ntr (Btil V y h x (fderiv ℂ Φ 0 p) * Btil V y h x (fderiv ℂ Φ 0 p))) =
      fun p => (-(1 / 2 : ℂ)) * f₁ p + (-(1 / 2 : ℂ)) * f₂ p := by
    funext p
    rw [haW, smul_eq_mul]
    simp only [f₁, f₂, R, Function.comp_apply, ContinuousLinearMap.coe_comp', trBil_apply, Φ']
    ring
  have hf₁ : ContDiffAt ℂ 2 f₁ 0 := ((trBil (N := N)).contDiff.contDiffAt.comp 0 hPΦ).clm_apply hQΦ
  have hf₂ : ContDiffAt ℂ 2 f₂ 0 :=
    ((trBil (N := N)).contDiff.contDiffAt.comp 0 R.contDiff.contDiffAt).clm_apply R.contDiff.contDiffAt
  rw [hfun]
  refine ⟨?_, (contDiffAt_const.mul hf₁).add (contDiffAt_const.mul hf₂)⟩
  -- the sum: values, first and second derivatives
  have hd₁ : ∀ᶠ p in 𝓝 (0 : E), DifferentiableAt ℂ f₁ p :=
    (hf₁.eventually (by simp)).mono fun p hp => hp.differentiableAt (by norm_num)
  have hd₂ : ∀ᶠ p in 𝓝 (0 : E), DifferentiableAt ℂ f₂ p :=
    (hf₂.eventually (by simp)).mono fun p hp => hp.differentiableAt (by norm_num)
  have hEq : fderiv ℂ (fun p => (-(1 / 2 : ℂ)) * f₁ p + (-(1 / 2 : ℂ)) * f₂ p) =ᶠ[𝓝 0]
      fun p => (-(1 / 2 : ℂ)) • fderiv ℂ f₁ p + (-(1 / 2 : ℂ)) • fderiv ℂ f₂ p := by
    filter_upwards [hd₁, hd₂] with p hp₁ hp₂
    rw [fderiv_fun_add (hp₁.const_mul _) (hp₂.const_mul _), fderiv_const_mul hp₁, fderiv_const_mul hp₂]
  have hD₁ : DifferentiableAt ℂ (fderiv ℂ f₁) 0 :=
    (hf₁.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hD₂ : DifferentiableAt ℂ (fderiv ℂ f₂) 0 :=
    (hf₂.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · show (-(1 / 2 : ℂ)) * f₁ 0 + (-(1 / 2 : ℂ)) * f₂ 0 = 0
    simp only [f₁, f₂, Function.comp_apply, hΦ0, hP0, hQ0, map_zero, ContinuousLinearMap.zero_apply, mul_zero,
      add_zero]
  · rw [hEq.eq_of_nhds, h1b, h2b, smul_zero, add_zero]
  · have hS := (hD₁.hasFDerivAt.const_smul (-(1 / 2 : ℂ))).add (hD₂.hasFDerivAt.const_smul (-(1 / 2 : ℂ)))
    have hS' : HasFDerivAt (fun p => (-(1 / 2 : ℂ)) • fderiv ℂ f₁ p + (-(1 / 2 : ℂ)) • fderiv ℂ f₂ p)
        ((-(1 / 2 : ℂ)) • fderiv ℂ (fderiv ℂ f₁) 0 + (-(1 / 2 : ℂ)) • fderiv ℂ (fderiv ℂ f₂) 0) 0 := hS
    rw [hEq.fderiv_eq, hS'.fderiv]
    ext v w
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply,
      smul_eq_mul]
    rw [h1c, h2c, hPΦ', hQΦ', hM'B, R.fderiv]
    simp only [R, ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.coe_smul', Pi.smul_apply, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
    simp only [trBil_apply, smul_mul_assoc, mul_smul_comm, smul_smul, ntr_smul, Complex.I_mul_I, Complex.I_sq]
    ring_nf
    rw [Complex.I_sq]
    ring

end RemainderLocal
end CoreLean
