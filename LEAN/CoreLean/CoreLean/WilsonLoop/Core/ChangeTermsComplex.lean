module

public import CoreLean.WilsonLoop.Core.ChangeTerms
public import CoreLean.WilsonLoop.Core.JacobianTerm
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.TraceLogRestrict
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Normed.Module.RCLike.Extend

/-!
# The Jacobian of the change of variables at a complex boundary field

Core, `lem:change-terms`(i), (ii), at a boundary field `h` with values in `𝔤^c`: the derivative of `ψ_b(·; h)` on `𝔤`, extended to a complex linear map of
`𝔤^c`, is `1 + E` with `‖E‖ ≤ C ‖h‖/ϑ`, and `𝗃_b(A', h) = tr log (1 + E)` is holomorphic in `h`.

## Main definitions

* `boundaryDefect g ϑ 𝖳 b X h`: the complex linear map `E` of the matrices.
* `complexJacobianTerm hG g ϑ 𝖳 b X h`: `𝗃_b(X, h) = tr log (1 + E|_{𝔤^c})`.

## Main statements

* `hasFDerivAt_boundaryShift_complex`: `1 + E` on `𝔤` is the derivative of `X ↦ g⁻¹ Ψ(g X, -ω_b(X) h)`.
* `boundaryDefect_mem_lieC`, `exists_norm_boundaryDefect_le`: `E` maps `𝔤^c` into itself, with the norm `C ‖h‖/ϑ`.
* `exists_norm_complexJacobianTerm_le`: the bound `eq:change-jacobian`; `exp_complexJacobianTerm`: `e^{𝗃_b} = det (1 + E)`.
* `differentiableOn_complexJacobianTerm`: the holomorphy in `h`.
* `complexJacobianTerm_val`: at a boundary field with values in `𝔤` it is the real number `boundaryJacobianTerm`.
* `complexJacobianTerm_Ad`: `𝗃_b(Ad_w X, Ad_w h) = 𝗃_b(X, h)` for `w ∈ G`.

## References

* Core, `lem:change-terms` and its proof, `def:boundary-field`(iv), `lem:product`.
-/

@[expose] public section

open Filter Topology Module
open scoped Matrix.Norms.L2Operator ComplexStarModule

noncomputable section

namespace CoreLean

namespace WilsonLoop

open GaugeGroup GaugeGroup.LieSpace

universe u

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {β : Type*}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The derivative of `Ψ` -/

/-- `Ψ` on the pairs of matrices. -/
def psiPair (w : Mat × Mat) : Mat := CoreLean.psi w.1 w.2

theorem analyticAt_psiPair {p q : Mat} (hp : ‖p‖ < 1 / 32) (hq : ‖q‖ < 1 / 32) : AnalyticAt ℂ (psiPair (N := N)) (p, q) :=
  analyticOnNhd_psi (p, q) (by
    have := log_two_gt_eighth
    show ‖p‖ + ‖q‖ < Real.log 2
    linarith only [this, hp, hq])

/-- The derivative of `Ψ` along a line. -/
theorem hasDerivAt_psiPair_line {p q : Mat} (hp : ‖p‖ < 1 / 32) (hq : ‖q‖ < 1 / 32) (Z Y : Mat) :
    HasDerivAt (fun t : ℝ => psiPair (p + t • Z, q + t • Y)) (fderiv ℂ psiPair (p, q) (Z, Y)) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => (p + t • Z, q + t • Y)) (Z, Y) 0 := by
    have h2 : ∀ a b : Mat, HasDerivAt (fun t : ℝ => a + t • b) b 0 := fun a b => by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a
    exact (h2 p Z).prodMk (h2 q Y)
  have h3 : HasFDerivAt (psiPair (N := N)) ((fderiv ℂ psiPair (p, q)).restrictScalars ℝ) (p + (0 : ℝ) • Z, q + (0 : ℝ) • Y) := by
    rw [zero_smul, zero_smul, add_zero, add_zero]
    exact (analyticAt_psiPair hp hq).differentiableAt.hasFDerivAt.restrictScalars ℝ
  exact h3.comp_hasDerivAt (0 : ℝ) h1

/-- **The derivative of `Ψ` is near the sum** (Core, `eq:product-lipschitz`): `‖DΨ(p, q)(Z, Y) - Z - Y‖ ≤ 256 (‖q‖ ‖Z‖ + ‖p‖ ‖Y‖)`. -/
theorem norm_fderiv_psiPair_sub_le {p q : Mat} (hp : ‖p‖ < 1 / 32) (hq : ‖q‖ < 1 / 32) (Z Y : Mat) :
    ‖fderiv ℂ psiPair (p, q) (Z, Y) - Z - Y‖ ≤ 256 * (‖q‖ * ‖Z‖ + ‖p‖ * ‖Y‖) := by
  have hl : ∀ a b : Mat, Continuous fun t : ℝ => ‖a + t • b‖ := fun a b => by fun_prop
  have hlt : ∀ {a : Mat} (b : Mat), ‖a‖ < 1 / 32 → ∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖a + t • b‖ ≤ 1 / 32 := fun {a} b ha =>
    (((hl a b).continuousAt.eventually_lt_const (by show ‖a + (0 : ℝ) • b‖ < 1 / 32; rwa [zero_smul, add_zero])).filter_mono nhdsWithin_le_nhds).mono fun _ h => le_of_lt h
  have h1 : Tendsto (fun t : ℝ => slope (fun t : ℝ => psiPair (p + t • Z, q + t • Y)) 0 t - Z - Y) (𝓝[≠] 0)
      (𝓝 (fderiv ℂ psiPair (p, q) (Z, Y) - Z - Y)) := ((hasDerivAt_psiPair_line hp hq Z Y).tendsto_slope.sub_const Z).sub_const Y
  have h2 : Tendsto (fun t : ℝ => 256 * (‖q + t • Y‖ * ‖Z‖ + ‖p‖ * ‖Y‖)) (𝓝[≠] 0) (𝓝 (256 * (‖q‖ * ‖Z‖ + ‖p‖ * ‖Y‖))) := by
    have h3 : Continuous fun t : ℝ => 256 * (‖q + t • Y‖ * ‖Z‖ + ‖p‖ * ‖Y‖) := by fun_prop
    simpa using (h3.tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto h1.norm h2 ?_
  filter_upwards [hlt Z hp, hlt Y hq, self_mem_nhdsWithin] with t htp htq ht0
  have ht : 0 < |t| := abs_pos.2 ht0
  have h3 := psi_lipschitz hp.le hq.le htp htq
  rw [add_sub_cancel_left, add_sub_cancel_left, norm_smul, norm_smul, Real.norm_eq_abs] at h3
  have h4 : slope (fun t : ℝ => psiPair (p + t • Z, q + t • Y)) 0 t - Z - Y =
      t⁻¹ • (CoreLean.psi (p + t • Z) (q + t • Y) - CoreLean.psi p q - t • Z - t • Y) := by
    rw [slope_def_module, sub_zero, zero_smul, zero_smul, add_zero, add_zero, smul_sub _ _ (t • Y), smul_sub _ _ (t • Z), smul_smul, smul_smul,
      inv_mul_cancel₀ ht0, one_smul, one_smul]
    rfl
  rw [h4, norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_le_iff₀ ht]
  exact h3.trans (le_of_eq (by ring))

/-- The derivative of `Ψ` at points of `𝔤^c` maps `𝔤^c × 𝔤^c` into `𝔤^c`. -/
theorem fderiv_psiPair_mem_lieC (hG : G.LieInput) {p q : Mat} (hp : ‖p‖ < 1 / 32) (hq : ‖q‖ < 1 / 32) (hp' : p ∈ G.lieC) (hq' : q ∈ G.lieC) {Z Y : Mat}
    (hZ : Z ∈ G.lieC) (hY : Y ∈ G.lieC) : fderiv ℂ psiPair (p, q) (Z, Y) ∈ G.lieC := by
  have hcl : IsClosed (lieCReal hG : Set Mat) := Submodule.isClosed_of_finiteDimensional _
  have hlt : ∀ {a : Mat} (b : Mat), ‖a‖ < 1 / 32 → ∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖a + t • b‖ < 1 / 32 := fun {a} b ha =>
    ((by fun_prop : Continuous fun t : ℝ => ‖a + t • b‖).continuousAt.eventually_lt_const (by show ‖a + (0 : ℝ) • b‖ < 1 / 32; rwa [zero_smul, add_zero])).filter_mono nhdsWithin_le_nhds
  have hline : ∀ {a b : Mat}, a ∈ G.lieC → b ∈ G.lieC → ∀ t : ℝ, a + t • b ∈ lieCReal hG := fun ha hb t =>
    (lieCReal hG).add_mem ha ((lieCReal hG).smul_mem t hb)
  refine hcl.mem_of_tendsto (hasDerivAt_psiPair_line hp hq Z Y).tendsto_slope ?_
  filter_upwards [hlt Z hp, hlt Y hq] with t htp htq
  rw [slope_def_module]
  refine (lieCReal hG).smul_mem _ ((lieCReal hG).sub_mem (psi_mem hG (hline hp' hZ t) (hline hq' hY t) (by linarith only [htp, htq])) ?_)
  exact psi_mem hG (hline hp' hZ 0) (hline hq' hY 0) (by rw [zero_smul, zero_smul, add_zero, add_zero]; linarith only [hp, hq])

/-! ### The map `E` -/

variable (g ϑ : ℝ) (Tb : Set β) (b : β) (X : LieSpace hG) (h : Matrix (Fin N) (Fin N) ℂ)

/-- The derivative of the weight `ω_b` at `X`, extended to a complex linear functional of the matrices. -/
def boundaryWeightDeriv : Mat →L[ℂ] ℂ :=
  StrongDual.extendRCLike (𝕜 := ℂ) (LinearMap.toContinuousLinearMap
    ((fderiv ℝ (fun X : LieSpace hG => boundaryWeight g ϑ Tb b X) X : LieSpace hG →ₗ[ℝ] ℝ) ∘ₗ LieSpace.proj hG ∘ₗ
      (selfAdjoint.submodule ℝ Mat).subtype ∘ₗ (realPart : Mat →ₗ[ℝ] selfAdjoint Mat)))

/-- **The map `E`** (Core, the proof of `lem:change-terms`(i)): `E Z = D₁Ψ Z - Z - g⁻¹ Dω_b(X)(Z) D₂Ψ h`, with the derivatives of `Ψ` at
`(g X, -ω_b(X) h)`. On `𝔤` it is `Dψ_b(X; h) - 1`. -/
def boundaryDefect : Mat →L[ℂ] Mat :=
  fderiv ℂ psiPair (g • val X, -(boundaryWeight g ϑ Tb b X • h)) ∘L ContinuousLinearMap.inl ℂ Mat Mat - 1 -
    ((g⁻¹ : ℝ) : ℂ) • (boundaryWeightDeriv g ϑ Tb b X).smulRight
      (fderiv ℂ psiPair (g • val X, -(boundaryWeight g ϑ Tb b X • h)) (0, h))

variable {g ϑ Tb b X h}

theorem boundaryDefect_apply (Z : Mat) : boundaryDefect g ϑ Tb b X h Z =
    fderiv ℂ psiPair (g • val X, -(boundaryWeight g ϑ Tb b X • h)) (Z, 0) - Z -
      ((g⁻¹ : ℝ) : ℂ) • boundaryWeightDeriv g ϑ Tb b X Z • fderiv ℂ psiPair (g • val X, -(boundaryWeight g ϑ Tb b X • h)) (0, h) :=
  rfl

theorem boundaryWeightDeriv_apply (Z : Mat) : boundaryWeightDeriv g ϑ Tb b X Z =
    (fderiv ℝ (fun X : LieSpace hG => boundaryWeight g ϑ Tb b X) X (LieSpace.proj hG (ℜ Z)) : ℂ) +
      Complex.I * (fderiv ℝ (fun X : LieSpace hG => boundaryWeight g ϑ Tb b X) X (LieSpace.proj hG (ℑ Z)) : ℂ) := by
  have h1 : boundaryWeightDeriv g ϑ Tb b X Z =
      (fderiv ℝ (fun X : LieSpace hG => boundaryWeight g ϑ Tb b X) X (LieSpace.proj hG (ℜ Z)) : ℂ) -
        Complex.I * (fderiv ℝ (fun X : LieSpace hG => boundaryWeight g ϑ Tb b X) X (LieSpace.proj hG (ℜ (Complex.I • Z))) : ℂ) := rfl
  rw [h1, realPart_I_smul, NegMemClass.coe_neg, map_neg, map_neg, Complex.ofReal_neg, mul_neg, sub_neg_eq_add]

/-- On `𝔤` the functional is the derivative of the weight. -/
theorem boundaryWeightDeriv_val (Y : LieSpace hG) : boundaryWeightDeriv g ϑ Tb b X (val Y) =
    (fderiv ℝ (fun X : LieSpace hG => boundaryWeight g ϑ Tb b X) X Y : ℂ) := by
  have h1 : IsSelfAdjoint (val Y) := LieSpace.isHermitian_val Y
  rw [boundaryWeightDeriv_apply, h1.coe_realPart, h1.imaginaryPart, ZeroMemClass.coe_zero, map_zero, map_zero, proj_val, Complex.ofReal_zero, mul_zero,
    add_zero]

/-- The arguments of `Ψ` are small. -/
theorem norm_smul_val_lt (hg : 0 < g) (hX : g * ‖val X‖ < 1 / 64) : ‖g • val X‖ < 1 / 64 := by
  rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hg]

theorem norm_weight_smul_le : ‖-(boundaryWeight g ϑ Tb b X • h)‖ ≤ ‖h‖ := by
  rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (boundaryWeight_nonneg _ _ _ _ _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (boundaryWeight_le_one _ _ _ _ _)

/-- **The derivative of `ψ_b(·; h)`** at a boundary field `h` with complex values is `1 + E` on `𝔤`. -/
theorem hasFDerivAt_boundaryShift_complex (hg : 0 < g) (hX : g * ‖val X‖ < 1 / 64) (hh : ‖h‖ < 1 / 32) :
    HasFDerivAt (fun X : LieSpace hG => g⁻¹ • CoreLean.psi (g • val X) (-(boundaryWeight g ϑ Tb b X • h)))
      ((1 + boundaryDefect g ϑ Tb b X h).restrictScalars ℝ ∘L valL) X := by
  set ω' := fderiv ℝ (fun X : LieSpace hG => boundaryWeight g ϑ Tb b X) X with hω'
  have h1 : HasFDerivAt (fun X : LieSpace hG => (g • val X, -(boundaryWeight g ϑ Tb b X • h))) ((g • valL).prod (-(ω'.smulRight h))) X :=
    (((valL (hG := hG)).hasFDerivAt.const_smul g)).prodMk (((differentiableAt_boundaryWeight X).hasFDerivAt.smul_const h).neg)
  have h2 := ((analyticAt_psiPair ((norm_smul_val_lt hg hX).trans (by norm_num)) (norm_weight_smul_le.trans_lt hh)).differentiableAt.hasFDerivAt.restrictScalars
    ℝ).comp X h1
  refine (h2.const_smul g⁻¹).congr_fderiv ?_
  ext1 Y
  set P := fderiv ℂ psiPair (g • val X, -(boundaryWeight g ϑ Tb b X • h)) with hP
  show g⁻¹ • P (g • val Y, -(ω' Y • h)) = val Y + boundaryDefect g ϑ Tb b X h (val Y)
  have h3 : ((g • val Y, -(ω' Y • h)) : Mat × Mat) = (g : ℂ) • (val Y, 0) - (ω' Y : ℂ) • (0, h) := by
    refine Prod.ext ?_ ?_
    · show g • val Y = (g : ℂ) • val Y - (ω' Y : ℂ) • (0 : Mat)
      rw [smul_zero, sub_zero, Complex.coe_smul]
    · show -(ω' Y • h) = (g : ℂ) • (0 : Mat) - (ω' Y : ℂ) • h
      rw [smul_zero, zero_sub, Complex.coe_smul]
  rw [h3, map_sub, map_smul, map_smul, boundaryDefect_apply, boundaryWeightDeriv_val, ← hP, ← Complex.coe_smul g⁻¹, smul_sub, smul_smul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hg.ne', Complex.ofReal_one, one_smul]
  abel

/-- `E` maps `𝔤^c` into itself. -/
theorem boundaryDefect_mem_lieC (hg : 0 < g) (hX : g * ‖val X‖ < 1 / 64) (hh : ‖h‖ < 1 / 32) (hh' : h ∈ G.lieC) {Z : Mat} (hZ : Z ∈ G.lieC) :
    boundaryDefect g ϑ Tb b X h Z ∈ G.lieC := by
  have hXC : val X ∈ G.lieC := lie_subset_lieC (LieSpace.val_mem X)
  have h1 : g • val X ∈ G.lieC := (lieCReal hG).smul_mem g hXC
  have h2 : -(boundaryWeight g ϑ Tb b X • h) ∈ G.lieC := (lieCReal hG).neg_mem ((lieCReal hG).smul_mem _ hh')
  have hp : ‖g • val X‖ < 1 / 32 := (norm_smul_val_lt hg hX).trans (by norm_num)
  have hq := (norm_weight_smul_le (g := g) (ϑ := ϑ) (Tb := Tb) (b := b) (X := X) (h := h)).trans_lt hh
  have h0 : (0 : Mat) ∈ G.lieC := (G.lieCSubmodule hG).zero_mem
  rw [boundaryDefect_apply]
  exact (G.lieCSubmodule hG).sub_mem ((G.lieCSubmodule hG).sub_mem (fderiv_psiPair_mem_lieC hG hp hq h1 h2 hZ h0) hZ)
    ((G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).smul_mem _ (fderiv_psiPair_mem_lieC hG hp hq h1 h2 h0 hh')))

/-- **The norm of `E` on `𝔤^c`** (Core, the proof of `lem:change-terms`(i)) is at most `C ‖h‖/ϑ`, with an absolute constant `C`. -/
theorem exists_norm_boundaryDefect_le : ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {β : Type u} {g ϑ : ℝ} {Tb : Set β} {b : β}
    {X : LieSpace hG} {h : Matrix (Fin N) (Fin N) ℂ}, 0 < g → 0 < ϑ → ϑ ≤ 1 / 64 → ‖h‖ ≤ ϑ → g * ‖val X‖ < 1 / 64 →
      ∀ Z ∈ G.lieC, ‖boundaryDefect g ϑ Tb b X h Z‖ ≤ C * ‖h‖ / ϑ * ‖Z‖ := by
  obtain ⟨K, hK, hKw⟩ := exists_hasDerivAt_boundaryWeight.{u}
  refine ⟨10 * K + 4, by positivity, fun {N G hG β g ϑ Tb b X h} hg hϑ hϑ' hh hX Z hZ => ?_⟩
  have hp := norm_smul_val_lt hg hX
  have hq := norm_weight_smul_le (g := g) (ϑ := ϑ) (Tb := Tb) (b := b) (X := X) (h := h)
  have hp' : ‖g • val X‖ < 1 / 32 := hp.trans (by norm_num)
  have hq' : ‖-(boundaryWeight g ϑ Tb b X • h)‖ < 1 / 32 := (hq.trans (hh.trans hϑ')).trans_lt (by norm_num)
  have hh0 := norm_nonneg h
  have hZ0 := norm_nonneg Z
  -- the derivative of the weight
  have hω : ∀ Y : LieSpace hG, |fderiv ℝ (fun X : LieSpace hG => boundaryWeight g ϑ Tb b X) X Y| ≤ K * (g * ‖val Y‖ / ϑ) := fun Y => by
    obtain ⟨d, hd, hdb⟩ := hKw (Tb := Tb) (b := b) X Y hg hϑ
    have h1 : HasDerivAt (fun t : ℝ => X + t • Y) Y 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Y).const_add X
    have h2 : HasFDerivAt (fun X : LieSpace hG => boundaryWeight g ϑ Tb b X) (fderiv ℝ (fun X : LieSpace hG => boundaryWeight g ϑ Tb b X) X)
        (X + (0 : ℝ) • Y) := by rw [zero_smul, add_zero]; exact (differentiableAt_boundaryWeight X).hasFDerivAt
    have h3 : HasDerivAt (fun t : ℝ => boundaryWeight g ϑ Tb b (X + t • Y)) (fderiv ℝ (fun X : LieSpace hG => boundaryWeight g ϑ Tb b X) X Y) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := fun X : LieSpace hG => boundaryWeight g ϑ Tb b X) (f := fun t : ℝ => X + t • Y) (0 : ℝ) h2 h1
    rwa [h3.unique hd]
  obtain ⟨hZ1, hZ2⟩ := mem_lieC_iff.1 hZ
  have hℓ : ‖boundaryWeightDeriv g ϑ Tb b X Z‖ ≤ 2 * K * (g * ‖Z‖ / ϑ) := by
    have h1 : ∀ {A : Matrix (Fin N) (Fin N) ℂ}, A ∈ G.lie → ‖A‖ ≤ ‖Z‖ → |fderiv ℝ (fun X : LieSpace hG => boundaryWeight g ϑ Tb b X) X (LieSpace.proj hG A)| ≤ K * (g * ‖Z‖ / ϑ) :=
      fun {A} hA hAZ => (hω _).trans (by
        rw [proj_eq_mk hA, val_mk]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hAZ hg.le) hϑ.le) hK.le)
    rw [boundaryWeightDeriv_apply]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith only [h1 hZ1 (realPart.norm_le Z), h1 hZ2 (imaginaryPart.norm_le Z)]
  -- the derivatives of `Ψ`
  have h1 := norm_fderiv_psiPair_sub_le hp' hq' Z 0
  have h2 := norm_fderiv_psiPair_sub_le hp' hq' 0 h
  rw [sub_zero, norm_zero, mul_zero, add_zero] at h1
  rw [sub_zero, norm_zero, mul_zero, zero_add] at h2
  set P := fderiv ℂ psiPair (g • val X, -(boundaryWeight g ϑ Tb b X • h)) with hP
  have h3 : ‖P (0, h)‖ ≤ 5 * ‖h‖ := by
    have h4 : ‖P (0, h)‖ ≤ ‖P (0, h) - h‖ + ‖h‖ := norm_le_norm_sub_add _ _
    have h5 : ‖g • val X‖ * ‖h‖ ≤ 1 / 64 * ‖h‖ := mul_le_mul_of_nonneg_right hp.le hh0
    linarith only [h2, h4, h5]
  have h4 : ‖P (Z, 0) - Z‖ ≤ 4 * ‖h‖ / ϑ * ‖Z‖ := by
    refine h1.trans ?_
    have h5 : 256 * ‖h‖ ≤ 4 * ‖h‖ / ϑ := by
      rw [le_div_iff₀ hϑ]
      have h6 : ‖h‖ * ϑ ≤ ‖h‖ * (1 / 64) := mul_le_mul_of_nonneg_left hϑ' hh0
      linarith only [h6]
    have h6 : ‖-(boundaryWeight g ϑ Tb b X • h)‖ * ‖Z‖ ≤ ‖h‖ * ‖Z‖ := mul_le_mul_of_nonneg_right hq hZ0
    have h7 := mul_le_mul_of_nonneg_right h5 hZ0
    linarith only [h6, h7]
  have h5 : ‖((g⁻¹ : ℝ) : ℂ) • boundaryWeightDeriv g ϑ Tb b X Z • P (0, h)‖ ≤ 10 * K * ‖h‖ / ϑ * ‖Z‖ := by
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hg)]
    calc g⁻¹ * (‖boundaryWeightDeriv g ϑ Tb b X Z‖ * ‖P (0, h)‖) ≤ g⁻¹ * (2 * K * (g * ‖Z‖ / ϑ) * (5 * ‖h‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hℓ h3 (norm_nonneg _) (by positivity)) (inv_pos.2 hg).le
      _ = 10 * K * ‖h‖ / ϑ * ‖Z‖ := by field_simp; ring
  rw [boundaryDefect_apply, ← hP]
  refine (norm_sub_le _ _).trans ((add_le_add h4 h5).trans (le_of_eq ?_))
  ring

/-! ### The term `𝗃_b(A', h)` -/

variable (g ϑ Tb b X h) in
open scoped Classical in
/-- The map `E` as a linear map of `𝔤^c`: the restriction of `boundaryDefect` where it maps `𝔤^c` into itself, and `0` otherwise. -/
def boundaryDefectMap : Module.End ℂ (G.lieCSubmodule hG) :=
  if h' : Set.MapsTo (boundaryDefect g ϑ Tb b X h) G.lieC G.lieC then
    (boundaryDefect g ϑ Tb b X h : Mat →ₗ[ℂ] Mat).restrict (p := G.lieCSubmodule hG) (q := G.lieCSubmodule hG) h'
  else 0

theorem coe_boundaryDefectMap_apply (hg : 0 < g) (hX : g * ‖val X‖ < 1 / 64) (hh : ‖h‖ < 1 / 32) (hh' : h ∈ G.lieC) (Z : G.lieCSubmodule hG) :
    (boundaryDefectMap g ϑ Tb b X h Z : Mat) = boundaryDefect g ϑ Tb b X h Z := by
  have h1 : Set.MapsTo (boundaryDefect g ϑ Tb b X h) G.lieC G.lieC := fun _ hZ => boundaryDefect_mem_lieC hg hX hh hh' hZ
  rw [boundaryDefectMap, dite_eq_left h1]
  rfl

variable (g ϑ Tb b X h) in
/-- **The term `𝗃_b(A', h)` of the Jacobian at a complex boundary field** (Core, `lem:change-terms`(i)): `tr log (1 + E)` on `𝔤^c`, with the logarithm given
by its series, where `1 + E` is the complex linear extension of the derivative of `ψ_b(·; h)` at `X`. -/
def complexJacobianTerm : ℂ := (boundaryDefectMap g ϑ Tb b X h).traceLogOneAdd

/-- **The bound `eq:change-jacobian` and `det Dψ_b = e^{𝗃_b}`** (Core, `lem:change-terms`(i)), at a boundary field with values in `𝔤^c` with `C ‖h‖ ≤ ϑ`. -/
theorem exists_norm_complexJacobianTerm_le : ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {β : Type u} {g ϑ : ℝ} {Tb : Set β} {b : β}
    {X : LieSpace hG} {h : Matrix (Fin N) (Fin N) ℂ}, 0 < g → 0 < ϑ → ϑ ≤ 1 / 64 → C * ‖h‖ ≤ ϑ → h ∈ G.lieC → g * ‖val X‖ < 1 / 64 →
      (∀ Z ∈ G.lieC, ‖boundaryDefect g ϑ Tb b X h Z‖ ≤ 1 / 2 * ‖Z‖) ∧
      ‖complexJacobianTerm g ϑ Tb b X h‖ ≤ C * finrank ℝ (LieSpace hG) * ‖h‖ / ϑ ∧
      NormedSpace.exp (complexJacobianTerm g ϑ Tb b X h) = LinearMap.det (1 + boundaryDefectMap g ϑ Tb b X h) := by
  obtain ⟨C, hC, H⟩ := exists_norm_boundaryDefect_le.{u}
  refine ⟨2 * C + 1, by positivity, fun {N G hG β g ϑ Tb b X h} hg hϑ hϑ' hh hh' hX => ?_⟩
  have h0 := norm_nonneg h
  have hCh : 0 ≤ C * ‖h‖ := mul_nonneg hC.le h0
  have h1 : ‖h‖ ≤ ϑ := by linarith only [hh, hCh]
  have h2 : C * ‖h‖ / ϑ ≤ 1 / 2 := by rw [div_le_iff₀ hϑ]; linarith only [hh, h0]
  have h3 : 0 ≤ C * ‖h‖ / ϑ := div_nonneg hCh hϑ.le
  have hE := H (Tb := Tb) (b := b) (hG := hG) hg hϑ hϑ' h1 hX
  have hM : ∀ Z : G.lieCSubmodule hG, ‖(G.lieCSubmodule hG).subtype (boundaryDefectMap g ϑ Tb b X h Z)‖ ≤ C * ‖h‖ / ϑ * ‖(G.lieCSubmodule hG).subtype Z‖ :=
    fun Z => by
      show ‖(boundaryDefectMap g ϑ Tb b X h Z : Matrix (Fin N) (Fin N) ℂ)‖ ≤ _ * ‖(Z : Matrix (Fin N) (Fin N) ℂ)‖
      rw [coe_boundaryDefectMap_apply hg hX ((h1.trans hϑ').trans_lt (by norm_num)) hh']
      exact hE Z Z.2
  refine ⟨fun Z hZ => (hE Z hZ).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)), ?_, ?_⟩
  · refine (LinearMap.norm_traceLogOneAdd_le _ Subtype.val_injective h3 (h2.trans_lt (by norm_num)) hM).trans ?_
    rw [finrank_lieCSubmodule hG]
    have h4 : C * ‖h‖ / ϑ / (1 - C * ‖h‖ / ϑ) ≤ 2 * (C * ‖h‖ / ϑ) := by
      rw [div_le_iff₀ (by linarith only [h2])]
      have h5 : C * ‖h‖ / ϑ * (C * ‖h‖ / ϑ) ≤ C * ‖h‖ / ϑ * (1 / 2) := mul_le_mul_of_nonneg_left h2 h3
      linarith only [h5]
    have h6 : (0 : ℝ) ≤ finrank ℝ (LieSpace hG) := Nat.cast_nonneg _
    have h7 : (0 : ℝ) ≤ finrank ℝ (LieSpace hG) * (‖h‖ / ϑ) := mul_nonneg h6 (div_nonneg h0 hϑ.le)
    calc _ ≤ (finrank ℝ (LieSpace hG) : ℝ) * (2 * (C * ‖h‖ / ϑ)) := mul_le_mul_of_nonneg_left h4 h6
      _ = 2 * C * (finrank ℝ (LieSpace hG) * (‖h‖ / ϑ)) := by ring
      _ ≤ (2 * C + 1) * (finrank ℝ (LieSpace hG) * (‖h‖ / ϑ)) := mul_le_mul_of_nonneg_right (by linarith only) h7
      _ = _ := by ring
  · exact LinearMap.exp_traceLogOneAdd_of_norm_comp_le Subtype.val_injective _ (h2.trans_lt (by norm_num)) hM

/-- **`𝗃_b(A', h)` is holomorphic in `h`** (Core, `lem:change-terms`(i)), along every holomorphic family of boundary fields with values in `𝔤^c`. -/
theorem differentiableOn_complexJacobianTerm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {h : E → Mat} {s : Set E} (hd : DifferentiableOn ℂ h s)
    (hg : 0 < g) (hX : g * ‖val X‖ < 1 / 64) (hh : ∀ p ∈ s, ‖h p‖ < 1 / 32) (hh' : ∀ p ∈ s, h p ∈ G.lieC)
    (hE : ∀ p ∈ s, ∀ Z ∈ G.lieC, ‖boundaryDefect g ϑ Tb b X (h p) Z‖ ≤ 1 / 2 * ‖Z‖) :
    DifferentiableOn ℂ (fun p => complexJacobianTerm g ϑ Tb b X (h p)) s := by
  have h1 : DifferentiableOn ℂ (fun p => fderiv ℂ psiPair (g • val X, -(boundaryWeight g ϑ Tb b X • h p))) s := fun p hp => by
    have h2 : DifferentiableAt ℂ (fun w : Mat × Mat => fderiv ℂ psiPair w) (g • val X, -(boundaryWeight g ϑ Tb b X • h p)) :=
      (analyticAt_psiPair ((norm_smul_val_lt hg hX).trans (by norm_num)) (norm_weight_smul_le.trans_lt (hh p hp))).fderiv.differentiableAt
    have h3 : DifferentiableWithinAt ℂ (fun p => (g • val X, -(boundaryWeight g ϑ Tb b X • h p))) s p :=
      (differentiableWithinAt_const _).prodMk (((hd p hp).const_smul (boundaryWeight g ϑ Tb b X)).neg)
    exact h2.comp_differentiableWithinAt p h3
  have h4 : DifferentiableOn ℂ (fun p => boundaryDefect g ϑ Tb b X (h p)) s := by
    refine ((h1.clm_comp (differentiableOn_const _)).sub_const 1).sub (DifferentiableOn.fun_const_smul ?_ _)
    exact (ContinuousLinearMap.smulRightL ℂ Mat Mat (boundaryWeightDeriv g ϑ Tb b X)).differentiable.comp_differentiableOn
      (h1.clm_apply ((differentiableOn_const (0 : Mat)).prodMk hd))
  exact h4.traceLogOneAdd_restrict (R := fun p => boundaryDefectMap g ϑ Tb b X (h p))
    (fun p hp Z => coe_boundaryDefectMap_apply hg hX (hh p hp) (hh' p hp) Z) fun p hp => ⟨1 / 2, by norm_num, fun Z => hE p hp Z Z.2⟩

/-- `𝗃_b` vanishes at `h = 0`. -/
theorem complexJacobianTerm_zero (hg : 0 < g) (hϑ : 0 < ϑ) (hϑ' : ϑ ≤ 1 / 64) (hX : g * ‖val X‖ < 1 / 64) : complexJacobianTerm g ϑ Tb b X 0 = 0 := by
  obtain ⟨C, -, H⟩ := exists_norm_complexJacobianTerm_le
  have h1 := (H (Tb := Tb) (b := b) (hG := hG) (X := X) (h := 0) hg hϑ hϑ' (by simpa using hϑ.le) (G.lieCSubmodule hG).zero_mem hX).2.1
  simpa using h1

/-- **`𝗃_b` vanishes below the threshold** (Core, `lem:change-terms`(i)): at a bond `b ∈ 𝖳` with `g ρ(X) < (4/3)ϑ` the weight `ω_b` vanishes near `X`. -/
theorem complexJacobianTerm_of_mem_of_mul_boundaryRho_lt (hg : 0 < g) (hϑ : 0 < ϑ) (hb : b ∈ Tb) (hX : g * ‖val X‖ < 1 / 64)
    (hρ : g * boundaryRho hG X < 4 / 3 * ϑ) : complexJacobianTerm g ϑ Tb b X h = 0 := by
  have hU : IsOpen {Y : LieSpace hG | g * boundaryRho hG Y < 4 / 3 * ϑ} := isOpen_lt (continuous_const.mul continuous_boundaryRho) continuous_const
  have h1 : (fun X : LieSpace hG => boundaryWeight g ϑ Tb b X) =ᶠ[𝓝 X] fun _ => 0 :=
    Filter.eventually_of_mem (hU.mem_nhds hρ) fun Y hY => boundaryWeight_eq_zero hϑ hb (le_of_lt hY)
  have h2 : boundaryDefect g ϑ Tb b X h = 0 := by
    ext1 Z
    have h3 := norm_fderiv_psiPair_sub_le ((norm_smul_val_lt hg hX).trans (by norm_num)) (by rw [norm_zero]; norm_num : ‖(0 : Mat)‖ < 1 / 32) Z 0
    rw [sub_zero, norm_zero, zero_mul, mul_zero, add_zero, mul_zero, norm_le_zero_iff] at h3
    have h4 : boundaryWeightDeriv g ϑ Tb b X Z = 0 := by
      rw [boundaryWeightDeriv_apply, h1.fderiv_eq]
      simp
    rw [boundaryDefect_apply, h1.eq_of_nhds, zero_smul, neg_zero, h3, h4, zero_smul, smul_zero, sub_zero]
    rfl
  have h3 : boundaryDefectMap g ϑ Tb b X h = 0 := by
    have h4 : Set.MapsTo (boundaryDefect g ϑ Tb b X h) G.lieC G.lieC := fun _ _ => by rw [h2]; exact (G.lieCSubmodule hG).zero_mem
    rw [boundaryDefectMap, dite_eq_left h4]
    refine LinearMap.ext fun Z => Subtype.ext ?_
    show boundaryDefect g ϑ Tb b X h Z = 0
    rw [h2]
    rfl
  rw [complexJacobianTerm, h3, LinearMap.traceLogOneAdd_zero]

/-! ### Real boundary fields -/

/-- **At a boundary field with values in `𝔤` the term is the real number `log |det Dψ_b|`** (Core, `lem:change-terms`(i), "it is real if `h(b) ∈ 𝔤`"). -/
theorem exists_complexJacobianTerm_val : ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {β : Type u} {g ϑ : ℝ} {Sb Tb : Set β} {b : β}
    {H : β → LieSpace hG} {X : LieSpace hG}, 0 < g → 0 < ϑ → ϑ ≤ 1 / 64 → C * ‖val (H b)‖ ≤ ϑ → g * ‖val X‖ < 1 / 64 → b ∈ Sb →
      complexJacobianTerm g ϑ Tb b X (val (H b)) = (boundaryJacobianTerm g ϑ Sb Tb H b X : ℂ) := by
  obtain ⟨C, hC, Hc⟩ := exists_norm_complexJacobianTerm_le.{u}
  refine ⟨C + 1, by positivity, fun {N G hG β g ϑ Sb Tb b H X} hg hϑ hϑ' hh hX hb => ?_⟩
  have h0 := norm_nonneg (val (H b))
  have hCh : 0 ≤ C * ‖val (H b)‖ := mul_nonneg hC.le h0
  have h1 : ‖val (H b)‖ ≤ ϑ := by linarith only [hh, hCh]
  have h1' : ‖val (H b)‖ < 1 / 32 := (h1.trans hϑ').trans_lt (by norm_num)
  have hHC : val (H b) ∈ G.lieC := lie_subset_lieC (LieSpace.val_mem (H b))
  have hE := (Hc (Tb := Tb) (b := b) hg hϑ hϑ' (by linarith only [hh, h0]) hHC hX).1
  set D := fderiv ℝ (boundaryBondMap g ϑ Sb Tb H b) X with hD
  -- the derivative of `ψ_b` is `1 + E`
  have hval : ∀ Y : LieSpace hG, val (D Y) = val Y + boundaryDefect g ϑ Tb b X (val (H b)) (val Y) := by
    have h2 : HasFDerivAt (fun X : LieSpace hG => val (boundaryBondMap g ϑ Sb Tb H b X)) (valL ∘L D) X :=
      (valL (hG := hG)).hasFDerivAt.comp X
        ((contDiffAt_boundaryBondMap hg (fun _ => h1.trans hϑ') hX (k := 1)).differentiableAt one_ne_zero).hasFDerivAt
    have hU : IsOpen {Y : LieSpace hG | g * ‖val Y‖ < 1 / 64} := isOpen_lt (continuous_const.mul continuous_val.norm) continuous_const
    have h3 : (fun X : LieSpace hG => val (boundaryBondMap g ϑ Sb Tb H b X)) =ᶠ[𝓝 X]
        fun X => g⁻¹ • CoreLean.psi (g • val X) (-(boundaryWeight g ϑ Tb b X • val (H b))) :=
      Filter.eventually_of_mem (hU.mem_nhds hX) fun Y hY => by
        have h4 := norm_weight_smul_le (g := g) (ϑ := ϑ) (Tb := Tb) (b := b) (X := Y) (h := val (H b))
        have h5 := norm_smul_val_lt hg hY
        show val (boundaryBondMap g ϑ Sb Tb H b Y) = _
        rw [boundaryBondMap_of_mem hb, boundaryShift, LinearMap.map_smul, LieSpace.val_psi, LinearMap.map_smul, map_neg, LinearMap.map_smul]
        rw [LinearMap.map_smul, map_neg, LinearMap.map_smul]
        linarith only [h4, h5, h1']
    exact fun Y => DFunLike.congr_fun (h2.unique ((hasFDerivAt_boundaryShift_complex hg hX h1').congr_of_eventuallyEq h3)) Y
  set S : LieSpace hG →ₗ[ℝ] LieSpace hG := (D : LieSpace hG →ₗ[ℝ] LieSpace hG) - 1 with hS
  have hSval : ∀ Y, val (S Y) = boundaryDefect g ϑ Tb b X (val (H b)) (val Y) := fun Y => by
    show val (D Y - Y) = _
    rw [map_sub, hval, add_sub_cancel_left]
  have h2 : ∀ Y, ‖val (S Y)‖ ≤ 1 / 2 * ‖val Y‖ := fun Y => by rw [hSval]; exact hE _ (lie_subset_lieC (LieSpace.val_mem Y))
  rw [complexJacobianTerm, LinearMap.traceLogOneAdd_eq_ofReal_of_realForm (LieSpace.realForm hG) _ S fun Y => Subtype.ext ?_,
    LinearMap.traceLogOneAdd_eq_log_det_of_norm_comp_le val_injective S (by norm_num : (1 : ℝ) / 2 < 1) h2]
  · rw [boundaryJacobianTerm, Real.log_abs, hS, add_sub_cancel]
  · rw [coe_boundaryDefectMap_apply hg hX h1' hHC, coe_realForm_incl_apply, coe_realForm_incl_apply, hSval]

/-! ### Covariance -/

/-- `ρ` is invariant under the adjoint action. -/
theorem boundaryRho_adIsometry {w : GLN} (hw : w ∈ G.carrier) (X : LieSpace hG) : boundaryRho hG (LieSpace.adIsometry hG hw X) = boundaryRho hG X := by
  have h1 : ∀ A : Mat, (Ad w A).trace = A.trace := fun A => by
    have h2 := trace_Ad_mul w A 1
    have h3 : Ad w⁻¹ (1 : Mat) = 1 := by simp [Ad]
    rwa [mul_one, h3, mul_one] at h2
  rw [boundaryRho, boundaryRho, LieSpace.val_adIsometry, Ad_pow, h1]

/-- **`𝗃_b` is invariant under the simultaneous gauge transformations** of the outer variable and of the boundary field, with values in `G`. -/
theorem complexJacobianTerm_Ad {w : GLN} (hw : w ∈ G.carrier) (hg : 0 < g) (hX : g * ‖val X‖ < 1 / 64) (hh : ‖h‖ < 1 / 32) (hh' : h ∈ G.lieC) :
    complexJacobianTerm g ϑ Tb b (LieSpace.adIsometry hG hw X) (Ad w h) = complexJacobianTerm g ϑ Tb b X h := by
  have hnA : ∀ A : Mat, ‖Ad w A‖ = ‖A‖ := fun A => G.opNorm_Ad hw A
  have hω : ∀ Y : LieSpace hG, boundaryWeight g ϑ Tb b (LieSpace.adIsometry hG hw Y) = boundaryWeight g ϑ Tb b Y := fun Y => by
    by_cases hb : b ∈ Tb
    · rw [boundaryWeight_of_mem hb, boundaryWeight_of_mem hb, boundaryRho_adIsometry]
    · rw [boundaryWeight_of_notMem hb, boundaryWeight_of_notMem hb]
  have hX' : g * ‖val (LieSpace.adIsometry hG hw X)‖ < 1 / 64 := by rwa [LieSpace.val_adIsometry, hnA]
  have hAsm : ∀ (c : ℝ) (A : Mat), Ad w (c • A) = c • Ad w A := fun c A => by rw [← Complex.coe_smul, Ad_smul, Complex.coe_smul]
  -- the derivative of the weight
  have h1 : ∀ Y : LieSpace hG, fderiv ℝ (fun X : LieSpace hG => boundaryWeight g ϑ Tb b X) (LieSpace.adIsometry hG hw X) (LieSpace.adIsometry hG hw Y) =
      fderiv ℝ (fun X : LieSpace hG => boundaryWeight g ϑ Tb b X) X Y := fun Y => by
    have h2 := (LieSpace.adIsometry hG hw).toContinuousLinearEquiv.comp_right_fderiv (f := fun X : LieSpace hG => boundaryWeight g ϑ Tb b X) (x := X)
    have h3 : ((fun X : LieSpace hG => boundaryWeight g ϑ Tb b X) ∘ (LieSpace.adIsometry hG hw).toContinuousLinearEquiv) =
        fun X : LieSpace hG => boundaryWeight g ϑ Tb b X := funext hω
    rw [h3] at h2
    exact (DFunLike.congr_fun h2 Y).symm
  -- the derivative of `Ψ`
  have hp := (norm_smul_val_lt hg hX).trans (by norm_num : (1 : ℝ) / 64 < 1 / 32)
  have hq := (norm_weight_smul_le (g := g) (ϑ := ϑ) (Tb := Tb) (b := b) (X := X) (h := h)).trans_lt hh
  set p := g • val X with hpd
  set q := -(boundaryWeight g ϑ Tb b X • h) with hqd
  have e1 : g • val (LieSpace.adIsometry hG hw X) = Ad w p := by rw [LieSpace.val_adIsometry, hpd, hAsm]
  have e2 : -(boundaryWeight g ϑ Tb b (LieSpace.adIsometry hG hw X) • Ad w h) = Ad w q := by rw [hω, hqd, Ad_neg, hAsm]
  have h2 : ∀ Z Y : Mat, fderiv ℂ psiPair (Ad w p, Ad w q) (Ad w Z, Ad w Y) = Ad w (fderiv ℂ psiPair (p, q) (Z, Y)) := fun Z Y => by
    have h3 := hasDerivAt_psiPair_line (p := Ad w p) (q := Ad w q) (by rwa [hnA]) (by rwa [hnA]) (Ad w Z) (Ad w Y)
    have h4 := (((AdCLE w : Mat ≃L[ℂ] Mat) : Mat →L[ℂ] Mat).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_psiPair_line hp hq Z Y)
    refine h3.unique (h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_))
    show CoreLean.psi (Ad w p + t • Ad w Z) (Ad w q + t • Ad w Y) = Ad w (CoreLean.psi (p + t • Z) (q + t • Y))
    simp only [Ad_psi, Ad_add, hAsm]
  -- the map `E`
  have hhA : Ad w h ∈ G.lieC := Ad_mem_lieC_of_mem_lieCStabilizer (G.carrier_le_lieCStabilizer hw) hh'
  have h3 : ∀ Z ∈ G.lieC, boundaryDefect g ϑ Tb b (LieSpace.adIsometry hG hw X) (Ad w h) (Ad w Z) = Ad w (boundaryDefect g ϑ Tb b X h Z) := fun Z hZ => by
    have h4 : boundaryWeightDeriv g ϑ Tb b (LieSpace.adIsometry hG hw X) (Ad w Z) = boundaryWeightDeriv g ϑ Tb b X Z := by
      obtain ⟨A, hA, B, hB, rfl⟩ := hZ
      have h5 : ∀ {A : Mat}, A ∈ G.lie → boundaryWeightDeriv g ϑ Tb b (LieSpace.adIsometry hG hw X) (Ad w A) = boundaryWeightDeriv g ϑ Tb b X A := fun {A} hA => by
        have h6 : A = val (LieSpace.mk (hG := hG) A hA) := (LieSpace.val_mk A hA).symm
        rw [h6, ← LieSpace.val_adIsometry (hG := hG) hw, boundaryWeightDeriv_val, boundaryWeightDeriv_val, h1]
      rw [Ad_add, Ad_smul, map_add, map_add, map_smul, map_smul, h5 hA, h5 hB]
    have h5 := h2 Z 0
    have h6 := h2 0 h
    have h7 : Ad w (0 : Mat) = 0 := by simp [Ad]
    rw [h7] at h5 h6
    rw [boundaryDefect_apply, boundaryDefect_apply, e1, e2, h5, h6, h4, Ad_sub, Ad_sub, Ad_smul, Ad_smul]
  have h4 : boundaryDefectMap g ϑ Tb b (LieSpace.adIsometry hG hw X) (Ad w h) =
      (adLieC hG (G.carrier_le_lieCStabilizer hw)).conj (boundaryDefectMap g ϑ Tb b X h) := by
    refine LinearMap.ext fun Z => ?_
    obtain ⟨Z, rfl⟩ := (adLieC hG (G.carrier_le_lieCStabilizer hw)).surjective Z
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    refine Subtype.ext ?_
    rw [coe_boundaryDefectMap_apply hg hX' (by rwa [hnA]) hhA, coe_adLieC_apply, coe_adLieC_apply, coe_boundaryDefectMap_apply hg hX hh hh', h3 _ Z.2]
  rw [complexJacobianTerm, complexJacobianTerm, h4, LinearMap.traceLogOneAdd_conj]

/-! ### The change of the field -/

/-- **The change of the field at a complex boundary field** (Core, `lem:change-terms`(ii)): `g ‖ψ_b(X; h) - X‖ ≤ 5 ω_b(X) ‖h‖`. -/
theorem mul_norm_boundaryShift_complex_sub_le (hg : 0 < g) (hX : g * ‖val X‖ < 1 / 64) (hh : ‖h‖ < 1 / 32) :
    g * ‖g⁻¹ • CoreLean.psi (g • val X) (-(boundaryWeight g ϑ Tb b X • h)) - val X‖ ≤ 5 * (boundaryWeight g ϑ Tb b X * ‖h‖) := by
  have hω := boundaryWeight_nonneg g ϑ Tb b X
  have hp := norm_smul_val_lt hg hX
  have hq := (norm_weight_smul_le (g := g) (ϑ := ϑ) (Tb := Tb) (b := b) (X := X) (h := h)).trans_lt hh
  have h1 := psi_lipschitz (X := g • val X) (Y := 0) (X' := g • val X) (Y' := -(boundaryWeight g ϑ Tb b X • h)) (hp.le.trans (by norm_num))
    (by rw [norm_zero]; norm_num) (hp.le.trans (by norm_num)) hq.le
  rw [CoreLean.psi_zero_right (hp.trans (by norm_num)), sub_self, norm_zero, mul_zero, zero_add, sub_zero, sub_zero] at h1
  have h2 : ‖-(boundaryWeight g ϑ Tb b X • h)‖ = boundaryWeight g ϑ Tb b X * ‖h‖ := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hω]
  have h3 : g * ‖g⁻¹ • CoreLean.psi (g • val X) (-(boundaryWeight g ϑ Tb b X • h)) - val X‖ =
      ‖CoreLean.psi (g • val X) (-(boundaryWeight g ϑ Tb b X • h)) - g • val X‖ := by
    have h4 : CoreLean.psi (g • val X) (-(boundaryWeight g ϑ Tb b X • h)) - g • val X =
        g • (g⁻¹ • CoreLean.psi (g • val X) (-(boundaryWeight g ϑ Tb b X • h)) - val X) := by
      rw [smul_sub, smul_inv_smul₀ hg.ne']
    rw [h4, norm_smul, Real.norm_eq_abs, abs_of_pos hg]
  rw [h3]
  have h4 := norm_le_norm_sub_add (CoreLean.psi (g • val X) (-(boundaryWeight g ϑ Tb b X • h)) - g • val X) (-(boundaryWeight g ϑ Tb b X • h))
  have h5 : ‖g • val X‖ * ‖-(boundaryWeight g ϑ Tb b X • h)‖ ≤ 1 / 64 * ‖-(boundaryWeight g ϑ Tb b X • h)‖ :=
    mul_le_mul_of_nonneg_right hp.le (norm_nonneg _)
  rw [← h2]
  linarith only [h1, h4, h5]

end WilsonLoop

end CoreLean
