module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.LinearMap
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContDiff.Line
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.SecondComp
public import CoreLean.WilsonLoop.GaugeGroup.InvariantForms

/-!
# The adjoint action along the exponential chart

The adjoint action `β ↦ Ad(e^{iβ})` of the exponential chart on `𝔤` (`LieSpace.adExp`), the
factor of the covariant derivative `(D_U λ)_μ(x) = Ad(U_μ(x)) λ(x + e_μ) - λ(x)` at the
configurations `U = e^{ib}` (Core `def:differences`, `def:group`(i)).  It is real analytic
(`LieSpace.analyticAt_adExp`), and its derivatives at `β = 0` are the brackets of `𝔤`: the first
is `X ↦ ⁅X, ·⁆ = i ad X` and the second, on the diagonal, `X ↦ ⁅X, ⁅X, ·⁆⁆`.  Along the line of
`X` the chart is a one-parameter group, `Ad(e^{i(s+t)X}) = Ad(e^{isX}) Ad(e^{itX})`
(`LieSpace.adExp_add_smul`), so `d/dt Ad(e^{itX}) Y = Ad(e^{itX}) ⁅X, Y⁆` at every `t`
(`LieSpace.hasDerivAt_adExp_smul_apply`, from the derivative at `0`,
`LieSpace.hasDerivAt_adHom_expChart`), and the second derivative at `0` is the first applied
twice.

## Main definitions

* `LieSpace.adExp hG β`: `Ad(e^{iβ})` on `𝔤`, as a continuous linear map.

## Main statements

* `LieSpace.analyticAt_coe_expChart`: `X ↦ e^{iX}` is real analytic.
* `LieSpace.analyticAt_adExp`: `β ↦ Ad(e^{iβ})` is real analytic.
* `LieSpace.fderiv_adExp_zero_apply`: `D Ad(e^{i·})(0)[X] = ⁅X, ·⁆`.
* `LieSpace.fderiv_fderiv_adExp_zero_apply_self`: `D² Ad(e^{i·})(0)[X, X] = ⁅X, ⁅X, ·⁆⁆`.
* `LieSpace.fderiv_adExp_neg_zero_apply`, `LieSpace.fderiv_fderiv_adExp_neg_zero_apply_self`: the
  same for `β ↦ Ad(e^{-iβ})`, with `-⁅X, ·⁆` and `⁅X, ⁅X, ·⁆⁆`.

## References

* Core `def:differences`, `def:group`(i), `lem:lie-algebra`.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-- **The adjoint action along the exponential chart**: `Ad(e^{iβ})` on `𝔤` (`adHom`,
`expChart`), as a continuous linear map. -/
def adExp (β : LieSpace hG) : LieSpace hG →L[ℝ] LieSpace hG :=
  (adHom hG (expChart β)).toContinuousLinearEquiv

variable {hG}

@[simp]
theorem adExp_apply (β Y : LieSpace hG) : adExp hG β Y = adHom hG (expChart β) Y :=
  rfl

@[simp]
theorem adExp_zero : adExp hG 0 = 1 := by
  ext Y
  simp [adExp]

/-- **`Ad(e^{-iβ}) = Ad(e^{iβ})⁻¹`** (`expChart_neg`). -/
theorem adExp_neg_apply (β Y : LieSpace hG) :
    adExp hG (-β) Y = (adHom hG (expChart β)).symm Y := by
  simp only [adExp_apply, expChart_neg, map_inv]
  rfl

/-- `Ad(e^{-iβ}) Ad(e^{iβ}) = 1`. -/
theorem adExp_neg_mul_adExp (β : LieSpace hG) : adExp hG (-β) * adExp hG β = 1 :=
  ContinuousLinearMap.ext fun Y ↦ by
    change adExp hG (-β) (adExp hG β Y) = Y
    rw [adExp_neg_apply, adExp_apply, LinearIsometryEquiv.symm_apply_apply]

/-- `Ad(e^{iβ}) Ad(e^{-iβ}) = 1`. -/
theorem adExp_mul_adExp_neg (β : LieSpace hG) : adExp hG β * adExp hG (-β) = 1 := by
  simpa using adExp_neg_mul_adExp (-β)

/-- **The exponential chart is a one-parameter group on each line**:
`e^{i(s+t)X} = e^{isX} e^{itX}`. -/
theorem expChart_add_smul (s t : ℝ) (X : LieSpace hG) :
    expChart ((s + t) • X) = expChart (s • X) * expChart (t • X) := by
  refine Subtype.ext (Units.ext ?_)
  simp only [Subgroup.coe_mul, Units.val_mul, coe_expChart_smul, expU_val]
  rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl (val X)).smul_left _).smul_right _),
    ← add_smul, Complex.ofReal_add, mul_add]

/-- **`Ad(e^{iβ})` is a one-parameter group on each line**:
`Ad(e^{i(s+t)X}) = Ad(e^{isX}) Ad(e^{itX})`. -/
theorem adExp_add_smul (s t : ℝ) (X : LieSpace hG) :
    adExp hG ((s + t) • X) = adExp hG (s • X) * adExp hG (t • X) := by
  ext Y
  rw [adExp_apply, expChart_add_smul, map_mul]
  rfl

/-- `Ad(e^{iβ}) Y` is the projection onto `𝔤` of `e^{iβ} Y e^{-iβ}`. -/
theorem adExp_apply_eq_projL (β Y : LieSpace hG) :
    adExp hG β Y = projL hG (NormedSpace.exp (Complex.I • val β) * val Y *
      NormedSpace.exp (-(Complex.I • val β))) := by
  rw [adExp_apply, adHom_apply, coe_projL, ← proj_val (adIsometry hG _ Y), val_adIsometry]
  simp [Ad, expU_inv]

/-- **The exponential chart is real analytic**: `X ↦ e^{iX}`, as a matrix
(`coe_expChart`, `NormedSpace.exp_analytic`). -/
theorem analyticAt_coe_expChart (X₀ : LieSpace hG) :
    AnalyticAt ℝ (fun X : LieSpace hG ↦
      (((expChart X : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ))
      X₀ := by
  simp only [coe_expChart, expU_val]
  exact ((NormedSpace.exp_analytic (𝕂 := ℂ) _).restrictScalars).comp
    ((valL (hG := hG)).analyticAt X₀).fun_const_smul

/-- **`β ↦ Ad(e^{iβ})` is real analytic** (`adExp_apply_eq_projL`, `NormedSpace.exp_analytic`). -/
theorem analyticAt_adExp (β₀ : LieSpace hG) : AnalyticAt ℝ (adExp hG) β₀ := by
  have e : adExp hG = fun β ↦ LinearMap.toContinuousLinearMap (adExp hG β : _ →ₗ[ℝ] _) :=
    funext fun _ ↦ rfl
  rw [e]
  refine analyticAt_toContinuousLinearMap_iff.2 fun Y ↦ ?_
  simp only [ContinuousLinearMap.coe_coe, adExp_apply_eq_projL]
  have h0 : AnalyticAt ℝ (fun β : LieSpace hG ↦ Complex.I • val β) β₀ :=
    (valL (hG := hG)).analyticAt β₀ |>.fun_const_smul (c := Complex.I)
  have hexp (f : LieSpace hG → Matrix (Fin N) (Fin N) ℂ) (hf : AnalyticAt ℝ f β₀) :
      AnalyticAt ℝ (fun β ↦ NormedSpace.exp (f β)) β₀ :=
    (NormedSpace.exp_analytic (𝕂 := ℂ) _).restrictScalars.comp hf
  exact (projL hG).analyticAt _ |>.comp
    (((hexp _ h0).mul analyticAt_const).mul (hexp _ h0.neg))

theorem contDiffAt_adExp {n : WithTop ℕ∞} (β₀ : LieSpace hG) : ContDiffAt ℝ n (adExp hG) β₀ :=
  (analyticAt_adExp β₀).contDiffAt

/-- **The derivative of `t ↦ Ad(e^{itX}) Y`** is `Ad(e^{itX}) ⁅X, Y⁆` at every `t`: the
one-parameter group `adExp_add_smul` with the derivative `⁅X, ·⁆` at `0`
(`hasDerivAt_adHom_expChart`). -/
theorem hasDerivAt_adExp_smul_apply (X Y : LieSpace hG) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ adExp hG (s • X) Y) (adExp hG (t • X) ⁅X, Y⁆) t := by
  have h := ((adExp hG (t • X)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_adHom_expChart X Y))
  rw [← sub_self t] at h
  refine (h.comp_sub_const t t).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  change adExp hG (s • X) Y = (adExp hG (t • X) * adExp hG ((s - t) • X)) Y
  rw [← adExp_add_smul, add_sub_cancel]

/-- **The derivative of `β ↦ Ad(e^{iβ})` at `0`** is `X ↦ ⁅X, ·⁆` (`hasDerivAt_adHom_expChart`). -/
theorem fderiv_adExp_zero_apply (X Y : LieSpace hG) : fderiv ℝ (adExp hG) 0 X Y = ⁅X, Y⁆ := by
  have hl : HasDerivAt (fun s : ℝ ↦ s • X) X 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const X
  have h := ((ContinuousLinearMap.apply ℝ (LieSpace hG) Y).hasFDerivAt.comp (0 : LieSpace hG)
    ((contDiffAt_adExp (n := 1) (0 : LieSpace hG)).differentiableAt one_ne_zero).hasFDerivAt)
      |>.comp_hasDerivAt_of_eq (0 : ℝ) hl (zero_smul ℝ X).symm
  exact h.unique (by simpa [Function.comp_def] using hasDerivAt_adExp_smul_apply X Y 0)

/-- **The second derivative of `β ↦ Ad(e^{iβ})` at `0` on the diagonal** is
`X ↦ ⁅X, ⁅X, ·⁆⁆`: along the line of `X`, `d/dt Ad(e^{itX}) Y = Ad(e^{itX}) ⁅X, Y⁆`
(`hasDerivAt_adExp_smul_apply`), whose derivative at `0` is `⁅X, ⁅X, Y⁆⁆`. -/
theorem fderiv_fderiv_adExp_zero_apply_self (X Y : LieSpace hG) :
    fderiv ℝ (fderiv ℝ (adExp hG)) 0 X X Y = ⁅X, ⁅X, Y⁆⁆ := by
  set F : LieSpace hG → LieSpace hG := fun β ↦ adExp hG β Y
  have hF : ContDiffAt ℝ 2 F 0 := (contDiffAt_adExp 0).clm_apply contDiffAt_const
  have h1 := (ContinuousLinearMap.apply ℝ (LieSpace hG) Y).fderiv_fderiv_comp_left_apply
    (contDiffAt_adExp (n := 2) (0 : LieSpace hG)) X X
  simp only [ContinuousLinearMap.apply_apply] at h1
  rw [← h1, (show (fun β ↦ adExp hG β Y) = F from rfl), hF.fderiv_fderiv_apply_self_eq_deriv_deriv]
  have hd : deriv (fun t : ℝ ↦ F (0 + t • X)) = fun t ↦ adExp hG (t • X) ⁅X, Y⁆ :=
    funext fun t ↦ by simpa [F] using (hasDerivAt_adExp_smul_apply X Y t).deriv
  rw [hd]
  simpa using (hasDerivAt_adExp_smul_apply X ⁅X, Y⁆ 0).deriv

/-- **The derivative of `β ↦ Ad(e^{-iβ})` at `0`** is `X ↦ -⁅X, ·⁆` (`fderiv_adExp_zero_apply`). -/
theorem fderiv_adExp_neg_zero_apply (X Y : LieSpace hG) :
    fderiv ℝ (fun β ↦ adExp hG (-β)) 0 X Y = -⁅X, Y⁆ := by
  set L := -ContinuousLinearMap.id ℝ (LieSpace hG)
  have h := ((contDiffAt_adExp (n := 1) (L 0)).differentiableAt one_ne_zero).hasFDerivAt.comp
    (0 : LieSpace hG) L.hasFDerivAt
  simp only [Function.comp_def, L, neg_apply, ContinuousLinearMap.id_apply,
    neg_zero] at h
  rw [h.fderiv, ContinuousLinearMap.comp_apply]
  simp [fderiv_adExp_zero_apply]

/-- **The second derivative of `β ↦ Ad(e^{-iβ})` at `0` on the diagonal** is
`X ↦ ⁅X, ⁅X, ·⁆⁆` (`fderiv_fderiv_adExp_zero_apply_self`). -/
theorem fderiv_fderiv_adExp_neg_zero_apply_self (X Y : LieSpace hG) :
    fderiv ℝ (fderiv ℝ fun β ↦ adExp hG (-β)) 0 X X Y = ⁅X, ⁅X, Y⁆⁆ := by
  have h := (-ContinuousLinearMap.id ℝ (LieSpace hG)).fderiv_fderiv_comp_right_apply
    (g := adExp hG) (x := 0) (contDiffAt_adExp _) X X
  simp only [neg_apply, ContinuousLinearMap.id_apply, neg_zero, map_neg,
    neg_neg] at h
  rw [h, fderiv_fderiv_adExp_zero_apply_self]

end CoreLean.GaugeGroup.LieSpace
