module

public import CoreLean.WilsonLoop.Core.CurrentDerivative
public import CoreLean.WilsonLoop.Core.FieldAverageLinear
public import CoreLean.WilsonLoop.Core.HessianStencil
public import CoreLean.WilsonLoop.Core.LevelOperators
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.SecondOdd

/-!
# The Taylor coefficients of the current at the trivial configuration

Core `lem:current-expansion`(i) and Supplement `S-prop:bare-polarisation`, Step 2 ("`J₁ = 𝐇₀ b`",
and the term of `J₂`).  Along the exponential chart `U = e^{ib}` at `U = 1`, `b` a `1`-form with
values in `𝔤`, the current `J(U) = D^*_U F(U)` (Core `def:current`) has

* the part of first order `J₁ = 𝐇(1) b`: the derivative at `b = 0` of `b ↦ J(e^{ib})` is
  `D^*D ∘ val` (`hasFDerivAt_current_expField_one`), and that of the real current
  `b ↦ π_𝔤 J(e^{ib})` is the Hessian `𝐇(1)` of the `𝔤`-valued forms
  (`hasFDerivAt_projForm1L2_current_expField_one`);
* a part of second order which vanishes on two fields along one direction `X ∈ 𝔤`
  (`fderiv_fderiv_current_expField_smul_eq_zero`).

The second statement comes from the abelian configurations.  If the values of a configuration
commute with each other and lie in the stabiliser of `𝔤^c` (as those of `e^{i f X}` do), its
plaquettes commute with all its values, and so does its curvature `F = π Im U(∂p)`, `π`
commuting with `Ad` (Core `lem:norms`(iii), `proj_Ad_of_mem_lieCStabilizer`).  Then the
transports of `D^*_U` act trivially on `F`, so that `J(U) = D^*_1 F(U)`
(`current_eq_Ds2_one_of_commute`), and since `F(U⁻¹) = -F(U)` (`imW_inv`) the current is odd:
`J(U⁻¹) = -J(U)` (`current_inv_of_commute`).  The fields `g X` along one direction have commuting
values, so `g ↦ J(e^{i g X})` is odd, and its second derivative at `0` vanishes
(`fderiv_fderiv_apply_eq_zero_of_odd_comp`, along the linear map `g ↦ g X`).

This is our route to the term of `J₂`, and it is stronger than the source's: it holds pointwise,
on the pairs of fields along one direction `X` on which the vertices of second order are read
(`HasVertexSymbolsAlong`).  The Supplement (`S-prop:bare-polarisation`, Step 2) does not show
that `J₂` vanishes there; it discards the term of `J₂` only after the fibre trace, since
`Tr ad = 0`.

## Main statements

* `plaq_inv_of_commute`, `curv_inv_of_commute`, `commute_curv_of_commute`: the plaquettes and the
  curvature of an abelian configuration.
* `Ds2_eq_Ds2_one_of_commute`, `current_eq_Ds2_one_of_commute`, `current_inv_of_commute`: the
  current of an abelian configuration is `D^*_1 F(U)`, and odd.
* `current_expField_neg`: `J(e^{-ib}) = -J(e^{ib})` for a field `b` with commuting values.
* `hasFDerivAt_current_expField_one`, `hasFDerivAt_projForm1L2_current_expField_one`: the part of
  first order of the current along `e^{ib}` is `𝐇(1) b`.
* `fderiv_fderiv_current_expField_smul_eq_zero`: the part of second order vanishes on two fields
  along one direction.

## References

* Core `def:current`, `eq:current`, `lem:current-expansion`(i), `lem:norms`(iii).
* Supplement `S-prop:bare-polarisation` (Step 2).
-/

@[expose] public section

open Complex
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N n : ℕ} [NeZero n] (a : ℂ) {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The adjoint action on the commuting matrices -/

omit [NeZero n] in
/-- `Ad_W X = X` when `W` and `X` commute. -/
theorem Ad_eq_self_of_commute {W : GLN} {X : Mat} (h : Commute (W : Mat) X) : Ad W X = X := by
  rw [Ad, h.eq, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    Matrix.mul_one]

omit [NeZero n] in
/-- **`π` preserves the commutation with the stabiliser of `𝔤^c`** (Core `lem:norms`(iii)): if
`W` lies in the stabiliser and commutes with `X`, it commutes with `π X`, because
`Ad_W (π X) = π (Ad_W X) = π X` (`proj_Ad_of_mem_lieCStabilizer`). -/
theorem commute_piProj_of_mem_lieCStabilizer [NeZero N] {W : GLN} (hW : W ∈ G.lieCStabilizer)
    {X : Mat} (h : Commute (W : Mat) X) : Commute (W : Mat) (piProj hG X) := by
  have hA : Ad W (piProj hG X) = piProj hG X := by
    rw [← proj_Ad_of_mem_lieCStabilizer hG hW, Ad_eq_self_of_commute h]
  have h2 := congrArg (· * (W : Mat)) hA
  simp only [Ad, Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.mul_one] at h2
  exact h2

/-! ### Abelian configurations -/

section Abelian

variable {U : Config N n}

/-- **The plaquettes of the inverse of an abelian configuration** are the inverses of its
plaquettes: `U⁻¹(∂p) = U(∂p)⁻¹` when the values of `U` commute (`plaq_eq`). -/
theorem plaq_inv_of_commute (hc : ∀ μ x ν y, Commute (U μ x) (U ν y)) (μ ν : Fin 4)
    (x : Site n) : plaq U⁻¹ μ ν x = (plaq U μ ν x)⁻¹ := by
  rw [plaq_eq, plaq_eq]
  simp only [Pi.inv_apply, inv_inv, mul_inv_rev]
  set A := U μ x
  set B := U ν (x + unit n μ)
  set C := U μ (x + unit n ν)
  set D := U ν x
  have hBCD : B⁻¹ * C * D = D * C * B⁻¹ := by
    rw [mul_assoc, ((hc _ _ _ _).mul_right (hc _ _ _ _)).inv_left.eq, (hc _ _ _ _).eq, mul_assoc]
  have hA : Commute A⁻¹ (B⁻¹ * C * D) :=
    (((hc _ _ _ _).inv_right.mul_right (hc _ _ _ _)).mul_right (hc _ _ _ _)).inv_left
  rw [show A⁻¹ * B⁻¹ * C * D = A⁻¹ * (B⁻¹ * C * D) by simp only [mul_assoc], hA.eq, hBCD]
  simp only [mul_assoc]

/-- **The curvature of the inverse of an abelian configuration** is the opposite of its curvature:
`F(U⁻¹) = -F(U)`, since `Im W⁻¹ = -Im W` (`imW_inv`, `plaq_inv_of_commute`). -/
theorem curv_inv_of_commute (hc : ∀ μ x ν y, Commute (U μ x) (U ν y)) :
    curv a hG U⁻¹ = -curv a hG U := by
  funext μ ν x
  simp only [curv, plaq_inv_of_commute hc, imW_inv, Pi.neg_apply]
  rw [← neg_one_smul ℂ (imW _), proj_smul, neg_one_smul, smul_neg]

/-- **The values of an abelian configuration commute with its plaquettes.** -/
theorem commute_plaq_of_commute (hc : ∀ μ x ν y, Commute (U μ x) (U ν y)) (σ : Fin 4)
    (y : Site n) (μ ν : Fin 4) (x : Site n) : Commute (U σ y) (plaq U μ ν x) := by
  rw [plaq_eq]
  exact (((hc _ _ _ _).mul_right (hc _ _ _ _)).mul_right (hc _ _ _ _).inv_right).mul_right
    (hc _ _ _ _).inv_right

/-- **The values of an abelian configuration in the stabiliser of `𝔤^c` commute with its
curvature** `F(U) = a⁻² π Im U(∂p)`: they commute with the plaquettes and their inverses, hence
with `Im U(∂p)`, and `π` preserves this (`commute_piProj_of_mem_lieCStabilizer`). -/
theorem commute_curv_of_commute (hU : ∀ μ x, U μ x ∈ G.lieCStabilizer)
    (hc : ∀ μ x ν y, Commute (U μ x) (U ν y)) (σ : Fin 4) (y : Site n) (μ ν : Fin 4)
    (x : Site n) : Commute (U σ y : Mat) (curv a hG U μ ν x) := by
  rcases eq_or_ne N 0 with rfl | hN
  · exact Subsingleton.elim (α := Matrix (Fin 0) (Fin 0) ℂ) _ _
  have : NeZero N := ⟨hN⟩
  have hW := commute_plaq_of_commute hc σ y μ ν x
  refine (commute_piProj_of_mem_lieCStabilizer hG (hU σ y) ?_).smul_right _
  exact (hW.units_val.sub_right hW.inv_right.units_val).smul_right _

omit [NeZero n] in
/-- **`D^*_U F = D^*_1 F` when the values of `U` commute with those of `F`**: the transports
`Ad_{U(b)}` of the backward differences act trivially (`Ad_eq_self_of_commute`). -/
theorem Ds2_eq_Ds2_one_of_commute {F : Form2 N n}
    (hF : ∀ σ y μ ν x, Commute (U σ y : Mat) (F μ ν x)) : Ds2 a U F = Ds2 a 1 F := by
  funext μ x
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  split_ifs
  · simp only [Dbw, Config.val, Bool.false_eq_true, ↓reduceIte, Pi.one_apply, inv_one, Ad_one,
      Ad_eq_self_of_commute (Commute.units_inv_left (hF _ _ _ _ _))]
  · rfl

/-- **The current of an abelian configuration is `D^*_1 F(U)`** (Core `def:current`): when the
values of `U` commute and lie in the stabiliser of `𝔤^c`, they commute with the curvature
(`commute_curv_of_commute`), so the transports of `D^*_U` act trivially on it. -/
theorem current_eq_Ds2_one_of_commute (hU : ∀ μ x, U μ x ∈ G.lieCStabilizer)
    (hc : ∀ μ x ν y, Commute (U μ x) (U ν y)) : current a hG U = Ds2 a 1 (curv a hG U) :=
  Ds2_eq_Ds2_one_of_commute a (commute_curv_of_commute a hG hU hc)

/-- **The current of an abelian configuration is odd**: `J(U⁻¹) = -J(U)` when the values of `U`
commute and lie in the stabiliser of `𝔤^c`.  Both currents are `D^*_1` of the curvatures
(`current_eq_Ds2_one_of_commute`), and `F(U⁻¹) = -F(U)` (`curv_inv_of_commute`). -/
theorem current_inv_of_commute (hU : ∀ μ x, U μ x ∈ G.lieCStabilizer)
    (hc : ∀ μ x ν y, Commute (U μ x) (U ν y)) : current a hG U⁻¹ = -current a hG U := by
  have hU' : ∀ μ x, U⁻¹ μ x ∈ G.lieCStabilizer := fun μ x ↦ G.lieCStabilizer.inv_mem (hU μ x)
  have hc' : ∀ μ x ν y, Commute (U⁻¹ μ x) (U⁻¹ ν y) := fun μ x ν y ↦ (hc μ x ν y).inv_inv
  rw [current_eq_Ds2_one_of_commute a hG hU' hc', current_eq_Ds2_one_of_commute a hG hU hc,
    curv_inv_of_commute a hG hc, ← neg_one_smul ℂ (curv a hG U), Ds2_smul, neg_one_smul]

end Abelian

/-! ### The current along the exponential chart at `1` -/

section ExpField

omit [NeZero n] in
/-- The values of the configuration `e^{ib}`: `e^{i b(μ, x)}`. -/
theorem toConfig_expField_one_apply (b : Fin 4 × Site n → LieSpace hG) (μ : Fin 4)
    (x : Site n) : (expField hG 1 b).toConfig μ x = expU (I • LieSpace.val (b (μ, x))) := by
  simp [expField_apply, GField.toConfig_apply]

omit [NeZero n] in
/-- **The configuration `e^{ib}` at `1` is `e^{iA}` of upstream's charts** (`expMul`), with the
`1`-form `A = val ∘ b` of the values of `b`. -/
theorem toConfig_expField_one_eq_expMul (b : Fin 4 × Site n → LieSpace hG) :
    (expField hG 1 b).toConfig = expMul 1 (valForm hG b) RelativeAverage.oneC := by
  funext μ x
  simp [expMul, RelativeAverage.oneC, valForm_apply]

omit [NeZero n] in
/-- **`e^{-ib}` is the inverse of `e^{ib}`**, bond by bond (`expU_inv`). -/
theorem toConfig_expField_one_neg (b : Fin 4 × Site n → LieSpace hG) :
    (expField hG 1 (-b)).toConfig = ((expField hG 1 b).toConfig)⁻¹ := by
  funext μ x
  simp [expU_inv]

omit [NeZero n] in
/-- **The configuration of a field with commuting values is abelian**: `e^{iβ}` and `e^{iβ'}`
commute when `β` and `β'` do (`Commute.exp`). -/
theorem commute_toConfig_expField_one {b : Fin 4 × Site n → LieSpace hG}
    (hb : ∀ c c', Commute (LieSpace.val (b c)) (LieSpace.val (b c'))) (μ : Fin 4) (x : Site n)
    (ν : Fin 4) (y : Site n) :
    Commute ((expField hG 1 b).toConfig μ x) ((expField hG 1 b).toConfig ν y) := by
  simp only [toConfig_expField_one_apply]
  refine Units.ext ?_
  simp only [Units.val_mul, expU_val]
  exact ((((hb _ _).smul_left I).smul_right I).exp).eq

/-- **The current of a field with commuting values is odd**: `J(e^{-ib}) = -J(e^{ib})` when the
values of `b` commute with each other (`current_inv_of_commute`); the values of `e^{ib}` lie in
`G`, which stabilises `𝔤^c`.  The fields along one direction, `b = f X`, are such fields. -/
theorem current_expField_neg {b : Fin 4 × Site n → LieSpace hG}
    (hb : ∀ c c', Commute (LieSpace.val (b c)) (LieSpace.val (b c'))) :
    current a hG (expField hG 1 (-b)).toConfig = -current a hG (expField hG 1 b).toConfig := by
  rw [toConfig_expField_one_neg]
  exact current_inv_of_commute a hG
    (fun μ x ↦ GaugeGroup.carrier_le_lieCStabilizer (GField.isGField_toConfig _ μ x))
    (commute_toConfig_expField_one hG hb)

/-- **The part of first order of the current along `e^{ib}`** (Core `lem:current-expansion`(i) at
`U = 1`; Supplement `S-prop:bare-polarisation`, Step 2: "`J₁ = 𝐇₀ b`"): the derivative at `b = 0`
of `b ↦ J(e^{ib})` is `D^*D ∘ val`, the Hessian `𝐇(1) = D^*D` applied to the `1`-form of the
values of `b` (`hasFDerivAt_current_expMul_oneC`). -/
theorem hasFDerivAt_current_expField_one [NeZero N] :
    HasFDerivAt (fun b : Fin 4 × Site n → LieSpace hG ↦ current 1 hG (expField hG 1 b).toConfig)
      (((dStarD 1 RelativeAverage.oneC).restrictScalars ℝ).comp
        (LinearMap.toContinuousLinearMap (valForm hG))) 0 := by
  have h := hasFDerivAt_current_expMul_oneC 1 hG one_ne_zero
    (LinearMap.toContinuousLinearMap (valForm hG (n := n))) fun v μ x ↦ by
      rw [LinearMap.coe_toContinuousLinearMap', valForm_apply]
      exact G.lie_subset_lieC (LieSpace.val_mem _)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun b ↦ ?_)
  simp only [toConfig_expField_one_eq_expMul, LinearMap.coe_toContinuousLinearMap']

/-- **The part of first order of the real current along `e^{ib}` is the Hessian `𝐇(1)`** of the
`𝔤`-valued forms (Core `lem:current-expansion`(i); Supplement `S-prop:bare-polarisation`, Step 2:
"`J₁ = 𝐇₀ b`"): the derivative at `b = 0` of `b ↦ π_𝔤 J(e^{ib})` is `b ↦ 𝐇(1) b`
(`hasFDerivAt_current_expField_one`, `levelHessian`). -/
theorem hasFDerivAt_projForm1L2_current_expField_one [NeZero N] :
    HasFDerivAt (fun b : Fin 4 × Site n → LieSpace hG ↦
        LieSpace.projForm1L2 hG n (current 1 hG (expField hG 1 b).toConfig))
      (LinearMap.toContinuousLinearMap (levelHessian hG (1 : Config N n) ∘ₗ
        (WithLp.linearEquiv 2 ℝ (Fin 4 × Site n → LieSpace hG)).symm.toLinearMap)) 0 := by
  have h := (LinearMap.toContinuousLinearMap (LieSpace.projForm1L2 hG n)).hasFDerivAt.comp 0
    (hasFDerivAt_current_expField_one hG)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun b ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    ContinuousLinearMap.coe_restrictScalars', LinearMap.comp_apply, levelHessian,
    LieSpace.compressForm1L2, LinearMap.restrictScalars_apply, LinearEquiv.coe_coe]
  rw [show (1 : Config N n) = RelativeAverage.oneC from rfl,
    RetainedUnit.hessLin_oneC hG one_ne_zero, dStarD_apply]
  rfl

/-- **The current along `e^{ib}` is analytic at `b = 0`**: it is a rational function of the values
of the configuration (`analyticAt_current`), which are analytic in `b`
(`analyticAt_expField_apply`). -/
theorem analyticAt_current_expField :
    AnalyticAt ℝ (fun b : Fin 4 × Site n → LieSpace hG ↦ current a hG (expField hG 1 b).toConfig)
      0 :=
  Config.analyticAt_comp_of_analyticAt_ofForm
    (analyticAt_current a hG fun μ x ↦ Config.analyticAt_ofForm_apply_toForm _ μ x)
    fun σ w ↦ analyticAt_expField_apply hG 1 σ w 0

/-- **The part of second order of the current vanishes on two fields along one direction**: for
`X ∈ 𝔤` and real functions `f`, `f'` on the bonds, the second derivative at `b = 0` of
`b ↦ J(e^{ib})` vanishes on `(f X, f' X)`.  The fields `g X` have commuting values, so the current
is odd along the linear map `g ↦ g X` (`current_expField_neg`,
`fderiv_fderiv_apply_eq_zero_of_odd_comp`).

This is stronger than what Supplement `S-prop:bare-polarisation`, Step 2 uses: there the term of
`J₂` is discarded after the fibre trace, since `Tr ad = 0`; here it vanishes pointwise on the
pairs of fields along one direction on which the vertices of second order are read. -/
theorem fderiv_fderiv_current_expField_smul_eq_zero (X : LieSpace hG)
    (f f' : Fin 4 × Site n → ℝ) :
    fderiv ℝ (fderiv ℝ fun b : Fin 4 × Site n → LieSpace hG ↦
      current a hG (expField hG 1 b).toConfig) 0 (fun c ↦ f c • X) (fun c ↦ f' c • X) = 0 := by
  let ℓ : (Fin 4 × Site n → ℝ) →L[ℝ] Fin 4 × Site n → LieSpace hG :=
    ContinuousLinearMap.pi fun c ↦ (ContinuousLinearMap.proj c).smulRight X
  refine fderiv_fderiv_apply_eq_zero_of_odd_comp ℓ (analyticAt_current_expField a hG).contDiffAt
    (fun g ↦ current_expField_neg a hG fun c c' ↦ ?_) f f'
  simp only [ℓ, ContinuousLinearMap.pi_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, map_smul]
  exact ((Commute.refl _).smul_left _).smul_right _

end ExpField

end CoreLean.WilsonLoop
