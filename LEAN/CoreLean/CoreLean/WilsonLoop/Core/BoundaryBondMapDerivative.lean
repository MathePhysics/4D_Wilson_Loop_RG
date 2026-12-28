module

public import CoreLean.WilsonLoop.Core.BoundaryChange
public import CoreLean.WilsonLoop.GaugeGroup.PsiDeriv

/-!
# The derivative of the map of a bond — `lem:change-terms`(i), `prop:boundary-change`(ii)

The change of variables `Ψ_{n+1}` of a step (`def:boundary-field`(iv), `boundaryChange`) acts on
the variable of a bond `b ∈ 𝖲` by `ψ_b(X) = g⁻¹ Ψ(g X, -ω_b(X) H(b))` (`boundaryBondMap`).  Its
derivative is within `C ‖H(b)‖/ϑ` of the identity, with an absolute constant `C` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, the proofs of `lem:change-terms`(i) and of
`prop:boundary-change`(ii)).  The three ingredients are proved here:

* the derivatives of `Ψ` in its two arguments (`CoreLean.norm_fderiv_psi_apply_sub_le`,
  `GaugeGroup/PsiDeriv.lean`), from `eq:product-lipschitz`;
* the derivative of the weight `ω_b = φ₁(g ρ/ϑ)`, from the bound of the derivative of the Schatten
  norm `ρ` (`Matrix.IsHermitian.abs_fderiv_re_trace_pow_rpow_apply_le`) with the exponent chosen so
  that `N^{1/p} ≤ 11/10`;
* the chain rule, read through the inclusion `𝔤 → M_N(ℂ)`: near `X`, `ψ_b` is the matrix function
  `g⁻¹ Ψ(g X, -ω_b(X) H(b))` without the projection onto `𝔤` (`LieSpace.val_psi`).

## Main statements

* `abs_fderiv_boundaryRho_apply_le`: `|Dρ(X) Y| ≤ (11/10) ‖Y‖` at `X ≠ 0`.
* `contDiff_boundaryWeight`, `abs_fderiv_boundaryWeight_apply_le`: `ω_b` is `C^∞` with
  `|Dω_b(X) Y| ≤ M |g/ϑ| (11/10) ‖Y‖` for a bound `M` of `|φ₁'|`.
* `hasFDerivAt_boundaryShift`, `differentiableAt_boundaryShift`,
  `norm_val_fderiv_boundaryShift_sub_le`: the derivative of `X ↦ g⁻¹ Ψ(g X, -ω(X) H)` for any
  differentiable weight `ω`, and its distance to the identity.
* `differentiableAt_boundaryBondMap`, `norm_val_fderiv_boundaryBondMap_sub_le`: `ψ_b` is
  differentiable and `‖Dψ_b(X) Y - Y‖ ≤ (4 + (11/2) M) ‖H(b)‖/ϑ · ‖Y‖` for `g ‖X‖ < 1/64` and
  `‖H(b)‖ ≤ ϑ ≤ 1/64`.

## Implementation notes

* **Norms.**  All the bounds are in the operator norm of the matrices (`Matrix.Norms.L2Operator`),
  the norm of `eq:product-lipschitz`, measured through `val`.
* **The constant.**  The constant is the Core's `C_Ψ/64 + (1 + C_Ψ/64)(11/10) ‖φ₁'‖_∞` with
  upstream's `C_Ψ = 256` (the Core has `64`, ledger #508): `4 + (11/2) M` in front of
  `‖H(b)‖/ϑ`.

## References

* Core, `lem:change-terms`(i) and its proof, `prop:boundary-change`(ii) and its proof,
  `def:boundary-field`(iv), `lem:product`, `eq:product-lipschitz`.
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped Matrix.Norms.L2Operator

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open GaugeGroup GaugeGroup.LieSpace

variable {G : GaugeGroup N} {hG : G.LieInput} {β : Type*}

/-! ### The derivatives of `ρ` and of the weights `ω_b` -/

/-- **The derivative of `ρ` is at most `11/10`** (Core, the proof of `prop:boundary-change`(ii)):
`|Dρ(X) Y| ≤ (11/10) ‖Y‖` at `X ≠ 0` (operator norms), from the bound `N^{1/p} ‖Y‖` of the
derivative of the Schatten `p`-norm (`Matrix.IsHermitian.abs_fderiv_re_trace_pow_rpow_apply_le`)
and the choice of `p` (`rpow_boundaryExponent_le`). -/
theorem abs_fderiv_boundaryRho_apply_le {X : LieSpace hG} (hX : X ≠ 0) (Y : LieSpace hG) :
    |fderiv ℝ (boundaryRho hG) X Y| ≤ 11 / 10 * ‖val Y‖ := by
  have hX' : val X ≠ 0 := fun h ↦ hX (val_injective (by rw [h, map_zero]))
  have hF := Matrix.hasFDerivAt_re_trace_pow_rpow (boundaryExponent_ne_zero N)
    ((isHermitian_val X).re_trace_pow_pos (even_boundaryExponent N) (boundaryExponent_ne_zero N)
      hX')
  have hρ : HasFDerivAt (boundaryRho hG) ((fderiv ℝ (fun A : Matrix (Fin N) (Fin N) ℂ ↦
      (A ^ boundaryExponent N).trace.re ^ (1 / boundaryExponent N : ℝ)) (val X)).comp valL) X :=
    hF.differentiableAt.hasFDerivAt.comp X (valL (hG := hG)).hasFDerivAt
  rw [hρ.fderiv]
  refine ((isHermitian_val X).abs_fderiv_re_trace_pow_rpow_apply_le (even_boundaryExponent N)
    (boundaryExponent_ne_zero N) hX' (val Y)).trans ?_
  rw [Fintype.card_fin]
  gcongr
  exact rpow_boundaryExponent_le N

/-- **`ρ(0) = 0`.** -/
@[simp]
theorem boundaryRho_zero : boundaryRho hG 0 = 0 :=
  le_antisymm ((boundaryRho_le 0).trans (by simp)) (boundaryRho_nonneg 0)

/-- **The derivative of the cutoff `φ₁` is bounded.** -/
theorem exists_abs_deriv_boundaryCutoff_le : ∃ M, 0 ≤ M ∧ ∀ t, |deriv boundaryCutoff t| ≤ M :=
  Real.exists_abs_deriv_smoothStep_le (by norm_num)

/-- **`ω_b` vanishes near `0`** at a bond of `𝖳`: there `g ρ/ϑ < 4/3`, since `ρ` is continuous
and `ρ(0) = 0`. -/
theorem eventuallyEq_boundaryWeight_zero {Tb : Set β} {b : β} (g ϑ : ℝ) (hb : b ∈ Tb) :
    boundaryWeight (hG := hG) g ϑ Tb b =ᶠ[𝓝 0] fun _ ↦ 0 := by
  have hc : ContinuousAt (fun X : LieSpace hG ↦ g * boundaryRho hG X / ϑ) 0 :=
    ((continuous_const.mul continuous_boundaryRho).div_const _).continuousAt
  filter_upwards [hc.eventually_lt continuousAt_const
    (show g * boundaryRho hG 0 / ϑ < 4 / 3 by simp)] with X hX
  rw [boundaryWeight_of_mem hb]
  exact boundaryCutoff_eq_zero_of_le hX.le

/-- **`ω_b` is `C^∞`** (Core, `def:boundary-field`(iv)): at the bonds of `𝖳` it is `φ₁(g ρ/ϑ)`,
constant near `0` (`eventuallyEq_boundaryWeight_zero`) and `C^∞` off `0`
(`contDiffAt_boundaryRho`); at the other bonds it is `1`. -/
theorem contDiff_boundaryWeight {n : ℕ∞} (g ϑ : ℝ) (Tb : Set β) (b : β) :
    ContDiff ℝ n (boundaryWeight (hG := hG) g ϑ Tb b) := by
  by_cases hb : b ∈ Tb
  swap
  · rw [show boundaryWeight (hG := hG) g ϑ Tb b = fun _ ↦ 1 from
      funext (boundaryWeight_of_notMem hb)]
    exact contDiff_const
  refine contDiff_iff_contDiffAt.2 fun X ↦ ?_
  by_cases hX : X = 0
  · subst hX
    exact contDiffAt_const.congr_of_eventuallyEq (eventuallyEq_boundaryWeight_zero g ϑ hb)
  rw [show boundaryWeight (hG := hG) g ϑ Tb b = fun X ↦ boundaryCutoff (g * boundaryRho hG X / ϑ)
    from funext (boundaryWeight_of_mem hb)]
  exact (contDiff_boundaryCutoff (k := n)).contDiffAt.comp X
    ((contDiffAt_const.mul (contDiffAt_boundaryRho hX)).div_const ϑ)

/-- **The derivative of the weight `ω_b`** (Core, the proof of `prop:boundary-change`(ii)):
`|Dω_b(X) Y| ≤ M |g/ϑ| (11/10) ‖Y‖` (operator norms) for a bound `M` of `|φ₁'|`.  At the bonds of
`𝖳` with `X ≠ 0` this is the chain rule for `φ₁(g ρ/ϑ)` and `abs_fderiv_boundaryRho_apply_le`;
elsewhere `ω_b` is constant near `X` and the derivative vanishes. -/
theorem abs_fderiv_boundaryWeight_apply_le {M : ℝ} (hM : ∀ t, |deriv boundaryCutoff t| ≤ M)
    (g ϑ : ℝ) (Tb : Set β) (b : β) (X Y : LieSpace hG) :
    |fderiv ℝ (boundaryWeight g ϑ Tb b) X Y| ≤ M * |g / ϑ| * (11 / 10 * ‖val Y‖) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  by_cases hb : b ∈ Tb
  swap
  · rw [show boundaryWeight (hG := hG) g ϑ Tb b = fun _ ↦ 1 from
      funext (boundaryWeight_of_notMem hb), fderiv_const_apply]
    simpa using by positivity
  by_cases hX : X = 0
  · subst hX
    rw [(eventuallyEq_boundaryWeight_zero g ϑ hb).fderiv_eq, fderiv_const_apply]
    simpa using by positivity
  rw [show boundaryWeight (hG := hG) g ϑ Tb b = fun X ↦ boundaryCutoff (g * boundaryRho hG X / ϑ)
    from funext (boundaryWeight_of_mem hb)]
  have hρ := ((contDiffAt_boundaryRho hX (k := 1)).differentiableAt one_ne_zero).hasFDerivAt
  have hcut := ((contDiff_boundaryCutoff (k := 1)).differentiable one_ne_zero
    (g * boundaryRho hG X / ϑ)).hasDerivAt
  have hlin : HasFDerivAt (fun X ↦ g * boundaryRho hG X / ϑ)
      ((g / ϑ) • fderiv ℝ (boundaryRho hG) X) X := by
    convert hρ.const_mul (g / ϑ) using 1
    funext X
    ring
  rw [show (fun X ↦ boundaryCutoff (g * boundaryRho hG X / ϑ)) =
      boundaryCutoff ∘ fun X ↦ g * boundaryRho hG X / ϑ from rfl,
    (hcut.comp_hasFDerivAt X hlin).fderiv, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    abs_mul, abs_mul, ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _))
    (abs_fderiv_boundaryRho_apply_le hX Y) (abs_nonneg _) (by positivity)

/-! ### The derivative of `ψ` at a weight which depends on the field -/

/-- **The derivative of `ψ` at a weight which depends on the field** (Core, the proof of
`prop:boundary-change`(ii)): for a weight `ω` with the derivative `ω'` at `X` and
`|g| ‖X‖ + |ω(X)| ‖H‖ < log 2`, the map `X' ↦ ψ(X') = g⁻¹ Ψ(g X', -ω(X') H)` has at `X` the
derivative `g⁻¹ proj ∘ DΨ(g X, -ω(X) H) ∘ (g val, -ω' H)` (the chain rule; `Ψ` is holomorphic
there). -/
theorem hasFDerivAt_boundaryShift {ω : LieSpace hG → ℝ} {ω' : LieSpace hG →L[ℝ] ℝ} {g : ℝ}
    {H X : LieSpace hG} (hω : HasFDerivAt ω ω' X)
    (h : |g| * ‖val X‖ + |ω X| * ‖val H‖ < Real.log 2) :
    HasFDerivAt (fun X' ↦ boundaryShift hG g (ω X') H X')
      (g⁻¹ • (projL hG).comp ((fderiv ℝ (Function.uncurry CoreLean.psi)
        (g • val X, -(ω X • val H))).comp ((g • valL).prod (-(ω'.smulRight (val H)))))) X := by
  have hΦ : HasFDerivAt (fun X' : LieSpace hG ↦ (g • val X', -(ω X' • val H)))
      ((g • valL).prod (-(ω'.smulRight (val H)))) X :=
    (valL.hasFDerivAt.const_smul g).prodMk (hω.smul_const (val H)).neg
  have hP := (differentiableAt_uncurry_psi (q := (g • val X, -(ω X • val H)))
    (by simpa [norm_smul] using h)).hasFDerivAt
  have h' := ((projL hG).hasFDerivAt.comp X (hP.comp X hΦ)).const_smul g⁻¹
  exact h'

/-- `ψ` at a differentiable weight is differentiable where `|g| ‖X‖ + |ω(X)| ‖H‖ < log 2`. -/
theorem differentiableAt_boundaryShift {ω : LieSpace hG → ℝ} {g : ℝ} {H X : LieSpace hG}
    (hω : DifferentiableAt ℝ ω X) (h : |g| * ‖val X‖ + |ω X| * ‖val H‖ < Real.log 2) :
    DifferentiableAt ℝ (fun X' ↦ boundaryShift hG g (ω X') H X') X :=
  (hasFDerivAt_boundaryShift hω.hasFDerivAt h).differentiableAt

/-- **The derivative of `ψ` at a weight which depends on the field is near the identity** (Core,
the proof of `prop:boundary-change`(ii)): for a weight `ω` with the derivative `ω'` at `X`,
`g > 0`, `g ‖X‖ < 1/32` and `|ω(X)| ‖H‖ < 1/32`,
`‖Dψ(X) Y - Y‖ ≤ 256 |ω(X)| ‖H‖ ‖Y‖ + (1 + 256 g ‖X‖) |ω'(Y)| ‖H‖/g` (operator norms): the
derivative in the first argument of `Ψ` differs from the identity by at most `256 ‖-ω(X) H‖`, and
that in the second by at most `256 ‖g X‖` (`CoreLean.norm_fderiv_psi_apply_sub_le`).  Near `X`
the projection onto `𝔤` changes nothing (`LieSpace.val_psi`), so that `val ∘ Dψ(X)` is the
derivative of the matrix function. -/
theorem norm_val_fderiv_boundaryShift_sub_le {ω : LieSpace hG → ℝ} {ω' : LieSpace hG →L[ℝ] ℝ}
    {g : ℝ} {H X : LieSpace hG} (hω : HasFDerivAt ω ω' X) (hg : 0 < g)
    (hX : g * ‖val X‖ < 1 / 32) (hH : |ω X| * ‖val H‖ < 1 / 32) (Y : LieSpace hG) :
    ‖val (fderiv ℝ (fun X' ↦ boundaryShift hG g (ω X') H X') X Y - Y)‖ ≤
      256 * (|ω X| * ‖val H‖) * ‖val Y‖ + (1 + 256 * (g * ‖val X‖)) * (|ω' Y| * ‖val H‖) / g := by
  set P : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ :=
    Function.uncurry CoreLean.psi with hP
  set Φ : LieSpace hG → Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ :=
    fun X' ↦ (g • val X', -(ω X' • val H)) with hΦ
  have hΦd : HasFDerivAt Φ ((g • valL).prod (-(ω'.smulRight (val H)))) X :=
    (valL.hasFDerivAt.const_smul g).prodMk (hω.smul_const (val H)).neg
  have hlog : |g| * ‖val X‖ + |ω X| * ‖val H‖ < Real.log 2 := by
    rw [abs_of_pos hg]
    linarith [Real.log_two_gt_d9]
  have hPd : HasFDerivAt P (fderiv ℝ P (Φ X)) (Φ X) :=
    (differentiableAt_uncurry_psi (by simpa [hΦ, norm_smul] using hlog)).hasFDerivAt
  have hψ := hasFDerivAt_boundaryShift hω hlog
  -- Near `X` the projection onto `𝔤` changes nothing (`LieSpace.val_psi`).
  have hev : (fun X' ↦ val (boundaryShift hG g (ω X') H X')) =ᶠ[𝓝 X]
      fun X' ↦ g⁻¹ • P (Φ X') := by
    have hc : ContinuousAt (fun X' ↦ g * ‖val X'‖ + |ω X'| * ‖val H‖) X :=
      (continuous_const.mul (continuous_norm.comp continuous_val)).continuousAt.add
        (hω.continuousAt.abs.mul continuousAt_const)
    filter_upwards [hc.eventually_lt continuousAt_const (show _ < 1 / 10 by linarith)]
      with X' hX'
    rw [boundaryShift, map_smul, val_psi (by simpa [norm_smul, abs_of_pos hg] using hX')]
    rfl
  have hu := congrArg (· Y) ((valL.hasFDerivAt.comp X hψ).unique
    ((hPd.comp X hΦd).const_smul g⁻¹ |>.congr_of_eventuallyEq hev))
  rw [hψ.fderiv, map_sub]
  set D := fderiv ℝ P (Φ X)
  set u := g • val Y
  set k := -(ω' Y • val H)
  have hu' : val ((g⁻¹ • (projL hG).comp (D.comp ((g • valL).prod (-(ω'.smulRight (val H))))))
      Y) = g⁻¹ • D (u, k) := hu
  have e : g⁻¹ • D (u, k) - val Y = g⁻¹ • (D (u, k) - u - k) + g⁻¹ • k := by
    rw [smul_sub, smul_sub, show g⁻¹ • u = val Y by simp [u, smul_smul, inv_mul_cancel₀ hg.ne']]
    abel
  have hx : ‖g • val X‖ < 1 / 32 := by simpa [norm_smul, abs_of_pos hg] using hX
  have hy : ‖-(ω X • val H)‖ < 1 / 32 := by simpa [norm_smul] using hH
  have hD := norm_fderiv_psi_apply_sub_le hx hy u k
  have nu : ‖u‖ = g * ‖val Y‖ := by simp [u, norm_smul, abs_of_pos hg]
  have nk : ‖k‖ = |ω' Y| * ‖val H‖ := by simp [k, norm_smul]
  rw [show ‖-(ω X • val H)‖ = |ω X| * ‖val H‖ by simp [norm_smul],
    show ‖g • val X‖ = g * ‖val X‖ by simp [norm_smul, abs_of_pos hg], nu, nk] at hD
  rw [hu', e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hg.le), nk]
  calc g⁻¹ * ‖D (u, k) - u - k‖ + g⁻¹ * (|ω' Y| * ‖val H‖)
      ≤ g⁻¹ * (256 * (|ω X| * ‖val H‖ * (g * ‖val Y‖) + g * ‖val X‖ * (|ω' Y| * ‖val H‖))) +
          g⁻¹ * (|ω' Y| * ‖val H‖) :=
        add_le_add_left (mul_le_mul_of_nonneg_left hD (inv_nonneg.2 hg.le)) _
    _ = _ := by
        field_simp
        ring

/-! ### The derivative of the map of a bond -/

/-- **`ψ_b` is differentiable** where `|g| ‖X‖ + ‖H(b)‖ < log 2`; at the bonds off `𝖲` it is the
identity. -/
theorem differentiableAt_boundaryBondMap {g ϑ : ℝ} {Sb Tb : Set β} {H : β → LieSpace hG} {b : β}
    {X : LieSpace hG} (h : |g| * ‖val X‖ + ‖val (H b)‖ < Real.log 2) :
    DifferentiableAt ℝ (boundaryBondMap g ϑ Sb Tb H b) X := by
  by_cases hb : b ∈ Sb
  swap
  · rw [show boundaryBondMap g ϑ Sb Tb H b = id from funext (boundaryBondMap_of_notMem hb)]
    exact differentiableAt_id
  rw [show boundaryBondMap g ϑ Sb Tb H b = fun X' ↦
    boundaryShift hG g (boundaryWeight g ϑ Tb b X') (H b) X' from
      funext (boundaryBondMap_of_mem hb)]
  refine differentiableAt_boundaryShift
    ((contDiff_boundaryWeight (n := 1) g ϑ Tb b).differentiable one_ne_zero X) (h.trans_le' ?_)
  have hw := abs_le.2 ⟨by linarith [boundaryWeight_nonneg g ϑ Tb b X],
    boundaryWeight_le_one g ϑ Tb b X⟩
  gcongr
  exact mul_le_of_le_one_left (norm_nonneg _) hw

/-- **The derivative of `ψ_b` is near the identity** (Core, the proof of `lem:change-terms`(i) and
of `prop:boundary-change`(ii), at a boundary field with values in `𝔤`): for a bound `M` of `|φ₁'|`,
`g > 0`, `0 < ϑ ≤ 1/64`, `‖H(b)‖ ≤ ϑ` and `g ‖X‖ < 1/64`,
`‖Dψ_b(X) Y - Y‖ ≤ (4 + (11/2) M) ‖H(b)‖/ϑ · ‖Y‖` (operator norms).  This is the Core's
constant `C_Ψ/64 + (1 + C_Ψ/64)(11/10) ‖φ₁'‖_∞` with upstream's `C_Ψ = 256`: by
`norm_val_fderiv_boundaryShift_sub_le`, with `|ω_b| ≤ 1`, `|Dω_b(X) Y| ≤ (11/10) M g ‖Y‖/ϑ`
(`abs_fderiv_boundaryWeight_apply_le`) and `256 ϑ ≤ 4`. -/
theorem norm_val_fderiv_boundaryBondMap_sub_le {M : ℝ} (hM : ∀ t, |deriv boundaryCutoff t| ≤ M)
    {g ϑ : ℝ} {Sb Tb : Set β} {H : β → LieSpace hG} {b : β} {X : LieSpace hG} (hg : 0 < g)
    (hϑ : 0 < ϑ) (hϑ' : ϑ ≤ 1 / 64) (hH : ‖val (H b)‖ ≤ ϑ) (hX : g * ‖val X‖ < 1 / 64)
    (Y : LieSpace hG) :
    ‖val (fderiv ℝ (boundaryBondMap g ϑ Sb Tb H b) X Y - Y)‖ ≤
      (4 + 11 / 2 * M) * ‖val (H b)‖ / ϑ * ‖val Y‖ := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  by_cases hb : b ∈ Sb
  swap
  · rw [show boundaryBondMap g ϑ Sb Tb H b = id from funext (boundaryBondMap_of_notMem hb)]
    simpa using by positivity
  rw [show boundaryBondMap g ϑ Sb Tb H b = fun X' ↦
    boundaryShift hG g (boundaryWeight g ϑ Tb b X') (H b) X' from
      funext (boundaryBondMap_of_mem hb)]
  have hw := abs_le.2 ⟨by linarith [boundaryWeight_nonneg g ϑ Tb b X],
    boundaryWeight_le_one g ϑ Tb b X⟩
  have hH0 := norm_nonneg (val (H b))
  have hω := ((contDiff_boundaryWeight (n := 1) g ϑ Tb b).differentiable one_ne_zero X).hasFDerivAt
  refine (norm_val_fderiv_boundaryShift_sub_le (H := H b) hω hg (hX.trans (by norm_num))
    (by nlinarith) Y).trans ?_
  have hY := norm_nonneg (val Y)
  have hd' : |fderiv ℝ (boundaryWeight g ϑ Tb b) X Y| ≤ M * (g / ϑ) * (11 / 10 * ‖val Y‖) := by
    simpa [abs_div, abs_of_pos hg, abs_of_pos hϑ] using
      abs_fderiv_boundaryWeight_apply_le hM g ϑ Tb b X Y
  have h256 : 256 ≤ 4 / ϑ := by
    rw [le_div_iff₀ hϑ]
    linarith
  calc 256 * (|boundaryWeight g ϑ Tb b X| * ‖val (H b)‖) * ‖val Y‖ +
        (1 + 256 * (g * ‖val X‖)) * (|fderiv ℝ (boundaryWeight g ϑ Tb b) X Y| * ‖val (H b)‖) / g
      ≤ 4 / ϑ * (1 * ‖val (H b)‖) * ‖val Y‖ +
        5 * (M * (g / ϑ) * (11 / 10 * ‖val Y‖) * ‖val (H b)‖) / g := by
        gcongr
        linarith
    _ = (4 + 11 / 2 * M) * ‖val (H b)‖ / ϑ * ‖val Y‖ := by
        field_simp
        ring

end WilsonLoop

end CoreLean
