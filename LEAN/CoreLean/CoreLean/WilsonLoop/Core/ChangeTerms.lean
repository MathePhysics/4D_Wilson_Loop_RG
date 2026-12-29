module

public import CoreLean.WilsonLoop.Core.BoundaryBondDerivative
public import CoreLean.WilsonLoop.Core.BoundaryBondMapDerivative
public import CoreLean.WilsonLoop.Core.ComponentWeightAlgebra
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.PiMap
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.Charpoly
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.Determinant

/-!
# The terms of the change of variables — `lem:change-terms`(i)–(iii) at a real boundary field

The change of variables `Ψ_{n+1}` of a step (`def:boundary-field`(iv), `boundaryChange`) acts as a
map `ψ_b` on the variable of each bond (`boundaryBondMap`), so that its Jacobian is the product of
the Jacobians of the maps `ψ_b`, and the exponential of the sum of the numbers
`𝗃_b = log |det Dψ_b|` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:change-terms`(i)).
With the algebra of the weights of the components (`Core/ComponentWeightAlgebra.lean`) this gives
the identity `eq:change-terms` of `lem:change-terms`(iii), which moves the Gaussian weight and the
Jacobian of a step to the outer variable.

## Main definitions

* `CoreLean.WilsonLoop.boundaryJacobianTerm g ϑ 𝖲 𝖳 H b X`: `𝗃_b(X, H(b)) = log |det Dψ_b(X)|`,
  the logarithm of the Jacobian of the map of the bond `b` at a real boundary field `H`.

## Main statements

* `boundaryJacobianTerm_of_notMem`, `boundaryJacobianTerm_of_eq_zero`,
  `boundaryJacobianTerm_of_mem_of_mul_boundaryRho_lt`: `𝗃_b = 0` off `𝖲`, at `H(b) = 0`, and at the
  bonds `b ∈ 𝖳` with `g ρ(X) < (4/3)ϑ` (`lem:change-terms`(i)).
* `mul_norm_val_boundaryChange_sub_le`, `mul_norm_val_boundaryChange_sub_le_five_mul`: the change of
  the field `δ = Ψ_{n+1}(A') - A'` (`lem:change-terms`(ii)).
* `exists_norm_val_fderiv_boundaryBondMap_sub_le`: the derivative of `ψ_b` is within
  `C ‖H(b)‖/ϑ` of the identity (the proof of `lem:change-terms`(i) and of
  `prop:boundary-change`(ii)), from `Core/BoundaryBondMapDerivative.lean`.
* `exists_pos_det_fderiv_boundaryBondMap_and_abs_boundaryJacobianTerm_le`: the positivity of the
  Jacobians and the bound `eq:change-jacobian` (`lem:change-terms`(i)), from the derivative bound.
* `exists_abs_det_fderiv_boundaryBondMap_le`, `exists_abs_det_fderiv_boundaryChange_le`: the
  Jacobians of `ψ_b` and of `Ψ_{n+1}` are at most `(1 + C h/ϑ)^{dim 𝔤}` and
  `(1 + C h/ϑ)^{dim 𝔤 · #bonds}` when `‖H(b)‖ ≤ h ≤ ϑ` (`lem:change-terms`(i)), from the derivative
  bound.
* `abs_det_fderiv_boundaryChange_eq_exp_sum`, `det_fderiv_boundaryChange_eq_exp_sum`:
  `det DΨ_{n+1}(A') = exp Σ_b 𝗃_b(A'(b))` (`lem:change-terms`(i)).
* `exp_neg_half_mul_mul_abs_det_fderiv_boundaryChange_eq`,
  `exists_exp_neg_half_mul_mul_abs_det_fderiv_boundaryChange_eq`: `eq:change-terms`
  (`lem:change-terms`(iii)) for every family of forms `𝔨_𝒳` on a partition of the bonds.

## Implementation notes

* **`𝗃_b` is `log |det|`, at a real boundary field.**  The Core defines `𝗃_b = tr log Dψ_b` by the
  logarithm series of `Dψ_b = 1 + E`, `‖E‖ ≤ 1/2`, and proves `det Dψ_b = exp 𝗃_b`.  For a real
  boundary field `Dψ_b` is a real linear map of `𝔤`, and the two agree wherever the series
  converges (not proved here); here `𝗃_b` is `Real.log |det Dψ_b|`, as `realJacobianTerm` is for
  `lem:jacobian-factor`, which is defined everywhere, so that `|det DΨ_{n+1}| = exp Σ_b 𝗃_b`
  wherever the maps `ψ_b` have invertible derivatives (`abs_det_fderiv_boundaryChange_eq_exp_sum`),
  the form that `eq:change-terms` uses.
* **Complex boundary fields** `h` with values in `𝔤^c` are in `Core/ChangeTermsComplex.lean`:
  `complexJacobianTerm`, holomorphic in `h`, with the bound `eq:change-jacobian`; at values in `𝔤` it
  is `boundaryJacobianTerm`.
* **Everything rests on the derivative of `ψ_b`.**  `exists_norm_val_fderiv_boundaryBondMap_sub_le`
  is the bound `‖Dψ_b - 1‖ ≤ C ‖H(b)‖/ϑ` of the Core's proof, from the derivatives of `Ψ` in its
  two arguments (`eq:product-lipschitz`) and the bound of the derivative of `ω_b`
  (`Core/BoundaryBondMapDerivative.lean`).  The positivity of the Jacobians, the bound of
  `log |det|` and the bound of `|det|` follow from it by `LinearMap.det_pos_of_norm_comp_sub_le`,
  `LinearMap.abs_log_abs_det_le_of_norm_comp_sub_le` and
  `LinearMap.abs_det_le_of_norm_comp_sub_le`.
* **The sums run over all bonds.**  The Core sums over `b ∈ 𝖲`; off `𝖲` the map `ψ_b` is the
  identity and `𝗃_b = 0` (`boundaryJacobianTerm_of_notMem`).
* **The constants.**  The bound (ii) is `g ‖δ(b)‖ ≤ 5 ‖H(b)‖`, weaker than the Core's `2 ‖H(b)‖`:
  it rests on upstream's constant `C_Ψ = 256` of `eq:product-lipschitz` (`CoreLean.psi_lipschitz`),
  where the Core has `64`; the form `(1 + 256 g ‖A'(b)‖) ‖H(b)‖` is the Core's
  `(1 + C_Ψ g ‖A'(b)‖) ‖H(b)‖`.  As in `exists_isDiffeomorphOn_boundaryChange`, the smallness
  `‖H(b)‖ ≤ ϑ/(2C₁₃)` of (i) is `K ‖H(b)‖ ≤ ϑ` with an absolute constant `K`, and the constant
  `C_𝗃 = 4 dim 𝔤 (C_Ψ c_bc + 3 ‖φ₁'‖_∞)` is `C dim 𝔤` with an absolute constant `C`; both come
  from the one absolute constant of the derivative bound.

## References

* Core, `lem:change-terms` and its proof, `def:boundary-field`(iv), `prop:boundary-change`(ii),
  `lem:product`, `lem:component-weight`(ii), `eq:weight-change`, `eq:change-terms`.
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped Matrix.Norms.L2Operator

namespace CoreLean

namespace WilsonLoop

open GaugeGroup GaugeGroup.LieSpace

universe u v

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {β : Type*}

/-! ### The map of a bond at a vanishing boundary field -/

/-- **No move at a vanishing boundary field**: `ψ(A') = A'` if `H = 0`, for `g ≠ 0` and
`|g| ‖A'‖ < 1/4` (`Ψ(X, 0) = X`). -/
theorem boundaryShift_zero_field {g : ℝ} (hg : g ≠ 0) (w : ℝ) {X : LieSpace hG}
    (hX : |g| * ‖val X‖ < 1 / 4) : boundaryShift hG g w 0 X = X := by
  rw [boundaryShift, smul_zero, neg_zero, LieSpace.psi_zero_right (by rwa [map_smul, norm_smul,
    Real.norm_eq_abs]), smul_smul, inv_mul_cancel₀ hg, one_smul]

/-- The functions with `|g| ‖A'‖ < 1/4` form an open set. -/
theorem isOpen_setOf_abs_mul_norm_val_lt (g : ℝ) :
    IsOpen {X : LieSpace hG | |g| * ‖val X‖ < 1 / 4} :=
  isOpen_lt (continuous_const.mul (continuous_norm.comp continuous_val)) continuous_const

/-! ### The numbers `𝗃_b` -/

variable (g ϑ : ℝ) (Sb Tb : Set β) (H : β → LieSpace hG) (b : β) (X : LieSpace hG)

/-- **The term `𝗃_b` of the Jacobian** (Core, `lem:change-terms`(i)), at a boundary field `H`
with values in `𝔤`: `𝗃_b(X, H(b)) = log |det Dψ_b(X)|`, the logarithm of the absolute value of
the Jacobian of the map `ψ_b` of the bond `b` (`boundaryBondMap`) at `X`.  The Core's
`tr log Dψ_b` is this number where `‖Dψ_b - 1‖ ≤ 1/2` (see the module docstring); the case of a
complex boundary field is `complexJacobianTerm`. -/
def boundaryJacobianTerm : ℝ :=
  Real.log |(fderiv ℝ (boundaryBondMap g ϑ Sb Tb H b) X).det|

variable {g ϑ Sb Tb H b X}

/-- The Jacobian of `ψ_b` is `1` where `ψ_b` is the identity near `X`. -/
theorem det_fderiv_boundaryBondMap_of_eventuallyEq
    (h : boundaryBondMap g ϑ Sb Tb H b =ᶠ[𝓝 X] id) :
    (fderiv ℝ (boundaryBondMap g ϑ Sb Tb H b) X).det = 1 := by
  rw [h.fderiv_eq, fderiv_id, ContinuousLinearMap.det, ContinuousLinearMap.coe_id,
    LinearMap.det_id]

/-- `𝗃_b = 0` where `ψ_b` is the identity near `X`. -/
theorem boundaryJacobianTerm_of_eventuallyEq
    (h : boundaryBondMap g ϑ Sb Tb H b =ᶠ[𝓝 X] id) : boundaryJacobianTerm g ϑ Sb Tb H b X = 0 := by
  rw [boundaryJacobianTerm, det_fderiv_boundaryBondMap_of_eventuallyEq h, abs_one, Real.log_one]

theorem eventuallyEq_boundaryBondMap_of_notMem (hb : b ∉ Sb) :
    boundaryBondMap g ϑ Sb Tb H b =ᶠ[𝓝 X] id :=
  .of_forall fun _ ↦ boundaryBondMap_of_notMem hb _

/-- **The Jacobian of `ψ_b` is `1` off `𝖲`**: `ψ_b` is the identity. -/
theorem det_fderiv_boundaryBondMap_of_notMem (hb : b ∉ Sb) :
    (fderiv ℝ (boundaryBondMap g ϑ Sb Tb H b) X).det = 1 :=
  det_fderiv_boundaryBondMap_of_eventuallyEq (eventuallyEq_boundaryBondMap_of_notMem hb)

/-- **`𝗃_b = 0` off `𝖲`** (Core, the proof of `lem:change-terms`(i)): `ψ_b` is the identity. -/
theorem boundaryJacobianTerm_of_notMem (hb : b ∉ Sb) : boundaryJacobianTerm g ϑ Sb Tb H b X = 0 :=
  boundaryJacobianTerm_of_eventuallyEq (eventuallyEq_boundaryBondMap_of_notMem hb)

/-- **`𝗃_b` vanishes at `H(b) = 0`** (Core, `lem:change-terms`(i)), for `g ≠ 0` and
`|g| ‖X‖ < 1/4`: then `ψ_b` is the identity near `X` (`Ψ(X, 0) = X`). -/
theorem boundaryJacobianTerm_of_eq_zero (hg : g ≠ 0) (hH : H b = 0) (hX : |g| * ‖val X‖ < 1 / 4) :
    boundaryJacobianTerm g ϑ Sb Tb H b X = 0 := by
  refine boundaryJacobianTerm_of_eventuallyEq <|
    Filter.eventually_of_mem ((isOpen_setOf_abs_mul_norm_val_lt g).mem_nhds hX) fun Y hY ↦ ?_
  by_cases hb : b ∈ Sb
  · rw [boundaryBondMap_of_mem hb, hH, boundaryShift_zero_field hg _ hY, id]
  · exact boundaryBondMap_of_notMem hb Y

/-- **`𝗃_b` vanishes below the threshold** (Core, `lem:change-terms`(i)): at a bond `b ∈ 𝖳` with
`g ρ(X) < (4/3)ϑ`, for `g > 0`, `ϑ > 0` and `g ‖X‖ < 1/4`, the weight `ω_b` vanishes near `X`, so
that `ψ_b` is the identity there. -/
theorem boundaryJacobianTerm_of_mem_of_mul_boundaryRho_lt (hg : 0 < g) (hϑ : 0 < ϑ) (hb : b ∈ Tb)
    (hX : g * ‖val X‖ < 1 / 4) (hρ : g * boundaryRho hG X < 4 / 3 * ϑ) :
    boundaryJacobianTerm g ϑ Sb Tb H b X = 0 := by
  have hU : IsOpen {Y : LieSpace hG | g * boundaryRho hG Y < 4 / 3 * ϑ} :=
    isOpen_lt (continuous_const.mul continuous_boundaryRho) continuous_const
  refine boundaryJacobianTerm_of_eventuallyEq <| Filter.eventually_of_mem (Filter.inter_mem
    ((isOpen_setOf_abs_mul_norm_val_lt g).mem_nhds (by rwa [abs_of_pos hg]))
    (hU.mem_nhds hρ)) fun Y ⟨hY, hYρ⟩ ↦ ?_
  by_cases hbS : b ∈ Sb
  · rw [boundaryBondMap_of_mem hbS, boundaryWeight_eq_zero hϑ hb hYρ.le,
      boundaryShift_zero_weight hg.ne' _ hY, id]
  · exact boundaryBondMap_of_notMem hbS Y

/-! ### The change of the field: `lem:change-terms`(ii) -/

section ChangeOfField

variable {A : β → LieSpace hG}

/-- **The change of the field** (Core, `lem:change-terms`(ii), with upstream's constant
`C_Ψ = 256` of `eq:product-lipschitz`): `g ‖δ(b)‖ ≤ (1 + 256 g ‖A'(b)‖) ‖H(b)‖` for
`δ = Ψ_{n+1}(A') - A'`, `g > 0`, `g ‖A'(b)‖ ≤ 1/32` and `‖H(b)‖ ≤ 1/32`.  The change vanishes off
`𝖲` (`boundaryChange_apply_of_notMem`) and where `ω_b(A'(b)) = 0`
(`boundaryChange_apply_of_weight_eq_zero`).  At a boundary field with
values in `𝔤^c` it is `mul_norm_boundaryShift_complex_sub_le`. -/
theorem mul_norm_val_boundaryChange_sub_le (hg : 0 < g) (hA : g * ‖val (A b)‖ ≤ 1 / 32)
    (hH : ‖val (H b)‖ ≤ 1 / 32) :
    g * ‖val (boundaryChange g ϑ Sb Tb H A b) - val (A b)‖ ≤
      (1 + 256 * (g * ‖val (A b)‖)) * ‖val (H b)‖ := by
  by_cases hb : b ∈ Sb
  · rw [boundaryChange_apply_of_mem hb]
    exact norm_val_boundaryShift_sub_le hg (boundaryWeight_nonneg _ _ _ _ _)
      (boundaryWeight_le_one _ _ _ _ _) hA hH
  · rw [boundaryChange_apply_of_notMem hb, sub_self, norm_zero, mul_zero]
    positivity

/-- **The change of the field** (Core, `lem:change-terms`(ii)): `g ‖δ(b)‖ ≤ 5 ‖H(b)‖` for
`g ‖A'(b)‖ ≤ 1/64` and `‖H(b)‖ ≤ 1/32`.  **Weaker than the Core**, which has `2 ‖H(b)‖` from its
`C_Ψ = 64`: upstream's `C_Ψ` is `256` (ledger #508); the bound is restored with `C_Ψ = 64` in
`CoreLean.psi_lipschitz`. -/
theorem mul_norm_val_boundaryChange_sub_le_five_mul (hg : 0 < g) (hA : g * ‖val (A b)‖ ≤ 1 / 64)
    (hH : ‖val (H b)‖ ≤ 1 / 32) :
    g * ‖val (boundaryChange g ϑ Sb Tb H A b) - val (A b)‖ ≤ 5 * ‖val (H b)‖ := by
  refine (mul_norm_val_boundaryChange_sub_le hg (hA.trans (by norm_num)) hH).trans ?_
  gcongr
  linarith

end ChangeOfField

/-! ### The Jacobian of a bond: `lem:change-terms`(i) -/

/-- **The derivative of `ψ_b` is near the identity** (Core, the proof of `lem:change-terms`(i), and
of `prop:boundary-change`(ii), at a boundary field with values in `𝔤`): there is an absolute
constant `C` such that, for `g > 0`, `0 < ϑ ≤ 1/64`, `‖H(b)‖ ≤ ϑ` and `g ‖X‖ < 1/64`,
`‖Dψ_b(X) Y - Y‖ ≤ C ‖H(b)‖/ϑ · ‖Y‖` (operator norms of the matrices).

The Core's proof: `ψ_b(X) = g⁻¹ Ψ(g X, -ω_b(X) H(b))`; by `eq:product-lipschitz` the derivative of
`Ψ` in its first argument differs from the identity by at most `C_Ψ ‖H(b)‖` and that in its second
argument has a norm of at most `1 + C_Ψ g ‖X‖`, and `|Dω_b(X) Y| ≤ (11/10) ‖φ₁'‖_∞ g ‖Y‖/ϑ`
(`ρ` is a norm with `ρ ≤ (11/10) ‖·‖`, `C^∞` off `0`, and `ω_b` vanishes near `0` at the bonds of
`𝖳`); so `C = C_Ψ/64 + (1 + C_Ψ/64)(11/10) ‖φ₁'‖_∞` serves, with `ϑ ≤ 1/64`.  The Core has the
constant `C_Ψ + (11/5) ‖φ₁'‖_∞/ϑ` in front of `‖H(b)‖`.  Here `C = 5K + 4` with the bound `K` of the
derivative of the weight (`exists_hasDerivAt_boundaryWeight`). -/
theorem exists_norm_val_fderiv_boundaryBondMap_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {β : Type u}
      {g ϑ : ℝ} {Sb Tb : Set β} {H : β → LieSpace hG} {b : β} {X : LieSpace hG},
      0 < g → 0 < ϑ → ϑ ≤ 1 / 64 → ‖val (H b)‖ ≤ ϑ → g * ‖val X‖ < 1 / 64 →
      ∀ Y, ‖val (fderiv ℝ (boundaryBondMap g ϑ Sb Tb H b) X Y - Y)‖ ≤
        C * ‖val (H b)‖ / ϑ * ‖val Y‖ := by
  obtain ⟨C, hC, h⟩ := exists_norm_val_fderiv_boundaryShift_weight_sub_le.{u}
  refine ⟨C, hC, fun {_ _ hG _ g ϑ Sb Tb H b _} hg hϑ hϑ' hH hX Y => ?_⟩
  by_cases hb : b ∉ Sb
  · have e : boundaryBondMap g ϑ Sb Tb H b = fun X => X := funext fun X => by simp [boundaryBondMap, hb]
    rw [e, fderiv_fun_id, ContinuousLinearMap.id_apply, sub_self, map_zero, norm_zero]
    positivity
  rw [not_not] at hb
  have e : boundaryBondMap g ϑ Sb Tb H b = fun X => boundaryShift hG g (boundaryWeight g ϑ Tb b X) (H b) X :=
    funext fun X => by simp [boundaryBondMap, hb]
  rw [e]
  exact h hg hϑ hϑ' hH hX Y

/-- **A map of `𝔤` near the identity** has a positive determinant, and the logarithm of its
determinant is small: if `‖D Y - Y‖ ≤ ε ‖Y‖` with `0 ≤ ε < 1` (operator norms of the matrices),
then `det D > 0` and `|log |det D|| ≤ dim 𝔤 · ε/(1 - ε)`. -/
theorem LieSpace.det_pos_and_abs_log_abs_det_le (D : LieSpace hG →L[ℝ] LieSpace hG) {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε : ε < 1) (hD : ∀ Y, ‖val (D Y - Y)‖ ≤ ε * ‖val Y‖) :
    0 < D.det ∧ |Real.log (|D.det|)| ≤ Module.finrank ℝ (LieSpace hG) * (ε / (1 - ε)) :=
  ⟨LinearMap.det_pos_of_norm_comp_sub_le _ val val_injective hε hD,
    LinearMap.abs_log_abs_det_le_of_norm_comp_sub_le _ val_injective hε₀ hε hD⟩

/-- **The Jacobians of the bonds and the bound `eq:change-jacobian`** (Core, `lem:change-terms`(i),
at a boundary field with values in `𝔤`): there are absolute constants `K` and `C` such that, for
`g > 0`, `0 < ϑ ≤ 1/64`, `g ‖X‖ < 1/64` and `K ‖H(b)‖ ≤ ϑ` if `b ∈ 𝖲`, the Jacobian of `ψ_b` at
`X` is positive and `|𝗃_b(X, H(b))| ≤ C dim 𝔤 ‖H(b)‖/ϑ`.

From the derivative bound `exists_norm_val_fderiv_boundaryBondMap_sub_le` with `K = 2C₀ + 1` and
`C = 2C₀`: `‖Dψ_b - 1‖ ≤ e ≤ 1/2` and `|log |det(1 + E)|| ≤ dim 𝔤 · e/(1 - e) ≤ 2 dim 𝔤 · e`
(`LieSpace.det_pos_and_abs_log_abs_det_le`); off `𝖲`, `ψ_b` is the identity. -/
theorem exists_pos_det_fderiv_boundaryBondMap_and_abs_boundaryJacobianTerm_le :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {β : Type u}
      {g ϑ : ℝ} {Sb Tb : Set β} {H : β → LieSpace hG} {b : β} {X : LieSpace hG},
      0 < g → 0 < ϑ → ϑ ≤ 1 / 64 → (b ∈ Sb → K * ‖val (H b)‖ ≤ ϑ) → g * ‖val X‖ < 1 / 64 →
      0 < (fderiv ℝ (boundaryBondMap g ϑ Sb Tb H b) X).det ∧
        |boundaryJacobianTerm g ϑ Sb Tb H b X| ≤
          C * Module.finrank ℝ (LieSpace hG) * ‖val (H b)‖ / ϑ := by
  obtain ⟨C₀, hC₀, hD⟩ := exists_norm_val_fderiv_boundaryBondMap_sub_le.{u}
  refine ⟨2 * C₀ + 1, 2 * C₀, by positivity, by positivity, ?_⟩
  intro N G hG β g ϑ Sb Tb H b X hg hϑ hϑ' hH hX
  by_cases hb : b ∈ Sb
  · have hK := hH hb
    have hH0 := norm_nonneg (val (H b))
    have hHϑ : ‖val (H b)‖ ≤ ϑ := by nlinarith
    set ε := C₀ * ‖val (H b)‖ / ϑ with hε
    have hε₀ : 0 ≤ ε := by positivity
    have hε₁ : ε ≤ 1 / 2 := by
      rw [hε, div_le_iff₀ hϑ]
      nlinarith
    obtain ⟨hpos, hlog⟩ := LieSpace.det_pos_and_abs_log_abs_det_le _ hε₀ (by linarith)
      (hD hg hϑ hϑ' hHϑ hX)
    refine ⟨hpos, hlog.trans ?_⟩
    have h2 : ε / (1 - ε) ≤ 2 * ε := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    calc (Module.finrank ℝ (LieSpace hG) : ℝ) * (ε / (1 - ε))
        ≤ Module.finrank ℝ (LieSpace hG) * (2 * ε) := by gcongr
      _ = 2 * C₀ * Module.finrank ℝ (LieSpace hG) * ‖val (H b)‖ / ϑ := by
        rw [hε]
        ring
  · rw [boundaryJacobianTerm_of_notMem hb, det_fderiv_boundaryBondMap_of_notMem hb, abs_zero]
    exact ⟨one_pos, by positivity⟩

/-- **The Jacobian of a bond is at most `(1 + C h/ϑ)^{dim 𝔤}`** (Core, `lem:change-terms`(i), at a
boundary field with values in `𝔤`): there is an absolute constant `C` such that, for `g > 0`,
`0 < ϑ ≤ 1/64` and `0 ≤ h ≤ ϑ`, with `g ‖X‖ < 1/64` and `‖H(b)‖ ≤ h` if `b ∈ 𝖲`,
`|det Dψ_b(X)| ≤ (1 + C h/ϑ)^{dim 𝔤}`.  Unlike `eq:change-jacobian`, this asks only
`‖H(b)‖ ≤ ϑ`, not the smallness `K ‖H(b)‖ ≤ ϑ` that makes `Dψ_b` invertible.

From the derivative bound `exists_norm_val_fderiv_boundaryBondMap_sub_le` and
`LinearMap.abs_det_le_of_norm_comp_sub_le`; off `𝖲`, `ψ_b` is the identity. -/
theorem exists_abs_det_fderiv_boundaryBondMap_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {β : Type u}
      {g ϑ h : ℝ} {Sb Tb : Set β} {H : β → LieSpace hG} {b : β} {X : LieSpace hG},
      0 < g → 0 < ϑ → ϑ ≤ 1 / 64 → 0 ≤ h → h ≤ ϑ → (b ∈ Sb → ‖val (H b)‖ ≤ h) →
      (b ∈ Sb → g * ‖val X‖ < 1 / 64) →
      |(fderiv ℝ (boundaryBondMap g ϑ Sb Tb H b) X).det| ≤
        (1 + C * h / ϑ) ^ Module.finrank ℝ (LieSpace hG) := by
  obtain ⟨C, hC, hD⟩ := exists_norm_val_fderiv_boundaryBondMap_sub_le.{u}
  refine ⟨C, hC, fun {N G hG β g ϑ h Sb Tb H b X} hg hϑ hϑ' h0 hh hH hX ↦ ?_⟩
  by_cases hb : b ∈ Sb
  · refine LinearMap.abs_det_le_of_norm_comp_sub_le (fderiv ℝ (boundaryBondMap g ϑ Sb Tb H b) X :
      LieSpace hG →ₗ[ℝ] LieSpace hG) val_injective fun Y ↦
      (hD hg hϑ hϑ' ((hH hb).trans hh) (hX hb) Y).trans ?_
    gcongr
    exact hH hb
  · rw [det_fderiv_boundaryBondMap_of_notMem hb, abs_one]
    exact one_le_pow₀ (le_add_of_nonneg_right (by positivity))

/-! ### The Jacobian of `Ψ_{n+1}`: `lem:change-terms`(i) -/


variable [Fintype β] {A : β → LieSpace hG}

/-- **`|det DΨ_{n+1}(A')| = exp Σ_b 𝗃_b(A'(b))`** (Core, `lem:change-terms`(i)), wherever the maps
`ψ_b` of the bonds have invertible derivatives: `Ψ_{n+1}` is the product of the maps `ψ_b`
(`det_fderiv_piMap`). -/
theorem abs_det_fderiv_boundaryChange_eq_exp_sum
    (h : ∀ b, (fderiv ℝ (boundaryBondMap g ϑ Sb Tb H b) (A b)).det ≠ 0) :
    |(fderiv ℝ (boundaryChange g ϑ Sb Tb H) A).det| =
      Real.exp (∑ b, boundaryJacobianTerm g ϑ Sb Tb H b (A b)) :=
  abs_det_fderiv_piMap_eq_exp_sum_log _ A h

/-- **`det DΨ_{n+1}(A') = exp Σ_b 𝗃_b(A'(b))`** (Core, `lem:change-terms`(i)), wherever the
Jacobians of the maps `ψ_b` are positive, as they are under the hypotheses of the lemma
(`exists_pos_det_fderiv_boundaryBondMap_and_abs_boundaryJacobianTerm_le`). -/
theorem det_fderiv_boundaryChange_eq_exp_sum
    (h : ∀ b, 0 < (fderiv ℝ (boundaryBondMap g ϑ Sb Tb H b) (A b)).det) :
    (fderiv ℝ (boundaryChange g ϑ Sb Tb H) A).det =
      Real.exp (∑ b, boundaryJacobianTerm g ϑ Sb Tb H b (A b)) :=
  det_fderiv_piMap_eq_exp_sum_log _ A h

/-- **`|det DΨ_{n+1}(A')| ≤ (1 + C h/ϑ)^{dim 𝔤 · #bonds}`** (Core, `lem:change-terms`(i), at a
boundary field with values in `𝔤`): there is an absolute constant `C` such that, for `g > 0`,
`0 < ϑ ≤ 1/64`, and `0 ≤ h ≤ ϑ` with `g ‖A'(b)‖ < 1/64` and `‖H(b)‖ ≤ h` on `𝖲`, the
Jacobian of `Ψ_{n+1}` at `A'` is at most `(1 + C h/ϑ)^{dim 𝔤 · #bonds}`: it is the product of the
Jacobians of the bonds (`det_fderiv_piMap`), each bounded by
`exists_abs_det_fderiv_boundaryBondMap_le`.  With `h/ϑ` bounded, as under the hypotheses of
`prop:boundary-change`, this is a bound uniform in the field `A'` and the boundary field. -/
theorem exists_abs_det_fderiv_boundaryChange_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {β : Type u} [Fintype β]
      {g ϑ h : ℝ} {Sb Tb : Set β} {H : β → LieSpace hG} {A : β → LieSpace hG},
      0 < g → 0 < ϑ → ϑ ≤ 1 / 64 → 0 ≤ h → h ≤ ϑ → (∀ b ∈ Sb, ‖val (H b)‖ ≤ h) →
      (∀ b ∈ Sb, g * ‖val (A b)‖ < 1 / 64) →
      |(fderiv ℝ (boundaryChange g ϑ Sb Tb H) A).det| ≤
        (1 + C * h / ϑ) ^ (Module.finrank ℝ (LieSpace hG) * Fintype.card β) := by
  obtain ⟨C, hC, hD⟩ := exists_abs_det_fderiv_boundaryBondMap_le.{u}
  refine ⟨C, hC, fun hg hϑ hϑ' h0 hh hH hA ↦ ?_⟩
  rw [boundaryChange, det_fderiv_piMap, Finset.abs_prod, pow_mul, ← Finset.card_univ,
    ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun b _ ↦
    hD hg hϑ hϑ' h0 hh (hH b) (hA b)

/-! ### The identity: `lem:change-terms`(iii) -/

variable {κ : Type*} [Fintype κ]

/-- **`eq:change-terms`** (Core, `lem:change-terms`(iii), for every family `𝔨` of real quadratic
forms on the parts of a partition `c` of the bonds and every real form `S`): with
`σ = Ψ_{n+1}(A')` and wherever the maps `ψ_b` have invertible derivatives,
`e^{-½S(σ)} |det DΨ_{n+1}(A')| = Π_𝒳 e^{-½𝔨_𝒳(A'_𝒳)} · exp(𝔕(σ) + 𝔚(A', σ) + Σ_b 𝗃_b(A'(b)))`.

The Core states it for its forms `𝔨_𝒳` (`def:component-weight`, not yet formalised) and the form
`S` of the outer field, under the hypotheses of `lem:component-weight`(iv), which give the
invertibility through (i); `exists_exp_neg_half_mul_mul_abs_det_fderiv_boundaryChange_eq` is this
form. -/
theorem exp_neg_half_mul_mul_abs_det_fderiv_boundaryChange_eq (c : β → κ)
    (S : QuadraticForm ℝ (β → LieSpace hG)) (𝔨 : ∀ X, QuadraticForm ℝ (c ⁻¹' {X} → LieSpace hG))
    (h : ∀ b, (fderiv ℝ (boundaryBondMap g ϑ Sb Tb H b) (A b)).det ≠ 0) :
    Real.exp (-2⁻¹ * S (boundaryChange g ϑ Sb Tb H A)) *
        |(fderiv ℝ (boundaryChange g ϑ Sb Tb H) A).det| =
      (∏ X, Real.exp (-2⁻¹ * 𝔨 X ((c ⁻¹' {X}).domRestrict A))) *
        Real.exp (weightRemainder c S 𝔨 (boundaryChange g ϑ Sb Tb H A) +
          weightChange c 𝔨 A (boundaryChange g ϑ Sb Tb H A) +
          ∑ b, boundaryJacobianTerm g ϑ Sb Tb H b (A b)) := by
  rw [abs_det_fderiv_boundaryChange_eq_exp_sum h, exp_neg_half_mul_mul_exp_eq_prod_mul_exp c S 𝔨]

/-- **`eq:change-terms` under the smallness of the boundary field** (Core,
`lem:change-terms`(iii), for every family `𝔨` of real quadratic forms on the parts of a partition
of the bonds and every real form `S`): there is an absolute constant `K` such that, for `g > 0`,
`0 < ϑ ≤ 1/64`, `K ‖H(b)‖ ≤ ϑ` at the bonds of `𝖲` and `g ‖A'(b)‖ < 1/64` at every bond, the
identity
`exp_neg_half_mul_mul_abs_det_fderiv_boundaryChange_eq` holds, and the Jacobian is positive. -/
theorem exists_exp_neg_half_mul_mul_abs_det_fderiv_boundaryChange_eq :
    ∃ K : ℝ, 0 < K ∧ ∀ {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {β : Type u} [Fintype β]
      {κ : Type v} [Fintype κ] {g ϑ : ℝ} {Sb Tb : Set β} {H : β → LieSpace hG}
      {A : β → LieSpace hG} (c : β → κ) (S : QuadraticForm ℝ (β → LieSpace hG))
      (𝔨 : ∀ X, QuadraticForm ℝ (c ⁻¹' {X} → LieSpace hG)),
      0 < g → 0 < ϑ → ϑ ≤ 1 / 64 → (∀ b ∈ Sb, K * ‖val (H b)‖ ≤ ϑ) →
      (∀ b, g * ‖val (A b)‖ < 1 / 64) →
      0 < (fderiv ℝ (boundaryChange g ϑ Sb Tb H) A).det ∧
        Real.exp (-2⁻¹ * S (boundaryChange g ϑ Sb Tb H A)) *
            |(fderiv ℝ (boundaryChange g ϑ Sb Tb H) A).det| =
          (∏ X, Real.exp (-2⁻¹ * 𝔨 X ((c ⁻¹' {X}).domRestrict A))) *
            Real.exp (weightRemainder c S 𝔨 (boundaryChange g ϑ Sb Tb H A) +
              weightChange c 𝔨 A (boundaryChange g ϑ Sb Tb H A) +
              ∑ b, boundaryJacobianTerm g ϑ Sb Tb H b (A b)) := by
  obtain ⟨K, C, hK, -, hj⟩ :=
    exists_pos_det_fderiv_boundaryBondMap_and_abs_boundaryJacobianTerm_le.{u}
  refine ⟨K, hK, ?_⟩
  intro N G hG β _ κ _ g ϑ Sb Tb H A c S 𝔨 hg hϑ hϑ' hH hA
  have hpos : ∀ b, 0 < (fderiv ℝ (boundaryBondMap g ϑ Sb Tb H b) (A b)).det := fun b ↦
    (hj hg hϑ hϑ' (hH b) (hA b)).1
  refine ⟨?_, exp_neg_half_mul_mul_abs_det_fderiv_boundaryChange_eq c S 𝔨 fun b ↦ (hpos b).ne'⟩
  rw [det_fderiv_boundaryChange_eq_exp_sum hpos]
  exact Real.exp_pos _

end WilsonLoop

end CoreLean
