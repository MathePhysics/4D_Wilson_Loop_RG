module

public import CoreLean.WilsonLoop.Core.BoundedFieldProduct

/-!
# The multiplication by a field, with coefficients which depend on the background

The local operators of a step at a background `V = e^{iz(x)}` multiply by a field `w(x, y)` with
coefficients which are functions of `z(x)` at finitely many bonds near the point (Core
`prop:relative-average`(viii)): `f ↦ (b ↦ β(z(x)(b))(w(x, y)(b), f(b)))`.  In the coordinates of
`f(b)` in an orthonormal basis the change of `β` with `x` is a pointwise map of `w`
(`IsBoundedFieldJet.pointwise_of_zero`), so the operator has a one-loop mixed jet of the degree `0`
with a constant which depends on `β` only (Supplement `S-prop:current-terms`(d)).  The coefficients
are indexed by a finite set `D₀`, the components, and not by the positions in the cell, so that the
constant does not depend on the number of the positions.

## Main definitions

* `coordMul`, `coordChange`: the coordinates of a bilinear map in an orthonormal basis.
* `pointwiseJetConst`: the constant.

## Main statements

* `IsBoundedFieldJet.isOneLoopMixedJet_pointwiseL`.

## References

* Core `prop:relative-average`(viii).  Supplement `S-prop:current-terms`(d), `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter Representation AddAction
open scoped RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

open scoped LinearMap.ModuleTopology Topology

attribute [local instance] AddAction.prodSnd

variable {D D₀ E E₀ E₀' E₁ E₂ V V₀ V₀' V₁ V₂ J : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀] [AddCommGroup V₀]
  [Module ℂ V₀] [NormedAddCommGroup E₀'] [InnerProductSpace ℝ E₀'] [FiniteDimensional ℝ E₀']
  [AddCommGroup V₀'] [Module ℂ V₀'] [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] [AddCommGroup V₁] [Module ℂ V₁] [NormedAddCommGroup E₂]
  [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂] [AddCommGroup V₂] [Module ℂ V₂]

section Coordinates

variable (E₀ E₀') in
/-- The bilinear map `(W, Y) ↦ ⟨e_q, Y⟩ W` for the vector `e_q` of an orthonormal basis. -/
def coordMul (q : Fin (Module.finrank ℝ E₀)) : E₀' →L[ℝ] E₀ →L[ℝ] E₀' :=
  ContinuousLinearMap.smulRightL ℝ E₀ E₀' (innerSL ℝ (stdOrthonormalBasis ℝ E₀ q))

/-- The coordinate `W ↦ β(z)(W, e_q) - β(0)(W, e_q)` of the change of a bilinear map. -/
def coordChange (β : (J → E₂) → E₁ →L[ℝ] E₀ →L[ℝ] E₀') (q : Fin (Module.finrank ℝ E₀))
    (z : J → E₂) : E₁ →L[ℝ] E₀' :=
  ContinuousLinearMap.apply ℝ E₀' (stdOrthonormalBasis ℝ E₀ q) ∘L (β z - β 0)

omit [FiniteDimensional ℝ E₀'] [FiniteDimensional ℝ E₁] [InnerProductSpace ℝ E₂]
  [FiniteDimensional ℝ E₂] in
private theorem eq_add_sum_coord (β : (J → E₂) → E₁ →L[ℝ] E₀ →L[ℝ] E₀') (z : J → E₂) (W : E₁)
    (Y : E₀) : β z W Y = β 0 W Y + ∑ q, coordMul E₀ E₀' q (coordChange β q z W) Y := by
  have h : ∑ q, coordMul E₀ E₀' q (coordChange β q z W) Y = (β z W - β 0 W) Y := by
    conv_rhs => rw [← (stdOrthonormalBasis ℝ E₀).sum_repr Y, map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_smul, OrthonormalBasis.repr_apply_apply]
    rfl
  rw [h, _root_.sub_apply, add_sub_cancel]

end Coordinates

variable [Fintype D₀] [Fintype J] [DecidableEq J]

/-- **The constant of the multiplication with coefficients which depend on the background**: it is
given by the values and the first derivatives of the coefficients `β` at `0`. -/
def pointwiseJetConst (e₀ : RealForm E₀ V₀) (e₀' : RealForm E₀' V₀') (e₁ : RealForm E₁ V₁)
    (e₂ : RealForm E₂ V₂) (β : D₀ → (J → E₂) → E₁ →L[ℝ] E₀ →L[ℝ] E₀') : ℝ :=
  2 * (∑ d, ‖e₁.valueL₂ e₀ e₀' (complexDerivMap e₁ e₀ e₀' (β d 0))‖) +
    ∑ q, 2 * ‖e₀'.valueL₂ e₀ e₀' (complexDerivMap e₀' e₀ e₀' (coordMul E₀ E₀' q))‖ *
      ∑ j, 2 * ∑ d, ‖e₂.valueL₂ e₁ e₀'
        (complexDerivMap e₂ e₁ e₀' (pointBilinear (coordChange (β d) q) j))‖

theorem pointwiseJetConst_nonneg (e₀ : RealForm E₀ V₀) (e₀' : RealForm E₀' V₀')
    (e₁ : RealForm E₁ V₁) (e₂ : RealForm E₂ V₂)
    (β : D₀ → (J → E₂) → E₁ →L[ℝ] E₀ →L[ℝ] E₀') :
    0 ≤ pointwiseJetConst e₀ e₀' e₁ e₂ β := by
  unfold pointwiseJetConst
  positivity

variable [Fintype D] {α : Type*} {K : α → ℕ} [∀ a, NeZero (K a)]
  {Y : α → Type*} [∀ a, Fintype (Y a)] [∀ a, AddAction (Site (K a)) (Y a)] {l : Filter α}
  {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)} {e : RealForm E V} {e₀ : RealForm E₀ V₀}
  {e₀' : RealForm E₀' V₀'} {e₁ : RealForm E₁ V₁} {e₂ : RealForm E₂ V₂} {M M' : ℝ}

/-- **The multiplication by a field `w(x, y)` with coefficients which depend on the background**
(Supplement `S-prop:current-terms`(d), `S-eq:vertex-symbols`): if the coefficients `β` are functions
of class `C²` of the values at the point of finitely many functions `z_j(x)`, with `z_j(0) = 0` and
bounded derivatives, then the operator `f ↦ (b ↦ β(z(x)(b))(w(x, y)(b), f(b)))` has a one-loop mixed
jet of the degree `0`, and the cost of an insertion is `0`. -/
theorem IsBoundedFieldJet.isOneLoopMixedJet_pointwiseL
    {w : ∀ a, (Fin 4 × Site (K a) → E) × (Fin 4 × Site (K a) → E) → Y a → E₁}
    (h : IsBoundedFieldJet l c e e₁ w M) {β : D₀ → (J → E₂) → E₁ →L[ℝ] E₀ →L[ℝ] E₀'}
    (hβ : ∀ d, ContDiffAt ℝ 2 (β d) 0) (π : D → D₀) (hM' : 0 ≤ M')
    {S : J → ∀ a, (Fin 4 × Site (K a) → E) →L[ℝ] (Y a → E₂)}
    (hS : ∀ j, IsBoundedFieldMap l c e e₂ (S j) M')
    {z : J → ∀ a, (Fin 4 × Site (K a) → E) → Y a → E₂}
    (hz : ∀ᶠ a in l, ∀ j, z j a 0 = 0 ∧ ContDiffAt ℝ 2 (z j a) 0 ∧ fderiv ℝ (z j a) 0 = S j a) :
    IsOneLoopMixedJet l c c e₀ e₀' (fun a ↦ translationL2 ℝ E₀ (Site (K a)) (Y a))
      (fun a ↦ translationL2 ℝ E₀' (Site (K a)) (Y a))
      (fun a _ p ↦ PiLp.pointwiseL (fun b ↦ β (π ((c a).equiv.symm b).2) fun j ↦ z j a p.1 b)
        (w a p)) 0 0 (pointwiseJetConst e₀ e₀' e₁ e₂ β * (1 + M') * M) := by
  have hM : 0 ≤ M := h.elim fun _ h ↦ h.elim fun _ h ↦ h.1.nonneg
  have hle (f : D₀ → ℝ) (hf : ∀ i, 0 ≤ f i) (i : D₀) : f i ≤ ∑ i, f i :=
    Finset.single_le_sum (fun i _ ↦ hf i) (Finset.mem_univ i)
  have h0 := h.isOneLoopMixedJet_pointwiseMul (e₀ := e₀) (e₀' := e₀') (β := fun d ↦ β (π d) 0)
    (b := ∑ d, ‖e₁.valueL₂ e₀ e₀' (complexDerivMap e₁ e₀ e₀' (β d 0))‖)
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (hle (fun d ↦ ‖e₁.valueL₂ e₀ e₀' (complexDerivMap e₁ e₀ e₀' (β d 0))‖)
      (fun _ ↦ norm_nonneg _) <| π ·)
  have h1 (q : Fin (Module.finrank ℝ E₀)) := (h.pointwise_of_zero (e₃ := e₀')
    (N := fun d ↦ coordChange (β (π d)) q)
    (fun d ↦ contDiffAt_const.clm_comp ((hβ (π d)).sub contDiffAt_const))
    (fun d ↦ by simp [coordChange])
    (β := fun j ↦ ∑ d, ‖e₂.valueL₂ e₁ e₀'
      (complexDerivMap e₂ e₁ e₀' (pointBilinear (coordChange (β d) q) j))‖)
    (fun j ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (fun j d ↦ hle (fun d ↦ ‖e₂.valueL₂ e₁ e₀'
      (complexDerivMap e₂ e₁ e₀' (pointBilinear (coordChange (β d) q) j))‖)
        (fun _ ↦ norm_nonneg _) (π d))
    hS hz).isOneLoopMixedJet_pointwiseMul (e₀ := e₀) (e₀' := e₀')
      (β := fun _ ↦ coordMul E₀ E₀' q) (norm_nonneg _) fun _ ↦ le_rfl
  have he (a : α) (p : (Fin 4 × Site (K a) → E) × (Fin 4 × Site (K a) → E)) :
      PiLp.pointwiseL (fun b ↦ β (π ((c a).equiv.symm b).2) fun j ↦ z j a p.1 b) (w a p) =
        pointwiseMul (c a) (fun d ↦ β (π d) 0) (w a p) +
          ∑ q, pointwiseMul (c a) (fun _ ↦ coordMul E₀ E₀' q)
            fun b ↦ coordChange (β (π ((c a).equiv.symm b).2)) q (fun j ↦ z j a p.1 b)
              (w a p b) := by
    refine ContinuousLinearMap.ext fun f ↦ PiLp.ext fun b ↦ ?_
    rw [_root_.add_apply, _root_.sum_apply, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply]
    exact eq_add_sum_coord _ _ _ _
  simp only [he]
  have hc : 0 ≤ (∑ d, ‖e₁.valueL₂ e₀ e₀' (complexDerivMap e₁ e₀ e₀' (β d 0))‖) * (M' * M) := by
    positivity
  rcases isEmpty_or_nonempty (Fin (Module.finrank ℝ E₀)) with hE | hE
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, pointwiseJetConst]
    exact h0.mono (by linarith)
  refine (h0.add (.sum Finset.univ_nonempty fun q _ ↦ h1 q)).mono (le_of_sub_nonneg ?_)
  have hsplit (A : ℝ) (B : Fin (Module.finrank ℝ E₀) → ℝ) (C : Fin (Module.finrank ℝ E₀) → J → ℝ) :
      (2 * A + ∑ q, 2 * B q * ∑ j, 2 * C q j) * (1 + M') * M -
          (2 * A * M + ∑ q, 2 * B q * ∑ j, 2 * C q j * M' * M) =
        2 * (A * (M' * M)) + (∑ q, 2 * B q * ∑ j, 2 * C q j) * M := by
    simp only [← Finset.sum_mul, ← mul_assoc]
    ring
  rw [pointwiseJetConst, hsplit]
  positivity

end CoreLean.WilsonLoop
