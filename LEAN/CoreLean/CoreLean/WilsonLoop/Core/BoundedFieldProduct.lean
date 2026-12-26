module

public import CoreLean.WilsonLoop.Core.BoundedFieldJet
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Products of functions of the background with fields of the current

Let `w(x, y)` be a field with the mixed jet of `T y + B(x, y)` at `0` (`IsBoundedFieldJet`).  A
family of linear maps `k(x)` of the background, applied to it, gives a field with the mixed jet of
`k(0) T y + (k(0) B(x, y) + (Dk(0) x) T y)`.  If `k(x)` acts pointwise, by a function of the
values of bounded fields at finitely many points, and `k(0) = 0`, then the new field is bounded
too.  So the coefficients of the local operators of a step, which depend on the background at the
points of a block, may be moved to the field with which the operator is paired (Supplement
`S-prop:current-terms`(d)).

## Main statements

* `MixedJetEq.clm_apply_fst`: the mixed jet of `k(x) w(x, y)`.
* `HasBoundedMixedPart.pointwise_of_zero`, `IsBoundedFieldJet.pointwise_of_zero`: pointwise maps
  which vanish at `x = 0`.

## References

* Supplement `S-prop:current-terms`(d), `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter Representation AddAction

noncomputable section

open scoped Topology

section Jet

variable {X Y F G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- **A product `Λ(x, r(x, y))` with a function `r` which vanishes at `0` to the first order** does
not enter in the mixed jet. -/
theorem MixedJetEq.of_clm_apply_fst (Λ : X →L[ℝ] F →L[ℝ] G) {r : X × Y → F}
    (hr : ContDiffAt ℝ 2 r 0) (h0 : r 0 = 0) (h1 : fderiv ℝ r 0 = 0) :
    MixedJetEq (fun p ↦ Λ p.1 (r p)) fun _ ↦ 0 := by
  let B : X × F →L[ℝ] X × F →L[ℝ] G := Λ.bilinearComp (.fst ℝ X F) (.snd ℝ X F)
  have hB := CoreLean.WilsonLoop.fderiv_quadratic (0 : X × F →L[ℝ] G) B
  have hΦ (z : X × F) : (0 : X × F →L[ℝ] G) z + B z z = Λ z.1 z.2 := zero_add _
  simp only [hΦ] at hB
  have hC : ContDiff ℝ 2 fun z : X × F ↦ Λ z.1 z.2 :=
    (Λ.contDiff.comp contDiff_fst).clm_apply contDiff_snd
  have hg : ContDiffAt ℝ 2 (fun p : X × Y ↦ (p.1, r p)) 0 := contDiffAt_fst.prodMk hr
  have hg0 : ((0 : X × Y).1, r 0) = 0 := by rw [h0]; rfl
  have hg1 : HasFDerivAt (fun p : X × Y ↦ (p.1, r p))
      ((ContinuousLinearMap.fst ℝ X Y).prod 0) 0 :=
    hasFDerivAt_fst.prodMk (h1 ▸ (hr.differentiableAt two_ne_zero).hasFDerivAt)
  refine ⟨hC.contDiffAt.comp (0 : X × Y) hg, contDiffAt_const, by simp [h0], ?_, fun x y ↦ ?_⟩
  · rw [fderiv_fun_const]
    have h := (hC.contDiffAt (x := ((0 : X × Y).1, r 0))).differentiableAt two_ne_zero
      |>.hasFDerivAt.comp (0 : X × Y) hg1
    rw [hg0, hB.1, ContinuousLinearMap.zero_comp] at h
    exact h.fderiv
  · refine (fderiv_fderiv_comp_apply (f := fun z : X × F ↦ Λ z.1 z.2) hC.contDiffAt hg _ _).trans ?_
    rw [hg0, hB.1, hB.2, hg1.fderiv]
    simp [B]

/-- **The mixed jet of `k(x) w(x, y)`**, for a field `w` with the mixed jet of `T y + B(x, y)`. -/
theorem MixedJetEq.clm_apply_fst {k : X → F →L[ℝ] G} (hk : ContDiffAt ℝ 2 k 0) {w : X × Y → F}
    {T : Y →L[ℝ] F} {B : X →L[ℝ] Y →L[ℝ] F} (hw : MixedJetEq w fun p ↦ T p.2 + B p.1 p.2) :
    MixedJetEq (fun p ↦ k p.1 (w p)) fun p ↦ (k 0 ∘L T) p.2 +
      ((ContinuousLinearMap.compL ℝ Y F G (k 0)).comp B +
        (ContinuousLinearMap.precomp G T).comp (fderiv ℝ k 0)) p.1 p.2 := by
  have hr : ContDiff ℝ 2 fun p : X × Y ↦ B p.1 p.2 :=
    (B.contDiff.comp contDiff_fst).clm_apply contDiff_snd
  have h1 : fderiv ℝ (fun p : X × Y ↦ B p.1 p.2) 0 = 0 := by
    refine HasFDerivAt.fderiv ?_
    refine ((B.hasFDerivAt.comp (0 : X × Y) hasFDerivAt_fst).clm_apply hasFDerivAt_snd).congr_fderiv
      (ContinuousLinearMap.ext fun p ↦ ?_)
    simp
  let g (p : X × Y) : G := (k 0 ∘L T) p.2 + ((ContinuousLinearMap.compL ℝ Y F G (k 0)).comp B +
    (ContinuousLinearMap.precomp G T).comp (fderiv ℝ k 0)) p.1 p.2
  have hg : ContDiff ℝ 2 g := ((k 0 ∘L T).contDiff.comp contDiff_snd).add
    ((ContinuousLinearMap.contDiff _).comp contDiff_fst |>.clm_apply contDiff_snd)
  have h := (MixedJetEq.refl hg.contDiffAt).add
    (MixedJetEq.of_clm_apply_fst (fderiv ℝ k 0) hr.contDiffAt (by simp) h1)
  simp only [add_zero] at h
  have he : (fun p : X × Y ↦ (k 0 + fderiv ℝ k 0 p.1) (T p.2 + B p.1 p.2)) =
      fun p ↦ g p + fderiv ℝ k 0 p.1 (B p.1 p.2) := funext fun p ↦ by
    simp only [g, add_apply, map_add, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.precomp_apply]
    abel
  exact ((MixedJetEq.comp_fst (Y := Y) hk).clm_apply hw).trans (he ▸ h)

end Jet

namespace CoreLean.WilsonLoop

open scoped LinearMap.ModuleTopology

attribute [local instance] AddAction.prodSnd

variable {D E E₁ E₂ E₃ V V₁ V₂ V₃ J : Type*} [Fintype D] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁] [AddCommGroup V₁]
  [Module ℂ V₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [AddCommGroup V₂] [Module ℂ V₂] [NormedAddCommGroup E₃] [InnerProductSpace ℝ E₃]
  [AddCommGroup V₃] [Module ℂ V₃] [Fintype J] [DecidableEq J] {α : Type*} {K : α → ℕ}
  [∀ a, NeZero (K a)] {Y : α → Type*} [∀ a, Fintype (Y a)] [∀ a, AddAction (Site (K a)) (Y a)]
  {l : Filter α} {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)} {e : RealForm E V}
  {e₁ : RealForm E₁ V₁} {e₂ : RealForm E₂ V₂} {e₃ : RealForm E₃ V₃} {M M' : ℝ}

/-- The bilinear map of the point `j` in the derivative at `0` of a family `N` of linear maps in the
values of a field at finitely many points. -/
def pointBilinear (N : (J → E₂) → E₁ →L[ℝ] E₃) (j : J) : E₂ →L[ℝ] E₁ →L[ℝ] E₃ :=
  fderiv ℝ N 0 ∘L ContinuousLinearMap.single ℝ (fun _ : J ↦ E₂) j

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
theorem fderiv_apply_eq_sum_pointBilinear (N : (J → E₂) → E₁ →L[ℝ] E₃) (z : J → E₂) :
    fderiv ℝ N 0 z = ∑ j, pointBilinear N j (z j) := by
  conv_lhs => rw [← Finset.univ_sum_single z, map_sum]
  rfl

/-- **Pointwise maps of the background which vanish at `x = 0`**, applied to a field of the current
(Supplement `S-prop:current-terms`(d)): at the point `b` of the lattice the map is a function of the
values at `b` of finitely many functions `z_j(x)`, whose derivatives `S_j` are bounded.  The result
has no linear part, and its bound contains that of the linear part of the field only. -/
theorem HasBoundedMixedPart.pointwise_of_zero
    {w : ∀ a, (Fin 4 × Site (K a) → E) × (Fin 4 × Site (K a) → E) → Y a → E₁}
    {T : ∀ a, (Fin 4 × Site (K a) → E) →L[ℝ] (Y a → E₁)} {M₀ : ℝ}
    (h : HasBoundedMixedPart l c e e₁ w T M₀) (hT : IsBoundedFieldMap l c e e₁ T M)
    {N : D → (J → E₂) → E₁ →L[ℝ] E₃}
    (hN : ∀ d, ContDiffAt ℝ 2 (N d) 0) (hN0 : ∀ d, N d 0 = 0) {β : J → ℝ} (hβ0 : ∀ j, 0 ≤ β j)
    (hβ : ∀ j d, ‖e₂.valueL₂ e₁ e₃ (complexDerivMap e₂ e₁ e₃ (pointBilinear (N d) j))‖ ≤ β j)
    {S : J → ∀ a, (Fin 4 × Site (K a) → E) →L[ℝ] (Y a → E₂)}
    (hS : ∀ j, IsBoundedFieldMap l c e e₂ (S j) M')
    {z : J → ∀ a, (Fin 4 × Site (K a) → E) → Y a → E₂}
    (hz : ∀ᶠ a in l, ∀ j, z j a 0 = 0 ∧ ContDiffAt ℝ 2 (z j a) 0 ∧ fderiv ℝ (z j a) 0 = S j a) :
    HasBoundedMixedPart l c e e₃ (fun a p b ↦ N ((c a).equiv.symm b).2 (fun j ↦ z j a p.1 b)
      (w a p b)) (fun _ ↦ 0) (∑ j, 2 * β j * M' * M) := by
  obtain ⟨B, -, hw⟩ := h
  -- the bilinear map of the point `j`
  let B' (j : J) (a : α) : (Fin 4 × Site (K a) → E) →L[ℝ] (Fin 4 × Site (K a) → E) →L[ℝ]
      (Y a → E₃) := LinearMap.toContinuousBilinearMap (LinearMap.mk₂ ℝ
    (fun x y b ↦ pointBilinear (N ((c a).equiv.symm b).2) j (S j a x b) (T a y b))
    (fun x x' y ↦ funext fun b ↦ by simp) (fun r x y ↦ funext fun b ↦ by simp)
    (fun x y y' ↦ funext fun b ↦ by simp) fun r x y ↦ funext fun b ↦ by simp)
  have hB' (j : J) := (hS j).pointwise₂ hT (hβ0 j) (hβ j) (B := B' j) fun a x y b ↦ rfl
  refine ⟨fun a ↦ ∑ j, B' j a, .sum Finset.univ fun j _ ↦ hB' j,
    (hw.and hz).mono fun a ⟨ha, hza⟩ ↦ ?_⟩
  classical
  -- the pointwise map, as a function of its values at the points
  let Λ (b : Y a) : (E₁ →L[ℝ] E₃) →L[ℝ] (Y a → E₁) →L[ℝ] (Y a → E₃) :=
    (ContinuousLinearMap.compL ℝ _ _ _ (ContinuousLinearMap.single ℝ (fun _ : Y a ↦ E₃) b)).comp
      (ContinuousLinearMap.precomp E₃ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Y a ↦ E₁) b))
  have hΛ (A : Y a → E₁ →L[ℝ] E₃) (v : Y a → E₁) (b : Y a) :
      (∑ b', Λ b' (A b')) v b = A b (v b) := by
    simp [Λ, Finset.sum_apply, Pi.single_apply]
  let k (x : Fin 4 × Site (K a) → E) : (Y a → E₁) →L[ℝ] (Y a → E₃) :=
    ∑ b, Λ b (N ((c a).equiv.symm b).2 fun j ↦ z j a x b)
  have hpt (b : Y a) : (fun j ↦ z j a 0 b) = 0 := funext fun j ↦ congrFun (hza j).1 b
  have hNb (b : Y a) : ContDiffAt ℝ 2 (N ((c a).equiv.symm b).2) fun j ↦ z j a 0 b := hpt b ▸ hN _
  have hzb (b : Y a) : HasFDerivAt (fun x j ↦ z j a x b)
      (ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj b ∘L S j a) 0 :=
    hasFDerivAt_pi.2 fun j ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Y a ↦ E₂) b)
      |>.hasFDerivAt.comp (0 : Fin 4 × Site (K a) → E) ((hza j).2.2 ▸
        ((hza j).2.1.differentiableAt two_ne_zero).hasFDerivAt)
  have hk : ContDiffAt ℝ 2 k 0 := ContDiffAt.sum fun b _ ↦ (Λ b).contDiff.contDiffAt.comp _
    ((hNb b).comp (0 : Fin 4 × Site (K a) → E)
      (contDiffAt_pi.2 fun j ↦ contDiffAt_pi.1 (hza j).2.1 b))
  have hk0 : k 0 = 0 := by simp [k, hpt, hN0]
  have hk1 (x : Fin 4 × Site (K a) → E) (v : Y a → E₁) (b : Y a) : fderiv ℝ k 0 x v b =
      ∑ j, pointBilinear (N ((c a).equiv.symm b).2) j (S j a x b) (v b) := by
    have h1 : HasFDerivAt k (∑ b, Λ b ∘L (fderiv ℝ (N ((c a).equiv.symm b).2) 0 ∘L
        ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj b ∘L S j a)) 0 :=
      HasFDerivAt.fun_sum fun b _ ↦ (Λ b).hasFDerivAt.comp _
        (((congrArg (fderiv ℝ (N ((c a).equiv.symm b).2)) (hpt b)) ▸
          ((hNb b).differentiableAt two_ne_zero).hasFDerivAt).comp
            (0 : Fin 4 × Site (K a) → E) (hzb b))
    rw [h1.fderiv, _root_.sum_apply]
    refine (hΛ (fun b ↦ fderiv ℝ (N ((c a).equiv.symm b).2) 0 fun j ↦ S j a x b) v b).trans ?_
    rw [fderiv_apply_eq_sum_pointBilinear, _root_.sum_apply]
  have key := MixedJetEq.clm_apply_fst hk ha
  have he : (fun p : (Fin 4 × Site (K a) → E) × (Fin 4 × Site (K a) → E) ↦ k p.1 (w a p)) =
      fun p b ↦ N ((c a).equiv.symm b).2 (fun j ↦ z j a p.1 b) (w a p b) :=
    funext fun p ↦ funext fun b ↦ hΛ _ _ _
  rw [he] at key
  refine key.trans (.of_eventuallyEq key.contDiffAt_right
    (.of_eq (funext fun p ↦ funext fun b ↦ ?_)))
  simp [hk0, hk1, B', Finset.sum_apply]

/-- **Pointwise maps of the background which vanish at `x = 0`**, applied to a field with a bounded
mixed jet (`HasBoundedMixedPart.pointwise_of_zero`). -/
theorem IsBoundedFieldJet.pointwise_of_zero
    {w : ∀ a, (Fin 4 × Site (K a) → E) × (Fin 4 × Site (K a) → E) → Y a → E₁}
    (h : IsBoundedFieldJet l c e e₁ w M) {N : D → (J → E₂) → E₁ →L[ℝ] E₃}
    (hN : ∀ d, ContDiffAt ℝ 2 (N d) 0) (hN0 : ∀ d, N d 0 = 0) {β : J → ℝ} (hβ0 : ∀ j, 0 ≤ β j)
    (hβ : ∀ j d, ‖e₂.valueL₂ e₁ e₃ (complexDerivMap e₂ e₁ e₃ (pointBilinear (N d) j))‖ ≤ β j)
    {S : J → ∀ a, (Fin 4 × Site (K a) → E) →L[ℝ] (Y a → E₂)}
    (hS : ∀ j, IsBoundedFieldMap l c e e₂ (S j) M')
    {z : J → ∀ a, (Fin 4 × Site (K a) → E) → Y a → E₂}
    (hz : ∀ᶠ a in l, ∀ j, z j a 0 = 0 ∧ ContDiffAt ℝ 2 (z j a) 0 ∧ fderiv ℝ (z j a) 0 = S j a) :
    IsBoundedFieldJet l c e e₃ (fun a p b ↦ N ((c a).equiv.symm b).2 (fun j ↦ z j a p.1 b)
      (w a p b)) (∑ j, 2 * β j * M' * M) := by
  obtain ⟨T, B, hT, hB⟩ := h
  have key := HasBoundedMixedPart.pointwise_of_zero ⟨B, hB⟩ hT hN hN0 hβ0 hβ hS hz
  exact key.isBoundedFieldJet ((IsBoundedFieldMap.zero l c e e₃).mono key.nonneg)

end CoreLean.WilsonLoop
