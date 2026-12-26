module

public import CoreLean.WilsonLoop.Core.BoundedFieldProduct
public import CoreLean.WilsonLoop.Core.FibreSymbolAdjoint
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.PiLpColumn

/-!
# The transpose of a constant operator, applied to a field with a bounded mixed jet

The current of the vertices of the averages is carried from a level to the finer ones by the
transposes of the averages (Supplement `S-prop:current-terms`(d), `S-eq:current-leg`).  Let `R` be
an operator between the `ℓ²` functions of two levels which commutes with the translations.  A
bilinear map `B(x, y)` of the background and the current has the momentum `0` at the waves of `q`
and `-q`, so in `Rᵀ B(x, y)` only the fibre of `R` at the momentum `0` occurs.  Its transpose is
bounded in the norm of the supremum by the norm of `R` on the `ℓ¹` functions of the cell
(`PiLp.norm_adjoint_apply_le_columnL`), for the averages the sums over the columns.

## Main statements

* `IsBoundedFieldMap₂.comp_adjoint_left`: the bilinear map `Rᵀ B`.
* `HasBoundedMixedPart.comp_adjoint_left`: the field `Rᵀ w(x, y)`.
* `HasBoundedMixedPart.comp_adjoint_left_of_zero`: the field `k(x) w(x, y)`, `k(0) = Rᵀ`, for `w`
  without linear part.

## References

* Supplement `S-prop:current-terms`(d), `S-eq:current-leg`, `S-sec:symbols` ("Symbols").
-/

@[expose] public section

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

open scoped LinearMap.ModuleTopology Topology

attribute [local instance] AddAction.prodSnd

variable {D D' E E₁ E₂ V V₁ V₂ : Type*} [Fintype D] [Fintype D'] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup E₁]
  [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁] [AddCommGroup V₁] [Module ℂ V₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂] [AddCommGroup V₂]
  [Module ℂ V₂] {α : Type*} {K : α → ℕ} [∀ a, NeZero (K a)] {Y Y' : α → Type*}
  [∀ a, Fintype (Y a)] [∀ a, AddAction (Site (K a)) (Y a)]
  [∀ a, Fintype (Y' a)] [∀ a, AddAction (Site (K a)) (Y' a)] {l : Filter α}
  {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)} {e : RealForm E V} {e₁ : RealForm E₁ V₁}
  {e₂ : RealForm E₂ V₂} {M C : ℝ}
  {R : ∀ a, (PiLp 2 fun _ : Y a ↦ E₂) →ₗ[ℝ] PiLp 2 fun _ : Y' a ↦ E₁}
  {s : EuclideanSpace ℝ (Fin 4) → (D → V₂) →ₗ[ℂ] (D' → V₁)}
  {Rt : ∀ a, (Y' a → E₁) →L[ℝ] (Y a → E₂)}

/-- **The transpose of an operator on the left of a bilinear map of the fields** (Supplement
`S-prop:current-terms`(d)), as the map `Rt = Rᵀ` of the functions: the bound is
multiplied by the norm of the fibre of the operator at the momentum `0` on the `ℓ¹` functions. -/
theorem IsBoundedFieldMap₂.comp_adjoint_left
    {B : ∀ a, (Fin 4 × Site (K a) → E) →L[ℝ] (Fin 4 × Site (K a) → E) →L[ℝ] (Y' a → E₁)}
    (h : IsBoundedFieldMap₂ l c' e e₁ B M)
    (hR : ∀ a, (translationL2 ℝ E₂ (Site (K a)) (Y a)).IsIntertwiningMap
      (translationL2 ℝ E₁ (Site (K a)) (Y' a)) (R a))
    (hs : HasFibreSymbol l c c' (fun a ↦
      (RealForm.piLp (fun _ ↦ e₂) 2).extendHom (RealForm.piLp (fun _ ↦ e₁) 2) (R a)) s)
    (hRt : ∀ a f, Rt a f = ((R a).adjoint (WithLp.toLp 2 f)).ofLp)
    (hC : ‖PiLp.columnL (e₂.cellL e₁ (s 0))‖ ≤ C) :
    IsBoundedFieldMap₂ l c e e₂
      (fun a ↦ (ContinuousLinearMap.compL ℝ _ _ _ (Rt a)).comp (B a)) (C * M) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hC
  have ht := hs.adjoint e₂ e₁ (.of_forall fun a ↦
    (RealForm.isComplexification_translationL2 _ _ e₂).isIntertwiningMap_extendHom
      (RealForm.isComplexification_translationL2 _ _ e₁) (hR a))
  have hRt' (a : α) : (Rt a).toLinearMap.withLpMap 2 = (R a).adjoint :=
    LinearMap.ext fun f ↦ congrArg (WithLp.toLp 2) (hRt a f.ofLp)
  have hi (a : α) : (translation ℝ E₁ (Site (K a)) (Y' a)).IsIntertwiningMap
      (translation ℝ E₂ (Site (K a)) (Y a)) (Rt a).toLinearMap := ⟨fun g f ↦ by
    change Rt a (translation ℝ E₁ (Site (K a)) (Y' a) g f) =
      translation ℝ E₂ (Site (K a)) (Y a) g (Rt a f)
    rw [hRt, hRt]
    exact congrArg WithLp.ofLp (((hR a).adjoint isUnitary_translationL2
      isUnitary_translationL2).isIntertwining g (WithLp.toLp 2 f))⟩
  refine h.comp_left (τ := (RealForm.piLp (fun _ : D ↦ e₂) 2).adjoint
    (RealForm.piLp (fun _ : D' ↦ e₁) 2) (s 0)) hi (ht.mono fun a ha ↦ ?_) hC0 fun v ↦ ?_
  · rw [← torusMomentum_zero (N := K a)]
    refine Eq.trans ?_ (ha 0)
    beta_reduce
    rw [← hRt', RealForm.piLp_extendHom_withLpMap]
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun d ↦ ?_
    have h1 := PiLp.norm_adjoint_apply_le_columnL (e₂.cellL e₁ (s 0))
      (g := e₁.cellEquiv _ v) (M := ‖fun d ↦ e₁.toWithInner (v d)‖)
      (fun d' ↦ norm_le_pi_norm (fun d ↦ e₁.toWithInner (v d)) d') d
    rw [RealForm.adjoint_cellL] at h1
    exact h1.trans (by gcongr)

/-- **The transpose of an operator, applied to a field with a bounded mixed jet** (Supplement
`S-prop:current-terms`(d)). -/
theorem HasBoundedMixedPart.comp_adjoint_left
    {w : ∀ a, (Fin 4 × Site (K a) → E) × (Fin 4 × Site (K a) → E) → Y' a → E₁}
    {T : ∀ a, (Fin 4 × Site (K a) → E) →L[ℝ] (Y' a → E₁)}
    (h : HasBoundedMixedPart l c' e e₁ w T M)
    (hR : ∀ a, (translationL2 ℝ E₂ (Site (K a)) (Y a)).IsIntertwiningMap
      (translationL2 ℝ E₁ (Site (K a)) (Y' a)) (R a))
    (hs : HasFibreSymbol l c c' (fun a ↦
      (RealForm.piLp (fun _ ↦ e₂) 2).extendHom (RealForm.piLp (fun _ ↦ e₁) 2) (R a)) s)
    (hRt : ∀ a f, Rt a f = ((R a).adjoint (WithLp.toLp 2 f)).ofLp)
    (hC : ‖PiLp.columnL (e₂.cellL e₁ (s 0))‖ ≤ C) :
    HasBoundedMixedPart l c e e₂ (fun a p ↦ Rt a (w a p)) (fun a ↦ Rt a ∘L T a) (C * M) := by
  obtain ⟨B, hB, hw⟩ := h
  refine ⟨_, hB.comp_adjoint_left hR hs hRt hC, hw.mono fun a ha ↦ ?_⟩
  have h := ha.comp_contDiffAt (Rt a).contDiff.contDiffAt
  simp only [map_add] at h
  exact h

/-- **A family of transposes, applied to a field without linear part** (Supplement
`S-prop:current-terms`(d)): if the mixed jet of `w` is that of a bilinear map, only the value of
the family `k(x)` at `0` occurs in the mixed jet of `k(x) w(x, y)`. -/
theorem HasBoundedMixedPart.comp_adjoint_left_of_zero
    {w : ∀ a, (Fin 4 × Site (K a) → E) × (Fin 4 × Site (K a) → E) → Y' a → E₁}
    (h : HasBoundedMixedPart l c' e e₁ w (fun _ ↦ 0) M)
    {k : ∀ a, (Fin 4 × Site (K a) → E) → (Y' a → E₁) →L[ℝ] (Y a → E₂)}
    (hk : ∀ᶠ a in l, ContDiffAt ℝ 2 (k a) 0) (hk0 : ∀ᶠ a in l, k a 0 = Rt a)
    (hR : ∀ a, (translationL2 ℝ E₂ (Site (K a)) (Y a)).IsIntertwiningMap
      (translationL2 ℝ E₁ (Site (K a)) (Y' a)) (R a))
    (hs : HasFibreSymbol l c c' (fun a ↦
      (RealForm.piLp (fun _ ↦ e₂) 2).extendHom (RealForm.piLp (fun _ ↦ e₁) 2) (R a)) s)
    (hRt : ∀ a f, Rt a f = ((R a).adjoint (WithLp.toLp 2 f)).ofLp)
    (hC : ‖PiLp.columnL (e₂.cellL e₁ (s 0))‖ ≤ C) :
    HasBoundedMixedPart l c e e₂ (fun a p ↦ k a p.1 (w a p)) (fun _ ↦ 0) (C * M) := by
  obtain ⟨B, hB, hw⟩ := h
  refine ⟨_, hB.comp_adjoint_left hR hs hRt hC, ?_⟩
  filter_upwards [hw, hk, hk0] with a ha hka h0
  have h := ha.clm_apply_fst hka
  have hp : (ContinuousLinearMap.precomp (Y a → E₂)
      (0 : (Fin 4 × Site (K a) → E) →L[ℝ] (Y' a → E₁))).comp (fderiv ℝ (k a) 0) = 0 :=
    ContinuousLinearMap.ext fun x ↦ ContinuousLinearMap.ext fun y ↦
      map_zero (fderiv ℝ (k a) 0 x)
  rwa [hp, add_zero, h0, ContinuousLinearMap.comp_zero] at h

end CoreLean.WilsonLoop
