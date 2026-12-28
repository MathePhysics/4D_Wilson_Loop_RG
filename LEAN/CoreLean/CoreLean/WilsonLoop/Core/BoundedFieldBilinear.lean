module

public import CoreLean.WilsonLoop.Core.BoundedMomentumFunction
public import CoreLean.WilsonLoop.Core.ComponentField
public import CoreLean.WilsonLoop.Core.ComponentVertexFamilies
public import CoreLean.WilsonLoop.Core.OneLoopReindex
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormMapSMul

/-!
# Bilinear maps of the fields, bounded in the norm of the supremum

The vertex of the current term is read at the momenta `q` of the background `x` and `-q` of the
current `y` (Supplement `S-prop:current-terms`(d)).  A field `B(x, y)`, linear in both, has there
the momentum `0`.  The one-loop bounds of the operators give nothing at this momentum.  So for the
fields `w(x, y)` by which the operators of a step are multiplied, such as `H(U(x))ᵀ c(y)`, the
bounds are stated for the symbol `t(p)[u, u']` of `B` at every momentum `p` of `x`, for its values
and their derivatives in `p`, in the norm of the supremum on the cell.  They do not depend on the
number of the points of the cell.

## Main definitions

* `IsBoundedFieldSymbol₂`: the symbol of a bilinear map is bounded.
* `IsBoundedFieldMap₂`: bilinear maps of the fields with a bounded symbol.

## Main statements

* `IsBoundedFieldMap.pointwise₂`: the product of the images of two fields.
* `IsBoundedFieldMap₂.comp_left`: a linear map on the left, of which only the fibre at the momentum
  `0` occurs.
* `IsBoundedFieldMap₂.add`, `.const_smul`, `.sum`, `.funLeft`, `.comp_componentField`; the same for
  the linear maps `IsBoundedFieldMap`.

## References

* Supplement `S-prop:current-terms`(d), `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

open scoped LinearMap.ModuleTopology Topology

attribute [local instance] AddAction.prodSnd

/-! ### Bounded symbols of bilinear maps -/

section Symbol

variable {D D' Dz E E₁ E₂ V V₁ V₂ : Type*} [Fintype D] [Fintype D'] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup E₁]
  [InnerProductSpace ℝ E₁] [AddCommGroup V₁] [Module ℂ V₁] [NormedAddCommGroup E₂]
  [InnerProductSpace ℝ E₂] [AddCommGroup V₂] [Module ℂ V₂] {e : RealForm E V}
  {e₁ : RealForm E₁ V₁} {e₂ : RealForm E₂ V₂} {M M' : ℝ}

variable (e e₁) in
/-- **The symbol of a bilinear map of two fields of the coarse lattice is bounded in the norm of
the supremum on the cell** (Supplement `S-prop:current-terms`(d)): `t(p)` is periodic and
differentiable, and at the values of norm at most `1` on the cell its values and their derivatives
in the momentum are at most `M`, at every momentum. -/
structure IsBoundedFieldSymbol₂
    (t : EuclideanSpace ℝ (Fin 4) → (Dz → V) →ₗ[ℂ] (Dz → V) →ₗ[ℂ] (D → V₁)) (M : ℝ) : Prop where
  periodic : MomentumPeriodic t
  differentiable : ∀ u u', Differentiable ℝ fun p d ↦ e₁.toWithInner (t p u u' d)
  bound : ∀ u u', (∀ d, ‖e.toWithInner (u d)‖ ≤ 1) → (∀ d, ‖e.toWithInner (u' d)‖ ≤ 1) →
    IsBoundedMomentumFunction (fun p d ↦ e₁.toWithInner (t p u u' d)) M

namespace IsBoundedFieldSymbol₂

variable {t t' : EuclideanSpace ℝ (Fin 4) → (Dz → V) →ₗ[ℂ] (Dz → V) →ₗ[ℂ] (D → V₁)}

theorem nonneg (h : IsBoundedFieldSymbol₂ e e₁ t M) : 0 ≤ M :=
  (h.bound 0 0 (fun _ ↦ by simp [map_zero]) fun _ ↦ by simp [map_zero]).nonneg

/-- The coordinates of the symbol are continuous. -/
theorem continuous_coord [FiniteDimensional ℝ E₁] (h : IsBoundedFieldSymbol₂ e e₁ t M)
    (u u' : Dz → V) (ℓ : Module.Dual ℂ (D → V₁)) : Continuous fun p ↦ ℓ (t p u u') := by
  let L : (D → e₁.WithInner) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    (ℓ ∘ₗ (LinearEquiv.piCongrRight fun _ : D ↦ e₁.toWithInner.symm).toLinearMap)
  exact L.continuous.comp (h.differentiable u u').continuous

theorem mono (h : IsBoundedFieldSymbol₂ e e₁ t M) (hM : M ≤ M') :
    IsBoundedFieldSymbol₂ e e₁ t M' :=
  ⟨h.1, h.2, fun u u' hu hu' ↦ (h.3 u u' hu hu').mono hM⟩

theorem add (h : IsBoundedFieldSymbol₂ e e₁ t M) (h' : IsBoundedFieldSymbol₂ e e₁ t' M') :
    IsBoundedFieldSymbol₂ e e₁ (fun p ↦ t p + t' p) (M + M') where
  periodic ℓ hℓ p := by simp only [h.periodic ℓ hℓ p, h'.periodic ℓ hℓ p]
  differentiable u u' := (h.differentiable u u').add (h'.differentiable u u')
  bound u u' hu hu' := (h.bound u u' hu hu').add (h'.bound u u' hu hu')

/-- The linear map `τ` of the values on the cells, for the norms of the supremum. -/
private def cellSup [FiniteDimensional ℝ E₁] (e₁ : RealForm E₁ V₁) (e₂ : RealForm E₂ V₂)
    (τ : (D → V₁) →ₗ[ℂ] (D' → V₂)) : (D → e₁.WithInner) →L[ℝ] (D' → e₂.WithInner) :=
  (LinearMap.toContinuousLinearMap
    ((LinearEquiv.piCongrRight fun _ : D' ↦ e₂.toWithInner).toLinearMap ∘ₗ τ ∘ₗ
      (LinearEquiv.piCongrRight fun _ : D ↦ e₁.toWithInner.symm).toLinearMap)).restrictScalars ℝ

/-- **A linear map on the left**, bounded by `C` in the norm of the supremum. -/
theorem comp_left [FiniteDimensional ℝ E₁] (h : IsBoundedFieldSymbol₂ e e₁ t M)
    {τ : (D → V₁) →ₗ[ℂ] (D' → V₂)} {C : ℝ} (hC : 0 ≤ C)
    (hτ : ∀ v, ‖fun d ↦ e₂.toWithInner (τ v d)‖ ≤ C * ‖fun d ↦ e₁.toWithInner (v d)‖) :
    IsBoundedFieldSymbol₂ e e₂ (fun p ↦ (t p).compr₂ τ) (C * M) := by
  set L := cellSup e₁ e₂ τ
  have hL : ‖L‖ ≤ C := L.opNorm_le_bound hC fun v ↦
    hτ fun d ↦ e₁.toWithInner.symm (v d)
  have he (u u') : (fun p d ↦ e₂.toWithInner ((t p).compr₂ τ u u' d)) =
      fun p ↦ L fun d ↦ e₁.toWithInner (t p u u' d) := rfl
  exact ⟨fun ℓ hℓ p ↦ by simp only [h.periodic ℓ hℓ p],
    fun u u' ↦ he u u' ▸ L.differentiable.comp (h.differentiable u u'),
    fun u u' hu hu' ↦ he u u' ▸ (h.bound u u' hu hu').clm_comp L hL⟩

end IsBoundedFieldSymbol₂

end Symbol

/-! ### Bilinear maps with a bounded symbol -/

section Map

variable {D D' E E₁ E₂ V V₁ V₂ : Type*} [Fintype D] [Fintype D'] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup E₁]
  [InnerProductSpace ℝ E₁] [AddCommGroup V₁] [Module ℂ V₁] [NormedAddCommGroup E₂]
  [InnerProductSpace ℝ E₂] [AddCommGroup V₂] [Module ℂ V₂]

/-- **The complex bilinear extension of a bilinear map of two fields.** -/
def complexField₂ {X Y : Type*} [Fintype X] [Fintype Y] (e : RealForm E V) (e₁ : RealForm E₁ V₁)
    (B : (X → E) →L[ℝ] (X → E) →L[ℝ] (Y → E₁)) : (X → V) →ₗ[ℂ] (X → V) →ₗ[ℂ] (Y → V₁) :=
  (RealForm.pi fun _ : X ↦ e).extendLinear₂ (RealForm.pi fun _ : X ↦ e)
    (B.toLinearMap₁₂.compr₂ (RealForm.pi fun _ : Y ↦ e₁).incl)

section Complex

variable {X Y : Type*} [Fintype X] [Fintype Y] {e : RealForm E V} {e₁ : RealForm E₁ V₁}
  {e₂ : RealForm E₂ V₂}

/-- The extension is determined by the real fields. -/
theorem complexField₂_eq {B : (X → E) →L[ℝ] (X → E) →L[ℝ] (Y → E₁)}
    {S : (X → V) →ₗ[ℂ] (X → V) →ₗ[ℂ] (Y → V₁)}
    (h : ∀ x y, S ((RealForm.pi fun _ : X ↦ e).incl x) ((RealForm.pi fun _ : X ↦ e).incl y) =
      (RealForm.pi fun _ : Y ↦ e₁).incl (B x y)) : complexField₂ e e₁ B = S :=
  (RealForm.eq_extendLinear₂_of_incl_incl _ _ h).symm

@[simp]
theorem complexField₂_incl_incl (B : (X → E) →L[ℝ] (X → E) →L[ℝ] (Y → E₁)) (x y : X → E) :
    complexField₂ e e₁ B ((RealForm.pi fun _ : X ↦ e).incl x)
      ((RealForm.pi fun _ : X ↦ e).incl y) = (RealForm.pi fun _ : Y ↦ e₁).incl (B x y) :=
  RealForm.extendLinear₂_incl_incl _ _ _ _ _

/-- The extension of a composite with a linear map on the left. -/
theorem complexField₂_clm_comp {Y' : Type*} [Fintype Y']
    (B : (X → E) →L[ℝ] (X → E) →L[ℝ] (Y → E₁)) (T : (Y → E₁) →L[ℝ] (Y' → E₂)) :
    complexField₂ e e₂ ((ContinuousLinearMap.compL ℝ _ _ _ T).comp B) =
      (complexField₂ e e₁ B).compr₂ ((RealForm.pi fun _ : Y ↦ e₁).extendHom
        (RealForm.pi fun _ : Y' ↦ e₂) T.toLinearMap) :=
  complexField₂_eq fun x y ↦ by
    rw [LinearMap.compr₂_apply, complexField₂_incl_incl, RealForm.extendHom_incl]
    rfl

/-- The extension of a bilinear map which commutes with the translations does so. -/
theorem isIntertwiningMap_complexField₂ {H : Type*} [AddCommGroup H] [AddAction H X]
    [AddAction H Y] {B : (X → E) →L[ℝ] (X → E) →L[ℝ] (Y → E₁)}
    (hB : ∀ g x y, B (translation ℝ E H X g x) (translation ℝ E H X g y) =
      translation ℝ E₁ H Y g (B x y)) :
    (translation ℂ V H X).IsIntertwiningMap
      ((translation ℂ V H X).linHom (translation ℂ V₁ H Y)) (complexField₂ e e₁ B) := by
  refine isIntertwiningMap_linHom_iff.2 fun g x y ↦ ?_
  have key : (complexField₂ e e₁ B).compl₁₂ (translation ℂ V H X g) (translation ℂ V H X g) =
      (complexField₂ e e₁ B).compr₂ (translation ℂ V₁ H Y g) :=
    (RealForm.pi fun _ : X ↦ e).ext_incl fun a ↦ (RealForm.pi fun _ : X ↦ e).ext_incl fun b ↦ by
      rw [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply,
        ← RealForm.isComplexification_translation H X e g,
        ← RealForm.isComplexification_translation H X e g, complexField₂_incl_incl,
        complexField₂_incl_incl, hB, RealForm.isComplexification_translation H Y e₁ g]
  exact LinearMap.congr_fun₂ key x y

end Complex

variable {α : Type*} {K : α → ℕ} [∀ a, NeZero (K a)] {Y Y' : α → Type*}
  [∀ a, Fintype (Y a)] [∀ a, AddAction (Site (K a)) (Y a)]
  [∀ a, Fintype (Y' a)] [∀ a, AddAction (Site (K a)) (Y' a)]

/-- **A bilinear map of two fields of the top lattice, bounded in the norm of the supremum**
(Supplement `S-prop:current-terms`(d)): it commutes with the translations, and its values at the
Bloch waves of `q` and `-q` have a bounded symbol (`IsBoundedFieldSymbol₂`).  These values have the
momentum `0`, and the bounds hold at every `q`. -/
def IsBoundedFieldMap₂ (l : Filter α) (c : ∀ a, FundamentalChart (Site (K a)) D (Y a))
    (e : RealForm E V) (e₁ : RealForm E₁ V₁)
    (B : ∀ a, (Fin 4 × Site (K a) → E) →L[ℝ] (Fin 4 × Site (K a) → E) →L[ℝ] (Y a → E₁)) (M : ℝ) :
    Prop :=
  ∃ t : EuclideanSpace ℝ (Fin 4) →
      (Fin 4 × Unit → V) →ₗ[ℂ] (Fin 4 × Unit → V) →ₗ[ℂ] (D → V₁),
    IsBoundedFieldSymbol₂ e e₁ t M ∧
    (∀ a g x y, B a (translation ℝ E (Site (K a)) (Fin 4 × Site (K a)) g x)
      (translation ℝ E (Site (K a)) (Fin 4 × Site (K a)) g y) =
        translation ℝ E₁ (Site (K a)) (Y a) g (B a x y)) ∧
    ∀ᶠ a in l, ∀ q u u', blochRestrict ℂ (c a) (complexField₂ e e₁ (B a)
      (blochWave ((FundamentalChart.self (Site (K a))).prodSnd (Fin 4)) (planeWave q) u)
      (blochWave ((FundamentalChart.self (Site (K a))).prodSnd (Fin 4)) (planeWave (-q)) u')) =
        t (torusMomentum q) u u'

variable {l : Filter α} {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)}
  {e : RealForm E V} {e₁ : RealForm E₁ V₁} {e₂ : RealForm E₂ V₂} {M M' : ℝ}

/-- **The product of the images of two fields** of the coarse lattice, in the points of a finer one,
is bounded. -/
theorem IsBoundedFieldMap.pointwise₂ [FiniteDimensional ℝ E₁]
    [FiniteDimensional ℝ E₂] {E' V' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [AddCommGroup V'] [Module ℂ V'] {e' : RealForm E' V'}
    {T : ∀ a, (Fin 4 × Site (K a) → E) →L[ℝ] (Y a → E₁)}
    {T' : ∀ a, (Fin 4 × Site (K a) → E) →L[ℝ] (Y a → E₂)} {b : ℝ}
    (h : IsBoundedFieldMap l c e e₁ T M) (h' : IsBoundedFieldMap l c e e₂ T' M')
    {β : D → E₁ →L[ℝ] E₂ →L[ℝ] E'} (hb : 0 ≤ b)
    (hβ : ∀ d, ‖e₁.valueL₂ e₂ e' (complexDerivMap e₁ e₂ e' (β d))‖ ≤ b)
    {B : ∀ a, (Fin 4 × Site (K a) → E) →L[ℝ] (Fin 4 × Site (K a) → E) →L[ℝ] (Y a → E')}
    (hB : ∀ a x y z, B a x y z = β ((c a).equiv.symm z).2 (T a x z) (T' a y z)) :
    IsBoundedFieldMap₂ l c e e' B (2 * b * M * M') := by
  obtain ⟨t, ht, hT, hs⟩ := h
  obtain ⟨t', ht', hT', hs'⟩ := h'
  -- the product of the values on the cell, for the norms of the supremum
  let P : (D → e₁.WithInner) →L[ℝ] (D → e₂.WithInner) →L[ℝ] (D → e'.WithInner) :=
    LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ
      (fun f g d ↦ e₁.valueL₂ e₂ e' (complexDerivMap e₁ e₂ e' (β d)) (f d) (g d))
      (fun _ _ _ ↦ funext fun _ ↦ by simp) (fun _ _ _ ↦ funext fun _ ↦ by simp)
      (fun _ _ _ ↦ funext fun _ ↦ map_add _ _ _) fun _ _ _ ↦ funext fun _ ↦ by simp) b fun f g ↦
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun d ↦
          ((e₁.valueL₂ e₂ e' (complexDerivMap e₁ e₂ e' (β d))).le_opNorm₂ (f d) (g d)).trans
            (by gcongr; exacts [hβ d, norm_le_pi_norm f d, norm_le_pi_norm g d])
  have hP : ‖P‖ ≤ b := LinearMap.mkContinuous₂_norm_le _ hb _
  have hd' (u') : Differentiable ℝ fun p d ↦ e₂.toWithInner (t' (-p) u' d) :=
    (ht'.differentiable u').comp differentiable_id.neg
  refine ⟨fun p ↦ (pointwiseVertex e₁ e₂ e' β).compl₁₂ (t p) (t' (-p)),
    ⟨fun ℓ hℓ p ↦ ?_, fun u u' p ↦ ?_, fun u u' hu hu' ↦ ?_⟩, fun a g x y ↦ funext fun z ↦ ?_,
    (hs.and hs').mono fun a ha q u u' ↦ funext fun d ↦ ?_⟩
  · beta_reduce
    rw [ht.periodic ℓ hℓ, neg_add, ht'.periodic _ (neg_mem hℓ)]
  · exact (P.hasFDerivAt_of_bilinear (ht.differentiable u p).hasFDerivAt
      (hd' u' p).hasFDerivAt).differentiableAt
  · exact (ht.isBoundedMomentumFunction hu).bilinear
      (ht'.isBoundedMomentumFunction hu').comp_neg P hP
  · have hz : ((c a).equiv.symm (g.toAdd +ᵥ z)).2 = ((c a).equiv.symm z).2 := by
      obtain ⟨⟨h, d⟩, rfl⟩ := (c a).equiv.surjective z
      rw [(c a).vadd_equiv, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    refine (hB a _ _ z).trans (Eq.trans ?_ (hB a x y (g.toAdd +ᵥ z)).symm)
    rw [hz]
    exact congrArg₂ (fun v v' ↦ β ((c a).equiv.symm z).2 v v')
      (congrFun ((hT a).isIntertwining g x) z) (congrFun ((hT' a).isIntertwining g y) z)
  · set R := RealForm.pi fun _ : Fin 4 × Site (K a) ↦ e
    set z := (c a).equiv (0, d)
    have hz : ((c a).equiv.symm z).2 = d := by rw [Equiv.symm_apply_apply]
    have key : (complexField₂ e e' (B a)).compr₂ (LinearMap.proj z) =
        (complexDerivMap e₁ e₂ e' (β d)).compl₁₂
          (LinearMap.proj z ∘ₗ R.extendHom (RealForm.pi fun _ : Y a ↦ e₁) (T a).toLinearMap)
          (LinearMap.proj z ∘ₗ R.extendHom (RealForm.pi fun _ : Y a ↦ e₂) (T' a).toLinearMap) :=
      R.ext_incl fun x ↦ R.ext_incl fun y ↦ by
        rw [LinearMap.compr₂_apply, complexField₂_incl_incl, LinearMap.compl₁₂_apply,
          LinearMap.comp_apply, LinearMap.comp_apply, RealForm.extendHom_incl,
          RealForm.extendHom_incl, LinearMap.proj_apply, LinearMap.proj_apply,
          LinearMap.proj_apply, RealForm.pi_incl_apply, RealForm.pi_incl_apply,
          RealForm.pi_incl_apply, complexDerivMap_clm_incl, RealForm.extendHom_incl, hB, hz]
        rfl
    refine (LinearMap.congr_fun₂ key _ _).trans ?_
    have h₁ := congrFun (LinearMap.congr_fun (ha.1 q) u) d
    have h₂ := congrFun (LinearMap.congr_fun (ha.2 (-q)) u') d
    have hq : t' (torusMomentum (-q)) = t' (-torusMomentum q) := by
      have := ht'.periodic _ (torusMomentum_neg_add_mem_cubicLattice q) (-torusMomentum q)
      rwa [neg_add_cancel_comm_assoc] at this
    rw [hq] at h₂
    exact congrArg₂ (fun v v' ↦ complexDerivMap e₁ e₂ e' (β d) v v') h₁ h₂

namespace IsBoundedFieldMap₂

variable {B B' : ∀ a, (Fin 4 × Site (K a) → E) →L[ℝ] (Fin 4 × Site (K a) → E) →L[ℝ] (Y a → E₁)}

theorem mono (h : IsBoundedFieldMap₂ l c e e₁ B M) (hM : M ≤ M') :
    IsBoundedFieldMap₂ l c e e₁ B M' :=
  h.imp fun _ h ↦ ⟨h.1.mono hM, h.2⟩

theorem nonneg (h : IsBoundedFieldMap₂ l c e e₁ B M) : 0 ≤ M :=
  h.elim fun _ h ↦ h.1.nonneg

theorem add (h : IsBoundedFieldMap₂ l c e e₁ B M) (h' : IsBoundedFieldMap₂ l c e e₁ B' M') :
    IsBoundedFieldMap₂ l c e e₁ (fun a ↦ B a + B' a) (M + M') := by
  obtain ⟨t, ht, hB, hs⟩ := h
  obtain ⟨t', ht', hB', hs'⟩ := h'
  refine ⟨_, ht.add ht', fun a g x y ↦ ?_, (hs.and hs').mono fun a ha q u u' ↦ ?_⟩
  · simp only [_root_.add_apply, hB, hB', map_add]
  · have hc : complexField₂ e e₁ (B a + B' a) =
        complexField₂ e e₁ (B a) + complexField₂ e e₁ (B' a) :=
      complexField₂_eq fun x y ↦ by
        simp only [LinearMap.add_apply, complexField₂_incl_incl, _root_.add_apply,
          map_add]
    rw [hc, LinearMap.add_apply, LinearMap.add_apply, map_add, ha.1, ha.2]
    rfl

/-- **A linear map on the left**: only its fibre at the momentum `0` occurs, where it need be
bounded in the norm of the supremum. -/
theorem comp_left [FiniteDimensional ℝ E₁] (h : IsBoundedFieldMap₂ l c e e₁ B M)
    {T : ∀ a, (Y a → E₁) →L[ℝ] (Y' a → E₂)}
    (hT : ∀ a, (translation ℝ E₁ (Site (K a)) (Y a)).IsIntertwiningMap
      (translation ℝ E₂ (Site (K a)) (Y' a)) (T a).toLinearMap)
    {τ : (D → V₁) →ₗ[ℂ] (D' → V₂)} (hτ : ∀ᶠ a in l, blochFibre (c a) (c' a) (planeWave 0)
      ((RealForm.pi fun _ : Y a ↦ e₁).extendHom (RealForm.pi fun _ : Y' a ↦ e₂)
        (T a).toLinearMap) = τ) {C : ℝ} (hC : 0 ≤ C)
    (hτC : ∀ v, ‖fun d ↦ e₂.toWithInner (τ v d)‖ ≤ C * ‖fun d ↦ e₁.toWithInner (v d)‖) :
    IsBoundedFieldMap₂ l c' e e₂
      (fun a ↦ (ContinuousLinearMap.compL ℝ _ _ _ (T a)).comp (B a)) (C * M) := by
  obtain ⟨t, ht, hB, hs⟩ := h
  refine ⟨_, ht.comp_left hC hτC, fun a g x y ↦ ?_, (hs.and hτ).mono fun a ha q u u' ↦ ?_⟩
  · change T a (B a _ _) = _
    rw [hB]
    exact (hT a).isIntertwining g (B a x y)
  · have hmem := (isIntertwiningMap_complexField₂ (e := e) (e₁ := e₁)
      (hB a)).apply_apply_mem_isotypic (blochWave_mem_isotypic
        ((FundamentalChart.self (Site (K a))).prodSnd (Fin 4)) (planeWave q) u)
      (blochWave_mem_isotypic ((FundamentalChart.self (Site (K a))).prodSnd (Fin 4))
        (planeWave (-q)) u')
    rw [planeWave_neg, add_neg_cancel, ← planeWave_zero_eq_zero (n := K a), ← planeWave_neg]
      at hmem
    rw [complexField₂_clm_comp (e₁ := e₁), LinearMap.compr₂_apply, LinearMap.compr₂_apply,
      ← ha.1 q u u', ← ha.2, blochFibre_apply, blochWave_blochRestrict (c a) (planeWave 0) hmem]

/-- **The multiples by a real number.** -/
theorem const_smul [FiniteDimensional ℝ E₁] (h : IsBoundedFieldMap₂ l c e e₁ B M) (r : ℝ) :
    IsBoundedFieldMap₂ l c e e₁ (fun a ↦ r • B a) (|r| * M) := by
  refine h.comp_left (T := fun a ↦ r • ContinuousLinearMap.id ℝ (Y a → E₁))
    (τ := (r : ℂ) • LinearMap.id) (fun a ↦ ⟨fun _ _ ↦ rfl⟩) (.of_forall fun a ↦ ?_)
    (abs_nonneg r) fun v ↦ ?_
  · have he : (RealForm.pi fun _ : Y a ↦ e₁).extendHom (RealForm.pi fun _ : Y a ↦ e₁)
        (r • ContinuousLinearMap.id ℝ (Y a → E₁)).toLinearMap = (r : ℂ) • LinearMap.id :=
      (RealForm.pi fun _ : Y a ↦ e₁).ext_incl fun x ↦ by
        rw [RealForm.extendHom_incl]
        exact map_smul (RealForm.pi fun _ : Y a ↦ e₁).incl r x
    rw [he]
    exact LinearMap.ext fun v ↦ funext fun d ↦ by simp [blochFibre_apply]
  · have he : (fun d ↦ e₁.toWithInner (((r : ℂ) • (LinearMap.id : Module.End ℂ (D → V₁))) v d)) =
        (r : ℂ) • fun d ↦ e₁.toWithInner (v d) :=
      funext fun d ↦ e₁.toWithInner.map_smul (r : ℂ) (v d)
    rw [he, norm_smul, Complex.norm_real, Real.norm_eq_abs]

theorem neg [FiniteDimensional ℝ E₁] (h : IsBoundedFieldMap₂ l c e e₁ B M) :
    IsBoundedFieldMap₂ l c e e₁ (fun a ↦ -B a) M := by
  simpa using h.const_smul (-1)

theorem sub [FiniteDimensional ℝ E₁] (h : IsBoundedFieldMap₂ l c e e₁ B M)
    (h' : IsBoundedFieldMap₂ l c e e₁ B' M') :
    IsBoundedFieldMap₂ l c e e₁ (fun a ↦ B a - B' a) (M + M') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

/-- **The pull-back along maps of the cells**: the shifts by vectors of the lattice act on a field
of the momentum `0` as the identity, so the bound does not change. -/
theorem funLeft [FiniteDimensional ℝ E₁] (h : IsBoundedFieldMap₂ l c e e₁ B M)
    {φ : ∀ a, Y' a → Y a} {k : D' → Fin 4 → ℤ} {δ : D' → D}
    (hφ : ∀ a, IsCellReindex (c a) (c' a) (φ a) k δ) :
    IsBoundedFieldMap₂ l c' e e₁ (fun a ↦ (ContinuousLinearMap.compL ℝ _ _ _
      (ContinuousLinearMap.funLeft ℝ E₁ (φ a))).comp (B a)) M := by
  refine (h.comp_left (c' := c') (e₂ := e₁) (T := fun a ↦ ContinuousLinearMap.funLeft ℝ E₁ (φ a))
    (τ := reindexSymbol k δ 0) (C := 1) (fun a ↦ ⟨fun g f ↦ funext fun y ↦
      congrArg f ((hφ a).vadd g.toAdd y).symm⟩) (.of_forall fun a ↦ ?_) zero_le_one
        fun v ↦ ?_).mono (one_mul M).le
  · have he : (RealForm.pi fun _ : Y a ↦ e₁).extendHom (RealForm.pi fun _ : Y' a ↦ e₁)
        (ContinuousLinearMap.funLeft ℝ E₁ (φ a)).toLinearMap = LinearMap.funLeft ℂ V₁ (φ a) :=
      RealForm.pi_extendHom_funLeft e₁ (φ a)
    exact (congrArg _ he).trans ((blochFibre_funLeft_of_isCellReindex (hφ a) 0).trans
      (congrArg _ torusMomentum_zero))
  · rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun d ↦ ?_
    rw [reindexSymbol_apply, map_smul, norm_smul, norm_intPhase, one_mul]
    exact norm_le_pi_norm (fun d ↦ e₁.toWithInner (v d)) (δ d)

variable (l c e e₁) in
theorem zero : IsBoundedFieldMap₂ l c e e₁ (fun _ ↦ 0) 0 := by
  have h0 : IsBoundedMomentumFunction (fun _ : EuclideanSpace ℝ (Fin 4) ↦
      fun d : D ↦ e₁.toWithInner ((0 : D → V₁) d)) 0 := by
    have : (fun d : D ↦ e₁.toWithInner ((0 : D → V₁) d)) = 0 := funext fun _ ↦ map_zero _
    rw [this]
    exact ⟨fun _ _ _ ↦ rfl, differentiable_const _, fun _ ↦ norm_zero.le, fun p ↦ by simp⟩
  refine ⟨fun _ ↦ 0, ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ h0.differentiable, fun _ _ _ _ ↦ h0⟩,
    fun _ _ _ _ ↦ rfl, .of_forall fun a q u u' ↦ ?_⟩
  have hc : complexField₂ e e₁ (0 : (Fin 4 × Site (K a) → E) →L[ℝ]
      (Fin 4 × Site (K a) → E) →L[ℝ] (Y a → E₁)) = 0 :=
    complexField₂_eq fun x y ↦ (map_zero (RealForm.pi fun _ : Y a ↦ e₁).incl).symm
  rw [hc]
  rfl

theorem sum {ι : Type*} (s : Finset ι)
    {B : ι → ∀ a, (Fin 4 × Site (K a) → E) →L[ℝ] (Fin 4 × Site (K a) → E) →L[ℝ] (Y a → E₁)}
    {M : ι → ℝ} (h : ∀ i ∈ s, IsBoundedFieldMap₂ l c e e₁ (B i) (M i)) :
    IsBoundedFieldMap₂ l c e e₁ (fun a ↦ ∑ i ∈ s, B i a) (∑ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero l c e e₁
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

end IsBoundedFieldMap₂

/-! ### Sums and multiples of the linear maps -/

namespace IsBoundedFieldMap

variable {T T' : ∀ a, (Fin 4 × Site (K a) → E) →L[ℝ] (Y a → E₁)}

omit [∀ a, Fintype (Y a)] in
theorem nonneg (h : IsBoundedFieldMap l c e e₁ T M) : 0 ≤ M := h.elim fun _ h ↦ h.1.nonneg

variable (l c e e₁) in
omit [∀ a, Fintype (Y a)] in
theorem zero : IsBoundedFieldMap l c e e₁ (fun _ ↦ 0) 0 := by
  have h0 : (fun d : D ↦ e₁.toWithInner ((0 : D → V₁) d)) = 0 := funext fun _ ↦ map_zero _
  refine ⟨fun _ ↦ 0, ⟨fun _ _ _ ↦ rfl, continuous_const, fun _ ↦ differentiable_const _,
    fun _ _ _ ↦ ?_, fun _ _ p ↦ ?_⟩, fun _ ↦ ⟨fun _ _ ↦ rfl⟩, .of_forall fun a q ↦ ?_⟩
  · exact (congrArg Norm.norm h0).le.trans norm_zero.le
  · simp
  · have hc : (RealForm.pi fun _ : Fin 4 × Site (K a) ↦ e).extendHom
        (RealForm.pi fun _ : Y a ↦ e₁) (0 : (Fin 4 × Site (K a) → E) →ₗ[ℝ] (Y a → E₁)) = 0 :=
      (RealForm.pi fun _ : Fin 4 × Site (K a) ↦ e).ext_incl fun x ↦ by
        rw [RealForm.extendHom_incl]
        exact map_zero (RealForm.pi fun _ : Y a ↦ e₁).incl
    exact (congrArg _ hc).trans (LinearMap.ext fun u ↦ funext fun d ↦ by simp)

omit [∀ a, Fintype (Y a)] in
theorem mono (h : IsBoundedFieldMap l c e e₁ T M) (hM : M ≤ M') :
    IsBoundedFieldMap l c e e₁ T M' :=
  h.imp fun _ h ↦ ⟨⟨h.1.1, h.1.2, h.1.3, fun u hu p ↦ (h.1.4 u hu p).trans hM,
    fun u hu p ↦ (h.1.5 u hu p).trans hM⟩, h.2⟩

omit [∀ a, Fintype (Y a)] in
theorem add (h : IsBoundedFieldMap l c e e₁ T M) (h' : IsBoundedFieldMap l c e e₁ T' M') :
    IsBoundedFieldMap l c e e₁ (fun a ↦ T a + T' a) (M + M') := by
  obtain ⟨t, ht, hT, hs⟩ := h
  obtain ⟨t', ht', hT', hs'⟩ := h'
  have hb {u : Fin 4 × Unit → V} (hu : ∀ d, ‖e.toWithInner (u d)‖ ≤ 1) :=
    (ht.isBoundedMomentumFunction hu).add (ht'.isBoundedMomentumFunction hu)
  refine ⟨fun p ↦ t p + t' p, ⟨fun ℓ hℓ p ↦ by simp only [ht.periodic ℓ hℓ p, ht'.periodic ℓ hℓ p],
    ?_, fun u ↦ (ht.differentiable u).add (ht'.differentiable u), fun u hu ↦ (hb hu).norm_le,
    fun u hu ↦ (hb hu).norm_fderiv_le⟩, fun a ↦ ⟨fun g x ↦ ?_⟩, ?_⟩
  · have : ContinuousAdd ((Fin 4 × Unit → V) →ₗ[ℂ] (D → V₁)) := IsModuleTopology.toContinuousAdd ℂ _
    exact ht.continuous.add ht'.continuous
  · exact (congrArg₂ (· + ·) ((hT a).isIntertwining g x) ((hT' a).isIntertwining g x)).trans
      (map_add _ _ _).symm
  · refine (hs.add hs').mono fun a ha q ↦ ?_
    rw [← ha q]
    exact congrArg _ (map_add _ _ _)

omit [∀ a, Fintype (Y a)] in
theorem const_smul (h : IsBoundedFieldMap l c e e₁ T M) (r : ℝ) :
    IsBoundedFieldMap l c e e₁ (fun a ↦ r • T a) (|r| * M) := by
  obtain ⟨t, ht, hT, hs⟩ := h
  have hr : ‖(r • ContinuousLinearMap.id ℝ (D → e₁.WithInner))‖ ≤ |r| :=
    (norm_smul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
      ContinuousLinearMap.norm_id_le)
  have hb {u : Fin 4 × Unit → V} (hu : ∀ d, ‖e.toWithInner (u d)‖ ≤ 1) :=
    (ht.isBoundedMomentumFunction hu).clm_comp _ hr
  refine ⟨fun p ↦ (r : ℂ) • t p, ⟨fun ℓ hℓ p ↦ by simp only [ht.periodic ℓ hℓ p],
    ?_, fun u ↦ (ht.differentiable u).const_smul r, fun u hu ↦ (hb hu).norm_le,
    fun u hu ↦ (hb hu).norm_fderiv_le⟩, fun a ↦ ⟨fun g x ↦ ?_⟩, ?_⟩
  · have : ContinuousSMul ℂ ((Fin 4 × Unit → V) →ₗ[ℂ] (D → V₁)) :=
      IsModuleTopology.toContinuousSMul ℂ _
    exact ht.continuous.const_smul (r : ℂ)
  · exact (congrArg (r • ·) ((hT a).isIntertwining g x)).trans (map_smul _ _ _).symm
  · refine (hs.smul (r : ℂ)).mono fun a ha q ↦ ?_
    rw [← ha q]
    exact congrArg _ (RealForm.extendHom_real_smul _ _ r _)

end IsBoundedFieldMap

/-! ### Components of the fields -/

/-- The component `i` of the values on the one-point cell, as the component `ν`. -/
private def cellComponent (V : Type*) [AddCommGroup V] [Module ℂ V] (i ν : Fin 4) :
    (Fin 4 × Unit → V) →ₗ[ℂ] (Fin 4 × Unit → V) :=
  LinearMap.pi fun d ↦ if d.1 = ν then LinearMap.proj (i, d.2) else 0

private theorem cellComponent_apply (i ν : Fin 4) (u : Fin 4 × Unit → V) (d : Fin 4 × Unit) :
    cellComponent V i ν u d = if d.1 = ν then u (i, d.2) else 0 := by
  rw [cellComponent, LinearMap.pi_apply]
  split_ifs <;> rfl

private theorem norm_cellComponent_le (i ν : Fin 4) {u : Fin 4 × Unit → V}
    (hu : ∀ d, ‖e.toWithInner (u d)‖ ≤ 1) (d : Fin 4 × Unit) :
    ‖e.toWithInner (cellComponent V i ν u d)‖ ≤ 1 := by
  rw [cellComponent_apply]
  split_ifs
  · exact hu _
  · simp [map_zero]

/-- The component of a Bloch wave is the Bloch wave of the component. -/
private theorem extendHom_componentField_blochWave {n : ℕ} [NeZero n] (i ν : Fin 4)
    (χ : AddChar (Site n) ℂ) (u : Fin 4 × Unit → V) :
    (RealForm.pi fun _ : Fin 4 × Site n ↦ e).extendHom (RealForm.pi fun _ : Fin 4 × Site n ↦ e)
        (componentField E (Site n) i ν).toLinearMap
        (blochWave ((FundamentalChart.self (Site n)).prodSnd (Fin 4)) χ u) =
      blochWave ((FundamentalChart.self (Site n)).prodSnd (Fin 4)) χ (cellComponent V i ν u) := by
  have key : (RealForm.pi fun _ : Fin 4 × Site n ↦ e).extendHom
      (RealForm.pi fun _ : Fin 4 × Site n ↦ e) (componentField E (Site n) i ν).toLinearMap =
        LinearMap.pi fun b ↦ if b.1 = ν then LinearMap.proj (i, b.2) else 0 :=
    (RealForm.pi fun _ : Fin 4 × Site n ↦ e).ext_incl fun x ↦ funext fun b ↦ by
      rw [RealForm.extendHom_incl, RealForm.pi_incl_apply, LinearMap.pi_apply]
      change e.incl (componentField E (Site n) i ν x b) = _
      rw [componentField_apply]
      split_ifs
      · rfl
      · exact map_zero _
  rw [key]
  funext b
  obtain ⟨⟨h, κ, u₀⟩, rfl⟩ := ((FundamentalChart.self (Site n)).prodSnd (Fin 4)).equiv.surjective b
  have hb : ∀ (f : Fin 4 × Site n → V) (b : Fin 4 × Site n), (LinearMap.pi fun b : Fin 4 × Site n ↦
      if b.1 = ν then LinearMap.proj (R := ℂ) (φ := fun _ ↦ V) (i, b.2) else 0) f b =
        if b.1 = ν then f (i, b.2) else 0 := fun f b ↦ by
    rw [LinearMap.pi_apply]
    split_ifs <;> rfl
  rw [hb, blochWave_apply_equiv, cellComponent_apply]
  refine Eq.trans ?_ (smul_ite_zero _ _ _).symm
  exact ite_congr rfl (fun _ ↦ blochWave_apply_equiv
    ((FundamentalChart.self (Site n)).prodSnd (Fin 4)) χ u h (i, u₀)) fun _ ↦ rfl

private theorem componentField_translation {n : ℕ} (i ν : Fin 4) (g : Multiplicative (Site n))
    (x : Fin 4 × Site n → E) :
    componentField E (Site n) i ν (translation ℝ E (Site n) (Fin 4 × Site n) g x) =
      translation ℝ E (Site n) (Fin 4 × Site n) g (componentField E (Site n) i ν x) :=
  funext fun b ↦ by
    change _ = componentField E (Site n) i ν x (g.toAdd +ᵥ b)
    rw [componentField_apply, componentField_apply]
    rfl

/-- **A bilinear map read in one component of each field.** -/
theorem IsBoundedFieldMap₂.comp_componentField
    {B : ∀ a, (Fin 4 × Site (K a) → E) →L[ℝ] (Fin 4 × Site (K a) → E) →L[ℝ] (Y a → E₁)}
    (h : IsBoundedFieldMap₂ l c e e₁ B M) (i ν i' ν' : Fin 4) :
    IsBoundedFieldMap₂ l c e e₁ (fun a ↦ (B a).bilinearComp (componentField E (Site (K a)) i ν)
      (componentField E (Site (K a)) i' ν')) M := by
  obtain ⟨t, ht, hB, hs⟩ := h
  refine ⟨fun p ↦ (t p).compl₁₂ (cellComponent V i ν) (cellComponent V i' ν'),
    ⟨fun ℓ hℓ p ↦ by simp only [ht.periodic ℓ hℓ p], fun u u' ↦ ht.differentiable _ _,
      fun u u' hu hu' ↦ ht.bound _ _ (norm_cellComponent_le i ν hu)
        (norm_cellComponent_le i' ν' hu')⟩, fun a g x y ↦ ?_, hs.mono fun a ha q u u' ↦ ?_⟩
  · simp only [ContinuousLinearMap.bilinearComp_apply, componentField_translation, hB]
  · set R := RealForm.pi fun _ : Fin 4 × Site (K a) ↦ e
    have hc : complexField₂ e e₁ ((B a).bilinearComp (componentField E (Site (K a)) i ν)
        (componentField E (Site (K a)) i' ν')) = (complexField₂ e e₁ (B a)).compl₁₂
          (R.extendHom R (componentField E (Site (K a)) i ν).toLinearMap)
          (R.extendHom R (componentField E (Site (K a)) i' ν').toLinearMap) :=
      complexField₂_eq fun x y ↦ by
        rw [LinearMap.compl₁₂_apply, RealForm.extendHom_incl, RealForm.extendHom_incl,
          complexField₂_incl_incl]
        rfl
    rw [hc, LinearMap.compl₁₂_apply, extendHom_componentField_blochWave,
      extendHom_componentField_blochWave, ha]
    rfl

omit [∀ a, Fintype (Y a)] in
/-- **A map of the fields read in one component.** -/
theorem IsBoundedFieldMap.comp_componentField
    {T : ∀ a, (Fin 4 × Site (K a) → E) →L[ℝ] (Y a → E₁)}
    (h : IsBoundedFieldMap l c e e₁ T M) (i ν : Fin 4) :
    IsBoundedFieldMap l c e e₁ (fun a ↦ T a ∘L componentField E (Site (K a)) i ν) M := by
  obtain ⟨t, ht, hT, hs⟩ := h
  have hJ (a : α) : (translation ℝ E (Site (K a)) (Fin 4 × Site (K a))).IsIntertwiningMap
      (translation ℝ E (Site (K a)) (Fin 4 × Site (K a)))
        (componentField E (Site (K a)) i ν).toLinearMap :=
    ⟨fun g x ↦ componentField_translation i ν g x⟩
  refine ⟨fun p ↦ t p ∘ₗ cellComponent V i ν, ⟨fun ℓ hℓ p ↦ by simp only [ht.periodic ℓ hℓ p],
    (IsModuleTopology.continuous_of_linearMap
      (LinearMap.lcomp ℂ (D → V₁) (cellComponent V i ν))).comp ht.continuous,
    fun u ↦ ht.differentiable _, fun u hu ↦ ht.norm_le _ (norm_cellComponent_le i ν hu),
    fun u hu ↦ ht.norm_fderiv_le _ (norm_cellComponent_le i ν hu)⟩, fun a ↦ (hT a).comp (hJ a),
    hs.mono fun a ha q ↦ LinearMap.ext fun u ↦ ?_⟩
  have hc := RealForm.extendHom_comp (RealForm.pi fun _ : Fin 4 × Site (K a) ↦ e)
    (RealForm.pi fun _ : Fin 4 × Site (K a) ↦ e) (RealForm.pi fun _ : Y a ↦ e₁)
    (T a).toLinearMap (componentField E (Site (K a)) i ν).toLinearMap
  rw [LinearMap.comp_apply, ← ha q, blochFibre_apply, blochFibre_apply,
    ← extendHom_componentField_blochWave (e := e)]
  exact congrArg _ (LinearMap.congr_fun hc _)

end Map

end CoreLean.WilsonLoop
