module

public import CoreLean.WilsonLoop.Core.BlochFieldMap
public import CoreLean.WilsonLoop.Core.OneLoopVertexFamily
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.PiLpMul

/-!
# Multiplication by a field of a finer lattice as a one-loop vertex family

A field `z` on a finite union of cells acts on the `ℓ²` functions by a pointwise product
`f ↦ (x ↦ β_d(z(x), f(x)))`, with bilinear maps `β_d` which depend on the position `d` of `x` in
its cell only.  The vertices at the Bloch waves are the pointwise products on the cell.  If
`z = T B` is the image of a field `B` of the coarse lattice, and the image of a plane wave is
bounded on the cell in the norm of the supremum, with its derivative in the momentum, then the
family has one-loop bounds of the degree `0`, with a constant which does not depend on the number of
the points of the cell.

## Main definitions

* `pointwiseMul c β z`: the operator.
* `pointwiseSymbols`: the symbols of its vertices.
* `IsBoundedFieldSymbol`: the bounds of the images of the Bloch waves on the cell.
* `RealForm.valueL₂`: a bilinear map of the complexifications as a bounded one.

## Main statements

* `isBlochVertexFamilyAlong_pointwiseMul`: the operators are a Bloch vertex family in the field.
* `IsBoundedFieldSymbol.isOneLoopVertexFamily_pointwiseMul`: the one-loop bounds along `T B`.

## References

* Supplement `S-prop:current-terms`(d), `S-eq:vertex-symbols`, `S-sec:symbols` ("Symbols").
-/

@[expose] public section

open Filter Representation AddAction
open scoped Real

noncomputable section

namespace CoreLean.WilsonLoop

open scoped LinearMap.ModuleTopology

attribute [local instance] AddAction.prodSnd

section Values

variable {E E' E'' V V' V'' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [NormedAddCommGroup E'']
  [InnerProductSpace ℝ E''] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup V''] [Module ℂ V''] (e : RealForm E V) (e' : RealForm E' V')
  (e'' : RealForm E'' V'')

theorem _root_.RealForm.norm_toWithInner_incl (x : E) : ‖e.toWithInner (e.incl x)‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
    e.inner_toWithInner_incl_incl, real_inner_self_eq_norm_sq]
  exact Complex.ofReal_re _

/-- The values of a plane wave on the cell of the top lattice are bounded by its amplitude. -/
theorem norm_toWithInner_planeWaveCell_le (ν : Fin 4) (x : E) (d : Fin 4 × Unit) :
    ‖e.toWithInner (planeWaveCell e ν x d)‖ ≤ ‖x‖ := by
  rw [planeWaveCell, map_smul, norm_smul, e.norm_toWithInner_incl]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rcases eq_or_ne d.1 ν with h | h <;> simp [h]

/-- **A bilinear map of the complexifications as a bounded one**, for their inner products. -/
def _root_.RealForm.valueL₂ [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (B : V →ₗ[ℂ] V' →ₗ[ℂ] V'') :
    e.WithInner →L[ℂ] e'.WithInner →L[ℂ] e''.WithInner :=
  LinearMap.toContinuousLinearMap
    ((e'.valueL e'').toLinearMap ∘ₗ B ∘ₗ e.toWithInner.symm.toLinearMap)

@[simp]
theorem _root_.RealForm.valueL₂_apply_apply [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (B : V →ₗ[ℂ] V' →ₗ[ℂ] V'') (x : e.WithInner) (y : e'.WithInner) :
    e.valueL₂ e' e'' B x y = e''.toWithInner (B (e.toWithInner.symm x) (e'.toWithInner.symm y)) :=
  rfl

end Values

section Linear

variable {Z Vz V V₁ W W₁ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [AddCommGroup Vz]
  [Module ℂ Vz] [NormedAddCommGroup V] [NormedSpace ℝ V] [AddCommGroup V₁] [Module ℂ V₁]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [AddCommGroup W₁] [Module ℂ W₁] (ez : RealForm Z Vz)
  (e : RealForm V V₁) (e' : RealForm W W₁) (A : Z →L[ℝ] V →L[ℝ] W)

theorem complexDerivMap_clm_incl (z : Z) :
    complexDerivMap ez e e' A (ez.incl z) = e.extendHom e' (A z : V →ₗ[ℝ] W) := by
  rw [complexDerivMap_incl, A.fderiv]

/-- The second derivative of a linear function vanishes. -/
theorem complexDeriv₂Map_clm : complexDeriv₂Map ez e e' A = 0 := by
  have h : fderiv ℝ (fderiv ℝ A) 0 = 0 := by
    rw [show fderiv ℝ A = fun _ ↦ A from funext fun _ ↦ A.fderiv, fderiv_const_apply]
  refine ez.ext_incl fun x ↦ ez.ext_incl fun y ↦ ?_
  simp [h]

end Linear

variable {D E₁ E₀ E₀' V₁ V₀ V₀' : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
  [NormedAddCommGroup E₀'] [InnerProductSpace ℝ E₀']
  [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₀'] [Module ℂ V₀']
  (e₁ : RealForm E₁ V₁) (e₀ : RealForm E₀ V₀) (e₀' : RealForm E₀' V₀')

/-- The complex extension of a pointwise product is the pointwise product of the complex
extensions. -/
theorem complexDerivMap_pointwiseL {Y : Type*} [Fintype Y] (β : Y → E₁ →L[ℝ] E₀ →L[ℝ] E₀')
    (z : Y → V₁) (f : Y → V₀) (y : Y) :
    complexDerivMap (RealForm.pi fun _ : Y ↦ e₁) (RealForm.piLp (fun _ : Y ↦ e₀) 2)
        (RealForm.piLp (fun _ : Y ↦ e₀') 2) (PiLp.pointwiseL β) z f y =
      complexDerivMap e₁ e₀ e₀' (β y) (z y) (f y) := by
  have h : (complexDerivMap (RealForm.pi fun _ : Y ↦ e₁) (RealForm.piLp (fun _ : Y ↦ e₀) 2)
        (RealForm.piLp (fun _ : Y ↦ e₀') 2) (PiLp.pointwiseL β)).compr₂ (LinearMap.proj y) =
      (complexDerivMap e₁ e₀ e₀' (β y)).compl₁₂ (LinearMap.proj y) (LinearMap.proj y) := by
    refine (RealForm.pi fun _ : Y ↦ e₁).ext_incl fun x ↦
      (RealForm.piLp (fun _ : Y ↦ e₀) 2).ext_incl fun g ↦ ?_
    rw [LinearMap.compr₂_apply, complexDerivMap_clm_incl, RealForm.extendHom_incl,
      LinearMap.compl₁₂_apply, LinearMap.proj_apply, LinearMap.proj_apply]
    exact ((LinearMap.congr_fun (complexDerivMap_clm_incl e₁ e₀ e₀' (β y) (x y)) _).trans
      (e₀.extendHom_incl e₀' _ (g y))).symm
  exact LinearMap.congr_fun₂ h z f

/-- **Multiplication by a field** `z` on the cells: `(z · f)(x) = β_d(z(x), f(x))` for the position
`d` of `x` in its cell. -/
def pointwiseMul {H Y : Type*} [AddGroup H] [AddAction H Y] [Fintype Y] (c : FundamentalChart H D Y)
    (β : D → E₁ →L[ℝ] E₀ →L[ℝ] E₀') :
    (Y → E₁) →L[ℝ] PiLp 2 (fun _ : Y ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y ↦ E₀' :=
  PiLp.pointwiseL fun y ↦ β (c.equiv.symm y).2

@[simp]
theorem pointwiseMul_apply_apply {H Y : Type*} [AddGroup H] [AddAction H Y] [Fintype Y]
    (c : FundamentalChart H D Y) (β : D → E₁ →L[ℝ] E₀ →L[ℝ] E₀') (z : Y → E₁)
    (f : PiLp 2 fun _ : Y ↦ E₀) (y : Y) :
    pointwiseMul c β z f y = β (c.equiv.symm y).2 (z y) (f y) :=
  rfl

/-- **The vertices of the multiplication by a field** at a Bloch wave with the values `u` on the
cell: the pointwise product with `u`, at every quasi-momentum. -/
def pointwiseVertex (β : D → E₁ →L[ℝ] E₀ →L[ℝ] E₀') : (D → V₁) →ₗ[ℂ] (D → V₀) →ₗ[ℂ] (D → V₀') :=
  LinearMap.mk₂ ℂ (fun u f d ↦ complexDerivMap e₁ e₀ e₀' (β d) (u d) (f d))
    (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
    fun _ _ _ ↦ by ext; simp

/-- **The symbols of the multiplication by a field** (Supplement `S-eq:vertex-symbols`): there is
no value at `0` and no vertex of second order. -/
@[simps]
def pointwiseSymbols (β : D → E₁ →L[ℝ] E₀ →L[ℝ] E₀') : BlochVertexSymbols D V₁ D V₀ D V₀' where
  f₀ _ := 0
  g₁ _ _ := pointwiseVertex e₁ e₀ e₀' β
  g₁' _ _ := pointwiseVertex e₁ e₀ e₀' β
  g₁₀ _ := pointwiseVertex e₁ e₀ e₀' β
  g₂ _ _ := 0

section Family

variable {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)] {Y : α → Type*}
  [∀ a, Fintype (Y a)] [∀ a, AddAction (Site (K a)) (Y a)]
  {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}

/-- The fibre of the vertex at a Bloch wave. -/
theorem blochFibre_complexDerivMap_pointwiseMul {H Y : Type*} [AddCommGroup H] [AddAction H Y]
    [Fintype Y] (c : FundamentalChart H D Y) (β : D → E₁ →L[ℝ] E₀ →L[ℝ] E₀') (χ χ' : AddChar H ℂ)
    (u : D → V₁) :
    blochFibre c c χ' (complexDerivMap (RealForm.pi fun _ : Y ↦ e₁)
      (RealForm.piLp (fun _ : Y ↦ e₀) 2) (RealForm.piLp (fun _ : Y ↦ e₀') 2) (pointwiseMul c β)
        (blochWave c χ u)) = pointwiseVertex e₁ e₀ e₀' β u := by
  refine LinearMap.ext fun f ↦ funext fun d ↦ ?_
  rw [blochFibre_apply, blochRestrict_apply, pointwiseMul, complexDerivMap_pointwiseL]
  simp [pointwiseVertex]

/-- **The multiplication by a field is a Bloch vertex family** (Supplement `S-sec:symbols`,
"Symbols", `S-eq:vertex-symbols`), for the translations of the fields, with the symbols
`pointwiseSymbols`. -/
theorem isBlochVertexFamilyAlong_pointwiseMul (β : D → E₁ →L[ℝ] E₀ →L[ℝ] E₀') :
    IsBlochVertexFamilyAlong l c c c (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2)
      (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀') 2) (fun a ↦ RealForm.pi fun _ : Y a ↦ e₁)
      (fun a ↦ translation ℝ E₁ (Site (K a)) (Y a))
      (fun a ↦ translationL2 ℝ E₀ (Site (K a)) (Y a))
      (fun a ↦ translationL2 ℝ E₀' (Site (K a)) (Y a))
      (fun a _ z ↦ pointwiseMul (c a) β z) (pointwiseSymbols e₁ e₀ e₀' β) where
  isComplexification_left _ := RealForm.isComplexification_translationL2 _ _ _
  isComplexification_right _ := RealForm.isComplexification_translationL2 _ _ _
  isCovariantNear := .of_forall fun a _ g ↦ .of_forall fun z ↦
    eq_linHom_apply_iff.2 <| LinearMap.ext fun f ↦ PiLp.ext fun y ↦ by
      obtain ⟨⟨h, d⟩, rfl⟩ := (c a).equiv.surjective y
      have hd : ((c a).equiv.symm (g.toAdd +ᵥ (c a).equiv (h, d))).2 = d := by
        rw [(c a).vadd_equiv, Equiv.symm_apply_apply]
      change β ((c a).equiv.symm ((c a).equiv (h, d))).2 _ _ =
        β ((c a).equiv.symm (g.toAdd +ᵥ (c a).equiv (h, d))).2 _ _
      rw [hd, Equiv.symm_apply_apply]
      rfl
  contDiffAt := .of_forall fun a _ ↦ (pointwiseMul (c a) β).contDiff.contDiffAt
  symbol_zero := (IsTorusSymbolAlong.const _ 0).congr
    (fun _ _ _ ↦ by rw [map_zero, ContinuousLinearMap.toLinearMap_zero, map_zero, blochFibre_zero])
    fun _ _ ↦ rfl
  isComplexification_field _ := RealForm.isComplexification_translation _ _ _
  hasBlochVertexSymbols :=
    { vertex u := (IsTorusSymbolAlong.const _ _).congr
        (fun a q' q ↦ (blochFibre_complexDerivMap_pointwiseMul e₁ e₀ e₀' (c a) β _ _ u).symm)
        fun _ _ ↦ rfl
      vertex' u := (IsTorusSymbolAlong.const _ _).congr
        (fun a q' q ↦ (blochFibre_complexDerivMap_pointwiseMul e₁ e₀ e₀' (c a) β _ _ u).symm)
        fun _ _ ↦ rfl
      vertex₀ u := (IsTorusSymbolAlong.const _ _).congr
        (fun a q' q ↦ (blochFibre_complexDerivMap_pointwiseMul e₁ e₀ e₀' (c a) β _ _ u).symm)
        fun _ _ ↦ rfl
      vertex₂ u u' := (IsTorusSymbolAlong.const _ 0).congr
        (fun a q' q ↦ by rw [complexDeriv₂Map_clm]; simp) fun _ _ ↦ rfl }

end Family

/-! ### Fields with a bounded symbol -/

/-- **The symbol of a map from the fields of the coarse lattice to those of a finer one is bounded
in the norm of the supremum on the cell** (Supplement `S-prop:current-terms`(d)): `t(p)` is periodic
and differentiable, and at the Bloch waves with values of norm at most `1` its values and their
derivatives in the momentum are at most `M`. -/
structure IsBoundedFieldSymbol [Fintype D] {Dz E V : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [AddCommGroup V] [Module ℂ V] (e : RealForm E V) (e₁ : RealForm E₁ V₁)
    (t : EuclideanSpace ℝ (Fin 4) → (Dz → V) →ₗ[ℂ] (D → V₁)) (M : ℝ) : Prop where
  periodic : MomentumPeriodic t
  continuous : Continuous t
  differentiable : ∀ u, Differentiable ℝ fun p d ↦ e₁.toWithInner (t p u d)
  norm_le : ∀ u, (∀ d, ‖e.toWithInner (u d)‖ ≤ 1) → ∀ p, ‖fun d ↦ e₁.toWithInner (t p u d)‖ ≤ M
  norm_fderiv_le : ∀ u, (∀ d, ‖e.toWithInner (u d)‖ ≤ 1) → ∀ p,
    ‖fderiv ℝ (fun p d ↦ e₁.toWithInner (t p u d)) p‖ ≤ M

namespace IsBoundedFieldSymbol

variable [Fintype D] {Dz E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup V] [Module ℂ V] {e : RealForm E V} {e₁ : RealForm E₁ V₁} {e₀ : RealForm E₀ V₀}
  {e₀' : RealForm E₀' V₀'} {M : ℝ}

theorem nonneg {t : EuclideanSpace ℝ (Fin 4) → (Dz → V) →ₗ[ℂ] (D → V₁)}
    (h : IsBoundedFieldSymbol e e₁ t M) : 0 ≤ M :=
  (norm_nonneg _).trans (h.norm_le 0 (fun _ ↦ by simp [map_zero]) 0)

variable [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₀]
  {t : EuclideanSpace ℝ (Fin 4) → (Fin 4 × Unit → V) →ₗ[ℂ] (D → V₁)}
  {β : D → E₁ →L[ℝ] E₀ →L[ℝ] E₀'} {b : ℝ}

/-- **The vertices of the multiplication by a field with a bounded symbol** have the degree `0`
(Supplement `S-prop:current-terms`(d)). -/
theorem hasOneLoopDegree_pointwiseSymbols (h : IsBoundedFieldSymbol e e₁ t M) (hb : 0 ≤ b)
    (hβ : ∀ d, ‖e₁.valueL₂ e₀ e₀' (complexDerivMap e₁ e₀ e₀' (β d))‖ ≤ b) :
    (((pointwiseSymbols e₁ e₀ e₀' β).compFieldMap t 0).toVertexSymbols e).HasOneLoopDegree e₀ e₀'
      0 0 (b * M) := by
  set B : (D → e₁.WithInner) →L[ℂ] _ :=
    PiLp.pointwiseL fun d ↦ e₁.valueL₂ e₀ e₀' (complexDerivMap e₁ e₀ e₀' (β d))
  have hB : ‖B.restrictScalars ℝ‖ ≤ b := (ContinuousLinearMap.norm_restrictScalars B).trans_le
    ((PiLp.norm_pointwiseL_le _).trans ((pi_norm_le_iff_of_nonneg hb).2 hβ))
  have hM := mul_nonneg hb h.nonneg
  have key (g : EuclideanSpace ℝ (Fin 4) → D → e₁.WithInner) (hp : MomentumPeriodic g)
      (hd : Differentiable ℝ g) (hg : ∀ p, ‖g p‖ ≤ M) (hg' : ∀ p, ‖fderiv ℝ g p‖ ≤ M) {r : ℝ}
      (hr : 0 = r) :
      IsOneLoopTorusSymbol r (b * M) fun _ p : EuclideanSpace ℝ (Fin 4) ↦ B (g p) := by
    subst hr
    exact ((isOneLoopTorusSymbol_external hp hd hg hg').clm_comp (B.restrictScalars ℝ)).mono
      (mul_le_mul_of_nonneg_right hB h.nonneg)
  have hv (q p : EuclideanSpace ℝ (Fin 4)) (u : Fin 4 × Unit → V) :
      e₀.cellL e₀' (pointwiseVertex e₁ e₀ e₀' β (t p u)) =
        B fun d ↦ e₁.toWithInner (t p u d) := by
    ext f d
    rfl
  have hu (ν : Fin 4) (X : E) (hX : ‖X‖ ≤ 1) (d : Fin 4 × Unit) :
      ‖e.toWithInner (planeWaveCell e ν X d)‖ ≤ 1 :=
    (norm_toWithInner_planeWaveCell_le e ν X d).trans hX
  refine ⟨?_, fun ν X hX ↦ ?_, fun μ X hX ↦ ?_, fun μ ν X hX ↦
    ⟨_, _, .zero hM, .zero hM, fun q p ↦ ?_⟩⟩
  · have h0 (q : EuclideanSpace ℝ (Fin 4)) : e₀.cellL e₀'
        ((((pointwiseSymbols e₁ e₀ e₀' β).compFieldMap t 0).toVertexSymbols e).f₀ q) = 0 :=
      map_zero _
    simp only [h0]
    exact (isSingularFactor_const _).mono (by simpa using hM)
  · exact key _ (fun ℓ hℓ p ↦ by rw [h.periodic ℓ hℓ]) (h.differentiable _)
      (h.norm_le _ (hu ν X hX)) (h.norm_fderiv_le _ (hu ν X hX)) (by simp)
  · refine key (fun p d ↦ e₁.toWithInner (t (-p) (planeWaveCell e μ X) d)) (fun ℓ hℓ p ↦ ?_)
      ((h.differentiable _).comp differentiable_id.neg) (fun p ↦ h.norm_le _ (hu μ X hX) (-p))
      (fun p ↦ ?_) (by simp)
    · beta_reduce
      rw [neg_add, h.periodic _ (neg_mem hℓ)]
    · have hn := ((h.differentiable (planeWaveCell e μ X) (-p)).hasFDerivAt.comp p
        (hasFDerivAt_id p).neg).fderiv
      refine (congrArg Norm.norm hn).trans_le (((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) ?_)).trans (h.norm_fderiv_le _ (hu μ X hX) (-p)))
      rw [norm_neg]
      exact ContinuousLinearMap.norm_id_le
  · rw [add_zero]
    refine (congrArg (e₀.cellL e₀') ?_).trans (map_zero (e₀.cellL e₀'))
    exact (zero_add _).trans (map_zero (pointwiseVertex e₁ e₀ e₀' β))

/-- **The multiplication by the image of a field of the coarse lattice is a one-loop vertex
family** (Supplement `S-prop:current-terms`(d), `S-eq:vertex-symbols`) of the degree `0`: for maps
`T_a` of the fields which commute with the translations and have a bounded symbol, with the bound
`M` of it and the bound `b` of the bilinear maps `β_d`, whatever the number of the points of the
cell. -/
theorem isOneLoopVertexFamily_pointwiseMul [FiniteDimensional ℝ E]
    (h : IsBoundedFieldSymbol e e₁ t M) (hb : 0 ≤ b)
    (hβ : ∀ d, ‖e₁.valueL₂ e₀ e₀' (complexDerivMap e₁ e₀ e₀' (β d))‖ ≤ b)
    {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)] {Y : α → Type*}
    [∀ a, Fintype (Y a)] [∀ a, AddAction (Site (K a)) (Y a)]
    {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
    {T : ∀ a, (Fin 4 × Site (K a) → E) →L[ℝ] (Y a → E₁)}
    (hT : ∀ a, (translation ℝ E (Site (K a)) (Fin 4 × Site (K a))).IsIntertwiningMap
      (translation ℝ E₁ (Site (K a)) (Y a)) (T a).toLinearMap)
    (ht : HasFibreSymbol l (fun a ↦ (FundamentalChart.self (Site (K a))).prodSnd (Fin 4)) c
      (fun a ↦ (RealForm.pi fun _ : Fin 4 × Site (K a) ↦ e).extendHom
        (RealForm.pi fun _ : Y a ↦ e₁) (T a).toLinearMap) t) :
    IsOneLoopVertexFamily l c c e₀ e₀' (fun a ↦ translationL2 ℝ E₀ (Site (K a)) (Y a))
      (fun a ↦ translationL2 ℝ E₀' (Site (K a)) (Y a))
      (fun a _ B ↦ pointwiseMul (c a) β (T a B)) 0 0 (b * M) := by
  have := e₁.finiteDimensional_complex
  have hB := (isBlochVertexFamilyAlong_pointwiseMul (l := l) (c := c) e₁ e₀ e₀' β).comp_field
    (isShiftReading_torusSymbolRegularSet _)
    (cz₁ := fun a ↦ (FundamentalChart.self (Site (K a))).prodSnd (Fin 4))
    (ez₁ := fun a ↦ RealForm.pi fun _ : Fin 4 × Site (K a) ↦ e)
    (ζ₁ := fun a ↦ translation ℝ E (Site (K a)) (Fin 4 × Site (K a)))
    (fun _ ↦ RealForm.isComplexification_translation _ _ _) (T := T) hT ht h.periodic
    (h.continuous.comp continuous_snd).continuousOn
  exact ⟨_, IsBlochVertexFamilyAlong.isVertexFamilyAlong hB,
    h.hasOneLoopDegree_pointwiseSymbols hb hβ⟩

end IsBoundedFieldSymbol

end CoreLean.WilsonLoop
