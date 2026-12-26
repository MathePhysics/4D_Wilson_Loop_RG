module

public import CoreLean.WilsonLoop.Core.FibreSymbolAdjoint
public import CoreLean.WilsonLoop.Core.OneLoopReindex

/-!
# Products of maps of the fields with bounded symbols

The symbols which are bounded in the norm of the supremum on the cells, with their first derivative
in the momentum (`IsBoundedFieldSymbol`; Supplement `S-prop:current-terms`(d)), are the
differentiable families of operators for these norms.  So they are closed under products, and under
the adjoint with the weight of a cell: the pairing of two fields on the cell is at most the number
of the points of the cell times their suprema, whatever that number is.

## Main definitions

* `RealForm.supL`: a linear map of the functions on two finite sets as an operator for the norms of
  the supremum.

## Main statements

* `isBoundedFieldSymbol_iff`: the bounds of a symbol are those of the family of these operators.
* `IsBoundedFieldSymbol.comp`, `IsBoundedFieldMap.comp`: the product `T R`, with the bound
  `2 M M'`.
* `IsBoundedFieldSymbol.adjoint`: the adjoint `r t(p)^*`, with the bound `C M` if `r` times the
  number of the points of the cell is at most `C`.
* `IsBoundedFieldMap.adjoint_comp`: the product `r Tᵀ R`, with the bound `2 C M M'`.

## References

* Supplement `S-prop:current-terms`(d), `S-sec:symbols` ("Symbols").
-/

@[expose] public section

open Filter Representation AddAction
open scoped InnerProductSpace

noncomputable section

/-- **A family of operators on a space of finite dimension is differentiable if its values are.** -/
theorem differentiable_of_clm_apply {P W W' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] [NormedAddCommGroup W']
    [NormedSpace ℂ W'] {T : P → W →L[ℂ] W'} (h : ∀ x, Differentiable ℝ fun p ↦ T p x) :
    Differentiable ℝ T := by
  let b := Module.finBasis ℂ W
  have hT : T = fun p ↦ ∑ i, ContinuousLinearMap.smulRightL ℂ W W'
      (LinearMap.toContinuousLinearMap (b.coord i)) (T p (b i)) := by
    funext p
    refine ContinuousLinearMap.ext fun x ↦ ?_
    conv_lhs => rw [← b.sum_repr x, map_sum]
    simp
  rw [hT]
  exact Differentiable.fun_sum fun i _ ↦ ((ContinuousLinearMap.smulRightL ℂ W W'
    (LinearMap.toContinuousLinearMap (b.coord i))).restrictScalars ℝ).differentiable.comp (h (b i))

namespace RealForm

variable {D D' D'' E E' E'' V V' V'' : Type*} [Finite D] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [AddCommGroup V'] [Module ℂ V']
  [NormedAddCommGroup E''] [InnerProductSpace ℝ E''] [AddCommGroup V''] [Module ℂ V'']
  (e : RealForm E V) (e' : RealForm E' V') (e'' : RealForm E'' V'')

/-- **A linear map of the functions on two finite sets as an operator for the norms of the
supremum**, the values with the norms of the complexifications. -/
def supL [Finite D'] :
    ((D → V) →ₗ[ℂ] (D' → V')) ≃ₗ[ℂ] ((D → e.WithInner) →L[ℂ] (D' → e'.WithInner)) :=
  (LinearEquiv.piCongrRight fun _ ↦ e.toWithInner).arrowCongr
    (LinearEquiv.piCongrRight fun _ ↦ e'.toWithInner) ≪≫ₗ LinearMap.toContinuousLinearMap

@[simp]
theorem supL_apply [Finite D'] (T : (D → V) →ₗ[ℂ] (D' → V')) (f : D → e.WithInner) (d : D') :
    e.supL e' T f d = e'.toWithInner (T (fun d ↦ e.toWithInner.symm (f d)) d) :=
  rfl

/-- **The adjoint for the inner products of the cells in the norms of the supremum**: the pairing of
two functions is at most the number of the points times the suprema. -/
theorem norm_supL_adjoint_le {D D' : Type*} [Fintype D] [Fintype D'] [FiniteDimensional ℝ E']
    (T : (D → V) →ₗ[ℂ] (D' → V')) :
    ‖e'.supL e ((RealForm.piLp (fun _ : D ↦ e) 2).adjoint (RealForm.piLp (fun _ : D' ↦ e') 2) T)‖ ≤
      Fintype.card D' * ‖e.supL e' T‖ := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun d ↦ ?_
  set z := e'.supL e ((RealForm.piLp (fun _ : D ↦ e) 2).adjoint
    (RealForm.piLp (fun _ : D' ↦ e') 2) T) y d
  have h : ⟪z, z⟫_ℂ = ∑ d', ⟪e.supL e' T (Pi.single d z) d', y d'⟫_ℂ := by
    have h1 := ContinuousLinearMap.adjoint_inner_right (e.cellL e' T)
      (WithLp.toLp 2 (Pi.single d z)) (WithLp.toLp 2 y)
    rw [adjoint_cellL, PiLp.inner_apply, PiLp.inner_apply, Finset.sum_eq_single d
      (fun d' _ h ↦ by
        rw [PiLp.toLp_apply, Pi.single_eq_of_ne h, inner_zero_left]) (by simp),
      PiLp.toLp_apply, Pi.single_eq_same] at h1
    exact h1
  have h2 : ‖z‖ ^ 2 ≤ Fintype.card D' * (‖e.supL e' T‖ * ‖z‖ * ‖y‖) := by
    have h1 : ‖⟪z, z⟫_ℂ‖ = ‖z‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      simp
    rw [← h1, h]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun d' _ ↦ ?_).trans_eq
      (nsmul_eq_mul _ _))
    refine (norm_inner_le_norm _ _).trans (mul_le_mul ((norm_le_pi_norm _ d').trans
      ((ContinuousLinearMap.le_opNorm _ _).trans_eq ?_)) (norm_le_pi_norm y d') (norm_nonneg _)
        (by positivity))
    rw [Pi.norm_single]
  obtain h0 | h0 := (norm_nonneg z).eq_or_lt
  · rw [← h0]
    positivity
  · refine le_of_mul_le_mul_right ?_ h0
    linarith [h2, sq ‖z‖]

end RealForm

/-- An operator over `ℂ` is bounded by its values at the unit vectors. -/
private theorem opNorm_le_of_unit {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup W'] [NormedSpace ℂ W'] {A : W →L[ℂ] W'} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x, ‖x‖ ≤ 1 → ‖A x‖ ≤ M) : ‖A‖ ≤ M := by
  rw [← ContinuousLinearMap.norm_restrictScalars (𝕜' := ℝ)]
  exact ContinuousLinearMap.opNorm_le_of_unit_norm hM fun x hx ↦ h x hx.le

/-- The composition of operators over `ℂ`, as a real bilinear map. -/
private def compRe (W W' W'' : Type*) [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup W'] [NormedSpace ℂ W'] [NormedAddCommGroup W''] [NormedSpace ℂ W''] :
    (W' →L[ℂ] W'') →L[ℝ] (W →L[ℂ] W') →L[ℝ] (W →L[ℂ] W'') :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ (fun A B ↦ A ∘L B)
    (fun _ _ _ ↦ ContinuousLinearMap.add_comp _ _ _)
    (fun _ _ _ ↦ ContinuousLinearMap.smul_comp _ _ _)
    (fun _ _ _ ↦ ContinuousLinearMap.comp_add _ _ _)
    fun c A B ↦ ContinuousLinearMap.ext fun x ↦ by simp) 1
    fun A B ↦ by simpa using A.opNorm_comp_le B

/-- The bounds of a product and of its derivative. -/
private theorem bilinear_bounds {P X Y Z : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (B : X →L[ℝ] Y →L[ℝ] Z)
    (hB : ∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖) {f : P → X} {g : P → Y} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) {M M' : ℝ} (hM : 0 ≤ M) (hM' : 0 ≤ M') (hf0 : ∀ p, ‖f p‖ ≤ M)
    (hf1 : ∀ p, ‖fderiv ℝ f p‖ ≤ M) (hg0 : ∀ p, ‖g p‖ ≤ M') (hg1 : ∀ p, ‖fderiv ℝ g p‖ ≤ M') :
    Differentiable ℝ (fun p ↦ B (f p) (g p)) ∧ (∀ p, ‖B (f p) (g p)‖ ≤ 2 * M * M') ∧
      ∀ p, ‖fderiv ℝ (fun p ↦ B (f p) (g p)) p‖ ≤ 2 * M * M' := by
  have h (p) := B.hasFDerivAt_of_bilinear (hf p).hasFDerivAt (hg p).hasFDerivAt
  have hMM := mul_nonneg hM hM'
  refine ⟨fun p ↦ (h p).differentiableAt, fun p ↦ ?_, fun p ↦ ?_⟩
  · refine (hB _ _).trans ((mul_le_mul (hf0 p) (hg0 p) (norm_nonneg _) hM).trans ?_)
    linarith
  · rw [(h p).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have k1 := (hB (f p) (fderiv ℝ g p v)).trans (mul_le_mul (hf0 p)
      ((fderiv ℝ g p).le_of_opNorm_le (hg1 p) v) (norm_nonneg _) hM)
    have k2 := (hB (fderiv ℝ f p v) (g p)).trans (mul_le_mul
      ((fderiv ℝ f p).le_of_opNorm_le (hf1 p) v) (hg0 p) (norm_nonneg _) (by positivity))
    exact (norm_add_le _ _).trans ((add_le_add k1 k2).trans_eq (by ring))

namespace CoreLean.WilsonLoop

open scoped LinearMap.ModuleTopology

attribute [local instance] AddAction.prodSnd

variable {D Dz Dx E E₁ E₂ V V₁ V₂ : Type*} [Fintype D] [Fintype Dz] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [AddCommGroup V₁] [Module ℂ V₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [AddCommGroup V₂] [Module ℂ V₂]
  {e : RealForm E V} {e₁ : RealForm E₁ V₁} {e₂ : RealForm E₂ V₂} {M M' : ℝ}

/-- **The bounds of a symbol in the norm of the supremum are those of the family of its operators**
for these norms (Supplement `S-prop:current-terms`(d)). -/
theorem isBoundedFieldSymbol_iff {t : EuclideanSpace ℝ (Fin 4) → (Dz → V) →ₗ[ℂ] (D → V₁)}
    (hM : 0 ≤ M) : IsBoundedFieldSymbol e e₁ t M ↔
      MomentumPeriodic t ∧ Continuous t ∧ Differentiable ℝ (fun p ↦ e.supL e₁ (t p)) ∧
        (∀ p, ‖e.supL e₁ (t p)‖ ≤ M) ∧ ∀ p, ‖fderiv ℝ (fun p ↦ e.supL e₁ (t p)) p‖ ≤ M := by
  have hd (hT : Differentiable ℝ fun p ↦ e.supL e₁ (t p)) (x : Dz → e.WithInner)
      (p v : EuclideanSpace ℝ (Fin 4)) : fderiv ℝ (fun p ↦ e.supL e₁ (t p) x) p v =
        fderiv ℝ (fun p ↦ e.supL e₁ (t p)) p v x := by
    have h := (((ContinuousLinearMap.apply ℂ (D → e₁.WithInner) x).restrictScalars ℝ).hasFDerivAt
      (x := e.supL e₁ (t p))).comp p (hT p).hasFDerivAt
    exact congrArg (· v) h.fderiv
  constructor
  · refine fun h ↦ ⟨h.periodic, h.continuous, ?_, fun p ↦ opNorm_le_of_unit hM fun x hx ↦ ?_,
      fun p ↦ ContinuousLinearMap.opNorm_le_bound _ hM fun v ↦
        opNorm_le_of_unit (mul_nonneg hM (norm_nonneg v)) fun x hx ↦ ?_⟩
    · exact differentiable_of_clm_apply fun x ↦ h.differentiable fun d ↦ e.toWithInner.symm (x d)
    · exact h.norm_le (fun d ↦ e.toWithInner.symm (x d))
        (fun d ↦ (norm_le_pi_norm x d).trans hx) p
    · rw [← hd (differentiable_of_clm_apply fun x ↦
        h.differentiable fun d ↦ e.toWithInner.symm (x d))]
      exact (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right
        (h.norm_fderiv_le (fun d ↦ e.toWithInner.symm (x d))
          (fun d ↦ (norm_le_pi_norm x d).trans hx) p) (norm_nonneg v))
  · rintro ⟨hp, hc, hT, h0, h1⟩
    have hu {u : Dz → V} (hu : ∀ d, ‖e.toWithInner (u d)‖ ≤ 1) :
        ‖fun d ↦ e.toWithInner (u d)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 hu
    refine ⟨hp, hc, fun u ↦ ?_, fun u hu1 p ↦ ?_, fun u hu1 p ↦
      ContinuousLinearMap.opNorm_le_bound _ hM fun v ↦ ?_⟩
    · exact ((ContinuousLinearMap.apply ℂ (D → e₁.WithInner)
        fun d ↦ e.toWithInner (u d)).restrictScalars ℝ).differentiable.comp hT
    · exact ((e.supL e₁ (t p)).le_of_opNorm_le (h0 p) fun d ↦ e.toWithInner (u d)).trans
        (mul_le_of_le_one_right hM (hu hu1))
    · refine (congrArg Norm.norm (hd hT (fun d ↦ e.toWithInner (u d)) p v)).trans_le ?_
      refine (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
        (hu hu1)).trans ((ContinuousLinearMap.le_opNorm _ v).trans ?_))
      exact mul_le_mul_of_nonneg_right (h1 p) (norm_nonneg v)

namespace IsBoundedFieldSymbol

omit [Fintype Dz] in
/-- **The product of symbols bounded in the norm of the supremum.** -/
theorem comp [Finite Dz] [Fintype Dx] [FiniteDimensional ℝ E₁]
    {t : EuclideanSpace ℝ (Fin 4) → (Dx → V₁) →ₗ[ℂ] (D → V₂)}
    {t' : EuclideanSpace ℝ (Fin 4) → (Dz → V) →ₗ[ℂ] (Dx → V₁)}
    (h : IsBoundedFieldSymbol e₁ e₂ t M) (h' : IsBoundedFieldSymbol e e₁ t' M')
    [FiniteDimensional ℝ E₂] :
    IsBoundedFieldSymbol e e₂ (fun p ↦ t p ∘ₗ t' p) (2 * M * M') := by
  have := Fintype.ofFinite Dz
  have := e₁.finiteDimensional_complex
  have := e₂.finiteDimensional_complex
  have hM := h.nonneg
  have hM' := h'.nonneg
  obtain ⟨hp, hc, hd, h0, h1⟩ := (isBoundedFieldSymbol_iff hM).1 h
  obtain ⟨hp', hc', hd', h0', h1'⟩ := (isBoundedFieldSymbol_iff hM').1 h'
  obtain ⟨k, k0, k1⟩ := bilinear_bounds (compRe (Dz → e.WithInner) (Dx → e₁.WithInner)
    (D → e₂.WithInner)) (fun A B ↦ A.opNorm_comp_le B) hd hd' hM hM' h0 h1 h0' h1'
  exact (isBoundedFieldSymbol_iff (by positivity)).2 ⟨fun ℓ hℓ p ↦ congrArg₂ (· ∘ₗ ·) (hp ℓ hℓ p)
    (hp' ℓ hℓ p), hc.linearMap_comp hc', k, k0, k1⟩

/-- **The adjoint of a symbol bounded in the norm of the supremum**, with a weight `r` which is at
most `C` over the number of the points of the cell. -/
theorem adjoint [FiniteDimensional ℝ E₁]
    {t : EuclideanSpace ℝ (Fin 4) → (Dz → V) →ₗ[ℂ] (D → V₁)} (h : IsBoundedFieldSymbol e e₁ t M)
    {r C : ℝ} (hr : 0 ≤ r) (hC : r * Fintype.card D ≤ C) :
    IsBoundedFieldSymbol e₁ e (fun p ↦ (r : ℂ) • (RealForm.piLp (fun _ : Dz ↦ e) 2).adjoint
      (RealForm.piLp (fun _ : D ↦ e₁) 2) (t p)) (C * M) := by
  have := e.finiteDimensional_complex
  have := e₁.finiteDimensional_complex
  have hC0 : 0 ≤ C := (by positivity : 0 ≤ r * Fintype.card D).trans hC
  have hM := h.nonneg
  obtain ⟨hp, hc, hd, h0, h1⟩ := (isBoundedFieldSymbol_iff hM).1 h
  -- the adjoint as a continuous real linear map of the operators
  let A : ((Dz → e.WithInner) →L[ℂ] (D → e₁.WithInner)) →L[ℝ]
      ((D → e₁.WithInner) →L[ℂ] (Dz → e.WithInner)) := LinearMap.mkContinuous
    { toFun := fun T ↦ e₁.supL e ((r : ℂ) • (RealForm.piLp (fun _ : Dz ↦ e) 2).adjoint
        (RealForm.piLp (fun _ : D ↦ e₁) 2) ((e.supL e₁).symm T))
      map_add' := fun S T ↦ by
        rw [map_add, RealForm.adjoint_add, smul_add, map_add]
      map_smul' := fun a T ↦ by
        rw [← Complex.coe_smul a T, map_smul (e.supL e₁).symm, RealForm.adjoint_smul,
          Complex.conj_ofReal, smul_comm, map_smul, RingHom.id_apply, Complex.coe_smul] } C
    fun T ↦ by
    refine (congrArg Norm.norm (map_smul (e₁.supL e) (r : ℂ) _)).trans_le ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr]
    refine (mul_le_mul_of_nonneg_left (e.norm_supL_adjoint_le e₁ _) hr).trans ?_
    rw [LinearEquiv.apply_symm_apply, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hC (norm_nonneg _)
  have hA : ‖A‖ ≤ C := LinearMap.mkContinuous_norm_le _ hC0 _
  have he : (fun p ↦ e₁.supL e ((r : ℂ) • (RealForm.piLp (fun _ : Dz ↦ e) 2).adjoint
      (RealForm.piLp (fun _ : D ↦ e₁) 2) (t p))) = fun p ↦ A (e.supL e₁ (t p)) := funext fun p ↦
    congrArg (fun T ↦ e₁.supL e ((r : ℂ) • (RealForm.piLp (fun _ : Dz ↦ e) 2).adjoint
      (RealForm.piLp (fun _ : D ↦ e₁) 2) T)) ((e.supL e₁).symm_apply_apply (t p)).symm
  refine (isBoundedFieldSymbol_iff (mul_nonneg hC0 hM)).2 ⟨fun ℓ hℓ p ↦ ?_, ?_, ?_, fun p ↦ ?_,
    fun p ↦ ?_⟩
  · simp only [hp ℓ hℓ p]
  · exact ((RealForm.continuous_adjoint _ _).comp hc).const_smul (r : ℂ)
  · rw [he]
    exact A.differentiable.comp hd
  · rw [congrFun he p]
    exact (A.le_of_opNorm_le hA _).trans (mul_le_mul_of_nonneg_left (h0 p) hC0)
  · rw [he]
    refine (congrArg Norm.norm (A.hasFDerivAt.comp p (hd p).hasFDerivAt).fderiv).trans_le ?_
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hA (h1 p) (norm_nonneg _) hC0)

end IsBoundedFieldSymbol

namespace IsBoundedFieldMap

variable [FiniteDimensional ℝ E₁] {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)]
  {Y : α → Type*} [∀ a, AddAction (Site (K a)) (Y a)]
  {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}

/-- **The product with a bounded map of the fields of the top lattice.** -/
theorem comp [FiniteDimensional ℝ E₂] {T : ∀ a, (Fin 4 × Site (K a) → E₁) →L[ℝ] (Y a → E₂)}
    {R : ∀ a, (Fin 4 × Site (K a) → E) →L[ℝ] (Fin 4 × Site (K a) → E₁)}
    (hT : IsBoundedFieldMap l c e₁ e₂ T M)
    (hR : IsBoundedFieldMap l (fun a ↦ (FundamentalChart.self (Site (K a))).prodSnd (Fin 4)) e e₁
      R M') : IsBoundedFieldMap l c e e₂ (fun a ↦ T a ∘L R a) (2 * M * M') := by
  obtain ⟨t, ht, hTi, hts⟩ := hT
  obtain ⟨s, hs, hRi, hss⟩ := hR
  refine ⟨_, ht.comp hs, fun a ↦ (hTi a).comp (hRi a), ?_⟩
  have h := hss.comp hts (.of_forall fun a ↦
    (RealForm.isComplexification_translation _ _ _).isIntertwiningMap_extendHom
      (RealForm.isComplexification_translation _ _ _) (hRi a))
  simp only [← RealForm.extendHom_comp] at h
  exact h

/-- **The product `r Tᵀ R` of bounded maps of the fields**, for the pairings of the fields on the
fine and on the top lattice, with a weight `r` which is at most `C` over the number of the points
of a cell. -/
theorem adjoint_comp [FiniteDimensional ℝ E₂] [∀ a, Fintype (Y a)]
    {T : ∀ a, (Fin 4 × Site (K a) → E₁) →L[ℝ] (Y a → E₂)}
    {R : ∀ a, (Fin 4 × Site (K a) → E) →L[ℝ] (Y a → E₂)}
    {S : ∀ a, (Fin 4 × Site (K a) → E) →L[ℝ] (Fin 4 × Site (K a) → E₁)}
    (hT : IsBoundedFieldMap l c e₁ e₂ T M) (hR : IsBoundedFieldMap l c e e₂ R M') {r C : ℝ}
    (hr : 0 ≤ r) (hC : r * Fintype.card D ≤ C)
    (hS : ∀ a B B', ∑ b, ⟪S a B b, B' b⟫_ℝ = r * ∑ y, ⟪R a B y, T a B' y⟫_ℝ) :
    IsBoundedFieldMap l (fun a ↦ (FundamentalChart.self (Site (K a))).prodSnd (Fin 4)) e e₁ S
      (2 * (C * M) * M') := by
  obtain ⟨t, ht, hTi, hts⟩ := hT
  obtain ⟨s, hs, hRi, hss⟩ := hR
  have hTi' (a) : (translationL2 ℝ E₁ (Site (K a)) (Fin 4 × Site (K a))).IsIntertwiningMap
      (translationL2 ℝ E₂ (Site (K a)) (Y a)) ((T a).toLinearMap.withLpMap 2) :=
    ⟨fun g f ↦ congrArg (WithLp.toLp 2) ((hTi a).isIntertwining g f.ofLp)⟩
  have hRi' (a) : (translationL2 ℝ E (Site (K a)) (Fin 4 × Site (K a))).IsIntertwiningMap
      (translationL2 ℝ E₂ (Site (K a)) (Y a)) ((R a).toLinearMap.withLpMap 2) :=
    ⟨fun g f ↦ congrArg (WithLp.toLp 2) ((hRi a).isIntertwining g f.ofLp)⟩
  have he (a) : (S a).toLinearMap.withLpMap 2 =
      r • (((T a).toLinearMap.withLpMap 2).adjoint ∘ₗ (R a).toLinearMap.withLpMap 2) := by
    refine LinearMap.ext fun f ↦ ext_inner_right ℝ fun g ↦ ?_
    rw [LinearMap.smul_apply, real_inner_smul_left, LinearMap.comp_apply,
      LinearMap.adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
    exact hS a f.ofLp g.ofLp
  have hSi (a) := ((hTi' a).adjoint isUnitary_translationL2
    isUnitary_translationL2).comp (hRi' a) |>.smul r
  refine ⟨_, (ht.adjoint hr hC).comp hs, fun a ↦ ⟨fun g f ↦ ?_⟩, ?_⟩
  · have h := (hSi a).isIntertwining g (WithLp.toLp 2 f)
    rw [← he] at h
    exact congrArg WithLp.ofLp h
  · have h := (HasFibreSymbol.adjoint_comp e e₁ e₂ (T := fun a ↦ (T a).toLinearMap.withLpMap 2)
      (F := fun a ↦ (R a).toLinearMap.withLpMap 2) (t := t) (f := s) (l := l) (c := fun a ↦
        (FundamentalChart.self (Site (K a))).prodSnd (Fin 4)) (c'' := c) (c' := fun a ↦
        (FundamentalChart.self (Site (K a))).prodSnd (Fin 4)) (by simpa using hts)
      (by simpa using hss) (.of_forall hTi') (.of_forall hRi')).smul (r : ℂ)
    convert h using 2 with a
    rw [← RealForm.piLp_extendHom_withLpMap, he a]
    refine RealForm.ext_incl (RealForm.piLp (fun _ : Fin 4 × Site (K a) ↦ e) 2) fun f ↦ ?_
    rw [RealForm.extendHom_incl, LinearMap.smul_apply, LinearMap.smul_apply,
      RealForm.extendHom_incl, Complex.coe_smul, map_smul]

end IsBoundedFieldMap

end CoreLean.WilsonLoop
