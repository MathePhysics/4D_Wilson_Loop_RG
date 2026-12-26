module

public import CoreLean.WilsonLoop.Core.CellReindex
public import CoreLean.WilsonLoop.Core.FibreSymbolCoercive
public import CoreLean.WilsonLoop.Core.PointwiseVertices
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormPiFunLeft
public import Mathlib.Analysis.Complex.OperatorNorm

/-!
# The pull-back of a field along a map of the lattices as a one-loop vertex family

A map `φ` of finite unions of cells which commutes with the translations is determined by a
displacement `k(d') ∈ ℤ⁴` of the cell and a position `δ(d')` for every position `d'` in the cell.
The pull-back `f ↦ f ∘ φ` along a map in the charts (`IsCellReindex`) has the symbol
`(S(p) u)(d') = e^{ip·k(d')} u(δ(d'))`.  Its norm is at most `√ν` if at most `ν` positions have the
same image, and its derivative in the momentum at most `2r√ν` if the displacements are at most `r`,
whatever the number of the points of the cell.  The shifts of the fields, the components of a field
on the bonds and the reading of a function at the end points of the bonds are of this form.

## Main definitions

* `PiLp.funLeftL 𝕜 E φ`: the pull-back of the `ℓ²` functions.
* `reindexSymbol k δ`: the symbol of the pull-back.
* `IsBoundedFieldMap`: the maps of the fields with a bounded symbol.

## Main statements

* `isOneLoopVertexFamily_funLeftL`: the pull-back of the `ℓ²` functions, of the degree `0`.
* `IsBoundedFieldMap.funLeft`: the pull-back of the fields with a bounded symbol.

## References

* Supplement `S-sec:symbols` ("Symbols"), `S-prop:current-terms`(d).
-/

@[expose] public section

open Filter Representation AddAction
open scoped Real

noncomputable section

namespace CoreLean.WilsonLoop

open scoped LinearMap.ModuleTopology

attribute [local instance] AddAction.prodSnd

section PiLp

variable {𝕜 E Y Y' : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  (φ : Y' → Y)

variable (𝕜 E) in
/-- **The pull-back of the `ℓ²` functions along a map** `φ`: `f ↦ f ∘ φ`. -/
def _root_.PiLp.funLeftL : PiLp 2 (fun _ : Y ↦ E) →L[𝕜] PiLp 2 fun _ : Y' ↦ E :=
  (PiLp.continuousLinearEquiv 2 𝕜 fun _ : Y' ↦ E).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.funLeft 𝕜 E φ ∘L
      (PiLp.continuousLinearEquiv 2 𝕜 fun _ : Y ↦ E).toContinuousLinearMap

@[simp]
theorem _root_.PiLp.funLeftL_apply (f : PiLp 2 fun _ : Y ↦ E) (y : Y') :
    PiLp.funLeftL 𝕜 E φ f y = f (φ y) :=
  rfl

variable {φ} [Fintype Y] [Fintype Y']

/-- The pull-back along a map with at most `ν` points in a fibre has the norm at most `√ν`. -/
theorem _root_.PiLp.norm_funLeftL_le [DecidableEq Y] {ν : ℕ}
    (hφ : ∀ y, (Finset.univ.filter fun y' ↦ φ y' = y).card ≤ ν) :
    ‖PiLp.funLeftL 𝕜 E φ‖ ≤ √ν := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2, Real.sq_sqrt (Nat.cast_nonneg _), Finset.mul_sum,
    ← Finset.sum_fiberwise_of_maps_to (g := φ) (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  rw [Finset.sum_congr rfl (g := fun _ ↦ ‖f y‖ ^ 2) fun y' hy ↦ by
    rw [PiLp.funLeftL_apply, (Finset.mem_filter.1 hy).2], Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hφ y) (by positivity)

end PiLp

section Symbol

variable {D D' V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **The symbol of a pull-back**: `(S(p) u)(d') = e^{ip·k(d')} u(δ(d'))`. -/
def reindexSymbol (k : D' → Fin 4 → ℤ) (δ : D' → D) (p : EuclideanSpace ℝ (Fin 4)) :
    (D → V) →ₗ[ℂ] (D' → V) where
  toFun u d' := intPhase p (k d') • u (δ d')
  map_add' _ _ := funext fun _ ↦ smul_add _ _ _
  map_smul' _ _ := funext fun _ ↦ smul_comm _ _ _

@[simp]
theorem reindexSymbol_apply (k : D' → Fin 4 → ℤ) (δ : D' → D) (p : EuclideanSpace ℝ (Fin 4))
    (u : D → V) (d' : D') : reindexSymbol k δ p u d' = intPhase p (k d') • u (δ d') :=
  rfl

theorem momentumPeriodic_reindexSymbol (k : D' → Fin 4 → ℤ) (δ : D' → D) :
    MomentumPeriodic (reindexSymbol (V := V) k δ) := fun ℓ hℓ p ↦
  LinearMap.ext fun u ↦ funext fun d' ↦ by
    rw [reindexSymbol_apply, intPhase_add_of_mem_cubicLattice p hℓ, reindexSymbol_apply]

theorem continuous_reindexSymbol [Finite D'] (k : D' → Fin 4 → ℤ) (δ : D' → D) :
    Continuous (reindexSymbol (V := V) k δ) := by
  have := Fintype.ofFinite D'
  let Φ : (D' → ℂ) →ₗ[ℂ] (D → V) →ₗ[ℂ] (D' → V) :=
    LinearMap.mk₂ ℂ (fun x u d' ↦ x d' • u (δ d')) (fun _ _ _ ↦ funext fun _ ↦ add_smul _ _ _)
      (fun _ _ _ ↦ funext fun _ ↦ mul_smul _ _ _) (fun _ _ _ ↦ funext fun _ ↦ smul_add _ _ _)
      fun _ _ _ ↦ funext fun _ ↦ smul_comm _ _ _
  exact (IsModuleTopology.continuous_of_linearMap Φ).comp
    (continuous_pi fun d' ↦ continuous_intPhase (k d'))

/-- **The pull-back along a map of the cells has the symbol** `reindexSymbol`. -/
theorem blochFibre_funLeft_of_isCellReindex {n : ℕ} [NeZero n] {Y Y' : Type*}
    [AddAction (Site n) Y] [AddAction (Site n) Y'] {c : FundamentalChart (Site n) D Y}
    {c' : FundamentalChart (Site n) D' Y'} {φ : Y' → Y} {k : D' → Fin 4 → ℤ} {δ : D' → D}
    (h : IsCellReindex c c' φ k δ) (q : Site n) :
    blochFibre c c' (planeWave q) (LinearMap.funLeft ℂ V φ) =
      reindexSymbol k δ (torusMomentum q) := by
  refine LinearMap.ext fun u ↦ funext fun d' ↦ ?_
  rw [blochFibre_apply, blochRestrict_apply, LinearMap.funLeft_apply, h, blochWave_apply_equiv,
    zero_add, planeWave_intCast_eq_exp_torusMomentum, reindexSymbol_apply]
  rfl

end Symbol

/-! ### The bounds of the symbol -/

section Bounds

variable {D D' E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [AddCommGroup V]
  [Module ℂ V] {k : D' → Fin 4 → ℤ} {δ : D' → D} {r : ℝ}

/-- The derivative of a phase. -/
theorem hasFDerivAt_intPhase (p : EuclideanSpace ℝ (Fin 4)) (m : Fin 4 → ℤ) :
    HasFDerivAt (fun p ↦ intPhase p m) ((intPhase p m * Complex.I) •
      (Complex.ofRealCLM ∘L innerSL ℝ (WithLp.toLp 2 fun i ↦ (m i : ℝ)))) p := by
  have h : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 4) ↦
      Complex.I * ((inner ℝ (WithLp.toLp 2 fun i ↦ (m i : ℝ)) p : ℝ) : ℂ))
      (Complex.I • (Complex.ofRealCLM ∘L innerSL ℝ (WithLp.toLp 2 fun i ↦ (m i : ℝ)))) p :=
    (Complex.ofRealCLM ∘L innerSL ℝ (WithLp.toLp 2 fun i ↦ (m i : ℝ))).hasFDerivAt.const_mul _
  have he (p : EuclideanSpace ℝ (Fin 4)) : intPhase p m =
      Complex.exp (Complex.I * ((inner ℝ (WithLp.toLp 2 fun i ↦ (m i : ℝ)) p : ℝ) : ℂ)) := by
    rw [intPhase, PiLp.inner_apply]
    simp
  rw [show (fun p ↦ intPhase p m) = _ from funext he, he, mul_smul]
  exact h.cexp

theorem norm_intPhase (p : EuclideanSpace ℝ (Fin 4)) (m : Fin 4 → ℤ) : ‖intPhase p m‖ = 1 := by
  rw [intPhase, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The derivative of the phase of a displacement of size `r` is at most `2r`. -/
theorem norm_fderiv_intPhase_le (p : EuclideanSpace ℝ (Fin 4)) {m : Fin 4 → ℤ} (hr : 0 ≤ r)
    (hm : ∀ i, |(m i : ℝ)| ≤ r) : ‖fderiv ℝ (fun p ↦ intPhase p m) p‖ ≤ 2 * r := by
  rw [(hasFDerivAt_intPhase p m).fderiv, norm_smul, norm_mul, norm_intPhase, Complex.norm_I,
    one_mul, one_mul]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [Complex.ofRealCLM_norm, one_mul, innerSL_apply_norm]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ i, ‖(m i : ℝ)‖ ^ 2 ≤ ∑ _i : Fin 4, r ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hm i) 2
    _ = (2 * r) ^ 2 := by simp; ring

/-- The phases of the displacements of the positions, as functions of the momentum. -/
theorem isSingularFactor_intPhase [Fintype D'] (hr : 0 ≤ r) (hk : ∀ d' i, |(k d' i : ℝ)| ≤ r) :
    IsSingularFactor 0 (1 + 2 * r) fun (p : EuclideanSpace ℝ (Fin 4)) d' ↦ intPhase p (k d') := by
  refine IsRegularFactor.isSingularFactor
    ⟨fun ℓ hℓ p ↦ funext fun d' ↦ intPhase_add_of_mem_cubicLattice p hℓ _,
    fun p ↦ differentiableAt_pi.2 fun d' ↦ (hasFDerivAt_intPhase p _).differentiableAt,
    fun p ↦ (pi_norm_le_iff_of_nonneg (by positivity)).2 fun d' ↦ ?_, fun p ↦ ?_⟩
  · rw [norm_intPhase]
    linarith
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun d' ↦ ?_
    rw [fderiv_pi fun d' ↦ (hasFDerivAt_intPhase p (k d')).differentiableAt]
    refine (ContinuousLinearMap.le_opNorm _ v).trans ?_
    gcongr
    exact (norm_fderiv_intPhase_le p hr (hk d')).trans (by linarith)

/-- **The symbol of a pull-back is a regular factor**: the bound depends on the number `ν` of the
positions with the same image and on the size `r` of the displacements only. -/
theorem isSingularFactor_reindexSymbol [Fintype D] [Fintype D'] [DecidableEq D]
    [FiniteDimensional ℝ E] (e : RealForm E V)
    {ν : ℕ} (hδ : ∀ d, (Finset.univ.filter fun d' ↦ δ d' = d).card ≤ ν) (hr : 0 ≤ r)
    (hk : ∀ d' i, |(k d' i : ℝ)| ≤ r) :
    IsSingularFactor 0 (√ν * (1 + 2 * r)) fun p ↦ e.cellL e (reindexSymbol k δ p) := by
  set Φ : (D' → ℂ) →L[ℂ] (PiLp 2 fun _ : D ↦ e.WithInner) →L[ℂ] PiLp 2 fun _ : D' ↦ e.WithInner :=
    (ContinuousLinearMap.compL ℂ _ _ _).flip (PiLp.funLeftL ℂ e.WithInner δ) ∘L
      PiLp.pointwiseL fun _ ↦ ContinuousLinearMap.lsmul ℂ ℂ
  have hΦ : ‖Φ.restrictScalars ℝ‖ ≤ √ν := by
    rw [ContinuousLinearMap.norm_restrictScalars]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [mul_comm]
    refine mul_le_mul (PiLp.norm_funLeftL_le hδ) ?_ (norm_nonneg _) (Real.sqrt_nonneg _)
    refine (ContinuousLinearMap.le_opNorm _ x).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    exact (PiLp.norm_pointwiseL_le _).trans ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ ↦
      ContinuousLinearMap.opNorm_lsmul_le)
  have h : (fun p ↦ e.cellL e (reindexSymbol k δ p)) = fun p ↦
      Φ.restrictScalars ℝ fun d' ↦ intPhase p (k d') :=
    funext fun p ↦ ContinuousLinearMap.ext fun f ↦ PiLp.ext fun d' ↦ e.toWithInner.map_smul _ _
  rw [h]
  exact ((isSingularFactor_intPhase hr hk).clm_comp (Φ.restrictScalars ℝ)).mono
    (mul_le_mul_of_nonneg_right hΦ (by positivity))

/-- **The symbol of the pull-back of a field**: the bound is multiplied by `1 + 2r`. -/
theorem IsBoundedFieldSymbol.reindex [Fintype D] [Fintype D'] {Dz E₁ V₁ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [AddCommGroup V₁] [Module ℂ V₁]
    [FiniteDimensional ℝ E₁] {e : RealForm E V} {e₁ : RealForm E₁ V₁}
    {t : EuclideanSpace ℝ (Fin 4) → (Dz → V) →ₗ[ℂ] (D → V₁)} {M : ℝ}
    (h : IsBoundedFieldSymbol e e₁ t M) (hr : 0 ≤ r) (hk : ∀ d' i, |(k d' i : ℝ)| ≤ r) :
    IsBoundedFieldSymbol e e₁ (fun p ↦ reindexSymbol k δ p ∘ₗ t p) ((1 + 2 * r) * M) := by
  have := e₁.finiteDimensional_complex
  have hM := h.nonneg
  have hd (u : Dz → V) (p : EuclideanSpace ℝ (Fin 4)) (d' : D') : HasFDerivAt
      (fun p ↦ intPhase p (k d') • e₁.toWithInner (t p u (δ d')))
      (intPhase p (k d') • ContinuousLinearMap.proj (R := ℝ) (δ d') ∘L
          fderiv ℝ (fun p d ↦ e₁.toWithInner (t p u d)) p +
        (fderiv ℝ (fun p ↦ intPhase p (k d')) p).smulRight (e₁.toWithInner (t p u (δ d')))) p :=
    (hasFDerivAt_intPhase p (k d')).differentiableAt.hasFDerivAt.smul
      (hasFDerivAt_pi'.1 (h.differentiable u p).hasFDerivAt (δ d'))
  have he (u : Dz → V) : (fun p d' ↦ e₁.toWithInner ((reindexSymbol k δ p ∘ₗ t p) u d')) =
      fun p d' ↦ intPhase p (k d') • e₁.toWithInner (t p u (δ d')) :=
    funext fun p ↦ funext fun d' ↦ e₁.toWithInner.map_smul _ _
  refine ⟨fun ℓ hℓ p ↦ ?_, ?_, fun u ↦ ?_, fun u hu p ↦ ?_, fun u hu p ↦ ?_⟩
  · beta_reduce
    rw [momentumPeriodic_reindexSymbol k δ ℓ hℓ, h.periodic ℓ hℓ]
  · exact (continuous_reindexSymbol k δ).linearMap_comp h.continuous
  · rw [he]
    exact fun p ↦ differentiableAt_pi.2 fun d' ↦ (hd u p d').differentiableAt
  · rw [congrFun (he u) p]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun d' ↦ ?_
    rw [norm_smul, norm_intPhase, one_mul]
    exact ((norm_le_pi_norm (fun d ↦ e₁.toWithInner (t p u d)) (δ d')).trans
      (h.norm_le u hu p)).trans (le_mul_of_one_le_left hM (by linarith))
  · rw [he]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun d' ↦ ?_
    rw [fderiv_pi fun d' ↦ (hd u p d').differentiableAt]
    refine (ContinuousLinearMap.le_opNorm _ v).trans ?_
    gcongr
    beta_reduce
    rw [(hd u p d').fderiv]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_intPhase, one_mul, add_mul, one_mul]
    refine add_le_add ?_ (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_)
    swap
    · rw [ContinuousLinearMap.smulRight_apply, norm_smul, mul_right_comm]
      exact mul_le_mul (ContinuousLinearMap.le_of_opNorm_le _
        (norm_fderiv_intPhase_le p hr (hk d')) v)
          ((norm_le_pi_norm (fun d ↦ e₁.toWithInner (t p u d)) (δ d')).trans (h.norm_le u hu p))
          (norm_nonneg _) (by positivity)
    refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_).trans
      (h.norm_fderiv_le u hu p)
    exact (norm_le_pi_norm (fderiv ℝ (fun p d ↦ e₁.toWithInner (t p u d)) p v) (δ d')).trans
      (ContinuousLinearMap.le_opNorm _ v)

end Bounds

/-! ### The families -/

section Families

variable {D D' E E₀ V V₀ : Type*} [Fintype D] [Fintype D'] [DecidableEq D] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀] [AddCommGroup V₀]
  [Module ℂ V₀] {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)] {Y Y' : α → Type*}
  [∀ a, AddAction (Site (K a)) (Y a)]
  [∀ a, AddAction (Site (K a)) (Y' a)] {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)} {φ : ∀ a, Y' a → Y a}
  {k : D' → Fin 4 → ℤ} {δ : D' → D} {r : ℝ} {ν : ℕ}

omit [Fintype D] [Fintype D'] [DecidableEq D] [FiniteDimensional ℝ E₀] in
theorem hasFibreSymbol_funLeft (h : ∀ a, IsCellReindex (c a) (c' a) (φ a) k δ) :
    HasFibreSymbol l c c' (fun a ↦ LinearMap.funLeft ℂ V₀ (φ a)) (reindexSymbol k δ) :=
  .of_forall fun a q ↦ blochFibre_funLeft_of_isCellReindex (h a) q

omit [Fintype D] [Fintype D'] [DecidableEq D] [FiniteDimensional ℝ E₀] in
private theorem isTorusSymbolAlong_funLeftL [Finite D'] (e₀ : RealForm E₀ V₀)
    (h : ∀ a, IsCellReindex (c a) (c' a) (φ a) k δ) :
    IsTorusSymbolAlong l K {0} (fun a q' (_ : Site (K a)) ↦ blochFibre (c a) (c' a) (planeWave q')
      ((RealForm.piLp (fun _ : Y a ↦ e₀) 2).extendHom (RealForm.piLp (fun _ : Y' a ↦ e₀) 2)
        (PiLp.funLeftL ℝ E₀ (φ a)).toLinearMap)) fun p' _ ↦ reindexSymbol k δ p' :=
  (HasFibreSymbol.isTorusSymbolAlong_of_continuousOn (hasFibreSymbol_funLeft (V₀ := V₀) h)
    (momentumPeriodic_reindexSymbol k δ) {0} (continuous_reindexSymbol k δ).continuousOn).congr
      (fun a q' _ ↦ congrArg (blochFibre (c a) (c' a) (planeWave q'))
        ((RealForm.piLp_extendHom_withLpMap e₀ e₀ 2 (LinearMap.funLeft ℝ E₀ (φ a))).trans
          (RealForm.pi_extendHom_funLeft e₀ (φ a))).symm) fun _ _ ↦ rfl

/-- **The pull-back of the `ℓ²` functions along maps of the cells is a one-loop vertex family** of
the degree `0`, constant in the field (Supplement `S-prop:current-terms`(d)). -/
theorem isOneLoopVertexFamily_funLeftL [∀ a, Fintype (Y a)] [∀ a, Fintype (Y' a)]
    (e₀ : RealForm E₀ V₀)
    (h : ∀ a, IsCellReindex (c a) (c' a) (φ a) k δ)
    (hδ : ∀ d, (Finset.univ.filter fun d' ↦ δ d' = d).card ≤ ν) (hr : 0 ≤ r)
    (hk : ∀ d' i, |(k d' i : ℝ)| ≤ r) (κ : ℝ) :
    IsOneLoopVertexFamily (E := E) l c c' e₀ e₀ (fun a ↦ translationL2 ℝ E₀ (Site (K a)) (Y a))
      (fun a ↦ translationL2 ℝ E₀ (Site (K a)) (Y' a)) (fun a _ _ ↦ PiLp.funLeftL ℝ E₀ (φ a)) 0 κ
      (√ν * (1 + 2 * r)) := by
  have hM := isSingularFactor_reindexSymbol e₀ hδ hr hk
  have h0 := isTorusSymbolAlong_funLeftL (l := l) e₀ h
  have hC (a : α) (_ : Site (K a)) : (translationL2 ℝ E₀ (Site (K a)) (Y a)).IsIntertwiningMap
      (translationL2 ℝ E₀ (Site (K a)) (Y' a)) (PiLp.funLeftL ℝ E₀ (φ a)).toLinearMap :=
    ⟨fun g f ↦ PiLp.ext fun y ↦ congrArg f.ofLp ((h a).vadd g.toAdd y).symm⟩
  exact IsOneLoopVertexFamily.const (E := E) (c := c) (c' := c') (e₀ := e₀) (e₀' := e₀)
    (C := fun a _ ↦ PiLp.funLeftL ℝ E₀ (φ a)) (c₀ := reindexSymbol k δ)
    (fun _ ↦ RealForm.isComplexification_translationL2 _ _ _)
    (fun _ ↦ RealForm.isComplexification_translationL2 _ _ _) hC h0 hM

/-! ### Maps of the fields with a bounded symbol -/

variable {E₁ E₂ V₁ V₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [AddCommGroup V₁]
  [Module ℂ V₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [AddCommGroup V₂] [Module ℂ V₂]

/-- **A map from the fields of the top lattice to those of a finer one, bounded in the norm of the
supremum** (Supplement `S-prop:current-terms`(d)): it commutes with the translations and has a
bounded symbol (`IsBoundedFieldSymbol`). -/
def IsBoundedFieldMap (l : Filter α) (c : ∀ a, FundamentalChart (Site (K a)) D (Y a))
    (e : RealForm E V) (e₁ : RealForm E₁ V₁)
    (T : ∀ a, (Fin 4 × Site (K a) → E) →L[ℝ] (Y a → E₁)) (M : ℝ) : Prop :=
  ∃ t : EuclideanSpace ℝ (Fin 4) → (Fin 4 × Unit → V) →ₗ[ℂ] (D → V₁),
    IsBoundedFieldSymbol e e₁ t M ∧
    (∀ a, (translation ℝ E (Site (K a)) (Fin 4 × Site (K a))).IsIntertwiningMap
      (translation ℝ E₁ (Site (K a)) (Y a)) (T a).toLinearMap) ∧
    HasFibreSymbol l (fun a ↦ (FundamentalChart.self (Site (K a))).prodSnd (Fin 4)) c
      (fun a ↦ (RealForm.pi fun _ : Fin 4 × Site (K a) ↦ e).extendHom
        (RealForm.pi fun _ : Y a ↦ e₁) (T a).toLinearMap) t

namespace IsBoundedFieldMap

variable {e : RealForm E V} {e₁ : RealForm E₁ V₁}
  {T : ∀ a, (Fin 4 × Site (K a) → E) →L[ℝ] (Y a → E₁)} {M : ℝ}

omit [DecidableEq D] in
/-- **The multiplication by the image of a field** (`IsBoundedFieldSymbol.isOneLoopVertexFamily_
pointwiseMul`). -/
theorem isOneLoopVertexFamily_pointwiseMul [∀ a, Fintype (Y a)]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₁] {E₀' V₀' : Type*}
    [NormedAddCommGroup E₀'] [InnerProductSpace ℝ E₀'] [AddCommGroup V₀'] [Module ℂ V₀']
    {e₀ : RealForm E₀ V₀} {e₀' : RealForm E₀' V₀'} {β : D → E₁ →L[ℝ] E₀ →L[ℝ] E₀'} {b : ℝ}
    (h : IsBoundedFieldMap l c e e₁ T M) (hb : 0 ≤ b)
    (hβ : ∀ d, ‖e₁.valueL₂ e₀ e₀' (complexDerivMap e₁ e₀ e₀' (β d))‖ ≤ b) :
    IsOneLoopVertexFamily l c c e₀ e₀' (fun a ↦ translationL2 ℝ E₀ (Site (K a)) (Y a))
      (fun a ↦ translationL2 ℝ E₀' (Site (K a)) (Y a))
      (fun a _ B ↦ pointwiseMul (c a) β (T a B)) 0 0 (b * M) :=
  h.elim fun _ h ↦ h.1.isOneLoopVertexFamily_pointwiseMul hb hβ h.2.1 h.2.2

omit [DecidableEq D] in
/-- **The pull-back of the image of a field along maps of the cells.** -/
theorem funLeft [FiniteDimensional ℝ E₁] (h : IsBoundedFieldMap l c e e₁ T M)
    (hφ : ∀ a, IsCellReindex (c a) (c' a) (φ a) k δ) (hr : 0 ≤ r)
    (hk : ∀ d' i, |(k d' i : ℝ)| ≤ r) :
    IsBoundedFieldMap l c' e e₁ (fun a ↦ ContinuousLinearMap.funLeft ℝ E₁ (φ a) ∘L T a)
      ((1 + 2 * r) * M) := by
  obtain ⟨t, ht, hT, hs⟩ := h
  refine ⟨fun p ↦ reindexSymbol k δ p ∘ₗ t p, ?_, fun a ↦ ⟨fun g B ↦ funext fun y ↦ ?_⟩, ?_⟩
  · exact ht.reindex hr hk
  · change T a (translation ℝ E _ _ g B) (φ a y) = T a B (φ a (g.toAdd +ᵥ y))
    rw [(hφ a).vadd]
    exact congrFun ((hT a).isIntertwining g B) (φ a y)
  · have hc := hs.comp (hasFibreSymbol_funLeft (l := l) (V₀ := V₁) hφ) (.of_forall fun a ↦
      (RealForm.isComplexification_translation _ _ _).isIntertwiningMap_extendHom
        (RealForm.isComplexification_translation _ _ _) (hT a))
    convert hc using 2 with a
    rw [← RealForm.pi_extendHom_funLeft e₁, ← RealForm.extendHom_comp]
    rfl

end IsBoundedFieldMap

end Families

end CoreLean.WilsonLoop
