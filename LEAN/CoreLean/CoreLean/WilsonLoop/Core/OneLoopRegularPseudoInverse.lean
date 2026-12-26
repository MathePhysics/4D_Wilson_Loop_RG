module

public import CoreLean.WilsonLoop.Core.OneLoopJet
public import CoreLean.WilsonLoop.Core.OneLoopPseudoInverse
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.RegularisedPseudoInverse
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.IntertwiningPseudoInverse

/-!
# The first vertices of a regularised pseudo-inverse

The covariant derivative `D` at `U = 1` vanishes on the constants, so its pseudo-inverse `φ = D⁺`
jumps there, and the operators of a step are built with `φ̃ = (DᵀD + Σ)⁻¹Dᵀ` for a regulariser `Σ`
on the constants.  The derivative of `φ̃` is that of the pseudo-inverse of an injective map and a
term with values in the constants.  Its fibres off the momentum `0` vanish, so its symbol is `0`,
and `φ̃` and `D φ̃` have the one-loop jets of `D⁺` and `D D⁺` (Supplement
`S-prop:current-terms`(d), `S-sec:symbols`, "Cosets").

## Main statements

* `IsOneLoopVertexFamily.const_of_forall_invariant`: operators with values in the fields invariant
  under all the translations have the symbol `0`.
* `IsOneLoopJet.regPinv`, `IsOneLoopJet.comp_regPinv`.

## References

* Supplement `S-prop:current-terms`(d) ("replacing `φ_A` by its derivative
  `(∂ᵀ∂)⁻¹[D₁ᵀ(1 - Π_D)A - ∂ᵀD₁φ_A]` ... raises the degree of its term by at most `1`"),
  `S-sec:symbols` ("Cosets").
-/

@[expose] public section

open Filter Representation AddAction ContinuousLinearMap

noncomputable section

namespace CoreLean.WilsonLoop

open scoped LinearMap.ModuleTopology

attribute [local instance] AddAction.prodSnd

/-- **An operator with values in the invariant fields vanishes on the fibres of the characters
`χ ≠ 1`.** -/
theorem blochFibre_eq_zero_of_forall_invariant {k H X X' D D' V W : Type*} [Field k]
    [AddCommGroup H] [AddAction H X] [AddAction H X'] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {c : FundamentalChart H D X} {c' : FundamentalChart H D' X'}
    {T : (X → V) →ₗ[k] (X' → W)}
    (hT : (translation k V H X).IsIntertwiningMap (translation k W H X') T)
    (h : ∀ g f, translation k W H X' g (T f) = T f) {χ : AddChar H k} (hχ : χ ≠ 1) :
    blochFibre c c' χ T = 0 := by
  obtain ⟨g, hg⟩ : ∃ g, χ g ≠ 1 := by
    by_contra! h'
    exact hχ (DFunLike.ext _ _ fun g ↦ (h' g).trans (one_apply g).symm)
  refine LinearMap.ext fun v ↦ ?_
  have h₁ := h (Multiplicative.ofAdd g) (blochWave c χ v)
  rw [← hT.isIntertwining, blochWave_mem_isotypic c χ v g, map_smul, ← sub_eq_zero] at h₁
  nth_rewrite 2 [← one_smul k (T _)] at h₁
  rw [← sub_smul, smul_eq_zero] at h₁
  rw [blochFibre_apply, h₁.resolve_left (sub_ne_zero.2 hg), map_zero, LinearMap.zero_apply]

/-- `(T^*T + S)⁻¹ (1 - T⁺T)` commutes with the unitary representations with which `T` and `S` do. -/
theorem isIntertwiningMap_regKerInverse {Γ V W : Type*} [Group Γ] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [CompleteSpace V] [CompleteSpace W] {ρ : Representation ℝ Γ V}
    {σ : Representation ℝ Γ W} (hρ : ρ.IsUnitary) (hσ : σ.IsUnitary) {S : V →L[ℝ] V} {T : V →L[ℝ] W}
    (hS : ρ.IsIntertwiningMap ρ S.toLinearMap) (hT : ρ.IsIntertwiningMap σ T.toLinearMap) :
    ρ.IsIntertwiningMap ρ (regKerInverse S T).toLinearMap := by
  have h₁ : ρ.IsIntertwiningMap ρ
      (ContinuousLinearMap.adjoint T ∘L T + S : V →L[ℝ] V).toLinearMap := by
    refine ⟨fun g v ↦ ?_⟩
    have h := (hT.adjoint hρ hσ).comp hT
    exact (congrArg₂ (· + ·) (h.isIntertwining g v) (hS.isIntertwining g v)).trans
      (map_add (ρ g) _ _).symm
  have h₂ := (hT.pinv hρ hσ).comp hT
  refine ⟨fun g v ↦ ?_⟩
  refine (congrArg (Ring.inverse (ContinuousLinearMap.adjoint T ∘L T + S) : V →L[ℝ] V)
    ((congrArg (ρ g v - ·) (h₂.isIntertwining g v)).trans (map_sub (ρ g) _ _).symm)).trans ?_
  exact (Representation.IsIntertwiningMap.ringInverse_continuousLinearMap h₁).isIntertwining g _

variable {D D' E E₀ E₀' V₀ V₀' : Type*} [Fintype D] [Fintype D']
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [NormedAddCommGroup E₀'] [InnerProductSpace ℝ E₀'] [FiniteDimensional ℝ E₀']
  [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₀'] [Module ℂ V₀']
  {α : Type*} {K : α → ℕ} [∀ a, NeZero (K a)] {Y Y' : α → Type*} [∀ a, Fintype (Y a)]
  [∀ a, Fintype (Y' a)] [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  {l : Filter α} {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)}
  {e₀ : RealForm E₀ V₀} {e₀' : RealForm E₀' V₀'}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y a ↦ E₀)}
  {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y' a ↦ E₀')}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₀'] in
/-- **Operators with values in the invariant fields** have the symbol `0`, as constant families: the
fibre at the momentum `0` does not enter. -/
theorem IsOneLoopVertexFamily.const_of_forall_invariant
    (hρ : ∀ a, (RealForm.piLp (fun _ : Y a ↦ e₀) 2).IsComplexification (ρ a)
      (translation ℂ V₀ (Site (K a)) (Y a)))
    (hσ : ∀ a, (RealForm.piLp (fun _ : Y' a ↦ e₀') 2).IsComplexification (σ a)
      (translation ℂ V₀' (Site (K a)) (Y' a)))
    {C : ∀ a, Site (K a) → PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y' a ↦ E₀'}
    (hC : ∀ a q, (ρ a).IsIntertwiningMap (σ a) (C a q).toLinearMap)
    (h : ∀ a q g f, σ a g (C a q f) = C a q f) (w κ : ℝ) :
    IsOneLoopVertexFamily (E := E) l c c' e₀ e₀' ρ σ (fun a q _ ↦ C a q) w κ 0 := by
  refine .const hρ hσ hC (c₀ := fun _ ↦ 0) ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl,
    continuousOn_const, .of_forall fun a q q' hq ↦ ?_⟩ ?_
  · refine (blochFibre_eq_zero_of_forall_invariant
      ((hρ a).isIntertwiningMap_extendHom (hσ a) (hC a q)) (fun g f ↦ ?_) fun h1 ↦ hq.2 ?_).symm
    · refine LinearMap.congr_fun (RealForm.ext_incl (RealForm.piLp (fun _ : Y a ↦ e₀) 2)
        (T := (translation ℂ V₀' (Site (K a)) (Y' a) g) ∘ₗ
          RealForm.extendHom _ (RealForm.piLp (fun _ : Y' a ↦ e₀') 2) (C a q).toLinearMap)
        (T' := RealForm.extendHom _ (RealForm.piLp (fun _ : Y' a ↦ e₀') 2) (C a q).toLinearMap)
        fun x ↦ ?_) f
      rw [LinearMap.comp_apply, RealForm.extendHom_incl, ← hσ a]
      exact congrArg _ (h a q g x)
    · rw [planeWave_injective (h1.trans planeWave_zero.symm)]
      exact zero_mem _
  · have h0 : e₀.cellL e₀' (0 : (D → V₀) →ₗ[ℂ] D' → V₀') = 0 := by
      ext
      simp
    simp only [h0]
    exact ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ differentiableAt_const _, fun _ _ ↦ by simp,
      fun _ _ ↦ by simp⟩

/-- **The jet of a regularised pseudo-inverse** (Supplement `S-prop:current-terms`(d)): at the field
`0` let `T⁺` have the degree `v`, and `T T⁺` and the change of `T` the degree `0`; let the operator
`(TᵀT + S)⁻¹` on the kernel of `T` have the symbol `0`.  Then `(TᵀT + S)⁻¹Tᵀ` has the degree `v`
with the cost `v` of an insertion. -/
theorem IsOneLoopJet.regPinv
    {F : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y' a ↦ E₀'}
    {S : ∀ a, Site (K a) → PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y a ↦ E₀}
    {v M₁ M₂ M : ℝ}
    (hF : IsOneLoopJet l c c' e₀ e₀' ρ σ (fun a q B ↦ F a q B - F a q 0) 0 0 M)
    (hσ : ∀ a, (RealForm.piLp (fun _ : Y' a ↦ e₀') 2).IsComplexification (σ a)
      (translation ℂ V₀' (Site (K a)) (Y' a)))
    (hS : ∀ a q, ContinuousLinearMap.adjoint (S a q) = S a q)
    (hTS : ∀ a q, F a q 0 ∘L S a q = 0)
    (hu : ∀ a q, IsUnit (ContinuousLinearMap.adjoint (F a q 0) ∘L F a q 0 + S a q))
    (hφ : IsOneLoopVertexFamily (E := E) l c' c e₀' e₀ σ ρ (fun a q _ ↦ (F a q 0).pinv) v 0 M₁)
    (hv : 0 ≤ v)
    (hR : IsOneLoopVertexFamily (E := E) l c' c' e₀' e₀' σ σ
      (fun a q _ ↦ F a q 0 ∘L (F a q 0).pinv) 0 0 M₂)
    (hP : IsOneLoopVertexFamily (E := E) l c c e₀ e₀ ρ ρ
      (fun a q _ ↦ regKerInverse (S a q) (F a q 0)) v 0 0) :
    IsOneLoopJet l c' c e₀' e₀ σ ρ (fun a q B ↦ ContinuousLinearMap.regPinv (S a q) (F a q B)) v v
      (M₁ + (36 * M₁ ^ 2 * M + 216 * M₁ ^ 2 * M * (1 + M₂))) := by
  obtain ⟨A, hA, h0, hd⟩ := hF
  replace h0 : ∀ᶠ a in l, ∀ q, A a q 0 = 0 :=
    h0.mono fun a h q ↦ (h q).symm.trans (sub_self _)
  have hQ : IsOneLoopVertexFamily (E := E) l c' c' e₀' e₀' σ σ
      (fun a q _ ↦ .id ℝ _ - F a q 0 ∘L (F a q 0).pinv) 0 0 (1 + M₂) :=
    (IsOneLoopVertexFamily.id hσ 0).sub hR
  have h₁ := IsOneLoopVertexFamily.pinv_add_pinvDeriv (T := fun a q ↦ F a q 0) hσ hφ hv hR hA h0
  have h₂ := hP.comp (hA.adjoint.comp hQ le_rfl le_rfl (add_zero 0)) hv le_rfl (add_zero v)
  refine ⟨_, (h₁.add (h₂.mono_of_apply_zero (w' := v) (κ' := v) (h0.mono fun a h0 q ↦ ?_)
    (by linarith) (by linarith))).mono (le_of_eq (by ring)), h0.mono fun a h0 q ↦ ?_, ?_⟩
  · simp only [h0, map_zero, zero_comp, comp_zero]
  · simp only [h0, map_zero, zero_comp, comp_zero, add_zero]
    exact regPinv_eq_pinv (hS a q) (hTS a q) (hu a q)
  · filter_upwards [hd] with a hd q
    obtain ⟨F', hF', hA'⟩ := hd q
    have hF' : HasFDerivAt (F a q) F' 0 := by simpa using hF'.add_const (F a q 0)
    obtain ⟨L, hL, hL'⟩ := hasFDerivAt_regPinv (hS a q) (hTS a q) (hu a q) hF' rfl
    refine ⟨L, hL, ?_⟩
    refine (((pinvDeriv (F a q 0)).hasFDerivAt.comp _ hA').const_add _ |>.add
      ((hasFDerivAt_const _ _).clm_comp
        (hA'.adjoint.clm_comp (hasFDerivAt_const _ _)))).congr_fderiv
          (ContinuousLinearMap.ext fun x ↦ ?_)
    rw [hL']
    ext y
    simp [ContinuousLinearMap.realAdjoint_apply]

/-- **The jet of `T (TᵀT + S)⁻¹Tᵀ`** (Supplement `S-prop:current-terms`(d)): the degree `0`, with
the cost `v` of an insertion. -/
theorem IsOneLoopJet.comp_regPinv
    {F : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y' a ↦ E₀'}
    {S : ∀ a, Site (K a) → PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y a ↦ E₀}
    {v M₁ M₂ M : ℝ}
    (hF : IsOneLoopJet l c c' e₀ e₀' ρ σ (fun a q B ↦ F a q B - F a q 0) 0 0 M)
    (hσ : ∀ a, (RealForm.piLp (fun _ : Y' a ↦ e₀') 2).IsComplexification (σ a)
      (translation ℂ V₀' (Site (K a)) (Y' a)))
    (hS : ∀ a q, ContinuousLinearMap.adjoint (S a q) = S a q)
    (hTS : ∀ a q, F a q 0 ∘L S a q = 0)
    (hu : ∀ a q, IsUnit (ContinuousLinearMap.adjoint (F a q 0) ∘L F a q 0 + S a q))
    (hφ : IsOneLoopVertexFamily (E := E) l c' c e₀' e₀ σ ρ (fun a q _ ↦ (F a q 0).pinv) v 0 M₁)
    (hv : 0 ≤ v)
    (hR : IsOneLoopVertexFamily (E := E) l c' c' e₀' e₀' σ σ
      (fun a q _ ↦ F a q 0 ∘L (F a q 0).pinv) 0 0 M₂) :
    IsOneLoopJet l c' c' e₀' e₀' σ σ
      (fun a q B ↦ F a q B ∘L ContinuousLinearMap.regPinv (S a q) (F a q B)) 0 v
      (M₂ + 72 * (1 + M₂) * M * M₁) := by
  obtain ⟨A, hA, h0, hd⟩ := hF
  replace h0 : ∀ᶠ a in l, ∀ q, A a q 0 = 0 :=
    h0.mono fun a h q ↦ (h q).symm.trans (sub_self _)
  refine ⟨_, IsOneLoopVertexFamily.comp_pinv_add_compPinvDeriv (T := fun a q ↦ F a q 0) hσ hφ hv
    hR hA h0, h0.mono fun a h0 q ↦ ?_, ?_⟩
  · simp only [h0, map_zero, add_zero]
    rw [regPinv_eq_pinv (hS a q) (hTS a q) (hu a q)]
  · filter_upwards [hd] with a hd q
    obtain ⟨F', hF', hA'⟩ := hd q
    have hF' : HasFDerivAt (F a q) F' 0 := by simpa using hF'.add_const (F a q 0)
    exact ⟨_, hasFDerivAt_comp_regPinv (hS a q) (hTS a q) (hu a q) hF' rfl,
      ((compPinvDeriv (F a q 0)).hasFDerivAt.comp _ hA').const_add _⟩

end CoreLean.WilsonLoop
