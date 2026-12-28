module

public import CoreLean.WilsonLoop.Core.ComponentField
public import CoreLean.WilsonLoop.Core.ComponentVertexFamilies
public import CoreLean.WilsonLoop.Core.OneLoopJet
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContDiff.MixedJet

/-!
# Families of two fields with one-loop mixed jets

The vertex of the current term is a mixed second derivative, once in the background field `x` and
once in the field `y` of the current (Supplement `S-prop:current-terms`(d)).  So of a family
`F(x, y)` of operators only the value, the first derivatives and the mixed derivative `∂ₓ∂_y F` at
`0` enter.  For the plane waves of the components `ν` of `x` and `μ` of `y` these are the vertices
of a family `A` of one field `B`, where `B₁` is read as `x_ν` and `B₀` as `y_μ`
(`componentField`).  If the vertices of `A` have one-loop bounds we say that `F` has a one-loop
mixed jet.

A family of `x` alone needs a one-loop jet of the first order only
(`IsOneLoopJet.isOneLoopMixedJet_fst`): no second derivative in the background is needed.  Families
of `y` alone, such as those linear in the current, are vertex families
(`IsOneLoopVertexFamily.isOneLoopMixedJet_snd`).  Sums, composites, transposes and inverses of
coercive families keep the property.

## Main definitions

* `IsOneLoopMixedJet l c c' e₀ e₀' ρ σ F w κ M`.

## References

* Supplement `S-prop:current-terms`(d), `S-eq:theta-trace`.
-/

@[expose] public section

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

open scoped LinearMap.ModuleTopology InnerProductSpace Topology

attribute [local instance] AddAction.prodSnd

variable {D D' D'' E E₀ E₀' E₀'' V₀ V₀' V₀'' : Type*} [Fintype D] [Fintype D'] [Fintype D'']
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [NormedAddCommGroup E₀'] [InnerProductSpace ℝ E₀'] [FiniteDimensional ℝ E₀']
  [NormedAddCommGroup E₀''] [InnerProductSpace ℝ E₀''] [FiniteDimensional ℝ E₀'']
  [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₀'] [Module ℂ V₀'] [AddCommGroup V₀'']
  [Module ℂ V₀''] {α : Type*} {K : α → ℕ} [∀ a, NeZero (K a)]
  {Y Y' Y'' : α → Type*} [∀ a, Fintype (Y a)] [∀ a, Fintype (Y' a)] [∀ a, Fintype (Y'' a)]
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  [∀ a, AddAction (Site (K a)) (Y'' a)]

/-- **A family of operators of two fields with a one-loop mixed jet** (Supplement
`S-prop:current-terms`(d)): for all components `μ`, `ν` there is a vertex family `A` of one field
with symbols of the degree `w`, the cost `κ` of an insertion and the constant `M`, such that on the
large tori `(x, y) ↦ F(x_ν, y_μ)` and `(x, y) ↦ A(x₁ + y₀)` have the same mixed jet at `0`; here
`x_ν` has the component `x₁` at `ν` only, and `y_μ` the component `y₀` at `μ`. -/
def IsOneLoopMixedJet (l : Filter α)
    (c : ∀ a, FundamentalChart (Site (K a)) D (Y a))
    (c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a))
    (e₀ : RealForm E₀ V₀) (e₀' : RealForm E₀' V₀')
    (ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y a ↦ E₀))
    (σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y' a ↦ E₀'))
    (F : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) × (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y' a ↦ E₀') (w κ M : ℝ) : Prop :=
  ∀ μ ν : Fin 4, ∃ A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y' a ↦ E₀',
    IsOneLoopVertexFamily l c c' e₀ e₀' ρ σ A w κ M ∧ ∀ᶠ a in l, ∀ q,
      MixedJetEq (fun p ↦ F a q (componentField E _ 1 ν p.1, componentField E _ 0 μ p.2))
        fun p ↦ A a q (componentField E _ 1 1 p.1 + componentField E _ 0 0 p.2)

variable {l : Filter α} {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)}
  {c'' : ∀ a, FundamentalChart (Site (K a)) D'' (Y'' a)}
  {e₀ : RealForm E₀ V₀} {e₀' : RealForm E₀' V₀'} {e₀'' : RealForm E₀'' V₀''}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y a ↦ E₀)}
  {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y' a ↦ E₀')}
  {τ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y'' a ↦ E₀'')}
  {w w' κ κ' M M' : ℝ}

omit [FiniteDimensional ℝ E₀'] in
/-- **A family of the background alone** has a one-loop mixed jet, if its first order has one-loop
bounds. -/
theorem IsOneLoopJet.isOneLoopMixedJet_fst {F : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y' a ↦ E₀'}
    (h : IsOneLoopJet l c c' e₀ e₀' ρ σ F w κ M)
    (hF : ∀ᶠ a in l, ∀ q, ContDiffAt ℝ 2 (F a q) 0) :
    IsOneLoopMixedJet l c c' e₀ e₀' ρ σ (fun a q p ↦ F a q p.1) w κ M := fun μ ν ↦ by
  obtain ⟨A, hA, h0, hd⟩ := h
  refine ⟨_, hA.comp_componentField 1 ν, ?_⟩
  have hA2 : ∀ᶠ a in l, ∀ q, ContDiffAt ℝ 2 (A a q) 0 := hA.elim fun _ h ↦ h.1.contDiffAt
  filter_upwards [hF, hA2, hd, h0] with a hF hA2 hd h0 q
  obtain ⟨F', h₁, h₂⟩ := hd q
  set J := componentField E (Site (K a)) 1 ν
  have hc {f : (Fin 4 × Site (K a) → E) →
        PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y' a ↦ E₀'}
      (hf : ContDiffAt ℝ 2 f 0) : ContDiffAt ℝ 2 (fun x ↦ f (J x)) 0 :=
    ContDiffAt.comp (0 : Fin 4 × Site (K a) → E) (by simpa using hf) J.contDiff.contDiffAt
  have hd' {f : (Fin 4 × Site (K a) → E) →
        PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y' a ↦ E₀'}
      (hf : HasFDerivAt f F' 0) : fderiv ℝ (fun x ↦ f (J x)) 0 = F' ∘L J :=
    (HasFDerivAt.comp (0 : Fin 4 × Site (K a) → E) (by simpa using hf) J.hasFDerivAt).fderiv
  have h₃ := MixedJetEq.comp_fst (Y := Fin 4 × Site (K a) → E) (hc (hF q))
  have h₄ := MixedJetEq.comp_fst (Y := Fin 4 × Site (K a) → E) (hc (hA2 q))
  rw [hd' h₁] at h₃
  rw [hd' h₂] at h₄
  simp only [map_zero, h0] at h₃ h₄
  simpa only [map_add, componentField_comp_self, add_zero, J,
    componentField_comp_of_ne (one_ne_zero (α := Fin 4))] using h₃.trans h₄.symm

omit [FiniteDimensional ℝ E₀'] in
/-- **A vertex family of the second field alone** has a one-loop mixed jet. -/
theorem IsOneLoopVertexFamily.isOneLoopMixedJet_snd {F : ∀ a, Site (K a) →
      (Fin 4 × Site (K a) → E) → PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y' a ↦ E₀'}
    (hF : IsOneLoopVertexFamily l c c' e₀ e₀' ρ σ F w κ M) :
    IsOneLoopMixedJet l c c' e₀ e₀' ρ σ (fun a q p ↦ F a q p.2) w κ M := fun μ ν ↦ by
  refine ⟨_, hF.comp_componentField 0 μ, ?_⟩
  have hF2 : ∀ᶠ a in l, ∀ q, ContDiffAt ℝ 2 (F a q) 0 := hF.elim fun _ h ↦ h.1.contDiffAt
  filter_upwards [hF2] with a ha q
  simp only [map_add, componentField_comp_self, zero_add,
    componentField_comp_of_ne (zero_ne_one (α := Fin 4))]
  exact .refl (ContDiffAt.comp (0 : (Fin 4 × Site (K a) → E) × (Fin 4 × Site (K a) → E))
    (by simpa using ha q)
    ((componentField E (Site (K a)) 0 μ).contDiff.comp contDiff_snd).contDiffAt)

namespace IsOneLoopMixedJet

variable {F F₁ : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) × (Fin 4 × Site (K a) → E) →
    PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y' a ↦ E₀'}

omit [FiniteDimensional ℝ E₀'] in
/-- The bounds hold with any larger constant. -/
theorem mono (h : IsOneLoopMixedJet l c c' e₀ e₀' ρ σ F w κ M) (hM : M ≤ M') :
    IsOneLoopMixedJet l c c' e₀ e₀' ρ σ F w κ M' :=
  fun μ ν ↦ (h μ ν).imp fun _ h ↦ ⟨h.1.mono hM, h.2⟩

omit [FiniteDimensional ℝ E₀'] in
/-- The bounds hold with any larger cost of an insertion. -/
theorem mono_degree (h : IsOneLoopMixedJet l c c' e₀ e₀' ρ σ F w κ M) (hκ : κ ≤ κ') :
    IsOneLoopMixedJet l c c' e₀ e₀' ρ σ F w κ' M :=
  fun μ ν ↦ (h μ ν).imp fun _ h ↦ ⟨h.1.mono_degree hκ, h.2⟩

omit [FiniteDimensional ℝ E₀'] in
/-- The mixed jet depends on the family only through its values. -/
theorem congr (h : IsOneLoopMixedJet l c c' e₀ e₀' ρ σ F w κ M)
    (hF : ∀ a q p, F a q p = F₁ a q p) : IsOneLoopMixedJet l c c' e₀ e₀' ρ σ F₁ w κ M :=
  (funext fun a ↦ funext fun q ↦ funext (hF a q) : F = F₁) ▸ h

omit [FiniteDimensional ℝ E₀'] in
/-- The mixed jet depends on the germ of the family at `0` only. -/
theorem congr_of_eventuallyEq (h : IsOneLoopMixedJet l c c' e₀ e₀' ρ σ F w κ M)
    (hF : ∀ᶠ a in l, ∀ q, F₁ a q =ᶠ[𝓝 0] F a q) :
    IsOneLoopMixedJet l c c' e₀ e₀' ρ σ F₁ w κ M := fun μ ν ↦ by
  obtain ⟨A, hA, hd⟩ := h μ ν
  refine ⟨A, hA, ?_⟩
  filter_upwards [hd, hF] with a ha hF q
  have ht : Tendsto (fun p : (Fin 4 × Site (K a) → E) × (Fin 4 × Site (K a) → E) ↦
      (componentField E _ 1 ν p.1, componentField E _ 0 μ p.2)) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have he := ht.eventually (hF q)
  exact (MixedJetEq.of_eventuallyEq ((ha q).contDiffAt_left.congr_of_eventuallyEq he) he).trans
    (ha q)

omit [FiniteDimensional ℝ E₀'] in
/-- **The mixed jet of a sum**: the constants add. -/
theorem add (h : IsOneLoopMixedJet l c c' e₀ e₀' ρ σ F w κ M)
    (h₁ : IsOneLoopMixedJet l c c' e₀ e₀' ρ σ F₁ w κ M') :
    IsOneLoopMixedJet l c c' e₀ e₀' ρ σ (fun a q p ↦ F a q p + F₁ a q p) w κ (M + M') :=
  fun μ ν ↦ by
  obtain ⟨A, hA, hd⟩ := h μ ν
  obtain ⟨A₁, hA₁, hd₁⟩ := h₁ μ ν
  exact ⟨_, hA.add hA₁, (hd.and hd₁).mono fun a ha q ↦ (ha.1 q).add (ha.2 q)⟩

omit [FiniteDimensional ℝ E₀'] in
/-- The mixed jet of a real multiple of a family. -/
theorem const_smul (h : IsOneLoopMixedJet l c c' e₀ e₀' ρ σ F w κ M) (r : ℝ) :
    IsOneLoopMixedJet l c c' e₀ e₀' ρ σ (fun a q p ↦ r • F a q p) w κ (|r| * M) := fun μ ν ↦ by
  obtain ⟨A, hA, hd⟩ := h μ ν
  exact ⟨_, hA.const_smul r, hd.mono fun a ha q ↦
    (ha q).comp_contDiffAt (contDiff_const_smul r).contDiffAt⟩

omit [FiniteDimensional ℝ E₀'] in
/-- The mixed jet of the negative of a family. -/
theorem neg (h : IsOneLoopMixedJet l c c' e₀ e₀' ρ σ F w κ M) :
    IsOneLoopMixedJet l c c' e₀ e₀' ρ σ (fun a q p ↦ -F a q p) w κ M := fun μ ν ↦ by
  obtain ⟨A, hA, hd⟩ := h μ ν
  exact ⟨_, hA.neg, hd.mono fun a ha q ↦ (ha q).comp_contDiffAt contDiff_neg.contDiffAt⟩

omit [FiniteDimensional ℝ E₀'] in
/-- The mixed jet of a difference: the constants add. -/
theorem sub (h : IsOneLoopMixedJet l c c' e₀ e₀' ρ σ F w κ M)
    (h₁ : IsOneLoopMixedJet l c c' e₀ e₀' ρ σ F₁ w κ M') :
    IsOneLoopMixedJet l c c' e₀ e₀' ρ σ (fun a q p ↦ F a q p - F₁ a q p) w κ (M + M') := by
  simpa only [sub_eq_add_neg] using h.add h₁.neg

variable [FiniteDimensional ℝ E]

/-- **The mixed jet of a composite.** -/
theorem comp {Γ : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) × (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y' a ↦ E₀') →L[ℝ] PiLp 2 fun _ : Y'' a ↦ E₀''}
    (hΓ : IsOneLoopMixedJet l c' c'' e₀' e₀'' σ τ Γ w κ M)
    (hF : IsOneLoopMixedJet l c c' e₀ e₀' ρ σ F w' κ M') (hw : 0 ≤ w) (hw' : 0 ≤ w') {v : ℝ}
    (hv : w + w' = v) :
    IsOneLoopMixedJet l c c'' e₀ e₀'' ρ τ (fun a q p ↦ Γ a q p ∘L F a q p) v κ (6 * M * M') :=
  fun μ ν ↦ by
  obtain ⟨A, hA, hd⟩ := hΓ μ ν
  obtain ⟨A₁, hA₁, hd₁⟩ := hF μ ν
  exact ⟨_, hA.comp hA₁ hw hw' hv, (hd.and hd₁).mono fun a ha q ↦ (ha.1 q).clm_comp (ha.2 q)⟩

/-- **The mixed jet of the transposes.** -/
theorem adjoint (h : IsOneLoopMixedJet l c c' e₀ e₀' ρ σ F w κ M) :
    IsOneLoopMixedJet l c' c e₀' e₀ σ ρ (fun a q p ↦ ContinuousLinearMap.adjoint (F a q p))
      w κ M := fun μ ν ↦ by
  obtain ⟨A, hA, hd⟩ := h μ ν
  exact ⟨_, hA.adjoint, hd.mono fun a ha q ↦ (ha q).comp_contDiffAt
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := PiLp 2 fun _ : Y a ↦ E₀)
      (F := PiLp 2 fun _ : Y' a ↦ E₀')).toContinuousLinearEquiv.contDiff.contDiffAt⟩

/-- **The mixed jet of the inverse of a coercive family** of the degree `0`. -/
theorem ringInverse_of_coercive [l.NeBot] (hK : Tendsto K l atTop)
    {F : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) × (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y a ↦ E₀} {γ : ℝ}
    (h : IsOneLoopMixedJet l c c e₀ e₀ ρ ρ F 0 κ M) (hγ : 0 < γ)
    (hc : ∀ᶠ a in l, ∀ q f, γ * ‖f‖ ^ 2 ≤ ⟪f, F a q 0 f⟫_ℝ) :
    IsOneLoopMixedJet l c c e₀ e₀ ρ ρ (fun a q p ↦ Ring.inverse (F a q p)) 0 κ
      (coerciveInverseJetConst γ M) := fun μ ν ↦ by
  obtain ⟨A, hA, hd⟩ := h μ ν
  have h0 : ∀ᶠ a in l, ∀ q, F a q 0 = A a q 0 := hd.mono fun a ha q ↦ by
    simpa [Prod.mk_zero_zero] using (ha q).apply_zero
  refine ⟨_, hA.ringInverse_of_coercive hK hγ ((hc.and h0).mono fun a ha q ↦ ha.2 q ▸ ha.1 q),
    (hd.and hc).mono fun a ha q ↦ (ha.1 q).comp_contDiffAt ?_⟩
  have hu := ContinuousLinearMap.isUnit_of_forall_mul_sq_le_re_inner (𝕜 := ℝ) hγ (ha.2 q)
  obtain ⟨u, hu⟩ := hu
  have h := contDiffAt_ringInverse ℝ (n := 2) u
  rw [hu] at h
  simp only [Prod.fst_zero, Prod.snd_zero, map_zero, Prod.mk_zero_zero]
  exact h

end IsOneLoopMixedJet

end CoreLean.WilsonLoop
