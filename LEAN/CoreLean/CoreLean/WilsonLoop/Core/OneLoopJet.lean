module

public import CoreLean.WilsonLoop.Core.OneLoopVertexFamilyCoercive
public import CoreLean.WilsonLoop.Core.VertexFamilyGerm
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.OperatorProducts

/-!
# Families whose vertices of first order have one-loop bounds

The mixed second derivative of the current term at `(U, J) = (1, 0)` contains only the first
derivatives in `U` of the operators.  A family `F(B)` of operators *has a one-loop jet* if it has at
`B = 0` the value and the derivative of a vertex family with one-loop bounds
(`IsOneLoopVertexFamily`).  The rules for sums, composites, transposes and inverses are those of the
vertex families.  The rules `IsOneLoopJet.comp_ringInverse_comp_adjoint` and
`IsOneLoopJet.comp_square_sub` concern the propagators, the inverses of sums of squares `TᵀT` of
maps whose norms grow with the inverse of the spacing.  They ask for bounds of the products of the
propagator with `T` and of the change of `T`, not of `T` (Supplement `S-prop:current-terms`(d):
"once the fine derivatives ... have been moved onto the adjacent `G'`, `H`, `G`").

## Main definitions

* `IsOneLoopJet l c c' e₀ e₀' ρ σ F w κ M`.

## Main statements

* `IsOneLoopVertexFamily.isOneLoopJet`, `IsOneLoopJet.add`, `.sub`, `.neg`, `.comp`, `.adjoint`,
  `.ringInverse_of_coercive`, `.sub_apply_zero`.
* `IsOneLoopJet.comp_ringInverse_comp_adjoint`: `S N⁻¹ Rᵀ`.
* `IsOneLoopJet.ringInverse_of_sub`: `N⁻¹`.
* `IsOneLoopJet.comp_square_sub`: the change of `X TᵀT Zᵀ`.

## References

* Supplement `S-prop:current-terms`(d), `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter Representation AddAction ContinuousLinearMap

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

/-- **A family of operators with a one-loop jet** (Supplement `S-prop:current-terms`(d)): on the
large tori it has at the field `0` the value and the derivative of a vertex family with symbols of
the degree `w`, the cost `κ` of an insertion and the constant `M`. -/
def IsOneLoopJet (l : Filter α)
    (c : ∀ a, FundamentalChart (Site (K a)) D (Y a))
    (c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a))
    (e₀ : RealForm E₀ V₀) (e₀' : RealForm E₀' V₀')
    (ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y a ↦ E₀))
    (σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y' a ↦ E₀'))
    (F : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y' a ↦ E₀') (w κ M : ℝ) : Prop :=
  ∃ A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y' a ↦ E₀',
    IsOneLoopVertexFamily l c c' e₀ e₀' ρ σ A w κ M ∧
    (∀ᶠ a in l, ∀ q, F a q 0 = A a q 0) ∧ ∀ᶠ a in l, ∀ q, ∃ F' : (Fin 4 × Site (K a) → E) →L[ℝ]
        PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y' a ↦ E₀',
      HasFDerivAt (F a q) F' 0 ∧ HasFDerivAt (A a q) F' 0

variable {l : Filter α} {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)}
  {c'' : ∀ a, FundamentalChart (Site (K a)) D'' (Y'' a)}
  {e₀ : RealForm E₀ V₀} {e₀' : RealForm E₀' V₀'} {e₀'' : RealForm E₀'' V₀''}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y a ↦ E₀)}
  {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y' a ↦ E₀')}
  {τ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y'' a ↦ E₀'')}
  {F F₁ : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
    PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y' a ↦ E₀'} {w w' κ κ' M M' M'' : ℝ}

omit [FiniteDimensional ℝ E₀'] in
/-- A vertex family with one-loop bounds is its own jet. -/
theorem IsOneLoopVertexFamily.isOneLoopJet
    (h : IsOneLoopVertexFamily l c c' e₀ e₀' ρ σ F w κ M) :
    IsOneLoopJet l c c' e₀ e₀' ρ σ F w κ M := by
  obtain ⟨s, hs, -⟩ := id h
  exact ⟨F, h, .of_forall fun _ _ ↦ rfl, hs.contDiffAt.mono fun a ha q ↦
    have := ((ha q).differentiableAt two_ne_zero).hasFDerivAt; ⟨_, this, this⟩⟩

omit [FiniteDimensional ℝ E₀'] in
/-- **The value at `0` of a vertex family**, as a constant family. -/
theorem IsOneLoopVertexFamily.apply_zero (h : IsOneLoopVertexFamily l c c' e₀ e₀' ρ σ F w κ M) :
    IsOneLoopVertexFamily (E := E) l c c' e₀ e₀' ρ σ (fun a q _ ↦ F a q 0) w κ M := by
  obtain ⟨s, hs, hsb⟩ := h
  exact ⟨VertexSymbols.const s.f₀,
    { isComplexification_left := hs.isComplexification_left
      isComplexification_right := hs.isComplexification_right
      isCovariantNear := hs.isCovariantNear.mono fun _ h q g ↦ .of_forall fun _ ↦ by
        simpa only [map_zero] using (h q g).self_of_nhds
      contDiffAt := .of_forall fun _ _ ↦ contDiffAt_const
      symbol_zero := hs.symbol_zero
      hasVertexSymbols := HasVertexSymbolsAlong.const fun a q ↦ F a q 0 },
    VertexSymbols.hasOneLoopDegree_const hsb.zero_order⟩

namespace IsOneLoopJet

omit [FiniteDimensional ℝ E₀'] in
/-- The bounds hold with any larger constant. -/
theorem mono (h : IsOneLoopJet l c c' e₀ e₀' ρ σ F w κ M) (hM : M ≤ M') :
    IsOneLoopJet l c c' e₀ e₀' ρ σ F w κ M' :=
  h.imp fun _ h ↦ ⟨h.1.mono hM, h.2⟩

omit [FiniteDimensional ℝ E₀'] in
/-- The bounds hold with any larger cost of an insertion. -/
theorem mono_degree (h : IsOneLoopJet l c c' e₀ e₀' ρ σ F w κ M) (hκ : κ ≤ κ') :
    IsOneLoopJet l c c' e₀ e₀' ρ σ F w κ' M :=
  h.imp fun _ h ↦ ⟨h.1.mono_degree hκ, h.2⟩

omit [FiniteDimensional ℝ E₀'] in
/-- The constant is nonnegative. -/
theorem nonneg (h : IsOneLoopJet l c c' e₀ e₀' ρ σ F w κ M) : 0 ≤ M :=
  h.elim fun _ h ↦ h.1.nonneg

omit [FiniteDimensional ℝ E₀'] in
/-- The jet depends on the family only through its values. -/
theorem congr (h : IsOneLoopJet l c c' e₀ e₀' ρ σ F w κ M) (hF : ∀ a q B, F a q B = F₁ a q B) :
    IsOneLoopJet l c c' e₀ e₀' ρ σ F₁ w κ M :=
  (funext fun a ↦ funext fun q ↦ funext (hF a q) : F = F₁) ▸ h

omit [FiniteDimensional ℝ E₀'] in
/-- The jet depends on the germs of the family at the field `0` on the large tori only. -/
theorem congr_of_eventuallyEq (h : IsOneLoopJet l c c' e₀ e₀' ρ σ F w κ M)
    (hF : ∀ᶠ a in l, ∀ q, F₁ a q =ᶠ[𝓝 0] F a q) :
    IsOneLoopJet l c c' e₀ e₀' ρ σ F₁ w κ M := by
  obtain ⟨A, hA, hA0, hd⟩ := h
  refine ⟨A, hA, (hA0.and hF).mono fun a ha q ↦ (ha.2 q).eq_of_nhds.trans (ha.1 q), ?_⟩
  filter_upwards [hd, hF] with a ha hF q
  exact (ha q).imp fun _ h ↦ ⟨h.1.congr_of_eventuallyEq (hF q), h.2⟩

omit [FiniteDimensional ℝ E₀'] in
/-- The family is differentiable at the field `0`. -/
theorem eventually_differentiableAt (h : IsOneLoopJet l c c' e₀ e₀' ρ σ F w κ M) :
    ∀ᶠ a in l, ∀ q, DifferentiableAt ℝ (F a q) 0 :=
  h.elim fun _ h ↦ h.2.2.mono fun _ h q ↦ (h q).elim fun _ h ↦ h.1.differentiableAt

omit [FiniteDimensional ℝ E₀'] in
/-- The degrees of a family which vanishes at the field `0` on the large tori
(`IsOneLoopVertexFamily.mono_of_apply_zero`). -/
theorem mono_of_apply_zero (h : IsOneLoopJet l c c' e₀ e₀' ρ σ F w κ M)
    (h0 : ∀ᶠ a in l, ∀ q, F a q 0 = 0) (h₁ : w + κ ≤ w' + κ') (h₂ : w + 2 * κ ≤ w' + 2 * κ') :
    IsOneLoopJet l c c' e₀ e₀' ρ σ F w' κ' M :=
  h.imp fun _ h ↦ ⟨h.1.mono_of_apply_zero
    ((h.2.1.and h0).mono fun _ ha q ↦ (ha.1 q).symm.trans (ha.2 q)) h₁ h₂, h.2⟩

omit [FiniteDimensional ℝ E₀'] in
/-- **The jet of a sum**: the constants add. -/
theorem add (h : IsOneLoopJet l c c' e₀ e₀' ρ σ F w κ M)
    (h₁ : IsOneLoopJet l c c' e₀ e₀' ρ σ F₁ w κ M') :
    IsOneLoopJet l c c' e₀ e₀' ρ σ (fun a q B ↦ F a q B + F₁ a q B) w κ (M + M') := by
  obtain ⟨A, hA, h0, hd⟩ := h
  obtain ⟨A₁, hA₁, h0₁, hd₁⟩ := h₁
  refine ⟨_, hA.add hA₁,
    (h0.and h0₁).mono fun a h0 q ↦ by beta_reduce; rw [h0.1, h0.2], ?_⟩
  filter_upwards [hd, hd₁] with a ha ha₁ q
  obtain ⟨_, h, h'⟩ := ha q
  obtain ⟨_, h₁, h₁'⟩ := ha₁ q
  exact ⟨_, h.add h₁, h'.add h₁'⟩

omit [FiniteDimensional ℝ E₀'] in
/-- The jet of the negative of a family. -/
theorem neg (h : IsOneLoopJet l c c' e₀ e₀' ρ σ F w κ M) :
    IsOneLoopJet l c c' e₀ e₀' ρ σ (fun a q B ↦ -F a q B) w κ M := by
  obtain ⟨A, hA, h0, hd⟩ := h
  exact ⟨_, hA.neg, h0.mono fun a h0 q ↦ by beta_reduce; rw [h0], hd.mono fun a ha q ↦
    (ha q).elim fun _ h ↦ ⟨_, h.1.neg, h.2.neg⟩⟩

omit [FiniteDimensional ℝ E₀'] in
/-- The jet of a difference: the constants add. -/
theorem sub (h : IsOneLoopJet l c c' e₀ e₀' ρ σ F w κ M)
    (h₁ : IsOneLoopJet l c c' e₀ e₀' ρ σ F₁ w κ M') :
    IsOneLoopJet l c c' e₀ e₀' ρ σ (fun a q B ↦ F a q B - F₁ a q B) w κ (M + M') :=
  (h.add h₁.neg).congr fun _ _ _ ↦ (sub_eq_add_neg _ _).symm

omit [FiniteDimensional ℝ E₀'] in
/-- **The value at the field `0`**, as a constant family. -/
theorem apply_zero (h : IsOneLoopJet l c c' e₀ e₀' ρ σ F w κ M) :
    IsOneLoopVertexFamily (E := E) l c c' e₀ e₀' ρ σ (fun a q _ ↦ F a q 0) w κ M :=
  h.elim fun _ h ↦ h.1.apply_zero.congr_of_eventuallyEq
    (h.2.1.mono fun _ h0 q ↦ .of_forall fun _ ↦ (h0 q).symm)

omit [FiniteDimensional ℝ E₀'] in
/-- **The change of a family from its value at `0`.** -/
theorem sub_apply_zero (h : IsOneLoopJet l c c' e₀ e₀' ρ σ F w κ M) :
    IsOneLoopJet l c c' e₀ e₀' ρ σ (fun a q B ↦ F a q B - F a q 0) w κ (M + M) :=
  h.sub h.apply_zero.isOneLoopJet

variable [FiniteDimensional ℝ E]

/-- **The jet of a composite.** -/
theorem comp {Γ : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y' a ↦ E₀') →L[ℝ] PiLp 2 fun _ : Y'' a ↦ E₀''}
    (hΓ : IsOneLoopJet l c' c'' e₀' e₀'' σ τ Γ w κ M)
    (hF : IsOneLoopJet l c c' e₀ e₀' ρ σ F w' κ M') (hw : 0 ≤ w) (hw' : 0 ≤ w') {v : ℝ}
    (hv : w + w' = v) :
    IsOneLoopJet l c c'' e₀ e₀'' ρ τ (fun a q B ↦ Γ a q B ∘L F a q B) v κ (6 * M * M') := by
  obtain ⟨A, hA, h0, hd⟩ := hΓ
  obtain ⟨A₁, hA₁, h0₁, hd₁⟩ := hF
  refine ⟨_, hA.comp hA₁ hw hw' hv,
    (h0.and h0₁).mono fun a h0 q ↦ by beta_reduce; rw [h0.1, h0.2], ?_⟩
  filter_upwards [hd, hd₁, h0, h0₁] with a ha ha₁ h0 h0₁ q
  obtain ⟨_, h, h'⟩ := ha q
  obtain ⟨_, h₁, h₁'⟩ := ha₁ q
  refine ⟨_, h.clm_comp h₁, ?_⟩
  rw [h0, h0₁]
  exact h'.clm_comp h₁'

/-- **The jet of the transposes.** -/
theorem adjoint (h : IsOneLoopJet l c c' e₀ e₀' ρ σ F w κ M) :
    IsOneLoopJet l c' c e₀' e₀ σ ρ (fun a q B ↦ ContinuousLinearMap.adjoint (F a q B)) w κ M := by
  obtain ⟨A, hA, h0, hd⟩ := h
  exact ⟨_, hA.adjoint, h0.mono fun a h0 q ↦ by beta_reduce; rw [h0], hd.mono fun a ha q ↦
    (ha q).elim fun _ h ↦ ⟨_, h.1.adjoint, h.2.adjoint⟩⟩

/-- **The jet of the inverse of a coercive family** of the degree `0`
(`IsOneLoopVertexFamily.ringInverse_of_coercive`). -/
theorem ringInverse_of_coercive [l.NeBot] (hK : Tendsto K l atTop)
    {F : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y a ↦ E₀} {γ : ℝ}
    (h : IsOneLoopJet l c c e₀ e₀ ρ ρ F 0 κ M) (hγ : 0 < γ)
    (hc : ∀ᶠ a in l, ∀ q f, γ * ‖f‖ ^ 2 ≤ ⟪f, F a q 0 f⟫_ℝ) :
    IsOneLoopJet l c c e₀ e₀ ρ ρ (fun a q B ↦ Ring.inverse (F a q B)) 0 κ
      (coerciveInverseJetConst γ M) := by
  obtain ⟨A, hA, h0, hd⟩ := h
  refine ⟨_, hA.ringInverse_of_coercive hK hγ ((h0.and hc).mono fun a h q ↦ h.1 q ▸ h.2 q),
    h0.mono fun a h0 q ↦ by beta_reduce; rw [h0], ?_⟩
  filter_upwards [hd, hc, h0] with a ha hca h0 q
  obtain ⟨_, h, h'⟩ := ha q
  have hu := ContinuousLinearMap.isUnit_of_forall_mul_sq_le_re_inner (𝕜 := ℝ) hγ (hca q)
  refine ⟨_, h.ringInverse hu, ?_⟩
  rw [h0] at hu ⊢
  exact h'.ringInverse hu

/-- **The jet of `S N⁻¹ Rᵀ`** for symmetric operators `N` (Supplement `S-prop:current-terms`(d)).
At the field `0` let `S N⁻¹ Rᵀ`, `X = S N⁻¹` and `Z = R N⁻¹` have the degrees `w`, `x`, `z`.  Let
the changes of `S` and `R` have the degree `0`, and `X ΔN Zᵀ`, for the change `ΔN` of `N`, the
degree `u`.  Then `S N⁻¹ Rᵀ` has the degree `w` with the cost `κ` of an insertion, if `x`, `z` and
`u` are at most `w + κ`.  No bound of `N`, `S` or `R` is needed. -/
theorem comp_ringInverse_comp_adjoint
    {S : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y' a ↦ E₀'}
    {R : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y'' a ↦ E₀''}
    {N : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y a ↦ E₀} {x z u : ℝ}
    (hNs : ∀ᶠ a in l, ∀ q, ContinuousLinearMap.adjoint (N a q 0) = N a q 0)
    (hNu : ∀ᶠ a in l, ∀ q, IsUnit (N a q 0))
    (hNd : ∀ᶠ a in l, ∀ q, DifferentiableAt ℝ (N a q) 0)
    (hW : IsOneLoopVertexFamily (E := E) l c'' c' e₀'' e₀' τ σ (fun a q _ ↦
      S a q 0 ∘L Ring.inverse (N a q 0) ∘L ContinuousLinearMap.adjoint (R a q 0)) w 0 M)
    (hX : IsOneLoopVertexFamily (E := E) l c c' e₀ e₀' ρ σ
      (fun a q _ ↦ S a q 0 ∘L Ring.inverse (N a q 0)) x 0 M)
    (hZ : IsOneLoopVertexFamily (E := E) l c c'' e₀ e₀'' ρ τ
      (fun a q _ ↦ R a q 0 ∘L Ring.inverse (N a q 0)) z 0 M)
    (hS : IsOneLoopJet l c c' e₀ e₀' ρ σ (fun a q B ↦ S a q B - S a q 0) 0 0 M')
    (hR : IsOneLoopJet l c c'' e₀ e₀'' ρ τ (fun a q B ↦ R a q B - R a q 0) 0 0 M')
    (hN : IsOneLoopJet l c'' c' e₀'' e₀' τ σ (fun a q B ↦ (S a q 0 ∘L Ring.inverse (N a q 0)) ∘L
      (N a q B - N a q 0) ∘L ContinuousLinearMap.adjoint (R a q 0 ∘L Ring.inverse (N a q 0)))
        u 0 M'') (hx0 : 0 ≤ x) (hz0 : 0 ≤ z) (hκ : 0 ≤ κ) (hx : x ≤ w + κ) (hz : z ≤ w + κ)
    (hu : u ≤ w + κ) :
    IsOneLoopJet l c'' c' e₀'' e₀' τ σ
      (fun a q B ↦ S a q B ∘L Ring.inverse (N a q B) ∘L ContinuousLinearMap.adjoint (R a q B)) w κ
      (M + (6 * M' * M + 6 * M * M' + M'')) := by
  have h₁ := (hS.comp hZ.adjoint.isOneLoopJet le_rfl hz0 (zero_add z)).mono_of_apply_zero
    (w' := w) (κ' := κ) (.of_forall fun a q ↦ by simp) (by linarith) (by linarith)
  have h₂ := (hX.isOneLoopJet.comp hR.adjoint hx0 le_rfl (add_zero x)).mono_of_apply_zero
    (w' := w) (κ' := κ) (.of_forall fun a q ↦ by simp) (by linarith) (by linarith)
  have h₃ := hN.mono_of_apply_zero (w' := w) (κ' := κ) (.of_forall fun a q ↦ by simp) (by linarith)
    (by linarith)
  obtain ⟨A, hA, h0, hd⟩ := (hW.mono_degree hκ).isOneLoopJet.add ((h₁.add h₂).sub h₃)
  refine ⟨A, hA, h0.mono fun a h0 q ↦ Eq.trans (by simp) (h0 q), ?_⟩
  filter_upwards [hd, hNs, hNu, hNd, hS.eventually_differentiableAt,
    hR.eventually_differentiableAt] with a ha hNs hNu hNd hS hR q
  obtain ⟨A', hF, hA'⟩ := ha q
  have hS' := (show DifferentiableAt ℝ (S a q) 0 by
    simpa using (hS q).add_const (S a q 0)).hasFDerivAt
  have hR' := (show DifferentiableAt ℝ (R a q) 0 by
    simpa using (hR q).add_const (R a q 0)).hasFDerivAt
  obtain ⟨L, hL, hLv⟩ := hS'.exists_comp_ringInverse_comp_adjoint hR' (hNd q).hasFDerivAt
    (hNs q) (hNu q)
  have hX := hasFDerivAt_const (𝕜 := ℝ) (S a q 0 ∘L Ring.inverse (N a q 0))
    (0 : Fin 4 × Site (K a) → E)
  have hZ := hasFDerivAt_const (𝕜 := ℝ) (ContinuousLinearMap.adjoint
    (R a q 0 ∘L Ring.inverse (N a q 0))) (0 : Fin 4 × Site (K a) → E)
  have h₁ := (hS'.sub_const (S a q 0)).clm_comp hZ
  have h₂ := hX.clm_comp (hR'.sub_const (R a q 0)).adjoint
  have h₃ := hX.clm_comp (((hNd q).hasFDerivAt.sub_const (N a q 0)).clm_comp hZ)
  have h := hF.unique ((hasFDerivAt_const (S a q 0 ∘L Ring.inverse (N a q 0) ∘L
    ContinuousLinearMap.adjoint (R a q 0)) 0).add ((h₁.add h₂).sub h₃))
  refine ⟨L, hL, ?_⟩
  convert hA' using 1
  rw [h]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [hLv]
  simp

/-- **The jet of `X (TᵀT - T₀ᵀT₀) Zᵀ`** for operators `X`, `Z` constant in the field, `T₀ = T(0)`
(Supplement `S-prop:current-terms`(d)): only `X T₀ᵀ`, `Z T₀ᵀ` and the change of `T` enter, not the
norm of `T`. -/
theorem comp_square_sub {D₁ E₁ V₁ : Type*} [Fintype D₁] [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁] [AddCommGroup V₁] [Module ℂ V₁]
    {Y₁ : α → Type*} [∀ a, Fintype (Y₁ a)] [∀ a, AddAction (Site (K a)) (Y₁ a)]
    {c₁ : ∀ a, FundamentalChart (Site (K a)) D₁ (Y₁ a)} {e₁ : RealForm E₁ V₁}
    {ρ₁ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y₁ a ↦ E₁)}
    {X : ∀ a, Site (K a) → PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y' a ↦ E₀'}
    {Z : ∀ a, Site (K a) → PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y'' a ↦ E₀''}
    {T : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y₁ a ↦ E₁} {x z u v : ℝ}
    (hX : IsOneLoopVertexFamily (E := E) l c c' e₀ e₀' ρ σ (fun a q _ ↦ X a q) x 0 M)
    (hZ : IsOneLoopVertexFamily (E := E) l c c'' e₀ e₀'' ρ τ (fun a q _ ↦ Z a q) z 0 M)
    (hXT : IsOneLoopVertexFamily (E := E) l c₁ c' e₁ e₀' ρ₁ σ
      (fun a q _ ↦ X a q ∘L ContinuousLinearMap.adjoint (T a q 0)) u 0 M)
    (hZT : IsOneLoopVertexFamily (E := E) l c₁ c'' e₁ e₀'' ρ₁ τ
      (fun a q _ ↦ Z a q ∘L ContinuousLinearMap.adjoint (T a q 0)) v 0 M)
    (hT : IsOneLoopJet l c c₁ e₀ e₁ ρ ρ₁ (fun a q B ↦ T a q B - T a q 0) 0 0 M')
    (hx0 : 0 ≤ x) (hz0 : 0 ≤ z) (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (huz : u + z ≤ w) (hxv : x + v ≤ w) :
    IsOneLoopJet l c'' c' e₀'' e₀' τ σ (fun a q B ↦ X a q ∘L
      (ContinuousLinearMap.adjoint (T a q B) ∘L T a q B -
        ContinuousLinearMap.adjoint (T a q 0) ∘L T a q 0) ∘L ContinuousLinearMap.adjoint (Z a q))
      w 0 (72 * M ^ 2 * M') := by
  have h₁ := (hXT.isOneLoopJet.comp (hT.comp hZ.adjoint.isOneLoopJet le_rfl hz0 (zero_add z)) hu0
    hz0 rfl).mono_of_apply_zero (w' := w) (κ' := 0) (.of_forall fun a q ↦ by simp) (by linarith)
      (by linarith)
  have h₂ := (hX.isOneLoopJet.comp (hT.adjoint.comp hZT.adjoint.isOneLoopJet le_rfl hv0
    (zero_add v)) hx0 hv0 rfl).mono_of_apply_zero (w' := w) (κ' := 0) (.of_forall fun a q ↦ by simp)
      (by linarith) (by linarith)
  obtain ⟨A, hA, h0, hd⟩ := h₁.add h₂
  refine ⟨A, hA.mono (le_of_eq (by ring)), h0.mono fun a h0 q ↦ Eq.trans (by simp) (h0 q), ?_⟩
  filter_upwards [hd, hT.eventually_differentiableAt] with a ha hT q
  obtain ⟨A', hF, hA'⟩ := ha q
  have hT' := (show DifferentiableAt ℝ (T a q) 0 by
    simpa using (hT q).add_const (T a q 0)).hasFDerivAt
  have k₁ := hasFDerivAt_const (𝕜 := ℝ) (X a q) (0 : Fin 4 × Site (K a) → E)
  have k₂ := hasFDerivAt_const (𝕜 := ℝ) (ContinuousLinearMap.adjoint (Z a q))
    (0 : Fin 4 × Site (K a) → E)
  have h₁ := (hasFDerivAt_const (𝕜 := ℝ) (X a q ∘L ContinuousLinearMap.adjoint (T a q 0))
    (0 : Fin 4 × Site (K a) → E)).clm_comp ((hT'.sub_const (T a q 0)).clm_comp k₂)
  have h₂ := k₁.clm_comp ((hT'.sub_const (T a q 0)).adjoint.clm_comp (hasFDerivAt_const (𝕜 := ℝ)
    (ContinuousLinearMap.adjoint (Z a q ∘L ContinuousLinearMap.adjoint (T a q 0)))
      (0 : Fin 4 × Site (K a) → E)))
  have h := hF.unique (h₁.add h₂)
  refine ⟨_, k₁.clm_comp (((hT'.adjoint.clm_comp hT').sub_const
    (ContinuousLinearMap.adjoint (T a q 0) ∘L T a q 0)).clm_comp k₂), ?_⟩
  convert hA' using 1
  rw [h]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [ContinuousLinearMap.comp_assoc]

/-- **The jet of an inverse `N⁻¹`** for symmetric operators `N`
(`IsOneLoopJet.comp_ringInverse_comp_adjoint`): bounds of the inverse `G = N(0)⁻¹` at the field `0`
and of the change of `N` between two such inverses are used, not of `N`. -/
theorem ringInverse_of_sub {N : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y a ↦ E₀}
    {G : ∀ a, Site (K a) → PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y a ↦ E₀}
    (hNs : ∀ᶠ a in l, ∀ q, ContinuousLinearMap.adjoint (N a q 0) = N a q 0)
    (hNu : ∀ᶠ a in l, ∀ q, IsUnit (N a q 0))
    (hNd : ∀ᶠ a in l, ∀ q, DifferentiableAt ℝ (N a q) 0)
    (hG : ∀ᶠ a in l, ∀ q, G a q = Ring.inverse (N a q 0))
    (hG₀ : IsOneLoopVertexFamily (E := E) l c c e₀ e₀ ρ ρ (fun a q _ ↦ G a q) 0 0 M)
    (hN : IsOneLoopJet l c c e₀ e₀ ρ ρ (fun a q B ↦ G a q ∘L (N a q B - N a q 0) ∘L
      ContinuousLinearMap.adjoint (G a q)) 0 0 M') :
    IsOneLoopJet l c c e₀ e₀ ρ ρ (fun a q B ↦ Ring.inverse (N a q B)) 0 0
      (M + 24 * M ^ 2 + M') := by
  have hid : IsOneLoopJet (E := E) l c c e₀ e₀ ρ ρ (fun _ _ _ ↦ .id ℝ _ - .id ℝ _) 0 0 (M + M) :=
    hG₀.isOneLoopJet.sub_apply_zero.congr fun _ _ _ ↦ by simp
  replace hG₀ := hG₀.congr_of_eventuallyEq (B := fun a q _ ↦ Ring.inverse (N a q 0))
    (hG.mono fun a hG q ↦ .of_forall fun _ ↦ hG q)
  refine ((comp_ringInverse_comp_adjoint (x := 0) (z := 0) (u := 0) (S := fun _ _ _ ↦ .id ℝ _)
    (R := fun _ _ _ ↦ .id ℝ _) hNs hNu hNd (hG₀.congr fun a q _ ↦ ?_) (hG₀.congr fun a q _ ↦ ?_)
    (hG₀.congr fun a q _ ↦ ?_) hid hid (hN.congr_of_eventuallyEq (hG.mono fun a hG q ↦
      .of_forall fun B ↦ ?_)) le_rfl le_rfl le_rfl (by simp) (by simp) (by simp)).congr
        fun a q B ↦ ?_).mono (le_of_eq (by ring))
  · rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
  · rw [ContinuousLinearMap.id_comp]
  · rw [ContinuousLinearMap.id_comp]
  · beta_reduce
    rw [hG, ContinuousLinearMap.id_comp]
  · rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]

end IsOneLoopJet

end CoreLean.WilsonLoop
