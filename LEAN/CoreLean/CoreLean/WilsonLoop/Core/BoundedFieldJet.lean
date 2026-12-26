module

public import CoreLean.WilsonLoop.Core.BlochVertexFieldMap
public import CoreLean.WilsonLoop.Core.BoundedFieldBilinear
public import CoreLean.WilsonLoop.Core.OneLoopMixedJet

/-!
# Fields of the background and the current with a bounded mixed jet

The operators of a step contain the multiplication by fields `w(x, y)` which depend on the
background `x` and are linear in the current `y`, such as `H(U(x))ᵀ c(y)` (Supplement
`S-prop:current-terms`(d)).  Of such a field only the derivative `T y` in `y` and the mixed
derivative `B(x, y)` at `0` enter in the vertex of the current term.  If both are bounded in the
norm of the supremum at every momentum (`IsBoundedFieldMap`, `IsBoundedFieldMap₂`), then the
multiplication by `w(x, y)` has a one-loop mixed jet of the degree `0`, whatever the number of the
points of the cell.

A field with a part `w(x, 0)` which does not depend on the current is the sum of that part, for
which `IsOneLoopJet.isOneLoopMixedJet_fst` serves, and of a field as here.

## Main definitions

* `HasBoundedMixedPart l c e e₁ w T M`: the mixed jet of `w` is that of `T y + B(x, y)`, with `B`
  bounded by `M`.
* `IsBoundedFieldJet l c e e₁ w M`: the same, with `T` bounded by `M` too.

## Main statements

* `IsBoundedFieldJet.isOneLoopMixedJet_pointwiseMul`: the multiplication by `w(x, y)`.
* `IsOneLoopMixedJet.sum`: finite sums of one-loop mixed jets.
* `IsBoundedFieldJet.add`, `.const_smul`, `.funLeft`, `.congr_of_eventuallyEq`.

## References

* Supplement `S-prop:current-terms`(d), `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

open scoped LinearMap.ModuleTopology Topology

attribute [local instance] AddAction.prodSnd

/-- **The rule of composition with linear maps of the two variables.** -/
theorem _root_.MixedJetEq.comp_prodMap {X X' Y Y' F : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f g : X × Y → F} (h : MixedJetEq f g) (J : X' →L[ℝ] X) (J' : Y' →L[ℝ] Y) :
    MixedJetEq (fun p : X' × Y' ↦ f (J p.1, J' p.2)) fun p ↦ g (J p.1, J' p.2) := by
  set L := J.prodMap J'
  have hL : L 0 = 0 := map_zero L
  have hf : ContDiffAt ℝ 2 f (L 0) := hL ▸ h.contDiffAt_left
  have hg : ContDiffAt ℝ 2 g (L 0) := hL ▸ h.contDiffAt_right
  have hd {k : X × Y → F} (hk : ContDiffAt ℝ 2 k (L 0)) :
      fderiv ℝ (fun p ↦ k (L p)) 0 = fderiv ℝ k (L 0) ∘L L :=
    (HasFDerivAt.comp (0 : X' × Y') (hk.differentiableAt two_ne_zero).hasFDerivAt
      L.hasFDerivAt).fderiv
  refine ⟨hf.comp (0 : X' × Y') L.contDiff.contDiffAt, hg.comp (0 : X' × Y') L.contDiff.contDiffAt,
    ?_, ?_, fun x y ↦ ?_⟩
  · simpa [Prod.mk_zero_zero] using h.apply_zero
  · exact (hd hf).trans (((congrArg (· ∘L L) (hL ▸ h.fderiv_zero))).trans (hd hg).symm)
  · refine (L.fderiv_fderiv_comp_right_apply hf _ _).trans
      (Eq.trans ?_ (L.fderiv_fderiv_comp_right_apply hg _ _).symm)
    rw [hL]
    simpa [L] using h.fderiv_fderiv_zero (J x) (J' y)

/-- **The sum of families with one-loop mixed jets.** -/
theorem IsOneLoopMixedJet.sum {D D' E E₀ E₀' V₀ V₀' : Type*} [Fintype D] [Fintype D']
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup E₀]
    [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀] [NormedAddCommGroup E₀']
    [InnerProductSpace ℝ E₀'] [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₀'] [Module ℂ V₀']
    {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)] {Y Y' : α → Type*}
    [∀ a, Fintype (Y a)] [∀ a, Fintype (Y' a)] [∀ a, AddAction (Site (K a)) (Y a)]
    [∀ a, AddAction (Site (K a)) (Y' a)] {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
    {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)} {e₀ : RealForm E₀ V₀}
    {e₀' : RealForm E₀' V₀'}
    {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y a ↦ E₀)}
    {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y' a ↦ E₀')}
    {ι : Type*} {F : ι → ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) × (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y' a ↦ E₀'} {w κ : ℝ} {M : ι → ℝ}
    {s : Finset ι} (hs : s.Nonempty)
    (h : ∀ i ∈ s, IsOneLoopMixedJet l c c' e₀ e₀' ρ σ (F i) w κ (M i)) :
    IsOneLoopMixedJet l c c' e₀ e₀' ρ σ (fun a q p ↦ ∑ i ∈ s, F i a q p) w κ (∑ i ∈ s, M i) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using h i (Finset.mem_singleton_self i)
  | cons i s hi hs ih =>
    simp only [Finset.sum_cons]
    exact (h i (Finset.mem_cons_self i s)).add (ih fun j hj ↦ h j (Finset.mem_cons_of_mem hj))

variable {D D' E E₁ V V₁ : Type*} [Fintype D] [Fintype D'] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup E₁]
  [InnerProductSpace ℝ E₁] [AddCommGroup V₁] [Module ℂ V₁] {α : Type*} {K : α → ℕ}
  [∀ a, NeZero (K a)] {Y Y' : α → Type*} [∀ a, Fintype (Y a)] [∀ a, AddAction (Site (K a)) (Y a)]
  [∀ a, Fintype (Y' a)] [∀ a, AddAction (Site (K a)) (Y' a)]

/-- **The mixed part of a field `w(x, y)` with the linear part `T y` is bounded** (Supplement
`S-prop:current-terms`(d)): on the large tori `w` has at `0` the mixed jet of `T y + B(x, y)`, for a
bilinear map `B` which commutes with the translations and is bounded in the norm of the supremum by
`M`, at every momentum. -/
def HasBoundedMixedPart (l : Filter α) (c : ∀ a, FundamentalChart (Site (K a)) D (Y a))
    (e : RealForm E V) (e₁ : RealForm E₁ V₁)
    (w : ∀ a, (Fin 4 × Site (K a) → E) × (Fin 4 × Site (K a) → E) → Y a → E₁)
    (T : ∀ a, (Fin 4 × Site (K a) → E) →L[ℝ] (Y a → E₁)) (M : ℝ) : Prop :=
  ∃ B : ∀ a, (Fin 4 × Site (K a) → E) →L[ℝ] (Fin 4 × Site (K a) → E) →L[ℝ] (Y a → E₁),
    IsBoundedFieldMap₂ l c e e₁ B M ∧
      ∀ᶠ a in l, MixedJetEq (w a) fun p ↦ T a p.2 + B a p.1 p.2

/-- **A field `w(x, y)` of the background `x` and the current `y` with a bounded mixed jet**
(Supplement `S-prop:current-terms`(d)): on the large tori it has at `0` the mixed jet of
`T y + B(x, y)`, for a linear map `T` and a bilinear map `B`, both commuting with the translations
and bounded in the norm of the supremum by `M`, at every momentum. -/
def IsBoundedFieldJet (l : Filter α) (c : ∀ a, FundamentalChart (Site (K a)) D (Y a))
    (e : RealForm E V) (e₁ : RealForm E₁ V₁)
    (w : ∀ a, (Fin 4 × Site (K a) → E) × (Fin 4 × Site (K a) → E) → Y a → E₁) (M : ℝ) : Prop :=
  ∃ (T : ∀ a, (Fin 4 × Site (K a) → E) →L[ℝ] (Y a → E₁))
    (B : ∀ a, (Fin 4 × Site (K a) → E) →L[ℝ] (Fin 4 × Site (K a) → E) →L[ℝ] (Y a → E₁)),
    IsBoundedFieldMap l c e e₁ T M ∧ IsBoundedFieldMap₂ l c e e₁ B M ∧
      ∀ᶠ a in l, MixedJetEq (w a) fun p ↦ T a p.2 + B a p.1 p.2

variable {l : Filter α} {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)} {e : RealForm E V} {e₁ : RealForm E₁ V₁}
  {M M' : ℝ}

/-! ### The multiplication by a quadratic field -/

section Quadratic

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₁] {E₀ V₀ E₀' V₀' : Type*}
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀] [AddCommGroup V₀]
  [Module ℂ V₀] [NormedAddCommGroup E₀'] [InnerProductSpace ℝ E₀']
  [AddCommGroup V₀'] [Module ℂ V₀'] {e₀ : RealForm E₀ V₀} {e₀' : RealForm E₀' V₀'}
  {β : D → E₁ →L[ℝ] E₀ →L[ℝ] E₀'} {b : ℝ}

/-- The derivatives of `z ↦ T z + B(z, z)` at `0`. -/
theorem fderiv_quadratic {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : X →L[ℝ] F) (B : X →L[ℝ] X →L[ℝ] F) :
    fderiv ℝ (fun z ↦ T z + B z z) 0 = T ∧
      ∀ x y, fderiv ℝ (fderiv ℝ fun z ↦ T z + B z z) 0 x y = B x y + B y x := by
  have h (z : X) : HasFDerivAt (fun z ↦ T z + B z z) (T + (B z + B.flip z)) z := by
    refine (T.hasFDerivAt.add (B.hasFDerivAt_of_bilinear (hasFDerivAt_id z)
      (hasFDerivAt_id z))).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp
  have hd : fderiv ℝ (fun z ↦ T z + B z z) = fun z ↦ T + (B + B.flip) z :=
    funext fun z ↦ (h z).fderiv
  refine ⟨by simp [(h 0).fderiv], fun x y ↦ ?_⟩
  rw [hd, ((B + B.flip).hasFDerivAt.const_add T).fderiv]
  rfl

/-- **The multiplication by a quadratic field** `T z + B(z, z)` with bounded symbols is a one-loop
vertex family of the degree `0`. -/
theorem IsBoundedFieldMap.isOneLoopVertexFamily_pointwiseMul_quadratic
    {T : ∀ a, (Fin 4 × Site (K a) → E) →L[ℝ] (Y a → E₁)}
    {B : ∀ a, (Fin 4 × Site (K a) → E) →L[ℝ] (Fin 4 × Site (K a) → E) →L[ℝ] (Y a → E₁)}
    (hT : IsBoundedFieldMap l c e e₁ T M) (hB : IsBoundedFieldMap₂ l c e e₁ B M) (hb : 0 ≤ b)
    (hβ : ∀ d, ‖e₁.valueL₂ e₀ e₀' (complexDerivMap e₁ e₀ e₀' (β d))‖ ≤ b) :
    IsOneLoopVertexFamily l c c e₀ e₀' (fun a ↦ translationL2 ℝ E₀ (Site (K a)) (Y a))
      (fun a ↦ translationL2 ℝ E₀' (Site (K a)) (Y a))
      (fun a _ z ↦ pointwiseMul (c a) β (T a z + B a z z)) 0 0 (2 * b * M) := by
  have := e₁.finiteDimensional_complex
  obtain ⟨t, ht, hTi, hs⟩ := hT
  obtain ⟨t₂, ht₂, hBi, hs₂⟩ := hB
  have hC (a : α) : ContDiff ℝ 2 fun z ↦ T a z + B a z z :=
    (T a).contDiff.add ((B a).contDiff.clm_apply contDiff_id)
  -- the bilinear symbol of the second derivative
  have hsym : HasBlochSymbol₂Along l
      (fun a ↦ (FundamentalChart.self (Site (K a))).prodSnd (Fin 4)) c
      (fun a ↦ complexFDeriv₂ (RealForm.pi fun _ : Fin 4 × Site (K a) ↦ e)
        (RealForm.pi fun _ : Y a ↦ e₁) fun z ↦ T a z + B a z z)
      fun p ↦ (t₂ p).flip + t₂ (-p) := by
    refine .of_eventually_eq _ _ _ (hs₂.mono fun a ha q u u' ↦ ?_) (fun ℓ hℓ p ↦ ?_)
      fun u u' ℓ ↦ ?_
    · have hc : complexFDeriv₂ (RealForm.pi fun _ : Fin 4 × Site (K a) ↦ e)
          (RealForm.pi fun _ : Y a ↦ e₁) (fun z ↦ T a z + B a z z) =
            complexField₂ e e₁ (B a) + (complexField₂ e e₁ (B a)).flip :=
        (RealForm.pi fun _ : Fin 4 × Site (K a) ↦ e).ext_incl fun x ↦
          (RealForm.pi fun _ : Fin 4 × Site (K a) ↦ e).ext_incl fun y ↦ by
            rw [complexFDeriv₂_incl_incl, (fderiv_quadratic (T a) (B a)).2, map_add,
              LinearMap.add_apply, LinearMap.add_apply, LinearMap.flip_apply,
              complexField₂_incl_incl, complexField₂_incl_incl]
      have h₁ := ha (-q) u u'
      have hq : t₂ (torusMomentum (-q)) = t₂ (-torusMomentum q) := by
        have := ht₂.periodic _ (torusMomentum_neg_add_mem_cubicLattice q) (-torusMomentum q)
        rwa [neg_add_cancel_comm_assoc] at this
      rw [neg_neg, hq] at h₁
      rw [hc, LinearMap.add_apply, LinearMap.add_apply, map_add, h₁, LinearMap.flip_apply,
        ha q u' u, add_comm]
      rfl
    · rw [ht₂.periodic ℓ hℓ, neg_add, ht₂.periodic _ (neg_mem hℓ)]
    · have h := (ht₂.continuous_coord u' u ℓ).add
        ((ht₂.continuous_coord u u' ℓ).comp continuous_neg)
      exact (h.congr fun p ↦ (map_add ℓ _ _).symm).continuousOn
  have hA := (isBlochVertexFamilyAlong_pointwiseMul (l := l) (c := c) e₁ e₀ e₀' β).comp_fieldMap
    (cz₁ := fun a ↦ (FundamentalChart.self (Site (K a))).prodSnd (Fin 4))
    (ez₁ := fun a ↦ RealForm.pi fun _ : Fin 4 × Site (K a) ↦ e)
    (ζ₁ := fun a ↦ translation ℝ E (Site (K a)) (Fin 4 × Site (K a)))
    (fun _ ↦ RealForm.isComplexification_translation _ _ _) (Φ := fun a z ↦ T a z + B a z z)
    (.of_forall fun a ↦ by simp [map_zero]) (.of_forall fun a g ↦ .of_forall fun z ↦
      (congrArg₂ (· + ·) ((hTi a).isIntertwining g z) (hBi a g z z)).trans (map_add _ _ _).symm)
    (.of_forall fun a ↦ (hC a).contDiffAt) (t := t)
    (hs.mono fun a ha q ↦ (congrArg (fun S : (Fin 4 × Site (K a) → E) →L[ℝ] (Y a → E₁) ↦
      blochFibre ((FundamentalChart.self (Site (K a))).prodSnd (Fin 4)) (c a) (planeWave q)
        ((RealForm.pi fun _ : Fin 4 × Site (K a) ↦ e).extendHom (RealForm.pi fun _ : Y a ↦ e₁)
          S.toLinearMap)) (fderiv_quadratic (T a) (B a)).1).trans (ha q))
    ht.periodic ht.continuous.continuousOn hsym
  have hd := ht.hasOneLoopDegree_pointwiseSymbols (e₀ := e₀) (e₀' := e₀') hb hβ
  have hM : b * M ≤ 2 * b * M := by linarith [mul_nonneg hb ht.nonneg]
  refine ⟨_, hA.isVertexFamilyAlong, hd.zero_order.mono hM,
    fun ν X hX ↦ (hd.first_order ν X hX).mono hM, fun μ X hX ↦ (hd.first_order' μ X hX).mono hM,
    fun μ ν X hX ↦ ?_⟩
  -- the vertex of second order multiplies with a function of the external momentum
  let P : (D → e₁.WithInner) →L[ℂ] _ :=
    PiLp.pointwiseL fun d ↦ e₁.valueL₂ e₀ e₀' (complexDerivMap e₁ e₀ e₀' (β d))
  have hP : ‖P.restrictScalars ℝ‖ ≤ b := (ContinuousLinearMap.norm_restrictScalars P).trans_le
    ((PiLp.norm_pointwiseL_le _).trans ((pi_norm_le_iff_of_nonneg hb).2 hβ))
  have hu (κ : Fin 4) (d : Fin 4 × Unit) : ‖e.toWithInner (planeWaveCell e κ X d)‖ ≤ 1 :=
    (norm_toWithInner_planeWaveCell_le e κ X d).trans hX
  have hW := (((ht₂.bound _ _ (hu ν) (hu μ)).add
    (ht₂.bound _ _ (hu μ) (hu ν)).comp_neg).clm_comp _ hP).mono
      (show b * (M + M) ≤ 2 * b * M by linarith)
  refine ⟨_, _, hW.isOneLoopTorusSymbol.mono_degree (by norm_num), .zero (hd.nonneg.trans hM),
    fun q p ↦ ?_⟩
  rw [add_zero]
  refine (congrArg (e₀.cellL e₀') (zero_add (pointwiseVertex e₁ e₀ e₀' β
    (t₂ p (planeWaveCell e ν X) (planeWaveCell e μ X) +
      t₂ (-p) (planeWaveCell e μ X) (planeWaveCell e ν X))))).trans ?_
  ext f d
  rfl

end Quadratic

/-! ### The rules -/

namespace HasBoundedMixedPart

variable {w w' : ∀ a, (Fin 4 × Site (K a) → E) × (Fin 4 × Site (K a) → E) → Y a → E₁}
  {T T' : ∀ a, (Fin 4 × Site (K a) → E) →L[ℝ] (Y a → E₁)}

theorem nonneg (h : HasBoundedMixedPart l c e e₁ w T M) : 0 ≤ M :=
  h.elim fun _ h ↦ h.1.nonneg

theorem mono (h : HasBoundedMixedPart l c e e₁ w T M) (hM : M ≤ M') :
    HasBoundedMixedPart l c e e₁ w T M' :=
  h.imp fun _ h ↦ ⟨h.1.mono hM, h.2⟩

/-- With a bounded linear part the field has a bounded mixed jet. -/
theorem isBoundedFieldJet (h : HasBoundedMixedPart l c e e₁ w T M)
    (hT : IsBoundedFieldMap l c e e₁ T M) : IsBoundedFieldJet l c e e₁ w M :=
  h.elim fun B h ↦ ⟨T, B, hT, h⟩

theorem add (h : HasBoundedMixedPart l c e e₁ w T M) (h' : HasBoundedMixedPart l c e e₁ w' T' M') :
    HasBoundedMixedPart l c e e₁ (fun a p ↦ w a p + w' a p) (fun a ↦ T a + T' a) (M + M') := by
  obtain ⟨B, hB, hw⟩ := h
  obtain ⟨B', hB', hw'⟩ := h'
  refine ⟨_, hB.add hB', (hw.and hw').mono fun a ha ↦ ?_⟩
  convert ha.1.add ha.2 using 2 with p
  simp only [_root_.add_apply]
  abel

theorem const_smul [FiniteDimensional ℝ E₁] (h : HasBoundedMixedPart l c e e₁ w T M) (r : ℝ) :
    HasBoundedMixedPart l c e e₁ (fun a p ↦ r • w a p) (fun a ↦ r • T a) (|r| * M) := by
  obtain ⟨B, hB, hw⟩ := h
  refine ⟨_, hB.const_smul r, hw.mono fun a ha ↦ ?_⟩
  convert ha.comp_contDiffAt (contDiff_const_smul r).contDiffAt using 2 with p
  exact (smul_add r _ _).symm

variable (l c e e₁) in
theorem zero : HasBoundedMixedPart l c e e₁ (fun _ _ ↦ 0) (fun _ ↦ 0) 0 :=
  ⟨_, .zero l c e e₁, .of_forall fun a ↦ by
    simpa using MixedJetEq.refl (contDiffAt_const (c := (0 : Y a → E₁)))⟩

/-- A linear map of the current alone has no mixed part. -/
theorem of_linear (T : ∀ a, (Fin 4 × Site (K a) → E) →L[ℝ] (Y a → E₁)) :
    HasBoundedMixedPart l c e e₁ (fun a p ↦ T a p.2) T 0 :=
  ⟨_, .zero l c e e₁, .of_forall fun a ↦ by
    have h : ContDiff ℝ 2 fun p : (Fin 4 × Site (K a) → E) × (Fin 4 × Site (K a) → E) ↦ T a p.2 :=
      (T a).contDiff.comp contDiff_snd
    simpa using MixedJetEq.refl h.contDiffAt⟩

theorem sum {ι : Type*} (s : Finset ι)
    {w : ι → ∀ a, (Fin 4 × Site (K a) → E) × (Fin 4 × Site (K a) → E) → Y a → E₁}
    {T : ι → ∀ a, (Fin 4 × Site (K a) → E) →L[ℝ] (Y a → E₁)} {M : ι → ℝ}
    (h : ∀ i ∈ s, HasBoundedMixedPart l c e e₁ (w i) (T i) (M i)) :
    HasBoundedMixedPart l c e e₁ (fun a p ↦ ∑ i ∈ s, w i a p) (fun a ↦ ∑ i ∈ s, T i a)
      (∑ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero l c e e₁
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- The mixed jet depends on the germ of the field at `0` only. -/
theorem congr_of_eventuallyEq (h : HasBoundedMixedPart l c e e₁ w T M)
    (hw : ∀ᶠ a in l, w' a =ᶠ[𝓝 0] w a) : HasBoundedMixedPart l c e e₁ w' T M := by
  obtain ⟨B, hB, hd⟩ := h
  refine ⟨B, hB, (hd.and hw).mono fun a ha ↦ ?_⟩
  exact (MixedJetEq.of_eventuallyEq (ha.1.contDiffAt_left.congr_of_eventuallyEq ha.2) ha.2).trans
    ha.1

/-- **The pull-back along maps of the cells.** -/
theorem funLeft [FiniteDimensional ℝ E₁] {φ : ∀ a, Y' a → Y a} {k : D' → Fin 4 → ℤ} {δ : D' → D}
    (h : HasBoundedMixedPart l c e e₁ w T M) (hφ : ∀ a, IsCellReindex (c a) (c' a) (φ a) k δ) :
    HasBoundedMixedPart l c' e e₁ (fun a p y ↦ w a p (φ a y))
      (fun a ↦ ContinuousLinearMap.funLeft ℝ E₁ (φ a) ∘L T a) M := by
  obtain ⟨B, hB, hw⟩ := h
  exact ⟨_, hB.funLeft hφ, hw.mono fun a ha ↦
    ha.comp_contDiffAt (ContinuousLinearMap.funLeft ℝ E₁ (φ a)).contDiff.contDiffAt⟩

end HasBoundedMixedPart

namespace IsBoundedFieldJet

variable {w w' : ∀ a, (Fin 4 × Site (K a) → E) × (Fin 4 × Site (K a) → E) → Y a → E₁}

/-- **The multiplication by a field with a bounded mixed jet** has a one-loop mixed jet of the
degree `0`, and an insertion costs nothing (Supplement `S-prop:current-terms`(d)). -/
theorem isOneLoopMixedJet_pointwiseMul [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₁]
    {E₀ V₀ E₀' V₀' : Type*}
    [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀] [AddCommGroup V₀]
    [Module ℂ V₀] [NormedAddCommGroup E₀'] [InnerProductSpace ℝ E₀'] [FiniteDimensional ℝ E₀']
    [AddCommGroup V₀'] [Module ℂ V₀'] {e₀ : RealForm E₀ V₀} {e₀' : RealForm E₀' V₀'}
    {β : D → E₁ →L[ℝ] E₀ →L[ℝ] E₀'} {b : ℝ} (h : IsBoundedFieldJet l c e e₁ w M) (hb : 0 ≤ b)
    (hβ : ∀ d, ‖e₁.valueL₂ e₀ e₀' (complexDerivMap e₁ e₀ e₀' (β d))‖ ≤ b) :
    IsOneLoopMixedJet l c c e₀ e₀' (fun a ↦ translationL2 ℝ E₀ (Site (K a)) (Y a))
      (fun a ↦ translationL2 ℝ E₀' (Site (K a)) (Y a))
      (fun a _ p ↦ pointwiseMul (c a) β (w a p)) 0 0 (2 * b * M) := fun μ ν ↦ by
  obtain ⟨T, B, hT, hB, hw⟩ := h
  refine ⟨_, (hT.comp_componentField 0 μ).isOneLoopVertexFamily_pointwiseMul_quadratic
    (hB.comp_componentField 1 ν 0 μ) hb hβ, hw.mono fun a ha q ↦ ?_⟩
  have hJ := (ha.comp_prodMap (componentField E (Site (K a)) 1 ν)
    (componentField E (Site (K a)) 0 μ)).comp_contDiffAt
      (pointwiseMul (c a) β).contDiff.contDiffAt
  refine hJ.trans (.of_eventuallyEq hJ.contDiffAt_right (.of_eq (funext fun p ↦ ?_)))
  have h₁ : componentField E (Site (K a)) 1 ν (componentField E _ 1 1 p.1 +
      componentField E _ 0 0 p.2) = componentField E _ 1 ν p.1 := by
    rw [map_add, componentField_comp_self, componentField_comp_of_ne one_ne_zero, add_zero]
  have h₀ : componentField E (Site (K a)) 0 μ (componentField E _ 1 1 p.1 +
      componentField E _ 0 0 p.2) = componentField E _ 0 μ p.2 := by
    rw [map_add, componentField_comp_self, componentField_comp_of_ne zero_ne_one, zero_add]
  change pointwiseMul (c a) β (T a (componentField E _ 0 μ p.2) +
    B a (componentField E _ 1 ν p.1) (componentField E _ 0 μ p.2)) = pointwiseMul (c a) β
      (T a (componentField E _ 0 μ (componentField E _ 1 1 p.1 + componentField E _ 0 0 p.2)) +
        B a (componentField E _ 1 ν (componentField E _ 1 1 p.1 + componentField E _ 0 0 p.2))
          (componentField E _ 0 μ (componentField E _ 1 1 p.1 + componentField E _ 0 0 p.2)))
  rw [h₁, h₀]

theorem mono (h : IsBoundedFieldJet l c e e₁ w M) (hM : M ≤ M') :
    IsBoundedFieldJet l c e e₁ w M' := by
  obtain ⟨T, B, hT, hB, hw⟩ := h
  exact ⟨T, B, hT.mono hM, hB.mono hM, hw⟩

theorem add (h : IsBoundedFieldJet l c e e₁ w M) (h' : IsBoundedFieldJet l c e e₁ w' M') :
    IsBoundedFieldJet l c e e₁ (fun a p ↦ w a p + w' a p) (M + M') := by
  obtain ⟨T, B, hT, hB, hw⟩ := h
  obtain ⟨T', B', hT', hB', hw'⟩ := h'
  exact (HasBoundedMixedPart.add ⟨B, hB, hw⟩ ⟨B', hB', hw'⟩).isBoundedFieldJet (hT.add hT')

theorem const_smul [FiniteDimensional ℝ E₁] (h : IsBoundedFieldJet l c e e₁ w M) (r : ℝ) :
    IsBoundedFieldJet l c e e₁ (fun a p ↦ r • w a p) (|r| * M) := by
  obtain ⟨T, B, hT, hB, hw⟩ := h
  exact (HasBoundedMixedPart.const_smul ⟨B, hB, hw⟩ r).isBoundedFieldJet (hT.const_smul r)

/-- **The pull-back along maps of the cells.** -/
theorem funLeft [FiniteDimensional ℝ E₁] {φ : ∀ a, Y' a → Y a} {k : D' → Fin 4 → ℤ} {δ : D' → D}
    {r : ℝ} (h : IsBoundedFieldJet l c e e₁ w M)
    (hφ : ∀ a, IsCellReindex (c a) (c' a) (φ a) k δ) (hr : 0 ≤ r)
    (hk : ∀ d' i, |(k d' i : ℝ)| ≤ r) :
    IsBoundedFieldJet l c' e e₁ (fun a p y ↦ w a p (φ a y)) ((1 + 2 * r) * M) := by
  obtain ⟨T, B, hT, hB, hw⟩ := h
  exact ((HasBoundedMixedPart.funLeft ⟨B, hB, hw⟩ hφ).mono
    (le_mul_of_one_le_left hB.nonneg (by linarith))).isBoundedFieldJet (hT.funLeft hφ hr hk)

/-- The mixed jet depends on the germ of the field at `0` only. -/
theorem congr_of_eventuallyEq (h : IsBoundedFieldJet l c e e₁ w M)
    (hw : ∀ᶠ a in l, w' a =ᶠ[𝓝 0] w a) : IsBoundedFieldJet l c e e₁ w' M := by
  obtain ⟨T, B, hT, hB, hd⟩ := h
  exact (HasBoundedMixedPart.congr_of_eventuallyEq ⟨B, hB, hd⟩ hw).isBoundedFieldJet hT

end IsBoundedFieldJet

end CoreLean.WilsonLoop
