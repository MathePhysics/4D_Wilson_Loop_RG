module

public import CoreLean.WilsonLoop.Core.OneLoopVertexFamily

/-!
# Vertex families read in one component of the field

The map `J = componentField i ν` puts the component `i` of a field of bonds into the component `ν`
and drops the others.  A vertex family `A` gives the vertex family `A ∘ J`, whose vertices are those
of `A` at `ν` for the plane waves of the component `i`, and `0` for the others.  So the components
of one field can play the part of several independent fields, each with one chosen component; this
is how the mixed derivatives of a family of two fields are read as vertices of a family of one field
(Supplement `S-prop:current-terms`(d): the configuration and the current are two independent
arguments).

## Main definitions

* `componentField i ν`: the map `J` of the fields.

## Main statements

* `IsOneLoopVertexFamily.comp_componentField`: the bounds are kept.

## References

* Supplement `S-prop:current-terms`(d), `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter Representation AddAction
open scoped Topology LinearMap.ModuleTopology

noncomputable section

namespace CoreLean.WilsonLoop

attribute [local instance] AddAction.prodSnd

section Fields

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Type*)

/-- **The component `i` of a field, as the component `ν`**: `(J B)(ν, x) = B(i, x)`, and the other
components of `J B` are `0`. -/
def componentField (i ν : Fin 4) : (Fin 4 × S → E) →L[ℝ] (Fin 4 × S → E) :=
  ContinuousLinearMap.pi fun b ↦ if b.1 = ν then ContinuousLinearMap.proj (i, b.2) else 0

variable {E S}

theorem componentField_apply (i ν : Fin 4) (B : Fin 4 × S → E) (b : Fin 4 × S) :
    componentField E S i ν B b = if b.1 = ν then B (i, b.2) else 0 := by
  rw [componentField, ContinuousLinearMap.pi_apply]
  split_ifs <;> rfl

theorem componentField_comp_self (i ν : Fin 4) (B : Fin 4 × S → E) :
    componentField E S i ν (componentField E S i i B) = componentField E S i ν B :=
  funext fun b ↦ by simp [componentField_apply]

theorem componentField_comp_of_ne {i k : Fin 4} (h : i ≠ k) (ν : Fin 4) (B : Fin 4 × S → E) :
    componentField E S i ν (componentField E S k k B) = 0 :=
  funext fun b ↦ by simp [componentField_apply, h]

variable [DecidableEq S]

theorem componentField_single (i ν : Fin 4) (b : Fin 4 × S) (X : E) :
    componentField E S i ν (Pi.single b X) = if b.1 = i then Pi.single (ν, b.2) X else 0 := by
  obtain ⟨k, x⟩ := b
  refine funext fun ⟨κ, y⟩ ↦ ?_
  rw [componentField_apply]
  by_cases hk : k = i <;> by_cases hκ : κ = ν <;> by_cases hx : y = x <;>
    simp [hk, hκ, hx, eq_comm (a := i)]

/-- The values of a bilinear map over the bonds of the component `i`. -/
private theorem sum_componentField [Fintype S] {M : Type*} [AddCommMonoid M] (i ν : Fin 4)
    (f : (Fin 4 × S → E) → Fin 4 × S → M) (hf : ∀ b, f 0 b = 0) (X : E) :
    ∑ b, f (componentField E S i ν (Pi.single b X)) b = ∑ x, f (Pi.single (ν, x) X) (i, x) := by
  simp only [componentField_single, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk, hf]) (by simp)]
  simp

end Fields

section Vertices

variable {S E V W V₁ W₁ : Type*} [Fintype S] [DecidableEq S] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup W₁] [Module ℂ W₁]
  (e : RealForm V V₁) (e' : RealForm W W₁) {A : (Fin 4 × S → E) → V →L[ℝ] W}

/-- The scalar field of the component `ν`, from the component `i`. -/
private def scalarComponent (i ν : Fin 4) (w : Fin 4 × S → ℂ) (b : Fin 4 × S) : ℂ :=
  if b.1 = ν then w (i, b.2) else 0

omit [DecidableEq S] in
private theorem sum_scalarComponent {M : Type*} [AddCommGroup M] [Module ℂ M] (i ν : Fin 4)
    (w : Fin 4 × S → ℂ) (f : Fin 4 × S → M) :
    ∑ b, scalarComponent i ν w b • f b = ∑ x, w (i, x) • f (ν, x) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single ν
    (fun k _ hk ↦ by simp [scalarComponent, hk]) (by simp)]
  simp [scalarComponent]

/-- The vertices of first order of `A ∘ J`. -/
theorem complexVertex_comp_componentField (hA : DifferentiableAt ℝ A 0) (i ν : Fin 4) (X : E)
    (w : Fin 4 × S → ℂ) :
    complexVertex e e' (fun B ↦ A (componentField E S i ν B)) X w =
      complexVertex e e' A X (fun b ↦ if b.1 = ν then w (i, b.2) else 0) := by
  have h : fderiv ℝ (fun B ↦ A (componentField E S i ν B)) 0 =
      fderiv ℝ A 0 ∘L componentField E S i ν :=
    (HasFDerivAt.comp (0 : Fin 4 × S → E) (by simpa using hA.hasFDerivAt)
      (componentField E S i ν).hasFDerivAt).fderiv
  rw [complexVertex_apply, complexVertex_apply, h]
  exact (sum_componentField i ν (fun x b ↦ w b • e.extendHom e' (fderiv ℝ A 0 x : V →ₗ[ℝ] W))
    (fun b ↦ by simp) X).trans (sum_scalarComponent i ν w fun b ↦
      e.extendHom e' (fderiv ℝ A 0 (Pi.single b X) : V →ₗ[ℝ] W)).symm

/-- The vertices of second order of `A ∘ J`. -/
theorem complexVertex₂_comp_componentField (hA : ContDiffAt ℝ 2 A 0) (i ν : Fin 4) (X : E)
    (w w' : Fin 4 × S → ℂ) :
    complexVertex₂ e e' (fun B ↦ A (componentField E S i ν B)) X w w' =
      complexVertex₂ e e' A X (fun b ↦ if b.1 = ν then w (i, b.2) else 0)
        fun b ↦ if b.1 = ν then w' (i, b.2) else 0 := by
  have h (x y) := (componentField E S i ν).fderiv_fderiv_comp_right_apply (g := A) (x := 0)
    (by simpa using hA) x y
  simp only [map_zero] at h
  simp only [complexVertex₂_apply, h, mul_smul, ← Finset.smul_sum]
  refine (Finset.sum_congr rfl fun b _ ↦ congrArg (w b • ·) ((sum_componentField i ν
    (fun y b' ↦ w' b' • e.extendHom e' (fderiv ℝ (fderiv ℝ A) 0
      (componentField E S i ν (Pi.single b X)) y : V →ₗ[ℝ] W)) (fun b ↦ by simp) X).trans
        (sum_scalarComponent i ν w' fun b' ↦ e.extendHom e' (fderiv ℝ (fderiv ℝ A) 0
          (componentField E S i ν (Pi.single b X)) (Pi.single b' X) : V →ₗ[ℝ] W)).symm)).trans ?_
  exact (sum_componentField i ν (fun x b ↦ w b • ∑ b', scalarComponent i ν w' b' •
    e.extendHom e' (fderiv ℝ (fderiv ℝ A) 0 x (Pi.single b' X) : V →ₗ[ℝ] W))
      (fun b ↦ by simp) X).trans (sum_scalarComponent i ν w fun b ↦
        ∑ b', scalarComponent i ν w' b' • e.extendHom e'
          (fderiv ℝ (fderiv ℝ A) 0 (Pi.single b X) (Pi.single b' X) : V →ₗ[ℝ] W)).symm

end Vertices

section Families

variable {D D' E E₀ E₀' V₀ V₀' : Type*} [Fintype D] [Fintype D']
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [NormedAddCommGroup E₀'] [InnerProductSpace ℝ E₀']
  [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₀'] [Module ℂ V₀']
  {α : Type*} {K : α → ℕ} [∀ a, NeZero (K a)]
  {Y Y' : α → Type*} [∀ a, Fintype (Y a)] [∀ a, Fintype (Y' a)]
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  {l : Filter α} {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)}
  {e₀ : RealForm E₀ V₀} {e₀' : RealForm E₀' V₀'}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y a ↦ E₀)}
  {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y' a ↦ E₀')}
  {A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
    PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y' a ↦ E₀'} {w κ M : ℝ}

/-- The plane waves of the component `μ`, moved from the component `i` to `ν`. -/
private theorem planeWaveField_component {k : ℕ} [NeZero k] (q : Site k) (i ν μ : Fin 4) :
    (fun b : Fin 4 × Site k ↦ if b.1 = ν then planeWaveField q (Pi.single μ 1) (i, b.2) else 0) =
      if μ = i then planeWaveField q (Pi.single ν 1) else 0 := by
  refine funext fun ⟨b, x⟩ ↦ ?_
  by_cases hb : b = ν <;> by_cases hμ : μ = i <;>
    simp [planeWaveField, hb, hμ, eq_comm (a := i)]

private theorem star_planeWaveField_component {k : ℕ} [NeZero k] (q : Site k) (i ν μ : Fin 4) :
    (fun b : Fin 4 × Site k ↦
      if b.1 = ν then star (planeWaveField q (Pi.single μ 1)) (i, b.2) else 0) =
      if μ = i then star (planeWaveField q (Pi.single ν 1)) else 0 := by
  have h := congrArg star (planeWaveField_component q i ν μ)
  refine Eq.trans (funext fun b ↦ ?_) (h.trans ?_)
  · rw [Pi.star_apply, Pi.star_apply, apply_ite star, star_zero]
  · rw [apply_ite star, star_zero]

/-- **The bounds of a family read in one component of the field** (Supplement
`S-prop:current-terms`(d)). -/
theorem IsOneLoopVertexFamily.comp_componentField
    (hA : IsOneLoopVertexFamily l c c' e₀ e₀' ρ σ A w κ M) (i ν : Fin 4) :
    IsOneLoopVertexFamily l c c' e₀ e₀' ρ σ
      (fun a q B ↦ A a q (componentField E (Site (K a)) i ν B)) w κ M := by
  obtain ⟨s, hs, hb⟩ := hA
  refine ⟨⟨s.f₀, fun q p μ X ↦ if μ = i then s.s₁ q p ν X else 0,
    fun q p μ X ↦ if μ = i then s.s₁' q p ν X else 0,
    fun q p μ μ' X ↦ if μ = i ∧ μ' = i then s.s₂ q p ν ν X else 0⟩, ?_, ?_⟩
  · have hz (a) (q : Site (K a)) : A a q (componentField E (Site (K a)) i ν 0) = A a q 0 := by
      rw [map_zero]
    have hd := hs.contDiffAt
    refine
      { isComplexification_left := hs.isComplexification_left
        isComplexification_right := hs.isComplexification_right
        isCovariantNear := ?_
        contDiffAt := hd.mono fun a ha q ↦ ContDiffAt.comp (0 : Fin 4 × Site (K a) → E)
          (by simpa using ha q) (componentField E (Site (K a)) i ν).contDiff.contDiffAt
        symbol_zero := hs.symbol_zero.congr (fun a _ q ↦ by rw [hz]) fun _ _ ↦ rfl
        hasVertexSymbols :=
          { vertex := fun μ X ↦ ?_
            vertex' := fun μ X ↦ ?_
            vertex₂ := fun μ μ' X ↦ ?_ } }
    · filter_upwards [hs.isCovariantNear] with a ha q g
      have ht : Tendsto (componentField E (Site (K a)) i ν) (𝓝 0) (𝓝 0) := by
        simpa using (componentField E (Site (K a)) i ν).continuous.tendsto 0
      filter_upwards [ht.eventually (ha q g)] with B hB
      rw [← hB]
      refine congrArg (fun z ↦ (A a q z).toLinearMap) (funext fun b ↦ ?_)
      rw [componentField_apply]
      exact (componentField_apply i ν B (Multiplicative.toAdd g +ᵥ b)).symm
    · by_cases h : μ = i
      · refine (hs.hasVertexSymbols.vertex ν X).congr' (hd.mono fun a ha q' q ↦ ?_)
          fun _ _ ↦ (ite_eq_left h).symm
        rw [complexVertex_comp_componentField _ _ ((ha q).differentiableAt two_ne_zero),
          planeWaveField_component, ite_eq_left h]
      · refine (IsTorusSymbolAlong.const _ 0).congr' (hd.mono fun a ha q' q ↦ ?_)
          fun _ _ ↦ (ite_eq_right h).symm
        rw [complexVertex_comp_componentField _ _ ((ha q).differentiableAt two_ne_zero),
          planeWaveField_component, ite_eq_right h, complexVertex, map_zero, blochFibre_zero]
    · by_cases h : μ = i
      · refine (hs.hasVertexSymbols.vertex' ν X).congr' (hd.mono fun a ha q' q ↦ ?_)
          fun _ _ ↦ (ite_eq_left h).symm
        rw [complexVertex_comp_componentField _ _ ((ha q).differentiableAt two_ne_zero),
          star_planeWaveField_component, ite_eq_left h]
      · refine (IsTorusSymbolAlong.const _ 0).congr' (hd.mono fun a ha q' q ↦ ?_)
          fun _ _ ↦ (ite_eq_right h).symm
        rw [complexVertex_comp_componentField _ _ ((ha q).differentiableAt two_ne_zero),
          star_planeWaveField_component, ite_eq_right h, complexVertex, map_zero, blochFibre_zero]
    · by_cases h : μ = i ∧ μ' = i
      · refine (hs.hasVertexSymbols.vertex₂ ν ν X).congr' (hd.mono fun a ha q' q ↦ ?_)
          fun _ _ ↦ (ite_eq_left h).symm
        rw [complexVertex₂_comp_componentField _ _ (ha q), star_planeWaveField_component,
          planeWaveField_component, ite_eq_left h.1, ite_eq_left h.2]
      · refine (IsTorusSymbolAlong.const _ 0).congr' (hd.mono fun a ha q' q ↦ ?_)
          fun _ _ ↦ (ite_eq_right h).symm
        rw [complexVertex₂_comp_componentField _ _ (ha q), star_planeWaveField_component,
          planeWaveField_component]
        rcases not_and_or.1 h with h | h <;> simp [h, complexVertex₂_apply]
  · refine ⟨hb.zero_order, fun μ X hX ↦ ?_, fun μ X hX ↦ ?_, fun μ μ' X hX ↦ ?_⟩
    · by_cases h : μ = i
      · simpa only [h, ite_true] using hb.first_order ν X hX
      · simpa only [h, ite_false, map_zero] using IsOneLoopTorusSymbol.zero hb.nonneg
    · by_cases h : μ = i
      · simpa only [h, ite_true] using hb.first_order' ν X hX
      · simpa only [h, ite_false, map_zero] using IsOneLoopTorusSymbol.zero hb.nonneg
    · by_cases h : μ = i ∧ μ' = i
      · simpa only [h, and_self, ite_true] using hb.second_order ν ν X hX
      · exact ⟨0, 0, .zero hb.nonneg, .zero hb.nonneg, fun q p ↦ by simp [h]⟩

end Families

end CoreLean.WilsonLoop
