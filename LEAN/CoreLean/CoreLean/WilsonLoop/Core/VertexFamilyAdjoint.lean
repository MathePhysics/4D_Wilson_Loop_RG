module

public import CoreLean.WilsonLoop.Core.CovariantFamily
public import CoreLean.WilsonLoop.Core.FibreSymbolAdjoint
public import CoreLean.WilsonLoop.Core.VertexFamily
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.Adjoint
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormTopology
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.LinHom

/-!
# The adjoint rule of the vertex families

Implicit in Supplement `S-sec:symbols` ("Symbols"), which uses the symbols of transposes such as
`Dᵀ` and `Q^*` without stating the rule, and in `S-eq:vertex-symbols`: if a family `b ↦ A(b)` of
maps of the real `ℓ²` fields of the tori is a vertex family (`IsVertexFamilyAlong`), so is the
family of its transposes `b ↦ A(b)ᵀ`, and its symbols are the adjoints of those of `A`, read at
shifted momenta.

The vertex of `Aᵀ` at a complex field `w` is the adjoint of the vertex of `A` at `w̄`
(`complexVertex_adjoint`), the case of the plane waves of the rule for the derivatives at all
complex fields (`complexDerivMap_adjoint`): the derivatives of `Aᵀ` are the transposes of those of
`A`, and the complex extension of a transpose is the adjoint of the extension, conjugate linear in
the coefficient.  The same rule at the Bloch waves is `HasBlochVertexSymbolsAlong.adjoint`
(`Core/BlochVertexAdjoint.lean`).  At the plane wave `e^{ip·x}` the vertex of `A` at its
conjugate shifts the quasi-momenta by `-p`; the adjoint of a map which shifts them by `-p` shifts
them by `p`, and its fibre at `p'` is the adjoint of the fibre of the map at `p' + p`
(`Representation.IsTwistedIntertwiningMap.isAdjointPair_blochFibre`,
`blochFibre_adjoint_of_isTwistedIntertwiningMap`).  So, with `T^*` the adjoint for the extended
inner products of the cells (`RealForm.adjoint`),

* `s₁(Aᵀ)(p', p) = s₁'(A)(p' + p, p)^*`, singular at `p' ≡ 0, -p`;
* `s₁'(Aᵀ)(p', p) = s₁(A)(p' - p, p)^*`, singular at `p' ≡ 0, p`;
* `s₂(Aᵀ)(p', p)_{μν} = s₂(A)(p', p)_{νμ}^*`, the second derivative being symmetric
  (`complexVertex₂_comm`);

and the symbol at `0` of `Aᵀ` is `f₀(p')^*` (`VertexSymbols.adjoint`).

The general facts used here are in their own files: the adjoint as a real continuous linear
equivalence (`ContinuousLinearMap.realAdjoint`), the fibres of adjoint twisted maps
(`Representation.IsTwistedIntertwiningMap.isAdjointPair_blochFibre`), symbols at a shifted
internal momentum (`IsTorusSymbolAlong.shift`) and the transposes of covariant families
(`Representation.IsCovariantNear.adjoint`).

## Main definitions

* `VertexSymbols.adjoint`: the symbols of the transposes.

## Main statements

* `complexVertex_adjoint`, `complexVertex₂_adjoint`, `complexVertex₂_comm`.
* `blochFibre_adjoint_of_isTwistedIntertwiningMap`: on the `ℓ²` fields of a torus,
  `(T^*)^(p') = T̂(p' - kp)^*` for `T` shifting the quasi-momenta by `kp`.
* `IsTorusSymbolOn.blochFibre_extendHom_adjoint_zero`: the symbol of a transpose at `0`;
  `IsCovariantFamilyOn.adjoint`: the transposes of a covariant family.
* `HasVertexSymbolsAlong.adjoint`, `IsVertexFamilyAlong.adjoint`: **the adjoint rule**.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`,
  `S-prop:top-level` (d).
-/

@[expose] public section

open Filter Function Representation AddAction
open scoped ComplexConjugate InnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

attribute [local instance] AddAction.prodSnd

/-! ### The fibres of adjoints on the `ℓ²` fields of a torus -/

section Fibre

variable {d K : ℕ} [NeZero K] {D D' E₀ E₀' V₀ W₀ Y Y' : Type*} [Fintype D] [Fintype D']
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [NormedAddCommGroup E₀'] [InnerProductSpace ℝ E₀'] [FiniteDimensional ℝ E₀']
  [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup W₀] [Module ℂ W₀] [Fintype Y] [Fintype Y']
  [AddAction (Fin d → ZMod K) Y] [AddAction (Fin d → ZMod K) Y'] (e₀ : RealForm E₀ V₀)
  (e₀' : RealForm E₀' W₀)
  {c : FundamentalChart (Fin d → ZMod K) D Y} {c' : FundamentalChart (Fin d → ZMod K) D' Y'}

/-- **The fibre of the adjoint of a map which shifts the quasi-momenta** (Supplement
`S-sec:symbols`, "Symbols"): if `T` shifts the quasi-momenta of the `ℓ²` fields of the torus by
`kψ_q`, so that its adjoint `T^*` (`RealForm.adjoint` of the extended inner products) shifts them
by `-kψ_q` (`Representation.IsTwistedIntertwiningMap.realFormAdjoint_translation`), then the fibre
of `T^*` at the plane wave of `q'` is the adjoint of the fibre of `T` at the plane wave of
`q' - kq` (`Representation.IsTwistedIntertwiningMap.isAdjointPair_blochFibre`,
`RealForm.eq_adjoint_of_isAdjointPair`). -/
theorem blochFibre_adjoint_of_isTwistedIntertwiningMap {T : (Y → V₀) →ₗ[ℂ] (Y' → W₀)} (k : ℤ)
    (q q' : Fin d → ZMod K)
    (hT : (translation ℂ V₀ (Fin d → ZMod K) Y).IsTwistedIntertwiningMap
      (translation ℂ W₀ (Fin d → ZMod K) Y')
      (planeWave (k • q)) T) :
    blochFibre c' c (planeWave q')
        ((RealForm.piLp (fun _ : Y ↦ e₀) 2).adjoint (RealForm.piLp (fun _ : Y' ↦ e₀') 2) T) =
      (RealForm.piLp (fun _ : D ↦ e₀) 2).adjoint (RealForm.piLp (fun _ : D' ↦ e₀') 2)
        (blochFibre c c' (planeWave (q' - k • q)) T) := by
  have : NeZero (Fintype.card (Fin d → ZMod K) : ℂ) := ⟨Nat.cast_ne_zero.2 Fintype.card_ne_zero⟩
  refine RealForm.eq_adjoint_of_isAdjointPair _ _ ?_
  rw [RealForm.sesqExtend_piLp_inner, RealForm.sesqExtend_piLp_inner]
  have hT' := hT.realFormAdjoint_translation e₀ e₀'
  rw [← planeWave_neg, ← neg_zsmul] at hT'
  refine hT.isAdjointPair_blochFibre c c' hT' ?_ (fun x ↦ ?_) fun x ↦ ?_
  · rw [← RealForm.sesqExtend_piLp_inner, ← RealForm.sesqExtend_piLp_inner]
    exact RealForm.isAdjointPair_adjoint _ _ T
  · rw [← planeWave_add, add_sub_cancel]
    exact AddChar.mul_conj_apply _ x
  · rw [← planeWave_add, neg_zsmul, neg_add_eq_sub]
    exact AddChar.mul_conj_apply _ x

end Fibre

/-! ### The vertices of the transposes -/

section Vertex

variable {β E V W V₁ W₁ : Type*} [Fintype β] [DecidableEq β] [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup W₁] [Module ℂ W₁]
  (e : RealForm V V₁) (e' : RealForm W W₁)

omit [Fintype β] [DecidableEq β] in
/-- The conjugate of the complex field `w ⊗ X` is `w̄ ⊗ X`. -/
theorem conjₛₗ_pi_smul_incl {E' : Type*} [AddCommGroup E'] [Module ℂ E'] (eE : RealForm E E')
    (X : E) (w : β → ℂ) :
    (RealForm.pi fun _ : β ↦ eE).conjₛₗ (fun b ↦ w b • eE.incl X) =
      fun b ↦ star w b • eE.incl X :=
  funext fun b ↦ by
    rw [RealForm.pi_conjₛₗ_apply, LinearMap.map_smulₛₗ, RealForm.conjₛₗ_incl, Pi.star_apply,
      RCLike.star_def]

/-- **The vertex of the transposes is the adjoint of the vertex at the conjugate field**:
`(Aᵀ)~₁[w] = (Ã₁[w̄])^*`. -/
theorem complexVertex_adjoint (A : (β → E) → V →L[ℝ] W) (X : E) (w : β → ℂ) :
    complexVertex e' e (fun b ↦ ContinuousLinearMap.adjoint (A b)) X w =
      e.adjoint e' (complexVertex e e' A X (star w)) := by
  rw [complexVertex_eq_complexDerivMap e' e (Complexification.realForm E),
    complexVertex_eq_complexDerivMap e e' (Complexification.realForm E), complexDerivMap_adjoint,
    RealForm.conjAdjoint_apply, conjₛₗ_pi_smul_incl]

/-- **The vertex of second order of the transposes is the adjoint of the vertex at the conjugate
fields**: `(Aᵀ)~₂[w, w'] = (Ã₂[w̄, w̄'])^*`. -/
theorem complexVertex₂_adjoint (A : (β → E) → V →L[ℝ] W) (X : E) (w w' : β → ℂ) :
    complexVertex₂ e' e (fun b ↦ ContinuousLinearMap.adjoint (A b)) X w w' =
      e.adjoint e' (complexVertex₂ e e' A X (star w) (star w')) := by
  rw [complexVertex₂_eq_complexDeriv₂Map e' e (Complexification.realForm E),
    complexVertex₂_eq_complexDeriv₂Map e e' (Complexification.realForm E),
    complexDeriv₂Map_adjoint, RealForm.conjAdjoint₂_apply, conjₛₗ_pi_smul_incl,
    conjₛₗ_pi_smul_incl]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- **The vertex of second order of a `C²` family is symmetric** in its two fields, the second
derivative being symmetric (`ContDiffAt.isSymmSndFDerivAt`). -/
theorem complexVertex₂_comm {A : (β → E) → V →L[ℝ] W} (hA : ContDiffAt ℝ 2 A 0)
    (X : E) (w w' : β → ℂ) :
    complexVertex₂ e e' A X w w' = complexVertex₂ e e' A X w' w := by
  simp only [complexVertex₂_eq_complexDeriv₂Map e e' (Complexification.realForm E)]
  exact complexDeriv₂Map_comm _ e e' hA _ _

end Vertex

/-! ### The symbols of the transposes -/

namespace VertexSymbols

variable {E D D' E₀ E₀' V₀ W₀ : Type*} [Fintype D] [Fintype D']
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [NormedAddCommGroup E₀'] [InnerProductSpace ℝ E₀'] [FiniteDimensional ℝ E₀']
  [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup W₀] [Module ℂ W₀]

/-- **The symbols of the transposes** (`HasVertexSymbolsAlong.adjoint`): from the symbols `σ` of
a family `A`, with `T^*` the adjoint for the extended inner products of the cells
(`RealForm.adjoint`):
* `f₀(p')^*` at `0`;
* `s₁'(p' + p, p)^*` at the plane waves;
* `s₁(p' - p, p)^*` at the conjugate plane waves;
* `s₂(p', p)_{νμ}^*` for the vertices of second order. -/
@[simps]
def adjoint (e₀ : RealForm E₀ V₀) (e₀' : RealForm E₀' W₀) (σ : VertexSymbols E D V₀ D' W₀) :
    VertexSymbols E D' W₀ D V₀ where
  f₀ p' := (RealForm.piLp (fun _ : D ↦ e₀) 2).adjoint (RealForm.piLp (fun _ : D' ↦ e₀') 2)
    (σ.f₀ p')
  s₁ p' p ν X := (RealForm.piLp (fun _ : D ↦ e₀) 2).adjoint (RealForm.piLp (fun _ : D' ↦ e₀') 2)
    (σ.s₁' (p' + p) p ν X)
  s₁' p' p μ X := (RealForm.piLp (fun _ : D ↦ e₀) 2).adjoint (RealForm.piLp (fun _ : D' ↦ e₀') 2)
    (σ.s₁ (p' - p) p μ X)
  s₂ p' p μ ν X := (RealForm.piLp (fun _ : D ↦ e₀) 2).adjoint
    (RealForm.piLp (fun _ : D' ↦ e₀') 2) (σ.s₂ p' p ν μ X)

end VertexSymbols

/-! ### The symbol of a transpose at `0` -/

section Zero

variable {D D' E₀ E₀' V₀ W₀ : Type*} [Fintype D] [Fintype D']
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [NormedAddCommGroup E₀'] [InnerProductSpace ℝ E₀'] [FiniteDimensional ℝ E₀']
  [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup W₀] [Module ℂ W₀]
  [TopologicalSpace ((D → V₀) →ₗ[ℂ] (D' → W₀))] [IsModuleTopology ℂ ((D → V₀) →ₗ[ℂ] (D' → W₀))]
  [TopologicalSpace ((D' → W₀) →ₗ[ℂ] (D → V₀))] [IsModuleTopology ℂ ((D' → W₀) →ₗ[ℂ] (D → V₀))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)] {Y Y' Z : α → Type*}
  [∀ a, Fintype (Y a)] [∀ a, Fintype (Y' a)] [∀ a, AddAction (Site (K a)) (Y a)]
  [∀ a, AddAction (Site (K a)) (Y' a)] [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)]
  {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)}
  {e₀ : RealForm E₀ V₀} {e₀' : RealForm E₀' W₀}
  {ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Z a)}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y a ↦ E₀)}
  {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y' a ↦ E₀')}

/-- **The symbol of a transpose at `0`**, on any reading `(R, L)`: if a family `A_a(q)` of maps
of the `ℓ²` fields of the tori, between representations of the translations complexified on the
fields with values in `V₀`, `W₀`, is covariant near `0` and the extensions of its values at `0`
have the fibre symbol `f₀(p')` there, then those of the transposes `A_a(q)(0)ᵀ` have the fibre
symbol `f₀(p')^*` (`RealForm.adjoint`): the transposes are covariant too, so both keep the
quasi-momenta, and the fibre of the adjoint is the adjoint of the fibre
(`blochFibre_adjoint_of_isTwistedIntertwiningMap` with no shift).  The families may be families of
maps of any field `z` with a representation `ζ` of the translations. -/
theorem IsTorusSymbolOn.blochFibre_extendHom_adjoint_zero
    {R : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
    {L : ∀ a, Site (K a) → Site (K a) → Prop}
    (hρ : ∀ a, (RealForm.piLp (fun _ : Y a ↦ e₀) 2).IsComplexification (ρ a)
      (translation ℂ V₀ (Site (K a)) (Y a)))
    (hσ : ∀ a, (RealForm.piLp (fun _ : Y' a ↦ e₀') 2).IsComplexification (σ a)
      (translation ℂ W₀ (Site (K a)) (Y' a)))
    {A : ∀ a, Site (K a) → Z a → (PiLp 2 fun _ : Y a ↦ E₀) →L[ℝ] (PiLp 2 fun _ : Y' a ↦ E₀')}
    (hA : ∀ᶠ a in l, ∀ q, (ζ a).IsCovariantNear (ρ a) (σ a) (A a q) 0)
    {f₀ : EuclideanSpace ℝ (Fin 4) → (D → V₀) →ₗ[ℂ] (D' → W₀)}
    (h : IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      ((RealForm.piLp (fun _ : Y a ↦ e₀) 2).extendHom (RealForm.piLp (fun _ : Y' a ↦ e₀') 2)
        (A a q 0 : (PiLp 2 fun _ : Y a ↦ E₀) →ₗ[ℝ] (PiLp 2 fun _ : Y' a ↦ E₀'))))
      fun p' _ ↦ f₀ p') :
    IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c' a) (c a) (planeWave q')
      ((RealForm.piLp (fun _ : Y' a ↦ e₀') 2).extendHom (RealForm.piLp (fun _ : Y a ↦ e₀) 2)
        (ContinuousLinearMap.adjoint (A a q 0) :
          (PiLp 2 fun _ : Y' a ↦ E₀') →ₗ[ℝ] (PiLp 2 fun _ : Y a ↦ E₀))))
      fun p' _ ↦ (RealForm.piLp (fun _ : D ↦ e₀) 2).adjoint
        (RealForm.piLp (fun _ : D' ↦ e₀') 2) (f₀ p') := by
  refine (h.map (RealForm.continuous_adjoint (RealForm.piLp (fun _ : D ↦ e₀) 2)
    (RealForm.piLp (fun _ : D' ↦ e₀') 2))).congr' (hA.mono fun a ha q' q _ ↦ ?_) fun _ _ ↦ rfl
  rw [RealForm.extendHom_adjoint_continuousLinearMap,
    blochFibre_adjoint_of_isTwistedIntertwiningMap e₀ e₀' 0 q q'
      (isTwistedIntertwiningMap_extendHom_zero (hρ a) (hσ a) (ha q) q), zero_smul, sub_zero]

/-- **The rule for transposes of covariant families** (implicit in Supplement `S-sec:symbols`,
"Symbols", and `S-eq:vertex-symbols`): if `A` is a covariant family of maps of the `ℓ²` fields of
the tori with the symbol `f₀` at `0`, between representations complexified to the translations
(hence unitary, `RealForm.IsComplexification.isUnitary_of_translation`), then its transposes
`z ↦ A(z)ᵀ` are a covariant family with the symbol `f₀(p')^*` at `0`
(`IsTorusSymbolOn.blochFibre_extendHom_adjoint_zero`). -/
theorem IsCovariantFamilyOn.adjoint
    {R : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
    {L : ∀ a, Site (K a) → Site (K a) → Prop}
    {A : ∀ a, Site (K a) → Z a → (PiLp 2 fun _ : Y a ↦ E₀) →L[ℝ] (PiLp 2 fun _ : Y' a ↦ E₀')}
    {f₀ : EuclideanSpace ℝ (Fin 4) → (D → V₀) →ₗ[ℂ] (D' → W₀)}
    (h : IsCovariantFamilyOn R L l c c' (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2)
      (fun a ↦ RealForm.piLp (fun _ : Y' a ↦ e₀') 2) ζ ρ σ A f₀) :
    IsCovariantFamilyOn R L l c' c (fun a ↦ RealForm.piLp (fun _ : Y' a ↦ e₀') 2)
      (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2) ζ σ ρ
      (fun a q z ↦ ContinuousLinearMap.adjoint (A a q z))
      fun p' ↦ (RealForm.piLp (fun _ : D ↦ e₀) 2).adjoint (RealForm.piLp (fun _ : D' ↦ e₀') 2)
        (f₀ p') where
  isComplexification_left := h.isComplexification_right
  isComplexification_right := h.isComplexification_left
  isCovariantNear := h.isCovariantNear.mono fun a ha q ↦ (ha q).adjoint
    (h.isComplexification_left a).isUnitary_of_translation
    (h.isComplexification_right a).isUnitary_of_translation
  contDiffAt := h.contDiffAt.mono fun _ ha q ↦ (ha q).adjoint
  symbol_zero := h.symbol_zero.blochFibre_extendHom_adjoint_zero h.isComplexification_left
    h.isComplexification_right h.isCovariantNear

end Zero

/-! ### The adjoint rule -/

section Rule

variable {D D' E E₀ E₀' V₀ W₀ : Type*} [Fintype D] [Fintype D']
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [NormedAddCommGroup E₀'] [InnerProductSpace ℝ E₀'] [FiniteDimensional ℝ E₀']
  [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup W₀] [Module ℂ W₀]
  [TopologicalSpace ((D → V₀) →ₗ[ℂ] (D' → W₀))] [IsModuleTopology ℂ ((D → V₀) →ₗ[ℂ] (D' → W₀))]
  [TopologicalSpace ((D' → W₀) →ₗ[ℂ] (D → V₀))] [IsModuleTopology ℂ ((D' → W₀) →ₗ[ℂ] (D → V₀))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)] {Y Y' : α → Type*}
  [∀ a, Fintype (Y a)] [∀ a, Fintype (Y' a)] [∀ a, AddAction (Site (K a)) (Y a)]
  [∀ a, AddAction (Site (K a)) (Y' a)]
  {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)}
  {e₀ : RealForm E₀ V₀} {e₀' : RealForm E₀' W₀}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y a ↦ E₀)}
  {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y' a ↦ E₀')}
  {A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
    (PiLp 2 fun _ : Y a ↦ E₀) →L[ℝ] (PiLp 2 fun _ : Y' a ↦ E₀')}

/-- **The symbols of the vertices of the transposes** (Supplement `S-eq:vertex-symbols`,
`S-sec:symbols`, "Symbols"): if the family `A` of maps of the `ℓ²` fields of the tori, between
representations of the translations complexified on the fields with values in `V₀`, `W₀` (hence
unitary, `RealForm.IsComplexification.isUnitary_of_translation`),
is covariant near `0` and of class `C²` there, and its vertices have the symbols `s₁`, `s₁'`,
`s₂`, then the vertices of its transposes `b ↦ A(b)ᵀ` have the symbols `s₁'(p' + p, p)^*`,
`s₁(p' - p, p)^*` and `s₂(p', p)_{νμ}^*`: the vertex of `Aᵀ` at a field is the adjoint of the
vertex of `A` at the conjugate field (`complexVertex_adjoint`, `complexVertex₂_adjoint`,
`complexVertex₂_comm`), which shifts the quasi-momenta the other way, and its fibre is the adjoint
of the fibre at the shifted momentum (`blochFibre_adjoint_of_isTwistedIntertwiningMap`).

The hypotheses on the family need only hold eventually along `l`. -/
theorem HasVertexSymbolsAlong.adjoint
    (hρ : ∀ a, (RealForm.piLp (fun _ : Y a ↦ e₀) 2).IsComplexification (ρ a)
      (translation ℂ V₀ (Site (K a)) (Y a)))
    (hσ : ∀ a, (RealForm.piLp (fun _ : Y' a ↦ e₀') 2).IsComplexification (σ a)
      (translation ℂ W₀ (Site (K a)) (Y' a)))
    (hA : ∀ᶠ a in l, ∀ q,
      (translation ℝ E (Site (K a)) (Fin 4 × Site (K a))).IsCovariantNear (ρ a) (σ a) (A a q) 0)
    (hA₂ : ∀ᶠ a in l, ∀ q, ContDiffAt ℝ 2 (A a q) 0)
    {s₁ s₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E →
      (D → V₀) →ₗ[ℂ] (D' → W₀)}
    {s₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
      (D → V₀) →ₗ[ℂ] (D' → W₀)}
    (h : HasVertexSymbolsAlong l c c' (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2)
      (fun a ↦ RealForm.piLp (fun _ : Y' a ↦ e₀') 2) A s₁ s₁' s₂) :
    HasVertexSymbolsAlong l c' c (fun a ↦ RealForm.piLp (fun _ : Y' a ↦ e₀') 2)
      (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2)
      (fun a q b ↦ ContinuousLinearMap.adjoint (A a q b))
      (fun p' p ν X ↦ (RealForm.piLp (fun _ : D ↦ e₀) 2).adjoint
        (RealForm.piLp (fun _ : D' ↦ e₀') 2) (s₁' (p' + p) p ν X))
      (fun p' p μ X ↦ (RealForm.piLp (fun _ : D ↦ e₀) 2).adjoint
        (RealForm.piLp (fun _ : D' ↦ e₀') 2) (s₁ (p' - p) p μ X))
      (fun p' p μ ν X ↦ (RealForm.piLp (fun _ : D ↦ e₀) 2).adjoint
        (RealForm.piLp (fun _ : D' ↦ e₀') 2) (s₂ p' p ν μ X)) := by
  have hadj := RealForm.continuous_adjoint (RealForm.piLp (fun _ : D ↦ e₀) 2)
    (RealForm.piLp (fun _ : D' ↦ e₀') 2)
  refine ⟨fun ν X ↦ ?_, fun μ X ↦ ?_, fun μ ν X ↦ ?_⟩
  · refine (((h.vertex' ν X).shift 1).map hadj).mono (S' := {0, 1}) (by decide) |>.congr'
      (hA.mono fun a ha q' q ↦ ?_) fun p' p ↦ by rw [one_zsmul]
    rw [complexVertex_adjoint, blochFibre_adjoint_of_isTwistedIntertwiningMap e₀ e₀' (-1) q q'
      (isTwistedIntertwiningMap_complexVertex_star_planeWaveField (hρ a) (hσ a) (ha q) q ν X),
      neg_one_zsmul, sub_neg_eq_add, one_zsmul]
  · refine (((h.vertex μ X).shift (-1)).map hadj).mono (S' := {-1, 0}) (by decide) |>.congr'
      (hA.mono fun a ha q' q ↦ ?_) fun p' p ↦ by rw [neg_one_zsmul, sub_eq_add_neg]
    rw [complexVertex_adjoint, star_star, blochFibre_adjoint_of_isTwistedIntertwiningMap e₀ e₀' 1
      q q' (isTwistedIntertwiningMap_complexVertex_planeWaveField (hρ a) (hσ a) (ha q) q μ X),
      one_zsmul, sub_eq_add_neg, neg_one_zsmul]
  · refine ((h.vertex₂ ν μ X).map hadj).congr' ((hA.and hA₂).mono fun a ha q' q ↦ ?_)
      fun _ _ ↦ rfl
    rw [complexVertex₂_adjoint, star_star, complexVertex₂_comm (RealForm.piLp (fun _ : Y a ↦ e₀) 2)
      (RealForm.piLp (fun _ : Y' a ↦ e₀') 2) (ha.2 q) X (planeWaveField q (Pi.single μ 1))
      (star (planeWaveField q (Pi.single ν 1))),
      blochFibre_adjoint_of_isTwistedIntertwiningMap e₀ e₀' 0 q q'
        (isTwistedIntertwiningMap_complexVertex₂_star_planeWaveField (hρ a) (hσ a) (ha.1 q) q ν μ
          X), zero_smul, sub_zero]

/-- **The adjoint rule** (implicit in Supplement `S-sec:symbols`, "Symbols", and
`S-eq:vertex-symbols`): if `A` is a vertex family of maps of the `ℓ²` fields of the tori with
the symbols `s`, between representations complexified to the translations (hence unitary,
`RealForm.IsComplexification.isUnitary_of_translation`), then its transposes `b ↦ A(b)ᵀ` are a
vertex family with the symbols `s.adjoint e₀ e₀'`: a covariant family with the symbol `s.f₀(p')^*`
at `0` (`IsCovariantFamilyOn.adjoint`) whose vertices have the symbols of the transposes
(`HasVertexSymbolsAlong.adjoint`). -/
theorem IsVertexFamilyAlong.adjoint {s : VertexSymbols E D V₀ D' W₀}
    (h : IsVertexFamilyAlong l c c' (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2)
      (fun a ↦ RealForm.piLp (fun _ : Y' a ↦ e₀') 2) ρ σ A s) :
    IsVertexFamilyAlong l c' c (fun a ↦ RealForm.piLp (fun _ : Y' a ↦ e₀') 2)
      (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2) σ ρ
      (fun a q b ↦ ContinuousLinearMap.adjoint (A a q b)) (s.adjoint e₀ e₀') where
  toIsCovariantFamilyAlong := h.toIsCovariantFamilyAlong.adjoint
  hasVertexSymbols := h.hasVertexSymbols.adjoint h.isComplexification_left
    h.isComplexification_right h.isCovariantNear h.contDiffAt

end Rule

end CoreLean.WilsonLoop
