module

public import CoreLean.WilsonLoop.Core.BlochVertexSymbolsOn
public import CoreLean.WilsonLoop.Core.VertexFamilyAdjoint
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.StarProjection

/-!
# The vertices of the orthogonal projection onto the kernel of a family

Supplement `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`, `S-lem:top-taylor` (i).  For a
family `Q(z)` of maps of the `ℓ²` fields of the tori with `Q(0)Q(0)ᵀ` invertible, the orthogonal
projection onto the kernel of `Q(z)` is `Π(z) = 1 - Q(z)ᵀ(Q(z)Q(z)ᵀ)⁻¹Q(z)` near `0`
(`ContinuousAt.starProjection_ker_eventuallyEq_one_sub_adjoint_comp_inverse_comp`).  If `Q` is a
covariant family whose symbol at `0` is read on a reading `(R, L)` (`IsCovariantFamilyOn`) and the
inverse of its Gram operator at `0` has a symbol there, then so is `Π`, with the symbol
`1 - q₀(p')^* g₀(p') q₀(p')` at `0` (`IsCovariantFamilyOn.one_sub_adjoint_comp_inverse_comp`).  If
moreover the vertices of `Q` at the Bloch waves have symbols on a reading of the singular shifts
(`HasBlochVertexSymbolsOn`), so do those of `Π`
(`HasBlochVertexSymbolsOn.one_sub_adjoint_comp_inverse_comp`): the rules of the transposes, the
composites, the inverses and the differences (`.adjoint`, `.comp`, `.inverse`, `.const_sub`).
The covariant families and the vertices depend only on the germs at `0`, so the same holds for the
projections `(ker Q(z)).starProjection` themselves (`IsCovariantFamilyOn.starProjection_ker`,
`HasBlochVertexSymbolsOn.starProjection_ker`).

## Main statements

* `IsCovariantFamilyOn.one_sub_adjoint_comp_inverse_comp`: `1 - Qᵀ(QQᵀ)⁻¹Q` is a covariant family.
* `HasBlochVertexSymbolsOn.one_sub_adjoint_comp_inverse_comp`: **the vertices of
  `1 - Qᵀ(QQᵀ)⁻¹Q` have symbols**.
* `IsCovariantFamilyOn.starProjection_ker`, `HasBlochVertexSymbolsOn.starProjection_ker`: the same
  for the orthogonal projections onto the kernels.

## Implementation notes

The rules for the vertices return the symbols of the vertices only; the covariance of the family
is given by the rules of `IsCovariantFamilyOn`, which they use for the factors.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`,
  `S-lem:top-taylor` (i).
-/

@[expose] public section

open Filter Function Representation AddAction

namespace CoreLean.WilsonLoop

/-! ### The projection onto the kernel -/

section Projection

variable {D D' Dz E₀ E₀' Z₀ V₀ W₀ Z' : Type*} [Fintype D] [Fintype D']
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [NormedAddCommGroup E₀'] [InnerProductSpace ℝ E₀'] [FiniteDimensional ℝ E₀']
  [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀] [FiniteDimensional ℝ Z₀]
  [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup W₀] [Module ℂ W₀] [AddCommGroup Z'] [Module ℂ Z']
  [FiniteDimensional ℂ V₀] [FiniteDimensional ℂ W₀]
  [TopologicalSpace ((D → V₀) →ₗ[ℂ] (D' → W₀))] [IsModuleTopology ℂ ((D → V₀) →ₗ[ℂ] (D' → W₀))]
  [TopologicalSpace ((D' → W₀) →ₗ[ℂ] (D → V₀))] [IsModuleTopology ℂ ((D' → W₀) →ₗ[ℂ] (D → V₀))]
  [TopologicalSpace ((D' → W₀) →ₗ[ℂ] (D' → W₀))] [IsModuleTopology ℂ ((D' → W₀) →ₗ[ℂ] (D' → W₀))]
  [TopologicalSpace ((D → V₀) →ₗ[ℂ] (D → V₀))] [IsModuleTopology ℂ ((D → V₀) →ₗ[ℂ] (D → V₀))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)] {Y Y' Yz : α → Type*}
  [∀ a, Fintype (Y a)] [∀ a, Fintype (Y' a)] [∀ a, Fintype (Yz a)]
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  [∀ a, AddAction (Site (K a)) (Yz a)]
  {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)}
  {cz : ∀ a, FundamentalChart (Site (K a)) Dz (Yz a)}
  {e₀ : RealForm E₀ V₀} {e₀' : RealForm E₀' W₀} {eZ : RealForm Z₀ Z'}
  {ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Yz a → Z₀)}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y a ↦ E₀)}
  {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y' a ↦ E₀')}
  {Q : ∀ a, Site (K a) → (Yz a → Z₀) →
    (PiLp 2 fun _ : Y a ↦ E₀) →L[ℝ] (PiLp 2 fun _ : Y' a ↦ E₀')}
  {R : Finset ℤ → Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
  {L : ∀ a, Site (K a) → Site (K a) → Prop}

omit [FiniteDimensional ℝ Z₀] [∀ a, AddAction (Site (K a)) (Yz a)] in
/-- **The orthogonal projection onto the kernel of a covariant family is a covariant family**
(Supplement `S-sec:symbols`, "Symbols"; `S-lem:top-taylor` (i)): if `Q` is a covariant family of
maps of the `ℓ²` fields of the tori with the symbol `q₀(p')` at `0` on a reading `(R₀, L)`, with
`Q(0)Q(0)ᵀ` invertible and `(Q(0)Q(0)ᵀ)⁻¹` of symbol `g₀(p')` there, then
`z ↦ 1 - Q(z)ᵀ(Q(z)Q(z)ᵀ)⁻¹Q(z)` is a covariant family with the symbol
`1 - q₀(p')^* g₀(p') q₀(p')` at `0`: the rules of the transposes, the composites, the inverses and
`1` minus a family (`IsCovariantFamilyOn.adjoint`, `.comp`, `.inverse`, `.one_sub`). -/
theorem IsCovariantFamilyOn.one_sub_adjoint_comp_inverse_comp
    {R₀ : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
    {q₀ : EuclideanSpace ℝ (Fin 4) → (D → V₀) →ₗ[ℂ] (D' → W₀)}
    (hQ : IsCovariantFamilyOn R₀ L l c c' (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2)
      (fun a ↦ RealForm.piLp (fun _ : Y' a ↦ e₀') 2) ζ ρ σ Q q₀)
    (hG : ∀ᶠ a in l, ∀ q, ((Q a q 0).comp (ContinuousLinearMap.adjoint (Q a q 0))).IsInvertible)
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D' → W₀) →ₗ[ℂ] (D' → W₀)}
    (hg₀ : IsTorusSymbolOn l K R₀ L (fun a q' q ↦ blochFibre (c' a) (c' a) (planeWave q')
      ((RealForm.piLp (fun _ : Y' a ↦ e₀') 2).extendHom (RealForm.piLp (fun _ : Y' a ↦ e₀') 2)
        (((Q a q 0).comp (ContinuousLinearMap.adjoint (Q a q 0))).inverse : _ →ₗ[ℝ] _)))
      fun p' _ ↦ g₀ p') :
    IsCovariantFamilyOn R₀ L l c c (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2)
      (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2) ζ ρ ρ
      (fun a q z ↦ 1 - (ContinuousLinearMap.adjoint (Q a q z)).comp
        (((Q a q z).comp (ContinuousLinearMap.adjoint (Q a q z))).inverse.comp (Q a q z)))
      fun p' ↦ 1 - (RealForm.piLp (fun _ : D ↦ e₀) 2).adjoint
        (RealForm.piLp (fun _ : D' ↦ e₀') 2) (q₀ p') ∘ₗ g₀ p' ∘ₗ q₀ p' :=
  (hQ.adjoint.comp (((hQ.comp hQ.adjoint).inverse hG hg₀).comp hQ)).one_sub

omit [Fintype D] [Fintype D'] in
/-- **The vertices of the projection onto the kernel have symbols** (Supplement `S-sec:symbols`,
"Symbols", `S-eq:vertex-symbols`; `S-lem:top-taylor` (i)): on a reading of the singular shifts
(`IsShiftReading`), let `Q` be a covariant family of maps of the `ℓ²` fields of the tori with the
symbol `q₀(p')` at `0` on `R {0}` (`IsCovariantFamilyOn`), with `Q(0)Q(0)ᵀ` invertible and
`(Q(0)Q(0)ᵀ)⁻¹` of symbol `g₀(p')` there, and whose vertices at the Bloch waves have symbols
(`HasBlochVertexSymbolsOn`).  Then the vertices of `z ↦ 1 - Q(z)ᵀ(Q(z)Q(z)ᵀ)⁻¹Q(z)`, the
orthogonal projection onto the kernel of `Q(z)` near `0`, have symbols on the same reading: those
given by the rules of the transposes, the composites, the inverses and the differences
(`HasBlochVertexSymbolsOn.adjoint`, `.comp`, `.inverse`, `.const_sub`).  The family is a covariant
family by `IsCovariantFamilyOn.one_sub_adjoint_comp_inverse_comp`. -/
theorem HasBlochVertexSymbolsOn.one_sub_adjoint_comp_inverse_comp [Finite D] [Finite D']
    (hR : IsShiftReading K R L)
    (hζ : ∀ a, (RealForm.pi fun _ : Yz a ↦ eZ).IsComplexification (ζ a)
      (translation ℂ Z' (Site (K a)) (Yz a)))
    {q₀ : EuclideanSpace ℝ (Fin 4) → (D → V₀) →ₗ[ℂ] (D' → W₀)}
    (hQ : IsCovariantFamilyOn (R {0}) L l c c' (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2)
      (fun a ↦ RealForm.piLp (fun _ : Y' a ↦ e₀') 2) ζ ρ σ Q q₀)
    (hG : ∀ᶠ a in l, ∀ q, ((Q a q 0).comp (ContinuousLinearMap.adjoint (Q a q 0))).IsInvertible)
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D' → W₀) →ₗ[ℂ] (D' → W₀)}
    (hg₀ : IsTorusSymbolOn l K (R {0}) L (fun a q' q ↦ blochFibre (c' a) (c' a) (planeWave q')
      ((RealForm.piLp (fun _ : Y' a ↦ e₀') 2).extendHom (RealForm.piLp (fun _ : Y' a ↦ e₀') 2)
        (((Q a q 0).comp (ContinuousLinearMap.adjoint (Q a q 0))).inverse : _ →ₗ[ℝ] _)))
      fun p' _ ↦ g₀ p')
    {s₁ s₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (D → V₀) →ₗ[ℂ] (D' → W₀)}
    {s₁₀ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (D → V₀) →ₗ[ℂ] (D' → W₀)}
    {s₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (D → V₀) →ₗ[ℂ] (D' → W₀)}
    (hv : HasBlochVertexSymbolsOn R L l c c' cz (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2)
      (fun a ↦ RealForm.piLp (fun _ : Y' a ↦ e₀') 2) (fun a ↦ RealForm.pi fun _ : Yz a ↦ eZ) Q
      s₁ s₁' s₁₀ s₂) :
    ∃ t₁ t₁' t₁₀ t₂, HasBlochVertexSymbolsOn R L l c c cz
      (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2) (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2)
      (fun a ↦ RealForm.pi fun _ : Yz a ↦ eZ)
      (fun a q z ↦ 1 - (ContinuousLinearMap.adjoint (Q a q z)).comp
        (((Q a q z).comp (ContinuousLinearMap.adjoint (Q a q z))).inverse.comp (Q a q z)))
      t₁ t₁' t₁₀ t₂ := by
  have := Fintype.ofFinite D
  have := Fintype.ofFinite D'
  have := IsModuleTopology.isTopologicalAddGroup ℂ ((D → V₀) →ₗ[ℂ] (D → V₀))
  have hρ := hQ.isComplexification_left
  have hσ := hQ.isComplexification_right
  -- the transposes, the Gram operators `QQᵀ`, their inverses, `(QQᵀ)⁻¹Q`
  have hQt := hQ.adjoint
  have hGf := hQ.comp hQt
  have hIf := hGf.inverse hG hg₀
  have hRf := hIf.comp hQ
  have hvt := hv.adjoint hR hζ hρ hσ hQ.isCovariantNear hQ.contDiffAt
  have hvG := hvt.comp hR hζ hσ hρ hQt.isCovariantNear hQt.contDiffAt hQ.contDiffAt
    hQt.symbol_zero hQ.symbol_zero hv
  have hvI := hvG.inverse hR hζ hσ hσ hGf.isCovariantNear hGf.contDiffAt hG hg₀
  have hvR := hv.comp hR hζ hρ hσ hQ.isCovariantNear hQ.contDiffAt hIf.contDiffAt hQ.symbol_zero
    hg₀ hvI
  exact ⟨_, _, _, _, (hvR.comp hR hζ hρ hσ hRf.isCovariantNear hRf.contDiffAt hQt.contDiffAt
    hRf.symbol_zero hQt.symbol_zero hvt).const_sub fun _ _ ↦ 1⟩

omit [∀ a, AddAction (Site (K a)) (Yz a)] in
/-- **The orthogonal projections onto the kernels of a covariant family are a covariant family**
(`IsCovariantFamilyOn.one_sub_adjoint_comp_inverse_comp`): near `0` they are
`1 - Q(z)ᵀ(Q(z)Q(z)ᵀ)⁻¹Q(z)`, and a covariant family depends only on the germs at `0`
(`IsCovariantFamilyOn.congr_of_eventuallyEq`). -/
theorem IsCovariantFamilyOn.starProjection_ker
    {R₀ : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
    {q₀ : EuclideanSpace ℝ (Fin 4) → (D → V₀) →ₗ[ℂ] (D' → W₀)}
    (hQ : IsCovariantFamilyOn R₀ L l c c' (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2)
      (fun a ↦ RealForm.piLp (fun _ : Y' a ↦ e₀') 2) ζ ρ σ Q q₀)
    (hG : ∀ᶠ a in l, ∀ q, ((Q a q 0).comp (ContinuousLinearMap.adjoint (Q a q 0))).IsInvertible)
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D' → W₀) →ₗ[ℂ] (D' → W₀)}
    (hg₀ : IsTorusSymbolOn l K R₀ L (fun a q' q ↦ blochFibre (c' a) (c' a) (planeWave q')
      ((RealForm.piLp (fun _ : Y' a ↦ e₀') 2).extendHom (RealForm.piLp (fun _ : Y' a ↦ e₀') 2)
        (((Q a q 0).comp (ContinuousLinearMap.adjoint (Q a q 0))).inverse : _ →ₗ[ℝ] _)))
      fun p' _ ↦ g₀ p') :
    IsCovariantFamilyOn R₀ L l c c (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2)
      (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2) ζ ρ ρ
      (fun a q z ↦ (Q a q z).ker.starProjection)
      fun p' ↦ 1 - (RealForm.piLp (fun _ : D ↦ e₀) 2).adjoint
        (RealForm.piLp (fun _ : D' ↦ e₀') 2) (q₀ p') ∘ₗ g₀ p' ∘ₗ q₀ p' :=
  (hQ.one_sub_adjoint_comp_inverse_comp hG hg₀).congr_of_eventuallyEq
    (.of_forall fun _ _ ↦ (LinearMap.continuous_of_finiteDimensional _).continuousAt) <|
    (hQ.contDiffAt.and hG).mono fun _ ha q ↦ (ha.1 q).continuousAt
      |>.starProjection_ker_eventuallyEq_one_sub_adjoint_comp_inverse_comp (ha.2 q)

omit [Fintype D] [Fintype D'] in
/-- **The vertices of the orthogonal projections onto the kernels have symbols**
(`HasBlochVertexSymbolsOn.one_sub_adjoint_comp_inverse_comp`): near `0` the projections are
`1 - Q(z)ᵀ(Q(z)Q(z)ᵀ)⁻¹Q(z)`, and the vertices depend only on the germs at `0`
(`HasBlochVertexSymbolsOn.congr_of_eventuallyEq`).  The projections are a covariant family by
`IsCovariantFamilyOn.starProjection_ker`. -/
theorem HasBlochVertexSymbolsOn.starProjection_ker [Finite D] [Finite D']
    (hR : IsShiftReading K R L)
    (hζ : ∀ a, (RealForm.pi fun _ : Yz a ↦ eZ).IsComplexification (ζ a)
      (translation ℂ Z' (Site (K a)) (Yz a)))
    {q₀ : EuclideanSpace ℝ (Fin 4) → (D → V₀) →ₗ[ℂ] (D' → W₀)}
    (hQ : IsCovariantFamilyOn (R {0}) L l c c' (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2)
      (fun a ↦ RealForm.piLp (fun _ : Y' a ↦ e₀') 2) ζ ρ σ Q q₀)
    (hG : ∀ᶠ a in l, ∀ q, ((Q a q 0).comp (ContinuousLinearMap.adjoint (Q a q 0))).IsInvertible)
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D' → W₀) →ₗ[ℂ] (D' → W₀)}
    (hg₀ : IsTorusSymbolOn l K (R {0}) L (fun a q' q ↦ blochFibre (c' a) (c' a) (planeWave q')
      ((RealForm.piLp (fun _ : Y' a ↦ e₀') 2).extendHom (RealForm.piLp (fun _ : Y' a ↦ e₀') 2)
        (((Q a q 0).comp (ContinuousLinearMap.adjoint (Q a q 0))).inverse : _ →ₗ[ℝ] _)))
      fun p' _ ↦ g₀ p')
    {s₁ s₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (D → V₀) →ₗ[ℂ] (D' → W₀)}
    {s₁₀ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (D → V₀) →ₗ[ℂ] (D' → W₀)}
    {s₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (D → V₀) →ₗ[ℂ] (D' → W₀)}
    (hv : HasBlochVertexSymbolsOn R L l c c' cz (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2)
      (fun a ↦ RealForm.piLp (fun _ : Y' a ↦ e₀') 2) (fun a ↦ RealForm.pi fun _ : Yz a ↦ eZ) Q
      s₁ s₁' s₁₀ s₂) :
    ∃ t₁ t₁' t₁₀ t₂, HasBlochVertexSymbolsOn R L l c c cz
      (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2) (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2)
      (fun a ↦ RealForm.pi fun _ : Yz a ↦ eZ) (fun a q z ↦ (Q a q z).ker.starProjection)
      t₁ t₁' t₁₀ t₂ :=
  have := Fintype.ofFinite D
  have := Fintype.ofFinite D'
  have ⟨t₁, t₁', t₁₀, t₂, ht⟩ := hv.one_sub_adjoint_comp_inverse_comp hR hζ hQ hG hg₀
  ⟨t₁, t₁', t₁₀, t₂, ht.congr_of_eventuallyEq <| (hQ.contDiffAt.and hG).mono fun _ ha q ↦
    (ha.1 q).continuousAt.starProjection_ker_eventuallyEq_one_sub_adjoint_comp_inverse_comp
      (ha.2 q)⟩

end Projection

end CoreLean.WilsonLoop
