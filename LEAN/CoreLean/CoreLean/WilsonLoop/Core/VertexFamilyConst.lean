module

public import CoreLean.WilsonLoop.Core.BondStencilVertices
public import CoreLean.WilsonLoop.Core.VertexFamilyIntegrand

/-!
# Constants and inverses in the calculus of the vertex families

Supplement `S-sec:symbols` ("Symbols": "inverses, projections, and Schur complements are taken
fibrewise"): rules of the vertex families (`IsVertexFamilyAlong`) besides those of
`Core/VertexFamily.lean`, for the operators of the levels built from fixed projections,
regularisations on the cosets and inverses.

* A family constant in the fields, commuting with the translations and with the fibre symbol
  `c₀`, is a vertex family with the symbols `const c₀`: its vertices vanish
  (`IsVertexFamilyAlong.const`, from `complexVertex_const`).  So composites with constants, such
  as `P_T Δ̃ P_T` with the fixed transverse projection `P_T = 1 - Q(1)` of `S-prop:top-level` (a),
  are composites of vertex families (`IsVertexFamilyAlong.comp`).
* The real Bloch projection `P₀` onto the coset `ℤψ_q` adds nothing to the symbols
  (`IsVertexFamilyAlong.add_realBlochProj`): it vanishes on the fibres off `ℤψ_q`.
* The inverse of a vertex family of operators invertible at `0`, whose symbol `s.f₀` at `0` is
  invertible off `p' ≡ 0`, is a vertex family with the symbol `s.f₀⁻¹` at `0`
  (`IsVertexFamilyAlong.ringInverse_of_isUnit`): the symbol at `0` of the inverse is read off that
  of the family (`IsVertexFamilyAlong.isTorusSymbolAlong_blochFibre_extend_ringInverse_zero`)
  instead of being given, unlike in `IsVertexFamilyAlong.ringInverse`.

## Main statements

* `HasVertexSymbolsAlong.const`, `IsVertexFamilyAlong.zero`, `IsVertexFamilyAlong.const`,
  `IsVertexFamilyAlong.one`, `IsVertexFamilyAlong.one_sub`.
* `IsVertexFamilyAlong.add_realBlochProj`.
* `IsVertexFamilyAlong.ringInverse_of_isUnit`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-prop:top-level` (a).
-/

@[expose] public section

open Filter Representation

noncomputable section

namespace CoreLean.WilsonLoop

attribute [local instance] AddAction.prodSnd

variable {D D' E V' W' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)]
  {Y Y' V W : α → Type*} [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)]
  [∀ a, NormedAddCommGroup (W a)] [∀ a, NormedSpace ℝ (W a)]
  {c : ∀ a, AddAction.FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, AddAction.FundamentalChart (Site (K a)) D' (Y' a)}
  {e : ∀ a, RealForm (V a) (Y a → V')} {e' : ∀ a, RealForm (W a) (Y' a → W')}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
  {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (W a)}

/-! ### Constants -/

/-- **The vertices of a family constant in the fields have the symbols `0`**: they vanish
(`complexVertex_const`, `complexVertex₂_const`). -/
theorem HasVertexSymbolsAlong.const (C : ∀ a, Site (K a) → V a →L[ℝ] W a) :
    HasVertexSymbolsAlong l c c' e e' (fun a q (_ : Fin 4 × Site (K a) → E) ↦ C a q) 0 0 0 where
  vertex _ _ := (IsTorusSymbolAlong.const _ 0).congr
    (fun _ _ _ ↦ by rw [complexVertex_const, blochFibre_zero]) fun _ _ ↦ rfl
  vertex' _ _ := (IsTorusSymbolAlong.const _ 0).congr
    (fun _ _ _ ↦ by rw [complexVertex_const, blochFibre_zero]) fun _ _ ↦ rfl
  vertex₂ _ _ _ := (IsTorusSymbolAlong.const _ 0).congr
    (fun _ _ _ ↦ by rw [complexVertex₂_const, blochFibre_zero]) fun _ _ ↦ rfl

namespace IsVertexFamilyAlong

/-- **The zero family is a vertex family with the symbols `0`**, between representations of the
translations complexified along `e`, `e'`. -/
theorem zero (hρ : ∀ a, (e a).IsComplexification (ρ a) (translation ℂ V' (Site (K a)) (Y a)))
    (hσ : ∀ a, (e' a).IsComplexification (σ a) (translation ℂ W' (Site (K a)) (Y' a))) :
    IsVertexFamilyAlong l c c' e e' ρ σ (fun a _ (_ : Fin 4 × Site (K a) → E) ↦ 0) 0 where
  toIsCovariantFamilyAlong := .zero hρ hσ
  hasVertexSymbols := HasVertexSymbolsAlong.const fun _ _ ↦ 0

variable [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D' → W'))]

/-- **The rule for families constant in the fields**: if the maps `C_a(q)` commute with the
translations and have the fibre symbol `c₀`, then `b ↦ C_a(q)` is a vertex family with the symbols
`const c₀`: the symbol `c₀` at `0` (`IsCovariantFamilyOn.const`), and no vertices
(`HasVertexSymbolsAlong.const`). -/
theorem const (hρ : ∀ a, (e a).IsComplexification (ρ a) (translation ℂ V' (Site (K a)) (Y a)))
    (hσ : ∀ a, (e' a).IsComplexification (σ a) (translation ℂ W' (Site (K a)) (Y' a)))
    {C : ∀ a, Site (K a) → V a →L[ℝ] W a}
    (hC : ∀ a q, (ρ a).IsIntertwiningMap (σ a) (C a q : V a →ₗ[ℝ] W a))
    {c₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    (hc₀ : IsTorusSymbolAlong l K {0} (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      ((e a).extendHom (e' a) (C a q : V a →ₗ[ℝ] W a))) fun p' _ ↦ c₀ p') :
    IsVertexFamilyAlong l c c' e e' ρ σ (fun a q (_ : Fin 4 × Site (K a) → E) ↦ C a q)
      (VertexSymbols.const c₀) where
  toIsCovariantFamilyAlong := .const hρ hσ hC hc₀
  hasVertexSymbols := HasVertexSymbolsAlong.const C

/-- **The identity is a vertex family with the symbols `const 1`** (`IsCovariantFamilyOn.one`,
`HasVertexSymbolsAlong.const`): the family `b ↦ 1` on a representation of the translations
complexified along `e`. -/
theorem one [TopologicalSpace ((D → V') →ₗ[ℂ] (D → V'))]
    [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D → V'))]
    (hρ : ∀ a, (e a).IsComplexification (ρ a) (translation ℂ V' (Site (K a)) (Y a))) :
    IsVertexFamilyAlong l c c e e ρ ρ (fun a _ (_ : Fin 4 × Site (K a) → E) ↦ (1 : V a →L[ℝ] V a))
      (VertexSymbols.const 1) where
  toIsCovariantFamilyAlong := .one hρ
  hasVertexSymbols := HasVertexSymbolsAlong.const fun _ _ ↦ 1

/-- **The rule for `1` minus a family of operators** (`IsVertexFamilyAlong.one`,
`IsVertexFamilyAlong.sub`): if `A` is a vertex family with the symbols `s`, then `b ↦ 1 - A(b)` is
a vertex family with the symbols `const 1 - s`, such as `1 - Π̃` for the projection `Π̃` of the
cosets. -/
theorem one_sub [TopologicalSpace ((D → V') →ₗ[ℂ] (D → V'))]
    [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D → V'))]
    {A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) → V a →L[ℝ] V a}
    {s : VertexSymbols E D V' D V'} (h : IsVertexFamilyAlong l c c e e ρ ρ A s) :
    IsVertexFamilyAlong l c c e e ρ ρ (fun a q b ↦ 1 - A a q b) (VertexSymbols.const 1 - s) :=
  (one h.isComplexification_left).sub h

/-- **The regularisation on the coset `ℤψ_q` keeps the symbols**: if `A` is a vertex family of
operators with the symbols `s`, so is `b ↦ A_a(q)(b) + P₀`, `P₀` the real Bloch projection onto
the coset `ℤψ_q` of the plane wave of `q` (`Representation.realBlochProj`): `P₀` commutes with
the translations (`isIntertwiningMap_realBlochProj`) and vanishes on the fibres off `ℤψ_q`
(`isTorusSymbolAlong_blochFibre_extendHom_of_comp_realBlochProj`), so it adds the symbol `0`
(`IsVertexFamilyAlong.add_const`).  This is the regularisation of `Γ₀ = D̄ᵀ D̄ + P₀` and of the
ghost operators of the cosets. -/
theorem add_realBlochProj [∀ a, FiniteDimensional ℝ (V a)]
    {A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) → V a →L[ℝ] V a}
    {e' : ∀ a, RealForm (V a) (Y' a → W')} {s : VertexSymbols E D V' D' W'}
    (h : IsVertexFamilyAlong l c c' e e' ρ ρ A s) :
    IsVertexFamilyAlong l c c' e e' ρ ρ (fun a q b ↦ A a q b +
      LinearMap.toContinuousLinearMap ((ρ a).realBlochProj (planeWave q)
        ((planeWave q).blochPair 0))) s := by
  have h₀ := h.add_const (c₀ := 0) (C := fun a q ↦ LinearMap.toContinuousLinearMap
      ((ρ a).realBlochProj (planeWave q) ((planeWave q).blochPair 0)))
    (fun _ _ ↦ isIntertwiningMap_realBlochProj _ _ _)
    (isTorusSymbolAlong_blochFibre_extendHom_of_comp_realBlochProj _ _ _ _
      h.isComplexification_left
      fun _ _ ↦ ((completeOrthogonalIdempotents_realBlochProj _ _).idem _).eq)
  rwa [VertexSymbols.const_zero, add_zero] at h₀

end IsVertexFamilyAlong

/-! ### Inverses with the inverse symbol at `0` -/

section Inverse

variable [FiniteDimensional ℝ E] [FiniteDimensional ℂ V'] [Finite D]
  [TopologicalSpace (Module.End ℂ (D → V'))] [IsModuleTopology ℂ (Module.End ℂ (D → V'))]
  [∀ a, FiniteDimensional ℝ (V a)]
  {A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) → V a →L[ℝ] V a}
  {s : VertexSymbols E D V' D V'}

namespace IsVertexFamilyAlong

/-- **The rule for inverses, with the inverse symbol at `0`** (`IsVertexFamilyAlong.ringInverse`,
`IsVertexFamilyAlong.isTorusSymbolAlong_blochFibre_extend_ringInverse_zero`): if `A` is a vertex
family of operators with the symbols `s`, eventually invertible at `0`, and `s.f₀(p')` is
invertible at `p' ≢ 0`, then `b ↦ A(b)⁻¹` is a vertex family with the symbols `s.inverse s.f₀⁻¹`. -/
theorem ringInverse_of_isUnit (h : IsVertexFamilyAlong l c c e e ρ ρ A s)
    (hA₀ : ∀ᶠ a in l, ∀ q, IsUnit (A a q 0)) (hs : ∀ p, 0 < momentumDist p → IsUnit (s.f₀ p)) :
    IsVertexFamilyAlong l c c e e ρ ρ (fun a q b ↦ Ring.inverse (A a q b))
      (s.inverse fun p' ↦ Ring.inverse (s.f₀ p')) :=
  h.ringInverse hA₀ (h.isTorusSymbolAlong_blochFibre_extend_ringInverse_zero hA₀ hs)

end IsVertexFamilyAlong

end Inverse

end CoreLean.WilsonLoop
