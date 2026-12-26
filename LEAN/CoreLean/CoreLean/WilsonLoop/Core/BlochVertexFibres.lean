module

public import CoreLean.WilsonLoop.Core.TorusFibreSymbol
public import CoreLean.WilsonLoop.Core.VertexChainRule

/-!
# The fibres of the vertices at the Bloch waves at every pair of labels

Supplement `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`, `S-lem:top-taylor` (i).  The
symbols of the vertices of a family `G_a(q)` of maps of a field `z` at the Bloch waves
(`HasBlochVertexSymbolsAlong`) are read, as the one-loop integrands are, only at the labels
`q ≠ 0`, `q' ∉ ℤq` off their singular points.  The second derivatives of the maps built from the
operators of the levels by composites, adjoints and inverses (the projection
`Π(X) = 1 - Q(X)ᵀ(Q(X)Q(X)ᵀ)⁻¹Q(X)` of the criticality map `F₂ = ΠJ`) also need the fibres of
the vertices at the labels `q' ∈ ℤq`: `DΠ(0)[ψ_{-q}u](DJ(0)ψ_q u')` is the fibre at `q' = q` of
the vertex of `Π` at the Bloch wave of `-q`.  For the local operators and their composites,
adjoints and fibrewise inverses (where the inverted symbol is invertible at every momentum), these
fibres have symbols continuous everywhere, the same at every pair of labels.

This file names that data: the vertices of `G` at the Bloch waves of `q`, `-q` and `0`, and of
second order at those of `-q` and `q`, have **fibre symbols** (`IsTorusFibreSymbolAlong`)
`g₁(p', p)`, `g₁'(p', p)`, `g₁₀(p')`, `g₂(p', p)` (`HasBlochVertexFibresAlong`).  They are symbols
of the vertices with their singular points
(`HasBlochVertexFibresAlong.toHasBlochVertexSymbolsAlong`), so the chain rule for the symbols of
the vertices (`HasBlochVertexSymbolsAlong.hasVertexSymbolsAlong_comp`) applies to them unchanged.

## Main definitions

* `HasBlochVertexFibresAlong l c c' cz e e' ez G g₁ g₁' g₁₀ g₂`: the fibres of the vertices of `G`
  at the Bloch waves have the fibre symbols `g₁`, `g₁'`, `g₁₀`, `g₂` at every pair of labels.

## Main statements

* `HasBlochVertexFibresAlong.toHasBlochVertexSymbolsAlong`: fibre symbols of the vertices are
  symbols of the vertices.

## Implementation notes

`HasBlochVertexFibresAlong` is `HasBlochVertexSymbolsOn` read everywhere, at every pair of labels,
so the rules of the calculus of the vertices, proved once for every reading
(`Core/BlochVertexSymbolsOn.lean`), apply to it.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`,
  `S-lem:top-taylor` (i).
-/

@[expose] public section

open Filter Function Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

variable {D D' Dz V' W' Z' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
  [AddCommGroup Z'] [Module ℂ Z'] [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))]
  {α : Type*} {K : α → ℕ} [∀ a, NeZero (K a)] {Y Y' Yz V W Z : α → Type*}
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  [∀ a, AddAction (Site (K a)) (Yz a)]
  [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)] [∀ a, NormedAddCommGroup (W a)]
  [∀ a, NormedSpace ℝ (W a)] [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)]

variable (l : Filter α) (c : ∀ a, FundamentalChart (Site (K a)) D (Y a))
  (c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a))
  (cz : ∀ a, FundamentalChart (Site (K a)) Dz (Yz a))
  (e : ∀ a, RealForm (V a) (Y a → V')) (e' : ∀ a, RealForm (W a) (Y' a → W'))
  (ez : ∀ a, RealForm (Z a) (Yz a → Z'))

/-- **The fibres of the vertices of a family of maps of a field `z` at the Bloch waves have fibre
symbols along `l`** (Supplement `S-sec:symbols`, "Symbols", `S-eq:vertex-symbols`): at every pair
of labels `q'`, `q`, the fibres at the plane wave of `q'` of the derivative of first order of
`G_a(q)` at `0`, at the Bloch waves of `q`, `-q` and `0` with the values `u` on the cell, and of
the derivative of second order at the Bloch waves of `-q` and `q`, are the fibre symbols
(`IsTorusFibreSymbolAlong`), continuous and periodic, `g₁(p', p) u`, `g₁'(p', p) u`, `g₁₀(p') u`
and `g₂(p', p) u u'` at the momenta of the labels.

This is `HasBlochVertexSymbolsAlong` without its singular points, read at the labels `q = 0` and
`q' ∈ ℤq` as well (`toHasBlochVertexSymbolsAlong`): `HasBlochVertexSymbolsOn` on `univ`, at every
pair of labels. -/
abbrev HasBlochVertexFibresAlong (G : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a)
    (g₁ g₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W'))
    (g₁₀ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W'))
    (g₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')) : Prop :=
  HasBlochVertexSymbolsOn (fun _ ↦ Set.univ) (fun _ _ _ ↦ True) l c c' cz e e' ez G g₁ g₁' g₁₀ g₂

namespace HasBlochVertexFibresAlong

variable {l c c' cz e e' ez} {G : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a}
  {g₁ g₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
    (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
  {g₁₀ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
  {g₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
    (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}

/-- **Fibre symbols of the vertices are symbols of the vertices**
(`HasBlochVertexSymbolsOn.mono`), with the singular points of
`HasBlochVertexSymbolsAlong`. -/
theorem toHasBlochVertexSymbolsAlong
    (h : HasBlochVertexFibresAlong l c c' cz e e' ez G g₁ g₁' g₁₀ g₂) :
    HasBlochVertexSymbolsAlong l c c' cz e e' ez G g₁ g₁' g₁₀ g₂ :=
  h.mono (fun _ ↦ Set.subset_univ _) fun _ _ _ _ ↦ trivial

end HasBlochVertexFibresAlong

end CoreLean.WilsonLoop
