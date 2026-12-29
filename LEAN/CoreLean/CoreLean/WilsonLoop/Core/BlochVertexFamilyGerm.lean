module

public import CoreLean.WilsonLoop.Core.BlochVertexFamily

/-!
# Bloch vertex families depend only on the germs at zero

## Main statements

* `IsBlochVertexFamilyOn.congr_of_eventuallyEq`: a Bloch vertex family depends only on the germs
  at `0` of its maps, on each large torus and at each momentum, when the translations of the
  fields are continuous at `0` (`IsCovariantFamilyOn.congr_of_eventuallyEq`,
  `HasBlochVertexSymbolsOn.congr_of_eventuallyEq`).

## References

Supplement `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter AddAction Topology

namespace CoreLean.WilsonLoop

variable {D D' Dz V' W' Z' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W']
  [Module ℂ W'] [AddCommGroup Z'] [Module ℂ Z'] [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)] {Y Y' Yz V W Z : α → Type*}
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  [∀ a, AddAction (Site (K a)) (Yz a)]
  [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)] [∀ a, NormedAddCommGroup (W a)]
  [∀ a, NormedSpace ℝ (W a)] [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)]
  {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)}
  {cz : ∀ a, FundamentalChart (Site (K a)) Dz (Yz a)}
  {e : ∀ a, RealForm (V a) (Y a → V')} {e' : ∀ a, RealForm (W a) (Y' a → W')}
  {ez : ∀ a, RealForm (Z a) (Yz a → Z')}
  {ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Z a)}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
  {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (W a)}
  {A B : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a} {s : BlochVertexSymbols Dz Z' D V' D' W'}
  {R : Finset ℤ → Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
  {L : ∀ a, Site (K a) → Site (K a) → Prop}

/-- **A Bloch vertex family depends only on the germs at `0` of its maps** (Supplement
`S-eq:vertex-symbols`): the family is unchanged if its maps are replaced by maps with the same
germs at the zero field on each sufficiently large torus, at each momentum `q` of the torus, when
the translations of the fields are continuous at `0`, so that the translates of a field near `0`
are near `0` (`IsCovariantFamilyOn.congr_of_eventuallyEq`,
`HasBlochVertexSymbolsOn.congr_of_eventuallyEq`). -/
theorem IsBlochVertexFamilyOn.congr_of_eventuallyEq
    (h : IsBlochVertexFamilyOn R L l c c' cz e e' ez ζ ρ σ A s)
    (hζ : ∀ᶠ a in l, ∀ g, ContinuousAt (ζ a g) 0)
    (hBA : ∀ᶠ a in l, ∀ q, B a q =ᶠ[𝓝 0] A a q) :
    IsBlochVertexFamilyOn R L l c c' cz e e' ez ζ ρ σ B s where
  toIsCovariantFamilyOn := h.toIsCovariantFamilyOn.congr_of_eventuallyEq hζ hBA
  isComplexification_field := h.isComplexification_field
  hasBlochVertexSymbols := h.hasBlochVertexSymbols.congr_of_eventuallyEq hBA

end CoreLean.WilsonLoop
