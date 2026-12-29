module

public import CoreLean.WilsonLoop.Core.VertexChainRule

/-!
# Symbols of the vertices along a reindexing of the tori

The symbols of a family of tori indexed along a filter `l`, on any reading of the singular shifts
(`IsTorusSymbolOn`, `HasBlochVertexSymbolsOn`), only speak of the tori eventually along `l`.  So
they are the same on the family reindexed along any map `f : β → α` (along `l.comap f`), and
conversely they come back from such a reindexing when the range of `f` is in `l`.

## Main statements

* `HasBlochVertexSymbolsOn.filter_mono`: the symbols of the vertices along `l` are symbols
  along every `l' ≤ l`.
* `HasBlochVertexSymbolsOn.comap`, `HasBlochVertexSymbolsOn.of_comap`: the symbols of the
  vertices at the Bloch waves of a family are those of its reindexings, and conversely when the
  range of the reindexing is in the filter (`IsTorusSymbolOn.comap`, `IsTorusSymbolOn.of_comap`;
  `HasVertexSymbolsAlong.comap` for the vertices of the top lattice, `Core/VertexFamily.lean`).

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter AddAction

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### Symbols of the vertices along a reindexing -/

section Vertices

attribute [local instance] AddAction.prodSnd

variable {D D' Dz V' W' Z' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W']
  [Module ℂ W'] [AddCommGroup Z'] [Module ℂ Z'] [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))]
  {α β : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)] {Y Y' Yz V W Z : α → Type*}
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  [∀ a, AddAction (Site (K a)) (Yz a)]
  [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)] [∀ a, NormedAddCommGroup (W a)]
  [∀ a, NormedSpace ℝ (W a)] [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)]
  {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)}
  {cz : ∀ a, FundamentalChart (Site (K a)) Dz (Yz a)}
  {e : ∀ a, RealForm (V a) (Y a → V')} {e' : ∀ a, RealForm (W a) (Y' a → W')}
  {ez : ∀ a, RealForm (Z a) (Yz a → Z')} {G : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a}
  {g₁ g₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
    (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
  {g₁₀ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
  {g₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
    (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
  {R : Finset ℤ → Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
  {L : ∀ a, Site (K a) → Site (K a) → Prop}

namespace HasBlochVertexSymbolsOn

/-- **The symbols of the vertices along a filter are symbols along every finer filter**
(`IsTorusSymbolOn.filter_mono`). -/
theorem filter_mono (h : HasBlochVertexSymbolsOn R L l c c' cz e e' ez G g₁ g₁' g₁₀ g₂)
    {l' : Filter α} (hl : l' ≤ l) :
    HasBlochVertexSymbolsOn R L l' c c' cz e e' ez G g₁ g₁' g₁₀ g₂ where
  vertex u := (h.vertex u).filter_mono hl
  vertex' u := (h.vertex' u).filter_mono hl
  vertex₀ u := (h.vertex₀ u).filter_mono hl
  vertex₂ u u' := (h.vertex₂ u u').filter_mono hl

/-- **The symbols of the vertices of a family of tori are those of every reindexing of the
family**, along the filter `l.comap f` (`IsTorusSymbolOn.comap`). -/
theorem comap (h : HasBlochVertexSymbolsOn R L l c c' cz e e' ez G g₁ g₁' g₁₀ g₂) (f : β → α) :
    HasBlochVertexSymbolsOn R (fun b ↦ L (f b)) (l.comap f) (fun b ↦ c (f b))
      (fun b ↦ c' (f b)) (fun b ↦ cz (f b)) (fun b ↦ e (f b)) (fun b ↦ e' (f b))
      (fun b ↦ ez (f b)) (fun b ↦ G (f b)) g₁ g₁' g₁₀ g₂ where
  vertex u := (h.vertex u).comap f
  vertex' u := (h.vertex' u).comap f
  vertex₀ u := (h.vertex₀ u).comap f
  vertex₂ u u' := (h.vertex₂ u u').comap f

/-- **The symbols of the vertices of a reindexing whose range is in the filter are those of the
family** (`IsTorusSymbolOn.of_comap`). -/
theorem of_comap {f : β → α} (hf : Set.range f ∈ l)
    (h : HasBlochVertexSymbolsOn R (fun b ↦ L (f b)) (l.comap f) (fun b ↦ c (f b))
      (fun b ↦ c' (f b)) (fun b ↦ cz (f b)) (fun b ↦ e (f b)) (fun b ↦ e' (f b))
      (fun b ↦ ez (f b)) (fun b ↦ G (f b)) g₁ g₁' g₁₀ g₂) :
    HasBlochVertexSymbolsOn R L l c c' cz e e' ez G g₁ g₁' g₁₀ g₂ where
  vertex u := (h.vertex u).of_comap hf
  vertex' u := (h.vertex' u).of_comap hf
  vertex₀ u := (h.vertex₀ u).of_comap hf
  vertex₂ u u' := (h.vertex₂ u u').of_comap hf

end HasBlochVertexSymbolsOn

end Vertices

end CoreLean.WilsonLoop
