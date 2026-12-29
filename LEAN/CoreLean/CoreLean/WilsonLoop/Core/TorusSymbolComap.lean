module

public import CoreLean.WilsonLoop.Core.TorusSymbol

/-!
# Symbols along a reindexing of the tori

The symbol of a family of tori indexed along a filter `l` (`IsTorusSymbolAlong`) speaks only of
the tori eventually along `l`.  So it is a symbol along every finer filter, and along the pullback
`l.comap f` of the family reindexed along any map `f : β → α`; conversely a symbol of the
reindexed family is one of the family when the range of `f` is in `l`.

## Main statements

* `IsTorusSymbolAlong.filter_mono`: a symbol along `l` is a symbol along every `l' ≤ l`.
* `IsTorusSymbolAlong.comap`, `IsTorusSymbolAlong.of_comap`: symbols along a filter and along its
  pullbacks.
-/

@[expose] public section

open Filter

namespace CoreLean.WilsonLoop

variable {ι : Type*} [Fintype ι] {E : Type*} [TopologicalSpace E] {α β : Type*} {l l' : Filter α}
  {K : α → ℕ} {S : Finset ℤ} {g : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → E}
  {M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}

namespace IsTorusSymbolAlong

/-- **A symbol along a filter is a symbol along every finer filter.** -/
theorem filter_mono (h : IsTorusSymbolAlong l K S g M) (hl : l' ≤ l) :
    IsTorusSymbolAlong l' K S g M :=
  IsTorusSymbolOn.filter_mono h hl

/-- **A symbol along a filter is a symbol along its pullback** to any other indices of the tori:
the symbol is eventually the family along `l`, hence along `l.comap f`. -/
theorem comap (h : IsTorusSymbolAlong l K S g M) (f : β → α) :
    IsTorusSymbolAlong (l.comap f) (fun b ↦ K (f b)) S (fun b ↦ g (f b)) M :=
  IsTorusSymbolOn.comap h f

/-- **A symbol on the tori of a set of indices in the filter is a symbol along the filter**: if the
range of `f : β → α` is in `l`, a symbol of the family pulled back along `f`, along
`Filter.comap f l`, is a symbol of the family along `l`. -/
theorem of_comap {f : β → α} (hf : Set.range f ∈ l)
    (h : IsTorusSymbolAlong (l.comap f) (fun b ↦ K (f b)) S (fun b ↦ g (f b)) M) :
    IsTorusSymbolAlong l K S g M :=
  IsTorusSymbolOn.of_comap hf h

end IsTorusSymbolAlong

end CoreLean.WilsonLoop
