module

public import CoreLean.BlockHolonomiesII
public import CoreLean.MultiscaleAverages

/-!
# Families of sites closed under blocks

The blocks of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:lattices`,
`def:bonds`) describe the sites read at the next finer scale by the averages of
`def:operators`.

## Main definitions

* `CoreLean.MultiscaleAverages.IsBlockClosed J X` says that the block of each site of
  `X (l + 1)` lies in `X l` for every `l < J`.

## Main statements

* `CoreLean.MultiscaleAverages.IsBlockClosed.mono` restricts closure to a lower order.
* `CoreLean.MultiscaleAverages.IsBlockClosed.congr` transfers closure between families
  that agree through order `J`.

## Implementation notes

The family is indexed by all natural numbers. Closure reads both ends of each step
from `l + 1` to `l`, so it depends only on the sets at levels `0` through `J` inclusive.

## References

* Core, `def:lattices`, `def:bonds`, `def:average`, `def:operators`.
-/

@[expose] public section

namespace CoreLean.MultiscaleAverages

open BlockHolonomies

variable {h m k : ℕ}

/-- **A family of sites closed under blocks below order `J`** (Core, `def:lattices`, `def:bonds`).
For every `l < J`, the block `B(L y) = RegB (L y) h` of every site `y ∈ X_{l+1}` of `T^{(l+1)}`
lies in `X_l`. The cones below the bonds and points of `X_J` (`WilsonLoop.MeanTransportsConeBond`,
`WilsonLoop.MeanTransportsConeSite`) then lie in the family. -/
def IsBlockClosed (J : ℕ) (X : ∀ l, Set (Site (nn h m k l))) : Prop :=
  ∀ l < J, ∀ y ∈ X (l + 1), RegB (up h m k l y) h ⊆ X l

/-- A family closed under the blocks below `J` is closed under the blocks below every `J' ≤ J`. -/
theorem IsBlockClosed.mono {J J' : ℕ} (hJ : J' ≤ J) {X : ∀ l, Set (Site (nn h m k l))}
    (hX : IsBlockClosed J X) : IsBlockClosed J' X :=
  fun l hl ↦ hX l (by omega)

/-- Closure under the blocks of `def:lattices` transfers to any family with the same sites
at each level through `J`. -/
theorem IsBlockClosed.congr {J : ℕ} {X Y : ∀ l, Set (Site (nn h m k l))}
    (hX : IsBlockClosed J X) (hXY : ∀ l ≤ J, X l = Y l) : IsBlockClosed J Y := by
  intro l hl
  rw [← hXY (l + 1) hl, ← hXY l hl.le]
  exact hX l hl

end CoreLean.MultiscaleAverages
