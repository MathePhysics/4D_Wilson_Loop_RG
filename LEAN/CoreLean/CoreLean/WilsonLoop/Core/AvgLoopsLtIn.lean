module

public import CoreLean.WilsonLoop.Core.BlockAverageLocality

/-!
# The loops of every bond lie strictly inside the ball

The average of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:average`) at a bond `c`
of the coarse lattice takes its first branch on the set `𝒪_c` of the configurations whose loops
`ℓ_c(x, Γ, Γ')` satisfy `‖U(ℓ) - 1‖ ≤ r`.  `Config.AvgLoopsLtAt` is the strict condition at one
bond, which defines an open subset of `𝒪_c`; this file names it at every bond of the coarse
lattice, `Config.AvgLoopsLtIn`, the strict counterpart of `Config.AvgLoopsIn` (`⋂_c 𝒪_c`).

This is the regime of the source's statements on the symmetries of the lattice: the Core makes
them at the real pairs (the remark after `def:grid-maps`, `lem:permuted-grid-maps`), whose loops lie
within `r_G/2` of `1` (`lem:average-domain`(i)).  At a complex configuration near such a
configuration the tests of the ball at a bond `c` and at its reversal `c⁻¹` both pass, which the
covariance of the averages under the reflections needs.

## Main definitions

* `CoreLean.Config.AvgLoopsLtIn r L U`: the loops of every bond of the coarse lattice lie in the
  open ball of radius `r` about `1`.

## Main statements

* `CoreLean.Config.AvgLoopsLtIn.avgLoopsIn`, `CoreLean.Config.AvgLoopsIn.avgLoopsLtIn`: the strict
  condition implies `⋂_c 𝒪_c`, and `⋂_c 𝒪_c` for a radius implies the strict condition for every
  larger radius.
* `CoreLean.Config.avgLoopsLtIn_one`: the trivial configuration satisfies it for every `r > 0`.
* `CoreLean.Config.eventually_avgLoopsLtIn`: the condition is open along continuous families of
  configurations.
* `CoreLean.Config.avgLoopsLtIn_cast_iff`: it is invariant under the transport along equalities
  of sizes.

## Implementation notes

The definition belongs next to `Config.AvgLoopsLtAt` (`Core/BlockAverageLocality.lean`); it is in a
file of its own, low in the import graph, because that file has more than two hundred modules
downstream.

## References

* Core, `def:average`, `lem:average-domain`(i), the remark after `def:grid-maps`,
  `lem:permuted-grid-maps`.
-/

@[expose] public section

namespace CoreLean

namespace Config

variable {N n : ℕ} {r r' : ℝ} {L : ℕ} {U : Config N (L * n)}

/-- **The loops of every bond lie strictly inside the ball** (Core, `def:average`): the loops
`ℓ_c(x, Γ, Γ')` of every bond `c` of the coarse lattice lie in the open ball of radius `r` about
`1` in the operator norm (`Config.AvgLoopsLtAt` at every bond).  The strict counterpart of
`Config.AvgLoopsIn`; the regime of the source's statements on the symmetries of the lattice
(`lem:average-domain`(i), the remark after `def:grid-maps`). -/
def AvgLoopsLtIn (r : ℝ) (L : ℕ) (U : Config N (L * n)) : Prop :=
  ∀ (μ : Fin 4) (y : Site n), U.AvgLoopsLtAt r L μ y

theorem avgLoopsLtIn_iff : U.AvgLoopsLtIn r L ↔ ∀ μ y, U.AvgLoopsLtAt r L μ y :=
  Iff.rfl

/-- The strict condition at one bond. -/
theorem AvgLoopsLtIn.avgLoopsLtAt (h : U.AvgLoopsLtIn r L) (μ : Fin 4) (y : Site n) :
    U.AvgLoopsLtAt r L μ y :=
  h μ y

/-- The strict condition implies `⋂_c 𝒪_c`. -/
theorem AvgLoopsLtIn.avgLoopsIn (h : U.AvgLoopsLtIn r L) : U.AvgLoopsIn r L :=
  avgLoopsIn_iff_forall_avgLoopsAt.2 fun μ y ↦ (h μ y).avgLoopsAt

/-- The strict condition is monotone in the radius. -/
theorem AvgLoopsLtIn.mono (h : U.AvgLoopsLtIn r L) (hr : r ≤ r') : U.AvgLoopsLtIn r' L :=
  fun μ y ↦ (h μ y).mono hr

/-- `⋂_c 𝒪_c` for a radius implies the strict condition for every larger radius. -/
theorem AvgLoopsIn.avgLoopsLtIn (h : U.AvgLoopsIn r L) (hr : r < r') : U.AvgLoopsLtIn r' L :=
  fun μ y ↦ (avgLoopsIn_iff_forall_avgLoopsAt.1 h μ y).avgLoopsLtAt hr

/-- The loops of the trivial configuration are trivial: it satisfies the strict condition for
every positive radius. -/
theorem avgLoopsLtIn_one (hr : 0 < r) : (1 : Config N (L * n)).AvgLoopsLtIn r L :=
  fun _ _ ↦ avgLoopsLtAt_one hr

/-- **The strict condition is open**: along a family of configurations whose values on the
positive bonds are continuous at `p₀`, the loops of every bond stay in the open ball near `p₀`. -/
theorem eventually_avgLoopsLtIn [NeZero n] {X : Type*} [TopologicalSpace X]
    {U : X → Config N (L * n)} {p₀ : X}
    (hU : ∀ σ w, ContinuousAt (fun p ↦ ((U p σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) p₀)
    (h : (U p₀).AvgLoopsLtIn r L) : ∀ᶠ p in nhds p₀, (U p).AvgLoopsLtIn r L :=
  Filter.eventually_all.2 fun μ ↦ Filter.eventually_all.2 fun y ↦
    eventually_avgLoopsLtAt hU (h μ y)

/-- The strict condition holds for a configuration if and only if it holds for the configuration
transported along equalities of sizes. -/
theorem avgLoopsLtIn_cast_iff {L' n' : ℕ} (hL : L = L') (hn : n = n') (e : L * n = L' * n')
    (V : Config N (L * n)) : (V.cast e).AvgLoopsLtIn r L' ↔ V.AvgLoopsLtIn r L := by
  subst hL hn
  rfl

end Config

end CoreLean
