module

public import CoreLean.WilsonLoop.Core.TorusStep

@[expose] public section

/-!
# Symbols on the momenta of functions on the tori

Supplement `S-sec:symbols`, "Symbols": the one-loop integrands of the quantities of that section
are given on each torus `(ℤ/K)^d`, as functions `g_K(q', q)` of the labels of the internal and
external momenta, and the source reads them as one function `𝓜(p', p)` of the momenta,
independent of `K` ("whose symbols do not depend on `K`"), to which `S-lem:infinite-volume`
applies.  This file names that reading: `M` is a symbol of the family `g` when it is periodic
modulo `2π ℤ^d` in both momenta, continuous off the singular points `p ≡ 0` and `p' ≡ -kp`,
`k ∈ S`, and equal to `g_K(q', q)` at the momenta `(p_{q'}, p_q)` of the labels, `q ≠ 0` and
`q' ∉ ℤq`, of the tori of large side (`IsTorusSymbolOf`).

Informally, the momenta of the labels of the tori are dense, so the periodicity and the continuity
determine `M` off the singular points from these values, and the properties of `M` used by
`S-lem:infinite-volume` (`IsInfiniteVolumeIntegrand`) are properties of the family `g`.  This
uniqueness is not formalised: it needs the density of the pairs `(p_{q'}, p_q)`, `q ≠ 0`,
`q' ∉ ℤq`, on the tori of large side, and nothing here depends on it.

## Main definitions

* `IsTorusSymbolOf S g M`: `M` is a symbol of the family `g` of functions on the labels of the
  tori, with singular points `p' ≡ -kp`, `k ∈ S`.

The sums over the fibres of a family with a symbol are the means of the symbol over the momenta
of the tori: `IsTorusSymbolOf.eventually_torusMean_eq` (`Core/BlochFibreIntegrand.lean`).

## References

* Supplement `S-sec:symbols` ("Symbols"), `S-lem:infinite-volume`.
-/

open Filter Function
open scoped Real

namespace CoreLean.WilsonLoop

variable {ι : Type*} [Fintype ι] {E : Type*} [TopologicalSpace E]

/-- **`M` is a symbol of the family `g` of functions on the labels of the tori** (Supplement
`S-sec:symbols`, "Symbols": the integrand `𝓜(p', p)` of a quantity given on each torus, "whose
symbols do not depend on `K`"): `M(p', p)` is periodic modulo `2π ℤ^ι` in the internal momentum
`p'` and in the external momentum `p`, continuous where `p ≢ 0` and `p' ≢ -kp` for `k ∈ S`
modulo `2π`, and on the tori `(ℤ/K)^ι` of large side it is `g_K(q', q)` at the momenta
`(p_{q'}, p_q)` (`torusMomentum`) of the labels `q ≠ 0` and `q' ∉ ℤq`.

The regular set is that of `IsInfiniteVolumeIntegrand S`. -/
structure IsTorusSymbolOf (S : Finset ℤ) (g : ∀ K : ℕ+, (ι → ZMod K) → (ι → ZMod K) → E)
    (M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E) : Prop where
  /-- `M` is periodic modulo `2π ℤ^ι` in the internal momentum. -/
  periodic_left : ∀ ℓ ∈ EuclideanSpace.cubicLattice ι π, ∀ p' p, M (p' + ℓ) p = M p' p
  /-- `M` is periodic modulo `2π ℤ^ι` in the external momentum. -/
  periodic_right : ∀ ℓ ∈ EuclideanSpace.cubicLattice ι π, ∀ p' p, M p' (p + ℓ) = M p' p
  /-- `M` is jointly continuous where `p ≢ 0` and `p' ≢ -kp` for `k ∈ S`, modulo `2π`. -/
  continuousOn : ContinuousOn (uncurry M)
    {x | 0 < momentumDist x.2 ∧ ∀ k ∈ S, 0 < momentumDist (x.1 + k • x.2)}
  /-- On the tori of large side, `M` is `g` at the momenta of the labels `q ≠ 0`, `q' ∉ ℤq`. -/
  eventually_apply_torusMomentum : ∀ᶠ K : ℕ+ in atTop, ∀ q : ι → ZMod K, q ≠ 0 →
    ∀ q' ∉ AddSubgroup.zmultiples q, M (torusMomentum q') (torusMomentum q) = g K q' q

end CoreLean.WilsonLoop
