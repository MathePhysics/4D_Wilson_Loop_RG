import CoreLean.WilsonLoop.Core.BlochFibreIntegrand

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

The momenta of the labels of the tori are dense, so the periodicity and the continuity determine
`M` off the singular points from these values: the properties of `M` used by
`S-lem:infinite-volume` (`IsInfiniteVolumeIntegrand`) are then properties of the family `g`.

## Main definitions

* `IsTorusSymbolOf S g M`: `M` is a symbol of the family `g` of functions on the labels of the
  tori, with singular points `p' ≡ -kp`, `k ∈ S`.

## Main statements

* `IsTorusSymbolOf.eventually_torusMean_eq`: for a family of functions on the characters of the
  tori `(ℤ/K)^4`, on the tori of large side `K⁻⁴ Σ_{χ ∉ ℤψ_q} g_K(q, χ)` is the mean of the
  symbol over the momenta of the torus (`inv_smul_sum_not_mem_zmultiples_planeWave_eq_torusMean`).

## References

* Supplement `S-sec:symbols` ("Symbols"), `S-lem:infinite-volume`.
-/

open Filter Function
open scoped Real Matrix.Norms.L2Operator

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

/-- **The sums over the fibres of a family with a symbol are the means of the symbol**: if `M` is
a symbol of `(q', q) ↦ g_K(q, ψ_{q'})` for a family `g` of functions on the characters of the
tori `(ℤ/K)^4`, then on the tori of large side, at every label `q ≠ 0`,
`torusMean (ℤp + 2πℤ⁴) (M · p_q) K = K⁻⁴ Σ_{χ ∉ ℤψ_q} g_K(q, χ)`
(`inv_smul_sum_not_mem_zmultiples_planeWave_eq_torusMean`). -/
theorem IsTorusSymbolOf.eventually_torusMean_eq {S : Finset ℤ}
    {g : ∀ K : ℕ+, Site K → AddChar (Site K) ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    {M : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ}
    (hM : IsTorusSymbolOf S (fun K q' q ↦ g K q (planeWave q')) M) :
    ∀ᶠ K : ℕ+ in atTop, ∀ q : Site K, q ≠ 0 →
      torusMean (momentumMultiples (torusMomentum q)) (M · (torusMomentum q)) K =
        ((K : ℂ) ^ 4)⁻¹ • ∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave q), g K q χ :=
  hM.eventually_apply_torusMomentum.mono fun _ hK q hq ↦
    (inv_smul_sum_not_mem_zmultiples_planeWave_eq_torusMean q _ (M := (M · _)) (hK q hq)).symm

end CoreLean.WilsonLoop
