module

public import CoreLean.WilsonLoop.Cluster.SigmaGas
public import CoreLean.WilsonLoop.Proof.ReferenceGas

/-!
# Reference gases with a square for each cluster

In [WL] `sec:coefficients` the weight of a cluster `Γ` on a torus is computed in the reference gas
of a square which contains the arcs of `Γ` and is long compared with its network. The square depends
on `Γ`; by `lem:locality`(i) the weight does not depend on its choice. A `TorusGasSequence` has one
gas on every torus. This file takes for it the disjoint union of the gases of all the squares
(`HardCoreGas.sigma`) and lifts each cluster to the component of its own square. No single square
has to contain all the clusters, so the bounds can be uniform in the traversal.

## Main definitions

* `TorusGasSequence.ofSquares`: the sequence of reference gases with a square for each cluster.

## Main statements

* `TorusGasSequence.torusWeight_ofSquares`: the weight of a cluster is its weight in the gas of its
  square.
* `TorusGasSequence.torusWeight_ofSquares_eq_of_equiv`: clusters whose lifts correspond, with the
  same incompatibilities and activities, have the same weight (`lem:locality`).

## Implementation notes

`TorusGasSequence.rootBounded_of_KP` sums over all the groups at `b` of the gas on `T_m`. In a
disjoint union these are the groups at `b` of every square, and this sum need not converge. In
`TorusGasSequence.rootBounded_of_KP_root` the sum is over the groups at `b` of one gas,
for instance that of a square around `b`. Only the clusters at `b` of nonzero weight have to have
the same weight there.

A cluster which fits in none of the squares used on `T_m` has to be lifted to `0`. The
squares therefore have to grow with `m`, so that every cluster fits in one of them on the
large tori.

## References

* [WL] `sec:reference-gas`,
  `sec:coefficients`, `lem:locality`, `lem:root-bound`, `eq:root-bound`, `def:r-coefficients`.
-/

@[expose] public section

universe u v w

noncomputable section

namespace CoreLean.WilsonLoop

namespace TorusGasSequence

variable {K : Type v} {ι : Type w}

section OfSquares

variable {Square : ℕ → Type u} (Group : ∀ m, Square m → Type u)
  (gas : ∀ m s, HardCoreGas (Group m s)) (positions : K → Finset ι) (square : ∀ m, K → Square m)
  (lift : ∀ m Γ, Multiset (Group m (square m Γ)))

/-- **The reference gases with a square for each cluster** ([WL] `sec:coefficients`): on the torus
`T_m` there are the squares `Square m`, each with its reference gas. The gas on `T_m` is the
disjoint union of these gases, and the cluster `Γ` is lifted to the gas of its square `square m Γ`.
That the square contains the arcs of `Γ` and is long compared with its network is not required
here. -/
@[simps positions]
def ofSquares : TorusGasSequence.{u} K ι where
  Group m := Σ s, Group m s
  gas m := HardCoreGas.sigma (gas m)
  positions := positions
  lift m Γ := (lift m Γ).map (Sigma.mk (square m Γ))

/-- **The weight of a cluster is its weight in the gas of its square** ([WL]
`sec:coefficients`). -/
theorem torusWeight_ofSquares (m : ℕ) (Γ : K) :
    (ofSquares Group gas positions square lift).torusWeight m Γ =
      (gas m (square m Γ)).clusterWeight (lift m Γ) :=
  HardCoreGas.clusterWeight_sigma_map (gas m) (square m Γ) (lift m Γ)

/-- **Corresponding clusters have the same weight** ([WL] `lem:locality`): let `f` map the groups of
the square of `Γ` to those of the square of `Γ'` and carry the lift of `Γ` to that of `Γ'`. If `f`
is injective on the lift of `Γ` and preserves there the incompatibility and the activities, then `Γ`
and `Γ'` have the same weight on `T_m`. The properties of `f` are assumed here. For a period
translation they are expected from `lem:locality`(ii), followed by (i) if the square chosen for
`Γ'` differs from the translate of the square chosen for `Γ`. Each cluster has one chosen square
here. Independence of that choice is a separate statement. -/
theorem torusWeight_ofSquares_eq_of_equiv {m : ℕ} {Γ Γ' : K}
    (f : Group m (square m Γ) → Group m (square m Γ'))
    (hf : (gas m (square m Γ)).IsPartnerOn (gas m (square m Γ')) f (lift m Γ))
    (ha : ∀ q ∈ lift m Γ, (gas m (square m Γ')).activity (f q) = (gas m (square m Γ)).activity q)
    (hl : lift m Γ' = (lift m Γ).map f) :
    (ofSquares Group gas positions square lift).torusWeight m Γ' =
      (ofSquares Group gas positions square lift).torusWeight m Γ := by
  rw [torusWeight_ofSquares, torusWeight_ofSquares, hl]
  exact hf.clusterWeight_map ha

end OfSquares

end TorusGasSequence

end CoreLean.WilsonLoop
