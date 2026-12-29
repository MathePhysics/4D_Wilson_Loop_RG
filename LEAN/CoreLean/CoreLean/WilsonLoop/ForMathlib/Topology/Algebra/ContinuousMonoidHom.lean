module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# The product of two continuous multiplicative equivalences

For `e : G ≃ₜ* H` and `e' : G' ≃ₜ* H'`, the map `(x, x') ↦ (e x, e' x')` is a continuous
multiplicative equivalence `G × G' ≃ₜ* H × H'`.

## Main definitions

* `ContinuousMulEquiv.prodCongr`, and its additive version `ContinuousAddEquiv.prodCongr`.

## Implementation notes

A Mathlib candidate, for `Mathlib/Topology/Algebra/ContinuousMonoidHom.lean`, next to
`MulEquiv.prodCongr` and `Homeomorph.prodCongr`.  It is used for the multiplicativity of the Haar
scalar factor of an equivalence on products (`ContinuousMulEquiv.haarScalarFactor_prodCongr`).

The additive names are given explicitly: `to_additive` would translate `prod` to `sum`.
-/

@[expose] public section

namespace ContinuousMulEquiv

variable {G H G' H' : Type*} [Mul G] [Mul H] [Mul G'] [Mul H'] [TopologicalSpace G]
  [TopologicalSpace H] [TopologicalSpace G'] [TopologicalSpace H']

/-- **The product of two continuous multiplicative equivalences**, `(x, x') ↦ (e x, e' x')`. -/
@[to_additive prodCongr /-- **The product of two continuous additive equivalences**,
`(x, x') ↦ (e x, e' x')`. -/]
def prodCongr (e : G ≃ₜ* H) (e' : G' ≃ₜ* H') : G × G' ≃ₜ* H × H' where
  toEquiv := (e : G ≃ H).prodCongr (e' : G' ≃ H')
  map_mul' x y := Prod.ext (map_mul e x.1 y.1) (map_mul e' x.2 y.2)
  continuous_toFun := e.continuous.prodMap e'.continuous
  continuous_invFun := e.symm.continuous.prodMap e'.symm.continuous

@[to_additive (attr := simp) coe_prodCongr]
theorem coe_prodCongr (e : G ≃ₜ* H) (e' : G' ≃ₜ* H') : ⇑(e.prodCongr e') = Prod.map e e' :=
  rfl

@[to_additive (attr := simp) prodCongr_symm]
theorem prodCongr_symm (e : G ≃ₜ* H) (e' : G' ≃ₜ* H') :
    (e.prodCongr e').symm = e.symm.prodCongr e'.symm :=
  rfl

end ContinuousMulEquiv
