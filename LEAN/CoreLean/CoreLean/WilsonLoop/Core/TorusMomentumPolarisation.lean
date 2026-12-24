module

public import CoreLean.WilsonLoop.Core.Polarisation
public import CoreLean.WilsonLoop.Core.TorusStep

@[expose] public section

/-!
# The momenta of the torus of `Core/Polarisation.lean` as points of the Euclidean space

`CoreLean.WilsonLoop.momentum q : Fin d → ℝ` of `Core/Polarisation.lean` and
`CoreLean.WilsonLoop.torusMomentum q : EuclideanSpace ℝ ι` of `Core/TorusStep.lean` are the same
momentum `2π q̃ / N` of a label `q` of the torus, in the two types; this file connects them,
so that the Riemann sums of `Core/TorusStep.lean` and `Core/InfiniteVolume.lean` apply to the
sums over the momenta of `Core/Polarisation.lean`.  It is a separate file so that neither of
the two imports the other.

## Main statements

* `CoreLean.WilsonLoop.toLp_momentum`, `CoreLean.WilsonLoop.momentum_eq_ofLp_torusMomentum`: the
  two momenta agree; `CoreLean.WilsonLoop.planeWave_apply_eq_exp_torusMomentum`: the plane wave
  of `q` is `x ↦ e^{ip·x̃}` with `p = torusMomentum q`.
* `CoreLean.WilsonLoop.torusSides_momentum_neBot`: the momentum of a label is a momentum of the
  tori of a sequence of sides.
-/

namespace CoreLean.WilsonLoop

variable {d N : ℕ}

/-- The momentum `momentum q` of `Core/Polarisation.lean`, as a point of the Euclidean space, is
`torusMomentum q`. -/
theorem toLp_momentum (q : Fin d → ZMod N) : WithLp.toLp 2 (momentum q) = torusMomentum q :=
  rfl

/-- `momentum q` of `Core/Polarisation.lean` is the family of coordinates of `torusMomentum q`. -/
theorem momentum_eq_ofLp_torusMomentum (q : Fin d → ZMod N) :
    momentum q = (torusMomentum q).ofLp :=
  rfl

/-- **The plane wave is `x ↦ e^{ip·x̃}` with `p = torusMomentum q`** (`planeWave_apply_eq_exp`),
`x̃ = ZMod.valMinAbs x` the representatives of the sites. -/
theorem planeWave_apply_eq_exp_torusMomentum [NeZero N] (q x : Fin d → ZMod N) :
    planeWave q x =
      Complex.exp (Complex.I * ∑ i, (torusMomentum q i * (x i).valMinAbs : ℝ)) :=
  planeWave_apply_eq_exp q x

/-- **The momentum of a label is a momentum of the tori along `torusSides`**: the sides of the
tori of which `momentum q` is a momentum are unbounded, so `torusSides {momentum q}` is not
trivial, and the limits along it of functions of the side are unique. -/
theorem torusSides_momentum_neBot [NeZero N] (q : Fin d → ZMod N) :
    (torusSides {WithLp.toLp 2 (momentum q)}).NeBot :=
  torusSides_singleton_neBot <| Set.mem_iUnion.2
    ⟨⟨N, Nat.pos_of_neZero N⟩, torusMomentum_mem_torusMomenta q⟩

end CoreLean.WilsonLoop
