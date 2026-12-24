module

public import CoreLean.AverageHolo
public import CoreLean.WilsonLoop.Lattice.ConfigCast

@[expose] public section

/-!
# Transports along an equality of sizes: the forms as a continuous linear equivalence, the moves

Complements to `Lattice/ConfigCast.lean`, kept apart from it because that file is imported by
about five hundred modules of our folder: the transport `Form1.cast` of the `1`-forms along an
equality of sizes as a continuous linear equivalence, its holomorphy, and the commutation
of the transport with upstream's moves `AverageHolo.moveC U B = e^{iB} U`.

## Main definitions

* `CoreLean.Form1.castL`: `Form1.cast` as a continuous complex linear equivalence.

## Main statements

* `CoreLean.Form1.differentiable_cast`: the transport of the `1`-forms is holomorphic.
* `CoreLean.AverageHolo.moveC_cast`: the transport of a moved configuration is the moved
  transport.
-/

namespace CoreLean

variable {N : ℕ} {n n' : ℕ}

namespace Form1

/-- The transport of `1`-forms along an equality of sizes, as a continuous complex linear
equivalence. -/
def castL (h : n = n') : Form1 N n ≃L[ℂ] Form1 N n' where
  toLinearEquiv := castₗ h
  continuous_toFun := by subst h; exact continuous_id
  continuous_invFun := by subst h; exact continuous_id

@[simp]
theorem castL_apply (h : n = n') (A : Form1 N n) : castL h A = Form1.cast h A :=
  rfl

@[simp]
theorem castL_symm_apply (h : n = n') (A : Form1 N n') : (castL h).symm A = Form1.cast h.symm A :=
  rfl

/-- The transport of the `1`-forms is holomorphic.  (`ContinuousLinearEquiv.differentiable` asks
for normed spaces, which the lattices of an arbitrary size are not, so the proof is direct.) -/
theorem differentiable_cast (h : n = n') : Differentiable ℂ (Form1.cast (N := N) h) := by
  subst h
  exact differentiable_id

end Form1

/-- The transport of a moved configuration `e^{iB} U` is the moved transport. -/
theorem AverageHolo.moveC_cast (h : n = n') (U : Config N n) (B : Form1 N n) :
    (AverageHolo.moveC U B).cast h = AverageHolo.moveC (U.cast h) (B.cast h) := by
  subst h
  rfl

end CoreLean
