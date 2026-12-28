module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Asymptotics

/-!
# Asymptotic bounds of families of matrices in the `L²` operator norm

A family of matrices of a fixed size is `O(g)` in the `L²` operator norm
(`Matrix.Norms.L2Operator`) if and only if each of its entries is: the matrices form a
finite-dimensional space, on which all the norms are equivalent.

## Main statements

* `Matrix.l2OpNorm_isBigO_iff_forall_isBigO_apply`: `f =O[l] g` in the `L²` operator norm iff
  `(fun x ↦ f x i j) =O[l] g` for all `i`, `j`.
* `Matrix.l2OpNorm_isBigO_of_forall_isBigO_apply`: the implication from the entries.
-/

@[expose] public section

open Asymptotics
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {𝕜 m n α F : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
  [SeminormedAddCommGroup F] {l : Filter α} {f : α → Matrix m n 𝕜} {g : α → F}

/-- A family of matrices is `O(g)` in the `L²` operator norm if and only if its entries are. -/
theorem l2OpNorm_isBigO_iff_forall_isBigO_apply :
    f =O[l] g ↔ ∀ i j, (fun x ↦ f x i j) =O[l] g := by
  let e := (Matrix.ofLinearEquiv 𝕜 (m := m) (n := n) (α := 𝕜)).symm.toContinuousLinearEquiv
  have : f =O[l] g ↔ (fun x ↦ e (f x)) =O[l] g :=
    ⟨fun h ↦ (e.isBigO_comp f l).trans h, fun h ↦ (e.isBigO_comp_rev f l).trans h⟩
  rw [this, isBigO_pi]
  exact forall_congr' fun i ↦ by rw [isBigO_pi]; rfl

/-- A family of matrices is `O(g)` in the `L²` operator norm if its entries are. -/
theorem l2OpNorm_isBigO_of_forall_isBigO_apply (h : ∀ i j, (fun x ↦ f x i j) =O[l] g) :
    f =O[l] g :=
  l2OpNorm_isBigO_iff_forall_isBigO_apply.2 h

end Matrix
