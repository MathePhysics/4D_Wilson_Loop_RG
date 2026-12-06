import CoreLean.Algebra
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# `𝔤` and `𝔤^c` are closed subspaces; `e^{i𝔤} ⊆ G`

Under the first sentence of `lem:lie-algebra` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`; the named input `CoreLean.GaugeGroup.LieInput`), the
Lie algebra `𝔤` is a real subspace of `M_N(ℂ)` (`CoreLean.GaugeGroup.lieSubmodule`) and `𝔤^c` a
complex one (`CoreLean.GaugeGroup.lieCSubmodule`).  Being finite-dimensional, they are closed.
The closedness of `𝔤` is what carries the reality of a curve from a neighbourhood of a point to
its derivative and along a real-analytic continuation (`lem:unit-average-bond`(iv)).

## Main statements

* `CoreLean.GaugeGroup.LieInput.isClosed_lie`, `CoreLean.GaugeGroup.LieInput.isClosed_lieC`: `𝔤`
  and `𝔤^c` are closed.
* `CoreLean.GaugeGroup.expU_I_smul_mem`: `e^{iX} ∈ G` for `X ∈ 𝔤`.

## Implementation notes

Upstream's `CoreLean.GaugeGroup.isClosed_lie` (`CoreLean/LieAlgebra.lean`) proves that `𝔤` is
closed for a group whose matrices form a closed set, from the definition of `𝔤`; the statement
here asks the first sentence of `lem:lie-algebra` instead, which upstream derives from the same
hypothesis (`CoreLean.GaugeGroup.lieInput_of_isClosed`).
-/

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace GaugeGroup

variable {G : GaugeGroup N}

/-- **`𝔤` is closed** under the first sentence of `lem:lie-algebra`: a real subspace of the
finite-dimensional space `M_N(ℂ)`. -/
theorem LieInput.isClosed_lie (hG : G.LieInput) : IsClosed G.lie :=
  (lieSubmodule hG).isClosed_of_finiteDimensional

/-- **`𝔤^c` is closed** under the first sentence of `lem:lie-algebra`: a complex subspace of the
finite-dimensional space `M_N(ℂ)`. -/
theorem LieInput.isClosed_lieC (hG : G.LieInput) : IsClosed G.lieC :=
  (lieCSubmodule hG).isClosed_of_finiteDimensional

/-- **`e^{iX} ∈ G` for `X ∈ 𝔤`**: the definition of `𝔤` (`def:group`(i)) at `t = 1`. -/
theorem expU_I_smul_mem {X : Mat} (hX : X ∈ G.lie) : expU (Complex.I • X) ∈ G.carrier := by
  simpa using hX.2 1

end GaugeGroup

end CoreLean
