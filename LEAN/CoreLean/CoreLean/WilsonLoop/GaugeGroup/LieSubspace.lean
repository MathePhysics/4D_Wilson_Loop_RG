module

public import CoreLean.Algebra
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.Module
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-!
# `𝔤` and `𝔤^c` are closed subspaces; `e^{i𝔤} ⊆ G`; `𝔤^c = 𝔤 ⊕ i𝔤` by real and imaginary parts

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
* `CoreLean.GaugeGroup.mem_lieC_iff`, `realPart_mem_lie`, `imaginaryPart_mem_lie`: `Z ∈ 𝔤^c` if and
  only if its real and imaginary parts `ℜ Z = (Z + Z^*)/2`, `ℑ Z = (Z - Z^*)/(2i)` lie in `𝔤`;
  so `Z = ℜ Z + i ℑ Z` is the decomposition `𝔤^c = 𝔤 ⊕ i𝔤` of `def:group`(i), and its parts have
  norms at most `‖Z‖` in the operator norm (Mathlib's `realPart.norm_le`).
  `realPart_add_smul_imaginaryPart_mem_lie`: the real points `ℜ Z + t ℑ Z` of the complex line
  through `Z` lie in `𝔤`.
* `CoreLean.GaugeGroup.ofReal_smul_mem_lieC`: `𝔤^c` is closed under real multiples.

## Implementation notes

Upstream's `CoreLean.GaugeGroup.isClosed_lie` (`CoreLean/LieAlgebra.lean`) proves that `𝔤` is
closed for a group whose matrices form a closed set, from the definition of `𝔤`; the statement
here asks the first sentence of `lem:lie-algebra` instead, which upstream derives from the same
hypothesis (`CoreLean.GaugeGroup.lieInput_of_isClosed`).
-/

open scoped ComplexStarModule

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

/-- The real part of an element of `𝔤^c` lies in `𝔤`: it is the first summand of `Z = A + iB`,
`A, B ∈ 𝔤` (`def:group`(i)). -/
theorem realPart_mem_lie {Z : Mat} (hZ : Z ∈ G.lieC) : (ℜ Z : Mat) ∈ G.lie := by
  obtain ⟨A, hA, B, hB, rfl⟩ := hZ
  rw [IsSelfAdjoint.coe_realPart_add_I_smul hA.1 hB.1]
  exact hA

/-- The imaginary part of an element of `𝔤^c` lies in `𝔤`: it is the second summand of
`Z = A + iB`, `A, B ∈ 𝔤` (`def:group`(i)). -/
theorem imaginaryPart_mem_lie {Z : Mat} (hZ : Z ∈ G.lieC) : (ℑ Z : Mat) ∈ G.lie := by
  obtain ⟨A, hA, B, hB, rfl⟩ := hZ
  rw [IsSelfAdjoint.coe_imaginaryPart_add_I_smul hA.1 hB.1]
  exact hB

/-- **`Z ∈ 𝔤^c` if and only if `ℜ Z, ℑ Z ∈ 𝔤`**: the decomposition `𝔤^c = 𝔤 ⊕ i𝔤` of
`def:group`(i) is `Z = ℜ Z + i ℑ Z`. -/
theorem mem_lieC_iff {Z : Mat} : Z ∈ G.lieC ↔ (ℜ Z : Mat) ∈ G.lie ∧ (ℑ Z : Mat) ∈ G.lie :=
  ⟨fun hZ ↦ ⟨realPart_mem_lie hZ, imaginaryPart_mem_lie hZ⟩, fun ⟨h₁, h₂⟩ ↦
    ⟨_, h₁, _, h₂, (realPart_add_I_smul_imaginaryPart Z).symm⟩⟩

/-- **The real points of the complex line through `Z ∈ 𝔤^c`**: `ℜ Z + t ℑ Z ∈ 𝔤` for real `t`,
under the first sentence of `lem:lie-algebra`.  The complex line `s ↦ ℜ Z + s ℑ Z` passes through
`Z` at `s = i` (`realPart_add_I_smul_imaginaryPart`). -/
theorem realPart_add_smul_imaginaryPart_mem_lie (hG : G.LieInput) {Z : Mat} (hZ : Z ∈ G.lieC)
    (t : ℝ) : (ℜ Z : Mat) + (t : ℂ) • (ℑ Z : Mat) ∈ G.lie :=
  hG.add_mem _ (realPart_mem_lie hZ) _ (G.smul_mem_lie (imaginaryPart_mem_lie hZ) t)

/-- **A real multiple of an element of `𝔤^c` lies in `𝔤^c`** (`def:group`(i)). -/
theorem ofReal_smul_mem_lieC {X : Mat} (hX : X ∈ G.lieC) (t : ℝ) : (t : ℂ) • X ∈ G.lieC := by
  obtain ⟨A, hA, B, hB, rfl⟩ := hX
  exact ⟨_, G.smul_mem_lie hA t, _, G.smul_mem_lie hB t, by rw [smul_add, smul_comm]⟩

end GaugeGroup

end CoreLean
