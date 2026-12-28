module

public import CoreLean.RemCountCubes
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Algebra.Lie.TraceForm
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

@[expose] public section

/-! # The corner index of a cube of the step from a point of the lattice of `π_n`

BALABAN_CORE.tex, Definition `def:scale-cubes`: the cubes of the step of the scale `n` are indexed by their corners
`k ∈ {0, …, q − 1}⁴`, `q = ℓ_𝕋/s`, `s = Ma_n` (`stepQ`, `stepSide`). A point of the lattice `sℤ⁴` of the torus is
`sk` for exactly one index (`stepIdxOf`, `stepIdxOf_spec`, `stepIdx_unique` from `corner_injective`), the coordinates being multiples of `s`
modulo `ℓ_𝕋 = qs` (`ellT_eq_stepQ`). This is the index of the cube carried by a grid map: the image of the cell centre
`sk` of a cube is `sk'` for the index `k'` of the image cube.
* `stepIdxOf`, `stepIdxOf_spec`, `stepIdx_unique`. -/

open Set

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices StepCubes

variable (S : SeqDom) {m : ℕ} (hm : m ≤ S.k)

/-- **The corner index of the point `sk` of the lattice of `π_n`.** -/
def stepIdxOf (c : Tor (ellT S.L S.mT)) (hc : c ∈ Lat (ellT S.L S.mT) (stepSide S m)) : Fin 4 → Fin (stepQ S m) :=
  fun ν => ⟨((hc ν).choose % (stepQ S m : ℤ)).toNat, by
    have hq : (0 : ℤ) < stepQ S m := by have := two_le_stepQ S m; omega
    have h1 := Int.emod_nonneg (hc ν).choose hq.ne'
    have h2 := Int.emod_lt_of_pos (hc ν).choose hq
    omega⟩

include hm in
/-- `c = s·stepIdxOf c`. -/
theorem stepIdxOf_spec (c : Tor (ellT S.L S.mT)) (hc : c ∈ Lat (ellT S.L S.mT) (stepSide S m)) (ν : Fin 4) :
    c ν = ((stepSide S m * ((stepIdxOf S c hc ν : ℕ) : ℝ) : ℝ) : AddCircle (ellT S.L S.mT)) := by
  have hq : (0 : ℤ) < stepQ S m := by have := two_le_stepQ S m; omega
  set r := (hc ν).choose with hr
  have hspec : c ν = (((r : ℝ) * stepSide S m : ℝ) : AddCircle (ellT S.L S.mT)) := (hc ν).choose_spec
  have hval : ((stepIdxOf S c hc ν : ℕ) : ℤ) = r % (stepQ S m : ℤ) := by
    show (((r % (stepQ S m : ℤ)).toNat : ℕ) : ℤ) = _
    exact Int.toNat_of_nonneg (Int.emod_nonneg r hq.ne')
  have hdiv : r = r % (stepQ S m : ℤ) + (stepQ S m : ℤ) * (r / (stepQ S m : ℤ)) := by
    have := Int.emod_add_mul_ediv r (stepQ S m : ℤ)
    linarith only [this]
  rw [hspec]
  have hval' : ((stepIdxOf S c hc ν : ℕ) : ℝ) = ((r % (stepQ S m : ℤ) : ℤ) : ℝ) := by exact_mod_cast hval
  rw [hval']
  have e : (r : ℝ) * stepSide S m = stepSide S m * ((r % (stepQ S m : ℤ) : ℤ) : ℝ) +
      ((r / (stepQ S m : ℤ) : ℤ) : ℝ) • ellT S.L S.mT := by
    rw [ellT_eq_stepQ S hm, smul_eq_mul]
    conv_lhs => rw [hdiv]
    push_cast
    ring
  have h0 : ((((r / (stepQ S m : ℤ) : ℤ) : ℝ) • ellT S.L S.mT : ℝ) : AddCircle (ellT S.L S.mT)) = 0 :=
    (AddCircle.coe_eq_zero_iff _).2 ⟨r / (stepQ S m : ℤ), by rw [zsmul_eq_mul, smul_eq_mul]⟩
  rw [e, AddCircle.coe_add, h0, add_zero]

include hm in
/-- **The corner index is unique.** -/
theorem stepIdx_unique (k k' : Fin 4 → Fin (stepQ S m))
    (h : ∀ ν, ((stepSide S m * ((k ν : ℕ) : ℝ) : ℝ) : AddCircle (ellT S.L S.mT)) =
      ((stepSide S m * ((k' ν : ℕ) : ℝ) : ℝ) : AddCircle (ellT S.L S.mT))) : k = k' := by
  refine corner_injective S hm (funext fun ν => ?_)
  show ((((k ν : ℕ) : ℝ) * stepSide S m : ℝ) : AddCircle (ellT S.L S.mT)) =
    ((((k' ν : ℕ) : ℝ) * stepSide S m : ℝ) : AddCircle (ellT S.L S.mT))
  rw [mul_comm, h ν, mul_comm]

end GridMaps
end CoreLean
