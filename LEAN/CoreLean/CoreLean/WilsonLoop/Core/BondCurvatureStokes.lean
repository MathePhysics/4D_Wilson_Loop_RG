module

public import CoreLean.RetainedUnitForm
public import CoreLean.WilsonLoop.Core.BondCurvature

/-!
# Stokes' theorem on rectangles of the lattice

Summing the curvatures of the plaquettes of a rectangle gives the circulation around
its boundary. In Core `lem:averaged-plaquettes` the rectangle is a square whose side
is the block size.

## Main statements

* `sum_bondCurvature_rectangle` is Stokes' theorem for values in an additive commutative
  group in any lattice dimension.
* `bondCurvature_eq_circG` identifies the curvature on positive bonds with the circulation
  of a four-dimensional form.
* `curry_bondGradient_eq_grad` and `RetainedUnit.circG_grad` identify gradients and show
  that their circulation vanishes.
* `RetainedUnit.circG_comp`: the circulation commutes with the additive maps of the values.
* `RetainedUnit.sum_circG_rectangle` states the theorem in the orientation of `circG`.

## Implementation notes

Summing each forward difference in `bondCurvature` along its coordinate gives the two
opposite sides of the rectangle. This uses only addition and subtraction. The norm in the
four-dimensional specialization comes from the definition of `RetainedUnit.circG`.

## References

* Core `lem:averaged-plaquettes`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

/-- **Stokes' theorem on a rectangle** (Core `lem:averaged-plaquettes`). Summing the
curvature leaves the differences of the sums on opposite sides. The sides may wrap
around the torus, and either length may vanish. -/
theorem sum_bondCurvature_rectangle {d n : ℕ} {M : Type*} [AddCommGroup M]
    (A : Fin d × (Fin d → ZMod n) → M) (μ ν : Fin d) (z : Fin d → ZMod n) (l k : ℕ) :
    ∑ a ∈ range l, ∑ b ∈ range k,
      bondCurvature A μ ν (z + a • Pi.single μ 1 + b • Pi.single ν 1) =
      ((∑ b ∈ range k, A (ν, z + l • Pi.single μ 1 + b • Pi.single ν 1)) -
        ∑ b ∈ range k, A (ν, z + b • Pi.single ν 1)) -
      ((∑ a ∈ range l, A (μ, z + k • Pi.single ν 1 + a • Pi.single μ 1)) -
        ∑ a ∈ range l, A (μ, z + a • Pi.single μ 1)) := by
  have diff (F : (Fin d → ZMod n) → M) (u v : Fin d → ZMod n) (p q : ℕ) :
      ∑ i ∈ range p, ∑ j ∈ range q, (F (z + i • u + j • v + v) - F (z + i • u + j • v)) =
        (∑ i ∈ range p, F (z + q • v + i • u)) - ∑ i ∈ range p, F (z + i • u) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    have step (j : ℕ) : z + i • u + j • v + v = z + i • u + (j + 1) • v := by
      rw [succ_nsmul, add_assoc]
    simp only [step]
    rw [sum_range_sub (fun j ↦ F (z + i • u + j • v)), zero_smul, add_zero, add_right_comm z]
  simp only [bondCurvature_apply]
  conv_lhs =>
    arg 2
    ext
    rw [sum_sub_distrib]
  rw [sum_sub_distrib, sum_comm]
  congr 1
  · have swap (a b : ℕ) : z + a • Pi.single μ 1 + b • Pi.single ν 1 =
        z + b • Pi.single ν 1 + a • Pi.single μ 1 := add_right_comm _ _ _
    conv_lhs => simp only [swap]
    exact diff (fun x ↦ A (ν, x)) (Pi.single ν 1) (Pi.single μ 1) k l
  · exact diff (fun x ↦ A (μ, x)) (Pi.single μ 1) (Pi.single ν 1) l k

open RetainedUnit

variable {n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E]

/-- The forward differences on positive bonds give the circulation around the
plaquette in the order `μ, ν, -μ, -ν`. Currying the bond field gives the argument
order of `RetainedUnit.circG`. -/
theorem bondCurvature_eq_circG (A : Fin 4 × Site n → E) (μ ν : Fin 4) (x : Site n) :
    bondCurvature A μ ν x = circG (Function.curry A) μ ν x := by
  simp only [bondCurvature, circG, Function.curry, unit]
  abel

/-- Currying the real-linear bond gradient gives the site gradient of
Core `lem:unit-form-trivial`. -/
theorem curry_bondGradient_eq_grad [Module ℝ E] (φ : Site n → E) :
    Function.curry (bondGradient E φ) = grad φ := rfl

end CoreLean.WilsonLoop

namespace CoreLean.RetainedUnit

open WilsonLoop

variable {n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E]

/-- The four-dimensional form of `bondCurvature_eq_circG` (Core `lem:averaged-plaquettes`). -/
theorem circG_eq_bondCurvature (A : Fin 4 → Site n → E) :
    circG A = bondCurvature (Function.uncurry A) := by
  funext μ ν x
  exact (bondCurvature_eq_circG (Function.uncurry A) μ ν x).symm

/-- Exchanging directions reverses the circulation (Core `lem:axial-poincare`). -/
theorem circG_swap (A : Fin 4 → Site n → E) (μ ν : Fin 4) (x : Site n) :
    circG A ν μ x = -circG A μ ν x := by
  rw [circG_eq_bondCurvature, bondCurvature_swap _ μ ν]

@[simp]
theorem circG_zero : circG (0 : Fin 4 → Site n → E) = 0 :=
  (circG_eq_bondCurvature _).trans bondCurvature_zero

/-- The circulation commutes with the additive maps of the values, as `bondCurvature_comp`.
Upstream's `RetainedUnit.circG_flat` is the case of the map `flat` on matrices. -/
theorem circG_comp {F H : Type*} [NormedAddCommGroup F] [FunLike H E F] [AddMonoidHomClass H E F]
    (f : H) (A : Fin 4 → Site n → E) (μ ν : Fin 4) (x : Site n) :
    circG (fun σ z ↦ f (A σ z)) μ ν x = f (circG A μ ν x) := by
  simp only [circG_eq_bondCurvature]
  exact bondCurvature_comp f (Function.uncurry A) μ ν x

/-- Circulation is additive (Core `lem:box-gauges`(iii)). -/
@[simp]
theorem circG_add (A B : Fin 4 → Site n → E) :
    circG (A + B) = circG A + circG B := by
  simp only [circG_eq_bondCurvature]
  exact bondCurvature_add (Function.uncurry A) (Function.uncurry B)

/-- Circulation respects differences of forms (Core `lem:box-gauges`(iii)). -/
@[simp]
theorem circG_sub (A B : Fin 4 → Site n → E) :
    circG (A - B) = circG A - circG B := by
  simp only [circG_eq_bondCurvature]
  exact bondCurvature_sub (Function.uncurry A) (Function.uncurry B)

@[simp]
theorem circG_neg (A : Fin 4 → Site n → E) : circG (-A) = -circG A := by
  simpa only [zero_sub, circG_zero] using circG_sub 0 A

/-- A distributive scalar action commutes with circulation (Core `eq:pairing`). -/
@[simp]
theorem circG_smul {R : Type*} [DistribSMul R E] (a : R) (A : Fin 4 → Site n → E) :
    circG (a • A) = a • circG A := by
  funext μ ν x
  exact circG_comp (DistribSMul.toAddMonoidHom E a) A μ ν x

/-- The circulation of a gradient is zero (Core `lem:unit-form-trivial`). -/
@[simp]
theorem circG_grad (φ : Site n → E) : circG (grad φ) = 0 :=
  (circG_eq_bondCurvature _).trans (bondCurvature_fwdDiff φ)

/-- Stokes' theorem in the boundary orientation of `circG`. The norm is required by
`circG` itself. The underlying identity is `sum_bondCurvature_rectangle`. -/
theorem sum_circG_rectangle
    (B : Fin 4 → Site n → E) (μ ν : Fin 4) (z : Site n) (l k : ℕ) :
    ∑ a ∈ range l, ∑ b ∈ range k, circG B μ ν (z + a • unit n μ + b • unit n ν) =
      (∑ a ∈ range l, B μ (z + a • unit n μ)) +
      (∑ b ∈ range k, B ν (z + l • unit n μ + b • unit n ν)) -
      (∑ a ∈ range l, B μ (z + k • unit n ν + a • unit n μ)) -
      ∑ b ∈ range k, B ν (z + b • unit n ν) := by
  have h := sum_bondCurvature_rectangle (Function.uncurry B) μ ν z l k
  simp only [bondCurvature_eq_circG, Function.curry_uncurry, Function.uncurry_apply_pair] at h
  unfold unit
  rw [h]
  abel

end CoreLean.RetainedUnit
