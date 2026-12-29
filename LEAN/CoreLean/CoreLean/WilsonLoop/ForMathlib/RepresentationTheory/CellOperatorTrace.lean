module

public import Mathlib.LinearAlgebra.Trace
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochKernel

/-!
# The trace of a cell operator, and cell operators of a matrix and an operator

The trace of the cell operator with the kernel `κ` (`Representation.cellOperator`) is the sum of
the traces of the diagonal blocks `κ d d` (`Representation.trace_cellOperator`).  A matrix `M` on
the cells and an operator `T` give the cell operator `(M ⊗ T)(v)(b) = Σ_a M_{b a} T(v a)`, which
composes as `(M ⊗ T)(M' ⊗ S) = (M M') ⊗ (T S)`
(`Representation.cellOperator_smul_comp`) and has the trace `Tr(M ⊗ T) = Tr M · Tr T`
(`Representation.trace_cellOperator_smul`).  The vertex symbols of the families of `1`-forms are
of this form, `M` acting on the components and `T = ⁅X, ·⁆` on the Lie algebra, so that the fibre
traces of the one-loop bubbles split into a trace over the components and a trace over the Lie
algebra.

## Main statements

* `Representation.trace_cellOperator`: `Tr (cellOperator κ) = Σ_d Tr (κ d d)`.
* `Representation.cellOperator_smul_comp`: `(M ⊗ T)(M' ⊗ S) = (M M') ⊗ (T S)`.
* `Representation.trace_cellOperator_smul`: `Tr (M ⊗ T) = Tr M · Tr T`.
* `Representation.cellOperator_smul_comp_fst`, `Representation.trace_cellOperator_smul_fst`: the
  same on the cells with components `ι × Unit`, with matrices on the components.

## Implementation notes

Goes with the Bloch fibres of `BlochFibre.lean` (the fundamental charts
`AddAction.FundamentalChart` of a free action and the Bloch waves); with them, a Mathlib
candidate for a new file in `Mathlib/RepresentationTheory/`.
-/

@[expose] public section

namespace Representation

variable {k V W U : Type*} [CommRing k] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] [AddCommGroup U] [Module k U]

/-- **The trace of a cell operator** is the sum of the traces of the diagonal blocks of its
kernel: `Tr (cellOperator κ) = Σ_d Tr (κ d d)`. -/
theorem trace_cellOperator {D : Type*} [Fintype D] [Module.Free k V] [Module.Finite k V]
    (κ : D → D → V →ₗ[k] V) :
    LinearMap.trace k (D → V) (cellOperator κ) = ∑ d, LinearMap.trace k V (κ d d) := by
  classical
  have h : cellOperator κ = ∑ d', ∑ d,
      LinearMap.single k (fun _ ↦ V) d' ∘ₗ κ d' d ∘ₗ LinearMap.proj d := by
    refine LinearMap.ext fun v ↦ funext fun d' ↦ ?_
    simp [Pi.single_apply]
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun d' _ ↦ ?_
  rw [map_sum, Finset.sum_eq_single d' (fun d _ hd ↦ ?_) (by simp)]
  · rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc, LinearMap.proj_comp_single_same,
      LinearMap.comp_id]
  · rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc,
      LinearMap.proj_comp_single_ne k (fun _ ↦ V) d d' hd, LinearMap.comp_zero, map_zero]

/-- **Cell operators of a matrix and an operator compose as the products**: with the kernels
`M_{d'' d'} T` and `M'_{d' d} S`, `(M ⊗ T)(M' ⊗ S) = (M M') ⊗ (T S)`. -/
theorem cellOperator_smul_comp {D D' D'' : Type*} [Fintype D] [Fintype D']
    (M : Matrix D'' D' k) (M' : Matrix D' D k) (T : W →ₗ[k] U) (S : V →ₗ[k] W) :
    (cellOperator fun d'' d' ↦ M d'' d' • T) ∘ₗ (cellOperator fun d' d ↦ M' d' d • S) =
      cellOperator fun d'' d ↦ (M * M') d'' d • (T ∘ₗ S) := by
  rw [cellOperator_comp]
  congr 1
  funext d'' d
  simp only [LinearMap.comp_smul, LinearMap.smul_comp, smul_smul, Matrix.mul_apply,
    Finset.sum_smul, mul_comm]

/-- `cellOperator_smul_comp` on the cells with components `ι × Unit`, with matrices on the
components; with `T = S = id` this is `cellOperator_smul_id_comp`. -/
theorem cellOperator_smul_comp_fst {ι ι' ι'' : Type*} [Fintype ι] [Fintype ι']
    (M : Matrix ι'' ι' k) (M' : Matrix ι' ι k) (T : W →ₗ[k] U) (S : V →ₗ[k] W) :
    (cellOperator fun (b : ι'' × Unit) (a : ι' × Unit) ↦ M b.1 a.1 • T) ∘ₗ
        (cellOperator fun (b : ι' × Unit) (a : ι × Unit) ↦ M' b.1 a.1 • S) =
      cellOperator fun (b : ι'' × Unit) (a : ι × Unit) ↦ (M * M') b.1 a.1 • (T ∘ₗ S) := by
  refine (cellOperator_smul_comp (M.submatrix Prod.fst Prod.fst)
    (M'.submatrix Prod.fst Prod.fst) T S).trans ?_
  congr 1
  funext b a
  simp [Matrix.mul_apply, Fintype.sum_prod_type]

/-- **The trace of the cell operator of a matrix and an operator** is the product of the traces:
`Tr (M ⊗ T) = Tr M · Tr T` (`trace_cellOperator`). -/
theorem trace_cellOperator_smul {D : Type*} [Fintype D] [Module.Free k V] [Module.Finite k V]
    (M : Matrix D D k) (T : V →ₗ[k] V) :
    LinearMap.trace k (D → V) (cellOperator fun d' d ↦ M d' d • T) =
      M.trace * LinearMap.trace k V T := by
  simp [trace_cellOperator, Matrix.trace, Finset.sum_mul]

/-- `trace_cellOperator_smul` on the cells with components `ι × Unit`. -/
theorem trace_cellOperator_smul_fst {ι : Type*} [Fintype ι] [Module.Free k V]
    [Module.Finite k V] (M : Matrix ι ι k) (T : V →ₗ[k] V) :
    LinearMap.trace k (ι × Unit → V)
        (cellOperator fun (b a : ι × Unit) ↦ M b.1 a.1 • T) =
      M.trace * LinearMap.trace k V T := by
  refine (trace_cellOperator_smul (M.submatrix Prod.fst Prod.fst) T).trans ?_
  simp [Matrix.trace, Fintype.sum_prod_type]

end Representation
