module

public import CoreLean.WilsonLoop.Core.HessianPlaquetteVertex
public import CoreLean.WilsonLoop.ForMathlib.Tactic.PhaseRing
public import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
public import Mathlib.Order.Interval.Finset.Fin

/-!
# The vertex of first order of the level Hessian, plane by plane

Supplement `S-eq:vertex-symbols`, `S-lem:naive-continuum` ("Trigonometric polynomials"); Core
`def:hessian`.  The matrix `H(p', p)_ν` of the vertex of first order of the level Hessian at the
plane waves (`levelHessianVertexMatrix`) is a sum over the plaquettes `p_{μμ'}`, `μ < μ'`, and
over their bonds `k`, `l`, `m` with `dir_m = ν`, of `e^{ip'·(o_l - o_k)} e^{ip·(o_m - o_k)} c_{klm}`
into the entry `(dir_k, dir_l)`.  Here it is put in closed form.

The matrix of one plaquette (`plaqHessVertexMatrix`) vanishes unless `ν` is one of its two
directions, and does not depend on the orientation of the plaquette: if `μ ≠ μ'` it is the block
`B(ν, κ)` of the plane through `ν` and the other direction `κ` (`plaqHessVertexMatrix_of_ne`,
`plaqHessVertexMatrix_comm`), a matrix supported on the rows and columns `ν`, `κ`
(`plaqHessVertexBlock`): with `e(x) = e^{ix}`,

* `B_νν = cos((p' + p)_κ) - cos p'_κ`,
* `B_νκ = ½ (1 + e(p'_ν)) (1 + e(p_κ)) (1 - e(-(p' + p)_κ)) - (1 - e(-p'_κ))`,
* `B_κν = -½ ((1 + e(p'_κ)) (e(p_κ) - 1) - e(-(p' + p)_ν) (e(p'_κ) - 1) (e(p_κ) + 1))`,
* `B_κκ = -½ (1 + e(p_κ)) (e(p'_ν) - e(-(p' + p)_ν))`.

Hence `H(p', p)_ν = ∑_{κ ≠ ν} B(ν, κ)` (`levelHessianVertexMatrix_eq_sum_plaqHessVertexBlock`):
the diagonal entry `ν` is a sum over the planes through `ν`, every other entry comes from one
plane (`sum_erase_plaqHessVertexBlock_apply_self_self` and the lemmas after it).

## Main definitions

* `plaqOffsetPhase x μ μ'`: the phases `⟨x, o_k⟩` of the offsets of the bonds of a plaquette.
* `plaqHessVertexMatrix μ μ' p' p ν`: the matrix of the vertex of first order of the level Hessian
  on the plaquettes `p_{μμ'}`.
* `plaqHessVertexBlock ν κ p' p`: its closed form, the block of the plane `(ν, κ)`.

## Main statements

* `plaqHessVertexMatrix_of_ne`: the closed form of the vertex of a plaquette.
* `levelHessianVertexMatrix_eq_sum_plaqHessVertexBlock`: `H(p', p)_ν = ∑_{κ ≠ ν} B(ν, κ)`.

## Implementation notes

The closed form is proved coefficient by coefficient of the matrix units (`match_scalars`), with
the values of the signs `c_{klm}` (`plaqHessDerivCoeff`) computed by `norm_num` and the identities
of Laurent polynomials in the phases decided by `phase_ring`.  The block was found with a computer
algebra system from a transcription of the stencil, before the closed form was proved.

## References

* Supplement `S-eq:vertex-symbols`, `S-lem:naive-continuum`.
* Core `def:hessian`.
-/

@[expose] public section

open Matrix

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The bonds of a plaquette -/

section Bonds

/-- The phases `⟨x, o_k⟩ = (0, x_μ, x_μ', 0)_k` of the offsets of the bonds of the plaquette
`p_{μμ'}` (`plaqOffset`). -/
def plaqOffsetPhase (x : Fin 4 → ℝ) (μ μ' : Fin 4) : Fin 4 → ℝ :=
  ![0, x μ, x μ', 0]

@[simp]
theorem plaqOffsetPhase_zero (x : Fin 4 → ℝ) (μ μ' : Fin 4) : plaqOffsetPhase x μ μ' 0 = 0 :=
  rfl

@[simp]
theorem plaqOffsetPhase_one (x : Fin 4 → ℝ) (μ μ' : Fin 4) :
    plaqOffsetPhase x μ μ' 1 = x μ :=
  rfl

@[simp]
theorem plaqOffsetPhase_two (x : Fin 4 → ℝ) (μ μ' : Fin 4) :
    plaqOffsetPhase x μ μ' 2 = x μ' :=
  rfl

@[simp]
theorem plaqOffsetPhase_three (x : Fin 4 → ℝ) (μ μ' : Fin 4) :
    plaqOffsetPhase x μ μ' 3 = 0 :=
  rfl

/-- **The phase of the offset of a bond of a plaquette**: `⟨x, o_k⟩ = (0, x_μ, x_μ', 0)_k`. -/
theorem sum_mul_plaqOffset (x : Fin 4 → ℝ) (μ μ' k : Fin 4) :
    ∑ i, x i * (plaqOffset μ μ' k i : ℝ) = plaqOffsetPhase x μ μ' k := by
  fin_cases k <;> simp [Pi.single_apply]

/-- The phase of the shift of the stencil of the Hessian: `⟨x, o_l - o_k⟩`. -/
theorem sum_mul_levelHessianShift (x : Fin 4 → ℝ) (μ μ' k l : Fin 4) :
    ∑ i, x i * (levelHessianShift (μ, μ', k, l) i : ℝ) =
      plaqOffsetPhase x μ μ' l - plaqOffsetPhase x μ μ' k := by
  simp only [levelHessianShift, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib,
    sum_mul_plaqOffset]

/-- The phase of the offset of a slot of the stencil of the Hessian: `⟨x, o_m - o_k⟩`. -/
theorem sum_mul_levelHessianSlotOffset (x : Fin 4 → ℝ) (μ μ' k m : Fin 4) :
    ∑ i, x i * (levelHessianSlotOffset (μ, μ', k, m) i : ℝ) =
      plaqOffsetPhase x μ μ' m - plaqOffsetPhase x μ μ' k :=
  sum_mul_levelHessianShift x μ μ' k m

end Bonds

/-! ### The vertex of a plaquette -/

section Block

variable {ι : Type*} [DecidableEq ι]

/-- **The vertex of first order of the level Hessian on the plaquettes of a plane** (Supplement
`S-eq:vertex-symbols`; Core `def:hessian`): the block `B(ν, κ)` of the plane `(ν, κ)`, for the
background in the direction `ν`, supported on the rows and columns `ν`, `κ`; with `e(x) = e^{ix}`,

* `B_νν = cos((p' + p)_κ) - cos p'_κ`,
* `B_νκ = ½ (1 + e(p'_ν)) (1 + e(p_κ)) (1 - e(-(p' + p)_κ)) - (1 - e(-p'_κ))`,
* `B_κν = -½ ((1 + e(p'_κ)) (e(p_κ) - 1) - e(-(p' + p)_ν) (e(p'_κ) - 1) (e(p_κ) + 1))`,
* `B_κκ = -½ (1 + e(p_κ)) (e(p'_ν) - e(-(p' + p)_ν))`.

It is the closed form of the vertex of the plaquettes `p_{νκ}` and `p_{κν}`
(`plaqHessVertexMatrix_of_ne`). -/
def plaqHessVertexBlock (ν κ : ι) (p' p : EuclideanSpace ℝ ι) : Matrix ι ι ℂ :=
  ((Real.cos (p' κ + p κ) - Real.cos (p' κ) : ℝ) : ℂ) • Matrix.single ν ν 1 +
    ((1 + Complex.exp (Complex.I * p' ν)) * (1 + Complex.exp (Complex.I * p κ)) *
        (1 - Complex.exp (-(Complex.I * (p' κ + p κ)))) / 2 -
      (1 - Complex.exp (-(Complex.I * p' κ)))) • Matrix.single ν κ 1 +
    (-((1 + Complex.exp (Complex.I * p' κ)) * (Complex.exp (Complex.I * p κ) - 1) -
        Complex.exp (-(Complex.I * (p' ν + p ν))) * (Complex.exp (Complex.I * p' κ) - 1) *
          (Complex.exp (Complex.I * p κ) + 1)) / 2) • Matrix.single κ ν 1 +
    (-((1 + Complex.exp (Complex.I * p κ)) *
        (Complex.exp (Complex.I * p' ν) - Complex.exp (-(Complex.I * (p' ν + p ν))))) / 2) •
      Matrix.single κ κ 1

section Entries

variable {ν κ : ι} (h : ν ≠ κ) (p' p : EuclideanSpace ℝ ι)
include h

/-- The entry `(ν, ν)` of the block of the plane `(ν, κ)`. -/
theorem plaqHessVertexBlock_apply_self_self :
    plaqHessVertexBlock ν κ p' p ν ν = ((Real.cos (p' κ + p κ) - Real.cos (p' κ) : ℝ) : ℂ) := by
  simp [plaqHessVertexBlock, h.symm]

/-- The entry `(ν, κ)` of the block of the plane `(ν, κ)`. -/
theorem plaqHessVertexBlock_apply_self_right :
    plaqHessVertexBlock ν κ p' p ν κ =
      (1 + Complex.exp (Complex.I * p' ν)) * (1 + Complex.exp (Complex.I * p κ)) *
          (1 - Complex.exp (-(Complex.I * (p' κ + p κ)))) / 2 -
        (1 - Complex.exp (-(Complex.I * p' κ))) := by
  simp [plaqHessVertexBlock, h, h.symm]

/-- The entry `(κ, ν)` of the block of the plane `(ν, κ)`. -/
theorem plaqHessVertexBlock_apply_right_self :
    plaqHessVertexBlock ν κ p' p κ ν =
      -((1 + Complex.exp (Complex.I * p' κ)) * (Complex.exp (Complex.I * p κ) - 1) -
        Complex.exp (-(Complex.I * (p' ν + p ν))) * (Complex.exp (Complex.I * p' κ) - 1) *
          (Complex.exp (Complex.I * p κ) + 1)) / 2 := by
  simp [plaqHessVertexBlock, h, h.symm]

/-- The entry `(κ, κ)` of the block of the plane `(ν, κ)`. -/
theorem plaqHessVertexBlock_apply_right_right :
    plaqHessVertexBlock ν κ p' p κ κ =
      -((1 + Complex.exp (Complex.I * p κ)) *
        (Complex.exp (Complex.I * p' ν) - Complex.exp (-(Complex.I * (p' ν + p ν))))) / 2 := by
  simp [plaqHessVertexBlock, h]

omit h in
/-- The block of the plane `(ν, κ)` vanishes off the rows and columns `ν`, `κ`. -/
theorem plaqHessVertexBlock_apply_eq_zero {ρ σ : ι} (hρσ : (ρ ≠ ν ∧ ρ ≠ κ) ∨ (σ ≠ ν ∧ σ ≠ κ)) :
    plaqHessVertexBlock ν κ p' p ρ σ = 0 := by
  rcases hρσ with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    simp [plaqHessVertexBlock, Ne.symm h₁, Ne.symm h₂]

end Entries

variable [Fintype ι] (ν : ι) (p' p : EuclideanSpace ℝ ι)

/-- The diagonal entry `ν` of the sum of the blocks of the planes through `ν`. -/
theorem sum_erase_plaqHessVertexBlock_apply_self_self :
    (∑ κ ∈ Finset.univ.erase ν, plaqHessVertexBlock ν κ p' p) ν ν =
      ∑ κ ∈ Finset.univ.erase ν, ((Real.cos (p' κ + p κ) - Real.cos (p' κ) : ℝ) : ℂ) := by
  rw [Matrix.sum_apply]
  exact Finset.sum_congr rfl fun κ hκ ↦
    plaqHessVertexBlock_apply_self_self (Finset.ne_of_mem_erase hκ).symm p' p

/-- The entry `(ν, σ)`, `σ ≠ ν`, of the sum of the blocks of the planes through `ν` is that of
the plane `(ν, σ)`. -/
theorem sum_erase_plaqHessVertexBlock_apply_self_of_ne {σ : ι} (hσ : σ ≠ ν) :
    (∑ κ ∈ Finset.univ.erase ν, plaqHessVertexBlock ν κ p' p) ν σ =
      plaqHessVertexBlock ν σ p' p ν σ := by
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_single_of_mem σ (Finset.mem_erase.2 ⟨hσ, Finset.mem_univ _⟩)
    fun κ _ hκ ↦ plaqHessVertexBlock_apply_eq_zero p' p (.inr ⟨hσ, hκ.symm⟩)

/-- The entry `(ρ, ν)`, `ρ ≠ ν`, of the sum of the blocks of the planes through `ν` is that of
the plane `(ν, ρ)`. -/
theorem sum_erase_plaqHessVertexBlock_apply_of_ne_self {ρ : ι} (hρ : ρ ≠ ν) :
    (∑ κ ∈ Finset.univ.erase ν, plaqHessVertexBlock ν κ p' p) ρ ν =
      plaqHessVertexBlock ν ρ p' p ρ ν := by
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_single_of_mem ρ (Finset.mem_erase.2 ⟨hρ, Finset.mem_univ _⟩)
    fun κ _ hκ ↦ plaqHessVertexBlock_apply_eq_zero p' p (.inl ⟨hρ, hκ.symm⟩)

/-- The entries `(ρ, σ)`, `ρ, σ ≠ ν`, of the sum of the blocks of the planes through `ν`: those
of the plane `(ν, ρ)` on the diagonal, `0` off it. -/
theorem sum_erase_plaqHessVertexBlock_apply_of_ne_of_ne {ρ σ : ι} (hρ : ρ ≠ ν) (hσ : σ ≠ ν) :
    (∑ κ ∈ Finset.univ.erase ν, plaqHessVertexBlock ν κ p' p) ρ σ =
      if ρ = σ then plaqHessVertexBlock ν ρ p' p ρ ρ else 0 := by
  rw [Matrix.sum_apply]
  split_ifs with h
  · subst h
    exact Finset.sum_eq_single_of_mem ρ (Finset.mem_erase.2 ⟨hρ, Finset.mem_univ _⟩)
      fun κ _ hκ ↦ plaqHessVertexBlock_apply_eq_zero p' p (.inl ⟨hρ, hκ.symm⟩)
  · refine Finset.sum_eq_zero fun κ _ ↦ plaqHessVertexBlock_apply_eq_zero p' p ?_
    by_cases hκ : ρ = κ
    · exact .inr ⟨hσ, fun h' ↦ h (hκ.trans h'.symm)⟩
    · exact .inl ⟨hρ, hκ⟩

end Block

/-! ### The vertex of the level Hessian -/

section Vertex

/-- **The matrix of the vertex of first order of the level Hessian on the plaquettes `p_{μμ'}`**
(Supplement `S-eq:vertex-symbols`; Core `def:hessian`): the summand of `levelHessianVertexMatrix`
of the plaquettes `p_{μμ'}`, the sum over their bonds `k`, `l`, `m` with `dir_m = ν` of
`e^{ip'·(o_l - o_k)} e^{ip·(o_m - o_k)} c_{klm}` into the entry `(dir_k, dir_l)`. -/
def plaqHessVertexMatrix (μ μ' : Fin 4) (p' p : EuclideanSpace ℝ (Fin 4)) (ν : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun ρ σ ↦ ∑ k, ∑ l, ∑ m,
    if plaqDir μ μ' k = ρ ∧ plaqDir μ μ' l = σ ∧ plaqDir μ μ' m = ν then
      Complex.exp (Complex.I * ∑ i, (p' i * levelHessianShift (μ, μ', k, l) i : ℝ)) *
        Complex.exp (Complex.I * ∑ i, (p i * levelHessianSlotOffset (μ, μ', k, m) i : ℝ)) *
          (plaqHessDerivCoeff k l m : ℂ) else 0

/-- The matrix of the vertex of the plaquettes `p_{μμ'}` as a combination of matrix units, with
the phases of the offsets of the bonds in closed form (`plaqOffsetPhase`). -/
theorem plaqHessVertexMatrix_eq_sum_smul_single (μ μ' : Fin 4) (p' p : EuclideanSpace ℝ (Fin 4))
    (ν : Fin 4) :
    plaqHessVertexMatrix μ μ' p' p ν = ∑ k, ∑ l, (∑ m, if plaqDir μ μ' m = ν then
      Complex.exp (Complex.I *
          ((plaqOffsetPhase p' μ μ' l - plaqOffsetPhase p' μ μ' k : ℝ) : ℂ)) *
        Complex.exp (Complex.I *
          ((plaqOffsetPhase p μ μ' m - plaqOffsetPhase p μ μ' k : ℝ) : ℂ)) *
          (plaqHessDerivCoeff k l m : ℂ) else 0) •
      Matrix.single (plaqDir μ μ' k) (plaqDir μ μ' l) 1 := by
  ext ρ σ
  simp only [plaqHessVertexMatrix, of_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_irrel,
    Finset.sum_const_zero, sum_mul_levelHessianShift, sum_mul_levelHessianSlotOffset]

/-- **The closed form of the vertex of first order of the level Hessian on a plaquette**
(Supplement `S-eq:vertex-symbols`, `S-lem:naive-continuum`; Core `def:hessian`): for `μ ≠ μ'`,
the matrix of the plaquettes `p_{μμ'}` is the block `B(μ, μ')` of their plane if the background is
in the direction `μ`, the block `B(μ', μ)` if it is in the direction `μ'`, and `0` otherwise
(`plaqHessVertexBlock`). -/
theorem plaqHessVertexMatrix_of_ne {μ μ' : Fin 4} (h : μ ≠ μ') (p' p : EuclideanSpace ℝ (Fin 4))
    (ν : Fin 4) :
    plaqHessVertexMatrix μ μ' p' p ν =
      (if μ = ν then plaqHessVertexBlock μ μ' p' p else 0) +
        if μ' = ν then plaqHessVertexBlock μ' μ p' p else 0 := by
  rw [plaqHessVertexMatrix_eq_sum_smul_single]
  by_cases h₀ : μ = ν ∨ μ' = ν
  · rcases h₀ with rfl | rfl <;>
      simp only [Fin.sum_univ_four, plaqDir_zero, plaqDir_one, plaqDir_two, plaqDir_three,
        ite_true, h, h.symm, ite_false, add_zero, zero_add, plaqHessVertexBlock] <;>
      match_scalars <;>
    · simp only [plaqHessDerivCoeff, plaqOrientation, plaqTransportSign, plaqPairSign, plaqPairs]
      norm_num
      phase_ring
  · rw [not_or] at h₀
    simp [h₀.1, h₀.2, Fin.sum_univ_four]

/-- **The vertex of the plaquettes does not depend on their orientation**: the matrices of
`p_{μμ'}` and `p_{μ'μ}` agree. -/
theorem plaqHessVertexMatrix_comm {μ μ' : Fin 4} (h : μ ≠ μ') (p' p : EuclideanSpace ℝ (Fin 4))
    (ν : Fin 4) : plaqHessVertexMatrix μ μ' p' p ν = plaqHessVertexMatrix μ' μ p' p ν := by
  rw [plaqHessVertexMatrix_of_ne h, plaqHessVertexMatrix_of_ne h.symm, add_comm]

/-- The vertex of the level Hessian is the sum of those of the plaquettes `p_{μμ'}`, `μ < μ'`. -/
theorem levelHessianVertexMatrix_eq_sum_plaqHessVertexMatrix (p' p : EuclideanSpace ℝ (Fin 4))
    (ν : Fin 4) :
    levelHessianVertexMatrix p' p ν =
      ∑ μ, ∑ μ' ∈ Finset.Ioi μ, plaqHessVertexMatrix μ μ' p' p ν := by
  ext ρ σ
  simp only [levelHessianVertexMatrix, plaqHessVertexMatrix, of_apply, Matrix.sum_apply,
    ← Finset.sum_filter, Finset.filter_lt_eq_Ioi]

/-- **The vertex of first order of the level Hessian, plane by plane** (Supplement
`S-eq:vertex-symbols`, `S-lem:naive-continuum`; Core `def:hessian`): the matrix of the vertex of
the background in the direction `ν` is the sum of the blocks of the planes through `ν`,
`H(p', p)_ν = ∑_{κ ≠ ν} B(ν, κ)`: by the closed form of the plaquettes
(`plaqHessVertexMatrix_of_ne`), a sum over the pairs `μ < μ'` of the terms through `ν`
(`Finset.sum_sum_Ioi_add_eq_sum_sum_off_diag`). -/
theorem levelHessianVertexMatrix_eq_sum_plaqHessVertexBlock (p' p : EuclideanSpace ℝ (Fin 4))
    (ν : Fin 4) :
    levelHessianVertexMatrix p' p ν =
      ∑ κ ∈ Finset.univ.erase ν, plaqHessVertexBlock ν κ p' p := by
  rw [levelHessianVertexMatrix_eq_sum_plaqHessVertexMatrix]
  rw [Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun μ' hμ' ↦
    plaqHessVertexMatrix_of_ne (Finset.mem_Ioi.1 hμ').ne p' p ν,
    Finset.sum_sum_Ioi_add_eq_sum_sum_off_diag
      (fun μ' μ ↦ if μ = ν then plaqHessVertexBlock μ μ' p' p else 0)]
  simp [Finset.sum_ite_irrel, ← Finset.filter_ne', Finset.compl_eq_univ_sdiff,
    Finset.sdiff_singleton_eq_erase]

end Vertex

end CoreLean.WilsonLoop
