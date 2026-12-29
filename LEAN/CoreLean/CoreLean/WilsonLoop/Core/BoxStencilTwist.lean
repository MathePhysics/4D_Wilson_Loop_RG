module

public import CoreLean.WilsonLoop.Core.BoxStencilSymbol
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.PiLpColumn
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormCell

/-!
# The symbols of stencils on boxes, on the periodic parts of the Bloch fields

The symbol of a stencil `Σ_r A(r) f(· + v_r)` on the boxes `{0, …, s - 1}^d`
(`Core/BoxStencilSymbol.lean`) has a phase only where a shift leaves the box. As a function of the
momentum it therefore varies at the scale of the box, however small the shifts are. On the periodic
parts `e^{-i⟨p, x⟩} A(x)` of the Bloch fields, with the positions `x = t / s` of the points `t` of
the box (`phaseTwist`, `boxPosition`), the entry of every shift `v_r` has the phase
`e^{i⟨p, v_r⟩/s}` (`phaseTwist_cellL_boxStencilSymbol`): the derivative in `p` is smaller than the
symbol by the ratio of the range of the stencil and the side of the box. The test of Schur bounds
the two in the `ℓ²` norms of the cells, uniformly in the side `s` (`norm_cellL_boxStencilSymbol_le`,
`norm_fderiv_phaseTwist_boxStencilSymbol_le`).

## Main definitions

* `positionDual x`: the functional `p ↦ Σ_μ p_μ x_μ` of the momentum.
* `boxPosition s t`: that of the position `t / s` of a point of the box, in the units of the box.

## Main statements

* `cellL_boxStencilSymbol`: the symbol is a sum of phases (`phaseSum`).
* `phaseTwist_cellL_boxStencilSymbol`: on the periodic parts the phase of a term is that of its
  shift.
* `norm_cellL_boxStencilSymbol_le`, `norm_fderiv_phaseTwist_boxStencilSymbol_le`: the bounds.

## References

* Supplement `S-sec:symbols` ("Symbols"), the proof of `S-prop:current-terms` (d) ("bounded with
  bounded `q`-derivatives uniformly in `k`").
-/

@[expose] public section

open Finset
open scoped RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

variable {d : ℕ}

/-! ### The positions -/

/-- **The functional `p ↦ Σ_μ p_μ x_μ`** of the momentum for a position `x`. -/
def positionDual (x : Fin d → ℝ) : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
  innerSL ℝ (WithLp.toLp 2 x)

theorem positionDual_apply (x : Fin d → ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    positionDual x p = ∑ μ, p μ * x μ := by
  simp [positionDual, PiLp.inner_apply]

theorem positionDual_add (x y : Fin d → ℝ) :
    positionDual (x + y) = positionDual x + positionDual y :=
  map_add (innerSL ℝ) (WithLp.toLp 2 x) (WithLp.toLp 2 y)

@[simp]
theorem norm_positionDual (x : Fin d → ℝ) : ‖positionDual x‖ = ‖WithLp.toLp 2 x‖ :=
  innerSL_apply_norm ℝ _

/-- A position whose coordinates are at most `r` in absolute value has a functional of norm at most
`√d r`. -/
theorem norm_positionDual_le {x : Fin d → ℝ} {r : ℝ} (hr : 0 ≤ r) (h : ∀ μ, |x μ| ≤ r) :
    ‖positionDual x‖ ≤ √d * r := by
  rw [norm_positionDual, EuclideanSpace.norm_eq, ← Real.sqrt_sq hr,
    ← Real.sqrt_mul' _ (sq_nonneg r)]
  refine Real.sqrt_le_sqrt ((sum_le_sum fun μ _ ↦ ?_).trans_eq (b := ∑ _ : Fin d, r ^ 2) (by simp))
  simpa using sq_le_sq' (abs_le.1 (h μ)).1 (abs_le.1 (h μ)).2

/-- The functional of a shift of range `ρ` in the units of a box of side `s`. -/
theorem norm_positionDual_div_le {x : Fin d → ℤ} {ρ : ℝ} {s : ℕ} (hρ : 0 ≤ ρ)
    (h : ∀ μ, |(x μ : ℝ)| ≤ ρ) : ‖positionDual fun μ ↦ (x μ : ℝ) / s‖ ≤ √d * (ρ / s) := by
  refine norm_positionDual_le (by positivity) fun μ ↦ ?_
  rw [abs_div, Nat.abs_cast]
  gcongr
  exact h μ

/-- **The position `t / s` of a point `t` of the box** `{0, …, s - 1}^d`, in the units of the box,
as a functional of the momentum. -/
def boxPosition (s : ℕ) (t : Fin d → Fin s) : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
  positionDual fun μ ↦ (t μ : ℝ) / s

theorem norm_boxPosition_le (s : ℕ) (t : Fin d → Fin s) : ‖boxPosition s t‖ ≤ √d := by
  refine (norm_positionDual_le zero_le_one fun μ ↦ ?_).trans_eq (mul_one _)
  have h := (t μ).isLt
  rw [abs_of_nonneg (by positivity), div_le_one (by exact_mod_cast (Nat.zero_le _).trans_lt h)]
  exact_mod_cast h.le

/-! ### The symbol as a sum of phases -/

variable {R ι ι' D' E F V W : Type*} [Fintype R] [Fintype ι] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (e : RealForm E V) (f : RealForm F W)
  {s : ℕ} [NeZero s] {pr : D' → ι'} {y : D' → Fin d → ℤ} {v : R → Fin d → ℤ}
  {A : R → ι' → ι → V →ₗ[ℂ] W}

/-- The entries of the terms of a stencil on the box: the term `r` reads the point `y_b + v_r` at
its position in the box. -/
def boxStencilEntry (s : ℕ) [NeZero s] (pr : D' → ι') (y : D' → Fin d → ℤ) (v : R → Fin d → ℤ)
    (A : R → ι' → ι → V →ₗ[ℂ] W) (r : R) (b : D') (a : ι × (Fin d → Fin s)) :
    e.WithInner →L[ℂ] f.WithInner :=
  if a.2 = boxMod s (y b + v r) then e.valueL f (A r (pr b) a.1) else 0

/-- **The symbol of a stencil on boxes is a sum of phases**, those of the boxes which the shifts
reach. -/
theorem cellL_boxStencilSymbol [Fintype D'] (p : EuclideanSpace ℝ (Fin d)) :
    e.cellL f (boxStencilSymbol s pr y v A p) =
      phaseSum (fun r b _ ↦ positionDual fun μ ↦ (boxDiv s (y b + v r) μ : ℝ))
        (boxStencilEntry e f s pr y v A) p := by
  refine ContinuousLinearMap.ext fun g ↦ PiLp.ext fun b ↦ ?_
  rw [phaseSum_apply, RealForm.cellL_apply, RealForm.cellEquiv_apply, boxStencilSymbol_apply,
    map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single_of_mem (boxMod s (y b + v r)) (mem_univ _) fun t _ ht ↦ by
    simp [boxStencilEntry, ht]]
  rw [boxStencilEntry, ite_eq_left rfl, positionDual_apply, map_smul]
  rfl

variable {c : Fin d → ℤ} {x : D' → StrongDual ℝ (EuclideanSpace ℝ (Fin d))}

/-- **On the periodic parts of the fields the phase of a term of a stencil is that of its shift**:
with the positions `t / s` of the points of the box and `(y_b - c) / s` of the targets, the term `r`
has the phase `e^{i⟨p, v_r + c⟩/s}`. -/
theorem phaseTwist_cellL_boxStencilSymbol [Fintype D']
    (hx : ∀ b, x b = positionDual fun μ ↦ ((y b μ - c μ : ℤ) : ℝ) / s) :
    phaseTwist x (fun a : ι × (Fin d → Fin s) ↦ boxPosition s a.2)
        (fun p ↦ e.cellL f (boxStencilSymbol s pr y v A p)) =
      phaseSum (fun r _ _ ↦ positionDual fun μ ↦ ((v r μ + c μ : ℤ) : ℝ) / s)
        (boxStencilEntry e f s pr y v A) := by
  rw [funext (cellL_boxStencilSymbol e f), phaseTwist_phaseSum]
  refine phaseSum_congr fun r b a h ↦ ?_
  have ha : a.2 = boxMod s (y b + v r) := by
    by_contra hne
    exact h (ite_eq_right hne)
  refine ContinuousLinearMap.ext fun p ↦ ?_
  rw [sub_apply, add_apply, hx, boxPosition,
    positionDual_apply, positionDual_apply, positionDual_apply, positionDual_apply,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hs : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne s)
  have hm : (s : ℝ) * boxDiv s (y b + v r) μ + (a.2 μ : ℕ) = y b μ + v r μ := by
    rw [ha]
    exact_mod_cast mul_boxDiv_add_boxMod (s := s) (y b + v r) μ
  field_simp
  push_cast
  linear_combination p μ * hm

/-- The symbol of a stencil on boxes is a differentiable function of the momentum, for all the
positions of the points. -/
theorem differentiable_phaseTwist_cellL_boxStencilSymbol [Fintype D']
    (x' : ι × (Fin d → Fin s) → StrongDual ℝ (EuclideanSpace ℝ (Fin d))) :
    Differentiable ℝ (phaseTwist x x' fun p ↦ e.cellL f (boxStencilSymbol s pr y v A p)) := by
  simp only [cellL_boxStencilSymbol]
  exact fun p ↦ (differentiable_phaseSum p).phaseTwist

/-! ### The bounds -/

variable {M N : ℝ}

theorem sum_norm_boxStencilEntry_row (b : D') :
    ∑ a, ∑ r, ‖boxStencilEntry e f s pr y v A r b a‖ =
      ∑ r, ∑ i, ‖e.valueL f (A r (pr b) i)‖ := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single_of_mem (boxMod s (y b + v r)) (mem_univ _) fun t _ ht ↦ by
    simp [boxStencilEntry, ht], boxStencilEntry, ite_eq_left rfl]

/-- **The bound of the symbol of a stencil on boxes** in the `ℓ²` norms of the cells, by the test of
Schur. -/
theorem norm_cellL_boxStencilSymbol_le [Fintype D'] (hM0 : 0 ≤ M)
    (hM : ∀ b, ∑ r, ∑ i, ‖e.valueL f (A r (pr b) i)‖ ≤ M)
    (hN : ∀ a, ∑ b, ∑ r, ‖boxStencilEntry e f s pr y v A r b a‖ ≤ N)
    (p : EuclideanSpace ℝ (Fin d)) :
    ‖e.cellL f (boxStencilSymbol s pr y v A p)‖ ≤ √(M * N) := by
  rw [cellL_boxStencilSymbol]
  exact norm_phaseSum_le hM0 (fun b ↦ (sum_norm_boxStencilEntry_row e f b).trans_le (hM b)) hN

/-- **The bound of the derivative of the symbol of a stencil on boxes, on the periodic parts of the
fields**: it is smaller than the bound of the symbol by the range `ρ` of the stencil over the side
`s` of the box. -/
theorem norm_fderiv_phaseTwist_boxStencilSymbol_le [Fintype D'] {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hv : ∀ r μ, |((v r μ + c μ : ℤ) : ℝ)| ≤ ρ) (hM0 : 0 ≤ M)
    (hx : ∀ b, x b = positionDual fun μ ↦ ((y b μ - c μ : ℤ) : ℝ) / s)
    (hM : ∀ b, ∑ r, ∑ i, ‖e.valueL f (A r (pr b) i)‖ ≤ M)
    (hN : ∀ a, ∑ b, ∑ r, ‖boxStencilEntry e f s pr y v A r b a‖ ≤ N)
    (p u : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (phaseTwist x (fun a : ι × (Fin d → Fin s) ↦ boxPosition s a.2)
        fun p ↦ e.cellL f (boxStencilSymbol s pr y v A p)) p u‖ ≤
      √d * (ρ / s) * √(M * N) * ‖u‖ := by
  rw [phaseTwist_cellL_boxStencilSymbol e f hx]
  refine norm_fderiv_phaseSum_apply_le (by positivity) (fun r b a _ ↦ ?_) hM0
    (fun b ↦ (sum_norm_boxStencilEntry_row e f b).trans_le (hM b)) hN u
  exact norm_positionDual_div_le hρ (hv r)

/-- **The bound of the symbol of a stencil on boxes in the `ℓ¹` norms of the cells**, on the
periodic parts of the fields, by the sums over the columns. -/
theorem norm_columnL_phaseTwist_boxStencilSymbol_le [Fintype D'] (hN0 : 0 ≤ N)
    (hx : ∀ b, x b = positionDual fun μ ↦ ((y b μ - c μ : ℤ) : ℝ) / s)
    (hN : ∀ a, ∑ b, ∑ r, ‖boxStencilEntry e f s pr y v A r b a‖ ≤ N)
    (p : EuclideanSpace ℝ (Fin d)) :
    ‖PiLp.columnL (phaseTwist x (fun a : ι × (Fin d → Fin s) ↦ boxPosition s a.2)
        (fun p ↦ e.cellL f (boxStencilSymbol s pr y v A p)) p)‖ ≤ N := by
  rw [phaseTwist_cellL_boxStencilSymbol e f hx]
  exact norm_columnL_phaseSum_le hN0 hN

/-- **The bound of its derivative in the `ℓ¹` norms of the cells**: smaller by the range `ρ` of the
stencil over the side `s` of the box. -/
theorem norm_columnL_fderiv_phaseTwist_boxStencilSymbol_le [Fintype D'] {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hv : ∀ r μ, |((v r μ + c μ : ℤ) : ℝ)| ≤ ρ) (hN0 : 0 ≤ N)
    (hx : ∀ b, x b = positionDual fun μ ↦ ((y b μ - c μ : ℤ) : ℝ) / s)
    (hN : ∀ a, ∑ b, ∑ r, ‖boxStencilEntry e f s pr y v A r b a‖ ≤ N)
    (p u : EuclideanSpace ℝ (Fin d)) :
    ‖PiLp.columnL (fderiv ℝ (phaseTwist x (fun a : ι × (Fin d → Fin s) ↦ boxPosition s a.2)
        fun p ↦ e.cellL f (boxStencilSymbol s pr y v A p)) p u)‖ ≤ √d * (ρ / s) * N * ‖u‖ := by
  rw [phaseTwist_cellL_boxStencilSymbol e f hx]
  exact norm_columnL_fderiv_phaseSum_apply_le (by positivity)
    (fun r _ _ _ ↦ norm_positionDual_div_le hρ (hv r)) hN0 hN u

/-- The translation by `w ∈ ℤ^d` is a bijection of the box modulo `s`. -/
theorem eq_boxMod_add_iff {t t' : Fin d → Fin s} {w : Fin d → ℤ} :
    t = boxMod s ((fun μ ↦ (t' μ : ℤ)) + w) ↔ t' = boxMod s ((fun μ ↦ (t μ : ℤ)) - w) := by
  have h (y : Fin d → ℤ) (u : Fin d → Fin s) :
      u = boxMod s y ↔ ∀ μ, (u μ : ℤ) ≡ y μ [ZMOD s] := by
    rw [funext_iff]
    refine forall_congr' fun μ ↦ ?_
    rw [Fin.ext_iff, ← Int.natCast_inj, coe_boxMod_apply, Int.ModEq,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (u μ).isLt)]
  rw [h, h]
  refine forall_congr' fun μ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa using (h.sub_right (w μ)).symm
  · simpa using (h.add_right (w μ)).symm

omit [Fintype ι] in
/-- The sum over a column for the targets `(i', t')` in the boxes themselves, up to a common
translation: every shift is a bijection of the boxes. -/
theorem sum_norm_boxStencilEntry_col [Fintype ι'] (c : Fin d → ℤ) (a : ι × (Fin d → Fin s)) :
    ∑ b, ∑ r, ‖boxStencilEntry e f s (Prod.fst : ι' × (Fin d → Fin s) → ι')
        (fun b μ ↦ (b.2 μ : ℤ) + c μ) v A r b a‖ =
      ∑ r, ∑ i', ‖e.valueL f (A r i' a.1)‖ := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  have h (t' : Fin d → Fin s) : a.2 = boxMod s ((fun μ ↦ (t' μ : ℤ) + c μ) + v r) ↔
      t' = boxMod s ((fun μ ↦ (a.2 μ : ℤ)) - (c + v r)) := by
    rw [← eq_boxMod_add_iff, ← add_assoc]
    rfl
  simp only [boxStencilEntry, h]
  rw [Finset.sum_eq_single_of_mem _ (mem_univ (boxMod s ((fun μ ↦ (a.2 μ : ℤ)) - (c + v r))))
    fun t _ ht ↦ by simp [ht], ite_eq_left rfl]

end CoreLean.WilsonLoop
