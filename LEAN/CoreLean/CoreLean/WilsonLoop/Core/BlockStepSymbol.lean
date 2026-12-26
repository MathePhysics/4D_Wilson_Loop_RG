module

public import CoreLean.WilsonLoop.Core.BoxSymbolBounds
public import CoreLean.WilsonLoop.Core.StepStencil
public import CoreLean.WilsonLoop.Core.TowerGaugeAverageSymbol

/-!
# The symbols of the steps of the averages on boxes

A step of the averages at `U = 1` sums a field over the points `x` of a block of side `L = 2h + 1`,
shifted by finitely many vectors `w k`, and reads the result at the points of the coarser lattice
(`stepStencil`, `gaugeStepStencil`). On the boxes of side `s = L s'` and `s'` its symbol is that of
a stencil at the centres `L t' + h` of the blocks (`blockCentre`).

A point of the finer box lies in one block (`eq_of_boxMod_blockCentre_eq`), so the sum over a column
of the stencil has no factor `L⁴` (`sum_norm_boxStencilEntry_block_col`): the rows of the steps sum
to `L²`, the columns to `L⁻²`, and by the test of Schur the symbols of the steps are contractions.
The position `t' / s'` of a block in the coarser box is that of its corner in the finer one, and the
stencil has range `2 L` from the corner; so the derivative in the momentum, on the periodic parts of
the Bloch fields, is at most `4 / s'`.

**Units.** The step `Q̃(1)` of the averages of the bond fields is `L² Q(1)`, `Q(1)` the average of
Core `eq:block-average`, and the step `P̃(1)` of the gauge parameters is `L² Q'(1)`. So
`boxStepSymbol` and `boxGaugeStepSymbol`, the symbols of `L² Q(1)` and `L² Q'(1)`, are those of the
steps `Q̃_j(1)` and `P̃_j(1)` of `Core/TowerStepSymbol.lean`.

## Main definitions

* `boxStepSymbol`, `boxGaugeStepSymbol`: the symbols of the steps of the averages of the bond
  fields, and of the gauge parameters.

## Main statements

* `norm_cellL_blockStencilSymbol_le`, `norm_fderiv_phaseTwist_blockStencilSymbol_le`: the bounds of
  a stencil over the blocks.
* `norm_cellL_boxStepSymbol_le`, `norm_fderiv_phaseTwist_boxStepSymbol_le`, and the same for
  `boxGaugeStepSymbol`: the bounds of the steps.

## References

* Supplement `S-sec:symbols` ("Symbols"), the proof of `S-prop:current-terms` (d) ("bounded with
  bounded `q`-derivatives uniformly in `k`").
* Core `prop:relative-average`(v), `prop:momentum-space`(i), `eq:block-average`.
-/

@[expose] public section

open Finset CoreLean.MultiscaleAverages CoreLean.BlockPaths

noncomputable section

namespace CoreLean.WilsonLoop

variable {h s s' : ℕ} [NeZero s]

/-! ### Stencils over the blocks -/

/-- A sum with at most one term. -/
private theorem sum_ite_le_of_unique {Z : Type*} [Fintype Z] (Q : Z → Prop) [DecidablePred Q]
    (hQ : ∀ z z', Q z → Q z' → z = z') {c : ℝ} (hc : 0 ≤ c) :
    ∑ z, (if Q z then c else 0) ≤ c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_of_le_one_left hc ?_
  exact_mod_cast Finset.card_le_one.2 fun z hz z' hz' ↦
    hQ z z' (Finset.mem_filter.1 hz).2 (Finset.mem_filter.1 hz').2

/-- **The centre `L t' + h` of the block** of side `L = 2h + 1` of a point `t'` of the coarser
box. -/
def blockCentre (h : ℕ) (t : Fin 4 → Fin s') (μ : Fin 4) : ℤ :=
  (2 * h + 1 : ℕ) * (t μ : ℕ) + h

/-- **A point of the finer box determines its block and its place in the block**: for `s = L s'`
and a shift `w`, the map `(t', x) ↦ L t' + h + x + w` modulo `s` is injective. -/
theorem eq_of_boxMod_blockCentre_eq (hs : s = (2 * h + 1) * s') (w : Fin 4 → ℤ)
    {t t' : Fin 4 → Fin s'} {x x' : Pts h}
    (H : boxMod s (blockCentre h t + (offP h x + w)) =
      boxMod s (blockCentre h t' + (offP h x' + w))) : t = t' ∧ x = x' := by
  have hb (t : Fin 4 → Fin s') (x : Pts h) (μ : Fin 4) :
      (2 * h + 1) * (t μ : ℕ) + (x μ : ℕ) < s := by
    have h1 := (x μ).isLt
    have h2 := (t μ).isLt
    calc _ < (2 * h + 1) * (t μ : ℕ) + (2 * h + 1) := by omega
      _ = (2 * h + 1) * ((t μ : ℕ) + 1) := by ring
      _ ≤ (2 * h + 1) * s' := Nat.mul_le_mul_left _ h2
      _ = s := hs.symm
  have hr (t : Fin 4 → Fin s') (x : Pts h) : blockCentre h t + (offP h x + w) =
      (fun μ ↦ (((⟨_, hb t x μ⟩ : Fin s) : ℕ) : ℤ)) + w := by
    funext μ
    simp only [Pi.add_apply, offP, blockCentre]
    push_cast
    ring
  rw [hr, hr] at H
  have e := ((eq_boxMod_add_iff (t' := fun μ ↦ (⟨_, hb t x μ⟩ : Fin s))).1 rfl).trans
    ((eq_boxMod_add_iff (t' := fun μ ↦ (⟨_, hb t' x' μ⟩ : Fin s))).1 H).symm
  have e (μ : Fin 4) : (2 * h + 1) * (t μ : ℕ) + (x μ : ℕ) =
      (2 * h + 1) * (t' μ : ℕ) + (x' μ : ℕ) := congrArg Fin.val (congrFun e μ)
  have hp (t : Fin 4 → Fin s') (x : Pts h) (μ : Fin 4) :
      ((2 * h + 1) * (t μ : ℕ) + (x μ : ℕ)) / (2 * h + 1) = t μ ∧
        ((2 * h + 1) * (t μ : ℕ) + (x μ : ℕ)) % (2 * h + 1) = x μ := by
    rw [Nat.div_mod_unique (by omega)]
    exact ⟨add_comm _ _, (x μ).isLt⟩
  refine ⟨funext fun μ ↦ Fin.ext ?_, funext fun μ ↦ Fin.ext ?_⟩
  · rw [← (hp t x μ).1, e, (hp t' x' μ).1]
  · rw [← (hp t x μ).2, e, (hp t' x' μ).2]

section Block

variable {R K ι ι' D' E V : Type*} [Fintype R] [Fintype K] [Fintype ι] [Fintype ι'] [Fintype D']
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [AddCommGroup V]
  [Module ℂ V] (e : RealForm E V) {pr : D' → ι'} {pt : D' → Fin 4 → Fin s'} {x : R → Pts h}
  {κ : R → K} {w : K → Fin 4 → ℤ} {α : K → ι' → ι → ℝ}

omit [Fintype ι] in
/-- **The sum over a column of a stencil over the blocks**, whose terms are the points `x` of the
block, shifted by `w k`, with coefficients which depend only on `k`: a point of the finer box
belongs, for every `k`, to one block. -/
theorem sum_norm_boxStencilEntry_block_col (hs : s = (2 * h + 1) * s')
    (hpt : Function.Injective fun b ↦ (pr b, pt b)) (hx : Function.Injective fun r ↦ (x r, κ r))
    (a : ι × (Fin 4 → Fin s)) :
    ∑ b, ∑ r, ‖boxStencilEntry e e s pr (fun b ↦ blockCentre h (pt b))
        (fun r ↦ offP h (x r) + w (κ r))
        (fun r i' i ↦ α (κ r) i' i • (LinearMap.id : V →ₗ[ℂ] V)) r b a‖ ≤
      ∑ k, ∑ i', |α k i' a.1| := by
  classical
  let Q (k : K) (i' : ι') (z : D' × R) : Prop := κ z.2 = k ∧ pr z.1 = i' ∧
    a.2 = boxMod s (blockCentre h (pt z.1) + (offP h (x z.2) + w k))
  have hle (z : D' × R) : ‖boxStencilEntry e e s pr (fun b ↦ blockCentre h (pt b))
      (fun r ↦ offP h (x r) + w (κ r))
      (fun r i' i ↦ α (κ r) i' i • (LinearMap.id : V →ₗ[ℂ] V)) z.2 z.1 a‖ ≤
      ∑ k, ∑ i', if Q k i' z then |α k i' a.1| else 0 := by
    have h0 (k : K) (i' : ι') : 0 ≤ if Q k i' z then |α k i' a.1| else 0 := by
      split_ifs <;> positivity
    by_cases h1 : a.2 = boxMod s (blockCentre h (pt z.1) + (offP h (x z.2) + w (κ z.2)))
    · refine le_trans ?_ ((single_le_sum (fun i' _ ↦ h0 (κ z.2) i') (mem_univ (pr z.1))).trans
        (single_le_sum (fun k _ ↦ sum_nonneg fun i' _ ↦ h0 k i') (mem_univ (κ z.2))))
      rw [boxStencilEntry, ite_eq_left h1, ite_eq_left (show Q _ _ z from ⟨rfl, rfl, h1⟩)]
      exact e.norm_valueL_smul_id_le _
    · rw [boxStencilEntry, ite_eq_right h1, norm_zero]
      exact sum_nonneg fun k _ ↦ sum_nonneg fun i' _ ↦ h0 k i'
  rw [← Fintype.sum_prod_type']
  refine (sum_le_sum fun z _ ↦ hle z).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun k _ ↦ ?_
  rw [sum_comm]
  refine sum_le_sum fun i' _ ↦ sum_ite_le_of_unique (Q k i') ?_ (abs_nonneg _)
  rintro ⟨b, r⟩ ⟨b', r'⟩ ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
  obtain ⟨hb, hr⟩ := eq_of_boxMod_blockCentre_eq hs (w k) (h3.symm.trans h3')
  exact Prod.ext (hpt (Prod.ext (h2.trans h2'.symm) hb)) (hx (Prod.ext hr (h1.trans h1'.symm)))

/-- **The bound of a stencil over the blocks** by the sums of the coefficients. -/
theorem norm_cellL_blockStencilSymbol_le {M N : ℝ} (hs : s = (2 * h + 1) * s')
    (hpt : Function.Injective fun b ↦ (pr b, pt b)) (hx : Function.Injective fun r ↦ (x r, κ r))
    (hM0 : 0 ≤ M) (hM : ∀ i', ∑ r, ∑ i, |α (κ r) i' i| ≤ M) (hN : ∀ i, ∑ k, ∑ i', |α k i' i| ≤ N)
    (p : EuclideanSpace ℝ (Fin 4)) :
    ‖e.cellL e (boxStencilSymbol s pr (fun b ↦ blockCentre h (pt b))
        (fun r ↦ offP h (x r) + w (κ r))
        (fun r i' i ↦ α (κ r) i' i • (LinearMap.id : V →ₗ[ℂ] V)) p)‖ ≤ √(M * N) := by
  have key := norm_cellL_boxStencilSymbol_le (d := 4) (s := s) (pr := pr)
    (y := fun b ↦ blockCentre h (pt b)) (v := fun r ↦ offP h (x r) + w (κ r))
    (A := fun r i' i ↦ α (κ r) i' i • (LinearMap.id : V →ₗ[ℂ] V)) e e hM0
    (fun b ↦ (sum_le_sum fun r _ ↦ sum_le_sum fun i _ ↦ e.norm_valueL_smul_id_le _).trans
      (hM (pr b)))
    (fun a ↦ (sum_norm_boxStencilEntry_block_col e hs hpt hx a).trans (hN a.1)) p
  exact key

omit [NeZero s] in
/-- The positions of the points of the coarser box are those of the corners of their blocks. -/
theorem boxPosition_eq_blockCentre [NeZero s'] (hs : s = (2 * h + 1) * s') (t : Fin 4 → Fin s') :
    boxPosition s' t = positionDual fun μ ↦ ((blockCentre h t μ - h : ℤ) : ℝ) / s := by
  have hL : ((2 * h + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hs' : (s' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne s')
  rw [boxPosition, hs]
  congr 1
  funext μ
  simp only [blockCentre]
  push_cast at hL ⊢
  field_simp
  ring

omit [NeZero s] in
/-- The range `ρ L` of a stencil over the blocks in the units of the finer box. -/
private theorem two_mul_div_eq (hs : s = (2 * h + 1) * s') (ρ : ℝ) :
    √((4 : ℕ) : ℝ) * (ρ * (2 * h + 1 : ℕ) / s) = 2 * (ρ / s') := by
  have hL : ((2 * h + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [show √((4 : ℕ) : ℝ) = 2 by rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq zero_le_two], hs, Nat.cast_mul, mul_comm ρ, mul_div_mul_left _ _ hL]

/-- **The bound of its derivative on the periodic parts of the fields**, with the positions
`t' / s'` of the coarser box: for shifts with `|h + x + w k| ≤ ρ L` it is at most `2 ρ / s'` times
the bound of the symbol. -/
theorem norm_fderiv_phaseTwist_blockStencilSymbol_le [NeZero s'] {M N ρ : ℝ}
    (hs : s = (2 * h + 1) * s') (hpt : Function.Injective fun b ↦ (pr b, pt b))
    (hx : Function.Injective fun r ↦ (x r, κ r)) (hρ : 0 ≤ ρ)
    (hw : ∀ r μ, |((offP h (x r) μ + w (κ r) μ + h : ℤ) : ℝ)| ≤ ρ * (2 * h + 1 : ℕ))
    (hM0 : 0 ≤ M) (hM : ∀ i', ∑ r, ∑ i, |α (κ r) i' i| ≤ M)
    (hN : ∀ i, ∑ k, ∑ i', |α k i' i| ≤ N) (p u : EuclideanSpace ℝ (Fin 4)) :
    ‖fderiv ℝ (phaseTwist (fun b ↦ boxPosition s' (pt b))
        (fun a : ι × (Fin 4 → Fin s) ↦ boxPosition s a.2) fun p ↦
          e.cellL e (boxStencilSymbol s pr (fun b ↦ blockCentre h (pt b))
            (fun r ↦ offP h (x r) + w (κ r))
            (fun r i' i ↦ α (κ r) i' i • (LinearMap.id : V →ₗ[ℂ] V)) p)) p u‖ ≤
      2 * (ρ / s') * √(M * N) * ‖u‖ := by
  have key := norm_fderiv_phaseTwist_boxStencilSymbol_le (d := 4) (s := s) (pr := pr)
    (c := fun _ ↦ (h : ℤ)) (x := fun b ↦ boxPosition s' (pt b))
    (y := fun b ↦ blockCentre h (pt b)) (v := fun r ↦ offP h (x r) + w (κ r))
    (A := fun r i' i ↦ α (κ r) i' i • (LinearMap.id : V →ₗ[ℂ] V)) (ρ := ρ * (2 * h + 1 : ℕ))
    e e (by positivity) hw hM0 (fun b ↦ boxPosition_eq_blockCentre hs (pt b))
    (fun b ↦ (sum_le_sum fun r _ ↦ sum_le_sum fun i _ ↦ e.norm_valueL_smul_id_le _).trans
      (hM (pr b)))
    (fun a ↦ (sum_norm_boxStencilEntry_block_col e hs hpt hx a).trans (hN a.1)) p u
  rwa [two_mul_div_eq hs] at key

/-- **The bounds of a stencil over the blocks and of its derivative in the `ℓ¹` norms of the
cells**, on the periodic parts of the fields: `N` and `2 ρ N / s'` for the sums `N` of the
coefficients over the columns. -/
theorem norm_columnL_phaseTwist_blockStencilSymbol_le [NeZero s'] {N ρ : ℝ}
    (hs : s = (2 * h + 1) * s') (hpt : Function.Injective fun b ↦ (pr b, pt b))
    (hx : Function.Injective fun r ↦ (x r, κ r)) (hρ : 0 ≤ ρ)
    (hw : ∀ r μ, |((offP h (x r) μ + w (κ r) μ + h : ℤ) : ℝ)| ≤ ρ * (2 * h + 1 : ℕ))
    (hN0 : 0 ≤ N) (hN : ∀ i, ∑ k, ∑ i', |α k i' i| ≤ N) (p u : EuclideanSpace ℝ (Fin 4)) :
    let σ := phaseTwist (fun b ↦ boxPosition s' (pt b))
      (fun a : ι × (Fin 4 → Fin s) ↦ boxPosition s a.2) fun p ↦
        e.cellL e (boxStencilSymbol s pr (fun b ↦ blockCentre h (pt b))
          (fun r ↦ offP h (x r) + w (κ r))
          (fun r i' i ↦ α (κ r) i' i • (LinearMap.id : V →ₗ[ℂ] V)) p)
    ‖PiLp.columnL (σ p)‖ ≤ N ∧
      ‖PiLp.columnL (fderiv ℝ σ p u)‖ ≤ 2 * (ρ / s') * N * ‖u‖ := by
  have hc (a : ι × (Fin 4 → Fin s)) :=
    (sum_norm_boxStencilEntry_block_col (α := α) (w := w) e hs hpt hx a).trans (hN a.1)
  have h1 := norm_columnL_phaseTwist_boxStencilSymbol_le (d := 4) (s := s) (pr := pr)
    (c := fun _ ↦ (h : ℤ)) (x := fun b ↦ boxPosition s' (pt b))
    (y := fun b ↦ blockCentre h (pt b)) (v := fun r ↦ offP h (x r) + w (κ r))
    (A := fun r i' i ↦ α (κ r) i' i • (LinearMap.id : V →ₗ[ℂ] V)) e e hN0
    (fun b ↦ boxPosition_eq_blockCentre hs (pt b)) hc p
  have h2 := norm_columnL_fderiv_phaseTwist_boxStencilSymbol_le (d := 4) (s := s) (pr := pr)
    (c := fun _ ↦ (h : ℤ)) (x := fun b ↦ boxPosition s' (pt b))
    (y := fun b ↦ blockCentre h (pt b)) (v := fun r ↦ offP h (x r) + w (κ r))
    (A := fun r i' i ↦ α (κ r) i' i • (LinearMap.id : V →ₗ[ℂ] V)) (ρ := ρ * (2 * h + 1 : ℕ))
    e e (by positivity) hw hN0 (fun b ↦ boxPosition_eq_blockCentre hs (pt b)) hc p u
  rw [two_mul_div_eq hs] at h2
  exact ⟨h1, h2⟩

end Block

/-! ### The steps -/

section Step

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup V] [Module ℂ V] (e : RealForm E V)

/-- **The symbol of the step `L² Q(1)` of the averages** on the boxes of side `s = L s'` of the
finer level and `s'` of the coarser one: its stencil (`stepShift`, `stepCoeff`) at the centres of
the blocks. -/
def boxStepSymbol (V : Type*) [AddCommGroup V] [Module ℂ V] (h s s' : ℕ) [NeZero s] :
    EuclideanSpace ℝ (Fin 4) →
      (Fin 4 × (Fin 4 → Fin s) → V) →ₗ[ℂ] (Fin 4 × (Fin 4 → Fin s') → V) :=
  boxStencilSymbol s Prod.fst (fun b ↦ blockCentre h b.2) (stepShift h)
    fun r μ' μ ↦ stepCoeff h r μ' μ • LinearMap.id

/-- **The symbol of the step `L² Q'(1)` of the averages of the gauge parameters** on the boxes:
the sum over the block with the coefficient `L⁻²`. -/
def boxGaugeStepSymbol (V : Type*) [AddCommGroup V] [Module ℂ V] (h s s' : ℕ) [NeZero s]
    (p : EuclideanSpace ℝ (Fin 4)) : ((Fin 4 → Fin s) → V) →ₗ[ℂ] ((Fin 4 → Fin s') → V) :=
  boxStencilSymbol s (fun _ ↦ ()) (blockCentre h) (offP h)
    (fun (_ : Pts h) (_ _ : Unit) ↦ (((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹ • LinearMap.id) p ∘ₗ
      LinearMap.funLeft ℂ V Prod.snd

/-- The coefficient of the step from the component `μ` to `μ'` for the shifts along `ρ`. -/
private def stepα (h : ℕ) (k : Fin 4 × Fin (2 * h + 1)) (μ' μ : Fin 4) : ℝ :=
  stepCoeff h (k.1, 0, k.2) μ' μ

private theorem stepα_row (μ' : Fin 4) :
    ∑ r : Fin 4 × Pts h × Fin (2 * h + 1), ∑ μ, |stepα h (r.1, r.2.2) μ' μ| ≤
      ((2 * h + 1 : ℕ) : ℝ) ^ 2 := by
  have hL : ((2 * h + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hc : 0 ≤ (((2 * h + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by positivity
  refine le_of_eq ?_
  simp only [stepα, stepCoeff, Fintype.sum_prod_type, ite_and, apply_ite abs, abs_zero,
    abs_of_nonneg hc]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin, Fintype.card_fun]
  push_cast at hL ⊢
  field_simp

private theorem stepα_col (μ : Fin 4) :
    ∑ k, ∑ μ', |stepα h k μ' μ| ≤ (((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
  have hL : ((2 * h + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hc : 0 ≤ (((2 * h + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by positivity
  refine le_of_eq ?_
  simp only [stepα, stepCoeff, Fintype.sum_prod_type, ite_and, apply_ite abs, abs_zero,
    abs_of_nonneg hc]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
  push_cast at hL ⊢
  field_simp

private theorem step_injective : Function.Injective
    fun r : Fin 4 × Pts h × Fin (2 * h + 1) ↦ (r.2.1, (r.1, r.2.2)) := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ H
  simp_all

private theorem sqrt_step : √(((2 * h + 1 : ℕ) : ℝ) ^ 2 * (((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹) = 1 := by
  rw [mul_inv_cancel₀ (by positivity), Real.sqrt_one]

/-- The points of the contours of a step are at most `2 L` from the corner of the block. -/
private theorem step_range (r : Fin 4 × Pts h × Fin (2 * h + 1)) (μ : Fin 4) :
    |((offP h r.2.1 μ + (Pi.single r.1 ((r.2.2 : ℕ) : ℤ) : Fin 4 → ℤ) μ + h : ℤ) : ℝ)| ≤
      2 * (2 * h + 1 : ℕ) := by
  have h1 := (r.2.1 μ).isLt
  have h2 := r.2.2.isLt
  have h3 : 0 ≤ offP h r.2.1 μ + (Pi.single r.1 ((r.2.2 : ℕ) : ℤ) : Fin 4 → ℤ) μ + h ∧
      offP h r.2.1 μ + (Pi.single r.1 ((r.2.2 : ℕ) : ℤ) : Fin 4 → ℤ) μ + h ≤
        2 * (2 * h + 1 : ℕ) := by
    rw [Pi.single_apply, offP]
    split_ifs <;> constructor <;> omega
  rw [abs_of_nonneg (by exact_mod_cast h3.1)]
  exact_mod_cast h3.2

/-- **The symbol of a step is a contraction.** -/
theorem norm_cellL_boxStepSymbol_le (hs : s = (2 * h + 1) * s') (p : EuclideanSpace ℝ (Fin 4)) :
    ‖e.cellL e (boxStepSymbol V h s s' p)‖ ≤ 1 := by
  have key := norm_cellL_blockStencilSymbol_le (pr := Prod.fst)
    (pt := fun b : Fin 4 × (Fin 4 → Fin s') ↦ b.2) (α := stepα h)
    (w := fun k ↦ Pi.single k.1 ((k.2 : ℕ) : ℤ)) e hs Function.injective_id step_injective
    (by positivity) stepα_row stepα_col p
  exact key.trans_eq sqrt_step

/-- **The derivative of the symbol of a step on the periodic parts of the fields** is at most
`4 / s'`, `s'` the side of the box of the coarser level. -/
theorem norm_fderiv_phaseTwist_boxStepSymbol_le [NeZero s'] (hs : s = (2 * h + 1) * s')
    (p u : EuclideanSpace ℝ (Fin 4)) :
    ‖fderiv ℝ (phaseTwist (fun b : Fin 4 × (Fin 4 → Fin s') ↦ boxPosition s' b.2)
        (fun a : Fin 4 × (Fin 4 → Fin s) ↦ boxPosition s a.2) fun p ↦
          e.cellL e (boxStepSymbol V h s s' p)) p u‖ ≤ 4 / s' * ‖u‖ := by
  have key := norm_fderiv_phaseTwist_blockStencilSymbol_le (pr := Prod.fst)
    (pt := fun b : Fin 4 × (Fin 4 → Fin s') ↦ b.2) (α := stepα h)
    (w := fun k ↦ Pi.single k.1 ((k.2 : ℕ) : ℤ)) e hs Function.injective_id step_injective
    zero_le_two (fun r μ ↦ ?_) (by positivity) stepα_row stepα_col p u
  · refine key.trans_eq ?_
    rw [sqrt_step]
    ring
  · exact step_range r μ

/-- **The bounds of the symbol of a step and of its derivative in the `ℓ¹` norms of the cells**, on
the periodic parts of the fields: `L⁻²` and `4 L⁻² / s'`, `s'` the side of the box of the coarser
level. -/
theorem norm_columnL_phaseTwist_boxStepSymbol_le [NeZero s'] (hs : s = (2 * h + 1) * s')
    (p u : EuclideanSpace ℝ (Fin 4)) :
    let σ := phaseTwist (fun b : Fin 4 × (Fin 4 → Fin s') ↦ boxPosition s' b.2)
      (fun a : Fin 4 × (Fin 4 → Fin s) ↦ boxPosition s a.2) fun p ↦
        e.cellL e (boxStepSymbol V h s s' p)
    ‖PiLp.columnL (σ p)‖ ≤ (((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹ ∧
      ‖PiLp.columnL (fderiv ℝ σ p u)‖ ≤ (((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹ * (4 / s' * ‖u‖) := by
  have key := norm_columnL_phaseTwist_blockStencilSymbol_le (pr := Prod.fst)
    (pt := fun b : Fin 4 × (Fin 4 → Fin s') ↦ b.2) (α := stepα h)
    (w := fun k ↦ Pi.single k.1 ((k.2 : ℕ) : ℤ)) e hs Function.injective_id step_injective
    zero_le_two (fun r μ ↦ ?_) (by positivity) stepα_col p u
  · exact ⟨key.1, key.2.trans_eq (by ring)⟩
  · exact step_range r μ

private theorem gauge_row : ∑ _ : Pts h, ∑ _ : Unit, |(((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹| ≤
    ((2 * h + 1 : ℕ) : ℝ) ^ 2 := by
  have hL : ((2 * h + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [abs_of_nonneg (by positivity)]
  refine le_of_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_unit]
  push_cast at hL ⊢
  field_simp

private theorem gauge_col : ∑ _ : Unit, ∑ _ : Unit, |(((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹| ≤
    (((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
  simp

private theorem gauge_injective : Function.Injective fun x : Pts h ↦ (x, ()) :=
  fun _ _ H ↦ congrArg Prod.fst H

private theorem gauge_pt_injective : Function.Injective fun t : Fin 4 → Fin s' ↦ ((), t) :=
  fun _ _ H ↦ congrArg Prod.snd H

/-- The symbol of the step of the gauge parameters as that of a stencil over the blocks. -/
private theorem cellL_boxGaugeStepSymbol (p : EuclideanSpace ℝ (Fin 4)) :
    e.cellL e (boxGaugeStepSymbol V h s s' p) =
      e.cellL e (boxStencilSymbol s (fun _ ↦ ()) (fun b : Fin 4 → Fin s' ↦ blockCentre h b)
        (fun x : Pts h ↦ offP h x + (0 : Unit → Fin 4 → ℤ) ())
        (fun (_ : Pts h) (_ _ : Unit) ↦
          (((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹ • (LinearMap.id : V →ₗ[ℂ] V)) p) ∘L
        e.cellL e (LinearMap.funLeft ℂ V Prod.snd) := by
  rw [← RealForm.cellL_comp, boxGaugeStepSymbol]
  simp only [Pi.zero_apply, add_zero]

/-- **The symbol of a step of the averages of the gauge parameters is a contraction.** -/
theorem norm_cellL_boxGaugeStepSymbol_le (hs : s = (2 * h + 1) * s')
    (p : EuclideanSpace ℝ (Fin 4)) : ‖e.cellL e (boxGaugeStepSymbol V h s s' p)‖ ≤ 1 := by
  have key := norm_cellL_blockStencilSymbol_le (ι' := Unit) (ι := Unit) (x := id)
    (κ := fun _ : Pts h ↦ ()) (α := fun _ _ _ ↦ (((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹)
    (w := 0) e hs gauge_pt_injective gauge_injective (by positivity)
    (fun _ ↦ gauge_row) (fun _ ↦ gauge_col) p
  rw [cellL_boxGaugeStepSymbol]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) (key.trans_eq sqrt_step)).trans
    (norm_cellL_funLeft_snd_le e)

/-- **The derivative of the symbol of a step of the gauge parameters on the periodic parts of the
fields** is at most `4 / s'`, `s'` the side of the box of the coarser level. -/
theorem norm_fderiv_phaseTwist_boxGaugeStepSymbol_le [NeZero s'] (hs : s = (2 * h + 1) * s')
    (p u : EuclideanSpace ℝ (Fin 4)) :
    ‖fderiv ℝ (phaseTwist (boxPosition s') (boxPosition s) fun p ↦
        e.cellL e (boxGaugeStepSymbol V h s s' p)) p u‖ ≤ 4 / s' * ‖u‖ := by
  have key := norm_fderiv_phaseTwist_blockStencilSymbol_le (ι' := Unit) (ι := Unit) (x := id)
    (κ := fun _ : Pts h ↦ ()) (α := fun _ _ _ ↦ (((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹)
    (w := 0) e hs gauge_pt_injective gauge_injective zero_le_two
    (fun x μ ↦ ?_) (by positivity) (fun _ ↦ gauge_row) (fun _ ↦ gauge_col) p u
  · simp only [cellL_boxGaugeStepSymbol]
    refine (norm_fderiv_phaseTwist_comp_funLeft_snd_le e
      (differentiable_phaseTwist_cellL_boxStencilSymbol e e _ p) u).trans (key.trans_eq ?_)
    rw [sqrt_step]
    ring
  · have h1 := (x μ).isLt
    have h3 : 0 ≤ offP h x μ + (0 : Unit → Fin 4 → ℤ) () μ + h ∧
        offP h x μ + (0 : Unit → Fin 4 → ℤ) () μ + h ≤ 2 * (2 * h + 1 : ℕ) := by
      simp only [offP, Pi.zero_apply]
      constructor <;> omega
    rw [id, abs_of_nonneg (by exact_mod_cast h3.1)]
    exact_mod_cast h3.2

/-- The symbol of a step is a differentiable function of the momentum. -/
theorem differentiable_phaseTwist_boxStepSymbol
    {x' : Fin 4 × (Fin 4 → Fin s') → StrongDual ℝ (EuclideanSpace ℝ (Fin 4))}
    {x : Fin 4 × (Fin 4 → Fin s) → StrongDual ℝ (EuclideanSpace ℝ (Fin 4))} :
    Differentiable ℝ (phaseTwist x' x fun p ↦ e.cellL e (boxStepSymbol V h s s' p)) :=
  differentiable_phaseTwist_cellL_boxStencilSymbol e e x

/-- The symbol of a step of the gauge parameters is a differentiable function of the momentum. -/
theorem differentiable_phaseTwist_boxGaugeStepSymbol :
    Differentiable ℝ (phaseTwist (boxPosition s') (boxPosition s) fun p ↦
      e.cellL e (boxGaugeStepSymbol V h s s' p)) := fun p ↦ by
  simp only [cellL_boxGaugeStepSymbol]
  rw [phaseTwist_comp (φ' := fun a : Unit × (Fin 4 → Fin s) ↦ boxPosition s a.2),
    phaseTwist_cellL_funLeft_snd]
  exact (differentiable_phaseTwist_cellL_boxStencilSymbol e e _ p).clm_comp_restrictScalars
    (differentiableAt_const _)

end Step

end CoreLean.WilsonLoop
