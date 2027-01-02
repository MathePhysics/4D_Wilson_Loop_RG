module

public import CoreLean.WilsonLoop.Core.LayerGain
import CoreLean.WilsonLoop.Core.PlaquetteComparison
import CoreLean.WilsonLoop.Proof.CutFieldExtension
import CoreLean.WilsonLoop.Proof.CutVariationDecay

/-!
# Changing the data at the cut — decay across a separating strip

Supplement `eq:cut-variation` estimates the change of the minimiser at a refined block of
index `j`. The field and derivative estimates here concern the data change in `eq:cut-equal`.
The local Hölder estimate and the joining of the fields across the cut are separate steps.

## Main statements

* `DomainSeq.rowPathsMeet_of_strip` reduces the path condition to two tests on the sites on
  one side of the strip and the rows of the data there.
* `DomainSeq.RowPathsMeet.rowDistGE_at_cut` bounds the distance to each changed row.
* `IsComparisonMove.size_le_at_cut` gives the exponential bound in the refined spacing.
* `IsComparisonMove.cut_layer_bounds` extracts the field and forward derivative bounds there.
* `IsComparisonMove.cut_sup_bounds` gives both bounds in the old unit.
* `IsComparisonMove.cut_sup_bounds_of_layerCondition` does so at `R = 27` under the rate
  condition of Core `eq:layer-condition`.

## Implementation notes

The paths need only reach `Ω (h - 1)`. The further loss of one layer in the distance estimate
leaves `(h - j - 2)₊` layers. We keep the cut at `h` when changing units. At separation `R = 27`
and block size `L ^ e = M_c`, the decay rate per layer is `27 δ₂ M_c / 2`.

## References

Supplement `eq:cut-variation`, `eq:cut-equal`. Core `thm:background-field`, `eq:comparison`,
`def:minimal-sequence`, `eq:layer-condition`, `lem:collar-geometry`, `lem:layer-gain`.
-/

public section

open scoped Matrix.Norms.L2Operator NNReal
open Finset CoreLean CoreLean.GaugeGroup

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e R : ℕ} {he : e ≤ S.mT}
  {D : DomainSeq S e he R} {h : ℕ} {A : Finset (Site S.size)}

/-- **Paths to changed rows** (Supplement `eq:cut-variation`). Starting in `A`, every path to
the first block centre of a nonzero layer row meets `Ω (h - 1)`. We assume here that every outer
neighbour of `A` lies in this domain and that rows centred in the rest of `A` vanish. These are
the strip and identity data conditions expected from Core `eq:second-sequence`,
`def:chain-members` and `def:chain-pair` after alignment. -/
theorem DomainSeq.rowPathsMeet_of_strip {X : Type*} [Zero X]
    {B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → X}
    (hedge : ∀ u ∈ A, ∀ v ∉ A, Blocks.dinf u v ≤ 1 → v ∈ D.Ω (h - 1))
    (hzero : ∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj,
      (S.cells j hj).centre b.2 ∈ A \ D.Ω (h - 1) → B j b = 0)
    {y : Site S.size} (hy : y ∈ A) :
    D.RowPathsMeet B (h - 1) y := by
  intro j hj b hb hB
  by_cases hc : (S.cells j hj).centre b.2 ∈ A
  · apply DomainSeq.PathsMeet.of_mem
    by_contra hout
    exact hB (hzero j hj b hb (mem_sdiff.mpr ⟨hc, hout⟩))
  · exact DomainSeq.PathsMeet.of_neighbours hedge hy hc

/-- **Distance to the changed data** (Supplement `eq:cut-variation`, Core `lem:layer-gain`).
For paths from the block centre of `x` meeting the layer adjacent to the cut or a coarser
layer, the lower bound is zero whenever `h ≤ j(x) + 2`, including `h = 0` and `h = 1`. -/
theorem DomainSeq.RowPathsMeet.rowDistGE_at_cut [NeZero R] {X : Type*} [Zero X]
    {B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → X} {x : Site S.size}
    (hp : D.RowPathsMeet B (h - 1) (SmallFieldBlocks.bc D.toDomSeq x)) :
    D.RowDistGE B (((R * S.L ^ e : ℕ) : ℝ) * ((h - D.toDomSeq.sc x - 2 : ℕ) : ℝ))
      (SmallFieldBlocks.bc D.toDomSeq x) := by
  -- Truncate after subtracting both losses, including when the cut itself is at zero.
  have hgap (j : ℕ) : max (((h - 1 : ℕ) : ℝ) - j - 1) 0 = ((h - j - 2 : ℕ) : ℝ) := by
    have : max (((h - 1 : ℕ) : ℤ) - j - 1) 0 = ((h - j - 2 : ℕ) : ℤ) := by omega
    exact_mod_cast this
  rw [← hgap, mul_max_of_nonneg _ _ (Nat.cast_nonneg _), mul_zero]
  exact hp.rowDistGE.max_zero

variable [CompactSpace G.carrier] [NeZero R] {r : ℝ} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {W : Finset (Site S.size)} {V : GField G S.size}
  {B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG}
  {a₀ δ C C' : ℝ} {H : Form1 N S.size} {hH : ∀ μ x, H μ x ∈ G.lie}
  {w : Site S.size → G.carrier} {x : Site S.size} {β : ℝ≥0}

/-- **Exponential decay in the refined spacing** (Supplement `eq:cut-variation`).
We assume the move of Core `eq:comparison`, the path condition and the bound on the relative
logarithm on layer bonds (in the source `β = 2 Δ`). No estimate on unused rows is needed. -/
theorem IsComparisonMove.size_le_at_cut
    (hm : IsComparisonMove hr hG D W V a₀ δ C C' B H hH w)
    (hp : D.RowPathsMeet B (h - 1) (SmallFieldBlocks.bc D.toDomSeq x))
    (hβ : ∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, ‖LieSpace.val (B j b)‖ ≤ β) :
    comparisonFieldSize V H (S.spacing (D.toDomSeq.sc x)) x ≤
      C * β * Real.exp (-((δ / 2 * ((R * S.L ^ e : ℕ) : ℝ)) *
        ((h - D.toDomSeq.sc x - 2 : ℕ) : ℝ))) := by
  have hdist := hp.rowDistGE_at_cut
  have hsplit : D.RowSplitLE B 0
      (((R * S.L ^ e : ℕ) : ℝ) * ((h - D.toDomSeq.sc x - 2 : ℕ) : ℝ)) β
      (SmallFieldBlocks.bc D.toDomSeq x) := by
    intro j hj b hb
    by_cases hB : B j b = 0
    · exact Or.inl (by rw [hB, map_zero, norm_zero])
    · exact Or.inr ⟨hdist j hj b hb hB, hβ j hj b hb⟩
  have hsize := hm.size_le x 0 _ β le_rfl β.coe_nonneg hsplit
  rwa [zero_add, ← mul_assoc, mul_right_comm, ← mul_assoc (δ / 2)] at hsize

/-- **The field and its derivative at one site** (Supplement `eq:cut-variation`), with the
hypotheses of `IsComparisonMove.size_le_at_cut`. The derivative estimate supplies `hsup` of
`Scales.norm_Dfw_indicator_sub_Ad_le` at each interior endpoint of a pair. -/
theorem IsComparisonMove.cut_layer_bounds
    (hm : IsComparisonMove hr hG D W V a₀ δ C C' B H hH w)
    (hp : D.RowPathsMeet B (h - 1) (SmallFieldBlocks.bc D.toDomSeq x))
    (hβ : ∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, ‖LieSpace.val (B j b)‖ ≤ β)
    (μ κ : Fin 4) :
    S.spacing (D.toDomSeq.sc x) * ‖H μ x‖ ≤
      C * β * Real.exp (-((δ / 2 * ((R * S.L ^ e : ℕ) : ℝ)) *
        ((h - D.toDomSeq.sc x - 2 : ℕ) : ℝ))) ∧
    S.spacing (D.toDomSeq.sc x) ^ 2 * ‖Dfw (S.spacing 0 : ℂ) V.toConfig κ (H μ) x‖ ≤
      C * β * Real.exp (-((δ / 2 * ((R * S.L ^ e : ℕ) : ℝ)) *
        ((h - D.toDomSeq.sc x - 2 : ℕ) : ℝ))) := by
  have hj := S.spacing_pos (D.toDomSeq.sc x)
  have hsum := (mul_norm_add_sq_mul_norm_Dfw_le_comparisonFieldSize V H hj.le x μ κ).trans
    (hm.size_le_at_cut hp hβ)
  exact ⟨(le_add_of_nonneg_right (by positivity)).trans hsum,
    (le_add_of_nonneg_left (by positivity)).trans hsum⟩

/-- **The two supremum bounds in the old unit** (Supplement `eq:cut-variation`, for the data
change in `eq:cut-equal`). Under the hypotheses of `IsComparisonMove.size_le_at_cut` and the
rate condition assumed here (expected from Core `def:minimal-sequence`), the field gains
one more power of the spacing ratio than its derivative, for every `0 ≤ d ≤ 2`. -/
theorem IsComparisonMove.cut_sup_bounds
    (hm : IsComparisonMove hr hG D W V a₀ δ C C' B H hH w)
    (hp : D.RowPathsMeet B (h - 1) (SmallFieldBlocks.bc D.toDomSeq x))
    (hβ : ∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, ‖LieSpace.val (B j b)‖ ≤ β)
    (hlog : 4 * Real.log S.L ≤ δ / 2 * ((R * S.L ^ e : ℕ) : ℝ))
    {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 2) (μ κ : Fin 4) :
    S.spacing h * ‖H μ x‖ ≤ C * β * S.L ^ 8 *
      (S.spacing (D.toDomSeq.sc x) / S.spacing h) ^ (1 + d) ∧
    S.spacing h ^ 2 * ‖Dfw (S.spacing 0 : ℂ) V.toConfig κ (H μ) x‖ ≤
      C * β * S.L ^ 8 * (S.spacing (D.toDomSeq.sc x) / S.spacing h) ^ d := by
  obtain ⟨hfield, hderiv⟩ := hm.cut_layer_bounds hp hβ μ κ
  -- The exponential is strictly positive even if all the rows vanish.
  have hCβ : 0 ≤ C * β :=
    nonneg_of_mul_nonneg_left
      ((mul_nonneg (S.spacing_pos _).le (norm_nonneg _)).trans hfield) (Real.exp_pos _)
  exact ⟨S.spacing_mul_norm_le_of_layer_decay hlog hd hd' hCβ hfield,
    S.sq_spacing_mul_norm_le_of_layer_decay hlog hd hd' hCβ hderiv⟩

section LayerCondition

variable {D : DomainSeq S e he 27}

/-- **The two supremum bounds at the separation of the minimal sequence** (Supplement
`eq:cut-variation`). `IsComparisonMove.cut_sup_bounds` at the separation `R = 27`, with the rate
condition `32 log L ≤ 27 δ L^e`, four times stronger than what `IsComparisonMove.cut_sup_bounds`
uses. For `L^e = M_c` and `δ = δ₂ ≥ 4 δ_⋆` it follows from `27 δ_⋆ M_c ≥ 8 log L` of Core
`eq:layer-condition` (`def:minimal-sequence`); the moves of
`IsRestrictionComparison.exists_isComparisonMove_and_hasComparisonBounds` have `δ = δ₂`, and this
is the hypothesis form carried by the Core's layer estimates. -/
theorem IsComparisonMove.cut_sup_bounds_of_layerCondition
    (hm : IsComparisonMove hr hG D W V a₀ δ C C' B H hH w)
    (hp : D.RowPathsMeet B (h - 1) (SmallFieldBlocks.bc D.toDomSeq x))
    (hβ : ∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, ‖LieSpace.val (B j b)‖ ≤ β)
    (hδ : 32 * Real.log S.L ≤ 27 * δ * (S.L : ℝ) ^ e)
    {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 2) (μ κ : Fin 4) :
    S.spacing h * ‖H μ x‖ ≤ C * β * S.L ^ 8 *
      (S.spacing (D.toDomSeq.sc x) / S.spacing h) ^ (1 + d) ∧
    S.spacing h ^ 2 * ‖Dfw (S.spacing 0 : ℂ) V.toConfig κ (H μ) x‖ ≤
      C * β * S.L ^ 8 * (S.spacing (D.toDomSeq.sc x) / S.spacing h) ^ d := by
  refine hm.cut_sup_bounds hp hβ ?_ hd hd' μ κ
  have hL : 0 ≤ Real.log S.L := Real.log_nonneg (by exact_mod_cast S.L_pos)
  push_cast
  linarith

end LayerCondition

end CoreLean.WilsonLoop
