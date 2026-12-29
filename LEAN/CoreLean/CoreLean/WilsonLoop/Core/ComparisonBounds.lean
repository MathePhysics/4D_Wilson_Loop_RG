module

public import CoreLean.WilsonLoop.Core.ComparisonNumbers
public import CoreLean.WilsonLoop.Core.LinearAverageOne
public import CoreLean.WilsonLoop.Core.PairSpaceUpstreamBridge
public import CoreLean.WilsonLoop.Core.SmallerSupport
public import CoreLean.WilsonLoop.Core.SummationNumbers

/-!
# The bounds of the comparison of two minimisers — `eq:comparison`

`prop:comparison`(ii) of the Core gives a form `𝓗' = 𝓗'(B)`, and `lem:gauged-bound` a gauge
transformation `w`, for rows `B` with values in `𝔤^c`.  The first line of `eq:comparison` bounds the
form at a site `x` by `2B₆ ∑_{c'} e^{-δ₂ d'(y, c'_-)}‖B(c')‖`, `y` the centre of the block of `x`.
Here this line is a structure, `HasComparisonBounds`, for the form and the gauge transformation in
our sequences of domains, and it holds for the family of the proposition at every row, real or
complex.  The second line sums the exponentials (`eq:summation`), for `RM` beyond a bound.  The Core
writes it for the supremum of the rows, with `c₁(½, δ₂)`: this follows from `size_le` and upstream's
`RetainedVariational.retained_comparison_moment_bound`.  Here it is stated for rows which grow with
the distance at the rate `δ₂/2`, which leaves half of the rate for the sum: `c₁(½, δ₂/2)`.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.RowGrowthLE D b δ β y`: seen from the site `y`, the rows `b` on the
  bonds of the layers are at most `β e^{δ d(y, c'_-)}`.
* `CoreLean.WilsonLoop.HasComparisonBounds D V δ C C' b H w`: the first line of `eq:comparison` for
  the form `H` with the number `C`, and that of `lem:gauged-bound` for `w` with the number `C' C`.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.retainedComparisonMoment_le_of_rowGrowthLE`: the second inequality
  of `eq:comparison` for rows of growth `δ/2`.
* `CoreLean.WilsonLoop.HasComparisonBounds.size_le_of_rowGrowthLE`,
  `CoreLean.WilsonLoop.HasComparisonBounds.norm_gauge_sub_one_le_of_rowGrowthLE`: the bounds for
  such rows.
* `CoreLean.RetainedVariational.IsSupportedComparisonOn.hasComparisonBounds`: the family of
  `prop:comparison` has the bounds with `C = 2B₆`, `C' = C_tm`.

## References

* Core, `prop:comparison`, `eq:comparison`, `lem:gauged-bound`, `eq:summation`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational Lattices Finset SequenceIndex WalkLocal WalkFamilies PairConcrete
  BlockFormDirichlet.LayerBump _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
  {D : DomainSeq S e he R}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Rows which grow with the distance -/

namespace DomainSeq

/-- **Rows of growth `δ`** (Core, the use of `eq:comparison` with bonds near and far): seen from the
site `y`, the row at every bond `c'` of the layers is at most `β e^{δ d(y, c'_-)}`. -/
def RowGrowthLE (D : DomainSeq S e he R) (b : LBond D.toSeqDom → Mat) (δ β : ℝ)
    (y : Site S.size) : Prop :=
  ∀ c, ‖b c‖ ≤ β * Real.exp (δ * D.siteDist y ((S.cells c.scale c.2.1).centre (D.lbondSite c)))

/-- **The second inequality of `eq:comparison` for rows of growth `δ/2`** (Core,
`prop:comparison`(ii), with `eq:summation` at the rate `δ/2`): if, seen from the centre `y` of the
block of `x`, `‖b(c')‖ ≤ β e^{(δ/2) d(y, c'_-)}`, then
`Σ_{c'} e^{-δ d(y, c'_-)}‖b(c')‖ ≤ 8 c₁(½, δ/2) β`. -/
theorem retainedComparisonMoment_le_of_rowGrowthLE {δ : ℝ} (hδ : 0 < δ)
    (hRM : S.L ≤ R * S.L ^ e)
    (hr1 : summationR1 S.L (1 / 2) (δ / 2) ≤ ((R * S.L ^ e : ℕ) : ℝ))
    {b : LBond D.toSeqDom → Mat} {x : Site S.size} {β : ℝ} (hβ : 0 ≤ β)
    (hb : D.RowGrowthLE b (δ / 2) β (SmallFieldBlocks.bc D.toDomSeq x)) :
    retainedComparisonMoment D.toSeqDom δ univ b (blockPoint (x.cast D.size_eq_N0)) ≤
      8 * summationC1 S.L (1 / 2) (δ / 2) * β := by
  set y : Bp D.toSeqDom := blockPoint (x.cast D.size_eq_N0) with hy
  have hc (c : LBond D.toSeqDom) :
      ‖b c‖ ≤ β * Real.exp (δ / 2 * D.toSeqDom.dF y.val (initialFine D.toSeqDom c)) := by
    have h := hb c
    change _ ≤ β * Real.exp (δ / 2 * D.siteDist _ (S.levelEmbedding _ _ (D.lbondSite c))) at h
    rwa [siteDist, ← D.bc_toSeqDom_cast, ← D.initialFine_eq_cast_levelEmbedding] at h
  have hsum := retained_background_bond_summation D.toSeqDom (half_pos hδ) hRM hr1 univ y
  have hdist : 0 ≤ retainedDirectionDistance D.toSeqDom univ y.val :=
    Real.sInf_nonneg (by rintro _ ⟨c, -, rfl⟩; exact D.toSeqDom.dF_nonneg _ _)
  have hc1 := summationC1_nonneg S.L (1 / 2) (δ / 2)
  calc retainedComparisonMoment D.toSeqDom δ univ b y
      ≤ ∑ c, Real.exp (-(δ / 2) * D.toSeqDom.dF y.val (initialFine D.toSeqDom c)) * β := by
        refine sum_le_sum fun c _ ↦
          (mul_le_mul_of_nonneg_left (hc c) (Real.exp_nonneg _)).trans_eq ?_
        rw [mul_left_comm, ← Real.exp_add, mul_comm β]
        ring_nf
    _ ≤ 8 * summationC1 S.L (1 / 2) (δ / 2) * β := by
        rw [← sum_mul]
        refine mul_le_mul_of_nonneg_right
          (hsum.trans (mul_le_of_le_one_right (mul_nonneg (by norm_num) hc1) ?_)) hβ
        exact Real.exp_le_one_iff.2 (by nlinarith)

end DomainSeq

/-! ### The bounds of a form and a gauge transformation -/

/-- **The first line of `eq:comparison`** (Core, `prop:comparison`(ii), `lem:gauged-bound`), for a
sequence `D`, a gauge field `V` on the fine lattice and rows `b`: at a site `x` of the layer `j`,
with the centre `y` of its block, the left side of `eq:comparison` for the form `H` in the unit
`a_j` is at most `C ∑_{c'} e^{-δ d(y, c'_-)}‖b(c')‖` (`retainedComparisonMoment`), and `‖w(x) - 1‖`
at most `C'` times this number.  In the Core `C = 2B₆`, `δ = δ₂`. -/
structure HasComparisonBounds (D : DomainSeq S e he R) (V : GField G S.size) (δ C C' : ℝ)
    (b : LBond D.toSeqDom → Mat) (H : Form1 N S.size) (w : Site S.size → GLN) : Prop where
  /-- The first line of `eq:comparison`. -/
  size_le : ∀ x : Site S.size, comparisonFieldSize V H (S.spacing (D.toDomSeq.sc x)) x ≤
    C * retainedComparisonMoment D.toSeqDom δ univ b (blockPoint (x.cast D.size_eq_N0))
  /-- The bound of `w - id` (`lem:gauged-bound`): `C'` times the right side of the first line. -/
  norm_gauge_sub_one_le : ∀ x : Site S.size, ‖(w x : Mat) - 1‖ ≤
    C' * (C * retainedComparisonMoment D.toSeqDom δ univ b (blockPoint (x.cast D.size_eq_N0)))

namespace HasComparisonBounds

variable {V : GField G S.size} {δ C C' : ℝ} {b : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}
  {H : Form1 N S.size} {w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- **`eq:comparison` for rows of growth `δ/2`** (Core, the second line, with `eq:summation` at the
rate `δ/2`): if, seen from the centre `y` of the block of `x`, the rows are at most
`β e^{(δ/2) d(y, c'_-)}`, then the left side of `eq:comparison` at `x` is at most
`8 C c₁(½, δ/2) β`, for `RM ≥ r₁(½, δ/2)`. -/
theorem size_le_of_rowGrowthLE (h : HasComparisonBounds D V δ C C' b H w) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hRM : S.L ≤ R * S.L ^ e) (hr1 : summationR1 S.L (1 / 2) (δ / 2) ≤ ((R * S.L ^ e : ℕ) : ℝ))
    {x : Site S.size} {β : ℝ} (hβ : 0 ≤ β)
    (hb : D.RowGrowthLE b (δ / 2) β (SmallFieldBlocks.bc D.toDomSeq x)) :
    comparisonFieldSize V H (S.spacing (D.toDomSeq.sc x)) x ≤
      8 * C * summationC1 S.L (1 / 2) (δ / 2) * β :=
  (h.size_le x).trans ((mul_le_mul_of_nonneg_left
    (DomainSeq.retainedComparisonMoment_le_of_rowGrowthLE hδ hRM hr1 hβ hb) hC).trans_eq (by ring))

/-- The bound of `w - id` where `size_le_of_rowGrowthLE` bounds `H` (`lem:gauged-bound`). -/
theorem norm_gauge_sub_one_le_of_rowGrowthLE (h : HasComparisonBounds D V δ C C' b H w)
    (hδ : 0 < δ) (hC : 0 ≤ C) (hC' : 0 ≤ C') (hRM : S.L ≤ R * S.L ^ e)
    (hr1 : summationR1 S.L (1 / 2) (δ / 2) ≤ ((R * S.L ^ e : ℕ) : ℝ)) {x : Site S.size} {β : ℝ}
    (hβ : 0 ≤ β) (hb : D.RowGrowthLE b (δ / 2) β (SmallFieldBlocks.bc D.toDomSeq x)) :
    ‖(w x : Mat) - 1‖ ≤ C' * (8 * C * summationC1 S.L (1 / 2) (δ / 2) * β) :=
  (h.norm_gauge_sub_one_le x).trans (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
    (DomainSeq.retainedComparisonMoment_le_of_rowGrowthLE hδ hRM hr1 hβ hb) hC).trans_eq
      (by ring)) hC')

end HasComparisonBounds

/-- **The family of `prop:comparison` has the bounds of `eq:comparison`** (Core,
`prop:comparison`(ii), `lem:gauged-bound`): for a pair `(𝓗', w)` of the proposition over a gauge
field `V`, the form `𝓗'(b)` and the transformation `w(b)` have, at every row `b` with values in
`𝔤^c` and `‖b‖_∞ ≤ ρ`, the bounds of the first line with `C = 2B₆`, `C' = C_tm` and the full rate
`δ₂`. -/
theorem _root_.CoreLean.RetainedVariational.IsSupportedComparisonOn.hasComparisonBounds
    [NeZero N] {hG : G.LieInput} {W : Set (Site (SequenceAverages.N0 D.toSeqDom))}
    {V : GField G S.size} {Q : ComparisonConstants} {Ω : Set (Tor (ellT S.L S.mT))}
    {V₀ : LBond D.toSeqDom → GLN}
    {φ : (LBond D.toSeqDom → Mat) → Form1 N (SequenceAverages.N0 D.toSeqDom)}
    {w : (LBond D.toSeqDom → Mat) → Site (SequenceAverages.N0 D.toSeqDom) → GLN}
    (hφ : IsSupportedComparisonOn D.toSeqDom hG W Ω V₀ (V.toConfig.cast D.size_eq_N0) Q φ w)
    {b : LBond D.toSeqDom → Mat} (hb : b ∈ rowPolydiscC G (LBond D.toSeqDom) Q.ρ) :
    HasComparisonBounds D V Q.δ₂ (2 * Q.B₆) Q.Ctm b (Form1.cast D.size_eq_N0.symm (φ b))
      fun x ↦ w b (x.cast D.size_eq_N0) := by
  refine ⟨fun x ↦ le_trans (le_of_eq ?_) (hφ.size_le b hb (x.cast D.size_eq_N0)),
    fun x ↦ hφ.norm_gauge_sub_one_le hb (x.cast D.size_eq_N0)⟩
  have hHc : φ b = Form1.cast D.size_eq_N0 (Form1.cast D.size_eq_N0.symm (φ b)) := by
    rw [Form1.cast_cast, Form1.cast_rfl]
  rw [D.sc_toSeqDom_cast, D.sp_toSeqDom]
  conv_rhs => rw [hHc]
  simp only [retainedBackgroundGradient, PairConcrete.aC, D.a0_toSeqDom, Dfw_cast, Ds2_D1_cast,
    Lap_cast, Form1.cast_apply_cast, comparisonFieldSize]

end CoreLean.WilsonLoop
