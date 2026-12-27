module

public import CoreLean.WilsonLoop.Core.AxialMinimiser
public import CoreLean.WilsonLoop.Core.BackgroundBaseBridge
public import CoreLean.WilsonLoop.Core.ComparisonBounds
public import CoreLean.WilsonLoop.Core.DeterminingSetBridge
public import CoreLean.WilsonLoop.Core.MeanChainsRegular
public import CoreLean.WilsonLoop.Core.MinimiserComparison
public import CoreLean.WilsonLoop.Core.MinimiserLocality

/-!
# The second minimiser at real data — `prop:comparison`(ii), (iii)

`Core/MinimiserComparison.lean` proves `prop:comparison` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`) for our sequences of domains, with the moved
configurations `(e^{ia₀𝓗'(B)}U)^{w(B)}` in upstream's vocabulary, for rows `B` with values in `𝔤^c`.
This file reads the part on real data in ours, the form in which `lem:localised-background` uses
the proposition: for `B` with values in `𝔤` on the bonds of the lattices `T^{(j)}`, there are a form
`𝓗'` with values in `𝔤` and a gauge transformation `w` such that `(e^{ia₀𝓗'}U)^w` is on `W` a
minimal configuration for the data `e^{iB}V'₀` in the axial gauge of `U`, and `𝓗'` and `w - id`
decay away from the bonds on which `B` does not vanish.

## Main definitions

* `CoreLean.WilsonLoop.IsComparisonMove hr hG D W V a₀ δ C C' B H hH w`: the form `H` and the
  gauge transformation `w` move `V` to the minimal configuration of the data `e^{iB}M^j(V)` on `W`
  in the axial gauge of `V`, with the second line of `eq:comparison`.
* `CoreLean.WilsonLoop.DomainSeq.RowSplitLE`: seen from a site, `B` is at most `β₁` on the bonds
  nearer than `d`, and at most `β₂` on the others.

## Main statements

* `CoreLean.RetainedVariational.IsSupportedComparisonOn.isComparisonMove`,
  `CoreLean.WilsonLoop.IsRestrictionComparison.exists_isComparisonMove`: the conclusions of the
  comparison give such a move for every real `B` of the polydisc.
* `CoreLean.WilsonLoop.ComparisonConstants.ComparesAt.exists_isComparisonMove`:
  **`prop:comparison`(ii), (iii) at real data**, wherever the proposition holds, at its numbers.
* `exists_isComparisonMove_and_hasComparisonBounds`, in the namespaces
  `CoreLean.WilsonLoop.IsRestrictionComparison` and
  `CoreLean.WilsonLoop.ComparisonConstants.ComparesAt`: the same, with both lines of `eq:comparison`
  for the one move.
* `CoreLean.WilsonLoop.DomainSeq.retainedComparisonMoment_lieRows_le`: the second inequality of
  `eq:comparison`, `Σ_{c'} e^{-δd(y, c'_-)}‖B(c')‖ ≤ 8 c₁(½, δ) (β₁ + e^{-δd/2}β₂)`, if the bonds
  nearer than `d` have `‖B(c')‖ ≤ β₁` and the others `‖B(c')‖ ≤ β₂`.
* `CoreLean.WilsonLoop.IsComparisonMove.size_le_of_rowDistGE`: `eq:comparison` as the Core states
  it, the case `β₁ = 0`.
* `CoreLean.WilsonLoop.IsComparisonMove.axialMinimiser_eq`: the moved field is the minimiser in the
  axial gauge (`axialMinimiser`) of the moved data, at the numbers of any `thm:minimiser`.

## Implementation notes

* **The distance to `S`.**  The Core's `d'(y, S)` is the least weighted distance from `y` to an end
  of a bond of `S`, the set of the bonds with `B(c') ≠ 0`.  The bounds are stated for every `d`
  which is at most the distance from `y` to the first end of each bond of `S`
  (`DomainSeq.RowDistGE`), so there is no convention for `S = ∅`, and a lower bound of the distance
  to both ends is enough.
* **Two sets of bonds.**  The Core uses `eq:comparison` also when `B` is small, and not `0`, on the
  bonds near `x` (the proof of `lem:two-minimisers`(ii), and after `eq:old-tests-boundary`), by
  splitting the sum over the bonds.  The bounds of `IsComparisonMove` are stated in this form
  (`DomainSeq.RowSplitLE`), with the same constant; `size_le_of_rowDistGE` is the Core's form.
* **The two lines of `eq:comparison`.**  `IsComparisonMove` has the second line, which its users
  need, with the number `C` and no condition on `RM`.  The first line, the sum
  `2B₆ ∑_{c'} e^{-δ₂ d(y, c'_-)}‖B(c')‖` at the full rate `δ₂`, is `HasComparisonBounds` at the rows
  `D.lieRows hG B`; the second follows from it for `RM ≥ r₁(½, δ₂)`, in the proof of
  `IsSupportedComparisonOn.isComparisonMove`.
* **The orbit.**  `IsComparisonMove.isCritical_iff` is `thm:minimiser`(ii) on the support for the
  data `e^{iB}V'₀`; with `isAxialGaugeOf` it identifies the configuration with every critical
  configuration of the same data in the axial gauge of `U`, also with the minimiser at another
  cutoff `a^v_0` (`IsComparisonMove.axialMinimiser_eq`).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedVariational Lattices Finset PairConcrete WalkFamilies
  _root_.CoreLean.GaugeGroup SequenceIndex WalkLocal BlockFormDirichlet.LayerBump

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
  [NeZero R] (D : DomainSeq S e he R)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The second inequality of `eq:comparison` -/

/-- **The two sets of bonds of a function `B`** (Core, the use of `eq:comparison` in the proof of
`lem:two-minimisers`(ii) and after `eq:old-tests-boundary`): seen from the site `y`, every bond `c'`
of the layers has `‖B(c')‖ ≤ β₁`, or lies at a weighted distance `d(y, c'_-) ≥ d` and has
`‖B(c')‖ ≤ β₂`.  The case `β₁ = 0` is `DomainSeq.RowDistGE` with `‖B‖_∞ ≤ β₂`
(`DomainSeq.RowDistGE.rowSplitLE`). -/
def DomainSeq.RowSplitLE {hG : G.LieInput} (D : DomainSeq S e he R)
    (B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG) (β₁ d β₂ : ℝ) (y : Site S.size) :
    Prop :=
  ∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, ‖LieSpace.val (B j b)‖ ≤ β₁ ∨
    (d ≤ D.siteDist y ((S.cells j hj).centre b.2) ∧ ‖LieSpace.val (B j b)‖ ≤ β₂)

omit [NeZero N] in
variable {D} in
/-- **`d'(y, S) ≥ d` splits the bonds** (`DomainSeq.RowSplitLE` with `β₁ = 0`): a bond of the
layers has `B(c') = 0`, or lies at the weighted distance `d(y, c'_-) ≥ d`, and `‖B(c')‖ ≤ β`
there. -/
theorem DomainSeq.RowDistGE.rowSplitLE {hG : G.LieInput}
    {B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG} {d β : ℝ} {y : Site S.size}
    (h : D.RowDistGE B d y) (hβ : ∀ j b, ‖LieSpace.val (B j b)‖ ≤ β) :
    D.RowSplitLE B 0 d β y := fun j hj b hb ↦ by
  by_cases hB : B j b = 0
  · exact Or.inl (by rw [hB, map_zero, norm_zero])
  · exact Or.inr ⟨h j hj b hb hB, hβ j b⟩

omit [NeZero N] in
variable {D} in
/-- The two sets seen from `y'`: the distance `d - d(y, y')`, by the triangle inequality. -/
theorem DomainSeq.RowSplitLE.of_siteDist_le {hG : G.LieInput}
    {B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG} {β₁ d β₂ t : ℝ} {y y' : Site S.size}
    (h : D.RowSplitLE B β₁ d β₂ y) (ht : D.siteDist y y' ≤ t) :
    D.RowSplitLE B β₁ (d - t) β₂ y' := fun j hj b hb ↦
  (h j hj b hb).imp_right fun ⟨h₁, h₂⟩ ↦
    ⟨by linarith [D.siteDist_triangle y y' ((S.cells j hj).centre b.2)], h₂⟩

/-- Upstream's `RetainedVariational.retained_comparison_moment_bound` for rows with `‖b‖_∞ ≤ β`
which vanish within the weighted distance `d` of `y`. -/
private theorem retainedComparisonMoment_le_of_forall_le (T : SeqDom) {δ : ℝ} (hδ : 0 < δ)
    (hRM : T.L ≤ T.R * T.L ^ T.mM)
    (hr1 : T.toContSeq.r1 (1 / 2) δ ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ)) (b : LBond T → Mat) (y : Bp T)
    {β d : ℝ} (hβ₀ : 0 ≤ β) (hβ : ∀ c, ‖b c‖ ≤ β)
    (hd : ∀ c, b c ≠ 0 → d ≤ T.dF y.val (initialFine T c)) :
    retainedComparisonMoment T δ univ b y ≤
      8 * T.toContSeq.c1 (1 / 2) δ * Real.exp (-(δ / 2 * d)) * β := by
  classical
  set s := univ.filter fun c ↦ b c ≠ 0 with hs
  have hsum : retainedComparisonMoment T δ univ b y = retainedComparisonMoment T δ s b y := by
    refine (sum_subset (filter_subset _ _) fun c _ hc ↦ ?_).symm
    rw [mem_filter, not_and, not_not] at hc
    rw [hc (mem_univ c), norm_zero, mul_zero]
  have hc1 := c1_nonneg (S := T) (1 / 2) δ
  rw [hsum]
  rcases s.eq_empty_or_nonempty with h0 | hne
  · rw [h0, retainedComparisonMoment, sum_empty]
    positivity
  refine (retained_comparison_moment_bound T hδ hRM hr1 s _ _).trans ?_
  have hdist : d ≤ retainedDirectionDistance T s y.val := by
    refine le_csInf (hne.to_set.image _) ?_
    rintro _ ⟨c, hc, rfl⟩
    exact hd c (mem_filter.1 hc).2
  have hexp : Real.exp (-(δ / 2) * retainedDirectionDistance T s y.val) ≤
      Real.exp (-(δ / 2 * d)) := Real.exp_le_exp.2 (by nlinarith)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity))
    ((pi_norm_le_iff_of_nonneg hβ₀).2 hβ) (norm_nonneg _) (by positivity)

/-- **The second inequality of `eq:comparison`, for two sets of bonds** (Core,
`prop:comparison`(ii), with `eq:summation`): for `δ > 0` and `RM ≥ r₁(½, δ)`, and a function `B` on
the bonds with values in `𝔤`, if, seen from the centre `y` of the block of `x`, every bond `c'` of
the layers has `‖B(c')‖ ≤ β₁`, or `d(y, c'_-) ≥ d` and `‖B(c')‖ ≤ β₂` (`DomainSeq.RowSplitLE`), then
`Σ_{c'} e^{-δd(y, c'_-)}‖B(c')‖ ≤ 8 c₁(½, δ) (β₁ + e^{-δd/2}β₂)`.  The Core's inequality is the case
`β₁ = 0`; the bonds of the first set are summed with the distance `0`, so the constant is the same.
From upstream's `RetainedVariational.retained_comparison_moment_bound`. -/
theorem DomainSeq.retainedComparisonMoment_lieRows_le (hG : G.LieInput) {δ : ℝ} (hδ : 0 < δ)
    (hRM : S.L ≤ R * S.L ^ e)
    (hr1 : D.toSeqDom.toContSeq.r1 (1 / 2) δ ≤ ((R * S.L ^ e : ℕ) : ℝ))
    {B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG} (x : Site S.size) {β₁ d β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hB : D.RowSplitLE B β₁ d β₂ (SmallFieldBlocks.bc D.toDomSeq x)) :
    retainedComparisonMoment D.toSeqDom δ univ (D.lieRows hG B)
        (blockPoint (x.cast D.size_eq_N0)) ≤
      8 * D.toSeqDom.toContSeq.c1 (1 / 2) δ * (β₁ + Real.exp (-(δ / 2 * d)) * β₂) := by
  classical
  set b := D.lieRows hG B with hb
  set y : Bp D.toSeqDom := blockPoint (x.cast D.size_eq_N0) with hy
  -- the two sets, for the rows
  have hB' : ∀ c, ‖b c‖ ≤ β₁ ∨ (d ≤ D.toSeqDom.dF y.val (initialFine D.toSeqDom c) ∧ ‖b c‖ ≤ β₂) :=
    fun c ↦ by
      have h := hB _ _ _ (D.mem_layerBonds_lbondSite c)
      change _ ∨ (d ≤ D.siteDist _ (S.levelEmbedding _ _ (D.lbondSite c)) ∧ _) at h
      rwa [DomainSeq.siteDist, ← D.bc_toSeqDom_cast, ← D.initialFine_eq_cast_levelEmbedding] at h
  set b₁ : LBond D.toSeqDom → Mat := fun c ↦ if ‖b c‖ ≤ β₁ then b c else 0 with hb₁
  set b₂ : LBond D.toSeqDom → Mat := fun c ↦ if ‖b c‖ ≤ β₁ then 0 else b c with hb₂
  have hsplit : retainedComparisonMoment D.toSeqDom δ univ b y =
      retainedComparisonMoment D.toSeqDom δ univ b₁ y +
        retainedComparisonMoment D.toSeqDom δ univ b₂ y := by
    simp only [retainedComparisonMoment, ← sum_add_distrib, ← mul_add]
    refine sum_congr rfl fun c _ ↦ ?_
    by_cases h : ‖b c‖ ≤ β₁ <;> simp [hb₁, hb₂, h]
  have h₁ := retainedComparisonMoment_le_of_forall_le D.toSeqDom hδ hRM hr1 b₁ y (d := 0) hβ₁
    (fun c ↦ by
      by_cases h : ‖b c‖ ≤ β₁
      · simpa only [hb₁, ite_eq_left h] using h
      · simpa only [hb₁, ite_eq_right h, norm_zero] using hβ₁)
    fun c _ ↦ D.toSeqDom.dF_nonneg _ _
  have h₂ := retainedComparisonMoment_le_of_forall_le D.toSeqDom hδ hRM hr1 b₂ y (d := d) hβ₂
    (fun c ↦ by
      by_cases h : ‖b c‖ ≤ β₁
      · simpa only [hb₂, ite_eq_left h, norm_zero] using hβ₂
      · simpa only [hb₂, ite_eq_right h] using ((hB' c).resolve_left h).2)
    fun c hc ↦ ((hB' c).resolve_left fun h ↦ hc (ite_eq_left h)).1
  rw [mul_zero, neg_zero, Real.exp_zero, mul_one] at h₁
  rw [hsplit]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

/-! ### The move to the second minimiser -/

variable {D} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}

/-- **The move to the minimal configuration of the data `e^{iB}V'₀`** (Core,
`prop:comparison`(ii), (iii) at real `B`), for a sequence `D` with the support `W` and a field `V`,
`V'₀ = M^j(V)`: a form `H` with values in `𝔤` and a gauge transformation `w` such that
`(e^{ia₀H}V)^w` (`GField.spacingMove`) is on `W` a minimal configuration for the data in the class
`𝔘_W(a₀)`, is in the axial gauge of `V`, `w` is `1` at the sites of the layer `0`, and `H` and
`w - id` satisfy the second line of `eq:comparison` and the bound of `lem:gauged-bound` with the
numbers `C`, `C'` and the rate `δ`.

The first line of `eq:comparison`, the sum over the bonds at the full rate, is
`HasComparisonBounds`; `IsRestrictionComparison.exists_isComparisonMove_and_hasComparisonBounds`
gives both for one move. -/
structure IsComparisonMove (hr : G.IsLogRadius r) (hG : G.LieInput) (D : DomainSeq S e he R)
    (W : Finset (Site S.size)) (V : GField G S.size) (a₀ δ C C' : ℝ)
    (B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG) (H : Form1 N S.size)
    (hH : ∀ μ x, H μ x ∈ G.lie) (w : Site S.size → G.carrier) : Prop where
  /-- The moved field is on `W` a minimal configuration for `e^{iB}V'₀` (iii). -/
  isMinimal : IsMinimal hr D W hG a₀ (Data.expMul hG B (Data.averages hr V))
    (SupportField.restrict W (V.spacingMove hH w))
  /-- The critical fields of the class `𝔘_W(a₀)` for `e^{iB}V'₀` are its orbit under `𝒢_𝐁`
  (`thm:minimiser`(ii) on the support). -/
  isCritical_iff : ∀ U', IsCritical hr D W hG a₀ (Data.expMul hG B (Data.averages hr V)) U' ↔
    U' ∈ MulAction.orbit (D.detGauges G) (SupportField.restrict W (V.spacingMove hH w))
  /-- The moved field is in the axial gauge of `V`, for the mean transports (iii). -/
  isAxialGaugeOf : D.IsAxialGaugeOf (TransportRule.mean S hr hG) hr V (V.spacingMove hH w)
  /-- `w` is `1` at the sites of the layer `0`: it is admissible (`def:landau-gauge`), that is, its
  averages are `1` at the points of the determining set, and at a point of the layer `0` the average
  is the value of `w`. -/
  gauge_eq_one : ∀ x ∉ D.Ω 1, w x = 1
  /-- The second line of `eq:comparison` for `H` (ii), at a site `x` with the centre `y` of its
  block: if every bond `c'` of the layers has `‖B(c')‖ ≤ β₁`, or a weighted distance `≥ d` from `y`
  and `‖B(c')‖ ≤ β₂` (`DomainSeq.RowSplitLE`), the left side is at most `C (β₁ + e^{-δd/2}β₂)`. -/
  size_le : ∀ (x : Site S.size) (β₁ d β₂ : ℝ), 0 ≤ β₁ → 0 ≤ β₂ →
    D.RowSplitLE B β₁ d β₂ (SmallFieldBlocks.bc D.toDomSeq x) →
    comparisonFieldSize V H (S.spacing (D.toDomSeq.sc x)) x ≤
      C * (β₁ + Real.exp (-(δ / 2 * d)) * β₂)
  /-- The bound of `w - id` at the same sites (`lem:gauged-bound`). -/
  norm_gauge_sub_one_le : ∀ (x : Site S.size) (β₁ d β₂ : ℝ), 0 ≤ β₁ → 0 ≤ β₂ →
    D.RowSplitLE B β₁ d β₂ (SmallFieldBlocks.bc D.toDomSeq x) →
    ‖((w x : GLN) : Mat) - 1‖ ≤ C' * (C * (β₁ + Real.exp (-(δ / 2 * d)) * β₂))

namespace IsComparisonMove

variable {hG : G.LieInput} {W : Finset (Site S.size)} {V : GField G S.size} {a₀ δ C C' : ℝ}
  {B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG} {H : Form1 N S.size}
  {hH : ∀ μ x, H μ x ∈ G.lie} {w : Site S.size → G.carrier}

omit [NeZero N] in
/-- **The bound `eq:comparison`** (Core, `prop:comparison`(ii)): the left side at a site `x` with
the centre `y` of its block is at most `C e^{-δd/2}β`, if `‖B‖_∞ ≤ β` and the weighted distance
from `y` to the bonds with `B(c') ≠ 0` is at least `d`. -/
theorem size_le_of_rowDistGE (h : IsComparisonMove hr hG D W V a₀ δ C C' B H hH w)
    {x : Site S.size} {d β : ℝ} (hx : D.RowDistGE B d (SmallFieldBlocks.bc D.toDomSeq x))
    (hβ : ∀ j b, ‖LieSpace.val (B j b)‖ ≤ β) :
    comparisonFieldSize V H (S.spacing (D.toDomSeq.sc x)) x ≤
      C * Real.exp (-(δ / 2 * d)) * β := by
  have := h.size_le x 0 d β le_rfl ((norm_nonneg _).trans (hβ 0 (0, 0))) (hx.rowSplitLE hβ)
  rwa [zero_add, ← mul_assoc] at this

omit [NeZero N] in
/-- The bound of `w - id` where `size_le_of_rowDistGE` bounds `H` (`lem:gauged-bound`). -/
theorem norm_gauge_sub_one_le_of_rowDistGE (h : IsComparisonMove hr hG D W V a₀ δ C C' B H hH w)
    {x : Site S.size} {d β : ℝ} (hx : D.RowDistGE B d (SmallFieldBlocks.bc D.toDomSeq x))
    (hβ : ∀ j b, ‖LieSpace.val (B j b)‖ ≤ β) :
    ‖((w x : GLN) : Mat) - 1‖ ≤ C' * (C * Real.exp (-(δ / 2 * d)) * β) := by
  have := h.norm_gauge_sub_one_le x 0 d β le_rfl ((norm_nonneg _).trans (hβ 0 (0, 0)))
    (hx.rowSplitLE hβ)
  rwa [zero_add, ← mul_assoc C] at this

end IsComparisonMove

/-- **The family of the comparison at a real row is a move to the minimal configuration** (Core,
`prop:comparison`(ii), (iii)): for a pair `(𝓗', w)` of the proposition on a sequence with
`2L ≤ RM` and `RM ≥ r₁(½, δ₂)`, over the restriction of `V` to a set `W` with the collar `2 a₁`, a
minimal configuration, and a function `B` with values in `𝔤` and `‖B‖_∞ ≤ ρ`, the values `𝓗'(B)`
and `w(B)` are the move to the minimal configuration of `e^{iB}V'₀` with the numbers
`C = 16 B₆ c₁(½, δ₂)` and `C' = C_tm`.  The second line of `eq:comparison` is derived here from the
first, `IsSupportedComparisonOn.hasComparisonBounds`, which holds for the same form and gauge
transformation. -/
theorem _root_.CoreLean.RetainedVariational.IsSupportedComparisonOn.isComparisonMove
    {hG : G.LieInput} {W : Finset (Site S.size)} {V : GField G S.size} {Q : ComparisonConstants}
    {Ω : Set (Tor (ellT S.L S.mT))}
    {φ : (LBond D.toSeqDom → Mat) → Form1 N (SequenceAverages.N0 D.toSeqDom)}
    {w : (LBond D.toSeqDom → Mat) → Site (SequenceAverages.N0 D.toSeqDom) → GLN}
    (hφ : IsSupportedComparisonOn D.toSeqDom hG
      (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) Ω
      ((Data.averages hr V).toLayer D) (V.toConfig.cast D.size_eq_N0) Q φ w)
    (hmin₀ : IsMinimal hr D W hG Q.a₀ (Data.averages hr V) (SupportField.restrict W V))
    (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hW : D.HasCollar W)
    (hc : Q.a₀ ≤ regAvgSmallConst G r S.L)
    (hr1 : D.toSeqDom.toContSeq.r1 (1 / 2) Q.δ₂ ≤ ((R * S.L ^ e : ℕ) : ℝ))
    {B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG}
    (hB : ∀ j b, ‖LieSpace.val (B j b)‖ ≤ Q.ρ) :
    ∃ (hH : _) (hw : ∀ x, w (D.lieRows hG B) x ∈ G.carrier), IsComparisonMove hr hG D W V Q.a₀ Q.δ₂
      (16 * Q.B₆ * D.toSeqDom.toContSeq.c1 (1 / 2) Q.δ₂) Q.Ctm B
      (Form1.cast D.size_eq_N0.symm (φ (D.lieRows hG B))) hH
      (fun y ↦ ⟨w (D.lieRows hG B) (y.cast D.size_eq_N0), hw _⟩) := by
  have ha₀ := Q.a₀_pos.le
  have hB₆ := Q.B₆_nonneg
  have hcoll : SupportCollar D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) :=
    DomainSeq.supportCollar_iff.2 hW
  have hΩW : D.Ω 1 ⊆ W := hW.Ω_one_subset
  have hBt : D.lieRows hG B ∈ rowPolydisc G _ Q.ρ := mem_rowPolydisc.2
    ⟨DomainSeq.lieRows_mem_lie B, D.norm_lieRows_le Q.ρ_pos.le hB⟩
  have hBC := rowPolydisc_subset_rowPolydiscC hBt
  have hd := D.size_eq_N0
  set Hf : Form1 N S.size := Form1.cast hd.symm (φ (D.lieRows hG B)) with hHdef
  have hHf : ∀ μ x, Hf μ x ∈ G.lie := fun μ x ↦ by
    rw [hHdef, Form1.cast_apply_eq]
    exact hφ.mem_lie _ hBt _ _
  have hHc : Form1.cast hd Hf = φ (D.lieRows hG B) := by
    rw [hHdef, Form1.cast_cast, Form1.cast_rfl]
  have hw := hφ.gauge_mem_carrier _ hBt
  set U : GField G S.size :=
    V.spacingMove hHf fun y ↦ ⟨w (D.lieRows hG B) (y.cast hd), hw _⟩ with hU
  have hUc : U.toConfig.cast hd = (AverageHolo.moveC (V.toConfig.cast hd)
      (PairConcrete.aC D.toSeqDom • φ (D.lieRows hG B))).gauge (w (D.lieRows hG B)) := by
    rw [hU, GField.cast_toConfig_gauge_spacing_move D V hHf hw, hHc]
  have hminU := hφ.minimalField _ hBt
  rw [← DomainSeq.toLayer_expMul, ← hUc, ← SupportField.toSupported_restrict] at hminU
  have hmin := (supportedMinimalField_toSupported_iff hr hRM hcoll hG ha₀ hc).1 hminU
  -- the first line of `eq:comparison`, and the second from it
  have hbds := hφ.hasComparisonBounds hBC
  have hbd : ∀ (x : Site S.size) (β₁ d β₂ : ℝ), 0 ≤ β₁ → 0 ≤ β₂ →
      D.RowSplitLE B β₁ d β₂ (SmallFieldBlocks.bc D.toDomSeq x) →
      2 * Q.B₆ * retainedComparisonMoment D.toSeqDom Q.δ₂ univ (D.lieRows hG B)
        (blockPoint (x.cast D.size_eq_N0)) ≤
      16 * Q.B₆ * D.toSeqDom.toContSeq.c1 (1 / 2) Q.δ₂ *
        (β₁ + Real.exp (-(Q.δ₂ / 2 * d)) * β₂) :=
    fun x β₁ d β₂ hβ₁ hβ₂ hx ↦ (mul_le_mul_of_nonneg_left
      (D.retainedComparisonMoment_lieRows_le hG Q.δ₂_pos (by omega) hr1 x hβ₁ hβ₂ hx)
      (by positivity)).trans_eq (by ring)
  refine ⟨hHf, hw, hmin, fun U' ↦ ?_, ?_,
    fun x hx ↦ Subtype.ext ?_, fun x β₁ d β₂ hβ₁ hβ₂ hx ↦ ?_, fun x β₁ d β₂ hβ₁ hβ₂ hx ↦ ?_⟩
  · have hα' := hφ.minimalOrbit _ hBt
    rw [← DomainSeq.toLayer_expMul] at hα'
    obtain ⟨X, hXreg, -, horb, hcr⟩ := hα'
    obtain ⟨U₀, rfl⟩ : X ∈ Set.range (SupportField.toSupported (G := G) (D := W) D.toSeqDom hd) :=
      (SupportField.range_toSupported D.toSeqDom hd).symm ▸ hXreg.1
    have horb' : ∀ X' : SupportField G W, IsCritical hr D W hG Q.a₀
        (Data.expMul hG B (Data.averages hr V)) X' ↔ X' ∈ MulAction.orbit (D.detGauges G) U₀ :=
      fun X' ↦ by
        rw [isCritical_iff_supported hRM hcoll ha₀ hc, D.mem_orbit_detGauges_iff_toSupported]
        exact horb _
    have hUcr := (horb _).1 ⟨hminU.1, hminU.2.1, hcr _ hminU⟩
    rw [horb', MulAction.orbit_eq_iff.2 (D.mem_orbit_detGauges_iff_toSupported.2 hUcr)]
  · rw [DomainSeq.MeanChains.isAxialGaugeOf_iff_inAxialGauge
      (DomainSeq.meanChains_of_restrict_mem_regularFields hΩW ha₀ hc hmin₀.1.1)
      (DomainSeq.meanChains_of_restrict_mem_regularFields hΩW ha₀ hc hmin.1.1)]
    exact hUc ▸ hφ.inAxialGauge _ hBC
  · have hmem : (S.cells 0 (Nat.zero_le _)).cubeOf x ∈ D.layer 0 (Nat.zero_le _) := by
      rw [D.mem_layer, Scales.centre_cubeOf_zero, D.Ω_zero]
      exact mem_sdiff.2 ⟨mem_univ x, hx⟩
    have h : w _ (SFCov.ups _ _ _ 0 (SequenceAverages.crd D.toSeqDom 0 _)) = 1 :=
      hφ.admissible _ hBt ⟨_, (D.mem_detSet_iff (Nat.zero_le _) _).2 hmem⟩
    rwa [D.ups_crd_emb_centre (Nat.zero_le _), Scales.centre_cubeOf_zero] at h
  · exact (hbds.size_le x).trans (hbd x β₁ d β₂ hβ₁ hβ₂ hx)
  · exact (hbds.norm_gauge_sub_one_le x).trans
      (mul_le_mul_of_nonneg_left (hbd x β₁ d β₂ hβ₁ hβ₂ hx) Q.Ctm_pos.le)

/-- **The minimal configurations of real moved data, with both lines of `eq:comparison`** (Core,
`prop:comparison`(ii), (iii)): in the setting of `IsRestrictionComparison.exists_isComparisonMove`
there is one move `(H, w)` to the minimal configuration of `e^{iB}V'₀` which has the second line of
`eq:comparison` with the number `16 B₆ c₁(½, δ₂)` (`IsComparisonMove`), and the first line, the sum
over the bonds at the full rate `δ₂`, with the number `2 B₆` (`HasComparisonBounds`). -/
theorem IsRestrictionComparison.exists_isComparisonMove_and_hasComparisonBounds {hG : G.LieInput}
    {W : Finset (Site S.size)} {V : GField G S.size} {Q : ComparisonConstants} {ε : ℝ}
    (h : IsRestrictionComparison hG hr D W V Q ε)
    (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hW : D.HasCollar W)
    (hc : Q.a₀ ≤ regAvgSmallConst G r S.L)
    (hr1 : D.toSeqDom.toContSeq.r1 (1 / 2) Q.δ₂ ≤ ((R * S.L ^ e : ℕ) : ℝ))
    {B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG}
    (hB : ∀ j b, ‖LieSpace.val (B j b)‖ ≤ Q.ρ) :
    ∃ H hH w, IsComparisonMove hr hG D W V Q.a₀ Q.δ₂
        (16 * Q.B₆ * D.toSeqDom.toContSeq.c1 (1 / 2) Q.δ₂) Q.Ctm B H hH w ∧
      HasComparisonBounds D V Q.δ₂ (2 * Q.B₆) Q.Ctm (D.lieRows hG B) H fun x ↦ (w x : GLN) := by
  obtain ⟨hmin₀, -, Ω, φ, w, hφ⟩ := h
  obtain ⟨hH, hw, h⟩ := hφ.isComparisonMove hmin₀ hRM hW hc hr1 hB
  exact ⟨_, hH, _, h, hφ.hasComparisonBounds (rowPolydisc_subset_rowPolydiscC (mem_rowPolydisc.2
    ⟨DomainSeq.lieRows_mem_lie B, D.norm_lieRows_le Q.ρ_pos.le hB⟩))⟩

/-- **The minimal configurations of real moved data, from the comparison** (Core,
`prop:comparison`(ii), (iii)): under the conclusions of the proposition on a sequence with
`2L ≤ RM` and `RM ≥ r₁(½, δ₂)`, for the restriction of `V` to a set `W` with the collar `2 a₁`, and
a function `B` with values in `𝔤` and `‖B‖_∞ ≤ ρ`, there is a move to the minimal configuration of
`e^{iB}V'₀` with the numbers `C = 16 B₆ c₁(½, δ₂)` and `C' = C_tm`. -/
theorem IsRestrictionComparison.exists_isComparisonMove {hG : G.LieInput}
    {W : Finset (Site S.size)} {V : GField G S.size} {Q : ComparisonConstants} {ε : ℝ}
    (h : IsRestrictionComparison hG hr D W V Q ε)
    (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hW : D.HasCollar W)
    (hc : Q.a₀ ≤ regAvgSmallConst G r S.L)
    (hr1 : D.toSeqDom.toContSeq.r1 (1 / 2) Q.δ₂ ≤ ((R * S.L ^ e : ℕ) : ℝ))
    {B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG}
    (hB : ∀ j b, ‖LieSpace.val (B j b)‖ ≤ Q.ρ) :
    ∃ H hH w, IsComparisonMove hr hG D W V Q.a₀ Q.δ₂
      (16 * Q.B₆ * D.toSeqDom.toContSeq.c1 (1 / 2) Q.δ₂) Q.Ctm B H hH w := by
  obtain ⟨H, hH, w, h, -⟩ := h.exists_isComparisonMove_and_hasComparisonBounds hRM hW hc hr1 hB
  exact ⟨H, hH, w, h⟩

/-- **The moved field is the minimiser of the moved data** (Core, `prop:comparison`(iii), as used in
`lem:localised-background`(i)): if `V` is in the axial gauge and the data `e^{iB}V'₀` are regular on
`W` with a constant `0 ≤ ε₁ ≤ a^v_1`, `B₃ε₁ ≤ a₀`, then the move takes `V` to the minimiser in the
axial gauge of these data at the numbers `a^v_0`, `a^v_1`, `B₃` of `thm:minimiser`.

The class `𝔘_W(a₀)` of the comparison and `𝔘_W(a^v_0)` need not be related: the minimiser is
critical in the first (`DomainSeq.MinimiserUniquenessHyp.isCritical_axialMinimiser_of_le`), where
the critical fields are one orbit (`IsComparisonMove.isCritical_iff`), and the axial gauge fixes the
element of the orbit (`lem:axial-representative`). -/
theorem IsComparisonMove.axialMinimiser_eq {hG : G.LieInput} {W : Finset (Site S.size)}
    {V : GField G S.size} {a₀ δ C C' : ℝ} {B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG}
    {H : Form1 N S.size} {hH : ∀ μ x, H μ x ∈ G.lie} {w : Site S.size → G.carrier}
    (h : IsComparisonMove hr hG D W V a₀ δ C C' B H hH w)
    (hax : D.IsAxialGauge (TransportRule.mean S hr hG) hr V) {a₀v a₁v B₃ : ℝ}
    (hK : D.MinimiserHyp hr W hG a₀v a₁v B₃) {ε₁ : ℝ} (hε₁₀ : 0 ≤ ε₁) (hε₁ : ε₁ ≤ a₁v)
    (hV : IsRegularData hr D W (Data.expMul hG B (Data.averages hr V)) ε₁)
    (ha₀ : B₃ * ε₁ ≤ a₀) :
    axialMinimiser hr D W hG (TransportRule.mean S hr hG) a₀v a₁v
        (Data.expMul hG B (Data.averages hr V)) =
      SupportField.restrict W (V.spacingMove hH w) := by
  obtain ⟨u, hu, hUu⟩ := DomainSeq.mem_orbit_detGauges_iff.1 ((h.isCritical_iff _).1
    (hK.isCritical_axialMinimiser_of_le (TransportRule.mean S hr hG) hε₁₀ hε₁ hV ha₀))
  have hax₁ := hK.isAxialGaugeOn_axialMinimiser (TransportRule.mean S hr hG) (hV.mono hε₁)
  rw [hUu] at hax₁ ⊢
  refine hK.containsΩOneBonds.gauge_eq_self hu ?_ hax₁
  exact (DomainSeq.isAxialGauge_congr hK.containsΩOneBonds.Ω_one_subset fun _ hb ↦
      ((SupportField.extend_of_mem _ (SupportField.restrict W _) hb).trans rfl).symm).1
    (hax.isAxialGaugeOf_iff.1 h.isAxialGaugeOf)

/-- **Comparison of two minimisers at real data, with both lines of `eq:comparison`** (Core,
`prop:comparison`(ii), (iii)): `ComparisonConstants.ComparesAt.exists_isComparisonMove`, where the
one move `(H, w)` has also the first line of `eq:comparison`, the sum over the bonds at the full
rate `δ₂`, with the Core's number `2 B₆`, and `C_tm` for `w - id` (`HasComparisonBounds`).
The proof takes for `C` the Core's `16 B₆ c₁(½, δ₂)`, with the number `c₁` of the torus of the
scale factor `L` (`IsRestrictionComparison.exists_isComparisonMove`, where `C` is explicit), and
`ϱ ≥ Q.ϱ` contains the condition `R'M' ≥ r₁(½, δ₂)` of `eq:summation`. -/
theorem ComparisonConstants.ComparesAt.exists_isComparisonMove_and_hasComparisonBounds
    {hG : G.LieInput} {L m₁ R₂ : ℕ} {Q : ComparisonConstants}
    (h : Q.ComparesAt hG hr L m₁ R₂) (hR₂ : 2 * L ≤ R₂) :
    ∃ ϱ C : ℝ, 0 ≤ C ∧
      HoldsOnSupportsAt L m₁ R₂ fun {S e' _ R' _} D' W ↦ ϱ ≤ ((R' * S.L ^ e' : ℕ) : ℝ) →
        ∀ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R] ⦃D : DomainSeq S e he R⦄
          ⦃W₁ : Finset (Site S.size)⦄ ⦃V₁ : Data G S⦄ ⦃U : SupportField G W₁⦄ ⦃ε : ℝ⦄,
          IsComparisonSetting hG hr D W₁ D' W V₁ U Q ε →
        ∀ ⦃B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG⦄,
          (∀ j b, ‖LieSpace.val (B j b)‖ ≤ Q.ρ) →
          ∃ H hH w, IsComparisonMove hr hG D' W (U.extend 1) Q.a₀ Q.δ₂ C Q.Ctm B H hH w ∧
            HasComparisonBounds D' (U.extend 1) Q.δ₂ (2 * Q.B₆) Q.Ctm (D'.lieRows hG B) H
              fun x ↦ (w x : GLN) := by
  obtain ⟨hac, -, h⟩ := h
  by_cases hL : Odd L ∧ 3 ≤ L
  swap
  · -- there are no sequences of such a scale factor
    exact ⟨0, 0, le_rfl, .of_not_odd_and_three_le hL⟩
  set T := SeqDom.torus L hL.1 hL.2 with hT
  have hc1 : 0 ≤ T.toContSeq.c1 (1 / 2) Q.δ₂ := c1_nonneg _ _
  have hB₆ := Q.B₆_nonneg
  refine ⟨max Q.ϱ (T.toContSeq.r1 (1 / 2) Q.δ₂), 16 * Q.B₆ * T.toContSeq.c1 (1 / 2) Q.δ₂,
    by positivity, ?_⟩
  intro S e' he' R' _ D' hD' heM₁ W hϱ e he R _ D W₁ V₁ U ε hX B hB
  obtain rfl : S.L = L := hD'.L_eq
  have hpow := pow_pos S.L_pos m₁
  have hM : 2 ≤ R₂ * S.L ^ m₁ :=
    (by omega : 2 ≤ R₂).trans (Nat.le_mul_of_pos_right _ hpow)
  have hRM' : 2 * S.L ≤ R' * S.L ^ e' :=
    (hR₂.trans (Nat.le_mul_of_pos_right _ hpow)).trans hD'.R₂_mul_pow_le
  exact (h D' hD' heM₁ W ((le_max_left _ _).trans hϱ)
    hX).exists_isComparisonMove_and_hasComparisonBounds hRM' (W.hasCollar hM) hac
    ((le_max_right _ _).trans hϱ) hB

/-- **Comparison of two minimisers at real data** (Core, `prop:comparison`(ii), (iii)): if
`prop:comparison` holds at the numbers `Q`, the block size `M₁ = L^{m₁}` and a width `R₂ ≥ 2L`
(`ComparisonConstants.ComparesAt`), there are numbers `ϱ` and `C` with the following property.  In
every setting of the proposition (`IsComparisonSetting`) on a support `W` of a sequence `D'` with
`R'M' ≥ ϱ`, for every function `B` on the bonds with values in `𝔤` and `‖B‖_∞ ≤ ρ`, there is a move
of `U` to the minimal configuration on `W` of the data `e^{iB}V'₀` in the axial gauge of `U`
(`IsComparisonMove`), with the rate `δ₂` of `Q`.
The numbers are those of `exists_isComparisonMove_and_hasComparisonBounds`. -/
theorem ComparisonConstants.ComparesAt.exists_isComparisonMove {hG : G.LieInput} {L m₁ R₂ : ℕ}
    {Q : ComparisonConstants} (h : Q.ComparesAt hG hr L m₁ R₂) (hR₂ : 2 * L ≤ R₂) :
    ∃ ϱ C : ℝ, 0 ≤ C ∧
      HoldsOnSupportsAt L m₁ R₂ fun {S e' _ R' _} D' W ↦ ϱ ≤ ((R' * S.L ^ e' : ℕ) : ℝ) →
        ∀ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R] ⦃D : DomainSeq S e he R⦄
          ⦃W₁ : Finset (Site S.size)⦄ ⦃V₁ : Data G S⦄ ⦃U : SupportField G W₁⦄ ⦃ε : ℝ⦄,
          IsComparisonSetting hG hr D W₁ D' W V₁ U Q ε →
        ∀ ⦃B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG⦄,
          (∀ j b, ‖LieSpace.val (B j b)‖ ≤ Q.ρ) →
          ∃ H hH w, IsComparisonMove hr hG D' W (U.extend 1) Q.a₀ Q.δ₂ C Q.Ctm B H hH w := by
  obtain ⟨ϱ, C, hC, H⟩ := h.exists_isComparisonMove_and_hasComparisonBounds hR₂
  refine ⟨ϱ, C, hC, fun S e' he' R' _ D' hD' heM₁ W hϱ e he R _ D W₁ V₁ U ε hX B hB ↦ ?_⟩
  obtain ⟨F, hF, w, h, -⟩ := H D' hD' heM₁ W hϱ hX hB
  exact ⟨F, hF, w, h⟩

end WilsonLoop

end CoreLean
