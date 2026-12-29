module

public import CoreLean.NearSecond
public import CoreLean.WilsonLoop.Core.BackgroundField
public import CoreLean.WilsonLoop.Core.BlockPoint
public import CoreLean.WilsonLoop.Core.LayerMatRows
public import CoreLean.WilsonLoop.Core.LinearAverageOne
public import CoreLean.WilsonLoop.Core.PairSpaceUpstreamBridge
public import CoreLean.WilsonLoop.Core.SequenceSiteDistance
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.MeanValueSum

/-!
# The decay of the background field away from the moved bonds — `thm:background-field`(iv)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:background-field`(iv),
`eq:background-derivative`) bounds the derivative of the background field `𝓗(𝔟_B)` in a
direction `ΔB` carried by one bond `c'`: at a site `x` of the block of `y ∈ Γ_j`,
`a_j ‖∂𝓗(x)‖ + a_j² ‖∇_{U₀}∂𝓗(x)‖ ≤ B₆ e^{-δ₂ d(y, c'_-)} ‖ΔB‖`.  Its users read the field itself:
integrated along the segment from `0` to `B`, one bond at a time, the bound gives
`a_j ‖𝓗(x)‖ + a_j² ‖∇_{U₀}𝓗(x)‖ ≤ B₆ Σ_{c'} e^{-δ₂ d(y, c'_-)} ‖B(c')‖`, the form of
`eq:comparison` (`prop:comparison`(ii)) and of `prop:action-fluctuation`.  This file proves it for
the background fields of upstream's sequences (`RetainedVariational.IsBackgroundFieldOn`), with the
sum written as upstream's moment `RetainedVariational.retainedComparisonMoment`, and reads it on
our sequences, for the moves of one layer.

## Main statements

* `CoreLean.RetainedVariational.convex_rowPolydiscC`: the complex polydisc of the rows is convex.
* `CoreLean.RetainedVariational.norm_sub_le_moment_of_hasFDerivAt`: a map on the polydisc whose
  derivative in a direction carried by one bond `c'` is at most `C e^{-δ d(y, c'_-)} ‖ΔB‖` moves,
  between two rows, by at most `C` times the moment of their difference seen from `y`.
* `CoreLean.RetainedVariational.IsBackgroundFieldOn.size_le`: **the integrated bound of
  `thm:background-field`(iv)**, `a_j ‖𝓗(B)(x)‖ + a_j² ‖∇_{U₀}𝓗(B)(x)‖` is at most `B₆` times the
  moment of `B` seen from the centre of the block of `x`.
* `CoreLean.WilsonLoop.DomainSeq.retainedComparisonMoment_layerMatRows_le`: the moment of the rows
  of a field of one lattice `T^{(n)}`, in our weighted distance.
* `CoreLean.RetainedVariational.IsBackgroundFieldOn.spacing_mul_norm_add_le`: the integrated bound
  at the fine sites of our sequence, in our units.

## Implementation notes

* **Upstream's segment bound.**  Upstream's `RetainedVariational.retained_comparison_segment`
  proves the same bound between two rows, with the same constant `B₆`, as its first conclusion.
  Its hypotheses `hδ`, `hB₆`, `hRM`, `hSum` serve its third conclusion only (the bound of the
  moment by a sum over a determining set), and its first one does not use them; `size_le` is
  stated for every `SeqDom` without them, so it is more general.  The proof here is that of the
  first conclusion, whose lemmas are private upstream: the two terms are one norm, that of the
  evaluations `RetainedSmallField.evalX`, `RetainedSmallField.gradX` with values in the `L¹`
  product, and the mean value inequality one bond at a time
  (`Convex.norm_image_sub_le_of_norm_hasFDerivWithin_single_le`).  Splitting upstream's lemma, so
  that `size_le` becomes a corollary of its first conclusion, is a recorded debt.
* The third-order terms of `eq:background-derivative` integrate in the same way; they are not
  stated, having no user yet.
* `convex_rowPolydiscC` belongs next to `rowPolydiscC` (`Core/LandauMoveFamily.lean`); that file has
  about a thousand modules downstream, so it stays here for now.

## References

* Core, `thm:background-field`(iv), `eq:background-derivative`, `prop:comparison`(ii),
  `eq:comparison`, `prop:action-fluctuation`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SequenceIndex PairConcrete WalkLocal WalkFamilies Finset
open BlockFormDirichlet.LayerBump (initialFine)

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The complex polydisc of the rows is convex**: the rows with values in the complex subspace
`𝔤^c` form a subspace, and the ball of the supremum norm is convex. -/
theorem convex_rowPolydiscC (hG : G.LieInput) (ι : Type*) [Fintype ι] (r : ℝ) :
    Convex ℝ (rowPolydiscC G ι r) := by
  change Convex ℝ ({B : ι → Mat | ∀ c, B c ∈ G.lieC} ∩ {B | ‖B‖ ≤ r})
  refine .inter ?_ ?_
  · intro B hB B' hB' a b _ _ _ c
    exact (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).smul_of_tower_mem a (hB c))
      ((G.lieCSubmodule hG).smul_of_tower_mem b (hB' c))
  · simpa only [Metric.closedBall, dist_zero_right] using convex_closedBall (0 : ι → Mat) r

variable {S : SeqDom}

/-- **A map whose derivative decays away from the bond of the direction moves by the moment**
(Core, `thm:background-field`(iv) integrated): if `f` has the derivative `f' B` at the rows `B` of
the complex polydisc of the radius `r`, and in a direction `ΔB` with values in `𝔤^c` carried by
one bond `c'` it is at most `C e^{-δ d(y, c'_-)} ‖ΔB‖`, then for `B₁, B₂` in the polydisc
`‖f B₂ - f B₁‖ ≤ C Σ_{c'} e^{-δ d(y, c'_-)} ‖(B₂ - B₁)(c')‖` (`retainedComparisonMoment`).  The
mean value inequality along the segment, one bond at a time
(`Convex.norm_image_sub_le_of_norm_hasFDerivWithin_single_le`). -/
theorem norm_sub_le_moment_of_hasFDerivAt (hG : G.LieInput) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {r : ℝ} {f : (LBond S → Mat) → F}
    {f' : (LBond S → Mat) → (LBond S → Mat) →L[ℂ] F}
    (hf : ∀ B ∈ rowPolydiscC G (LBond S) r, HasFDerivAt f (f' B) B) (y : Bp S) {C δ : ℝ}
    (hd : ∀ B ∈ rowPolydiscC G (LBond S) r, ∀ (c' : LBond S) (ΔB : LBond S → Mat),
      (∀ c, ΔB c ∈ G.lieC) → (∀ c, c ≠ c' → ΔB c = 0) →
        ‖f' B ΔB‖ ≤ C * Real.exp (-δ * S.dF y.val (initialFine S c')) * ‖ΔB‖)
    {B₁ B₂ : LBond S → Mat} (hB₁ : B₁ ∈ rowPolydiscC G (LBond S) r)
    (hB₂ : B₂ ∈ rowPolydiscC G (LBond S) r) :
    ‖f B₂ - f B₁‖ ≤ C * retainedComparisonMoment S δ univ (B₂ - B₁) y := by
  classical
  refine ((convex_rowPolydiscC hG _ r).norm_image_sub_le_of_norm_hasFDerivWithin_single_le
    (C := fun c ↦ C * Real.exp (-δ * S.dF y.val (initialFine S c)) * ‖B₂ c - B₁ c‖)
    (fun z hz ↦ (hf z hz).hasFDerivWithinAt) hB₁ hB₂ fun z hz c ↦ ?_).trans_eq ?_
  · have hΔ : ∀ c', (Pi.single c (B₂ c - B₁ c) : LBond S → Mat) c' ∈ G.lieC := fun c' ↦ by
      rcases eq_or_ne c' c with rfl | hc'
      · rw [Pi.single_eq_same]
        exact (G.lieCSubmodule hG).sub_mem (hB₂.1 c') (hB₁.1 c')
      · rw [Pi.single_eq_of_ne hc']
        exact (G.lieCSubmodule hG).zero_mem
    have h := hd z hz c (Pi.single c (B₂ c - B₁ c)) hΔ fun c' hc' ↦ Pi.single_eq_of_ne hc' _
    rwa [Pi.norm_single] at h
  · rw [retainedComparisonMoment, mul_sum]
    exact sum_congr rfl fun c _ ↦ by rw [Pi.sub_apply]; ring

variable [NeZero N]

/-- **`thm:background-field`(iv), integrated** (Core, `eq:background-derivative` along the segment
from `0` to `B`, one bond at a time): for a background field `(φ, w)` on the complex polydisc of
the radius `r`, a row `B` in it and a fine site `x`,
`a_j ‖φ(B)(x)‖ + a_j² ‖∇_{U₀}φ(B)(x)‖ ≤ B₆ Σ_{c'} e^{-δ₂ d(y, c'_-)} ‖B(c')‖`, `y` the centre
of the block of `x`, `j` its scale (`retainedComparisonMoment`, `blockPoint`).  It is the first
conclusion of upstream's `retained_comparison_segment`, without that lemma's hypotheses
`hδ`, `hB₆`, `hRM`, `hSum`, which its first conclusion does not use (see the module
documentation). -/
theorem IsBackgroundFieldOn.size_le {hG : G.LieInput} {aV0 r ε' B₃ B₆ B₆' δ₂ βb : ℝ}
    {V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ} {U₀ : Config N (SequenceAverages.N0 S)}
    {φ : (LBond S → Mat) → Form1 N (SequenceAverages.N0 S)}
    {w : (LBond S → Mat) → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h : IsBackgroundFieldOn S hG aV0 V₀ U₀ r ε' B₃ B₆ B₆' δ₂ βb φ w) {B : LBond S → Mat}
    (hB : B ∈ rowPolydiscC G (LBond S) r) (x : Site (SequenceAverages.N0 S)) :
    sp S.L S.k (S.toDomSeq.sc x) * ‖fun i ↦ φ B i x‖ +
        sp S.L S.k (S.toDomSeq.sc x) ^ 2 * ‖fun i ↦ retainedBackgroundGradient U₀ (φ B) i x‖ ≤
      B₆ * retainedComparisonMoment S δ₂ univ B (blockPoint x) := by
  set a := sp S.L S.k (S.toDomSeq.sc x)
  have ha : 0 ≤ a := (sp_pos S.Lpos _).le
  -- the two terms as one norm, in the `L¹` product of the values and the gradients at `x`
  let F : Form1 N (SequenceAverages.N0 S) →L[ℂ]
      WithLp 1 ((Fin 4 → Mat) × (Fin 4 × Fin 4 → Mat)) :=
    (WithLp.prodContinuousLinearEquiv 1 ℂ _ _).symm.toContinuousLinearMap.comp
      (((a : ℂ) • RetainedSmallField.evalX x).prod
        (((a : ℂ) ^ 2) • RetainedSmallField.gradX (aC S) U₀ x))
  have hF : ∀ K, ‖F K‖ =
      a * ‖fun i ↦ K i x‖ + a ^ 2 * ‖fun i ↦ retainedBackgroundGradient U₀ K i x‖ := fun K ↦ by
    rw [WithLp.prod_norm_eq_of_L1]
    change ‖(a : ℂ) • RetainedSmallField.evalX x K‖ +
      ‖((a : ℂ) ^ 2) • RetainedSmallField.gradX (aC S) U₀ x K‖ = _
    rw [norm_smul, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha,
      RetainedSmallField.evalX_apply, RetainedSmallField.gradX_apply]
    simp only [retainedBackgroundGradient]
  have hφ : ∀ B ∈ rowPolydiscC G (LBond S) r, HasFDerivAt φ (fderiv ℂ φ B) B := fun B hB ↦
    (h.analyticOnNhd B hB).differentiableAt.hasFDerivAt
  have hsize := norm_sub_le_moment_of_hasFDerivAt hG (f := fun B ↦ F (φ B))
    (fun B hB ↦ F.hasFDerivAt.comp B (hφ B hB)) (blockPoint x) (C := B₆) (δ := δ₂)
    (fun B hB c' ΔB hΔ hc' ↦ ?_) (zero_mem_rowPolydiscC ((norm_nonneg B).trans hB.2)) hB
  · rwa [h.map_zero, map_zero, sub_zero, sub_zero, hF] at hsize
  · have hd := (h.derivativeBounds B hB c' ΔB hΔ hc' (blockPoint x)).1 x rfl
    simp only [blockPoint_coe, SmallFieldBlocks.sc_bc] at hd
    rw [ContinuousLinearMap.comp_apply, hF]
    exact hd.1

end CoreLean.RetainedVariational

/-! ### The bound on our sequences, for the moves of one layer -/

namespace CoreLean.WilsonLoop

open RetainedVariational Lattices SequenceIndex WalkLocal WalkFamilies Finset
  _root_.CoreLean.GaugeGroup
open BlockFormDirichlet.LayerBump (initialFine)

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace DomainSeq

variable {D : DomainSeq S e he R}

/-- **The distance from the block of a fine site to the bond of a layer** is our weighted distance
from the centre of the block to the centre of the cell of the bond (`blockPoint`, `initialFine`,
`siteDist`). -/
theorem dF_blockPoint_initialFine_toLBond (x : Site S.size) {n : ℕ} (hn : n ≤ S.k)
    (b : Fin 4 × Site (S.cellNum n)) (hb : b ∈ D.layerBonds n hn) :
    D.toSeqDom.dF (blockPoint (x.cast D.size_eq_N0)).val
        (initialFine D.toSeqDom (D.toLBond hn b hb)) =
      D.siteDist (SmallFieldBlocks.bc D.toDomSeq x) ((S.cells n hn).centre b.2) := by
  rw [blockPoint_coe, D.bc_toSeqDom_cast, D.initialFine_eq_cast_levelEmbedding, lbondSite_toLBond]
  rfl

/-- **The moment of the rows of a field of the lattice `T^{(n)}`, seen from a fine site** (Core,
`eq:background-derivative`, `prop:action-fluctuation`): the moment
`Σ_{c'} e^{-δ d(y, c'_-)} ‖B(c')‖` of upstream's rows of `B` (`layerMatRows`) seen from the centre
`y` of the block of `x` is at most `Σ_b ‖B(b)‖ e^{-δ d(y, b_-)}` over the bonds `b = (μ, z)` of
`T^{(n)}`, `b_-` the centre of the cell of `z` and `d` the weighted distance of `D`
(`DomainSeq.siteDist`).  The bonds of `T^{(n)}` off the layer `Γ_n` are not rows, so the inequality
is strict in general. -/
theorem retainedComparisonMoment_layerMatRows_le {n : ℕ} (hn : n ≤ S.k)
    (B : Fin 4 × Site (S.cellNum n) → Mat) (δ : ℝ) (x : Site S.size) :
    retainedComparisonMoment D.toSeqDom δ univ (D.layerMatRows n B)
        (blockPoint (x.cast D.size_eq_N0)) ≤
      ∑ b : Fin 4 × Site (S.cellNum n), ‖B b‖ * Real.exp (-(δ *
        D.siteDist (SmallFieldBlocks.bc D.toDomSeq x) ((S.cells n hn).centre b.2))) := by
  classical
  set f : Fin 4 × Site (S.cellNum n) → ℝ := fun b ↦ ‖B b‖ *
    Real.exp (-(δ * D.siteDist (SmallFieldBlocks.bc D.toDomSeq x) ((S.cells n hn).centre b.2)))
  have hf : ∀ b, 0 ≤ f b := fun b ↦ by positivity
  -- the moment as a sum over the bonds of the layers of `D`
  rw [retainedComparisonMoment, ← (D.layerBondEquiv).sum_comp, Fintype.sum_sigma,
    Fintype.sum_eq_single (⟨n, Nat.lt_succ_of_le hn⟩ : Fin (S.k + 1)) fun j hj ↦ ?_]
  · -- the bonds of the layer `Γ_n`
    calc _ = ∑ b : D.layerBonds n hn, f b := sum_congr rfl fun b _ ↦ by
          obtain ⟨b, hb⟩ := b
          simp only [layerBondEquiv_apply, f]
          rw [layerMatRows_toLBond_self hn B b hb, dF_blockPoint_initialFine_toLBond, mul_comm,
            neg_mul]
      _ = ∑ b ∈ D.layerBonds n hn, f b := sum_coe_sort _ f
      _ ≤ ∑ b, f b := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ ↦ hf b
  · -- the bonds of the other layers carry no row
    refine sum_eq_zero fun b _ ↦ ?_
    obtain ⟨b, hb⟩ := b
    have hjn : (j : ℕ) ≠ n := fun h ↦ hj (Fin.ext h)
    simp only [layerBondEquiv_apply]
    rw [layerMatRows_toLBond_of_ne _ hjn B b hb, norm_zero, mul_zero]

end DomainSeq

variable [NeZero N]

/-- **`thm:background-field`(iv), integrated, at the fine sites of our sequence** (Core,
`eq:background-derivative`): for a background field `(φ, w)` of upstream's sequence `D.toSeqDom` at
the base `U₀`, a row `B` in its complex polydisc, a form `H` of our fine lattice which is `φ(B)`,
and a fine site `x`, `a_j ‖H_μ(x)‖ + a_j² ‖(D_{U₀,ν}H_μ)(x)‖` is at most `B₆` times the moment of
`B` seen from the centre of the block of `x` (`IsBackgroundFieldOn.size_le`), `j` the scale of
`x` in `D` and `a_j` its spacing. -/
theorem _root_.CoreLean.RetainedVariational.IsBackgroundFieldOn.spacing_mul_norm_add_le
    (D : DomainSeq S e he R) {hG : G.LieInput}
    {aV0 r ε' B₃ B₆ B₆' δ₂ βb : ℝ} {V₀ : LBond D.toSeqDom → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {U₀ : Config N S.size}
    {φ : (LBond D.toSeqDom → Mat) → Form1 N (SequenceAverages.N0 D.toSeqDom)}
    {w : (LBond D.toSeqDom → Mat) → Site (SequenceAverages.N0 D.toSeqDom) →
      (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h : IsBackgroundFieldOn D.toSeqDom hG aV0 V₀ (U₀.cast D.size_eq_N0) r ε' B₃ B₆ B₆' δ₂ βb φ w)
    {B : LBond D.toSeqDom → Mat} (hB : B ∈ rowPolydiscC G (LBond D.toSeqDom) r)
    {H : Form1 N S.size} (hH : Form1.cast D.size_eq_N0 H = φ B) (μ ν : Fin 4) (x : Site S.size) :
    S.spacing (D.toDomSeq.sc x) * ‖H μ x‖ +
        S.spacing (D.toDomSeq.sc x) ^ 2 * ‖Dfw (S.spacing 0 : ℂ) U₀ ν (H μ) x‖ ≤
      B₆ * retainedComparisonMoment D.toSeqDom δ₂ univ B (blockPoint (x.cast D.size_eq_N0)) := by
  have hsize := h.size_le hB (x.cast D.size_eq_N0)
  rw [D.sc_toSeqDom_cast, D.sp_toSeqDom] at hsize
  refine le_trans ?_ hsize
  have ha := S.spacing_pos (D.toDomSeq.sc x)
  have h₁ : ‖H μ x‖ ≤ ‖fun i ↦ φ B i (x.cast D.size_eq_N0)‖ := by
    rw [← hH]
    refine (le_of_eq ?_).trans (norm_le_pi_norm (fun i ↦ Form1.cast D.size_eq_N0 H i
      (x.cast D.size_eq_N0)) μ)
    rw [Form1.cast_apply_eq, Site.cast_cast_symm]
  have h₂ : ‖Dfw (S.spacing 0 : ℂ) U₀ ν (H μ) x‖ ≤
      ‖fun i ↦ retainedBackgroundGradient (U₀.cast D.size_eq_N0) (φ B) i
        (x.cast D.size_eq_N0)‖ := by
    rw [← hH]
    refine (le_of_eq ?_).trans (norm_le_pi_norm (fun i ↦ retainedBackgroundGradient
      (U₀.cast D.size_eq_N0) (Form1.cast D.size_eq_N0 H) i (x.cast D.size_eq_N0)) (ν, μ))
    rw [retainedBackgroundGradient, PairConcrete.aC, D.a0_toSeqDom, Dfw_cast]
  gcongr

end CoreLean.WilsonLoop
