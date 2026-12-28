module

public import CoreLean.RetainedTripleFixedPointStatement
public import CoreLean.RetainedBlockComposition
public import Mathlib.Tactic.Monotonicity.Lemmas
public import HaarChartDensity
public import HaarChartDensity.ChangeOfVariables
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-!
# `lem:kinds-weighted`: the comparisons `eq:kinds-norms`

BALABAN_CORE.tex, `eq:kinds-norms` (before `lem:kinds-weighted`, l. 10466): the weighted norms of the triple of
`prop:triple-set` (`landauFieldNorm`, `retainedDivergenceOperatorGradientNorm`, `retainedTripleSetLayerNorm`,
`retainedTripleSetSourceNorm`) bounded by the weighted suprema of the block norms of the kinds. This file: the terms of
the field block norm `N_y` (`retainedBlockNorm U β (.field 4)`) at a site of the block of `y`.
* `field_term_le`, `landauFieldNorm_le_of_blocks`, `window_dF_bc`, `window_weight_le`, `field_modulus_bdd`, `gradNorm_le_of_blocks`, `responseNorm_le_of_blocks`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SmallFieldBlocks Transports SFBounds

variable {N : ℕ} {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)

/-- **The value term of `N_y`** at a site of the block of `y`: `a_y^{-1}|u(x)| + |D u(x)| ≤ N_y(u)`. -/
lemma field_term_le (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (u : Fin 4 → Fine → Mat) (y : Bp S) {x : Fine}
    (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1) :
    (a0 S * aB S y)⁻¹ * ‖fun i => u i x‖ +
        ‖fun j : Fin 4 × Fin 4 => Dfw (a0 S : ℂ) U j.2 (u j.1) x‖ ≤
      retainedBlockNorm U β (.field 4) u y := by
  classical
  simp only [retainedBlockNorm]
  refine le_add_of_le_of_nonneg (le_csSup ?_ ⟨x, hx, rfl⟩) ?_
  · refine (Set.Finite.subset (Set.finite_range fun z : Fine => (a0 S * aB S y)⁻¹ * ‖fun i => u i z‖ +
      ‖fun j : Fin 4 × Fin 4 => Dfw (a0 S : ℂ) U j.2 (u j.1) z‖) ?_).bddAbove
    rintro _ ⟨z, -, rfl⟩
    exact ⟨z, rfl⟩
  · apply Real.sSup_nonneg
    rintro _ ⟨j, z, z', γ, -, -, -, -, rfl⟩
    refine mul_nonneg (Real.rpow_nonneg (div_nonneg (by positivity) (aB_pos S y).le) _) (norm_nonneg _)

/-- **The weighted value norms of a field from its block norms** (`eq:kinds-norms`, the supremum parts):
`sup_x ϖ a_x|u(x)|` and `sup_x ϖ a_x²|D u(x)|` are at most `M` if `ϖ(y)a_y²N_y(u) ≤ M` at every point of `𝐁`. -/
lemma landauFieldNorm_le_of_blocks (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (u : Fin 4 → Fine → Mat)
    (w : Bp S → ℝ) (hw : ∀ y, 0 ≤ w y) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ y : Bp S, w y * vectorBlockSpacing S y.1 ^ 2 * retainedBlockNorm U β (.field 4) u y ≤ M) :
    landauFieldNorm U w u ≤ M := by
  -- the block of the determining point of a site, and its spacing
  have key : ∀ x : Fine, landauSiteWeight w x * vectorBlockSpacing S x ^ 2 *
      ((a0 S * aB S ⟨bc S.toDomSeq x, bc_mem_detB S x⟩)⁻¹ * ‖fun i => u i x‖ +
        ‖fun j : Fin 4 × Fin 4 => Dfw (a0 S : ℂ) U j.2 (u j.1) x‖) ≤ M := fun x => by
    let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
    have hsc : S.toDomSeq.sc y.1 = S.toDomSeq.sc x := sc_bc S.toDomSeq x
    have hxb : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 := mem_blk_bc S x
    have hT := field_term_le U β u y hxb
    have hsp : vectorBlockSpacing S x = vectorBlockSpacing S y.1 := by
      simp only [vectorBlockSpacing, hsc]
    have hw' : landauSiteWeight w x = w y := rfl
    rw [hw', hsp]
    calc _ ≤ w y * vectorBlockSpacing S y.1 ^ 2 * retainedBlockNorm U β (.field 4) u y :=
          mul_le_mul_of_nonneg_left hT (mul_nonneg (hw y) (sq_nonneg _))
      _ ≤ M := hM y
  have hsp_pos : ∀ x : Fine, 0 < vectorBlockSpacing S x := vectorBlockSpacing_pos S
  have haB : ∀ x : Fine, a0 S * aB S ⟨bc S.toDomSeq x, bc_mem_detB S x⟩ = vectorBlockSpacing S x := fun x => by
    simp only [aB, vectorBlockSpacing, sc_bc]
  refine max_le (Real.sSup_le ?_ hM0) (Real.sSup_le ?_ hM0)
  · rintro _ ⟨i, x, rfl⟩
    have hk := key x
    rw [haB x] at hk
    have hn : ‖u i x‖ ≤ ‖fun i => u i x‖ := norm_le_pi_norm (fun i => u i x) i
    have hpos := hsp_pos x
    have hwx : 0 ≤ landauSiteWeight w x := hw _
    have e : vectorBlockSpacing S x ^ (-(-1 : ℝ)) = vectorBlockSpacing S x := by
      rw [neg_neg, Real.rpow_one]
    rw [e]
    have h1 : vectorBlockSpacing S x * ‖u i x‖ ≤ vectorBlockSpacing S x ^ 2 *
        ((vectorBlockSpacing S x)⁻¹ * ‖fun i => u i x‖ +
          ‖fun j : Fin 4 × Fin 4 => Dfw (a0 S : ℂ) U j.2 (u j.1) x‖) := by
      have : vectorBlockSpacing S x ^ 2 * ((vectorBlockSpacing S x)⁻¹ * ‖fun i => u i x‖) =
          vectorBlockSpacing S x * ‖fun i => u i x‖ := by field_simp
      nlinarith [norm_nonneg (fun j : Fin 4 × Fin 4 => Dfw (a0 S : ℂ) U j.2 (u j.1) x), sq_nonneg (vectorBlockSpacing S x)]
    calc landauSiteWeight w x * vectorBlockSpacing S x * ‖u i x‖
        ≤ landauSiteWeight w x * (vectorBlockSpacing S x ^ 2 *
          ((vectorBlockSpacing S x)⁻¹ * ‖fun i => u i x‖ +
            ‖fun j : Fin 4 × Fin 4 => Dfw (a0 S : ℂ) U j.2 (u j.1) x‖)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 hwx
      _ ≤ M := by rw [← mul_assoc]; exact hk
  · rintro _ ⟨i, x, rfl⟩
    have hk := key x
    rw [haB x] at hk
    have hn : ‖Dfw (PairConcrete.aC S) U i.1 (u i.2) x‖ ≤ ‖fun j : Fin 4 × Fin 4 => Dfw (a0 S : ℂ) U j.2 (u j.1) x‖ :=
      norm_le_pi_norm (fun j : Fin 4 × Fin 4 => Dfw (a0 S : ℂ) U j.2 (u j.1) x) (i.2, i.1)
    have hwx : 0 ≤ landauSiteWeight w x := hw _
    have e : vectorBlockSpacing S x ^ (-(-2 : ℝ)) = vectorBlockSpacing S x ^ 2 := by
      rw [neg_neg]; exact_mod_cast Real.rpow_natCast _ 2
    rw [e]
    have h0 : 0 ≤ (vectorBlockSpacing S x)⁻¹ * ‖fun i => u i x‖ :=
      mul_nonneg (inv_nonneg.mpr (hsp_pos x).le) (norm_nonneg _)
    calc landauSiteWeight w x * vectorBlockSpacing S x ^ 2 * ‖Dfw (PairConcrete.aC S) U i.1 (u i.2) x‖
        ≤ landauSiteWeight w x * vectorBlockSpacing S x ^ 2 *
          ((vectorBlockSpacing S x)⁻¹ * ‖fun i => u i x‖ +
            ‖fun j : Fin 4 × Fin 4 => Dfw (a0 S : ℂ) U j.2 (u j.1) x‖) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hwx (sq_nonneg _))
      _ ≤ M := hk

/-- **The window of a point and the blocks of its sites**: a site `x` with `dinf(y, x) < L^{j(y)}` lies in the block
of a point `bc x` at the weighted distance at most `4L + 2` from `y`. -/
lemma window_dF_bc (hRM : (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (y : Bp S) {x : Fine}
    (hx : (Blocks.dinf y.1 x : ℝ) < (S.L : ℝ) ^ S.toDomSeq.sc y.1) :
    S.dF y.1 (bc S.toDomSeq x) ≤ 4 * S.L + 2 := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have h1 := S.dF_le_near (c := 1) (by simpa using hRM) y.1 x (by simpa using hx)
  have hd1 : (Blocks.d1 y.1 x : ℝ) ≤ 4 * Blocks.dinf y.1 x := by exact_mod_cast S.d1_le_four_dinf y.1 x
  set j := S.toDomSeq.sc y.1 with hj
  have hpow : (S.L : ℝ) ^ j ≤ S.L * (S.L : ℝ) ^ (j - 1) := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0]
      simpa using hL1
    · rw [← pow_succ', Nat.sub_add_cancel hpos]
  have hp0 : 0 < (S.L : ℝ) ^ (j - 1) := by positivity
  have h2 : S.dF y.1 x ≤ 4 * S.L := by
    refine h1.trans ?_
    rw [div_le_iff₀ hp0]
    nlinarith
  have h3 := dF_bc_le S x
  linarith [S.dF_triangle y.1 x (bc S.toDomSeq x)]

/-- **`eq:neighbour-weights`** for the window of a point: `ϖ(y)a_y² ≤ L²e^{θ(4L+2)}ϖ(y'')a_{y''}²` for the point
`y'' = bc x` of a site `x` of the window of `y`, if `ϖ` has the rate `θ` and `RM > 4L + 2`. -/
lemma window_weight_le (hRM : 4 * (S.L : ℝ) + 2 < ((S.R * S.L ^ S.mM : ℕ) : ℝ)) {θ : ℝ} (hθ : 0 ≤ θ)
    {w : Bp S → ℝ} (hw : landauWeightOfRate θ w) (y : Bp S) {x : Fine}
    (hx : (Blocks.dinf y.1 x : ℝ) < (S.L : ℝ) ^ S.toDomSeq.sc y.1) :
    w y * vectorBlockSpacing S y.1 ^ 2 ≤ (S.L : ℝ) ^ 2 * Real.exp (θ * (4 * S.L + 2)) *
      (w ⟨bc S.toDomSeq x, bc_mem_detB S x⟩ * vectorBlockSpacing S (bc S.toDomSeq x) ^ 2) := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hRMp : (0 : ℝ) < ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by linarith
  have hd := window_dF_bc (by linarith) y hx
  let y'' : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  -- the weights
  have hw1 : w y ≤ Real.exp (θ * (4 * S.L + 2)) * w y'' := by
    refine (hw.2 y y'').trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hw.1 y'').le)
    exact mul_le_mul_of_nonneg_left hd hθ
  -- the scales differ by at most one
  have hsc := S.sc_sub_le_dF y.1 (bc S.toDomSeq x)
  have hfrac : S.dF y.1 (bc S.toDomSeq x) / ((S.R * S.L ^ S.mM : ℕ) : ℝ) < 1 := by
    rw [div_lt_one hRMp]; linarith
  have hle : S.toDomSeq.sc y.1 ≤ S.toDomSeq.sc (bc S.toDomSeq x) + 1 := by
    have h2 : ((S.toDomSeq.sc y.1 : ℕ) : ℝ) - S.toDomSeq.sc (bc S.toDomSeq x) < 2 := by
      have := (abs_lt.mp (lt_of_le_of_lt hsc (by linarith : 1 + S.dF y.1 (bc S.toDomSeq x) /
        ((S.R * S.L ^ S.mM : ℕ) : ℝ) < 2))).2
      linarith
    have : (S.toDomSeq.sc y.1 : ℤ) - S.toDomSeq.sc (bc S.toDomSeq x) < 2 := by exact_mod_cast h2
    omega
  have hsp : vectorBlockSpacing S y.1 ≤ S.L * vectorBlockSpacing S (bc S.toDomSeq x) := by
    simp only [vectorBlockSpacing]
    have : (S.L : ℝ) ^ S.toDomSeq.sc y.1 ≤ (S.L : ℝ) ^ (S.toDomSeq.sc (bc S.toDomSeq x) + 1) :=
      pow_le_pow_right₀ hL1 hle
    rw [pow_succ] at this
    have ha := SequenceAverages.a0_pos S
    nlinarith
  have hsp2 : vectorBlockSpacing S y.1 ^ 2 ≤ (S.L : ℝ) ^ 2 * vectorBlockSpacing S (bc S.toDomSeq x) ^ 2 := by
    have h0 := (vectorBlockSpacing_pos S y.1).le
    rw [← mul_pow]
    exact pow_le_pow_left₀ h0 hsp 2
  have hwy := (hw.1 y).le
  have hw'' := (hw.1 y'').le
  calc w y * vectorBlockSpacing S y.1 ^ 2
      ≤ (Real.exp (θ * (4 * S.L + 2)) * w y'') * ((S.L : ℝ) ^ 2 * vectorBlockSpacing S (bc S.toDomSeq x) ^ 2) :=
        mul_le_mul hw1 hsp2 (sq_nonneg _) (by positivity)
    _ = _ := by ring

/-- **The modulus set of `N_y` is bounded**: a shortest path between two sites has the length `d₁` of the pair, and
the lists of bonds of a bounded length are finitely many. -/
lemma field_modulus_bdd (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (D : Fin 4 × Fin 4 → Fine → Mat)
    (y : Bp S) : BddAbove {t | ∃ j x x' γ, Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 ∧
      Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1 ∧ x ≠ x' ∧ IsShortest x x' γ ∧
      t = ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) * ‖Ad (U.hol γ) (D j x') - D j x‖} := by
  classical
  let D0 : ℕ := Finset.univ.sup fun p : Fine × Fine => Blocks.d1 p.1 p.2
  let F : ((Fin 4 × Fin 4) × Fine × Fine) × List (Bond (SequenceAverages.N0 S)) → ℝ := fun q =>
    ((Blocks.d1 q.1.2.1 q.1.2.2 : ℝ) / aB S y) ^ (-β) *
      ‖Ad (U.hol q.2) (D q.1.1 q.1.2.2) - D q.1.1 q.1.2.1‖
  have hfin : (F '' ((Set.univ : Set ((Fin 4 × Fin 4) × Fine × Fine)) ×ˢ
      {l : List (Bond (SequenceAverages.N0 S)) | l.length ≤ D0})).Finite :=
    (Set.finite_univ.prod (List.finite_length_le _ _)).image F
  refine hfin.subset ?_ |>.bddAbove
  rintro _ ⟨j, x, x', γ, -, -, -, hγ, rfl⟩
  refine ⟨((j, x, x'), γ), ⟨Set.mem_univ _, ?_⟩, rfl⟩
  show γ.length ≤ D0
  rw [hγ.2.2]
  exact Finset.le_sup (f := fun p : Fine × Fine => Blocks.d1 p.1 p.2) (Finset.mem_univ (x, x'))

/-- **The weighted Hölder norm of the covariant differences of a field from its block norms** (`eq:kinds-norms`, the
gradient part): `retainedDivergenceOperatorGradientNorm U w β u ≤ (L²e^{θ(4L+2)} + 1)M` if `ϖ` has the rate `θ`,
`RM > 4L + 2`, and `ϖ(y)a_y²N_y(u) ≤ M` at every point. -/
lemma gradNorm_le_of_blocks (hRM : 4 * (S.L : ℝ) + 2 < ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (U : Config N (SequenceAverages.N0 S))
    (β : ℝ) (u : Fin 4 → Fine → Mat) {θ : ℝ} (hθ : 0 ≤ θ) {w : Bp S → ℝ} (hw : landauWeightOfRate θ w) {M : ℝ}
    (hM0 : 0 ≤ M)
    (hM : ∀ y : Bp S, w y * vectorBlockSpacing S y.1 ^ 2 * retainedBlockNorm U β (.field 4) u y ≤ M) :
    retainedDivergenceOperatorGradientNorm U w β u ≤ ((S.L : ℝ) ^ 2 * Real.exp (θ * (4 * S.L + 2)) + 1) * M := by
  set E := (S.L : ℝ) ^ 2 * Real.exp (θ * (4 * S.L + 2)) with hE
  have hE0 : 0 ≤ E := by positivity
  let Df : Fin 4 × Fin 4 → Fine → Mat := fun j => Dfw (a0 S : ℂ) U j.2 (u j.1)
  refine Real.iSup_le (fun y => ?_) (mul_nonneg (by linarith) hM0)
  dsimp only
  set c := w y * (a0 S * aB S y) ^ (-(-2 : ℝ)) with hc
  have hsp : a0 S * aB S y = vectorBlockSpacing S y.1 := by simp only [aB, vectorBlockSpacing]
  have hc2 : c = w y * vectorBlockSpacing S y.1 ^ 2 := by
    rw [hc, hsp, neg_neg]; exact_mod_cast congrArg _ (Real.rpow_natCast _ 2)
  have hcpos : 0 < c := by rw [hc2]; exact mul_pos (hw.1 y) (pow_pos (vectorBlockSpacing_pos S _) 2)
  -- the supremum part, through the blocks of the sites of the window
  have hsup : sSup {t | ∃ (i : Fin 4 × Fin 4) (x : Fine), x ∈ {x | Blocks.dinf y.1 x < S.L ^ S.toDomSeq.sc y.1} ∧
      t = ‖Dfw (PairConcrete.aC S) U i.1 (u i.2) x‖} ≤ E * M / c := by
    refine Real.sSup_le ?_ (div_nonneg (mul_nonneg hE0 hM0) hcpos.le)
    rintro _ ⟨i, x, hx, rfl⟩
    rw [le_div_iff₀ hcpos]
    have hxr : (Blocks.dinf y.1 x : ℝ) < (S.L : ℝ) ^ S.toDomSeq.sc y.1 := by exact_mod_cast hx
    have hW := window_weight_le hRM hθ hw y hxr
    let y'' : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
    have hT := field_term_le U β u y'' (mem_blk_bc S x)
    have hn : ‖Dfw (PairConcrete.aC S) U i.1 (u i.2) x‖ ≤ ‖fun j : Fin 4 × Fin 4 => Df j x‖ :=
      norm_le_pi_norm (fun j : Fin 4 × Fin 4 => Df j x) (i.2, i.1)
    have h0 : 0 ≤ (a0 S * aB S y'')⁻¹ * ‖fun i => u i x‖ :=
      mul_nonneg (inv_nonneg.mpr (mul_pos (SequenceAverages.a0_pos S) (aB_pos S _)).le) (norm_nonneg _)
    have hDn : ‖Dfw (PairConcrete.aC S) U i.1 (u i.2) x‖ ≤ retainedBlockNorm U β (.field 4) u y'' := by linarith
    have hM'' := hM y''
    have hsc : vectorBlockSpacing S (bc S.toDomSeq x) = vectorBlockSpacing S y''.1 := rfl
    rw [hc2]
    calc ‖Dfw (PairConcrete.aC S) U i.1 (u i.2) x‖ * (w y * vectorBlockSpacing S y.1 ^ 2)
        ≤ ‖Dfw (PairConcrete.aC S) U i.1 (u i.2) x‖ * (E * (w y'' * vectorBlockSpacing S y''.1 ^ 2)) :=
          mul_le_mul_of_nonneg_left hW (norm_nonneg _)
      _ = E * (w y'' * vectorBlockSpacing S y''.1 ^ 2 * ‖Dfw (PairConcrete.aC S) U i.1 (u i.2) x‖) := by ring
      _ ≤ E * M := by
          refine mul_le_mul_of_nonneg_left (le_trans ?_ hM'') hE0
          exact mul_le_mul_of_nonneg_left hDn (mul_nonneg (hw.1 y'').le (sq_nonneg _))
  -- the modulus part is the modulus part of `N_y`
  have hmod : sSup {t | ∃ (i : Fin 4 × Fin 4) (x x' : Fine) (path : List (Bond (SequenceAverages.N0 S))), x ∈ {x | Blocks.dinf y.1 x < S.L ^ S.toDomSeq.sc y.1} ∧
      x' ∈ {x | Blocks.dinf y.1 x < S.L ^ S.toDomSeq.sc y.1} ∧ x ≠ x' ∧
      Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1 ∧ IsShortest x x' path ∧
      t = ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc y.1) ^ (-β) *
        ‖Ad (U.hol path) (Dfw (PairConcrete.aC S) U i.1 (u i.2) x') - Dfw (PairConcrete.aC S) U i.1 (u i.2) x‖} ≤
      retainedBlockNorm U β (.field 4) u y := by
    have hpart : sSup {t | ∃ j x x' γ, Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 ∧
        Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1 ∧ x ≠ x' ∧ IsShortest x x' γ ∧
        t = ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) * ‖Ad (U.hol γ) (Df j x') - Df j x‖} ≤
        retainedBlockNorm U β (.field 4) u y := by
      simp only [retainedBlockNorm]
      refine le_add_of_nonneg_left (Real.sSup_nonneg ?_)
      rintro _ ⟨x, -, rfl⟩
      exact add_nonneg (mul_nonneg (inv_nonneg.mpr (mul_pos (SequenceAverages.a0_pos S) (aB_pos S y)).le)
        (norm_nonneg _)) (norm_nonneg _)
    refine le_trans (Real.sSup_le ?_ (Real.sSup_nonneg ?_)) hpart
    · rintro _ ⟨i, x, x', γ, hx, hx', hne, -, hγ, rfl⟩
      refine le_csSup (field_modulus_bdd U β Df y) ⟨(i.2, i.1), x, x', γ, ?_, ?_, hne, hγ, ?_⟩
      · rw [Blocks.dinf_comm]; exact hx
      · rw [Blocks.dinf_comm]; exact hx'
      · simp only [aB, Df]
    · rintro _ ⟨j, x, x', γ, -, -, -, -, rfl⟩
      exact mul_nonneg (Real.rpow_nonneg (div_nonneg (by positivity) (aB_pos S y).le) _) (norm_nonneg _)
  have hMy := hM y
  rw [← hc2] at hMy
  have h1 : c * sSup {t | ∃ (i : Fin 4 × Fin 4) (x : Fine), x ∈ {x | Blocks.dinf y.1 x < S.L ^ S.toDomSeq.sc y.1} ∧
      t = ‖Dfw (PairConcrete.aC S) U i.1 (u i.2) x‖} ≤ E * M := by
    have := mul_le_mul_of_nonneg_left hsup hcpos.le
    rwa [mul_div_cancel₀ _ hcpos.ne'] at this
  have h2 := mul_le_mul_of_nonneg_left hmod hcpos.le
  show c * (_ + _) ≤ (E + 1) * M
  rw [mul_add]
  linarith

/-- **`eq:kinds-norms` for fields**: `‖u‖_{ϖ,β} ≤ (2 + E_L)·sup_y ϖ(y)a_y²N_y(u)`, `E_L = L²e^{θ(4L+2)}`, the norm of the
triple of `prop:triple-set` (`retainedTripleResponseNorm`). -/
lemma responseNorm_le_of_blocks (hRM : 4 * (S.L : ℝ) + 2 < ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (u : Fin 4 → Fine → Mat) {θ : ℝ} (hθ : 0 ≤ θ)
    {w : Bp S → ℝ} (hw : landauWeightOfRate θ w) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ y : Bp S, w y * vectorBlockSpacing S y.1 ^ 2 * retainedBlockNorm U β (.field 4) u y ≤ M) :
    retainedTripleResponseNorm U w β u ≤ (2 + (S.L : ℝ) ^ 2 * Real.exp (θ * (4 * S.L + 2))) * M := by
  have h1 := landauFieldNorm_le_of_blocks U β u w (fun y => (hw.1 y).le) hM0 hM
  have h2 := gradNorm_le_of_blocks hRM U β u hθ hw hM0 hM
  show landauFieldNorm U w u + retainedDivergenceOperatorGradientNorm U w β u ≤ _
  nlinarith

end WalkFamilies
end CoreLean

end
