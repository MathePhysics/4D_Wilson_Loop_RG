module

public import CoreLean.KindsNorms
public import Mathlib.MeasureTheory.Integral.TorusIntegral

@[expose] public section

/-!
# `prop:parameter-field`: the norms at a point

The norm of `def:scaled-norms` at a point `y ∈ Γ_j` of the determining set,
`‖A‖_{y,β} = a_j‖A‖_{∞,Δ(y)} + a_j²‖∇_𝐔A‖_{∞,Δ(y)} + a_j²[∇_𝐔A]_{β;y}`, with the local Hölder modulus of
`def:norms`(ii) over the pairs of sites of `Δ̃(y)` at the distance at most `a_j` (`yNorm`, `yMod`). It is compared with
the weighted norm `‖·‖_{ϖ,β}` of `prop:triple-set` (`retainedTripleResponseNorm`) in both directions:
`ϖ(y)‖A‖_{y,β} ≤ 2‖A‖_{ϖ,β}` (`yNorm_le_response`: the terms at `y` of the suprema), and
`‖A‖_{ϖ,β} ≤ (2 + E_L)sup_y ϖ(y)‖A‖_{y,β}`, `E_L = L²e^{θ(4L+2)}` (`response_le_of_yNorm`: the values on `Δ̃(y)` through
the blocks of their sites, `window_weight_le`, as in `responseNorm_le_of_blocks`). The weight
`ϖ_y = e^{-θd(·, y)}` has the rate `θ` and the value `1` at `y` (`pfWeight`).
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SmallFieldBlocks Transports SFBounds

variable {N : ℕ} {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

/-- The local Hölder modulus `[∇_𝐔A]_{β;y}` of `def:norms`(ii): the pairs of sites of `Δ̃(y)` at the distance at most
`a_j`, in the unit `a₀`. -/
def yMod (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (A : Forms) (y : Bp S) : ℝ :=
  sSup {t | ∃ (i : Fin 4 × Fin 4) (x x' : Fine) (path : List (Bond (SequenceAverages.N0 S))),
    x ∈ {x | Blocks.dinf y.1 x < S.L ^ S.toDomSeq.sc y.1} ∧
    x' ∈ {x | Blocks.dinf y.1 x < S.L ^ S.toDomSeq.sc y.1} ∧ x ≠ x' ∧
    Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1 ∧ IsShortest x x' path ∧
    t = ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc y.1) ^ (-β) *
      ‖Ad (U.hol path) (Dfw (PairConcrete.aC S) U i.1 (A i.2) x') - Dfw (PairConcrete.aC S) U i.1 (A i.2) x‖}

/-- **The norm `‖A‖_{y,β}` of `def:scaled-norms`** at a point `y` of the determining set:
`a_j‖A‖_{∞,Δ(y)} + a_j²‖∇_𝐔A‖_{∞,Δ(y)} + a_j²[∇_𝐔A]_{β;y}`. -/
def yNorm (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (A : Forms) (y : Bp S) : ℝ :=
  vectorBlockSpacing S y.1 * sSup {t | ∃ (i : Fin 4) (x : Fine),
      x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 ∧ t = ‖A i x‖} +
    vectorBlockSpacing S y.1 ^ 2 * sSup {t | ∃ (i : Fin 4 × Fin 4) (x : Fine),
      x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 ∧ t = ‖Dfw (PairConcrete.aC S) U i.1 (A i.2) x‖} +
    vectorBlockSpacing S y.1 ^ 2 * yMod U β A y

/-- The weight `ϖ_y = e^{-θd(·, y)}`. -/
def pfWeight (S : SeqDom) (θ : ℝ) (y : Bp S) : Bp S → ℝ := fun z => Real.exp (-(θ * dB S z y))

theorem pfWeight_rate {θ : ℝ} (hθ : 0 ≤ θ) (y : Bp S) : landauWeightOfRate θ (pfWeight S θ y) := by
  refine ⟨fun z => Real.exp_pos _, fun z z' => ?_⟩
  simp only [pfWeight, dB]
  rw [← Real.exp_add, Real.exp_le_exp]
  have ht := S.dF_triangle z'.1 z.1 y.1
  have hc := S.dF_comm z'.1 z.1
  nlinarith only [ht, hc, hθ]

theorem pfWeight_self (θ : ℝ) (y : Bp S) : pfWeight S θ y y = 1 := by
  simp only [pfWeight, dB, S.dF_self, mul_zero, neg_zero, Real.exp_zero]

/-- The set of the local modulus is bounded (it is a part of the modulus set of `N_y`). -/
lemma yMod_bdd (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (A : Forms) (y : Bp S) :
    BddAbove {t | ∃ (i : Fin 4 × Fin 4) (x x' : Fine) (path : List (Bond (SequenceAverages.N0 S))),
      x ∈ {x | Blocks.dinf y.1 x < S.L ^ S.toDomSeq.sc y.1} ∧
      x' ∈ {x | Blocks.dinf y.1 x < S.L ^ S.toDomSeq.sc y.1} ∧ x ≠ x' ∧
      Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1 ∧ IsShortest x x' path ∧
      t = ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc y.1) ^ (-β) *
        ‖Ad (U.hol path) (Dfw (PairConcrete.aC S) U i.1 (A i.2) x') - Dfw (PairConcrete.aC S) U i.1 (A i.2) x‖} := by
  obtain ⟨M, hM⟩ := field_modulus_bdd U β (fun i x => Dfw (PairConcrete.aC S) U i.1 (A i.2) x) y
  refine ⟨M, ?_⟩
  rintro _ ⟨i, x, x', γ, hx, hx', hne, -, hγ, rfl⟩
  refine hM ⟨i, x, x', γ, ?_, ?_, hne, hγ, ?_⟩
  · rw [Blocks.dinf_comm]; exact hx
  · rw [Blocks.dinf_comm]; exact hx'
  · simp only [aB]

lemma yMod_nonneg (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (A : Forms) (y : Bp S) : 0 ≤ yMod U β A y := by
  apply Real.sSup_nonneg
  rintro _ ⟨i, x, x', γ, -, -, -, -, -, rfl⟩
  exact mul_nonneg (Real.rpow_nonneg (div_nonneg (by positivity) (by positivity)) _) (norm_nonneg _)

lemma blk_val_bdd (A : Forms) (y : Bp S) :
    BddAbove {t | ∃ (i : Fin 4) (x : Fine), x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 ∧ t = ‖A i x‖} := by
  refine (Set.Finite.subset (Set.finite_range fun p : Fin 4 × Fine => ‖A p.1 p.2‖) ?_).bddAbove
  rintro _ ⟨i, x, -, rfl⟩
  exact ⟨(i, x), rfl⟩

lemma blk_grad_bdd (U : Config N (SequenceAverages.N0 S)) (A : Forms) (y : Bp S) :
    BddAbove {t | ∃ (i : Fin 4 × Fin 4) (x : Fine), x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 ∧
      t = ‖Dfw (PairConcrete.aC S) U i.1 (A i.2) x‖} := by
  refine (Set.Finite.subset (Set.finite_range fun p : (Fin 4 × Fin 4) × Fine =>
    ‖Dfw (PairConcrete.aC S) U p.1.1 (A p.1.2) p.2‖) ?_).bddAbove
  rintro _ ⟨i, x, -, rfl⟩
  exact ⟨(i, x), rfl⟩

lemma blk_val_nonneg (A : Forms) (y : Bp S) :
    0 ≤ sSup {t | ∃ (i : Fin 4) (x : Fine), x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 ∧ t = ‖A i x‖} :=
  Real.sSup_nonneg fun _ ⟨_, _, _, h⟩ => h ▸ norm_nonneg _

lemma blk_grad_nonneg (U : Config N (SequenceAverages.N0 S)) (A : Forms) (y : Bp S) :
    0 ≤ sSup {t | ∃ (i : Fin 4 × Fin 4) (x : Fine), x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 ∧
      t = ‖Dfw (PairConcrete.aC S) U i.1 (A i.2) x‖} :=
  Real.sSup_nonneg fun _ ⟨_, _, _, h⟩ => h ▸ norm_nonneg _

lemma yNorm_nonneg (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (A : Forms) (y : Bp S) :
    0 ≤ yNorm U β A y := by
  have h1 := blk_val_nonneg A y
  have h2 := blk_grad_nonneg U A y
  have h3 := yMod_nonneg U β A y
  have h0 := (vectorBlockSpacing_pos S y.1).le
  unfold yNorm
  positivity

/-- The weight and the spacing of a site of the block of `y` are those of `y`. -/
lemma blk_site (w : Bp S → ℝ) (y : Bp S) {x : Fine} (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1) :
    landauSiteWeight w x = w y ∧ vectorBlockSpacing S x = vectorBlockSpacing S y.1 := by
  have hb : bc S.toDomSeq x = y.1 := bc_of_mem_blk S.toDomSeq y.2 hx
  refine ⟨?_, ?_⟩
  · show w ⟨bc S.toDomSeq x, bc_mem_detB S x⟩ = w y
    congr 1
    exact Subtype.ext hb
  · have hsc : S.toDomSeq.sc x = S.toDomSeq.sc y.1 := by rw [← sc_bc S.toDomSeq x, hb]
    simp only [vectorBlockSpacing, hsc]

lemma landauValueNorm_bdd {ι : Type*} [Finite ι] (w : Bp S → ℝ) (σ : ℝ) (f : ι → Fine → Mat) :
    BddAbove {t | ∃ i x, t = landauSiteWeight w x * vectorBlockSpacing S x ^ (-σ) * ‖f i x‖} := by
  refine (Set.Finite.subset (Set.finite_range fun p : ι × Fine =>
    landauSiteWeight w p.2 * vectorBlockSpacing S p.2 ^ (-σ) * ‖f p.1 p.2‖) ?_).bddAbove
  rintro _ ⟨i, x, rfl⟩
  exact ⟨(i, x), rfl⟩

/-- **`ϖ(y)‖A‖_{y,β} ≤ 2‖A‖_{ϖ,β}`**: the terms of `‖A‖_{y,β}` are terms of the suprema of `‖A‖_{ϖ,β}` at the sites of
`Δ(y)` and at `y`. -/
theorem yNorm_le_response (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (A : Forms) {w : Bp S → ℝ}
    (hw : ∀ z, 0 < w z) (y : Bp S) :
    w y * yNorm U β A y ≤ 2 * retainedTripleResponseNorm U w β A := by
  have hsp := vectorBlockSpacing_pos S y.1
  have hwy := hw y
  have hc1 : 0 < w y * vectorBlockSpacing S y.1 := mul_pos hwy hsp
  have hc2 : 0 < w y * vectorBlockSpacing S y.1 ^ 2 := mul_pos hwy (pow_pos hsp 2)
  -- the values on `Δ(y)`
  have hv : w y * vectorBlockSpacing S y.1 * sSup {t | ∃ (i : Fin 4) (x : Fine),
      x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 ∧ t = ‖A i x‖} ≤ landauFieldNorm U w A := by
    have hle : sSup {t | ∃ (i : Fin 4) (x : Fine), x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 ∧ t = ‖A i x‖} ≤
        landauFieldNorm U w A / (w y * vectorBlockSpacing S y.1) := by
      refine Real.sSup_le ?_ ?_
      · rintro _ ⟨i, x, hx, rfl⟩
        rw [le_div_iff₀ hc1]
        obtain ⟨e1, e2⟩ := blk_site w y hx
        have h := le_csSup (landauValueNorm_bdd w (-1) A) ⟨i, x, rfl⟩
        have e : vectorBlockSpacing S x ^ (-(-1 : ℝ)) = vectorBlockSpacing S x := by rw [neg_neg, Real.rpow_one]
        rw [e, e1, e2] at h
        calc ‖A i x‖ * (w y * vectorBlockSpacing S y.1) = w y * vectorBlockSpacing S y.1 * ‖A i x‖ := by ring
          _ ≤ landauValueNorm w (-1) A := h
          _ ≤ landauFieldNorm U w A := le_max_left _ _
      · refine div_nonneg ((le_csSup (landauValueNorm_bdd w (-1) A) ⟨0, 0, rfl⟩).trans' ?_ |>.trans
          (le_max_left _ _)) hc1.le
        exact mul_nonneg (mul_nonneg (hw _).le (Real.rpow_nonneg (vectorBlockSpacing_pos S _).le _))
          (norm_nonneg _)
    calc _ ≤ w y * vectorBlockSpacing S y.1 * (landauFieldNorm U w A / (w y * vectorBlockSpacing S y.1)) :=
          mul_le_mul_of_nonneg_left hle hc1.le
      _ = landauFieldNorm U w A := by field_simp
  -- the differences on `Δ(y)`
  have hd : w y * vectorBlockSpacing S y.1 ^ 2 * sSup {t | ∃ (i : Fin 4 × Fin 4) (x : Fine),
      x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 ∧ t = ‖Dfw (PairConcrete.aC S) U i.1 (A i.2) x‖} ≤
        landauFieldNorm U w A := by
    have hb := landauValueNorm_bdd w (-2) (fun i : Fin 4 × Fin 4 => Dfw (PairConcrete.aC S) U i.1 (A i.2))
    have hle : sSup {t | ∃ (i : Fin 4 × Fin 4) (x : Fine), x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 ∧
        t = ‖Dfw (PairConcrete.aC S) U i.1 (A i.2) x‖} ≤ landauFieldNorm U w A / (w y * vectorBlockSpacing S y.1 ^ 2) := by
      refine Real.sSup_le ?_ ?_
      · rintro _ ⟨i, x, hx, rfl⟩
        rw [le_div_iff₀ hc2]
        obtain ⟨e1, e2⟩ := blk_site w y hx
        have h := le_csSup hb ⟨i, x, rfl⟩
        have e : vectorBlockSpacing S x ^ (-(-2 : ℝ)) = vectorBlockSpacing S x ^ 2 := by
          rw [neg_neg]; exact_mod_cast Real.rpow_natCast _ 2
        rw [e, e1, e2] at h
        calc ‖Dfw (PairConcrete.aC S) U i.1 (A i.2) x‖ * (w y * vectorBlockSpacing S y.1 ^ 2) =
              w y * vectorBlockSpacing S y.1 ^ 2 * ‖Dfw (PairConcrete.aC S) U i.1 (A i.2) x‖ := by ring
          _ ≤ landauValueNorm w (-2) (fun i : Fin 4 × Fin 4 => Dfw (PairConcrete.aC S) U i.1 (A i.2)) := h
          _ ≤ landauFieldNorm U w A := le_max_right _ _
      · refine div_nonneg ((le_csSup hb ⟨(0, 0), 0, rfl⟩).trans' ?_ |>.trans (le_max_right _ _)) hc2.le
        exact mul_nonneg (mul_nonneg (hw _).le (Real.rpow_nonneg (vectorBlockSpacing_pos S _).le _))
          (norm_nonneg _)
    calc _ ≤ w y * vectorBlockSpacing S y.1 ^ 2 *
          (landauFieldNorm U w A / (w y * vectorBlockSpacing S y.1 ^ 2)) := mul_le_mul_of_nonneg_left hle hc2.le
      _ = landauFieldNorm U w A := by field_simp
  -- the modulus at `y` is the modulus part of the term at `y` of the Hölder norm
  have hterm : ∀ z : Bp S, 0 ≤ w z * vectorBlockSpacing S z.1 ^ 2 * (sSup {t | ∃ (i : Fin 4 × Fin 4) (x : Fine),
      x ∈ {x | Blocks.dinf z.1 x < S.L ^ S.toDomSeq.sc z.1} ∧ t = ‖Dfw (PairConcrete.aC S) U i.1 (A i.2) x‖} +
        yMod U β A z) := fun z => by
    have h1 : 0 ≤ sSup {t | ∃ (i : Fin 4 × Fin 4) (x : Fine),
        x ∈ {x | Blocks.dinf z.1 x < S.L ^ S.toDomSeq.sc z.1} ∧ t = ‖Dfw (PairConcrete.aC S) U i.1 (A i.2) x‖} :=
      Real.sSup_nonneg fun _ ⟨_, _, _, h⟩ => h ▸ norm_nonneg _
    have := yMod_nonneg U β A z
    have := (hw z).le
    have := (vectorBlockSpacing_pos S z.1).le
    positivity
  have hspz : ∀ z : Bp S, (a0 S * aB S z) ^ (-(-2 : ℝ)) = vectorBlockSpacing S z.1 ^ 2 := fun z => by
    have e : a0 S * aB S z = vectorBlockSpacing S z.1 := by simp only [aB, vectorBlockSpacing]
    rw [e, neg_neg]; exact_mod_cast Real.rpow_natCast _ 2
  have hG : ∀ z : Bp S, w z * vectorBlockSpacing S z.1 ^ 2 * (sSup {t | ∃ (i : Fin 4 × Fin 4) (x : Fine),
      x ∈ {x | Blocks.dinf z.1 x < S.L ^ S.toDomSeq.sc z.1} ∧ t = ‖Dfw (PairConcrete.aC S) U i.1 (A i.2) x‖} +
        yMod U β A z) ≤ retainedDivergenceOperatorGradientNorm U w β A := fun z => by
    unfold retainedDivergenceOperatorGradientNorm landauLocalHolderNorm
    refine le_trans (le_of_eq ?_) (le_ciSup (Set.finite_range _).bddAbove z)
    dsimp only
    rw [hspz z]
    rfl
  have hm : w y * vectorBlockSpacing S y.1 ^ 2 * yMod U β A y ≤ retainedDivergenceOperatorGradientNorm U w β A := by
    refine le_trans ?_ (hG y)
    have h1 : 0 ≤ sSup {t | ∃ (i : Fin 4 × Fin 4) (x : Fine),
        x ∈ {x | Blocks.dinf y.1 x < S.L ^ S.toDomSeq.sc y.1} ∧ t = ‖Dfw (PairConcrete.aC S) U i.1 (A i.2) x‖} :=
      Real.sSup_nonneg fun _ ⟨_, _, _, h⟩ => h ▸ norm_nonneg _
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h1) hc2.le
  have hL : 0 ≤ landauFieldNorm U w A := (le_max_left _ _).trans' (le_csSup_of_le (landauValueNorm_bdd w (-1) A)
    ⟨0, 0, rfl⟩ (mul_nonneg (mul_nonneg (hw _).le (Real.rpow_nonneg (vectorBlockSpacing_pos S _).le _))
      (norm_nonneg _)))
  have hGn : 0 ≤ retainedDivergenceOperatorGradientNorm U w β A := (hterm y).trans (hG y)
  show w y * yNorm U β A y ≤ 2 * (landauFieldNorm U w A + retainedDivergenceOperatorGradientNorm U w β A)
  unfold yNorm
  have e : w y * (vectorBlockSpacing S y.1 * sSup {t | ∃ (i : Fin 4) (x : Fine),
      x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 ∧ t = ‖A i x‖} +
    vectorBlockSpacing S y.1 ^ 2 * sSup {t | ∃ (i : Fin 4 × Fin 4) (x : Fine),
      x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 ∧ t = ‖Dfw (PairConcrete.aC S) U i.1 (A i.2) x‖} +
    vectorBlockSpacing S y.1 ^ 2 * yMod U β A y) =
      w y * vectorBlockSpacing S y.1 * sSup {t | ∃ (i : Fin 4) (x : Fine),
        x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 ∧ t = ‖A i x‖} +
      w y * vectorBlockSpacing S y.1 ^ 2 * sSup {t | ∃ (i : Fin 4 × Fin 4) (x : Fine),
        x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 ∧ t = ‖Dfw (PairConcrete.aC S) U i.1 (A i.2) x‖} +
      w y * vectorBlockSpacing S y.1 ^ 2 * yMod U β A y := by ring
  rw [e]
  linarith only [hv, hd, hm, hL, hGn]

/-- The value and the difference at a site, from the norm at the point of its block. -/
lemma site_le_yNorm (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (A : Forms) (x : Fine) :
    vectorBlockSpacing S x * ‖fun i => A i x‖ ≤ yNorm U β A ⟨bc S.toDomSeq x, bc_mem_detB S x⟩ ∧
      vectorBlockSpacing S x ^ 2 * ‖fun i : Fin 4 × Fin 4 => Dfw (PairConcrete.aC S) U i.1 (A i.2) x‖ ≤
        yNorm U β A ⟨bc S.toDomSeq x, bc_mem_detB S x⟩ := by
  set y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  have hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 := mem_blk_bc S x
  have e2 : vectorBlockSpacing S x = vectorBlockSpacing S y.1 := (blk_site (fun _ => (1 : ℝ)) y hx).2
  have hsp := (vectorBlockSpacing_pos S y.1).le
  have h1 := blk_val_nonneg A y
  have h2 := blk_grad_nonneg U A y
  have h3 := yMod_nonneg U β A y
  have hv : ‖fun i => A i x‖ ≤ sSup {t | ∃ (i : Fin 4) (x : Fine),
      x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 ∧ t = ‖A i x‖} := by
    refine (pi_norm_le_iff_of_nonneg h1).2 fun i => le_csSup (blk_val_bdd A y) ⟨i, x, hx, rfl⟩
  have hd : ‖fun i : Fin 4 × Fin 4 => Dfw (PairConcrete.aC S) U i.1 (A i.2) x‖ ≤ sSup {t | ∃ (i : Fin 4 × Fin 4)
      (x : Fine), x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 ∧ t = ‖Dfw (PairConcrete.aC S) U i.1 (A i.2) x‖} := by
    refine (pi_norm_le_iff_of_nonneg h2).2 fun i => le_csSup (blk_grad_bdd U A y) ⟨i, x, hx, rfl⟩
  rw [e2]
  unfold yNorm
  constructor
  · have := mul_le_mul_of_nonneg_left hv hsp
    nlinarith only [this, h2, h3, hsp, sq_nonneg (vectorBlockSpacing S y.1)]
  · have := mul_le_mul_of_nonneg_left hd (sq_nonneg (vectorBlockSpacing S y.1))
    nlinarith only [this, h1, h3, hsp, sq_nonneg (vectorBlockSpacing S y.1)]

/-- **`‖A‖_{ϖ,β} ≤ (2 + E_L)sup_y ϖ(y)‖A‖_{y,β}`**, `E_L = L²e^{θ(4L+2)}`, for a weight of the rate `θ` and
`RM > 4L + 2`: the values at a site through the point of its block, the values on `Δ̃(y)` through the blocks of their
sites (`window_weight_le`), and the modulus at `y`. -/
theorem response_le_of_yNorm (hRM : 4 * (S.L : ℝ) + 2 < ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (A : Forms) {θ : ℝ} (hθ : 0 ≤ θ) {w : Bp S → ℝ}
    (hw : landauWeightOfRate θ w) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ y : Bp S, w y * yNorm U β A y ≤ M) :
    retainedTripleResponseNorm U w β A ≤ (2 + (S.L : ℝ) ^ 2 * Real.exp (θ * (4 * S.L + 2))) * M := by
  set E := (S.L : ℝ) ^ 2 * Real.exp (θ * (4 * S.L + 2)) with hE
  have hE0 : 0 ≤ E := by positivity
  -- at a site, through the point of its block
  have hsite : ∀ x : Fine, landauSiteWeight w x * vectorBlockSpacing S x * ‖fun i => A i x‖ ≤ M ∧
      landauSiteWeight w x * vectorBlockSpacing S x ^ 2 *
        ‖fun i : Fin 4 × Fin 4 => Dfw (PairConcrete.aC S) U i.1 (A i.2) x‖ ≤ M := fun x => by
    obtain ⟨h1, h2⟩ := site_le_yNorm U β A x
    have hwx : 0 ≤ landauSiteWeight w x := (hw.1 _).le
    have hMy := hM ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
    have e : landauSiteWeight w x = w ⟨bc S.toDomSeq x, bc_mem_detB S x⟩ := rfl
    constructor
    · rw [mul_assoc, e]; exact (mul_le_mul_of_nonneg_left h1 (e ▸ hwx)).trans hMy
    · rw [mul_assoc, e]; exact (mul_le_mul_of_nonneg_left h2 (e ▸ hwx)).trans hMy
  have hL : landauFieldNorm U w A ≤ M := by
    refine max_le (Real.sSup_le ?_ hM0) (Real.sSup_le ?_ hM0)
    · rintro _ ⟨i, x, rfl⟩
      have e : vectorBlockSpacing S x ^ (-(-1 : ℝ)) = vectorBlockSpacing S x := by rw [neg_neg, Real.rpow_one]
      rw [e]
      refine le_trans ?_ (hsite x).1
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i => A i x) i)
        (mul_nonneg (hw.1 _).le (vectorBlockSpacing_pos S x).le)
    · rintro _ ⟨i, x, rfl⟩
      have e : vectorBlockSpacing S x ^ (-(-2 : ℝ)) = vectorBlockSpacing S x ^ 2 := by
        rw [neg_neg]; exact_mod_cast Real.rpow_natCast _ 2
      rw [e]
      refine le_trans ?_ (hsite x).2
      exact mul_le_mul_of_nonneg_left
        (norm_le_pi_norm (fun i : Fin 4 × Fin 4 => Dfw (PairConcrete.aC S) U i.1 (A i.2) x) i)
        (mul_nonneg (hw.1 _).le (sq_nonneg _))
  have hGr : retainedDivergenceOperatorGradientNorm U w β A ≤ (E + 1) * M := by
    refine Real.iSup_le (fun y => ?_) (mul_nonneg (by linarith) hM0)
    dsimp only
    set c := w y * (a0 S * aB S y) ^ (-(-2 : ℝ)) with hc
    have hsp : a0 S * aB S y = vectorBlockSpacing S y.1 := by simp only [aB, vectorBlockSpacing]
    have hc2 : c = w y * vectorBlockSpacing S y.1 ^ 2 := by
      rw [hc, hsp, neg_neg]; exact_mod_cast congrArg _ (Real.rpow_natCast _ 2)
    have hcpos : 0 < c := by rw [hc2]; exact mul_pos (hw.1 y) (pow_pos (vectorBlockSpacing_pos S _) 2)
    have hsup : sSup {t | ∃ (i : Fin 4 × Fin 4) (x : Fine), x ∈ {x | Blocks.dinf y.1 x < S.L ^ S.toDomSeq.sc y.1} ∧
        t = ‖Dfw (PairConcrete.aC S) U i.1 (A i.2) x‖} ≤ E * M / c := by
      refine Real.sSup_le ?_ (div_nonneg (mul_nonneg hE0 hM0) hcpos.le)
      rintro _ ⟨i, x, hx, rfl⟩
      rw [le_div_iff₀ hcpos]
      have hxr : (Blocks.dinf y.1 x : ℝ) < (S.L : ℝ) ^ S.toDomSeq.sc y.1 := by exact_mod_cast hx
      have hW := window_weight_le hRM hθ hw y hxr
      have hn := norm_le_pi_norm (fun i : Fin 4 × Fin 4 => Dfw (PairConcrete.aC S) U i.1 (A i.2) x) i
      have hs := (hsite x).2
      have e : landauSiteWeight w x = w ⟨bc S.toDomSeq x, bc_mem_detB S x⟩ := rfl
      rw [e] at hs
      rw [hc2]
      calc ‖Dfw (PairConcrete.aC S) U i.1 (A i.2) x‖ * (w y * vectorBlockSpacing S y.1 ^ 2)
          ≤ ‖Dfw (PairConcrete.aC S) U i.1 (A i.2) x‖ * (E * (w ⟨bc S.toDomSeq x, bc_mem_detB S x⟩ *
            vectorBlockSpacing S (bc S.toDomSeq x) ^ 2)) := mul_le_mul_of_nonneg_left hW (norm_nonneg _)
        _ = E * (w ⟨bc S.toDomSeq x, bc_mem_detB S x⟩ * vectorBlockSpacing S (bc S.toDomSeq x) ^ 2 *
            ‖Dfw (PairConcrete.aC S) U i.1 (A i.2) x‖) := by ring
        _ ≤ E * M := by
            refine mul_le_mul_of_nonneg_left (le_trans ?_ hs) hE0
            have esp : vectorBlockSpacing S (bc S.toDomSeq x) = vectorBlockSpacing S x := by
              simp only [vectorBlockSpacing, sc_bc]
            rw [esp]
            exact mul_le_mul_of_nonneg_left hn (mul_nonneg (hw.1 _).le (sq_nonneg _))
    have hmod : c * yMod U β A y ≤ M := by
      rw [hc2]
      refine le_trans ?_ (hM y)
      have h1 := blk_val_nonneg A y
      have h2 := blk_grad_nonneg U A y
      have hsp0 := (vectorBlockSpacing_pos S y.1).le
      have hwy := (hw.1 y).le
      unfold yNorm
      have h3 : 0 ≤ w y * (vectorBlockSpacing S y.1 * sSup {t | ∃ (i : Fin 4) (x : Fine),
          x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 ∧ t = ‖A i x‖}) := by positivity
      have h4 : 0 ≤ w y * (vectorBlockSpacing S y.1 ^ 2 * sSup {t | ∃ (i : Fin 4 × Fin 4) (x : Fine),
          x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 ∧ t = ‖Dfw (PairConcrete.aC S) U i.1 (A i.2) x‖}) := by
        positivity
      nlinarith only [h3, h4]
    have h1 : c * sSup {t | ∃ (i : Fin 4 × Fin 4) (x : Fine), x ∈ {x | Blocks.dinf y.1 x < S.L ^ S.toDomSeq.sc y.1} ∧
        t = ‖Dfw (PairConcrete.aC S) U i.1 (A i.2) x‖} ≤ E * M := by
      have := mul_le_mul_of_nonneg_left hsup hcpos.le
      rwa [mul_div_cancel₀ _ hcpos.ne'] at this
    show c * (_ + yMod U β A y) ≤ (E + 1) * M
    rw [mul_add]
    linarith
  show landauFieldNorm U w A + retainedDivergenceOperatorGradientNorm U w β A ≤ (2 + E) * M
  linarith

end WalkFamilies
end CoreLean
