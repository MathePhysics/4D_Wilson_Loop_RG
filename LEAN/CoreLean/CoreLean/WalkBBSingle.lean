/-
`BB_of_single` on the fine model (BALABAN_CORE.tex, `def:block-bounds`: the block bounds of a factor from its bounds on
the sources supported in one block): the decomposition of a function into its restrictions to the blocks (`blkPart`,
`sum_blkPart`), for maps of `0`-forms with the block norms `[·]_y` of the sources, and for maps of `1`-forms with the
block norm `[J]_y = Σ_μ[J_μ]_y`.

* `blkPart_nrmB_le`, `sum_blkPart_Bp`, `norm_blkPart_le`; `nrmB1`; `BB_fine_of_single`, `BB_fine1_of_single`.
-/
module

public import CoreLean.BlockCalcSingle
public import CoreLean.WalkGpTKerD

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SFBox WalkBridge PartitionUnity CompressedInverse
  SequenceOperators BlockCalc

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (T : SeqDom) [NeZero N]

/-- The sum of the restrictions to the blocks, over the points of `𝐁`. -/
lemma sum_blkPart_Bp (f : Site (SequenceAverages.N0 T) → Mat) :
    ∑ y' : Bp T, blkPart T.toDomSeq y'.1 f = f := by
  calc ∑ y' : Bp T, blkPart T.toDomSeq y'.1 f = ∑ z ∈ detB T.toDomSeq, blkPart T.toDomSeq z f :=
        Finset.sum_coe_sort (detB T.toDomSeq) (fun z => blkPart T.toDomSeq z f)
    _ = f := sum_blkPart T.toDomSeq f

lemma blkPart_mem (y' : Bp T) (f : Site (SequenceAverages.N0 T) → Mat) {x : Site (SequenceAverages.N0 T)}
    (hx : x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y'.1) y'.1) : blkPart T.toDomSeq y'.1 f x = f x := by
  simp only [blkPart]
  rw [if_pos (bc_of_mem_blk _ y'.2 hx)]

lemma blkPart_nrmB_le (y' : Bp T) (f : Site (SequenceAverages.N0 T) → Mat) :
    nrmB T (blkPart T.toDomSeq y'.1 f) y' ≤ nrmB T f y' :=
  nrmB_le_of (nrmB_nonneg _ _) fun x hx => by rw [blkPart_mem T y' f hx]; exact norm_le_nrmB f y' hx

lemma norm_blkPart_le (y' : Bp T) (f : Site (SequenceAverages.N0 T) → Mat) (x : Site (SequenceAverages.N0 T)) :
    ‖blkPart T.toDomSeq y'.1 f x‖ ≤ nrmB T (blkPart T.toDomSeq y'.1 f) y' := by
  by_cases hx : x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y'.1) y'.1
  · exact norm_le_nrmB _ y' hx
  · rw [blkPart_supp T.toDomSeq y'.2 f x hx, norm_zero]; exact nrmB_nonneg _ _

/-- **The block bound of an additive map of the fine model** from its bounds on the single-block sources. -/
theorem BB_fine_of_single (A : (Site (SequenceAverages.N0 T) → Mat) →+ (Site (SequenceAverages.N0 T) → Mat))
    {Xo : Finset (Bp T)} {b δ : ℝ} {p : ℤ} (hb : 0 ≤ b)
    (hsing : ∀ (y' : Bp T) (g : Site (SequenceAverages.N0 T) → Mat) {gs : ℝ}, 0 ≤ gs →
      (∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y'.1) y'.1 → g x = 0) → (∀ x, ‖g x‖ ≤ gs) →
      ∀ y, nrmB T (A g) y ≤ if y ∈ Xo then b * aB T y ^ p * Real.exp (-(δ * dB T y y')) * gs else 0) :
    BB (aB T) (dB T) A (nrmB T) (nrmB T) Xo Finset.univ b p δ := by
  refine BB_of_single (a := aB T) (d := dB T) (nrm₁ := nrmB T) (nrm₂ := nrmB T) A (fun y' f => blkPart T.toDomSeq y'.1 f) (sum_blkPart_Bp T) (fun f y' => blkPart_nrmB_le T y' f)
    (fun v y => nrmB_nonneg v y) (fun s g y => nrmB_sum_le s g y)
    (fun y => mul_nonneg hb (zpow_pos (aB_pos T y) _).le) fun f y' y => ?_
  refine (hsing y' _ (nrmB_nonneg _ _) (fun x hx => blkPart_supp T.toDomSeq y'.2 f x hx)
    (norm_blkPart_le T y' f) y).trans (le_of_eq ?_)
  split_ifs <;> ring

/-- **The block norm of `1`-forms**, `[J]_y = Σ_μ[J_μ]_y`. -/
def nrmB1 (J : Fin 4 → Site (SequenceAverages.N0 T) → Mat) (y : Bp T) : ℝ := ∑ μ, nrmB T (J μ) y

/-- **The block bound of an additive map from `1`-forms** from its bounds on the single-block sources. -/
theorem BB_fine1_of_single
    (A : (Fin 4 → Site (SequenceAverages.N0 T) → Mat) →+ (Site (SequenceAverages.N0 T) → Mat))
    {Xo : Finset (Bp T)} {b δ : ℝ} {p : ℤ} (hb : 0 ≤ b)
    (hsing : ∀ (y' : Bp T) (J : Fin 4 → Site (SequenceAverages.N0 T) → Mat) {gs : ℝ}, 0 ≤ gs →
      (∀ μ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y'.1) y'.1 → J μ x = 0) → (∀ μ x, ‖J μ x‖ ≤ gs) →
      ∀ y, nrmB T (A J) y ≤ if y ∈ Xo then b * aB T y ^ p * Real.exp (-(δ * dB T y y')) * gs else 0) :
    BB (aB T) (dB T) A (nrmB1 T) (nrmB T) Xo Finset.univ (4 * b) p δ := by
  have hb4 : 0 ≤ 4 * b := by positivity
  refine BB_of_single (a := aB T) (d := dB T) (nrm₁ := nrmB1 T) (nrm₂ := nrmB T) A (fun y' J => fun μ => blkPart T.toDomSeq y'.1 (J μ)) (fun J => ?_) (fun J y' => ?_)
    (fun v y => nrmB_nonneg v y) (fun s g y => nrmB_sum_le s g y)
    (fun y => mul_nonneg hb4 (zpow_pos (aB_pos T y) _).le) fun J y' y => ?_
  · funext μ
    rw [Finset.sum_apply]
    exact sum_blkPart_Bp T (J μ)
  · exact Finset.sum_le_sum fun μ _ => blkPart_nrmB_le T y' (J μ)
  · -- the sup of the components is at most the block norm of the `1`-form
    set J' : Fin 4 → Site (SequenceAverages.N0 T) → Mat := fun μ => blkPart T.toDomSeq y'.1 (J μ) with hJ'
    have hgs : ∀ μ x, ‖J' μ x‖ ≤ nrmB1 T J' y' := fun μ x =>
      (norm_blkPart_le T y' (J μ) x).trans (Finset.single_le_sum (f := fun μ => nrmB T (J' μ) y')
        (fun μ _ => nrmB_nonneg _ _) (Finset.mem_univ μ))
    have h0 : 0 ≤ nrmB1 T J' y' := Finset.sum_nonneg fun μ _ => nrmB_nonneg _ _
    refine (hsing y' J' h0 (fun μ x hx => blkPart_supp T.toDomSeq y'.2 (J μ) x hx) hgs y).trans ?_
    split_ifs
    · have hX : 0 ≤ b * aB T y ^ p * Real.exp (-(δ * dB T y y')) * nrmB1 T J' y' := by
        have := zpow_pos (aB_pos T y) p
        positivity
      show b * aB T y ^ p * Real.exp (-(δ * dB T y y')) * nrmB1 T J' y' ≤
        4 * b * aB T y ^ p * (Real.exp (-(δ * dB T y y')) * nrmB1 T J' y')
      rw [show 4 * b * aB T y ^ p * (Real.exp (-(δ * dB T y y')) * nrmB1 T J' y') =
        4 * (b * aB T y ^ p * Real.exp (-(δ * dB T y y')) * nrmB1 T J' y') by ring]
      linarith
    · exact le_rfl

end WalkLocal
end CoreLean

end
