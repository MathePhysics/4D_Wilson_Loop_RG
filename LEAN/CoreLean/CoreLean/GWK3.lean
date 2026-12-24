module

public import CoreLean.GWK2
public import CoreLean.LocalUnitsProof
public import CoreLean.WalkFirstFactor

@[expose] public section

/-! # Single-block bounds of maps of `1`-forms as block bounds

`def:block-bounds` for a map `T` of `1`-forms (sources to sources) with the exponent `0`: if `T` reads its argument on a set
`X` of sites, also after the restriction to the blocks whose centres lie in `X`, if its values vanish at the sites whose
block centres lie outside `X`, and if `‖TJ(x, μ)‖ ≤ b e^{-ρd(y(x), y₀)}m` for every `J` supported in one block `Δ(y₀)` with
`‖J‖_∞ ≤ m`, then `T` has the block bound `(b, 0, ρ)` in `X`: decompose the argument into its block pieces (`sum_blockPiece`).
* `cutB`, `piece1`, `HB_src1_of_single`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

open Classical in
/-- The `1`-form restricted to the blocks whose centres lie in `X`. -/
def cutB (X : Set Fine) (J : Forms) : Forms := fun μ x => if bc S.toDomSeq x ∈ X then J μ x else 0

/-- The block piece of a `1`-form. -/
def piece1 (J : Forms) (z : Bp S) : Forms := fun μ => blockPiece (J μ) z

omit [NeZero N] in
lemma sum_piece1 (J : Forms) : ∑ z : Bp S, piece1 J z = J := by
  funext μ
  rw [Finset.sum_apply]
  exact sum_blockPiece (J μ)

omit [NeZero N] in
open Classical in
lemma piece1_supp (J : Forms) (z : Bp S) (μ : Fin 4) (x : Fine) (hx : bc S.toDomSeq x ≠ z.1) :
    piece1 J z μ x = 0 := by
  refine blockPiece_of_not_mem (J μ) z fun hb => hx ?_
  exact bc_of_mem_blk S.toDomSeq z.2 hb

open Classical in
/-- A piece of the cut form is bounded by the block norm of the form on its block, and vanishes off `X`. -/
lemma piece1_cut_le (U : Config N (SequenceAverages.N0 S)) (X : Set Fine) (J : Forms) (z : Bp S) (μ : Fin 4)
    (x : Fine) :
    ‖piece1 (cutB X J) z μ x‖ ≤ if z.1 ∈ X then (sourceKind1 (N := N) (S := S)).blk U J z else 0 := by
  unfold piece1 blockPiece
  by_cases hb : x ∈ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1
  · rw [if_pos hb]
    have hbc : bc S.toDomSeq x = z.1 := bc_of_mem_blk S.toDomSeq z.2 hb
    unfold cutB
    rw [hbc]
    by_cases hz : z.1 ∈ X
    · rw [if_pos hz, if_pos hz]
      change ‖J μ x‖ ≤ supSet J (blockOf z : Set Fine)
      exact (norm_le_pi_norm (fun i => J i x) μ).trans (norm_le_supSet J (X := (blockOf z : Set Fine))
        (Finset.mem_coe.2 hb))
    · rw [if_neg hz, if_neg hz, norm_zero]
  · rw [if_neg hb, norm_zero]
    split_ifs
    · exact (sourceKind1_isBlockNorm (N := N) (S := S)).nonneg U J z
    · exact le_rfl

open Classical in
/-- **A single-block bound of a map of `1`-forms gives its block bound with the exponent `0`.** -/
theorem HB_src1_of_single (U : Config N (SequenceAverages.N0 S)) (T : Forms →ₗ[ℂ] Forms) (X : Set Fine)
    {b ρ : ℝ} (hb : 0 ≤ b)
    (hrest : ∀ J, T J = T ((sourceKind1 (N := N) (S := S)).rest X J))
    (hcut : ∀ J, T J = T (cutB X J))
    (hvan : ∀ J μ x, bc S.toDomSeq x ∉ X → T J μ x = 0)
    (hsing : ∀ (y₀ : Bp S) (J : Forms) (m : ℝ), 0 ≤ m → (∀ μ x, ‖J μ x‖ ≤ m) →
      (∀ μ x, bc S.toDomSeq x ≠ y₀.1 → J μ x = 0) → ∀ μ x,
      ‖T J μ x‖ ≤ b * Real.exp (-(ρ * S.dF (bc S.toDomSeq x) y₀.1)) * m) :
    HasBlockBound (sourceKind1 (N := N) (S := S)) sourceKind1 U T X b 0 ρ := by
  refine ⟨hrest, fun J y hy => ?_, fun J y hy => ?_⟩
  · -- vanishing off `X`
    refine le_antisymm ?_ ((sourceKind1_isBlockNorm (N := N) (S := S)).nonneg U _ y)
    change supSet (T J) (blockOf y : Set Fine) ≤ 0
    refine supSet_le_of _ _ le_rfl fun x hx => ?_
    have hbc : bc S.toDomSeq x = y.1 := bc_of_mem_blk S.toDomSeq y.2 (Finset.mem_coe.1 hx)
    refine (pi_norm_le_iff_of_nonneg le_rfl).2 fun μ => ?_
    rw [hvan J μ x (by rw [hbc]; exact hy), norm_zero]
  · -- the bound
    have hS0 : 0 ≤ ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ X),
        Real.exp (-(ρ * S.dF y.1 y'.1)) * (sourceKind1 (N := N) (S := S)).blk U J y' :=
      Finset.sum_nonneg fun y' _ => mul_nonneg (Real.exp_pos _).le
        ((sourceKind1_isBlockNorm (N := N) (S := S)).nonneg U J y')
    rw [zpow_zero, mul_one]
    change supSet (T J) (blockOf y : Set Fine) ≤ _
    refine supSet_le_of _ _ (mul_nonneg hb hS0) fun x hx => ?_
    have hbc : bc S.toDomSeq x = y.1 := bc_of_mem_blk S.toDomSeq y.2 (Finset.mem_coe.1 hx)
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hb hS0)).2 fun μ => ?_
    have hdec : T J μ x = ∑ y' : Bp S, T (piece1 (cutB X J) y') μ x := by
      rw [hcut J]
      conv_lhs => rw [← sum_piece1 (cutB X J)]
      rw [map_sum, Finset.sum_apply, Finset.sum_apply]
    rw [hdec]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun y' _ => ?_
    have hm := fun μ' x' => piece1_cut_le U X J y' μ' x'
    split_ifs at hm ⊢ with hy'
    · have h1 := hsing y' (piece1 (cutB X J) y') ((sourceKind1 (N := N) (S := S)).blk U J y')
        ((sourceKind1_isBlockNorm (N := N) (S := S)).nonneg U J y') hm (piece1_supp (cutB X J) y') μ x
      rw [hbc] at h1
      exact h1.trans (le_of_eq (by ring))
    · have h1 := hsing y' (piece1 (cutB X J) y') 0 le_rfl hm (piece1_supp (cutB X J) y') μ x
      rw [mul_zero] at h1
      exact h1

end WalkFamilies
end CoreLean

end
