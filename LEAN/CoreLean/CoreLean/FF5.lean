module

public import CoreLean.FF4
public import CoreLean.GWK3
public import CoreLean.KindsBlockNorm

@[expose] public section

/-! # Block bounds from sources to fields of `1`-forms

`def:block-bounds` for a linear map `T` of `1`-forms from sources (`sourceKind1`) to fields (`fieldKind1 β`, the norm
`N_y` of `field 4`) with the exponent `1`: if `T` reads its argument on `X`, also after the restriction to the blocks
whose centres lie in `X` (`cutB`), if `T J` vanishes on the closed ball of radius `L^{j(y)}` about every point `y ∉ X`,
and if `N_y(TJ) ≤ c a_y Σ_z e^{-rd(y,z)}[J]_z` with `[J]_z = Σ_i ‖J_i‖_{∞,Δ(z)}` (`first_factor_fieldNorm4`), then `T`
has the block bound `(4c/a₀, 1, r)` in `X`: `[cutB X J]_z ≤ 4‖J‖_{∞,Δ(z)}` for `z ∈ X` and `= 0` otherwise, and the
spacing of `y` is `a₀a_y`.
* `fieldNorm4_of_vanish`, `nrm4_cut_le`, `HB_field4`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  Transports

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

omit [NeZero N] in
/-- **`N_y` of a `1`-form vanishing on the closed ball of radius `L^{j(y)}` about `y` is at most `0`.** -/
theorem fieldNorm4_of_vanish {U : Config N (SequenceAverages.N0 S)} (β : ℝ) (y : Bp S) (u : Forms)
    (hu : ∀ i x, Blocks.dinf x y.1 ≤ S.L ^ S.toDomSeq.sc y.1 → u i x = 0) :
    retainedBlockNorm U β (.field 4) u y ≤ 0 := by
  have hD : ∀ i μ x, Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 →
      Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U μ (u i) x = 0 := by
    intro i μ x hx
    have h1 := hu i x hx.le
    have h2 := hu i (x + unit _ μ)
      (by have := Blocks.dinf_triangle (x + unit _ μ) x y.1; have := dinf_add_unit x μ; omega)
    simp only [Dfw, h1, h2, sub_zero]
    simp [Ad]
  unfold retainedBlockNorm
  refine add_nonpos (Real.sSup_nonpos ?_) (Real.sSup_nonpos ?_)
  · rintro t ⟨x, hx, rfl⟩
    have hxy : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 := by exact_mod_cast SFBounds.dinf_lt_of_blk S hx
    have e : (fun j : Fin 4 × Fin 4 => Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U j.2 (u j.1) x) = 0 :=
      funext fun j => hD j.1 j.2 x hxy
    have e2 : (fun i : Fin 4 => u i x) = 0 := funext fun i => hu i x hxy.le
    rw [e, e2]
    simp
  · rintro t ⟨k, x, x', γ, hx, hx', -, -, rfl⟩
    show _ * ‖Ad (U.hol γ) (Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U k.2 (u k.1) x') -
      Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U k.2 (u k.1) x‖ ≤ 0
    rw [hD k.1 k.2 x hx, hD k.1 k.2 x' hx']
    simp [Ad]

open Classical in
/-- **The block sums of the cut form**: `[cutB X J]_z ≤ 4‖J‖_{∞,Δ(z)}` for `z ∈ X`, `0` otherwise. -/
lemma nrm4_cut_le (U : Config N (SequenceAverages.N0 S)) (X : Set Fine) (J : Forms) (z : Bp S) :
    nrm4 (cutB X J) z ≤ if z.1 ∈ X then 4 * (sourceKind1 (N := N) (S := S)).blk U J z else 0 := by
  have h0 := (sourceKind1_isBlockNorm (N := N) (S := S)).nonneg U J z
  have hone : ∀ i, nrmB S (cutB X J i) z ≤ if z.1 ∈ X then (sourceKind1 (N := N) (S := S)).blk U J z else 0 := by
    intro i
    refine nrmB_le_of (by split_ifs <;> simp [h0]) fun x hx => ?_
    have hbc : bc S.toDomSeq x = z.1 := bc_of_mem_blk S.toDomSeq z.2 hx
    show ‖cutB X J i x‖ ≤ _
    unfold cutB
    rw [hbc]
    by_cases hz : z.1 ∈ X
    · rw [if_pos hz, if_pos hz]
      change ‖J i x‖ ≤ supSet J (blockOf z : Set Fine)
      exact (norm_le_pi_norm (fun i => J i x) i).trans (norm_le_supSet J (X := (blockOf z : Set Fine))
        (Finset.mem_coe.2 hx))
    · rw [if_neg hz, if_neg hz, norm_zero]
  unfold nrm4
  refine (Finset.sum_le_sum fun i _ => hone i).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  split_ifs <;> push_cast <;> ring

open Classical in
/-- **A first-factor field bound gives the block bound `(4c/a₀, 1, r)` from sources to fields.** -/
theorem HB_field4 (U : Config N (SequenceAverages.N0 S)) (T : Forms →ₗ[ℂ] Forms) (X : Set Fine)
    {β c r : ℝ} (hc : 0 ≤ c)
    (hrest : ∀ J, T J = T ((sourceKind1 (N := N) (S := S)).rest X J))
    (hcut : ∀ J, T J = T (cutB X J))
    (hvan : ∀ J (y : Bp S), y.1 ∉ X → ∀ i x, Blocks.dinf x y.1 ≤ S.L ^ S.toDomSeq.sc y.1 → T J i x = 0)
    (hbd : ∀ J (y : Bp S), y.1 ∈ X →
      retainedBlockNorm U β (.field 4) (T J) y ≤ c * aB S y * ∑ z : Bp S, Real.exp (-(r * S.dF y.1 z.1)) * nrm4 J z) :
    HasBlockBound (sourceKind1 (N := N) (S := S)) (fieldKind1 β) U T X (4 * c / SequenceAverages.a0 S) 1 r := by
  have ha0 := SequenceAverages.a0_pos S
  refine ⟨hrest, fun J y hy => ?_, fun J y hy => ?_⟩
  · exact le_antisymm (fieldNorm4_of_vanish β y _ (hvan J y hy)) ((fieldKind1_isBlockNorm β).nonneg U _ y)
  · change retainedBlockNorm U β (.field 4) (T J) y ≤ _
    rw [hcut J]
    refine (hbd (cutB X J) y hy).trans ?_
    have hsp : vectorBlockSpacing S y.1 ^ (1 : ℤ) = SequenceAverages.a0 S * aB S y := by
      rw [zpow_one]; rfl
    rw [hsp]
    have hS : ∑ z : Bp S, Real.exp (-(r * S.dF y.1 z.1)) * nrm4 (cutB X J) z ≤
        4 * ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ X),
          Real.exp (-(r * S.dF y.1 y'.1)) * (sourceKind1 (N := N) (S := S)).blk U J y' := by
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      have h := nrm4_cut_le U X J z
      have he := (Real.exp_pos (-(r * S.dF y.1 z.1))).le
      split_ifs at h ⊢
      · calc Real.exp (-(r * S.dF y.1 z.1)) * nrm4 (cutB X J) z
            ≤ Real.exp (-(r * S.dF y.1 z.1)) * (4 * (sourceKind1 (N := N) (S := S)).blk U J z) :=
              mul_le_mul_of_nonneg_left h he
          _ = _ := by ring
      · have := nrm4_nonneg (cutB X J) z
        rw [mul_zero]
        nlinarith
    have hay := aB_pos S y
    calc c * aB S y * ∑ z : Bp S, Real.exp (-(r * S.dF y.1 z.1)) * nrm4 (cutB X J) z
        ≤ c * aB S y * (4 * ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ X),
          Real.exp (-(r * S.dF y.1 y'.1)) * (sourceKind1 (N := N) (S := S)).blk U J y') :=
          mul_le_mul_of_nonneg_left hS (by positivity)
      _ = _ := by field_simp

end WalkFamilies
end CoreLean

end
