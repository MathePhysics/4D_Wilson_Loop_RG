module

public import CoreLean.WilsonLoop.Core.BackgroundFieldNorm
public import CoreLean.WilsonLoop.Core.FluctuationFieldBound
public import CoreLean.WilsonLoop.Core.WeightedNormSums

/-!
# The values near a site from a weighted norm

The norm of the operators in the weight which decays from a site `x` bounds the values and the first differences of a
form at all sites within a multiple of the spacing `b(x)`, with the spacing of `x`. In Core, `lem:collar-response`
this is used for the exchange of the base for the reference field, and at the sites of the finest spacing.

## Main statements

* `CoreLean.WilsonLoop.dF_le_of_d1_le`, `CoreLean.WilsonLoop.bounds_near_of_responseNorm_le`.

## References

* Core, `lem:collar-response`, `lem:collar-kernels`; `lem:distance`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceIndex SequenceAverages WalkLocal SFBounds SequenceOperators

variable {N : ℕ} [NeZero N] {S : SeqDom}

omit [NeZero N] in
/-- **The weighted distance within three spacings** is at most `3L`. -/
theorem dF_le_of_d1_le (hRM : 10 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) {x z : Site (SequenceAverages.N0 S)}
    (hxz : Blocks.d1 x z ≤ 3 * S.L ^ S.toDomSeq.sc x) : S.dF x z ≤ 3 * S.L := by
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL₀ : (0 : ℝ) < S.L := one_pos.trans_le hL₁
  have hpow : (0 : ℝ) < (S.L : ℝ) ^ (S.toDomSeq.sc x - 1) := pow_pos hL₀ _
  have h₁ : (Blocks.d1 x z : ℝ) ≤ 3 * (S.L : ℝ) ^ S.toDomSeq.sc x := by exact_mod_cast hxz
  have h₂ : (Blocks.dinf x z : ℝ) < 4 * (S.L : ℝ) ^ S.toDomSeq.sc x := by
    have h₃ : (Blocks.dinf x z : ℝ) ≤ Blocks.d1 x z := by exact_mod_cast Blocks.dinf_le_d1 x z
    have h₄ : (0 : ℝ) < (S.L : ℝ) ^ S.toDomSeq.sc x := pow_pos hL₀ _
    linarith only [h₁, h₃, h₄]
  refine (S.dF_le_near (c := 4) (by linarith only [hRM, hL₀]) x z h₂).trans ?_
  rw [div_le_iff₀ hpow]
  refine h₁.trans ?_
  have h₃ : (S.L : ℝ) ^ S.toDomSeq.sc x ≤ S.L * (S.L : ℝ) ^ (S.toDomSeq.sc x - 1) := by
    rw [← pow_succ']; exact pow_le_pow_right₀ hL₁ (by omega)
  linarith only [h₃]

/-- **The values and the first differences near a site**: at the sites `z` with `|z - x|₁ ≤ 3b(x)` a form is at most
`L e^{11rL}M/b(x)`, and its first differences are at most `L² e^{11rL}M/b(x)²`, if its norm in the weight
`e^{-r d(·, x)}` is at most `M`. -/
theorem bounds_near_of_responseNorm_le (hRM : 10 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) {r β M : ℝ}
    (hr : 0 ≤ r) (V : Config N (SequenceAverages.N0 S)) (u : Form1 N (SequenceAverages.N0 S))
    {x z : Site (SequenceAverages.N0 S)} (hxz : Blocks.d1 x z ≤ 3 * S.L ^ S.toDomSeq.sc x)
    (h : retainedDivergenceOperatorResponseNorm V (WalkFamilies.pfWeight S r
      ⟨SmallFieldBlocks.bc S.toDomSeq x, SFBounds.bc_mem_detB S x⟩) β u ≤ M) :
    (∀ μ, vectorBlockSpacing S x * ‖u μ z‖ ≤ (S.L : ℝ) ^ 2 * Real.exp (r * (11 * S.L)) * M) ∧
    ∀ κ μ, vectorBlockSpacing S x ^ 2 * ‖Dfw (PairConcrete.aC S) V κ (u μ) z‖ ≤
      (S.L : ℝ) ^ 2 * Real.exp (r * (11 * S.L)) * M := by
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL₀ : (0 : ℝ) < S.L := one_pos.trans_le hL₁
  obtain ⟨y, hy⟩ : ∃ y : Bp S, y = ⟨SmallFieldBlocks.bc S.toDomSeq x, SFBounds.bc_mem_detB S x⟩ := ⟨_, rfl⟩
  rw [← hy] at h
  obtain ⟨w, hw⟩ : ∃ w : Bp S → ℝ, w = WalkFamilies.pfWeight S r y := ⟨_, rfl⟩
  have hw₀ : ∀ v, 0 < w v := fun v ↦ by rw [hw]; exact Real.exp_pos _
  rw [← hw] at h
  have hfield : landauFieldNorm V w u ≤ M := by
    have h₁ : 0 ≤ retainedDivergenceOperatorGradientNorm V w β u :=
      landauLocalHolderNorm_nonneg V (fun v ↦ (hw₀ v).le) β (-2)
        (fun i : Fin 4 × Fin 4 ↦ Dfw (PairConcrete.aC S) V i.1 (u i.2))
    unfold retainedDivergenceOperatorResponseNorm at h
    linarith only [h, h₁]
  have hM : 0 ≤ M := (landauFieldNorm_nonneg V w (fun v ↦ (hw₀ v).le) u).trans hfield
  -- the distance
  have hd : S.dF x z ≤ 3 * S.L := dF_le_of_d1_le hRM hxz
  have hsc : S.toDomSeq.sc x ≤ S.toDomSeq.sc z + 1 :=
    WalkFamilies.sc_le_succ_of_dF (S := S) (x := z) (x' := x) (by rw [S.dF_comm]; linarith only [hd, hRM, hL₀])
  have hspac : vectorBlockSpacing S x ≤ S.L * vectorBlockSpacing S z := by
    have ha₀ := SequenceAverages.a0_pos S
    unfold vectorBlockSpacing
    calc SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc x
        ≤ SequenceAverages.a0 S * (S.L : ℝ) ^ (S.toDomSeq.sc z + 1) := by gcongr
      _ = _ := by rw [pow_succ]; ring
  -- the weight
  have hweight : 1 ≤ Real.exp (r * (11 * S.L)) * landauSiteWeight w z := by
    have hRM₁ : (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by linarith only [hRM, hL₀]
    have h₁ := dF_bc_le hRM₁ x
    have h₂ := dF_bc_le hRM₁ z
    have h₃ := S.dF_triangle (SmallFieldBlocks.bc S.toDomSeq z) z (SmallFieldBlocks.bc S.toDomSeq x)
    have h₄ := S.dF_triangle z x (SmallFieldBlocks.bc S.toDomSeq x)
    rw [S.dF_comm] at h₂
    rw [S.dF_comm z x] at h₄
    have h₅ : landauSiteWeight w z = Real.exp (-(r * S.dF (SmallFieldBlocks.bc S.toDomSeq z)
        (SmallFieldBlocks.bc S.toDomSeq x))) := by rw [hw, hy]; rfl
    rw [h₅, ← Real.exp_add]
    refine Real.one_le_exp ?_
    have h₆ : S.dF (SmallFieldBlocks.bc S.toDomSeq z) (SmallFieldBlocks.bc S.toDomSeq x) ≤ 11 * S.L := by
      linarith only [h₁, h₂, h₃, h₄, hd]
    have h₇ := mul_le_mul_of_nonneg_left h₆ hr
    linarith only [h₇]
  have hbx := vectorBlockSpacing_pos S x
  have hbz := vectorBlockSpacing_pos S z
  have hE := Real.exp_pos (r * (11 * S.L))
  have hwz : 0 < landauSiteWeight w z := hw₀ _
  have key : ∀ q : ℝ, 0 ≤ q → landauSiteWeight w z * q ≤ M → q ≤ Real.exp (r * (11 * S.L)) * M := fun q hq h₁ ↦ by
    calc q = 1 * q := (one_mul q).symm
      _ ≤ Real.exp (r * (11 * S.L)) * landauSiteWeight w z * q := mul_le_mul_of_nonneg_right hweight hq
      _ = Real.exp (r * (11 * S.L)) * (landauSiteWeight w z * q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ hE.le
  refine ⟨fun μ ↦ ?_, fun κ μ ↦ ?_⟩
  · have h₁ := (landauSiteWeight_mul_vectorBlockSpacing_mul_norm_le_landauFieldNorm V w u μ z).trans hfield
    have h₂ := key (vectorBlockSpacing S z * ‖u μ z‖) (by positivity) (by linarith only [h₁])
    calc vectorBlockSpacing S x * ‖u μ z‖ ≤ (S.L * vectorBlockSpacing S z) * ‖u μ z‖ := by gcongr
      _ = S.L * (vectorBlockSpacing S z * ‖u μ z‖) := by ring
      _ ≤ (S.L : ℝ) ^ 2 * (Real.exp (r * (11 * S.L)) * M) :=
        mul_le_mul (le_self_pow₀ hL₁ two_ne_zero) h₂ (by positivity) (by positivity)
      _ = _ := by ring
  · have h₁ := (landauSiteWeight_mul_vectorBlockSpacing_sq_mul_norm_Dfw_le_landauFieldNorm V w u κ μ z).trans hfield
    have h₂ := key (vectorBlockSpacing S z ^ 2 * ‖Dfw (PairConcrete.aC S) V κ (u μ) z‖) (by positivity)
      (by linarith only [h₁])
    calc vectorBlockSpacing S x ^ 2 * ‖Dfw (PairConcrete.aC S) V κ (u μ) z‖
        ≤ (S.L * vectorBlockSpacing S z) ^ 2 * ‖Dfw (PairConcrete.aC S) V κ (u μ) z‖ := by gcongr
      _ = (S.L : ℝ) ^ 2 * (vectorBlockSpacing S z ^ 2 * ‖Dfw (PairConcrete.aC S) V κ (u μ) z‖) := by ring
      _ ≤ (S.L : ℝ) ^ 2 * (Real.exp (r * (11 * S.L)) * M) := by gcongr
      _ = _ := by ring

end CoreLean.WilsonLoop
