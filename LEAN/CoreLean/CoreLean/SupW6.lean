module

public import CoreLean.SupW5
public import CoreLean.WalkAS6

@[expose] public section

/-! # The bound of `𝒟T` in the supremum norm, for the three operators `𝒟`

BALABAN_CORE.tex, l. 9917. For a function `T` whose field norms have the walk profile `b𝔞_{y'}P(y')` at every point of
`𝐁`, the supremum of `T`, `a₀⁻¹D_μT`, `a₀⁻¹D^*_μT` on the block of `y` is at most `B_s𝔞_y^{p_𝒟}P(y)` with `p_𝒟 = 2, 1, 1`,
given `6Le^{5δ}b ≤ B_s` (`sup_diffSel_le`, from `sup_id_le`, `sup_fw_le`, `sup_bw_le`). -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The supremum of `𝒟T` on the block of `y`** by the walk profile of the field norms of `T`. -/
lemma sup_diffSel_le (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 5 * Real.log S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} (ω : RWalk hD RW)
    (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (𝒟 : Option (Bool × Fin 4)) (T : Fine → Mat) (y : Bp S)
    {b δ Bs : ℝ} (hb : 0 ≤ b) (hδ : 0 ≤ δ) (hBs : 6 * S.L * Real.exp (5 * δ) * b ≤ Bs)
    (F : Finset (Bp S)) (s : Bp S → ℝ) (hs : ∀ z, 0 ≤ s z)
    (hT : ∀ y' : Bp S, retainedBlockNorm U β (.field 1) (fun _ => T) y' ≤
      b * vectorBlockSpacing S y'.1 * ∑ z ∈ F, Real.exp (-(δ * ω.dist y'.1 z.1)) * s z)
    (hAd : ∀ μ, ∀ x ∈ blockOf y, Dfw 1 U μ T (x - unit _ μ) ≠ 0 → ∀ Z : Mat,
      ‖Ad (U.val ⟨x, μ, false⟩) Z‖ ≤ 2 * ‖Z‖) :
    (sourceKind (N := N) (S := S)).blk U
        ((if 𝒟 = none then (1 : ℂ) else (((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹) • diffSel U 𝒟 T) y ≤
      Bs * vectorBlockSpacing S y.1 ^ (supExp 𝒟) * ∑ z ∈ F, Real.exp (-(δ * ω.dist y.1 z.1)) * s z := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hK1 : 1 ≤ 6 * S.L * Real.exp (5 * δ) := by
    have := Real.one_le_exp (by positivity : (0 : ℝ) ≤ 5 * δ)
    nlinarith
  have hbBs : b ≤ Bs := le_trans (le_mul_of_one_le_left hb hK1) hBs
  set P := ∑ z ∈ F, Real.exp (-(δ * ω.dist y.1 z.1)) * s z with hP
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (hs z)
  have hsp := vectorBlockSpacing_pos S y.1
  rcases 𝒟 with _ | ⟨_ | _, μ⟩
  · have h1 := sup_id_le U β T y (hT y)
    have e0 : ((if (none : Option (Bool × Fin 4)) = none then (1 : ℂ) else (((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹) •
        diffSel U none T) = T := by simp [diffSel]
    rw [e0]
    refine h1.trans ?_
    have e1 : supExp (none : Option (Bool × Fin 4)) = ((2 : ℕ) : ℤ) := rfl
    rw [e1, zpow_natCast]
    calc vectorBlockSpacing S y.1 * (b * vectorBlockSpacing S y.1 * P)
        = b * vectorBlockSpacing S y.1 ^ 2 * P := by ring
      _ ≤ Bs * vectorBlockSpacing S y.1 ^ 2 * P :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbBs (by positivity)) hP0
  · have hne : (some (false, μ) : Option (Bool × Fin 4)) ≠ none := Option.some_ne_none _
    rw [if_neg hne]
    have h1 := sup_fw_le U β T y μ (hT y)
    refine h1.trans ?_
    have e1 : supExp (some (false, μ)) = 1 := rfl
    rw [e1, zpow_one]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbBs hsp.le) hP0
  · have hne : (some (true, μ) : Option (Bool × Fin 4)) ≠ none := Option.some_ne_none _
    rw [if_neg hne]
    have h1 := sup_bw_le hRM hlog ω U β T y μ hb hδ F s hs hT (hAd μ)
    refine h1.trans ?_
    have e1 : supExp (some (true, μ)) = 1 := rfl
    rw [e1, zpow_one]
    have e2 : 6 * S.L * Real.exp (5 * δ) * b * vectorBlockSpacing S y.1 * P =
        (6 * S.L * Real.exp (5 * δ) * b) * vectorBlockSpacing S y.1 * P := by ring
    rw [e2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBs hsp.le) hP0

end CoreLean.WalkFamilies
