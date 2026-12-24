module

public import CoreLean.RetainedWalkUnitsHolderRemainder

@[expose] public section

/-! Hölder norm comparisons used in the mixed scalar factors. -/

namespace CoreLean.WalkLocal

open Lattices SmallFieldBlocks SequenceAverages Transports PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "J" => Form0 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)

/-- Increasing the Hölder exponent increases the dimensionless block
norm because every normalized path length is at most one. -/
theorem walkUnitHolder_mono_exponent (U : Cfg) (y : Bp S) (f : J)
    {β β' : ℝ} (hβ : β ≤ β') :
    walkUnitHolder U y β f ≤ walkUnitHolder U y β' f := by
  unfold walkUnitHolder
  apply add_le_add _ le_rfl
  refine (holderNorm_le_iff holderNorm_nonneg).mpr fun _ x x' γ hne hd hγ => ?_
  rw [term_le_iff hne S.Lpos]
  let a := aB S y
  let r := (Blocks.d1 x x' : ℝ) / a
  have hr : 0 < r := div_pos (by exact_mod_cast d1_pos hne) (aB_pos S y)
  have hr₁ : r ≤ 1 := (div_le_one (aB_pos S y)).mpr (by
    change (Blocks.d1 x x' : ℝ) ≤ (S.L : ℝ)^S.toDomSeq.sc y.1
    exact_mod_cast hd)
  have hPow := Real.rpow_le_rpow_of_exponent_ge hr hr₁ hβ
  exact (norm_sub_le_holderNorm (U := U) (β := β') (f := fun (_ : Unit) => f)
    S.Lpos () hne hd hγ).trans (mul_le_mul_of_nonneg_right hPow holderNorm_nonneg)

set_option maxHeartbeats 2100000 in
-- Apply the first-difference bound to the derivative of the cutoff times the response.
/-- The outer-cutoff error in the mixed Hölder estimate, with its
manuscript coefficient before comparison with the common constant. -/
theorem retained_walk_unit_mixed_holder_error {U : Cfg}
    {ΩD : Set (Tor (ellT S.L S.mT))} {j : ℕ} {c : Tor (ellT S.L S.mT)}
    (hDiff : RetainedWalkCubeFirstDifferences U ΩD j c)
    (hLeibniz : RetainedWalkCubeLeibniz U j c)
    (y : Bp S) (hy : y.1 ∈ tcube S j c 0) {β : ℝ} (hβ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (ζ φ : Fine → ℝ) (v : J) {Ch n E R B₀ B' A H : ℝ}
    (hCh : 1 ≤ Ch) (hn : 0 ≤ n) (hE : 0 ≤ E) (hR : 0 ≤ R)
    (hB₀ : 0 ≤ B₀) (hBB : B₀ ≤ B') (hA : 0 ≤ A) (hAH : A ≤ H)
    (hRoom : (a0 S * aB S y) ≤ sM S j)
    (hζ : ∀ z ∉ walkCubeEnlargedBlock y, ζ z = 0)
    (hv : ∀ z ∉ S.ef ⁻¹' ΩD, v z = 0)
    (hφ : ∀ z, |φ z| ≤ Ch / sM S j)
    (hφD : ∀ b i z, v z ≠ 0 → ‖walkCubeCutoffDifference b i φ z‖ ≤ Ch / (sM S j)^2)
    (hVal : ∀ z, Blocks.dinf z y.1 ≤ 2 * S.L ^ S.toDomSeq.sc y.1 →
      ‖v z‖ ≤ 3 * n * Ch * (S.L : ℝ)^2 * B₀ * (a0 S * aB S y) * E * (R * A))
    (hDer : ∀ (b : Bool) i z, Blocks.dinf z y.1 ≤ 2 * S.L ^ S.toDomSeq.sc y.1 →
      ‖signedDiff (T := S) b (aC S) U i v z‖ ≤ 8 * n * Ch * S.L * B' * E * (R * H)) :
    walkUnitHolder U y β (hmulL ζ (hmulL φ v)) ≤
      44 * n * Ch^2 * (S.L : ℝ)^2 * B' * E *
        (walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ + ‖ζ‖) * (R * H) := by
  let a := a0 S * aB S y
  let M := sM S j
  let m := Ch / M
  let C := Ch / M^2
  let F := 3 * n * Ch * (S.L : ℝ)^2 * B' * a * E * (R * H)
  let D := a * (8 * n * Ch * S.L * B' * E * (R * H))
  let P := n * Ch^2 * (S.L : ℝ)^2 * E * B' * (R * H)
  let t := 11 * P
  have hM : 0 < M := sM_pos (S := S) j
  have ha : 0 ≤ a := mul_nonneg (a0_pos S).le (aB_pos S y).le
  have hm : 0 ≤ m := div_nonneg (zero_le_one.trans hCh) hM.le
  have hC : 0 ≤ C := div_nonneg (zero_le_one.trans hCh) (sq_nonneg M)
  have hB := hB₀.trans hBB
  have hH := hA.trans hAH
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have hl : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hl' : (S.L : ℝ) ≤ (S.L : ℝ)^2 := by nlinarith only [hl, sq_nonneg ((S.L : ℝ) - 1)]
  have hma : m * a ≤ Ch := by
    change Ch / M * a ≤ Ch
    rw [div_mul_eq_mul_div, div_le_iff₀ hM]
    exact mul_le_mul_of_nonneg_left hRoom (zero_le_one.trans hCh)
  have hR₂ : (a / M)^2 ≤ 1 := by
    exact (pow_le_pow_left₀ (div_nonneg ha hM.le) ((div_le_one hM).mpr hRoom) 2).trans_eq (one_pow 2)
  have hF (z : Fine) (hz : Blocks.dinf z y.1 ≤ 2 * S.L ^ S.toDomSeq.sc y.1) : ‖v z‖ ≤ F := by
    have hBA := mul_le_mul hBB (mul_le_mul_of_nonneg_left hAH hR) (mul_nonneg hR hA) hB
    refine (hVal z hz).trans ?_
    calc
      _ = (3 * n * Ch * (S.L : ℝ)^2 * a * E) * (B₀ * (R * A)) := by ring
      _ ≤ (3 * n * Ch * (S.L : ℝ)^2 * a * E) * (B' * (R * H)) := mul_le_mul_of_nonneg_left hBA (by positivity)
      _ = _ := by dsimp only [F]; ring
  have hD (b : Bool) (i : Fin 4) (z : Fine)
      (hz : Blocks.dinf z y.1 ≤ 2 * S.L ^ S.toDomSeq.sc y.1) :
      a * ‖signedDiff (T := S) b (aC S) U i v z‖ ≤ D := mul_le_mul_of_nonneg_left (hDer b i z hz) ha
  have hMF : m * F ≤ 3 * P := by
    calc
      _ = (m * a) * (3 * n * Ch * (S.L : ℝ)^2 * B' * E * (R * H)) := by dsimp only [F]; ring
      _ ≤ Ch * (3 * n * Ch * (S.L : ℝ)^2 * B' * E * (R * H)) := mul_le_mul_of_nonneg_right hma (by positivity)
      _ = _ := by dsimp only [P]; ring
  have hMD : m * D ≤ 8 * P := by
    calc
      _ = (m * a) * (8 * n * Ch * S.L * B' * E * (R * H)) := by dsimp only [D]; ring
      _ ≤ Ch * (8 * n * Ch * S.L * B' * E * (R * H)) := mul_le_mul_of_nonneg_right hma (by positivity)
      _ = S.L * (8 * n * Ch^2 * B' * E * (R * H)) := by ring
      _ ≤ (S.L : ℝ)^2 * (8 * n * Ch^2 * B' * E * (R * H)) := mul_le_mul_of_nonneg_right hl' (by positivity)
      _ = _ := by dsimp only [P]; ring
  have hCF : a * C * F ≤ 3 * P := by
    calc
      _ = (a / M)^2 * (3 * P) := by dsimp only [C, F, P]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hR₂ (by positivity)).trans_eq (one_mul _)
  have hSmall₀ : m * F ≤ t := hMF.trans (by dsimp only [t]; linarith only [hP])
  have hSmall₁ : m * D + a * C * F ≤ t := (add_le_add hMD hCF).trans_eq (by dsimp only [t]; ring)
  have h := retained_walk_unit_holder_product_error hDiff hLeibniz y hy hβ hβ₁ ζ φ v
    hm hC ht hζ hv hφ hφD hF (fun _ => hD) hSmall₀ hSmall₁
  exact h.trans_eq (by dsimp only [t, P]; ring)

end

end CoreLean.WalkLocal
