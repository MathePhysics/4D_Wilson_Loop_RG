module

public import CoreLean.RetainedComplexCurrentTestBounds
public import CoreLean.RetainedComplexCurrentWeightedRows

@[expose] public section

/-! The physical scales and determining-block weights at the plaquettes
read by a transported test field. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex LatticePaths
  BlockFormDirichlet LayerBump PairConcrete WalkLocal SmallFieldBlocks BlockHolonomies SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] (S : SeqDom)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Form" => Form1 N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The layer spacing is at most one scale factor above that of any
site in the preceding layer. -/
theorem complexCurrent_prev_spacing (c : LBond S) (y : Fine)
    (hy : y ∈ S.toDomSeq.Ω (c.scale - 1)) :
    c.ac ≤ (S.L : ℝ) * vectorBlockSpacing S y := by
  have hs := (S.toDomSeq.mem_iff y (c.scale - 1)).mp hy
  have ht : c.scale ≤ S.toDomSeq.sc y + 1 := by omega
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have h := pow_le_pow_right₀ hL ht
  change (S.L : ℝ)^c.scale * a0 S ≤ (S.L : ℝ) * (a0 S * (S.L : ℝ)^S.toDomSeq.sc y)
  rw [pow_succ] at h
  exact (mul_le_mul_of_nonneg_right h (a0_pos S).le).trans_eq (by ring)

/-- The weight at the initial end of the tested layer bond is controlled
by the weight at each corner of a plaquette read by that bond. -/
theorem complexCurrent_bump_plaquette_weight
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) {δ : ℝ} (hδ : 0 ≤ δ)
    {w : Bp S → ℝ} (hw : RetainedAverageWeight S δ w)
    (c : LBond S) (κ i : Fin 4) (x : Fine)
    (hx : (i, x) ∈ bumpTests S c κ) {y : Fine}
    (hy : y ∈ ({x, x + unit _ κ, x + unit _ i, x + unit _ κ + unit _ i} : Finset Fine)) :
    w (layerInitialCenter c) ≤ Real.exp ((δ / 8) * (8 * S.L + 7)) * landauSiteWeight w y := by
  have hRM' : 4 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hRM
  have hRM₂ : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by linarith
  have hdxy : S.dF x y ≤ 2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · rw [S.dF_self]
      norm_num
    · exact (dF_nbr_le hRM₂ x κ).1.trans (by norm_num)
    · exact (dF_nbr_le hRM₂ x i).1.trans (by norm_num)
    · exact (S.dF_triangle x (x + unit _ κ) _).trans
        ((add_le_add (dF_nbr_le hRM₂ x κ).1 (dF_nbr_le hRM₂ (x + unit _ κ) i).1).trans_eq (by norm_num))
  obtain ⟨z, hz, hzc⟩ : ∃ z : Fine, S.dF x z ≤ 1 ∧ (z, i) ∈ layerAverageSupport S c := by
    rcases (mem_bumpTests c κ i x).mp hx with h | h
    · exact ⟨x, by rw [S.dF_self]; norm_num, complexCurrent_bump_mem_average S c h⟩
    · exact ⟨x + unit _ κ, (dF_nbr_le hRM₂ x κ).1, complexCurrent_bump_mem_average S c h⟩
  let yz : Bp S := ⟨bc S.toDomSeq z, bc_mem_detB S z⟩
  let yy : Bp S := ⟨bc S.toDomSeq y, bc_mem_detB S y⟩
  have hd₀ := retainedAverage_support_distance hRM' c hzc
  have hd₁ : S.dF yz.val z ≤ 2 := by
    change S.dF (bc S.toDomSeq z) z ≤ _
    rw [S.dF_comm]
    exact dF_bc_le S z
  have hd₂ : S.dF y yy.val ≤ 2 := dF_bc_le S y
  have hDist : dB S (layerInitialCenter c) yy ≤ 8 * (S.L : ℝ) + 7 := by
    change S.dF (layerInitialCenter c).val yy.val ≤ _
    change S.dF yz.val (layerInitialCenter c).val ≤ 8 * (S.L : ℝ) at hd₀
    rw [S.dF_comm] at hd₀ hz
    calc
      _ ≤ S.dF (layerInitialCenter c).val yz.val + S.dF yz.val yy.val := S.dF_triangle _ _ _
      _ ≤ (8 * (S.L : ℝ)) + (2 + (1 + (2 + 2))) := by
        refine add_le_add hd₀ ((S.dF_triangle _ z _).trans (add_le_add hd₁ ?_))
        refine (S.dF_triangle _ x _).trans (add_le_add hz ?_)
        exact (S.dF_triangle _ y _).trans (add_le_add hdxy hd₂)
      _ = _ := by ring
  exact (hw.2 (layerInitialCenter c) yy).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hDist (by positivity))) (hw.1 yy).le)

/-- The weighted physical norm controls every input read by a plaquette
that contributes to the transported test pairing. -/
theorem complexCurrent_bump_plaquette_input
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) {δ : ℝ} (hδ : 0 ≤ δ)
    {w : Bp S → ℝ} (hw : RetainedAverageWeight S δ w)
    (U : Cfg) (A : Form) (c : LBond S) (κ i : Fin 4) (x : Fine)
    (hx : (i, x) ∈ bumpTests S c κ) :
    ComplexPlaquetteInputBound U (a0 S) c.ac κ i x A
      (((S.L : ℝ)^2 * Real.exp ((δ / 8) * (8 * S.L + 7))) *
        landauFieldNorm U w A / w (layerInitialCenter c)) := by
  let C := Real.exp ((δ / 8) * (8 * (S.L : ℝ) + 7))
  let B := (S.L : ℝ)^2 * C
  let M := landauFieldNorm U w A
  let wc := w (layerInitialCenter c)
  let Y : Finset Fine := {x, x + unit _ κ, x + unit _ i, x + unit _ κ + unit _ i}
  have hwc : 0 < wc := hw.1 _
  have hC : 0 ≤ C := (Real.exp_pos _).le
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hp := bump_plaquette_in_previous hRM c κ i x ((mem_bumpTests c κ i x).mp hx)
  have hprev (y : Fine) (hy : y ∈ Y) : y ∈ S.toDomSeq.Ω (c.scale - 1) := by
    simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact hp.1
    · exact hp.2.1
    · exact hp.2.2.1
    · exact hp.2.2.2
  have hW (y : Fine) (hy : y ∈ Y) : wc ≤ C * landauSiteWeight w y :=
    complexCurrent_bump_plaquette_weight S hRM hδ hw c κ i x hx hy
  have hS (y : Fine) (hy : y ∈ Y) : c.ac ≤ (S.L : ℝ) * vectorBlockSpacing S y :=
    complexCurrent_prev_spacing S c y (hprev y hy)
  have hq (y : Fine) (hy : y ∈ Y) : wc * c.ac ≤ B * (landauSiteWeight w y * vectorBlockSpacing S y) := by
    have hyw : 0 ≤ landauSiteWeight w y := (hw.1 _).le
    have hys := (vectorBlockSpacing_pos S y).le
    calc
      _ ≤ (C * landauSiteWeight w y) * ((S.L : ℝ) * vectorBlockSpacing S y) :=
        mul_le_mul (hW y hy) (hS y hy) c.ac_pos.le (mul_nonneg hC hyw)
      _ = ((S.L : ℝ) * C) * (landauSiteWeight w y * vectorBlockSpacing S y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by nlinarith only [hL, mul_nonneg (sub_nonneg.mpr hL) (show 0 ≤ (S.L : ℝ) by positivity)]) hC)
        (mul_nonneg hyw hys)
  have hVal (j : Fin 4) (y : Fine) (hy : y ∈ Y) : c.ac * ‖A j y‖ ≤ B * M / wc := by
    apply (le_div_iff₀ hwc).mpr
    have h := (landauValue_sample_le w (-1) A j y).trans
      (show landauValueNorm w (-1) A ≤ M from le_max_left _ _)
    rw [neg_neg, Real.rpow_one] at h
    calc
      _ = (wc * c.ac) * ‖A j y‖ := by ring
      _ ≤ (B * (landauSiteWeight w y * vectorBlockSpacing S y)) * ‖A j y‖ :=
        mul_le_mul_of_nonneg_right (hq y hy) (norm_nonneg _)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h (by dsimp [B]; positivity)
  have hxY : x ∈ Y := Finset.mem_insert_self _ _
  have hd (j k : Fin 4) : c.ac^2 * ‖MovedPlaquette.Dcov U A (a0 S) j k x‖ ≤ B * M / wc := by
    apply (le_div_iff₀ hwc).mpr
    have h := (landauValue_sample_le w (-2)
      (fun p : Fin 4 × Fin 4 => Dfw (aC S) U p.1 (A p.2)) (j,k) x).trans
        (show landauValueNorm w (-2) (fun p : Fin 4 × Fin 4 => Dfw (aC S) U p.1 (A p.2)) ≤ M
          from le_max_right _ _)
    rw [neg_neg, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    have hSc : c.ac^2 ≤ ((S.L : ℝ) * vectorBlockSpacing S x)^2 :=
      pow_le_pow_left₀ c.ac_pos.le (hS x hxY) 2
    let z := ‖MovedPlaquette.Dcov U A (a0 S) j k x‖
    calc
      _ = (wc * c.ac^2) * z := by dsimp [z]; ring
      _ ≤ ((C * landauSiteWeight w x) * ((S.L : ℝ) * vectorBlockSpacing S x)^2) * z :=
        mul_le_mul_of_nonneg_right (mul_le_mul (hW x hxY) hSc (sq_nonneg _)
          (mul_nonneg hC (hw.1 _).le)) (norm_nonneg _)
      _ = B * (landauSiteWeight w x * vectorBlockSpacing S x ^ 2 * z) := by dsimp [B]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by dsimp [B]; positivity)
  exact ⟨hVal κ x hxY, hVal i (x + unit _ κ) (by simp [Y]),
    hVal κ (x + unit _ i) (by simp [Y]), hVal i x hxY, hd κ i, hd i κ⟩

end

end CoreLean.RetainedVariational
