module

public import CoreLean.RetainedComplexCurrentWeightedRows

@[expose] public section

/-! Absolute and weighted variation bounds for the moved averaging rows. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex BlockFormDirichlet LayerBump
  PairConcrete WalkLocal SFBounds BlockHolonomies
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (S : SeqDom)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logUnit" => (fun W : Matˣ => LogM (W : Mat))

private theorem complexCurrent_row_spacing_le (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (c : LBond S) {e : Fine × Fin 4} (he : e ∈ layerAverageSupport S c) :
    c.ac ≤ (S.L : ℝ) * vectorBlockSpacing S e.1 := by
  have hRM' : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * S.L ≤ S.R * S.L ^ S.mM by omega)
  have hk := (retainedAverage_support_scales hRM' c he).2
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hs := pow_le_pow_right₀ hL hk
  rw [pow_succ] at hs
  change (S.L : ℝ)^c.scale * a0 S ≤ (S.L : ℝ) * (a0 S * (S.L : ℝ)^S.toDomSeq.sc e.1)
  exact (mul_le_mul_of_nonneg_right hs (a0_pos S).le).trans_eq (by ring)

/-- Small moved configurations have bounded averaging kernels, and their
kernel difference carries the inverse weight of the averaging row. -/
theorem complexCurrent_weighted_average_control_of_row_plaquettes
    (hGc : IsClosed G.mats) (L : ℕ) (hL : 3 ≤ L) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
    ∀ (S : SeqDom), S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (U : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U →
    ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ r →
      ComplexCurrentRowPlaquettes S U ε →
      ∀ (A A' : Form1 N (SequenceAverages.N0 S)),
        landauFieldNorm U (fun _ => 1) A ≤ r → landauFieldNorm U (fun _ => 1) A' ≤ r →
        let QX (X : Form1 N (SequenceAverages.N0 S)) :=
          Qseq S (fun _ => True) logUnit (AverageHolo.moveC U (aC S • X))
        let mass (c : LBond S) (F : Form1 N (SequenceAverages.N0 S)) :=
          (((S.L : ℝ)^c.scale)^4)⁻¹ * ∑ e ∈ layerAverageSupport S c, ‖F e.2 e.1‖
        (∀ c F, ‖QX A F c‖ ≤ 3 * mass c F) ∧
        ∀ (w : Bp S → ℝ), RetainedAverageWeight S δ w → ∀ c F,
          w (layerInitialCenter c) * ‖QX A' F c - QX A F c‖ ≤
            C * landauFieldNorm U w (A' - A) * mass c F := by
  obtain ⟨r₀, _, hr₀, _, hRow⟩ := complexCurrent_moved_average_bounds_of_row_plaquettes hGc L hL
  obtain ⟨r₁, C₁, hr₁, hC₁, hDiff⟩ := complexCurrent_moved_average_difference_of_row_plaquettes hGc L hL
  let K := (L : ℝ)^3 * Real.exp (δ * L)
  let r := min r₀ (r₁ / ((L : ℝ) + 1))
  let C := C₁ * K
  have hLreal : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hr : 0 < r := lt_min hr₀ (div_pos hr₁ (by positivity))
  have hrr : r * ((L : ℝ) + 1) ≤ r₁ :=
    (le_div_iff₀ (show 0 < (L : ℝ) + 1 by positivity)).mp (min_le_right _ _)
  have hrL : (L : ℝ) * r ≤ r₁ := by linarith only [hrr, hr.le]
  have hr₁' : r ≤ r₁ := by linarith only [hrr, mul_nonneg hLreal.le hr.le]
  refine ⟨r, C, hr, mul_nonneg hC₁ hK, ?_⟩
  intro S hSL hRM U hU ε hε hεr hP A A' hA hA' QX mass
  have hA₀ i x := complexCurrent_value_le_of_fieldNorm S U A hA i x
  have hA₀' i x := complexCurrent_value_le_of_fieldNorm S U A' hA' i x
  have hR := hRow S hSL hRM U hU hε (hεr.trans (min_le_left _ _)) hr.le (min_le_left _ _) hP A hA₀
  refine ⟨fun c F => (hR c F).1, ?_⟩
  intro w hw c F
  let wc := w (layerInitialCenter c)
  let M := landauFieldNorm U w (A' - A)
  let d := min (2 * r₁) (K * M / wc)
  have hwc : 0 < wc := hw.1 _
  have hM : 0 ≤ M := landauFieldNorm_nonneg U w (fun b => (hw.1 b).le) _
  have hd : 0 ≤ d := le_min (by positivity) (div_nonneg (mul_nonneg hK hM) hwc.le)
  have hle (e : Site (SequenceAverages.N0 S) × Fin 4) (he : e ∈ layerAverageSupport S c) :
      c.ac * ‖A e.2 e.1‖ ≤ r₁ ∧ c.ac * ‖A' e.2 e.1‖ ≤ r₁ := by
    have hS := complexCurrent_row_spacing_le S hRM c he
    rw [hSL] at hS
    constructor
    · calc
        _ ≤ (L : ℝ) * vectorBlockSpacing S e.1 * ‖A e.2 e.1‖ :=
          mul_le_mul_of_nonneg_right hS (norm_nonneg _)
        _ ≤ _ := by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left (hA₀ _ _) hLreal.le).trans hrL
    · calc
        _ ≤ (L : ℝ) * vectorBlockSpacing S e.1 * ‖A' e.2 e.1‖ :=
          mul_le_mul_of_nonneg_right hS (norm_nonneg _)
        _ ≤ _ := by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left (hA₀' _ _) hLreal.le).trans hrL
  have hD (e : Site (SequenceAverages.N0 S) × Fin 4) (he : e ∈ layerAverageSupport S c) :
      c.ac * ‖(A' - A) e.2 e.1‖ ≤ d := by
    have hTwo : c.ac * ‖(A' - A) e.2 e.1‖ ≤ 2 * r₁ := by
      change c.ac * ‖A' e.2 e.1 - A e.2 e.1‖ ≤ _
      calc
        _ ≤ c.ac * (‖A' e.2 e.1‖ + ‖A e.2 e.1‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) c.ac_pos.le
        _ ≤ r₁ + r₁ := by rw [mul_add]; exact add_le_add (hle e he).2 (hle e he).1
        _ = _ := by ring
    refine le_min hTwo ((le_div_iff₀ hwc).mpr ?_)
    have h := complexCurrent_weighted_row_link S hRM hδ hw U c (A' - A) he
    rw [retainedAverageWeightLoss, hSL] at h
    exact (mul_comm _ wc).trans_le h
  have h := hDiff S hSL hRM U hU hε (hεr.trans hr₁') hP c A A' F hd (min_le_left _ _)
    (fun e he => (hle e he).1) hD
  have h' : ‖QX A' F c - QX A F c‖ ≤ C₁ * d * mass c F := by
    simpa only [mass, mul_assoc] using h
  have hm : 0 ≤ mass c F := by dsimp [mass]; positivity
  calc
    _ ≤ wc * (C₁ * d * mass c F) := mul_le_mul_of_nonneg_left h' hwc.le
    _ = C₁ * (d * wc) * mass c F := by ring
    _ ≤ C₁ * (K * M) * mass c F :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((le_div_iff₀ hwc).mp (min_le_right _ _)) hC₁) hm
    _ = _ := by dsimp [C]; ring

theorem complexCurrent_weighted_average_control
    (hGc : IsClosed G.mats) (L : ℕ) (hL : 3 ≤ L) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
    ∀ (S : SeqDom), S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (U : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U →
    ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ r →
      (∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j) (ε * (a0 S / sp S.L S.k j)^2)) →
      ∀ (A A' : Form1 N (SequenceAverages.N0 S)),
        landauFieldNorm U (fun _ => 1) A ≤ r → landauFieldNorm U (fun _ => 1) A' ≤ r →
        let QX (X : Form1 N (SequenceAverages.N0 S)) :=
          Qseq S (fun _ => True) logUnit (AverageHolo.moveC U (aC S • X))
        let mass (c : LBond S) (F : Form1 N (SequenceAverages.N0 S)) :=
          (((S.L : ℝ)^c.scale)^4)⁻¹ * ∑ e ∈ layerAverageSupport S c, ‖F e.2 e.1‖
        (∀ c F, ‖QX A F c‖ ≤ 3 * mass c F) ∧
        ∀ (w : Bp S → ℝ), RetainedAverageWeight S δ w → ∀ c F,
          w (layerInitialCenter c) * ‖QX A' F c - QX A F c‖ ≤
            C * landauFieldNorm U w (A' - A) * mass c F := by
  obtain ⟨r,C,hr,hC,h⟩ := complexCurrent_weighted_average_control_of_row_plaquettes hGc L hL hδ
  refine ⟨r,C,hr,hC,?_⟩
  intro S hSL hRM U hU ε hε hεr hP
  exact h S hSL hRM U hU hε hεr (complexCurrent_row_plaquettes_of_global S U hRM hP)
end

end CoreLean.RetainedVariational
