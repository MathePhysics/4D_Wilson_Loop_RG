module

public import CoreLean.RetainedComplexCurrentRow
public import CoreLean.RetainedAverageWeightedBounds

@[expose] public section

/-! Support and scaling for a column of the perturbed test map. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex Blocks
  BlockFormDirichlet LayerBump SFBounds WalkLocal SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

noncomputable section

variable (S : SeqDom)
local notation "Fine" => Site (SequenceAverages.N0 S)

private theorem centerCell_mem_averagingBox (c : LBond S) {x : Fine}
    (hx : S.ef x ∈ S.Δy (c.scale, center S c)) :
    x ∈ Xc S c.scale (initialFine S c) c.val.2.2 := by
  apply (mem_Xc_iff S c.property.1 (initialFine_inLat S c) c.val.2.2 x).mpr
  rw [ef_initialFine]
  by_cases hc : c.val.2.1 ∈ S.Ω c.scale
  · left
    change S.ef x ∈ S.Δy (c.scale, c.val.2.1)
    simpa only [center, ite_eq_left hc] using hx
  · right
    change S.ef x ∈ S.Δy (c.scale, S.bend c.scale c.val.2.1 c.val.2.2)
    simpa only [center, ite_eq_right hc] using hx

private theorem self_mem_averagingBlock {j : ℕ} (hj : j ≤ S.k) {z : Fine}
    (hz : InLat S.L j z) : z ∈ Blk S.toDomSeq j z := by
  have hb := add_mem_Blk S hj hz (fun _ => (0 : ℤ)) (fun _ => ⟨by omega, by positivity⟩)
  have hzero : (fun _ : Fin 4 => ((0 : ℤ) : ZMod (SequenceAverages.N0 S))) = (0 : Fine) := by
    funext i
    simp
  rwa [hzero, add_zero] at hb

/-- Every fine bond of a bump lies in the source bond's own averaging box. -/
theorem complexCurrent_bump_mem_average (c : LBond S) {i : Fin 4} {x : Fine}
    (hx : coefficient S c i x ≠ 0) : (x, i) ∈ layerAverageSupport S c := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  by_cases hj : c.scale = 0
  · have h : i = c.val.2.2 ∧ x = initialFine S c := by
      by_contra ht
      change ¬(i = c.val.2.2 ∧ x = crd S 0 c.val.2.1) at ht
      exact hx (by simp [coefficient, hj, ht])
    have he : x + unit _ i = ynext S c.scale (initialFine S c) c.val.2.2 := by
      rw [h.1, h.2]
      simp [ynext, hj]
    change x ∈ Xc S c.scale (initialFine S c) c.val.2.2 ∧
      x + unit _ i ∈ Xc S c.scale (initialFine S c) c.val.2.2
    rw [he, h.2]
    exact ⟨Finset.mem_union.mpr (Or.inl (self_mem_averagingBlock S c.property.1 (initialFine_inLat S c))),
      Finset.mem_union.mpr (Or.inr
        (self_mem_averagingBlock S c.property.1 (inLat_ynext S (initialFine_inLat S c) _)))⟩
  have h := (coefficient_support_pos S c hj hx).2
  exact ⟨centerCell_mem_averagingBox S c h.1, centerCell_mem_averagingBox S c h.2⟩

/-- A shared fine bond compares the weighted factors of the two rows. -/
theorem complexCurrent_weight_overlap {δ σ : ℝ} (hδ : 0 ≤ δ) (hσ : |σ| ≤ 3)
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) {w : Bp S → ℝ} (hw : RetainedAverageWeight S δ w)
    {b c : LBond S} {e : Fine × Fin 4}
    (hb : e ∈ layerAverageSupport S b) (hc : e ∈ layerAverageSupport S c) :
    retainedAverageLayerWeight S w σ b ≤
      retainedAverageWeightLoss S δ ^ 2 * retainedAverageLayerWeight S w σ c := by
  have hRM' : 4 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hRM
  have h₀ := (retainedAverage_weight_comparison hδ hRM' hw hσ b e hb).2
  have h₁ := (retainedAverage_weight_comparison hδ hRM' hw hσ c e hc).1
  have hK : 0 ≤ retainedAverageWeightLoss S δ := by unfold retainedAverageWeightLoss; positivity
  exact h₀.trans ((mul_le_mul_of_nonneg_left h₁ hK).trans_eq (by ring))

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Form" => Form1 N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logUnit" => (fun W : Matˣ => LogM (W : Mat))
local notation "Q[" V "]" => Qseq S (fun _ => True) logUnit V

/-- A bound on the rows of a map gives a bound on its column at a
transported bump, in the weighted sum norm. -/
theorem complexCurrent_column_bound (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (U : Cfg) (hU : LatticeKappa.IsGField G U)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    {w : Bp S → ℝ} (hw : RetainedAverageWeight S δ w)
    (P : Form → LBond S → Mat) (q : LBond S → ℝ)
    (hRow : ∀ (b : LBond S) (B : Form),
      q b * ‖P B b‖ ≤ R * (((S.L : ℝ)^b.scale)^4)⁻¹ *
        ∑ e ∈ layerAverageSupport S b, ‖B e.2 e.1‖)
    (c : LBond S) (Z : Mat) :
    (∑ b, w (layerInitialCenter b) * b.ac *
      (q b * ‖P (singleBump S U c Z) b‖)) ≤
        (24 * 1280 * retainedAverageWeightLoss S δ ^ 2 * R) *
          (w (layerInitialCenter c) * c.ac * ‖Z‖) := by
  classical
  let T : Finset (Fine × Fin 4) := (bumpSupport S c).image Prod.swap
  let F := singleBump S U c Z
  let f (e : Fine × Fin 4) := ‖F e.2 e.1‖
  let W (b : LBond S) := w (layerInitialCenter b) * b.ac
  let K := retainedAverageWeightLoss S δ
  let v (b : LBond S) := W b * (((S.L : ℝ)^b.scale)^4)⁻¹
  let n := K^2 * (a0 S)^4 * (w (layerInitialCenter c) * (c.ac^3)⁻¹)
  have hT (e : Fine × Fin 4) : e ∈ T ↔ coefficient S c e.2 e.1 ≠ 0 := by
    unfold T
    constructor
    · rintro h
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp h
      exact (mem_bumpSupport S).mp he'
    · intro h
      exact Finset.mem_image.mpr ⟨e.swap, (mem_bumpSupport S).mpr h, by simp⟩
  have hTcard : T.card ≤ (S.L ^ c.scale)^4 :=
    Finset.card_image_le.trans (bumpSupport_card S c)
  have hv (b : LBond S) : v b = (a0 S)^4 * (w (layerInitialCenter b) * (b.ac^3)⁻¹) := by
    have hb : b.ac = (S.L : ℝ)^b.scale * a0 S := rfl
    dsimp [v, W]
    rw [hb]
    field_simp
    <;> ring
  have hn : 0 ≤ n := by
    have hwc := (hw.1 (layerInitialCenter c)).le
    have hac := c.ac_pos.le
    dsimp [n]
    positivity
  have hvs (e : Fine × Fin 4) (he : e ∈ T) (b : LBond S)
      (hb : e ∈ layerAverageSupport S b) : v b ≤ n := by
    have hh := complexCurrent_weight_overlap S hδ (σ := 3) (by norm_num) hRM hw hb
      (complexCurrent_bump_mem_average S c ((hT e).mp he))
    have hf (d : LBond S) : retainedAverageLayerWeight S w 3 d = w (layerInitialCenter d) * (d.ac^3)⁻¹ := by
      unfold retainedAverageLayerWeight
      rw [Real.rpow_neg (LBond.ac_pos d).le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    rw [hf, hf] at hh
    rw [hv]
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by unfold n K; ring)
  have hF (e : Fine × Fin 4) : f e ≤ 1280 * ‖Z‖ := by
    change ‖(coefficient S c e.2 e.1 : ℂ) • Ad (U.hol (transportPath S c e.1)) Z‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      SupportCont.opNorm_Ad_unitary (G.unitary _ (hU.hol_mem _))]
    exact mul_le_mul_of_nonneg_right ((coefficient_le S c e.2 e.1).trans (by norm_num)) (norm_nonneg _)
  have hsum (b : LBond S) :
      (∑ e ∈ layerAverageSupport S b, f e) =
        ∑ e ∈ T, if e ∈ layerAverageSupport S b then f e else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
    symm
    apply Finset.sum_subset Finset.inter_subset_right
    intro e heb hnT
    have h₀ : e ∉ T := fun h => hnT (Finset.mem_inter.mpr ⟨h, heb⟩)
    have hφ : coefficient S c e.2 e.1 = 0 := not_not.mp ((hT e).not.mp h₀)
    simp [f, F, singleBump, hφ]
  have hswap : (∑ b, v b * ∑ e ∈ layerAverageSupport S b, f e) =
      ∑ e ∈ T, ∑ b ∈ layerAveragesThrough S e.1 e.2, v b * f e := by
    simp only [hsum, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [layerAveragesThrough, Finset.sum_filter]
  have hFine (e : Fine × Fin 4) (he : e ∈ T) :
      (∑ b ∈ layerAveragesThrough S e.1 e.2, v b * f e) ≤ 24 * (n * (1280 * ‖Z‖)) := by
    calc
      _ ≤ ∑ _ ∈ layerAveragesThrough S e.1 e.2, n * (1280 * ‖Z‖) := by
        apply Finset.sum_le_sum
        intro b hb
        have hb' := (Finset.mem_filter.mp hb).2
        exact mul_le_mul (hvs e he b hb') (hF e) (norm_nonneg _) hn
      _ = ((layerAveragesThrough S e.1 e.2).card : ℝ) * (n * (1280 * ‖Z‖)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast layerAveragesThrough_card_le S (by omega : 2 * S.L ≤ _) e.1 e.2)
        (by positivity)
  have hWt (b : LBond S) : 0 ≤ W b := mul_nonneg (hw.1 _).le (LBond.ac_pos b).le
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  calc
    _ ≤ ∑ b, W b * (R * (((S.L : ℝ)^b.scale)^4)⁻¹ * ∑ e ∈ layerAverageSupport S b, f e) :=
      Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hRow b F) (hWt b)
    _ = R * (∑ b, v b * ∑ e ∈ layerAverageSupport S b, f e) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp [v]
      ring
    _ = R * (∑ e ∈ T, ∑ b ∈ layerAveragesThrough S e.1 e.2, v b * f e) := by rw [hswap]
    _ ≤ R * (∑ _ ∈ T, 24 * (n * (1280 * ‖Z‖))) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hFine) hR
    _ ≤ R * (((S.L : ℝ)^c.scale)^4 * (24 * (n * (1280 * ‖Z‖)))) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hTcard) (by positivity)) hR
    _ = _ := by
      have hc : c.ac = (S.L : ℝ)^c.scale * a0 S := rfl
      dsimp only [n, K]
      rw [hc]
      field_simp
      <;> ring

/-- One column of the actual average perturbation on a transported bump,
in the physical weighted sum norm. -/
theorem complexCurrent_perturbation_column (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (U V : Cfg) (hU : LatticeKappa.IsGField G U)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    {w : Bp S → ℝ} (hw : RetainedAverageWeight S δ w)
    (hRow : ∀ (b : LBond S) (B : Form),
      ‖Q[V] B b - Q[U] B b‖ ≤ R * (((S.L : ℝ)^b.scale)^4)⁻¹ *
        ∑ e ∈ layerAverageSupport S b, ‖B e.2 e.1‖)
    (c : LBond S) (Z : Mat) :
    (∑ b, w (layerInitialCenter b) * b.ac *
      ‖Q[V] (singleBump S U c Z) b - Q[U] (singleBump S U c Z) b‖) ≤
        (24 * 1280 * retainedAverageWeightLoss S δ ^ 2 * R) *
          (w (layerInitialCenter c) * c.ac * ‖Z‖) := by
  simpa only [one_mul] using complexCurrent_column_bound S hRM U hU hR hδ hw
    (fun B b => Q[V] B b - Q[U] B b) (fun _ => 1)
    (fun b B => by simpa only [one_mul] using hRow b B) c Z

end

end CoreLean.RetainedVariational
