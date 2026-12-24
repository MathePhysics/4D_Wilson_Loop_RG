module

public import CoreLean.RetainedComplexCurrentProjectionAnalytic
public import CoreLean.CauchyBanach

@[expose] public section

/-! Lipschitz comparison of an actual moved averaging row in its local
physical link norm. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex LatticePaths BlockHolonomies
  BlockFormDirichlet LayerBump WalkLocal SFBounds SFAnalytic PairConcrete Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (S : SeqDom)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Form" => Form1 N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logUnit" => (fun W : Matˣ => LogM (W : Mat))

private def currentRowRestriction (c : LBond S) : Module.End ℂ Form := by
  classical
  exact LinearMap.pi fun i => LinearMap.pi fun x =>
    if (x, i) ∈ layerAverageSupport S c then LinearMap.proj x ∘ₗ LinearMap.proj i else 0

private theorem currentRowRestriction_apply (c : LBond S) (A : Form) (i : Fin 4) (x : Fine) :
    currentRowRestriction S c A i x =
      if (x, i) ∈ layerAverageSupport S c then A i x else 0 := by
  classical
  by_cases h : (x, i) ∈ layerAverageSupport S c <;> simp [currentRowRestriction, h]

private theorem movedAverage_congr_on_row
    (hn : ∀ l, l < S.k → 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Cfg) (c : LBond S) (A A' F : Form)
    (h : ∀ e ∈ layerAverageSupport S c, A e.2 e.1 = A' e.2 e.1) :
    Qseq S (fun _ => True) logUnit (AverageHolo.moveC U (aC S • A)) F c =
      Qseq S (fun _ => True) logUnit (AverageHolo.moveC U (aC S • A')) F c := by
  rw [qseq_rowIndex, qseq_rowIndex]
  apply Qat_congr_config_active S hn F (rowIndex_mem S c)
  intro e he
  simp only [AverageHolo.moveC, Pi.smul_apply, h e he]

private theorem currentRowRestriction_value_bound
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (c : LBond S) (A D : Form) {r d : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hA : ∀ e ∈ layerAverageSupport S c, c.ac * ‖A e.2 e.1‖ ≤ r)
    (hD : ∀ e ∈ layerAverageSupport S c, c.ac * ‖D e.2 e.1‖ ≤ d)
    (t : ℂ) (i : Fin 4) (x : Fine) :
    vectorBlockSpacing S x * ‖currentRowRestriction S c (A + t • D) i x‖ ≤ r + ‖t‖ * d := by
  by_cases he : (x, i) ∈ layerAverageSupport S c
  · have hx := (retainedAverage_support_scales hRM c he).1
    have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    have hSize : vectorBlockSpacing S x ≤ c.ac := by
      have h := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL₁ hx) (a0_pos S).le
      change a0 S * (S.L : ℝ)^S.toDomSeq.sc x ≤ _
      exact h.trans_eq (by change a0 S * (S.L : ℝ)^c.scale = (S.L : ℝ)^c.scale * a0 S; ring)
    rw [currentRowRestriction_apply S c, if_pos he]
    refine (mul_le_mul_of_nonneg_right hSize (norm_nonneg _)).trans ?_
    change c.ac * ‖A i x + t • D i x‖ ≤ r + ‖t‖ * d
    have hA₀ : c.ac * ‖A i x‖ ≤ r := hA (x, i) he
    have hD₀ : c.ac * ‖D i x‖ ≤ d := hD (x, i) he
    calc
      _ ≤ c.ac * (‖A i x‖ + ‖t • D i x‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) c.ac_pos.le
      _ = c.ac * ‖A i x‖ + ‖t‖ * (c.ac * ‖D i x‖) := by rw [norm_smul]; ring
      _ ≤ _ := add_le_add hA₀ (mul_le_mul_of_nonneg_left hD₀ (norm_nonneg t))
  · rw [currentRowRestriction_apply S c, if_neg he, norm_zero, mul_zero]
    positivity

/-- A change of the perturbation on the row's own links produces a change
of the physical average bounded by the same row kernel. -/
theorem complexCurrent_moved_average_difference_of_row_plaquettes (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
    ∀ (S : SeqDom), S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (U : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U →
    ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ r →
      ComplexCurrentRowPlaquettes S U εp →
      ∀ (c : LBond S) (A A' F : Form1 N (SequenceAverages.N0 S)) {d : ℝ}, 0 ≤ d → d ≤ 2 * r →
        (∀ e ∈ layerAverageSupport S c, c.ac * ‖A e.2 e.1‖ ≤ r) →
        (∀ e ∈ layerAverageSupport S c, c.ac * ‖(A' - A) e.2 e.1‖ ≤ d) →
        let QX (X : Form1 N (SequenceAverages.N0 S)) :=
          Qseq S (fun _ => True) logUnit (AverageHolo.moveC U (aC S • X))
        ‖QX A' F c - QX A F c‖ ≤ C * d * (((S.L : ℝ)^c.scale)^4)⁻¹ *
          ∑ e ∈ layerAverageSupport S c, ‖F e.2 e.1‖ := by
  classical
  obtain ⟨rr, _, hrr, _, hRows⟩ := complexCurrent_moved_average_bounds_of_row_plaquettes hGc L hL
  obtain ⟨ra, hra, hAnalytic⟩ := complexCurrent_moved_average_analytic_of_row_plaquettes hGc L hL
  let q := min rr ra
  let r := q / 8
  let C := 12 / q
  have hq : 0 < q := lt_min hrr hra
  have hr : 0 < r := div_pos hq (by norm_num)
  have hrq : r ≤ q := by dsimp [r]; linarith only [hq.le]
  refine ⟨r, C, hr, by positivity, ?_⟩
  intro S hSL hRM U hU εp hε hεr hP c A A' F d hd hdr hA hD QX
  have hn (l : ℕ) (hl : l < S.k) : 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l :=
    RetainedInteriorAveragesStep.level_size S hl
  rcases hd.eq_or_lt with rfl | hd
  · have heq (e : Site (SequenceAverages.N0 S) × Fin 4) (he : e ∈ layerAverageSupport S c) :
        A' e.2 e.1 = A e.2 e.1 := by
      have h := (mul_le_mul_iff_of_pos_left c.ac_pos).mp ((hD e he).trans_eq (mul_zero _).symm)
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
    have hz : QX A' F c = QX A F c := movedAverage_congr_on_row S hn U c A' A F heq
    rw [hz, sub_self, norm_zero, mul_zero, zero_mul, zero_mul]
  let P (t : ℂ) := currentRowRestriction S c (A + t • (A' - A))
  let f (t : ℂ) := QX (P t) F c
  let R := q / (2 * d)
  let m := (((S.L : ℝ)^c.scale)^4)⁻¹ * ∑ e ∈ layerAverageSupport S c, ‖F e.2 e.1‖
  have hR : 0 < R := div_pos hq (by positivity)
  have hR₂ : 2 ≤ R := by
    apply (le_div_iff₀ (show 0 < 2 * d by positivity)).mpr
    dsimp [r] at hdr
    linarith only [hdr]
  have hRm : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * S.L ≤ S.R * S.L ^ S.mM by omega)
  have hLocal (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) (i : Fin 4) (x : Site (SequenceAverages.N0 S)) :
      vectorBlockSpacing S x * ‖P t i x‖ ≤ q := by
    rw [mem_ball_zero_iff] at ht
    refine (currentRowRestriction_value_bound S hRm c A (A' - A) hr.le hd.le hA hD t i x).trans ?_
    have htd := mul_le_mul_of_nonneg_right ht.le hd.le
    have he : R * d = q / 2 := by unfold R; field_simp; <;> ring
    rw [he] at htd
    dsimp [r]
    linarith only [hq.le, htd]
  have hPa (t : ℂ) : AnalyticAt ℂ P t :=
    ((eclm (currentRowRestriction S c)).analyticAt _).comp
      (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
  have hfd : DifferentiableOn ℂ f (ball (0 : ℂ) R) := by
    intro t ht
    have h := hAnalytic S hSL hRM U hU hε (hεr.trans (hrq.trans (min_le_right _ _))) hP (P t)
      (fun i x => (hLocal t ht i x).trans (min_le_right _ _)) F
    have h₁ := h.comp (hPa t)
    have h₂ := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond S => Mat) c).analyticAt _).comp h₁
    exact h₂.differentiableAt.differentiableWithinAt
  have hfb (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) : ‖f t‖ ≤ 3 * m := by
    have h := hRows S hSL hRM U hU hε (hεr.trans (hrq.trans (min_le_left _ _))) hq.le
      (min_le_left _ _) hP (P t) (hLocal t ht) c F
    exact h.1
  have he₀ : f 0 = QX A F c := by
    apply movedAverage_congr_on_row S hn U c _ A F
    intro e he
    simp [P, currentRowRestriction_apply, he]
  have he₁ : f 1 = QX A' F c := by
    apply movedAverage_congr_on_row S hn U c _ A' F
    intro e he
    simp [P, currentRowRestriction_apply, he]
  have h := CauchyBanach.norm_sub_le_of_ball hR hfd hfb (A := (0 : ℂ)) (A' := (1 : ℂ))
    (by rw [norm_zero]; positivity) (by rw [norm_one]; linarith only [hR₂])
  rw [he₀, he₁, sub_zero, norm_one, mul_one] at h
  exact h.trans_eq (by
    dsimp only [R, C, m]
    field_simp [hq.ne', hd.ne']
    <;> ring)

theorem complexCurrent_moved_average_difference (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
    ∀ (S : SeqDom), S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (U : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U →
    ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ r →
      (∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j) (εp * (a0 S / sp S.L S.k j)^2)) →
      ∀ (c : LBond S) (A A' F : Form1 N (SequenceAverages.N0 S)) {d : ℝ}, 0 ≤ d → d ≤ 2 * r →
        (∀ e ∈ layerAverageSupport S c, c.ac * ‖A e.2 e.1‖ ≤ r) →
        (∀ e ∈ layerAverageSupport S c, c.ac * ‖(A' - A) e.2 e.1‖ ≤ d) →
        let QX (X : Form1 N (SequenceAverages.N0 S)) :=
          Qseq S (fun _ => True) logUnit (AverageHolo.moveC U (aC S • X))
        ‖QX A' F c - QX A F c‖ ≤ C * d * (((S.L : ℝ)^c.scale)^4)⁻¹ *
          ∑ e ∈ layerAverageSupport S c, ‖F e.2 e.1‖ := by
  obtain ⟨r,C,hr,hC,h⟩ := complexCurrent_moved_average_difference_of_row_plaquettes hGc L hL
  refine ⟨r,C,hr,hC,?_⟩
  intro S hSL hRM U hU εp hε hεr hP
  exact h S hSL hRM U hU hε hεr (complexCurrent_row_plaquettes_of_global S U hRM hP)
end

end CoreLean.RetainedVariational
