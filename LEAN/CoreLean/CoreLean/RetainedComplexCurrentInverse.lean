module

public import CoreLean.RetainedComplexCurrentTransport
public import CoreLean.RetainedLandauDivergenceInverse

@[expose] public section

/-! Weighted inversion of the actual averaged test field near a gauge field. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex
  BlockFormDirichlet LayerBump SFBounds WalkLocal SmallFieldBlocks BlockHolonomies PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (S : SeqDom)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Form" => Form1 N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Layer" => LBond S → Mat
local notation "logUnit" => (fun W : Matˣ => LogM (W : Mat))
local notation "Q[" V "]" => Qseq S (fun _ => True) logUnit V

/-- The physical sum norm with a determining-block weight at the initial
end of every layer bond. -/
def complexCurrentWeightedDataNorm (w : Bp S → ℝ) (ν : Layer) : ℝ :=
  ∑ c, (w (layerInitialCenter c) * c.ac) * ‖ν c‖

/-- The unweighted physical field norm controls each scaled link value. -/
theorem complexCurrent_value_le_of_fieldNorm (U : Cfg) (A : Form) {r : ℝ}
    (hA : landauFieldNorm U (fun _ => 1) A ≤ r) (i : Fin 4) (x : Fine) :
    vectorBlockSpacing S x * ‖A i x‖ ≤ r := by
  have h := landauValue_sample_le (fun _ : Bp S => 1) (-1) A i x
  have hm := (le_max_left (landauValueNorm (fun _ : Bp S => 1) (-1) A) _).trans hA
  simpa only [landauSiteWeight, neg_neg, Real.rpow_one, one_mul] using h.trans hm

private theorem complexCurrentWeightedDataNorm_properties {δ : ℝ}
    {w : Bp S → ℝ} (hw : RetainedAverageWeight S δ w) :
    let n := complexCurrentWeightedDataNorm (N := N) S w
    (∀ ν, 0 ≤ n ν) ∧ (∀ ν, n ν = 0 → ν = 0) ∧
      (∀ ν ξ, n (ν + ξ) ≤ n ν + n ξ) ∧ (∀ ν, n (-ν) = n ν) := by
  intro n
  let W (b : LBond S) := w (layerInitialCenter b) * b.ac
  have hW (b : LBond S) : 0 < W b := mul_pos (hw.1 _) b.ac_pos
  refine ⟨fun ν => Finset.sum_nonneg fun c _ => mul_nonneg (hW c).le (norm_nonneg _), ?_, ?_, ?_⟩
  · intro ν hν
    funext c
    have hc := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => mul_nonneg (hW b).le
      (norm_nonneg (ν b)))).mp hν c (Finset.mem_univ _)
    exact norm_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left (hW c).ne')
  · intro ν ξ
    change (∑ c, W c * ‖ν c + ξ c‖) ≤ (∑ c, W c * ‖ν c‖) + ∑ c, W c * ‖ξ c‖
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hW c).le
  · intro ν
    simp [n, complexCurrentWeightedDataNorm]

open scoped Classical in
private theorem complexCurrent_weighted_error_column
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) {δ : ℝ} (hδ : 0 ≤ δ)
    {w : Bp S → ℝ} (hw : RetainedAverageWeight S δ w)
    (E : LBond S → LBond S → Mat →ₗ[ℂ] Mat)
    (c : LBond S) (Z : Mat) {K : ℝ} (hK : 0 ≤ K)
    (hCard : (Finset.univ.filter fun b => E b c ≠ 0).card ≤ 8)
    (hMeet : ∀ b, E b c ≠ 0 → b = c ∨
      ∃ e, e ∈ layerAverageSupport S b ∧ e ∈ layerAverageSupport S c)
    (hEntry : ∀ b, ‖E b c Z‖ ≤ K * ‖Z‖) :
    (∑ b, (w (layerInitialCenter b) * b.ac) * ‖E b c Z‖) ≤
      (8 * retainedAverageWeightLoss S δ ^ 2 * K) * ((w (layerInitialCenter c) * c.ac) * ‖Z‖) := by
  classical
  let T := Finset.univ.filter fun b => E b c ≠ 0
  let W (b : LBond S) := w (layerInitialCenter b) * b.ac
  let B := retainedAverageWeightLoss S δ
  have hW (b : LBond S) : 0 ≤ W b := mul_nonneg (hw.1 _).le b.ac_pos.le
  have hB : 1 ≤ B := by
    have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    have he : 1 ≤ Real.exp (δ * S.L) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by positivity)
    dsimp [B, retainedAverageWeightLoss]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL) he
  have hratio (b : LBond S) (hb : b ∈ T) : W b ≤ B^2 * W c := by
    rcases hMeet b (Finset.mem_filter.mp hb).2 with rfl | ⟨e, hb, hc⟩
    · exact le_mul_of_one_le_left (hW _) (one_le_pow₀ hB)
    have h := complexCurrent_weight_overlap S hδ (σ := -1) (by norm_num) hRM hw hb hc
    simpa [W, B, retainedAverageLayerWeight, Real.rpow_one] using h
  have hnon : 0 ≤ B^2 * W c * (K * ‖Z‖) := by positivity [hW c]
  calc
    _ = ∑ b ∈ T, W b * ‖E b c Z‖ := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro b _ hb
      have hz : E b c = 0 := by simpa [T] using hb
      simp [hz]
    _ ≤ ∑ _ ∈ T, B^2 * W c * (K * ‖Z‖) :=
      Finset.sum_le_sum fun b hb => mul_le_mul (hratio b hb) (hEntry b) (norm_nonneg _) (by positivity [hW c])
    _ ≤ 8 * (B^2 * W c * (K * ‖Z‖)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) hnon
    _ = _ := by dsimp [W, B]; ring

private theorem complexCurrent_real_error_norms
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (hn : ∀ l, l < S.k → 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Cfg) {K₀ K₁ δ : ℝ} (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁) (hδ : 0 ≤ δ)
    {w : Bp S → ℝ} (hw : RetainedAverageWeight S δ w)
    (h₀ : ∀ b c Z, ‖sameScaleEntry S U b c Z‖ ≤ K₀ * ‖Z‖)
    (h₁ : ∀ b c Z, ‖raisingEntry S U b c Z‖ ≤ K₁ * ‖Z‖) (ν : Layer) :
    let B := retainedAverageWeightLoss S δ ^ 2
    let n := complexCurrentWeightedDataNorm (N := N) S w
    n (sameScaleError S U ν) ≤ (8 * B * K₀) * n ν ∧
      n (raisingError S U ν) ≤ (8 * B * K₁) * n ν := by
  classical
  intro B n
  let W (b : LBond S) := w (layerInitialCenter b) * b.ac
  have hW (b : LBond S) : 0 ≤ W b := mul_nonneg (hw.1 _).le b.ac_pos.le
  have hOverlap {b c : LBond S} (Z : Mat) (h : averagedBump S U b c Z ≠ 0) :
      ∃ e, e ∈ layerAverageSupport S b ∧ e ∈ layerAverageSupport S c := by
    obtain ⟨e, he, hz⟩ := nonzero_entry_has_bond S hn U b c Z h
    exact ⟨e, he, complexCurrent_bump_mem_average S c hz⟩
  have hMeet₀ (b c : LBond S) (he : sameScaleEntry S U b c ≠ 0) :
      b = c ∨ ∃ e, e ∈ layerAverageSupport S b ∧ e ∈ layerAverageSupport S c := by
    by_cases hbc : b = c
    · exact Or.inl hbc
    right
    by_contra hh
    have hzero (Z : Mat) : averagedBump S U b c Z = 0 := by
      by_contra hz
      exact hh (hOverlap Z hz)
    apply he
    apply LinearMap.ext
    intro Z
    simp [sameScaleEntry_apply, hzero Z, Ne.symm hbc]
  have hMeet₁ (b c : LBond S) (he : raisingEntry S U b c ≠ 0) :
      b = c ∨ ∃ e, e ∈ layerAverageSupport S b ∧ e ∈ layerAverageSupport S c := by
    have hscale : c.scale + 1 = b.scale := by
      by_contra hh
      exact he (by simp [raisingEntry, hh])
    right
    by_contra hh
    apply he
    apply LinearMap.ext
    intro Z
    rw [raisingEntry_apply_of_next S U b c hscale, LinearMap.zero_apply]
    by_contra hZ
    exact hh (hOverlap Z hZ)
  constructor
  · change (∑ b, W b * ‖sameScaleError S U ν b‖) ≤ (8 * B * K₀) * n ν
    simp only [sameScaleError_apply]
    exact currentDataWeightedNorm_le_of_column W hW (fun b c Z => sameScaleEntry S U b c Z)
      (fun c Z => complexCurrent_weighted_error_column S hRM hδ hw (sameScaleEntry S U) c Z hK₀
        (sameScaleColumn_card_active S (by omega) hn U c) (fun b => hMeet₀ b c) (fun b => h₀ b c Z)) ν
  · change (∑ b, W b * ‖raisingError S U ν b‖) ≤ (8 * B * K₁) * n ν
    simp only [raisingError_apply]
    exact currentDataWeightedNorm_le_of_column W hW (fun b c Z => raisingEntry S U b c Z)
      (fun c Z => complexCurrent_weighted_error_column S hRM hδ hw (raisingEntry S U) c Z hK₁
        (raisingColumn_card_active S hn U c) (fun b => hMeet₁ b c) (fun b => h₁ b c Z)) ν

private theorem complexCurrent_moved_error_norm
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) (U V : Cfg) (hU : LatticeKappa.IsGField G U)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) {w : Bp S → ℝ} (hw : RetainedAverageWeight S δ w)
    (hRow : ∀ (b : LBond S) (B : Form),
      ‖Q[V] B b - Q[U] B b‖ ≤ R * (((S.L : ℝ)^b.scale)^4)⁻¹ *
        ∑ e ∈ layerAverageSupport S b, ‖B e.2 e.1‖) (ν : Layer) :
    let E₂ := (Q[V] - Q[U]).comp (complexCurrentTestField S U)
    let n := complexCurrentWeightedDataNorm (N := N) S w
    n (E₂ ν) ≤ (24 * 1280 * retainedAverageWeightLoss S δ ^ 2 * R) * n ν := by
  intro E₂ n
  let W (b : LBond S) := w (layerInitialCenter b) * b.ac
  have hW (b : LBond S) : 0 ≤ W b := mul_nonneg (hw.1 _).le b.ac_pos.le
  have hF : complexCurrentTestField S U ν = ∑ c, singleBump S U c (ν c) := by
    funext i x
    simp only [complexCurrentTestField, field, singleBump, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply]
  have he : E₂ ν = ∑ c, (Q[V] - Q[U]) (singleBump S U c (ν c)) := by
    change (Q[V] - Q[U]) (complexCurrentTestField S U ν) = _
    rw [hF, map_sum]
  change (∑ b, W b * ‖E₂ ν b‖) ≤ (24 * 1280 * retainedAverageWeightLoss S δ ^ 2 * R) * n ν
  simp only [he, Finset.sum_apply, LinearMap.sub_apply, Pi.sub_apply]
  exact currentDataWeightedNorm_le_of_column W hW
    (fun b c Z => Q[V] (singleBump S U c Z) b - Q[U] (singleBump S U c Z) b)
    (complexCurrent_perturbation_column S hRM U V hU hR hδ hw hRow) ν

/-- The actual test map has a unique inverse with a weighted norm bound
whenever the three concrete error estimates satisfy the inverse smallness
inequality. -/
theorem complexCurrent_weighted_test_inverse_of_rows
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (hn : ∀ l, l < S.k → 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U V : Cfg) (hU : LatticeKappa.IsGField G U)
    {K₀ K₁ R δ : ℝ} (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁) (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    {w : Bp S → ℝ} (hw : RetainedAverageWeight S δ w)
    (h₀ : ∀ b c Z, ‖sameScaleEntry S U b c Z‖ ≤ K₀ * ‖Z‖)
    (h₁ : ∀ b c Z, ‖raisingEntry S U b c Z‖ ≤ K₁ * ‖Z‖)
    (hRow : ∀ (b : LBond S) (B : Form),
      ‖Q[V] B b - Q[U] B b‖ ≤ R * (((S.L : ℝ)^b.scale)^4)⁻¹ *
        ∑ e ∈ layerAverageSupport S b, ‖B e.2 e.1‖) :
    let B := retainedAverageWeightLoss S δ ^ 2
    let C₀ := 8 * B * K₀ + 24 * 1280 * B * R
    let C₁ := 8 * B * K₁
    C₀ * (1 + C₁) ≤ 1 / 2 →
    ∃ T : Module.End ℂ Layer,
      (∀ ξ, Q[V] (complexCurrentTestField S U (T ξ)) = ξ) ∧
      (∀ ν, T (Q[V] (complexCurrentTestField S U ν)) = ν) ∧
      ∀ ξ, complexCurrentWeightedDataNorm S w (T ξ) ≤ 2 * (1 + C₁) * complexCurrentWeightedDataNorm S w ξ := by
  classical
  intro B C₀ C₁ hSmall
  let F := complexCurrentTestField S U
  let E₀ := sameScaleError S U
  let E₁ := raisingError S U
  let E₂ := (Q[V] - Q[U]).comp F
  let M := Q[V].comp F
  let n := complexCurrentWeightedDataNorm (N := N) S w
  obtain ⟨hn₀, hnz, hna, hnn⟩ := complexCurrentWeightedDataNorm_properties (N := N) S hw
  have hErr (ν : Layer) := complexCurrent_real_error_norms S hRM hn U hK₀ hK₁ hδ hw h₀ h₁ ν
  have he₀ (ν : Layer) : n (E₀ ν) ≤ (8 * B * K₀) * n ν := (hErr ν).1
  have he₁ (ν : Layer) : n (E₁ ν) ≤ C₁ * n ν := (hErr ν).2
  have he₂ (ν : Layer) : n (E₂ ν) ≤ (24 * 1280 * B * R) * n ν :=
    complexCurrent_moved_error_norm S hRM U V hU hR hδ hw hRow ν
  have he₀₂ (ν : Layer) : n ((E₀ + E₂) ν) ≤ C₀ * n ν := by
    refine (hna _ _).trans ((add_le_add (he₀ ν) (he₂ ν)).trans_eq ?_)
    dsimp [C₀]
    ring
  have hnil (ν : Layer) : E₁ (E₁ ν) = 0 := by
    change (raisingError S U * raisingError S U) ν = _
    rw [raisingError_sq_zero_active S hRM hn U, LinearMap.zero_apply]
  have hM (ν : Layer) : M ν = ν + (E₀ + E₂) ν + E₁ ν := by
    have hBase := averagedField_decomposition_active S (by omega) hn U ν
    change Q[U] (F ν) = ν + E₀ ν + E₁ ν at hBase
    change Q[V] (F ν) = ν + (E₀ ν + (Q[V] (F ν) - Q[U] (F ν))) + E₁ ν
    rw [hBase]
    abel
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀, B]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁, B]; positivity
  exact two_error_inverse n hn₀ hnz hna hnn M (E₀ + E₂) E₁ hM hnil hC₀ hC₁ he₀₂ he₁ hSmall

/-- A single inverse works for all admissible weights at the specified rate.
The constants are chosen before the sequence and its gauge field. -/
theorem complexCurrent_weighted_test_inverse_of_row_plaquettes (hG : G.LieInput) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ r θ C : ℝ, 0 < r ∧ 0 < θ ∧ 0 ≤ C ∧
    ∀ (S : SeqDom), S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (U : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U →
    ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ r →
      ComplexCurrentRowPlaquettes S U εp →
      ∀ (A : Form1 N (SequenceAverages.N0 S)), landauFieldNorm U (fun _ => 1) A ≤ r →
      let V := AverageHolo.moveC U (aC S • A)
      let M := (Qseq S (fun _ => True) logUnit V).comp (complexCurrentTestField S U)
      ∃ T : Module.End ℂ (LBond S → Mat),
        (∀ ξ, M (T ξ) = ξ) ∧ (∀ ν, T (M ν) = ν) ∧
        ∀ (w : Bp S → ℝ), landauWeightOfRate θ w → ∀ ξ,
          complexCurrentWeightedDataNorm S w (T ξ) ≤ C * complexCurrentWeightedDataNorm S w ξ := by
  obtain ⟨rr, D, hrr, hD, hRows⟩ := complexCurrent_moved_average_bounds_of_row_plaquettes hGc L hL
  obtain ⟨rf₀,C3,hrf₀,hC3,hField₀⟩ :=
    sameScaleEntry_bound_of_row_plaquettes G hGc (NeZero.pos N) L hL
  obtain ⟨rf₁,hrf₁,hField₁⟩ := Qat_norm_le_of_row_plaquettes G hGc L hL
  let rf := min rf₀ rf₁
  have hrf : 0 < rf := lt_min hrf₀ hrf₁
  let δ := 1 / ((L : ℝ) + 1)
  let θ := δ / 8
  let B := ((L : ℝ)^3 * Real.exp (δ * L))^2
  let K₀ := 19 * Real.sqrt N * (C3 + 192) * 1280 * (L : ℝ)^2
  let K₁ := 3 * 1280 * (L : ℝ)^(-4 : ℤ)
  let H := (8 * B * K₀ + 48 * 1280 * B * D) * (1 + 8 * B * K₁)
  let r := min (min rr rf) (1 / (2 * (H + 1)))
  let C := 2 * (1 + 8 * B * K₁)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀]; positivity
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hr : 0 < r := lt_min (lt_min hrr hrf) (by positivity)
  refine ⟨r, θ, C, hr, by dsimp [θ]; positivity, by dsimp [C]; positivity, ?_⟩
  intro S hSL hRM U hU εp hε hεr hP A hA V M
  have hWeight : retainedAverageWeightLoss S δ ^ 2 = B := by simp only [retainedAverageWeightLoss, hSL, B]
  have hA' (i : Fin 4) (x : Site (SequenceAverages.N0 S)) :
      vectorBlockSpacing S x * ‖A i x‖ ≤ r := complexCurrent_value_le_of_fieldNorm S U A hA i x
  have hrRow : r ≤ rr := (min_le_left _ _).trans (min_le_left _ _)
  have hV := hRows S hSL hRM U hU hε (hεr.trans hrRow) hr.le hrRow hP A hA'
  have hn (l : ℕ) (hl : l < S.k) : 4*hS S+4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l :=
    RetainedInteriorAveragesStep.level_size S hl
  have hrF : r ≤ rf := (min_le_left _ _).trans (min_le_right _ _)
  have hFU := hField₀ S hSL hn U hU hε (hεr.trans (hrF.trans (min_le_left _ _))) hP
  have hQU := hField₁ S hSL hn U hU hε (hεr.trans (hrF.trans (min_le_right _ _))) hP
  have h₀ (b c : LBond S) (Z : Mat) : ‖sameScaleEntry S U b c Z‖ ≤ (K₀*εp)*‖Z‖ := by
    by_cases hb : b.scale = 0
    · rw [sameScaleEntry_scale_zero S U b c hb,LinearMap.zero_apply,norm_zero]
      positivity
    by_cases hc : c.scale = b.scale
    · change _ ≤ (19*Real.sqrt N*(C3+192)*1280*(L : ℝ)^2*εp)*‖Z‖
      rw [← hSL]
      exact hFU b c (Nat.pos_of_ne_zero hb) hc Z
    · have hbc : c ≠ b := fun h => hc (congrArg LBond.scale h)
      simp only [sameScaleEntry,hc,hbc,ite_false,sub_zero,LinearMap.zero_apply,norm_zero,smul_zero]
      positivity
  have h₁ (b c : LBond S) (Z : Mat) : ‖raisingEntry S U b c Z‖ ≤ K₁*‖Z‖ := by
    by_cases hs : c.scale+1 = b.scale
    · rw [raisingEntry_apply_of_next S U b c hs]
      have h := raisingEntry_bound S U hU (by norm_num : (0 : ℝ) ≤ 3) hQU b c hs Z
      simpa only [K₁,hSL,show (-4 : ℤ) = -(4 : ℤ) by norm_num,zpow_neg,zpow_ofNat] using h
    · simp only [raisingEntry,hs,ite_false,LinearMap.zero_apply,norm_zero]
      positivity
  have hRow (b : LBond S) (F : Form1 N (SequenceAverages.N0 S)) :
      ‖Qseq S (fun _ => True) logUnit V F b - Qseq S (fun _ => True) logUnit U F b‖ ≤
        D * (εp + r) * (((S.L : ℝ)^b.scale)^4)⁻¹ *
          ∑ e ∈ layerAverageSupport S b, ‖F e.2 e.1‖ := by
    simpa only [layerAverageSupport, mul_assoc] using (hV b F).2
  have hSmall : (8 * B * (K₀ * εp) + 24 * 1280 * B * (D * (εp + r))) *
      (1 + 8 * B * K₁) ≤ 1 / 2 := by
    have hr₁ : r ≤ 1 / (2 * (H + 1)) := min_le_right _ _
    have hr₀ : r * (2 * (H + 1)) ≤ 1 :=
      (le_div_iff₀ (show 0 < 2 * (H + 1) by positivity)).mp hr₁
    have hCoeff :
        8 * B * (K₀ * εp) + 24 * 1280 * B * (D * (εp + r)) ≤
          8 * B * (K₀ * r) + 24 * 1280 * B * (D * (r + r)) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hεr hK₀) (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hεr le_rfl) hD) (by positivity))
    calc
      _ ≤ (8 * B * (K₀ * r) + 24 * 1280 * B * (D * (r + r))) * (1 + 8 * B * K₁) :=
        mul_le_mul_of_nonneg_right hCoeff (by positivity)
      _ = H * r := by dsimp only [H]; ring
      _ ≤ _ := by nlinarith only [hr₀, hr.le]
  have hInv (w : Bp S → ℝ) (hw : landauWeightOfRate θ w) :
      ∃ T : Module.End ℂ (LBond S → Mat), (∀ ξ, M (T ξ) = ξ) ∧ (∀ ν, T (M ν) = ν) ∧
        ∀ ξ, complexCurrentWeightedDataNorm S w (T ξ) ≤ C * complexCurrentWeightedDataNorm S w ξ := by
    have h := complexCurrent_weighted_test_inverse_of_rows S hRM hn U V hU
      (K₀ := K₀ * εp) (K₁ := K₁) (R := D * (εp + r)) (δ := δ)
      (mul_nonneg hK₀ hε) hK₁ (by positivity) hδ.le (w := w) hw h₀ h₁ hRow
    dsimp only at h
    rw [hWeight] at h
    exact h hSmall
  have hwOne : landauWeightOfRate θ (fun _ : Bp S => 1) := by
    refine ⟨fun _ => zero_lt_one, fun b c => ?_⟩
    rw [mul_one, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonneg (by dsimp [θ]; positivity) (dB_nonneg S b c))
  obtain ⟨T, hT, hT', _⟩ := hInv _ hwOne
  refine ⟨T, hT, hT', fun w hw ξ => ?_⟩
  obtain ⟨T', hR', _, hnorm⟩ := hInv w hw
  have he : T ξ = T' ξ := by rw [← hT' (T' ξ), hR' ξ]
  rw [he]
  exact hnorm ξ

theorem complexCurrent_weighted_test_inverse (hG : G.LieInput) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ r θ C : ℝ, 0 < r ∧ 0 < θ ∧ 0 ≤ C ∧
    ∀ (S : SeqDom), S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (U : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U →
    ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ r →
      (∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j) (εp * (a0 S / sp S.L S.k j)^2)) →
      ∀ (A : Form1 N (SequenceAverages.N0 S)), landauFieldNorm U (fun _ => 1) A ≤ r →
      let V := AverageHolo.moveC U (aC S • A)
      let M := (Qseq S (fun _ => True) logUnit V).comp (complexCurrentTestField S U)
      ∃ T : Module.End ℂ (LBond S → Mat),
        (∀ ξ, M (T ξ) = ξ) ∧ (∀ ν, T (M ν) = ν) ∧
        ∀ (w : Bp S → ℝ), landauWeightOfRate θ w → ∀ ξ,
          complexCurrentWeightedDataNorm S w (T ξ) ≤ C * complexCurrentWeightedDataNorm S w ξ := by
  obtain ⟨r,θ,C,hr,hθ,hC,h⟩ := complexCurrent_weighted_test_inverse_of_row_plaquettes hG hGc L hL
  refine ⟨r,θ,C,hr,hθ,hC,?_⟩
  intro S hSL hRM U hU ε hε hεr hP
  exact h S hSL hRM U hU hε hεr (complexCurrent_row_plaquettes_of_global S U hRM hP)
end

end CoreLean.RetainedVariational
