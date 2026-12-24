module

public import CoreLean.BlockFormBumpCube
public import CoreLean.KernelInverse

@[expose] public section

/-! The weighted pairing and average bounds of the concrete corrected test field. -/

namespace CoreLean
namespace BlockFormDirichlet
namespace LayerBump

open Lattices SequenceAverages SequenceIndex ConcretePairing
open scoped InnerProductSpace

variable (S : SeqDom) {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "E" => EuclideanSpace ℂ (Fin N × Fin N)

/-- The squared norm with the weight `a_c^2` on each layer bond. -/
noncomputable def layerSq (ν : LBond S → Mat) : ℝ :=
  ∑ c, c.ac ^ 2 * hs2 (ν c)

private lemma layerSq_nonneg (ν : LBond S → Mat) : 0 ≤ layerSq S ν :=
  Finset.sum_nonneg fun c _ => mul_nonneg (sq_nonneg c.ac) (hs2_nonneg _)

private noncomputable def scaledLayer : (LBond S → Mat) →ₗ[ℂ] L2 (LBond S) E where
  toFun ν := WithLp.toLp 2 fun c => (c.ac : ℂ) • flat (ν c)
  map_add' ν η := by
    apply (WithLp.ext_iff 2).2
    funext c
    change (c.ac : ℂ) • flat (ν c + η c) = _
    rw [map_add, smul_add]
    rfl
  map_smul' t ν := by
    apply (WithLp.ext_iff 2).2
    funext c
    change (c.ac : ℂ) • flat (t • ν c) = t • ((c.ac : ℂ) • flat (ν c))
    rw [map_smul, smul_comm]

private lemma norm_scaledLayer (ν : LBond S → Mat) :
    ‖scaledLayer S ν‖ = Real.sqrt N * Real.sqrt (layerSq S ν) := by
  have h (c : LBond S) : ‖(c.ac : ℂ) • flat (ν c)‖ ^ 2 =
      (N : ℝ) * (c.ac ^ 2 * hs2 (ν c)) := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (LBond.ac_pos c), norm_flat,
      mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), hs_sq]
    ring
  rw [← Real.sqrt_sq (norm_nonneg (scaledLayer S ν)), PiLp.norm_sq_eq_of_L2]
  change Real.sqrt (∑ c, ‖(c.ac : ℂ) • flat (ν c)‖ ^ 2) = _
  simp only [h, ← Finset.mul_sum, layerSq, Real.sqrt_mul (Nat.cast_nonneg N)]

/-- Input to the test-field correction, with two powers of the row spacing. -/
noncomputable def testInput (μ : LBond S → Mat) : LBond S → Mat :=
  fun c => (c.ac : ℂ) ^ 2 • μ c

private lemma layerSq_input (μ : LBond S → Mat) :
    layerSq S (testInput S μ) = ∑ c, c.ac ^ 6 * hs2 (μ c) := by
  unfold layerSq testInput
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [RegularAverages.hs2_smul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (LBond.ac_pos c).le]
  ring

private lemma inner_scaledLayer (μ η : LBond S → Mat)
    (hμ : ∀ c, (μ c).conjTranspose = μ c) :
    (⟪scaledLayer S (testInput S μ), scaledLayer S η⟫_ℂ).re =
      (N : ℝ) * (pairLB S N μ η).re := by
  rw [← Complex.re_ofReal_mul]
  push_cast
  congr 1
  rw [PiLp.inner_apply]
  simp only [pairLB, CriticalConcrete.pairF, wpair_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  change ⟪(c.ac : ℂ) • flat ((c.ac : ℂ) ^ 2 • μ c), (c.ac : ℂ) • flat (η c)⟫_ℂ = _
  rw [map_smul, smul_smul, inner_smul_left, inner_smul_right, inner_flat_ntr, hμ]
  simp only [map_mul, map_pow, Complex.conj_ofReal, Complex.ofReal_pow]
  ring

/-- The pairing, corrected data norm, and average norm of the concrete test
field, given the two weighted operator bounds. -/
theorem correctedField_estimates_of_average [NeZero N]
    (U : Config N (SequenceAverages.N0 S)) (μ : LBond S → Mat)
    (hμ : ∀ c, (μ c).conjTranspose = μ c)

    (haverage : Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U
      (field S U ((1 - raisingError S U) (testInput S μ))) =
        testInput S μ + sameScaleError S U ((1 - raisingError S U) (testInput S μ)))
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hsmall : M₀ * (1 + M₁) ≤ 1 / 2)
    (h₀ : ∀ ν, Real.sqrt (layerSq S (sameScaleError S U ν)) ≤ M₀ * Real.sqrt (layerSq S ν))
    (h₁ : ∀ ν, Real.sqrt (layerSq S (raisingError S U ν)) ≤ M₁ * Real.sqrt (layerSq S ν)) :
    let ν' := (1 - raisingError S U) (testInput S μ)
    let q := Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U (field S U ν')
    let m := ∑ c : LBond S, c.ac ^ 6 * hs2 (μ c)
    m / 2 ≤ (pairLB S N μ q).re ∧
      (∑ c, c.ac ^ 2 * hs2 (ν' c)) ≤ (1 + M₁) ^ 2 * m ∧
      (∑ c, c.ac ^ 2 * hs2 (q c)) ≤ 9 / 4 * m := by
  dsimp only
  let ν := testInput S μ
  let ν' := (1 - raisingError S U) ν
  let e := sameScaleError S U ν'
  let q := Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U (field S U ν')
  let m := ∑ c : LBond S, c.ac ^ 6 * hs2 (μ c)
  have hnν : ‖scaledLayer S ν‖ ^ 2 = (N : ℝ) * m := by
    rw [norm_scaledLayer, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N),
      Real.sq_sqrt (layerSq_nonneg S ν), layerSq_input S μ]
  have hn' : ‖scaledLayer S ν'‖ ≤ (1 + M₁) * ‖scaledLayer S ν‖ := by
    change ‖scaledLayer S (ν - raisingError S U ν)‖ ≤ _
    rw [map_sub]
    refine (norm_sub_le _ _).trans ?_
    have h := mul_le_mul_of_nonneg_left (h₁ ν) (Real.sqrt_nonneg (N : ℝ))
    rw [← norm_scaledLayer S (raisingError S U ν), mul_left_comm,
      ← norm_scaledLayer S ν] at h
    linarith
  have he : ‖scaledLayer S e‖ ≤ ‖scaledLayer S ν‖ / 2 := by
    have h := mul_le_mul_of_nonneg_left (h₀ ν') (Real.sqrt_nonneg (N : ℝ))
    rw [← norm_scaledLayer S e, mul_left_comm, ← norm_scaledLayer S ν'] at h
    calc
      _ ≤ M₀ * ‖scaledLayer S ν'‖ := h
      _ ≤ (M₀ * (1 + M₁)) * ‖scaledLayer S ν‖ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hn' hM₀
      _ ≤ (1 / 2) * ‖scaledLayer S ν‖ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
      _ = _ := by ring
  have hq : q = ν + e := haverage
  have hqN : ‖scaledLayer S q‖ ≤ (3 / 2) * ‖scaledLayer S ν‖ := by
    rw [hq, map_add]
    exact (norm_add_le _ _).trans (by linarith)
  change m / 2 ≤ (pairLB S N μ q).re ∧
    layerSq S ν' ≤ (1 + M₁) ^ 2 * m ∧ layerSq S q ≤ 9 / 4 * m
  refine ⟨?_, ?_, ?_⟩
  · have hinner := inner_scaledLayer S μ q hμ
    change (⟪scaledLayer S ν, scaledLayer S q⟫_ℂ).re = (N : ℝ) * _ at hinner
    have hadd : (⟪scaledLayer S ν, scaledLayer S q⟫_ℂ).re =
        (N : ℝ) * m + (⟪scaledLayer S ν, scaledLayer S e⟫_ℂ).re := by
      have hself := @norm_sq_eq_re_inner ℂ _ _ _ _ (scaledLayer S ν)
      change ‖scaledLayer S ν‖ ^ 2 = (⟪scaledLayer S ν, scaledLayer S ν⟫_ℂ).re at hself
      rw [hq, map_add, inner_add_right, Complex.add_re, ← hself, hnν]
    rw [hadd] at hinner
    have hcs := (Complex.abs_re_le_norm ⟪scaledLayer S ν, scaledLayer S e⟫_ℂ).trans
      (norm_inner_le_norm _ _)
    have hh := mul_le_mul_of_nonneg_left he (norm_nonneg (scaledLayer S ν))
    have hn0 : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    apply (mul_le_mul_iff_right₀ hn0).mp
    rw [← hinner]
    nlinarith [neg_abs_le (⟪scaledLayer S ν, scaledLayer S e⟫_ℂ).re]
  all_goals
    have hn0 : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    have hs (z : LBond S → Mat) : ‖scaledLayer S z‖ ^ 2 = (N : ℝ) * layerSq S z := by
      rw [norm_scaledLayer, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N),
        Real.sq_sqrt (layerSq_nonneg S z)]
    apply (mul_le_mul_iff_right₀ hn0).mp
  · have hh := pow_le_pow_left₀ (norm_nonneg _) hn' 2
    rw [hs, mul_pow, hnν] at hh
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hh
  · have hh := pow_le_pow_left₀ (norm_nonneg _) hqN 2
    rw [hs, mul_pow, hnν] at hh
    norm_num at hh
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hh

/-- Version with a bound on the whole sequence of levels. -/
theorem correctedField_estimates [NeZero N]
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (μ : LBond S → Mat)
    (hμ : ∀ c, (μ c).conjTranspose = μ c)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hsmall : M₀ * (1 + M₁) ≤ 1 / 2)
    (h₀ : ∀ ν, Real.sqrt (layerSq S (sameScaleError S U ν)) ≤ M₀ * Real.sqrt (layerSq S ν))
    (h₁ : ∀ ν, Real.sqrt (layerSq S (raisingError S U ν)) ≤ M₁ * Real.sqrt (layerSq S ν)) :
    let ν' := (1 - raisingError S U) (testInput S μ)
    let q := Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U (field S U ν')
    let m := ∑ c : LBond S, c.ac ^ 6 * hs2 (μ c)
    m / 2 ≤ (pairLB S N μ q).re ∧
      (∑ c, c.ac ^ 2 * hs2 (ν' c)) ≤ (1 + M₁) ^ 2 * m ∧
      (∑ c, c.ac ^ 2 * hs2 (q c)) ≤ 9 / 4 * m := by
  exact correctedField_estimates_of_average S U μ hμ
    (correctedField_average S hRM hn U (testInput S μ)) hM₀ hM₁ hsmall h₀ h₁

open BlockHolonomies in
/-- The corrected test-field estimates follow from the scale-dependent
plaquette bound for the actual gauge field. -/
theorem correctedField_estimates_of_row_plaquettes [NeZero N]
    (G : GaugeGroup N) (hGc : IsClosed G.mats) (L : ℕ) (hL₀ : 3 ≤ L) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (S : SeqDom), S.L = L → ∀ (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
      (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
      (U : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U →
      ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ δ →
      (∀ b : LBond S, 0 < b.scale → PlaqBoundHS U (rowBox S b)
        (εp * (SequenceAverages.a0 S / sp S.L S.k (b.scale - 1)) ^ 2)) →
      ∀ μ : LBond S → Mat, (∀ c, (μ c).conjTranspose = μ c) →
        let ν' := (1 - raisingError S U) (testInput S μ)
        let q := Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U (field S U ν')
        let m := ∑ c : LBond S, c.ac ^ 6 * hs2 (μ c)
        m / 2 ≤ (pairLB S N μ q).re ∧
          layerSq S ν' ≤ (1 + 4 * Real.sqrt N * 3 * 1280) ^ 2 * m ∧
          layerSq S q ≤ 9 / 4 * m := by
  obtain ⟨d₀, C3, hd₀, hC3, hEntry⟩ := sameScaleEntry_bound_of_row_plaquettes G hGc (NeZero.pos N) L hL₀
  obtain ⟨d₁, hd₁, hQ⟩ := Qat_norm_le_of_row_plaquettes G hGc L hL₀
  let C₀ := 304 * N * 1280 * (C3 + 192) * (L : ℝ) ^ 2
  let C₁ := 4 * Real.sqrt N * 3 * 1280
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  let d := min (min d₀ d₁) ((1 / 2 : ℝ) / (C₀ * (1 + C₁) + 1))
  refine ⟨d, lt_min (lt_min hd₀ hd₁) (by positivity), ?_⟩
  intro S hSL hRM hn U hU εp hεp hd hP μ hμ
  subst L
  have hε : εp ≤ min d₀ d₁ := hd.trans (min_le_left _ _)
  have hsmall : (C₀ * εp) * (1 + C₁) ≤ 1 / 2 := by
    have ht := (le_div_iff₀ (by positivity : 0 < C₀ * (1 + C₁) + 1)).mp
      (hd.trans (min_le_right _ _))
    nlinarith only [ht, hεp]
  exact correctedField_estimates S hRM hn U μ hμ (mul_nonneg hC₀ hεp) hC₁ hsmall
    (sameScaleError_weighted_bound S (by omega) hn U hC3 hεp
      (hEntry S rfl (fun l _ => hn l) U hU hεp (hε.trans (min_le_left _ _)) hP))
    (raisingError_weighted_bound S hn U hU (by norm_num)
      (hQ S rfl (fun l _ => hn l) U hU hεp (hε.trans (min_le_right _ _)) hP))

open BlockHolonomies in
/-- The whole-torus bound restricts to each positive row box. -/
theorem correctedField_estimates_of_plaquettes_uniform [NeZero N]
    (G : GaugeGroup N) (hGc : IsClosed G.mats) (L : ℕ) (hL₀ : 3 ≤ L) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (S : SeqDom), S.L = L → ∀ (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
      (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
      (U : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U →
      ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ δ →
      (∀ j ≤ S.k, PlaqBoundHS U ((S.toDomSeq).Ω j)
        (εp * (SequenceAverages.a0 S / sp S.L S.k j) ^ 2)) →
      ∀ μ : LBond S → Mat, (∀ c, (μ c).conjTranspose = μ c) →
        let ν' := (1 - raisingError S U) (testInput S μ)
        let q := Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U (field S U ν')
        let m := ∑ c : LBond S, c.ac ^ 6 * hs2 (μ c)
        m / 2 ≤ (pairLB S N μ q).re ∧
          layerSq S ν' ≤ (1 + 4 * Real.sqrt N * 3 * 1280) ^ 2 * m ∧
          layerSq S q ≤ 9 / 4 * m := by
  obtain ⟨δ, hδ, hBounds⟩ := correctedField_estimates_of_row_plaquettes G hGc L hL₀
  refine ⟨δ, hδ, ?_⟩
  intro S hSL hRM hn U hU εp hεp hεδ hP
  exact hBounds S hSL hRM hn U hU hεp hεδ fun b _ i j x hx =>
    hP _ ((Nat.sub_le _ _).trans b.property.1) i j x
      ⟨rowBox_mem_prev S hRM b hx.1, rowBox_mem_prev S hRM b hx.2.1,
        rowBox_mem_prev S hRM b hx.2.2.1, rowBox_mem_prev S hRM b hx.2.2.2⟩

open SFBox RelativeAverage BlockHolonomies in
open scoped Matrix.Norms.L2Operator in
theorem correctedField_estimates_of_plaquettes [NeZero N]
    (G : GaugeGroup N) (hGc : IsClosed G.mats) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
      (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
      (U : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U →
      ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ δ →
      (∀ j ≤ S.k, PlaqBoundHS U ((S.toDomSeq).Ω j)
        (εp * (SequenceAverages.a0 S / sp S.L S.k j) ^ 2)) →
      ∀ μ : LBond S → Mat, (∀ c, (μ c).conjTranspose = μ c) →
        let ν' := (1 - raisingError S U) (testInput S μ)
        let q := Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U (field S U ν')
        let m := ∑ c : LBond S, c.ac ^ 6 * hs2 (μ c)
        m / 2 ≤ (pairLB S N μ q).re ∧
          layerSq S ν' ≤ (1 + 4 * Real.sqrt N * 3 * 1280) ^ 2 * m ∧
          layerSq S q ≤ 9 / 4 * m := by
  obtain ⟨δ, hδ, h⟩ := correctedField_estimates_of_plaquettes_uniform G hGc S.L S.three_le_L
  exact ⟨δ, hδ, h S rfl⟩

/-- The correction preserves real data and the retained bonds, so its
transported field is fixed by the Dirichlet compression. -/
theorem correctedField_dirichlet {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hD : ∀ x ∈ S.Ω 1, ∀ z, dist z x ≤ 2 * sp S.L S.k 1 → z ∈ ΩD)
    (U : Config N (SequenceAverages.N0 S)) (hU : LatticeKappa.IsGField G U)
    (hQ : ∀ A : Form1 N (SequenceAverages.N0 S), (∀ i x, A i x ∈ G.lie) →
      ∀ b, Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U A b ∈ G.lie)
    (μ : LBond S → Mat) (hμ : ∀ c, μ c ∈ G.lie)
    (hsupp : ∀ c ∉ retainedLayerBonds S ΩD, μ c = 0) :
    let f := field S U ((1 - raisingError S U) (testInput S μ))
    (∀ i x, f i x ∈ G.lie) ∧ SequenceOperators.piF1 hG (S.ef ⁻¹' ΩD) f = f := by
  classical
  let ν := testInput S μ
  have hν (c : LBond S) : ν c ∈ G.lie := by
    change (c.ac : ℂ) ^ 2 • μ c ∈ G.lie
    rw [← Complex.ofReal_pow]
    exact G.smul_mem_lie (hμ c) _
  have hνs (c : LBond S) (hc : c ∉ retainedLayerBonds S ΩD) : ν c = 0 := by
    simp [ν, testInput, hsupp c hc]
  have hentry (b c : LBond S) : raisingEntry S U b c (ν c) ∈ G.lie := by
    by_cases hc : c.scale + 1 = b.scale
    · rw [raisingEntry_apply_of_next S U b c hc]
      apply hQ (singleBump S U c (ν c)) _ b
      intro i x
      exact G.smul_mem_lie (GaugeGroup.Ad_mem_lie (hU.hol_mem _) (hν c)) _
    · simpa [raisingEntry, hc] using G.zero_mem_lie
  have hraise (b : LBond S) : raisingError S U ν b ∈ G.lie := by
    rw [raisingError_apply]
    have hs (T : Finset (LBond S)) : ∑ c ∈ T, raisingEntry S U b c (ν c) ∈ G.lie := by
      induction T using Finset.induction_on with
      | empty => simpa using G.zero_mem_lie
      | insert c T hT ih =>
        rw [Finset.sum_insert hT]
        exact hG.add_mem _ (hentry b c) _ ih
    exact hs Finset.univ
  have hΩ : S.Ω 1 ⊆ ΩD := fun z hz => hD z hz z (by
    rw [dist_self]
    exact mul_nonneg (by norm_num) (SeqDom.sp_pos S.Lpos 1).le)
  apply field_dirichlet S hG ΩD hΩ U hU
  · intro c hc
    exact correctedData_supported S hRM hD U ν hνs c hc
  · intro c
    change ν c - raisingError S U ν c ∈ G.lie
    rw [sub_eq_add_neg]
    exact hG.add_mem _ (hν c) _ (G.neg_mem_lie (hraise c))

end LayerBump
end BlockFormDirichlet
end CoreLean
