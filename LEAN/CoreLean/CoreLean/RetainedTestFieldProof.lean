import CoreLean.RetainedTestField
import CoreLean.SFTUReal
import CoreLean.TestField

/-! The exact test-field estimates from the concrete bump-field,
gradient, averaging, and transpose formulas. -/

namespace CoreLean.BlockFormDirichlet.LayerBump

open Lattices SequenceAverages SequenceIndex SFBounds SmallFieldBlocks
  BlockHolonomies ConcretePairing
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Layer" => LBond S → Mat
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

omit [NeZero N] in
private theorem testField_gradient_sum (U : Config N (SequenceAverages.N0 S))
    (ν : Layer) (κ i : Fin 4) (x : Fine) :
    Dfw (a0 S : ℂ) U κ (field S U ν i) x = ∑ c, gradientTerm S U c i κ x (ν c) := by
  unfold Dfw field gradientTerm
  rw [← RelativeAverage.AdL_apply, map_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
  simp only [RelativeAverage.AdL_apply, Dfw]

omit [NeZero N] in
private theorem testField_gradient_support (U : Config N (SequenceAverages.N0 S))
    (c : LBond S) (κ i : Fin 4) (x : Fine) (Z : Mat)
    (hx : S.ef x ∉ S.Δy (c.scale, center S c))
    (hx' : S.ef (x + unit _ κ) ∉ S.Δy (c.scale, center S c)) :
    gradientTerm S U c i κ x Z = 0 := by
  have h₀ : coefficient S c i x = 0 := by
    by_contra h
    exact hx (coefficient_center_block S c h).2
  have h₁ : coefficient S c i (x + unit _ κ) = 0 := by
    by_contra h
    exact hx' (coefficient_center_block S c h).2
  simp [gradientTerm, Dfw, h₀, h₁, Ad]

omit [NeZero N] in
private theorem testField_norm_scale (ν : Layer) :
    functionFieldL2 (fun b => (b.ac : ℂ) • ν b) = Real.sqrt (layerSq S ν) := by
  unfold functionFieldL2 layerSq
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [RegularAverages.hs2_smul, Complex.norm_real, Real.norm_of_nonneg (LBond.ac_pos b).le]

omit [NeZero N] in
private theorem testField_raising_norm (U : Config N (SequenceAverages.N0 S)) {CQ : ℝ}
    (h : ∀ ν : Layer, functionFieldL2 (conjugateLayerError (raisingError S U) ν) ≤
      functionFieldC1 N CQ * functionFieldL2 ν) (ν : Layer) :
    Real.sqrt (layerSq S (raisingError S U ν)) ≤ functionFieldC1 N CQ * Real.sqrt (layerSq S ν) := by
  have hn : (fun c : LBond S => ((c.ac⁻¹ : ℝ) : ℂ) • ((c.ac : ℂ) • ν c)) = ν := by
    funext c
    rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (LBond.ac_pos c).ne', Complex.ofReal_one, one_smul]
  have he : conjugateLayerError (raisingError S U) (fun c => (c.ac : ℂ) • ν c) =
      fun c => (c.ac : ℂ) • raisingError S U ν c := by
    unfold conjugateLayerError
    rw [hn]
  simpa only [he, testField_norm_scale] using h (fun c => (c.ac : ℂ) • ν c)

private theorem testField_active_size (S : SeqDom) (l : ℕ) (hl : l < S.k) :
    4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l := by
  unfold MultiscaleAverages.nn
  rw [← L_eq S]
  have hL := L_eq S
  have hL₃ := S.three_le_L
  have hsize : 2 * S.L ≤ S.L ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  have hpow := Nat.pow_le_pow_right S.Lpos
    (show 2 ≤ S.mT + (S.k - l) by have := S.one_le_mT; omega)
  exact (show 4 * hS S + 4 ≤ 2 * (2 * S.L) by omega).trans
    (Nat.mul_le_mul_left 2 (hsize.trans hpow))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
/-- The test-field estimates for a function-field witness and a
real layer average. -/
theorem retained_test_field_at {G : GaugeGroup N} (hG : G.LieInput)
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (U : Config N (SequenceAverages.N0 S)) (hU : LatticeKappa.IsGField G U)
    {εp CQ C3 : ℝ} (hεp : 0 ≤ εp) (hCQ : 0 ≤ CQ) (hC3 : 0 ≤ C3)
    (hP : ∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j) (εp * (a0 S / sp S.L S.k j)^2))
    (hGrad : 18 * Real.sqrt N * (S.L : ℝ)^2 * εp ≤ 1)
    (hSmall : functionFieldC0 N S.L C3 * (1 + functionFieldC1 N CQ) * εp ≤ 1 / 2)
    (hField : RetainedFunctionFieldClaims G S U εp CQ C3)
    (hQ : ∀ A : Form1 N (SequenceAverages.N0 S), (∀ i x, A i x ∈ G.lie) →
      ∀ b, Qseq S (fun _ => True) logM U A b ∈ G.lie) :
    RetainedTestFieldClaims G S U CQ := by
  classical
  have hRM' : 2 * S.L ≤ S.R * S.L ^ S.mM := by omega
  refine ⟨?_, ?_⟩
  · intro ν _
    refine ⟨field_weighted_bound S U hU ν, field_gradient_bound S hRM U hU hεp hGrad hP ν, ?_⟩
    intro κ i x
    exact ⟨testField_gradient_sum U ν κ i x, fun c =>
      ⟨gradientTerm_bound S hRM U hU hεp hGrad hP c i κ x (ν c),
        testField_gradient_support U c κ i x (ν c)⟩⟩
  · intro μ hμ
    let ν := testInput S μ
    let ν' := (1 - raisingError S U) ν
    let f := field S U ν'
    let q := Qseq S (fun _ => True) logM U f
    let m := ∑ c : LBond S, c.ac^6 * hs2 (μ c)
    let p := pairForm1 (a0 S : ℂ) (QseqStar S (fun _ => True) logM U μ) f
    have hq : q = ν + sameScaleError S U ν' := by
      dsimp only [q, f]
      rw [hField.decomposition]
      have h := LinearMap.congr_fun
        (TestField.averages_of_test_field (sameScaleError S U) (raisingError S U) hField.nilpotent) ν
      simpa only [mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self, ν'] using h
    have hM₀ : 0 ≤ functionFieldC0 N S.L C3 * εp := by
      unfold functionFieldC0
      positivity
    have hM₁ : 0 ≤ functionFieldC1 N CQ := by
      unfold functionFieldC1
      positivity
    have h0 := sameScaleError_weighted_bound_active S hRM' (testField_active_size S) U hC3 hεp
      (by
        intro b c _ _ Z
        by_cases hz : sameScaleEntry S U b c = 0
        · rw [hz, LinearMap.zero_apply, norm_zero]
          positivity
        · exact (hField.same_scale_entry b c hz).2 Z)
    have h0' (v : Layer) : Real.sqrt (layerSq S (sameScaleError S U v)) ≤
        functionFieldC0 N S.L C3 * εp * Real.sqrt (layerSq S v) := h0 v
    have h1' := testField_raising_norm U (fun v => (hField.error_norms v).1)
    have hEst := correctedField_estimates_of_average S U μ (fun c => (hμ c).1) hq hM₀ hM₁
      (by simpa only [mul_assoc, mul_left_comm, mul_comm] using hSmall) h0' h1'
    have hp : p = pairLB S N μ q := QseqStar_spec S (fun _ => True) logM U μ f
    have hsum : p = ∑ c, (c.ac : ℂ)^4 * ntr (μ c * q c) := by
      rw [hp]
      simp only [pairLB, CriticalConcrete.pairF, wpair_apply, Complex.ofReal_pow]
    have hf : ∀ i x, f i x ∈ G.lie :=
      (correctedField_dirichlet S hG (ΩD := Set.univ) hRM'
        (fun _ _ _ _ => Set.mem_univ _) U hU hQ μ hμ (by simp [retainedLayerBonds])).1
    have hpR : p.im = 0 := by
      rw [hsum, Complex.im_sum]
      refine Finset.sum_eq_zero fun c _ => ?_
      have hreal : (ntr (μ c * q c)).im = 0 := ntr_herm_im (hμ c).1 (hQ f hf c).1
      simp only [← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_im, zero_mul, hreal,
        mul_zero, add_zero]
    have hLower : m / 2 ≤ p.re := by rw [hp]; exact hEst.1
    exact ⟨hsum, hpR, hLower, hEst.2⟩

/-- The test-field corollary with a single uniform cutoff, valid also
on the smallest torus of the manuscript. -/
theorem retained_test_field (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (L : ℕ) (hL : 3 ≤ L) {c4 CQ : ℝ} (hc4 : 0 < c4) (hCQ : 3 ≤ CQ) :
    RetainedTestFieldCorollary G L c4 CQ := by
  obtain ⟨cf, C3, hcf, hcap, hC3, hField⟩ := retained_function_field G hGc hG L hL hc4 hCQ
  obtain ⟨d, hd, hReal⟩ := Qseq_mem_lie_of_plaquettes_uniform_active G hGc hG L hL
  refine ⟨min cf d, C3, lt_min hcf hd, (min_le_left _ _).trans hcap, hC3, ?_⟩
  intro S hSL hRM U hU εp hεp hεf hP hGrad hSmall
  have hF := hField S hSL hRM U hU hεp (hεf.trans (min_le_left _ _)) hP
  have hQ := hReal S hSL hRM (testField_active_size S) U hU hεp
    (hεf.trans (min_le_right _ _)) hP
  exact ⟨hF, retained_test_field_at hG hRM U hU hεp (by linarith only [hCQ]) hC3 hP hGrad hSmall hF hQ⟩

end

end CoreLean.BlockFormDirichlet.LayerBump
