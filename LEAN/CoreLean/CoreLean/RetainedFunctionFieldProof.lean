import CoreLean.RetainedFunctionField

/-! Assembly of the concrete function-field estimates. -/

namespace CoreLean.BlockFormDirichlet.LayerBump

open Lattices SequenceAverages SequenceIndex SFBounds SmallFieldBlocks BlockHolonomies
open scoped Matrix.Norms.L2Operator Classical

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Data" => LBond S → Mat

omit [NeZero N] in
private theorem functionField_norm_conjugate (E : Module.End ℂ Data) (ν : Data) :
    functionFieldL2 (conjugateLayerError E ν) =
      Real.sqrt (∑ b, b.ac ^ 2 * hs2 (E (fun c => ((c.ac⁻¹ : ℝ) : ℂ) • ν c) b)) := by
  unfold functionFieldL2 conjugateLayerError
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [RegularAverages.hs2_smul, Complex.norm_real, Real.norm_of_nonneg (LBond.ac_pos b).le]

omit [NeZero N] in
private theorem functionField_norm_unscale (ν : Data) :
    Real.sqrt (∑ b, b.ac ^ 2 * hs2 (((b.ac⁻¹ : ℝ) : ℂ) • ν b)) = functionFieldL2 ν := by
  unfold functionFieldL2
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [RegularAverages.hs2_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (LBond.ac_pos b).le),
    ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (LBond.ac_pos b).ne', one_pow, one_mul]

omit [NeZero N] in
private theorem conjugateLayerError_sameScale (U : Config N (SequenceAverages.N0 S)) (ν : Data) :
    conjugateLayerError (sameScaleError S U) ν = sameScaleError S U ν := by
  funext b
  unfold conjugateLayerError
  rw [sameScaleError_apply, sameScaleError_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : c.scale = b.scale
  · have ha : c.ac = b.ac := congrArg (sp S.L S.k) hc
    rw [map_smul, smul_smul, ← Complex.ofReal_mul, ha, mul_inv_cancel₀ (LBond.ac_pos b).ne',
      Complex.ofReal_one, one_smul]
  · have he : c ≠ b := fun h => hc (congrArg LBond.scale h)
    simp only [sameScaleEntry, ite_eq_right hc, ite_eq_right he, sub_zero, LinearMap.zero_apply, smul_zero]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
/-- The function-field estimates with the box size specified at each active averaging step. -/
theorem retained_function_field_with_average_size
    (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (L : ℕ) (hL : 3 ≤ L) {c4 CQ : ℝ} (hc4 : 0 < c4) (hCQ : 3 ≤ CQ) :
    ∃ cf C3 : ℝ, 0 < cf ∧ cf ≤ c4 * (L : ℝ)^(-2 : ℤ) ∧ 0 ≤ C3 ∧
      ∀ (S : SeqDom), S.L = L →
        (∀ l, l < S.k → 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
        4 * S.L ≤ S.R * S.L ^ S.mM →
        ∀ (U : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U →
        ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ cf →
        (∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j)
          (εp * (SequenceAverages.a0 S / sp S.L S.k j)^2)) →
        RetainedFunctionFieldClaims G S U εp CQ C3 := by
  classical
  obtain ⟨d₀, C3, hd₀, hC3, hSame⟩ :=
    sameScaleEntry_bound_of_plaquettes_uniform_active G hGc (NeZero.pos N) L hL
  obtain ⟨d₁, hd₁, hRaise⟩ := Qat_norm_le_of_plaquettes_uniform_active G hGc L hL
  let cap := c4 * (L : ℝ)^(-2 : ℤ)
  let cf := min (min d₀ d₁) cap
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hcap : 0 < cap := mul_pos hc4 (zpow_pos hLpos _)
  refine ⟨cf, C3, lt_min (lt_min hd₀ hd₁) hcap, min_le_right _ _, hC3, ?_⟩
  intro S hSL hn hRM U hU εp hεp hεf hP
  have hε₀ : εp ≤ d₀ := hεf.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε₁ : εp ≤ d₁ := hεf.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hRM' : 2 * S.L ≤ S.R * S.L ^ S.mM := by omega
  have hCQ₀ : 0 ≤ CQ := by linarith only [hCQ]
  have hEntry0 := hSame S hSL hRM hn U hU hεp hε₀ hP
  have hQ (A : Form1 N (SequenceAverages.N0 S)) (q : ℕ × Site (SequenceAverages.N0 S) × Fin 4)
      (hq : q ∈ QB S) :
      ‖Qat S U A q‖ ≤ CQ * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ *
        ∑ e ∈ Bq S q.1 q.2.1 q.2.2, ‖A e.2 e.1‖ := by
    refine (hRaise S hSL hRM hn U hU hεp hε₁ hP A q hq).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCQ (by positivity))
      (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hW1 := raisingError_weighted_bound_active S hn U hU hCQ₀ hQ
  have hW0 := sameScaleError_weighted_bound_active S hRM' hn U hC3 hεp hEntry0
  refine ⟨?_, averagedField_decomposition_active S hRM' hn U, ?_, raisingError_sq_zero_active S hRM hn U, ?_, ?_, ?_, ?_⟩
  · intro ν hν
    exact (field_dirichlet S hG Set.univ (Set.subset_univ _) U hU ν
      (by simp [retainedLayerBonds]) hν).1
  · intro b c Z
    refine ⟨fun hs => raisingEntry_apply_of_next S U b c hs Z, ?_, ?_⟩
    · intro hs
      rw [sameScaleEntry_apply, ite_eq_left hs, sub_add_cancel]
    · intro hne hnext
      by_contra hz
      rcases averagedBump_support_active S hRM' hn U b c Z hz with h | h
      · exact hne h.1
      · exact hnext h.1
  · intro c
    exact ⟨raisingColumn_card_active S hn U c, sameScaleColumn_card_active S hRM' hn U c⟩
  · intro b c h
    have hs : c.scale + 1 = b.scale := by
      by_contra hs
      exact h (by simp [raisingEntry, hs])
    refine ⟨?_, ?_⟩
    · change sp S.L S.k b.scale = _
      rw [← hs, SeqDom.sp_succ]
      rfl
    · intro Z
      rw [raisingEntry_apply_of_next S U b c hs]
      simpa only [show (-4 : ℤ) = -(4 : ℤ) by norm_num, zpow_neg, zpow_ofNat] using
        raisingEntry_bound S U hU hCQ₀ hQ b c hs Z
  · intro b c h
    have hs : c.scale = b.scale := by
      by_contra hs
      have he : c ≠ b := fun he => hs (congrArg LBond.scale he)
      exact h (by simp [sameScaleEntry, hs, he])
    refine ⟨congrArg (sp S.L S.k) hs.symm, ?_⟩
    intro Z
    have hb : 0 < b.scale := Nat.pos_of_ne_zero fun hz => h (sameScaleEntry_scale_zero S U b c hz)
    exact (hEntry0 b c hb hs Z).trans_eq (by ring)
  · intro ν
    let v : LBond S → Mat := fun c => ((c.ac⁻¹ : ℝ) : ℂ) • ν c
    refine ⟨?_, ?_⟩
    · rw [functionField_norm_conjugate]
      exact (hW1 v).trans_eq (by rw [show Real.sqrt (∑ c, c.ac^2 * hs2 (v c)) =
        functionFieldL2 ν from functionField_norm_unscale ν]; rfl)
    · rw [← conjugateLayerError_sameScale U ν, functionField_norm_conjugate]
      exact (hW0 v).trans_eq (by rw [show Real.sqrt (∑ c, c.ac^2 * hs2 (v c)) =
        functionFieldL2 ν from functionField_norm_unscale ν]; rfl)


/-- The function-field lemma at a uniform plaquette threshold, for
every torus in the manuscript's range. -/
theorem retained_function_field (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (L : ℕ) (hL : 3 ≤ L) {c4 CQ : ℝ} (hc4 : 0 < c4) (hCQ : 3 ≤ CQ) :
    RetainedFunctionFieldTheorem G L c4 CQ := by
  obtain ⟨cf, C3, hcf, hcap, hC3, h⟩ :=
    retained_function_field_with_average_size G hGc hG L hL hc4 hCQ
  refine ⟨cf, C3, hcf, hcap, hC3, fun S hSL => h S hSL fun l hl => ?_⟩
  unfold MultiscaleAverages.nn
  rw [← L_eq S]
  have hL' := L_eq S
  have hL₃ := S.three_le_L
  have hsize : 2 * S.L ≤ S.L ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  have hpow := Nat.pow_le_pow_right S.Lpos
    (show 2 ≤ S.mT + (S.k - l) by have := S.one_le_mT; omega)
  exact (show 4 * hS S + 4 ≤ 2 * (2 * S.L) by omega).trans
    (Nat.mul_le_mul_left 2 (hsize.trans hpow))

end

end CoreLean.BlockFormDirichlet.LayerBump
