module

public import CoreLean.RetainedCriticalCurrentFlux
public import CoreLean.ConcreteAverageWeighted

@[expose] public section

/-! The physical one-bond test for the critical-current estimate. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
  BlockFormDirichlet LayerBump ConcretePairing PairConcrete SFBounds
  LatticePaths BlockHolonomies RegularAverages WalkLocal
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "a" => a0 S
local notation "logUnit" => (fun W : Matˣ => LogM (W : Mat))
local notation "Q[" U "]" => Qseq S (fun _ => True) logUnit U

/-- The masked curvature divergence of a real gauge field is Lie-valued. -/
theorem supportCurrent_mem_lie (hG : G.LieInput) (W : Set Fine)
    (U : Cfg) (hU : LatticeKappa.IsGField G U) (i : Fin 4) (x : Fine) :
    supportCurrent S hG W U i x ∈ G.lie := by
  classical
  have hCurv (μ ν : Fin 4) (y : Fine) : supportCurvature S hG W U μ ν y ∈ G.lie := by
    by_cases hy : PlaqIn W μ ν y
    · simp only [supportCurvature, ite_eq_left hy, curv]
      apply retained_lie_of_hermitian
      · exact (G.lieCSubmodule hG).smul_mem _ (proj_mem hG _)
      · rw [Matrix.conjTranspose_smul, ← proj_conjTranspose,
          imW_herm (CoreLean.plaq_mem_unitary (fun κ z => G.unitary _ (hU κ z)) μ ν y)]
        simp [aC]
    · simpa [supportCurvature, hy] using G.zero_mem_lie
  have hterm (ν : Fin 4) :
      (if ν ≠ i then Dbw (aC S) U ν (supportCurvature S hG W U ν i) x else 0) ∈ G.lie := by
    by_cases hν : ν ≠ i
    · rw [if_pos hν, Dbw, aC, ← Complex.ofReal_inv, sub_eq_add_neg]
      exact G.smul_mem_lie (hG.add_mem _ (GaugeGroup.Ad_mem_lie (hU.val_mem _)
        (hCurv ν i _)) _ (G.neg_mem_lie (hCurv ν i _))) _
    · simpa [hν] using G.zero_mem_lie
  change (∑ ν, if ν ≠ i then Dbw (aC S) U ν (supportCurvature S hG W U ν i) x else 0) ∈ G.lie
  have hs (T : Finset (Fin 4)) :
      (∑ ν ∈ T, if ν ≠ i then Dbw (aC S) U ν (supportCurvature S hG W U ν i) x else 0) ∈
        G.lie := by
    induction T using Finset.induction_on with
    | empty => simpa using G.zero_mem_lie
    | insert ν T hν ih =>
      rw [Finset.sum_insert hν]
      exact hG.add_mem _ (hterm ν) _ ih
  exact hs Finset.univ

open scoped Classical in
-- A physical one-bond probe meets at most 24 actual averaging boxes.
private theorem current_single_layer_bound (D : Set (LBond S)) (U : Cfg)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) {K : ℝ} (hK : 0 ≤ K)
    (hRow : ∀ (A : Forms) (c : LBond S), c ∈ D →
      ‖Q[U] A c‖ ≤ K * (((S.L : ℝ) ^ c.scale) ^ 4)⁻¹ *
        ∑ b ∈ layerAverageSupport S c, ‖A b.2 b.1‖)
    {j : ℕ} (i : Fin 4) (x : Fine) (hx : x ∈ S.toDomSeq.Ω j) (Z : Mat) :
    sp S.L S.k j ^ 3 *
        currentDataNorm (fun c => if c ∈ D then Q[U] (sgl S i x Z) c else 0) ≤
      24 * (S.L : ℝ)^3 * a ^ 4 * K * ‖Z‖ := by
  classical
  let T := layerAveragesThrough S x i
  let aj := sp S.L S.k j
  let B := sgl S i x Z
  let C := (S.L : ℝ)^3 * a^4 * K * ‖Z‖
  have haj : 0 < aj := Lattices.sp_pos S.Lpos _
  have ha : 0 < a := a0_pos S
  have hL : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hB (b : Fine × Fin 4) :
      ‖B b.2 b.1‖ = if b = (x, i) then ‖Z‖ else 0 := by
    obtain ⟨y, μ⟩ := b
    by_cases hμ : μ = i <;> by_cases hy : y = x <;> simp [B, sgl, hμ, hy]
  have hProbe (c : LBond S) (hc : c ∈ D) :
      ‖Q[U] B c‖ ≤ K * (((S.L : ℝ) ^ c.scale) ^ 4)⁻¹ *
        (if c ∈ T then ‖Z‖ else 0) := by
    simpa only [hB, Finset.sum_ite_eq', T, layerAveragesThrough, Finset.mem_filter,
      Finset.mem_univ, true_and] using hRow B c hc
  have hTerm (c : LBond S) (hc : c ∈ T) :
      aj ^ 3 * (c.ac * ‖if c ∈ D then Q[U] B c else 0‖) ≤ C := by
    by_cases hd : c ∈ D
    · rw [if_pos hd]
      have hmem := (Finset.mem_filter.mp hc).2
      have hsc := (card_QB_bond S hRM (x, i)).2 (rowIndex S c) (rowIndex_mem S c) hmem
      have hsc' : j ≤ S.toDomSeq.sc x := ((S.toDomSeq).mem_iff x j).mp hx
      have hScale : aj ≤ (S.L : ℝ) * c.ac := by
        have hle : j ≤ c.scale + 1 := hsc'.trans hsc
        have hs := S.sp_mono hle
        rw [SeqDom.sp_succ] at hs
        exact hs
      have hQ := hProbe c hd
      rw [if_pos hc] at hQ
      calc
        _ ≤ ((S.L : ℝ) * c.ac)^3 *
            (c.ac * (K * (((S.L : ℝ)^c.scale)^4)⁻¹ * ‖Z‖)) := by
          exact mul_le_mul (pow_le_pow_left₀ haj.le hScale 3)
            (mul_le_mul_of_nonneg_left hQ c.ac_pos.le)
            (mul_nonneg c.ac_pos.le (norm_nonneg _))
            (pow_nonneg (mul_nonneg hL.le c.ac_pos.le) _)
        _ = C := by
          have hca : c.ac = (S.L : ℝ)^c.scale * a := rfl
          unfold C
          rw [hca]
          field_simp [(pow_pos hL c.scale).ne']
    · simp [hd, hC]
  have hzero (c : LBond S) (hc : c ∉ T) :
      aj ^ 3 * (c.ac * ‖if c ∈ D then Q[U] B c else 0‖) = 0 := by
    by_cases hd : c ∈ D
    · have hQ := hProbe c hd
      rw [if_neg hc, mul_zero] at hQ
      rw [if_pos hd, le_antisymm hQ (norm_nonneg _), mul_zero, mul_zero]
    · simp [hd]
  unfold currentDataNorm
  rw [Finset.mul_sum]
  calc
    _ = ∑ c ∈ T, aj ^ 3 * (c.ac * ‖if c ∈ D then Q[U] B c else 0‖) := by
      symm
      exact Finset.sum_subset (Finset.filter_subset _ _) fun c _ hc => hzero c hc
    _ ≤ ∑ _ ∈ T, C := Finset.sum_le_sum hTerm
    _ ≤ 24 * C := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast layerAveragesThrough_card_le S hRM x i) hC
    _ = _ := by unfold C; ring

/-- A one-bond probe selects its trace pairing at the physical fine spacing. -/
theorem current_single_pair (A : Forms) (i : Fin 4) (x : Fine) (Z : Mat) :
    pairForm1 (aC S) (sgl S i x Z) A = (aC S)^4 * ntr (Z * A i x) := by
  classical
  rw [pairForm1_apply', Finset.sum_eq_single i]
  · rw [wpair_apply, Finset.sum_eq_single x]
    · simp [sgl]
    · intro z _ hz
      simp [sgl, hz, ntr]
    · simp
  · intro j _ hj
    simp [wpair_apply, sgl, hj, ntr]
  · simp

-- Compare the one-bond variation with the actual transported test field.
/-- Criticality gives the current bound once the retained averaging rows and
their actual transported tests have the local estimates. -/
theorem supportCurrent_bound_of_local_tests (hG : G.LieInput) (W : Set Fine) (U : Cfg)
    (hW : CriticalCurrentSupport S W U) (hU : LatticeKappa.IsGField G U)
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (hn : ∀ l, l < S.k → 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    {εp K K₀ K₁ : ℝ} (hεp : 0 ≤ εp) (hK : 0 ≤ K) (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁)
    (hP : ∀ j ≤ S.k, PlaqBoundHS U (W ∩ S.toDomSeq.Ω j)
      (εp * (a / sp S.L S.k j) ^ 2))
    (hQ : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) →
      ∀ b ∈ retainedLayerBonds S (S.ef '' W), Q[U] A b ∈ G.lie)
    (hRow : ∀ (A : Forms) (c : LBond S), c ∈ retainedLayerBonds S (S.ef '' W) →
      ‖Q[U] A c‖ ≤ K * (((S.L : ℝ) ^ c.scale) ^ 4)⁻¹ *
        ∑ b ∈ layerAverageSupport S c, ‖A b.2 b.1‖)
    (hE₀ : ∀ b ∈ retainedLayerBonds S (S.ef '' W),
      ∀ c ∈ retainedLayerBonds S (S.ef '' W), ∀ Z : Mat,
      ‖sameScaleEntry S U b c Z‖ ≤ K₀ * ‖Z‖)
    (hE₁ : ∀ b ∈ retainedLayerBonds S (S.ef '' W),
      ∀ c ∈ retainedLayerBonds S (S.ef '' W), ∀ Z : Mat,
      ‖raisingEntry S U b c Z‖ ≤ K₁ * ‖Z‖)
    (hsmall : (8 * K₀) * (1 + 8 * (S.L : ℝ) * K₁) ≤ 1 / 2)
    (hGrad : ∀ c ∈ retainedLayerBonds S (S.ef '' W), ∀ i κ x,
      PlaqIn W κ i x → ∀ Z : Mat,
      hs (gradientTerm S U c i κ x Z) ≤ 2 * 1280 * c.ac⁻¹ * ‖Z‖)
    (hcrit : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) →
      (∀ i x, x ∉ bondsOf W i → A i x = 0) →
      (∀ c ∈ retainedLayerBonds S (S.ef '' W), Q[U] A c = 0) →
      pairForm1 (aC S) A (supportCurrent S hG W U) = 0)
    (j : ℕ) (i : Fin 4) (x : Fine) (hx : x ∈ bondsOf (W ∩ S.toDomSeq.Ω j) i) :
    ‖supportCurrent S hG W U i x‖ ≤
      ((N : ℝ) * (64 * 1280 * (S.L : ℝ)^2) *
        (2 * (1 + 8 * (S.L : ℝ) * K₁)) * (24 * (S.L : ℝ)^3 * K)) *
        εp / sp S.L S.k j ^ 3 := by
  classical
  let D := retainedLayerBonds S (S.ef '' W)
  let J := supportCurrent S hG W U
  let Z := J i x
  let B := sgl S i x Z
  let ξ : LBond S → Mat := fun c => if c ∈ D then Q[U] B c else 0
  let aj := sp S.L S.k j
  let C₁ := 2 * (1 + 8 * (S.L : ℝ) * K₁)
  let C₂ := 64 * 1280 * (S.L : ℝ)^2
  let C₃ := 24 * (S.L : ℝ)^3 * K
  let C : ℝ := (N : ℝ) * C₂ * C₁ * C₃
  have ha : 0 < a := a0_pos S
  have haj : 0 < aj := Lattices.sp_pos S.Lpos _
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  have hZ : Z ∈ G.lie := supportCurrent_mem_lie hG W U hU i x
  have hB (μ : Fin 4) (y : Fine) : B μ y ∈ G.lie := by
    by_cases hμ : μ = i <;> by_cases hy : y = x <;> simp [B, sgl, hμ, hy, hZ, G.zero_mem_lie]
  have hBW (μ : Fin 4) (y : Fine) (hyW : y ∉ bondsOf W μ) : B μ y = 0 := by
    by_cases hμ : μ = i <;> by_cases hy : y = x
    · subst μ; subst y
      exact (hyW ⟨hx.1.1, hx.2.1⟩).elim
    all_goals simp [B, sgl, hμ, hy]
  have hξ (c : LBond S) : ξ c ∈ G.lie := by
    by_cases h : c ∈ D
    · simpa [ξ, h] using hQ B hB c h
    · simpa [ξ, h] using G.zero_mem_lie
  have hξD (c : LBond S) (hc : c ∉ D) : ξ c = 0 := by simp [ξ, hc]
  obtain ⟨v, hv, hvD, hvQ, hvN⟩ := criticalCurrent_test_preimage S hG D U hU hRM hn
    hQ hK₀ hK₁ hE₀ hE₁ hsmall ξ hξ hξD
  let f := field S U v
  have hf (μ : Fin 4) (y : Fine) : f μ y ∈ G.lie :=
    (field_dirichlet S hG Set.univ (Set.subset_univ _) U hU v
      (by simp [retainedLayerBonds]) hv).1 μ y
  have hfW (μ : Fin 4) (y : Fine) (hy : y ∉ bondsOf W μ) : f μ y = 0 := by
    change (∑ c, singleBump S U c (v c) μ y) = 0
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : c ∈ D
    · exact (hW c hc).2.2 (v c) μ y hy
    · simp [singleBump, hvD c hc, Ad]
  have hQeq (c : LBond S) (hc : c ∈ D) : Q[U] (B - f) c = 0 := by
    rw [map_sub, Pi.sub_apply, hvQ c hc, show ξ c = Q[U] B c by simp [ξ, hc], sub_self]
  have hEq : pairForm1 (aC S) B J = pairForm1 (aC S) f J := by
    have he := hcrit (B - f)
      (fun μ y => hG.add_mem _ (hB μ y) _ (G.neg_mem_lie (hf μ y)))
      (fun μ y hy => by simp [hBW μ y hy, hfW μ y hy]) hQeq
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at he
    exact he
  have hFlux := supportCurrent_pair_of_gradient hG W U hU hRM hεp hP v
    (fun c μ κ y hy => by
      by_cases hc : c ∈ D
      · exact hGrad c hc μ κ y hy (v c)
      · simp [gradientTerm, hvD c hc, Ad, Dfw, CoreLean.SupportCont.hs_zero])
  have hR := current_single_layer_bound D U (by omega) hK hRow i x hx.1.2 Z
  have hR' : aj ^ 3 * currentDataNorm ξ ≤ C₃ * a ^ 4 * ‖Z‖ := by
    calc
      _ ≤ 24 * (S.L : ℝ)^3 * a ^ 4 * K * ‖Z‖ := hR
      _ = _ := by dsimp only [C₃]; ring
  have hPair : ‖pairForm1 (aC S) B J‖ = a^4 * hs Z ^ 2 := by
    rw [current_single_pair]
    change ‖(aC S)^4 * ntr (Z * Z)‖ = _
    have hs := ntr_self_eq Z
    rw [hZ.1, ← hs_sq] at hs
    rw [hs, norm_mul, norm_pow, aC, Complex.norm_of_nonneg ha.le,
      Complex.norm_of_nonneg (sq_nonneg _)]
  have hTest : aj ^ 3 * (a ^ 4 * hs Z ^ 2) ≤ C₂ * εp * C₁ * (C₃ * a ^ 4 * ‖Z‖) := by
    calc
      _ = aj ^ 3 * ‖pairForm1 (aC S) B J‖ := by rw [hPair]
      _ = aj ^ 3 * ‖pairForm1 (aC S) f J‖ := by rw [hEq]
      _ ≤ aj ^ 3 * (C₂ * εp * currentDataNorm v) :=
        mul_le_mul_of_nonneg_left hFlux (by positivity)
      _ ≤ aj ^ 3 * (C₂ * εp * (C₁ * currentDataNorm ξ)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvN (by positivity)) (by positivity)
      _ = (C₂ * εp * C₁) * (aj ^ 3 * currentDataNorm ξ) := by ring
      _ ≤ (C₂ * εp * C₁) * (C₃ * a ^ 4 * ‖Z‖) :=
        mul_le_mul_of_nonneg_left hR' (by positivity)
      _ = _ := by ring
  have hOp := pow_le_pow_left₀ (norm_nonneg Z) (opNorm_le_sqrt_mul_hs Z) 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)] at hOp
  have hEstimate : aj ^ 3 * ‖Z‖ ^ 2 ≤ C * εp * ‖Z‖ := by
    apply le_of_mul_le_mul_left _ (pow_pos ha 4)
    calc
      _ ≤ a ^ 4 * (aj ^ 3 * ((N : ℝ) * hs Z ^ 2)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hOp (by positivity)) (by positivity)
      _ = (N : ℝ) * (aj ^ 3 * (a ^ 4 * hs Z ^ 2)) := by ring
      _ ≤ (N : ℝ) * (C₂ * εp * C₁ * (C₃ * a ^ 4 * ‖Z‖)) :=
        mul_le_mul_of_nonneg_left hTest (Nat.cast_nonneg _)
      _ = a ^ 4 * (C * εp * ‖Z‖) := by unfold C; ring
  change ‖Z‖ ≤ C * εp / aj^3
  by_cases hz : ‖Z‖ = 0
  · rw [hz]
    positivity
  · apply (le_div_iff₀ (pow_pos haj 3)).2
    apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg Z) (Ne.symm hz))
    linear_combination hEstimate

end

end CoreLean.RetainedVariational
