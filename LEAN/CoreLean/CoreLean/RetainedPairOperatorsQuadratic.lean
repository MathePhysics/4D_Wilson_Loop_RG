import CoreLean.RetainedPairOperatorsStatement
import CoreLean.RetainedAverageWeightedBounds
import CoreLean.RetainedLandauDivergenceInverse

/-! The local and weighted bounds on the physical quadratic correction. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SmallFieldBlocks SFBounds
  BlockFormDirichlet BlockFormDirichlet.LayerBump PairConcrete ConcretePairing
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Layer" => LBond S
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

/-- The second average kernel on a one-bond probe, with the analytic
regularity needed for its physical bilinear pairing. -/
structure RetainedPairQuadraticProbe (V : Config N (SequenceAverages.N0 S)) (C_Q : ℝ) : Prop where
  regularity : ∀ c, ContDiffAt ℂ 2 (remMap S (fun _ => True) logM V c) 0
  bound : ∀ (A : Forms) (i : Fin 4) (x : Fine) (Z : Mat) (c : Layer) (m : ℝ), 0 ≤ m →
    (∀ b ∈ layerAverageSupport S c, ‖A b.2 b.1‖ ≤ m) →
    ‖C2 S (fun _ => True) logM V (sgl S i x Z) A c‖ ≤
      if (x,i) ∈ layerAverageSupport S c then
        C_Q * c.ac * (a0 S ^ 4 / c.ac ^ 4) * ‖Z‖ * m else 0

/-- The exact two estimates of clause (iv) on the actual quadratic
operator, with the coefficient from the manuscript's proof. -/
def RetainedPairQuadraticExactAt {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set Torus) (V : Config N (SequenceAverages.N0 S)) (J : Forms) : Prop :=
  ∀ {δ₀ C_Q C_m γ : ℝ}, 0 ≤ δ₀ → 0 ≤ C_Q → 0 ≤ C_m → 0 ≤ γ →
    4 * (S.L : ℝ) ≤ RM → RetainedPairQuadraticProbe V C_Q →
    (∀ c ∉ retainedLayerBonds S ΩD, dirichletHpiTransposeCurrent hG ΩD V J c = 0) →
    (∀ c : retainedLayerBonds S ΩD, c.val.ac ^ 3 *
      ‖dirichletHpiTransposeCurrent hG ΩD V J c.val‖ ≤ C_m * γ) →
    RetainedPairQuadraticBounds ΩD (dirichletDelta2 hG ΩD V J) δ₀
      (32 * (N : ℝ) * C_Q * C_m) γ

set_option maxHeartbeats 1400000 in
private theorem retained_pair_quadratic_from_row_bounds {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set Torus) (V : Config N (SequenceAverages.N0 S)) (J A : Forms)
    {C_Q : ℝ} (hCQ : 0 ≤ C_Q) (hProbe : RetainedPairQuadraticProbe V C_Q)
    (hZero : ∀ c ∉ retainedLayerBonds S ΩD, dirichletHpiTransposeCurrent hG ΩD V J c = 0)
    (hRM : 2 * (S.L : ℝ) ≤ RM) (i : Fin 4) (x : Fine)
    {w T : ℝ} (hw : 0 ≤ w) (hT : 0 ≤ T)
    (hRow : ∀ c : retainedLayerBonds S ΩD, (x,i) ∈ layerAverageSupport S c.val →
      ∃ m : ℝ, 0 ≤ m ∧ (∀ b ∈ layerAverageSupport S c.val, ‖A b.2 b.1‖ ≤ m) ∧
        w * (c.val.ac * ‖dirichletHpiTransposeCurrent hG ΩD V J c.val‖) * m ≤ T) :
    w * ‖dirichletDelta2 hG ΩD V J A i x‖ ≤ 32 * (N : ℝ) * C_Q * T := by
  let μ := dirichletHpiTransposeCurrent hG ΩD V J
  let Q₂ := C2 S (fun _ => True) logM V
  let Δ := dirichletDelta2 hG ΩD V J
  refine (layer_quadratic_bound_from_count S Q₂ Δ μ
    (dirichletDelta2_pair hG ΩD V J hProbe.regularity) A i x
    (retainedAverage_support_card hRM x i) hw (mul_nonneg hCQ hT) ?_).trans_eq (by
      push_cast
      ring)
  intro Z c
  let Y := Q₂ (sgl S i x Z) A c
  change w * ‖((c.ac ^ 4 : ℝ) : ℂ) * ntr (μ c * Y)‖ ≤ _
  by_cases hb : (x,i) ∈ layerAverageSupport S c
  · rw [ite_eq_left hb]
    by_cases hc : c ∈ retainedLayerBonds S ΩD
    · obtain ⟨m, hm, hA, hTrow⟩ := hRow ⟨c,hc⟩ hb
      have hY := hProbe.bound A i x Z c m hm hA
      rw [ite_eq_left hb] at hY
      have hTrace : ‖ntr (μ c * Y)‖ ≤ ‖μ c‖ * ‖Y‖ :=
        (norm_ntr_mul_le _ _).trans
          (mul_le_mul (hs_le_opNorm (NeZero.pos N) _) (hs_le_opNorm (NeZero.pos N) _)
            (hs_nonneg _) (norm_nonneg _))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg c.ac_pos.le _)]
      calc
        _ ≤ w * (c.ac ^ 4 * (‖μ c‖ * ‖Y‖)) := by
          gcongr
        _ ≤ w * (c.ac ^ 4 * (‖μ c‖ *
            (C_Q * c.ac * (a0 S ^ 4 / c.ac ^ 4) * ‖Z‖ * m))) := by
          gcongr
        _ = (a0 S ^ 4 * C_Q * ‖Z‖) * (w * (c.ac * ‖μ c‖) * m) := by
          field_simp [c.ac_pos.ne']
        _ ≤ (a0 S ^ 4 * C_Q * ‖Z‖) * T :=
          mul_le_mul_of_nonneg_left hTrow (by positivity)
        _ = _ := by ring
    · have hμ : μ c = 0 := hZero c hc
      simp only [hμ, zero_mul, ntr, Matrix.trace_zero, mul_zero, norm_zero]
      positivity
  · let m := ∑ b ∈ layerAverageSupport S c, ‖A b.2 b.1‖
    have hm : 0 ≤ m := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hmA (b : Fine × Fin 4) (hb' : b ∈ layerAverageSupport S c) : ‖A b.2 b.1‖ ≤ m :=
      Finset.single_le_sum (fun e _ => norm_nonneg (A e.2 e.1)) hb'
    have hrow := hProbe.bound A i x Z c m hm hmA
    rw [ite_eq_right hb] at hrow ⊢
    change ‖Y‖ ≤ 0 at hrow
    rw [norm_le_zero_iff.mp hrow]
    simp [ntr]

set_option maxHeartbeats 1700000 in
/-- Clause (iv) for the actual Dirichlet quadratic correction. -/
theorem retained_pair_quadratic_of_probe {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set Torus) (V : Config N (SequenceAverages.N0 S)) (J : Forms) :
    RetainedPairQuadraticExactAt hG ΩD V J := by
  intro δ₀ C_Q C_m γ hδ hCQ hCm hγ hRM hProbe hZero hCurrent
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hRM₂ : 2 * (S.L : ℝ) ≤ RM := by linarith
  let μ := dirichletHpiTransposeCurrent hG ΩD V J
  let Δ := dirichletDelta2 hG ΩD V J
  change RetainedPairQuadraticBounds ΩD Δ δ₀ (32 * (N : ℝ) * C_Q * C_m) γ
  constructor
  · intro A i x M hM hA
    let a := vectorBlockSpacing S x
    have ha : 0 < a := vectorBlockSpacing_pos S x
    have hBound := retained_pair_quadratic_from_row_bounds hG ΩD V J A hCQ hProbe hZero hRM₂ i x
      (w := a ^ 2) (T := C_m * γ * M) (sq_nonneg _) (by positivity) (fun c hc => by
        refine ⟨M, hM, hA c hc, ?_⟩
        have hSc := (retainedAverage_support_scales hRM₂ c.val hc).1
        have hSpacing : a ≤ c.val.ac := by
          have hAc : c.val.ac = a0 S * (S.L : ℝ) ^ c.val.scale := by
            unfold LBond.ac LBond.scale sp
            ring
          rw [hAc]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hSc) (a0_pos S).le
        have hCount (c : retainedLayerBonds S ΩD) : c.val.ac ^ 3 * ‖μ c.val‖ ≤ C_m * γ :=
          hCurrent c
        calc
          _ ≤ (c.val.ac ^ 2 * (c.val.ac * ‖μ c.val‖)) * M :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ ha.le hSpacing 2)
              (mul_nonneg c.val.ac_pos.le (norm_nonneg _))) hM
          _ = (c.val.ac ^ 3 * ‖μ c.val‖) * M := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (hCount c) hM)
    calc
      _ ≤ (32 * (N : ℝ) * C_Q * (C_m * γ * M)) / a ^ 2 := by
        apply (le_div_iff₀ (pow_pos ha _)).2
        rw [mul_comm ‖Δ A i x‖]
        exact hBound
      _ = _ := by rw [div_eq_mul_inv, ← inv_pow]; ring
  · intro weight hWeight A
    have hw : RetainedAverageWeight S δ₀ weight := hWeight
    apply landauValueNorm_le
    intro i x
    let M := landauValueNorm weight (-1) A
    let E := retainedAverageWeightLoss S δ₀
    let w := retainedAverageFineWeight S weight (-3) x
    let W (c : Layer) := retainedAverageLayerWeight S weight (-1) c
    have hE : 0 ≤ E := by dsimp only [E, retainedAverageWeightLoss]; positivity
    have hA (i : Fin 4) (x : Fine) : retainedAverageFineWeight S weight (-1) x * ‖A i x‖ ≤ M :=
      landauValue_sample_le weight (-1) A i x
    have hM : 0 ≤ M := (mul_nonneg
      (mul_nonneg (hw.1 _).le (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _))
      (norm_nonneg _)).trans (hA i x)
    have hW (c : Layer) : 0 < W c :=
      mul_pos (hw.1 _) (Real.rpow_pos_of_pos c.ac_pos _)
    have hw₀ : 0 ≤ w :=
      mul_nonneg (hw.1 _).le (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _)
    refine (retained_pair_quadratic_from_row_bounds hG ΩD V J A hCQ hProbe hZero hRM₂ i x
      (w := w) (T := E ^ 2 * C_m * γ * M) hw₀ (by positivity) ?_).trans_eq (by
        dsimp only [E, M]
        ring)
    intro c hc
    let m := E * M / W c.val
    have hm : 0 ≤ m := div_nonneg (mul_nonneg hE hM) (hW c.val).le
    refine ⟨m, hm, fun b hb => ?_, ?_⟩
    · apply (le_div_iff₀ (hW c.val)).2
      have hFit := (retainedAverage_weight_comparison hδ hRM hw
        (by norm_num : |(-1 : ℝ)| ≤ 3) c.val b hb).2
      calc
        _ ≤ ‖A b.2 b.1‖ * (E * retainedAverageFineWeight S weight (-1) b.1) :=
          mul_le_mul_of_nonneg_left hFit (norm_nonneg _)
        _ = E * (retainedAverageFineWeight S weight (-1) b.1 * ‖A b.2 b.1‖) := by ring
        _ ≤ E * M := mul_le_mul_of_nonneg_left (hA b.2 b.1) hE
    · have hFit := (retainedAverage_weight_comparison hδ hRM hw
        (by norm_num : |(-3 : ℝ)| ≤ 3) c.val (x,i) hc).1
      have hOrder : retainedAverageLayerWeight S weight (-3) c.val = c.val.ac ^ 2 * W c.val := by
        dsimp only [W, retainedAverageLayerWeight]
        rw [neg_neg, neg_neg, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_one]
        ring
      rw [hOrder] at hFit
      have hScaled : w * (c.val.ac * ‖μ c.val‖) ≤ W c.val * (E * (C_m * γ)) := by
        calc
          _ ≤ (E * (c.val.ac ^ 2 * W c.val)) * (c.val.ac * ‖μ c.val‖) :=
            mul_le_mul_of_nonneg_right hFit (mul_nonneg c.val.ac_pos.le (norm_nonneg _))
          _ = (W c.val * E) * (c.val.ac ^ 3 * ‖μ c.val‖) := by ring
          _ ≤ (W c.val * E) * (C_m * γ) :=
            mul_le_mul_of_nonneg_left (hCurrent c) (mul_nonneg (hW c.val).le hE)
          _ = _ := by ring
      exact (mul_le_mul_of_nonneg_right hScaled hm).trans_eq (by
        dsimp only [m]
        field_simp [(hW c.val).ne'])

/-- Every retained layer sample is bounded by the physical supremum
norm of the transposed current. -/
theorem retained_pair_layer_current_sample_le
    (ΩD : Set Torus) (ν : Layer → Mat) (c : retainedLayerBonds S ΩD) :
    c.val.ac ^ 3 * ‖ν c.val‖ ≤ retainedPairLayerCurrentNorm ΩD ν :=
  le_csSup (Set.finite_range fun p : retainedLayerBonds S ΩD =>
    p.val.ac ^ 3 * ‖ν p.val‖).bddAbove ⟨c,rfl⟩

/-- Clause (iv) stated using the current supremum from clause (iii). -/
theorem retained_pair_quadratic_of_current_norm {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set Torus) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    {δ₀ C_Q C_m γ : ℝ} (hδ : 0 ≤ δ₀) (hCQ : 0 ≤ C_Q) (hCm : 0 ≤ C_m) (hγ : 0 ≤ γ)
    (hRM : 4 * (S.L : ℝ) ≤ RM) (hProbe : RetainedPairQuadraticProbe V C_Q)
    (hZero : ∀ c ∉ retainedLayerBonds S ΩD, dirichletHpiTransposeCurrent hG ΩD V J c = 0)
    (hCurrent : retainedPairLayerCurrentNorm ΩD (dirichletHpiTransposeCurrent hG ΩD V J) ≤
      C_m * γ) :
    RetainedPairQuadraticBounds ΩD (dirichletDelta2 hG ΩD V J) δ₀
      (32 * (N : ℝ) * C_Q * C_m) γ :=
  retained_pair_quadratic_of_probe hG ΩD V J hδ hCQ hCm hγ hRM hProbe hZero
    (fun c => (retained_pair_layer_current_sample_le ΩD _ c).trans hCurrent)

set_option maxHeartbeats 900000 in
/-- The actual quadratic kernel and its regularity from the small
relative-average charts, with one constant for the two average kernels. -/
theorem retained_pair_quadratic_probe_of_small_level_data (h : ℕ) (hh : 1 ≤ h) :
    ∃ e₀ C_Q : ℝ, 0 < e₀ ∧ 2 ≤ C_Q ∧ ∀ (S : SeqDom), hS S = h →
      ∀ (V : Config N (SequenceAverages.N0 S)),
        (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
        ∀ {e : ℝ}, 0 ≤ e → e ≤ e₀ → (∀ c : LBond S, LayerAverageLevelData S V c e) →
        RetainedPairQuadraticProbe V C_Q := by
  obtain ⟨e₀, K, he₀, hK, hProbe⟩ :=
    C2_single_le_of_small_level_data_uniform (N := N) h hh
  refine ⟨e₀, max 2 K, he₀, le_max_left _ _, ?_⟩
  intro S hSeq V hn e he he₀' hData
  have hRow (c : LBond S) := hProbe S hSeq V c hn he he₀' (hData c)
  refine ⟨fun c => (hRow c).1, fun A i x Z c m hm hA => ?_⟩
  refine ((hRow c).2 A i x Z m hm hA).trans ?_
  split_ifs
  · have hKQ : K ≤ max 2 K := le_max_right _ _
    have ha : 0 ≤ c.ac := c.ac_pos.le
    gcongr
  · exact le_rfl

end

end CoreLean.WalkLocal