module

public import CoreLean.RetainedAverageWeightedKernel
public import CoreLean.PairDirichletLevelData

@[expose] public section

/-! Local analytic inputs for the actual physical layer averages. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SmallFieldBlocks SFBounds
  MultiscaleAverages RelativeAverage RegularAverages AxialStraightLattice ConcretePairing
  BlockFormDirichlet BlockFormDirichlet.LayerBump PairConcrete
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option hygiene false in
local notation "Fine" => Site (SequenceAverages.N0 S)
set_option hygiene false in
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
set_option hygiene false in
local notation "Layer" => LBond S
set_option hygiene false in
local notation "Nₗ" => nn (hS S) S.mT S.k
set_option hygiene false in
local notation "Q[" U "]" => Qseq S (fun _ => True) logM U

/-- Every active averaging step has a fine torus wide enough for its box. -/
theorem retainedAverage_active_level_size (S : SeqDom) :
    ∀ l < S.k, 4 * hS S + 4 ≤ Nₗ l := by
  intro l hl
  have hL := S.three_le_L
  have hm := S.one_le_mT
  have hLe := SequenceAverages.L_eq S
  unfold nn
  rw [← hLe]
  have h₂ : S.L ^ 2 ≤ S.L ^ (S.mT + (S.k - l)) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith
/-- The pointwise relative-average estimate, in physical units on an
actual layer row. The same small level data give the single-bond kernel
estimate through the row-sum bound already in the library. -/
theorem retainedAverage_local_of_level_data_active (h : ℕ) (hh : 1 ≤ h) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ (S : SeqDom), hS S = h →
      ∀ (U : Config N (SequenceAverages.N0 S))
        (hn : ∀ l < S.k, 4 * hS S + 4 ≤ Nₗ l) {e : ℝ}, 0 ≤ e → e ≤ e₀ →
      (∀ c : Layer, LayerAverageLevelData S U c e) →
      ∀ C_Q : ℝ, 2 ≤ C_Q → RetainedAverageLocalBounds S U C_Q := by
  obtain ⟨a, C, ha, hC, hSup⟩ := order_ii_active (N := N) h hh
  obtain ⟨b, hb, hRow⟩ := Qat_row_bound_of_small_level_data_active (N := N) h hh
  refine ⟨min a (min b (1 / (C + 1))), lt_min ha (lt_min hb (by positivity)), ?_⟩
  intro S hS' U hn e he he₀ hData C_Q hCQ
  subst h
  refine ⟨by linarith, ?_, fun A q hq => ?_⟩
  · intro A c M hM hA
    let j := c.scale
    let μ := c.val.2.2
    let base := layerChartBase S c
    let D := layerLineFirst S U A
    let d := hData c
    have hCe : C * e ≤ 1 := by
      have h := (le_div_iff₀ (by positivity : 0 < C + 1)).1
        (he₀.trans ((min_le_right _ _).trans (min_le_right _ _)))
      linarith
    have hBase₀ : base 0 = initialFine S c := baseOf_zero S (initialFine_inLat S c)
    have hD₀ (ν : Fin 4) (x : Fin 4 → ℤ) (hx : RB (hS S) j μ 0 x ν) :
        ‖D 0 ν (img (hS S) (base 0) 0 x)‖ ≤ a0 S * M := by
      have hq := rowIndex_mem S c
      rw [hBase₀, img_zero]
      have hb : (initialFine S c + fun σ => (x σ : ZMod (SequenceAverages.N0 S)), ν) ∈
          layerAverageSupport S c := by
        simp only [layerAverageSupport, Bq, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, true_and]
        refine ⟨region_Xc S hq _ hx.2.1, ?_⟩
        convert region_Xc S hq _ hx.2.2 using 1
        funext σ
        simp only [Pi.add_apply, pow_zero, one_smul, CoreLean.unit]
        by_cases hσ : σ = ν
        · subst σ
          simp
          ring
        · simp [Pi.single_eq_of_ne hσ]
      let z : Fine := initialFine S c + fun σ => (x σ : ZMod (SequenceAverages.N0 S))
      have hbValue : ‖A ν z‖ ≤ M := hA (z, ν) hb
      calc
        _ = a0 S * ‖A ν z‖ := by
          simp only [D, layerLineFirst, pow_zero, one_smul, Qcomp_zero, LinearMap.id_apply,
            Pi.smul_apply, norm_smul, aC, Complex.norm_real, Real.norm_of_nonneg (a0_pos S).le, z]
        _ ≤ _ := mul_le_mul_of_nonneg_left hbValue (a0_pos S).le
    have hn' (l : ℕ) (hl : l < j) : 4 * hS S + 4 ≤ Nₗ l := hn l (hl.trans_le c.property.1)
    have hTop : ‖D j μ (img (hS S) (base j) j 0)‖ ≤
        (((2 * hS S + 1 : ℕ) : ℝ)) ^ j * (1 + C * e) * (a0 S * M) :=
      hSup j μ Nₗ hn' base d.reference (fun l =>
      AverageHolo.moveC (d.reference l) (d.relative l)) d.relative D d.curvature d.size
      (a0 S * M) e d.isGaugeField (fun _ _ _ _ _ _ _ => rfl)
      (fun l hl ρ x hx h₁ h₂ => d.boxBounds l hl ρ x ⟨hx,h₁,h₂⟩)
      (fun l hl ρ x hx h₁ h₂ => layerLineFirst_rec_active S U c hn' d A hl ⟨hx,h₁,h₂⟩)
      d.small (mul_nonneg (a0_pos S).le hM) he (he₀.trans (min_le_left _ _)) hCe
      (fun ν x hx h₁ h₂ => hD₀ ν x ⟨hx,h₁,h₂⟩) μ 0
      (RB_top S j μ).1 (RB_top S j μ).2.1 (RB_top S j μ).2.2
    rw [img_top] at hTop
    have hBasej : crd S c.val.1 c.val.2.1 = base j := by
      have h := crd_ef S c.property.1 (initialFine_inLat S c)
      rwa [ef_initialFine] at h
    have hTopMap : D j μ (base j) = (c.ac : ℂ) • Q[U] A c := by
      rw [Qseq_apply, RemainderLink.ac_eq, hBasej]
      simp only [D, layerLineFirst, Pi.smul_apply, map_smul, smul_smul]
      rfl
    rw [hTopMap, norm_smul, Complex.norm_real, Real.norm_of_nonneg c.ac_pos.le] at hTop
    have hAc : c.ac = a0 S * (S.L : ℝ) ^ j := by
      change c.ac = a0 S * (S.L : ℝ) ^ c.scale
      unfold LBond.ac LBond.scale sp
      ring
    rw [Lr_hS S] at hTop
    apply le_of_mul_le_mul_left _ c.ac_pos
    calc
      _ ≤ (S.L : ℝ) ^ j * (1 + C * e) * (a0 S * M) := hTop
      _ = c.ac * ((1 + C * e) * M) := by rw [hAc]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hM) c.ac_pos.le
  · have h := hRow S rfl U hn he (he₀.trans ((min_le_right _ _).trans (min_le_left _ _))) hData A q hq
    refine h.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCQ (by positivity))
      (Finset.sum_nonneg fun _ _ => norm_nonneg _)

/-- The same bound when the level-size hypothesis is supplied at all levels. -/
theorem retainedAverage_local_of_level_data (h : ℕ) (hh : 1 ≤ h) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ (S : SeqDom), hS S = h →
      ∀ (U : Config N (SequenceAverages.N0 S))
        (hn : ∀ l, 4 * hS S + 4 ≤ Nₗ l) {e : ℝ}, 0 ≤ e → e ≤ e₀ →
      (∀ c : Layer, LayerAverageLevelData S U c e) →
      ∀ C_Q : ℝ, 2 ≤ C_Q → RetainedAverageLocalBounds S U C_Q := by
  obtain ⟨e₀, he₀, hLocal⟩ := retainedAverage_local_of_level_data_active (N := N) h hh
  exact ⟨e₀, he₀, fun S hSeq U hn => hLocal S hSeq U (fun l _ => hn l)⟩

/-- The weighted physical layer-average lemma from the small chart
data, uniformly over all sequences of a fixed lattice ratio. -/
theorem retained_average_weighted_active {G : GaugeGroup N} (hG : G.LieInput)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ (S : SeqDom), hS S = h →
      ∀ (U : Config N (SequenceAverages.N0 S))
        (hn : ∀ l < S.k, 4 * hS S + 4 ≤ Nₗ l) {e : ℝ}, 0 ≤ e → e ≤ e₀ →
      (∀ c : Layer, LayerAverageLevelData S U c e) →
      ∀ δ₀ C_Q : ℝ, 0 < δ₀ → 2 ≤ C_Q →
        4 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      RetainedAverageWeighted S hG U δ₀ C_Q := by
  obtain ⟨e₀, he₀, hLocal⟩ := retainedAverage_local_of_level_data_active (N := N) h hh
  exact ⟨e₀, he₀, fun S hSeq U hn _ he he' hData _ C_Q hδ hC hRM =>
    retained_average_weighted_of_local hG U hδ hRM (hLocal S hSeq U hn he he' hData C_Q hC)⟩

/-- The same bounds when the level-size hypothesis is supplied at all levels. -/
theorem retained_average_weighted {G : GaugeGroup N} (hG : G.LieInput)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ (S : SeqDom), hS S = h →
      ∀ (U : Config N (SequenceAverages.N0 S))
        (hn : ∀ l, 4 * hS S + 4 ≤ Nₗ l) {e : ℝ}, 0 ≤ e → e ≤ e₀ →
      (∀ c : Layer, LayerAverageLevelData S U c e) →
      ∀ δ₀ C_Q : ℝ, 0 < δ₀ → 2 ≤ C_Q →
        4 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      RetainedAverageWeighted S hG U δ₀ C_Q := by
  obtain ⟨e₀, he₀, hWeighted⟩ := retained_average_weighted_active hG h hh
  exact ⟨e₀, he₀, fun S hSeq U hn => hWeighted S hSeq U (fun l _ => hn l)⟩


end

end CoreLean.WalkLocal