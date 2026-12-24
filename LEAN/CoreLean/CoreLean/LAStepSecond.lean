module

public import CoreLean.BGA6
public import CoreLean.RAF2
public import CoreLean.RAF3
public import CoreLean.RetainedCriticalConfigurations
public import CoreLean.RetainedPlaquetteFields
public import CoreLean.CubeAsm7
public import CoreLean.LAFieldCongrLocal
public import CoreLean.LAIVReal
public import CoreLean.LAPairQY
public import CoreLean.LAStepFamilies
public import CoreLean.LAVgCongr
public import CoreLean.LAZGeom
public import CoreLean.SecondEntry10

@[expose] public section

/-! # The second equation at the background of a step

BALABAN_CORE.tex, `thm:critical` at the background `U_{n+1}` for the walk sequence: `G̃(J)J = 0` for the current `J` of the
background, which is critical for the old sequence (`critical_oldSeq`) and regular on the wide class (`regWide_background`).
* `step_second_zero`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages RetainedVariational RetainedGauge WalkFamilies WalkLocal SequenceOperators

variable {N : ℕ} [NeZero N]

theorem step_second_zero (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) :
    ∃ mw₀ : ℕ, ∀ mw : ℕ, mw₀ ≤ mw → ∃ X c : ℝ, 0 < c ∧ ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k →
      10 * S.L ^ S.mM < S.L ^ S.mT → 27 ≤ S.R → S.Ω (n + 2) = ∅ → X ≤ (S.L : ℝ) ^ S.mM →
    ∀ (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw) (U : Config N (SequenceAverages.N0 S)) (α : ℝ),
      0 ≤ α → α ≤ c → RegularField S hG U α → CriticalField S hG U →
      retainedSecondProjectedGreen (S := walkSeq S n mw hmw' hC) hG Set.univ U
        (current (PairConcrete.aC (walkSeq S n mw hmw' hC)) hG U)
        (current (PairConcrete.aC (walkSeq S n mw hmw' hC)) hG U) = 0 := by
  obtain ⟨M₁, R₁, ϱb, -, -, a₄, B_H, C₆, a₅, B₅, -, -, -, ha₅, -, HC⟩ := retained_critical_configurations R₀ hG hGc hconn
  obtain ⟨c₅, B₂, m₁, hc₅, hB₂, HW⟩ := regWide_background_two G hG hGc hconn R₀
  refine ⟨max M₁ m₁, fun mw hmw => ?_⟩
  have hL0 : (0 : ℝ) < R₀.L := by exact_mod_cast R₀.Lpos
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = 1 + B₂ * (R₀.L : ℝ) ^ 3 := ⟨_, rfl⟩
  have hY1 : 1 ≤ Y := by rw [hY]; have : 0 ≤ B₂ * (R₀.L : ℝ) ^ 3 := by positivity
                         linarith only [this]
  have hY0 : 0 < Y := zero_lt_one.trans_le hY1
  refine ⟨max ((R₀.L ^ mw * R₁ + 6 * R₀.L * (21 * R₀.L) * R₀.L ^ mw : ℕ) : ℝ) ϱb,
    min (c₅ / (20 * (R₀.L : ℝ) * (R₀.L : ℝ) ^ mw * (R₀.L : ℝ) ^ 3)) (a₅ / (((R₀.L : ℝ) ^ mw + 1) * Y)),
    lt_min (by positivity) (by positivity), ?_⟩
  intro S n hSL hn h10 h27 hΩ hX hmw' hC U α hα hαc hreg hcrit
  have hLr : (S.L : ℝ) = R₀.L := by rw [hSL]
  have hmwS : mw ≤ S.mM := hmw'
  obtain ⟨hX1, hX2⟩ := max_le_iff.1 hX
  rw [← hSL] at hX1
  have hX1 : S.L ^ mw * R₁ + 6 * S.L * (21 * S.L) * S.L ^ mw ≤ S.L ^ S.mM := by exact_mod_cast hX1
  have hw0 : 0 < S.L ^ mw := pow_pos S.Lpos _
  have hsplit : S.L ^ S.mM = S.L ^ (S.mM - mw) * S.L ^ mw := by rw [← pow_add, Nat.sub_add_cancel hmwS]
  have hRMe : (S.R * S.L ^ (S.mM - mw)) * S.L ^ mw = S.R * S.L ^ S.mM := by rw [mul_assoc, ← hsplit]
  have hMR : S.L ^ S.mM ≤ S.R * S.L ^ S.mM := Nat.le_mul_of_pos_left _ S.one_le_R
  have hwM : S.L ^ mw ≤ S.L ^ S.mM := Nat.pow_le_pow_right S.Lpos hmwS
  have hR₁ : R₁ ≤ S.R * S.L ^ (S.mM - mw) := by
    refine Nat.le_of_mul_le_mul_right ?_ hw0
    rw [hRMe, mul_comm R₁]; omega
  have hM₁ : M₁ ≤ S.L ^ mw :=
    ((le_max_left _ _).trans hmw).trans (Nat.lt_pow_self (by have := S.three_le_L; omega)).le
  have hRM2 : 2 * S.L ≤ S.R * S.L ^ S.mM := by
    have h1 : 2 * S.L ≤ 6 * S.L * (21 * S.L) * S.L ^ mw :=
      (show 2 * S.L ≤ 6 * S.L * (21 * S.L) from
        (Nat.mul_le_mul_right _ (by norm_num : 2 ≤ 6)).trans (Nat.le_mul_of_pos_right _ (by have := S.Lpos; omega))).trans (Nat.le_mul_of_pos_right _ hw0)
    omega
  have hR6 : 6 * (S.L : ℝ) * (21 * S.L : ℕ) * (S.L : ℝ) ^ mw ≤ (((S.R * S.L ^ (S.mM - mw)) * S.L ^ mw : ℕ) : ℝ) := by
    rw [hRMe]
    exact_mod_cast ((Nat.le_add_left _ _).trans hX1).trans hMR
  have hαY : α ≤ Y * α := le_mul_of_one_le_left hα hY1
  have ha1 : 20 * (S.L : ℝ) * (S.L : ℝ) ^ mw * ((S.L : ℝ) ^ 3 * α) ≤ c₅ := by
    have h := (le_div_iff₀ (by positivity)).1 (hαc.trans (min_le_left _ _))
    rw [hLr]; linarith only [h]
  have hwide := HW S n hSL mw hmw' hC ((le_max_right _ _).trans hmw) hR6 U α hα hreg ha1
  have hregT : RegularField (walkSeq S n mw hmw' hC) hG U (Y * α) :=
    regularField_mono (regularField_walkSeq hG S n mw hmw' hC hreg) hαY
  have hcritT : CriticalField (walkSeq S n mw hmw' hC) hG U := critical_oldSeq hG S hn hΩ hRM2 hcrit
  have hwideT : (walkSeq S n mw hmw' hC).toDomSeq.RegWide G (walkSeq S n mw hmw' hC).mM U (Y * α) Set.univ true := by
    rw [← retained_plaquette_fields_torus_region (walkSeq S n mw hmw' hC)]
    refine retained_plaquette_fields_regWide_mono (walkSeq S n mw hmw' hC) _ U _ ?_ hwide
    rw [hY, hLr]
    have h : B₂ * ((R₀.L : ℝ) ^ (3 : ℕ) * α) + α = (1 + B₂ * (R₀.L : ℝ) ^ (3 : ℕ)) * α := by ring
    linarith only [h, hα]
  obtain ⟨d, -, -, h⟩ := HC (walkSeq S n mw hmw' hC) hSL hM₁ hR₁ (by
      change ϱb ≤ (((S.R * S.L ^ (S.mM - mw)) * S.L ^ mw : ℕ) : ℝ)
      rw [hRMe]
      exact hX2.trans (by exact_mod_cast hMR))
    (lt_of_le_of_lt (Nat.mul_le_mul_left 10 hwM) h10) U (Y * α) (by positivity) hregT hwideT (by
      change (((S.L ^ mw : ℕ) : ℝ) + 1) * (Y * α) ≤ a₅
      have h := (le_div_iff₀ (by positivity)).1 (hαc.trans (min_le_right _ _))
      push_cast
      rw [hLr]; linarith only [h])
  exact (h hcritT).2.1

end RetainedUnit
end CoreLean
