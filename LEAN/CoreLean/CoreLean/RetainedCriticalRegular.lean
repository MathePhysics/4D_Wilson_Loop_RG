module

public import CoreLean.RetainedCriticalRegularStatement
public import CoreLean.RetainedPlaquetteFields
public import CoreLean.CriticalRegularArith

@[expose] public section

/-! Iteration of the physical one-step improvement from local plaquette bounds. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages RetainedGauge BlockHolonomies
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}

/-- Once the plaquettes have the local improvement, the actual current
bound gives the manuscript's one-step improvement in the regularity
class, with the same cutoff available for iteration. -/
theorem retained_critical_regular_step_from_plaquettes [NeZero N] {G : GaugeGroup N}
    (hG : G.LieInput) (hGc : IsClosed G.mats) (L : ℕ) (hL : 3 ≤ L) :
    ∃ cb CJ : ℝ, 0 < cb ∧ 0 ≤ CJ ∧
    ∀ (S : SeqDom), S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (U : Config N (SequenceAverages.N0 S)) (B' cLC ε₁ : ℝ),
      1 ≤ B' → 0 ≤ ε₁ → cLC ≤ cb → CriticalField S hG U →
      let BLC := 2 * (1 + CJ) * B'
      BLC * ε₁ ≤ cLC →
      (∀ ε₀ : ℝ, 0 ≤ ε₀ → ε₀ ≤ cLC → RegularField S hG U ε₀ →
        ∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j)
          (max (2 * B' * ε₁) (ε₀ / (2 * (1 + CJ))) * (a0 S / sp S.L S.k j)^2)) →
      RetainedCriticalRegularStep hG S U cLC BLC ε₁ := by
  obtain ⟨cb, CJ, hcb, hCJ, hReg⟩ := retained_regularField_of_critical_plaquettes hG hGc L hL
  refine ⟨cb, CJ, hcb, hCJ, ?_⟩
  intro S hSL hRM U B' cLC ε₁ hB' hε₁ hCut hCrit BLC hBLC hPlaq
  intro ε₀ hε₀ hε hU
  let p := max (2 * B' * ε₁) (ε₀ / (2 * (1 + CJ)))
  have hB'₀ : 0 ≤ B' := zero_le_one.trans hB'
  have hp : 0 ≤ p := (mul_nonneg (mul_nonneg (by norm_num) hB'₀) hε₁).trans (le_max_left _ _)
  have hp₁ : 2 * B' * ε₁ ≤ BLC * ε₁ := by
    have h' := le_mul_of_one_le_left (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hB'₀) hε₁)
      (le_add_of_nonneg_right hCJ)
    convert h' using 1
    dsimp [BLC]
    ring
  have hp₂ : ε₀ / (2 * (1 + CJ)) ≤ ε₀ :=
    div_le_self hε₀ (by linarith only [hCJ])
  have hpCut : p ≤ cb := (max_le (hp₁.trans hBLC) (hp₂.trans hε)).trans hCut
  have hGained := hReg S hSL hRM U hU.1 hCrit p hp hpCut (hPlaq ε₀ hε₀ hε hU)
  have hCoeff : (1 + CJ) * p = max (BLC * ε₁) (ε₀ / 2) := by
    rw [show ε₀ / 2 = 1 / 2 * ε₀ by ring]
    exact (CriticalRegularArith.eps_p (B' := B') (ε₀ := ε₀) (ε₁ := ε₁) hCJ).2
  rwa [hCoeff] at hGained

/-- The iterates stay within the common cutoff and reach every stated
positive regularity constant. -/
theorem retained_critical_regular_iteration {G : GaugeGroup N} (hG : G.LieInput)
    (S : SeqDom) (U : Config N (SequenceAverages.N0 S)) {cLC BLC ε₀ ε₁ : ℝ}
    (hBε : 0 ≤ BLC * ε₁) (hε₀ : 0 ≤ ε₀) (hCut : ε₀ ≤ cLC) (hCut₁ : BLC * ε₁ ≤ cLC)
    (hReg : RegularField S hG U ε₀) (hStep : RetainedCriticalRegularStep hG S U cLC BLC ε₁) :
    RegularField S hG U (max (BLC * ε₁) (ε₀ / 2)) ∧
      ∀ ε : ℝ, 0 < ε → BLC * ε₁ ≤ ε → RegularField S hG U ε := by
  refine ⟨hStep ε₀ hε₀ hCut hReg, ?_⟩
  have hNonneg (n : ℕ) : 0 ≤ CriticalRegularArith.iter BLC ε₁ ε₀ n := by
    cases n with
    | zero => exact hε₀
    | succ n => exact hBε.trans (le_max_left _ _)
  have hIter (n : ℕ) : RegularField S hG U (CriticalRegularArith.iter BLC ε₁ ε₀ n) := by
    induction n with
    | zero => exact hReg
    | succ n ih =>
      exact hStep _ (hNonneg n) (CriticalRegularArith.iterate_small hε₀ hCut hCut₁ n) ih
  intro ε hε hb
  obtain ⟨n, hn⟩ := CriticalRegularArith.iterate_reaches hε₀ hε hb
  exact retained_regularField_mono hG S U hn (hIter n)

/-- The bounds are closed in the regularity coefficient. The exact
limiting constant is available also for flat data. -/
theorem retained_regularField_of_above {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom)
    (U : Config N (SequenceAverages.N0 S)) {b : ℝ} (hb : 0 ≤ b)
    (hReg : ∀ ε : ℝ, 0 < ε → b ≤ ε → RegularField S hG U ε) :
    RegularField S hG U b := by
  have hb' : b ≤ b + 1 := le_add_of_nonneg_right zero_le_one
  refine ⟨(hReg (b + 1) (by positivity) hb').1, fun j hj => ⟨?_, ?_⟩⟩
  · intro i k x hik hx
    let c := (a0 S / sp S.L S.k j)^2
    have hc : 0 < c := sq_pos_of_pos (div_pos (a0_pos S) (Lattices.sp_pos S.Lpos j))
    by_contra! hbad
    have hlt : b < hs ((plaq U i k x : Matrix (Fin N) (Fin N) ℂ) - 1) / c :=
      (lt_div_iff₀ hc).2 hbad
    obtain ⟨ε, hε, hlt'⟩ := exists_between hlt
    have h := ((hReg ε (hb.trans_lt hε) hε.le).2 j hj).1 i k x hik hx
    exact ((lt_div_iff₀ hc).1 hlt').not_ge h
  · intro i x hx hx'
    let a := sp S.L S.k j ^ 3
    have ha : 0 < a := pow_pos (Lattices.sp_pos S.Lpos j) 3
    by_contra! hbad
    have hlt : b < ‖current (PairConcrete.aC S) hG U i x‖ * a := (div_lt_iff₀ ha).1 hbad
    obtain ⟨ε, hε, hlt'⟩ := exists_between hlt
    have h := ((hReg ε (hb.trans_lt hε) hε.le).2 j hj).2 i x hx hx'
    exact hlt'.not_ge ((le_div_iff₀ ha).1 h)

end

end CoreLean.RetainedVariational
