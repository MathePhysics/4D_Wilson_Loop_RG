import CoreLean.RetainedConstraintRemainderBounds
import CoreLean.RetainedFluctuationPropagatorRegionalPlaquettes

/-! The retained constraint-remainder lemma for a physical regular pair. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The analytic, local, weighted and transposed relative-average remainders
on the physical chart used to linearise the retained constraint. -/
theorem retained_constraint_remainder (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    RetainedConstraintRemainderTheorem G L := by
  obtain ⟨ε, C₂, C₃, C_Q, C_K, hε, hC₂, hC₃, hC_Q, hC_K, hRows⟩ :=
    constraintRemainderRowBounds_of_level_data (N := N) ((L - 1) / 2) (by omega)
  obtain ⟨a, ha, hData⟩ := layerAverageLevelData_of_wide_regular G hGc hconn L hL hε
  refine ⟨a, ε, ε / 4, C₂, C₃, C_Q, C_K, ha, hε, by positivity, by linarith,
    hC₂, hC₃, hC_Q, hC_K, ?_⟩
  intro S hSL hm hR hRM ΩD hWide U α₀ εp hα₀ hεp hU hReg hPlaq X α₁ δ hα₁ hδ hXc hX hα hεp' hα₁'
  have hn := constraintRemainder_level_size S hm
  have hWide' := retainedFluctuation_wideDom_of_isWide hWide
  let d (c : LBond S) := Classical.choice (hData S hSL hR hn hWide' U α₀ hα₀ hU hReg
    X hXc α₁ hα₁ hX hα c)
  have hSame : hS S = (L - 1) / 2 := by simp [hS, hSL]
  have hRM' : 4 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have hL' : S.L ≤ S.L ^ 2 := Nat.le_self_pow (by omega) _
    exact_mod_cast (Nat.mul_le_mul_left 4 hL').trans hRM
  exact retainedConstraintRemainderAt_of_row_bounds ΩD hδ.le hε (by positivity) (by linarith)
    hC₃ hC_Q hC_K hRM' (hRows S hSame _ hn d)

end CoreLean.WalkLocal
