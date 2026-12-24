module

public import CoreLean.RetainedConstraintRemainderBounds
public import CoreLean.RetainedFluctuationPropagatorRegionalPlaquettes

@[expose] public section

/-! The retained constraint-remainder lemma for a physical regular pair. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete SFBounds
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The relative-average remainders from the regional wide chart. The
layer data are constructed inside the actual averaging boxes. -/
theorem retained_constraint_remainder_of_wide_row_chart (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ a c₄' c₄''' C₂ C₃ C_Q C_Q' : ℝ,
      0 < a ∧ 0 < c₄' ∧ 0 < c₄''' ∧ c₄''' ≤ c₄' ∧
        0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 ≤ C_Q ∧ 0 ≤ C_Q' ∧
      ∀ (S : SeqDom), S.L = L → 2 ≤ S.mM → 21 * S.L ≤ S.R →
        4 * S.L^2 ≤ S.R * S.L^S.mM →
      ∀ (ΩD : Set (Tor (ellT S.L S.mT))), S.IsWide ΩD →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
        LatticeKappa.IsGField G U → S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
      ∀ (X : Form1 N (SequenceAverages.N0 S)) (α₁ δ₀ : ℝ), 0 ≤ α₁ → 0 < δ₀ →
        (∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → X i x ∈ G.lieC) →
        RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α₁ →
        (S.L : ℝ)^S.mM * α₀ + α₁ ≤ a →
        RetainedConstraintRemainderAt ΩD (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X))
          δ₀ c₄' c₄''' C₂ C₃ C_Q C_Q' ∧
        ConstraintRemainderRowBounds (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) c₄' C₂ C₃ C_Q C_Q' := by
  obtain ⟨ε, C₂, C₃, C_Q, C_K, hε, hC₂, hC₃, hC_Q, hC_K, hRows⟩ :=
    constraintRemainderRowBounds_of_level_data (N := N) ((L - 1) / 2) (by omega)
  obtain ⟨a, ha, hData⟩ := layerAverageLevelData_of_wide_regular G hGc hconn L hL hε
  refine ⟨a, ε, ε / 4, C₂, C₃, C_Q, C_K, ha, hε, by positivity, by linarith,
    hC₂, hC₃, hC_Q, hC_K, ?_⟩
  intro S hSL hm hR hRM ΩD hWide U α₀ hα₀ hU hReg X α₁ δ hα₁ hδ hXc hX hα
  have hn := CoreLean.SFBounds.hn_of_mM S hm
  have hWide' := retainedFluctuation_wideDom_of_isWide hWide
  let d (c : LBond S) := Classical.choice (hData S hSL hR hn hWide' U α₀ hα₀ hU hReg
    X hXc α₁ hα₁ hX hα c)
  have hSame : hS S = (L - 1) / 2 := by simp [hS, hSL]
  have hRM' : 4 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have hL' : S.L ≤ S.L ^ 2 := Nat.le_self_pow (by omega) _
    exact_mod_cast (Nat.mul_le_mul_left 4 hL').trans hRM
  have hLocal := hRows S hSame _ hn d
  exact ⟨retainedConstraintRemainderAt_of_row_bounds ΩD hδ.le hε (by positivity) (by linarith)
    hC₃ hC_Q hC_K hRM' hLocal, hLocal⟩

theorem retained_constraint_remainder_of_wide_chart (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ a c₄' c₄''' C₂ C₃ C_Q C_Q' : ℝ,
      0 < a ∧ 0 < c₄' ∧ 0 < c₄''' ∧ c₄''' ≤ c₄' ∧
        0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 ≤ C_Q ∧ 0 ≤ C_Q' ∧
      ∀ (S : SeqDom), S.L = L → 2 ≤ S.mM → 21 * S.L ≤ S.R →
        4 * S.L^2 ≤ S.R * S.L^S.mM →
      ∀ (ΩD : Set (Tor (ellT S.L S.mT))), S.IsWide ΩD →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
        LatticeKappa.IsGField G U → S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
      ∀ (X : Form1 N (SequenceAverages.N0 S)) (α₁ δ₀ : ℝ), 0 ≤ α₁ → 0 < δ₀ →
        (∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → X i x ∈ G.lieC) →
        RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α₁ →
        (S.L : ℝ)^S.mM * α₀ + α₁ ≤ a →
        RetainedConstraintRemainderAt ΩD (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X))
          δ₀ c₄' c₄''' C₂ C₃ C_Q C_Q' := by
  obtain ⟨a,r,η,C₂,C₃,C_Q,C_K,ha,hr,hη,hrη,hC₂,hC₃,hC_Q,hC_K,hChart⟩ :=
    retained_constraint_remainder_of_wide_row_chart G hGc hconn L hL
  refine ⟨a,r,η,C₂,C₃,C_Q,C_K,ha,hr,hη,hrη,hC₂,hC₃,hC_Q,hC_K,?_⟩
  intro S hSL hm hR hRM ΩD hWide U α₀ hα₀ hU hReg X α₁ δ hα₁ hδ hXc hX hα
  exact (hChart S hSL hm hR hRM ΩD hWide U α₀ hα₀ hU hReg X α₁ δ hα₁ hδ hXc hX hα).1

/-- The original regular-pair version of the relative-average remainder. -/
theorem retained_constraint_remainder (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    RetainedConstraintRemainderTheorem G L := by
  obtain ⟨a,r,r₃,C₂,C₃,C_Q,C_Q',ha,hr,hr₃,hrr,hC₂,hC₃,hCQ,hCQ',hR⟩ :=
    retained_constraint_remainder_of_wide_chart G hGc hconn L hL
  refine ⟨a,r,r₃,C₂,C₃,C_Q,C_Q',ha,hr,hr₃,hrr,hC₂,hC₃,hCQ,hCQ',?_⟩
  intro S hSL hm hRdom hRM ΩD hWide U α₀ _ hα₀ _ hU hReg _ X α₁ δ hα₁ hδ hXc hX hα _ _
  exact hR S hSL hm hRdom hRM ΩD hWide U α₀ hα₀ hU hReg X α₁ δ hα₁ hδ hXc hX hα

end CoreLean.WalkLocal
