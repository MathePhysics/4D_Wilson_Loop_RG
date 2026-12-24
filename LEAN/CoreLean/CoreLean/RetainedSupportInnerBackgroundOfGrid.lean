module

public import CoreLean.RetainedSupportMovedMinimiserTheorem

@[expose] public section

/-! The no-continuation chart retains both reconstructions on the inner domain. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal RetainedGauge
  LatticeKappa PairConcrete BlockFormDirichlet
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms[" T "]" => Form1 N (SequenceAverages.N0 T)
local notation "Lie[" T "," hG "]" => lieForms (n := SequenceAverages.N0 T) hG

/-- The actual principal constraint and equality to the first solution
at the same reconstruction used by the supported moved minimiser. -/
def RetainedSupportInnerPrincipalReconstruction (hG : G.LieInput) (Ccf : ℝ) :
    RetainedSupportInnerChartProperty hG :=
  fun T Ω U V₀ D F₀ r =>
    RetainedBackgroundConstraintAt (S := T) V₀ r Ccf ∧
    (∀ B : LBond T → Mat, ‖B‖ ≤ r →
      retainedBackgroundConstraint V₀ B = constraintField T .mean (retainedBackgroundMovedData V₀ B) V₀) ∧
    ∃ F₁ : Lie[T,hG] → Forms[T],
      let J := current (aC T) hG U
      let H₁ := retainedDivergenceFixedSolution (S := T) hG Ω U J D F₁
        (dirichletH1 (S := T) hG Ω U J ∘ₗ retainedLayerExtendL (S := T) Ω)
      ∀ B : LBond T → Mat, (∀ c, B c ∈ G.lieC) → ‖B‖ ≤ r →
        retainedSupportedComparisonSolution (S := T) hG Ω U V₀ D F₀ B =
          H₁ (retainedLayerRestrictL (S := T) Ω (retainedBackgroundConstraint V₀ B))

theorem retained_support_inner_principal_reconstruction_mono (hG : G.LieInput) (Ccf : ℝ) :
    ∀ T Ω U V₀ D F₀ {r r' : ℝ}, r' ≤ r →
      RetainedSupportInnerPrincipalReconstruction hG Ccf T Ω U V₀ D F₀ r →
      RetainedSupportInnerPrincipalReconstruction hG Ccf T Ω U V₀ D F₀ r' := by
  intro T Ω U V₀ D F₀ r r' hr h
  obtain ⟨hCf,hSeries,F₁,hEq⟩ := h
  refine ⟨⟨hCf.1,fun B hB => hCf.2.1 B (hB.trans hr),hCf.2.2⟩,
    fun B hB => hSeries B (hB.trans hr), F₁, ?_⟩
  intro J H₁ B hBL hB
  exact hEq B hBL (hB.trans hr)

/-- The same chart provides the actual constraint of the prescribed data
and the first and second solutions on a common closed ball. -/
theorem retained_support_inner_principal_reconstruction_of_grid (hG : G.LieInput)
    (L m₁ R₁ : ℕ) (hL : 3 ≤ L) (hR₁ : 21 * L ≤ R₁) {βb : ℝ}
    (h : RetainedSupportedMovedBackgroundOnGridWithReconstruction hG L m₁ R₁ βb) :
    ∃ Ccf : ℝ, 0 < Ccf ∧
      RetainedSupportedMovedBackgroundOnGridWithProperty hG L m₁ R₁ βb
        (RetainedSupportInnerPrincipalReconstruction hG Ccf) := by
  obtain ⟨εCf,rCf,Ccf,hεCf,hrCf,hCcf,hConstraint⟩ := retained_background_constraint_on G L hL
  obtain ⟨a,ε₀,r,t,δ,B₆,B₆',ϱ,δMax,ha,hε₀,hr,ht,hδ,hδMax,hB₆,hB₆',hAt⟩ := h
  let r' := min r rCf
  let ε' := min ε₀ εCf
  refine ⟨Ccf,hCcf,a,ε',r',t,δ,B₆,B₆',ϱ,δMax,ha,lt_min hε₀ hεCf,lt_min hr hrCf,
    ht,hδ,hδMax,hB₆,hB₆',?_⟩
  intro S hSL hSM hSR hSep hTor hLarge W Ω Z hWideW hΩ hΩW hW hCollar hGrid hWZ hZ
    U V₀ ε hε hε' hU hBase hV₀Group hV₀Regular V Wf hV₀ hDataV hCritical
  have hGeo : 2 * S.L ≤ S.R := by rw [hSL]; omega
  have hRM : 2 * S.L ≤ S.R * S.L ^ S.mM :=
    hGeo.trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  obtain ⟨hCf,hSeries⟩ := hConstraint S hSL hRM W hWideW V₀ ε hε
    (hε'.trans (min_le_right _ _)) hV₀Regular hV₀Group
  obtain ⟨D,F₀,hChart,F₁,_,_,hIdentity,_⟩ :=
    hAt S hSL hSM hSR hSep hTor hLarge W Ω Z hWideW hΩ hΩW hW hCollar hGrid hWZ hZ
      U V₀ ε hε (hε'.trans (min_le_left _ _)) hU hBase hV₀ hDataV hCritical
  have hrr : r' ≤ r := min_le_left _ _
  have hrC : r' ≤ rCf := min_le_right _ _
  refine ⟨D,F₀,⟨hChart.nested,hChart.nearby,
    ⟨hChart.inner.1,fun B hBL hB => hChart.inner.2 B hBL (hB.trans hrr)⟩,
    fun B hB hBL => hChart.phase B (hB.trans_le hrr) hBL,
    fun B hB hBL => hChart.rows B (hB.trans_le hrr) hBL⟩,
    ⟨hCf.1,fun B hB => hCf.2.1 B (hB.trans hrC),hCf.2.2⟩,
    fun B hB => hSeries B (hB.trans hrC), F₁, ?_⟩
  intro J H₁ B hBL hB
  exact hIdentity B hBL (hB.trans hrr)

end

end CoreLean.RetainedVariational

