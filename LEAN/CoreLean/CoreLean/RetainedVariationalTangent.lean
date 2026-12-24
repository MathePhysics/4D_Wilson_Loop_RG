module

public import CoreLean.RetainedVariationalConstraintChart
public import CoreLean.CriticalAnalytic
public import CoreLean.BlockFormTorusWalkPositivity

@[expose] public section

/-! The analytic tangent curves of the physical constraint fibre. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex BlockFormDirichlet RetainedGauge Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "logUnit" => (fun W : Matˣ => LogM (W : Mat))

private def realConstraintData (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput) :
    Submodule ℝ (LBond S → Mat) where
  carrier := {ν | ∀ c, ν c ∈ G.lie}
  zero_mem' := fun _ => G.zero_mem_lie
  add_mem' hν hη c := hG.add_mem _ (hν c) _ (hη c)
  smul_mem' r _ hν c := G.smul_mem_lie (hν c) r

@[simp]
theorem relativeAverage_zero (S : SeqDom) (U : Cfg[S]) : relativeAverage S U 0 = 0 := by
  funext c
  simp only [relativeAverage, RemainderLink.Cseq_zero, map_zero, Pi.zero_apply, smul_zero, add_zero]

/-- The row expansions give the derivative of the full physical relative average. -/
theorem relativeAverage_expansion_at_zero_of_rows (S : SeqDom) (U : Cfg[S])
    (hRows : ∀ c : LBond S, AnalyticAt ℂ (PairConcrete.remMap S (fun _ => True) logUnit U c) 0)
    (hDerivRows : ∀ c : LBond S, HasFDerivAt (PairConcrete.remMap S (fun _ => True) logUnit U c)
      (RemainderLink.Lseq S (fun _ => True) logUnit U c) 0) :
    AnalyticAt ℂ (relativeAverage S U) 0 ∧ HasFDerivAt (relativeAverage S U)
      (Qseq S (fun _ => True) logUnit U).toContinuousLinearMap 0 := by
  let Q := (Qseq S (fun _ => True) logUnit U).toContinuousLinearMap
  have hScale (c : LBond S) : (fun A => relativeAverage S U A c) =
      fun A => (c.ac : ℂ)⁻¹ • PairConcrete.remMap S (fun _ => True) logUnit U c A := by
    funext A
    have hc : (c.ac : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.ac_pos.ne'
    rw [← scaledRelativeAverage_eq_remMap, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hX : AnalyticAt ℂ (relativeAverage S U) 0 := by
    rw [analyticAt_pi_iff]
    intro c
    rw [hScale c]
    exact (hRows c).fun_const_smul
  have hXQ : HasFDerivAt (relativeAverage S U) Q 0 := by
    refine hasFDerivAt_pi'' fun c => ?_
    rw [hScale c]
    have hc : (c.ac : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.ac_pos.ne'
    have hMap : (c.ac : ℂ)⁻¹ • RemainderLink.Lseq S (fun _ => True) logUnit U c =
        (ContinuousLinearMap.proj c).comp Q := by
      apply ContinuousLinearMap.ext
      intro A
      change (c.ac : ℂ)⁻¹ • RemainderLink.Lseq S (fun _ => True) logUnit U c A = _
      rw [RemainderLink.Lseq_apply, smul_smul, inv_mul_cancel₀ hc, one_smul]
      rfl
    rw [← hMap]
    exact (hDerivRows c).const_smul (c.ac : ℂ)⁻¹
  exact ⟨hX, hXQ⟩

/-- The analytic implicit step for the physical relative average and
its derivative `Qseq`, on the real Lie form and layer spaces. -/
theorem relativeAverage_kernel_curve (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (U : Cfg[S])
    (hRows : ∀ c : LBond S, AnalyticAt ℂ (PairConcrete.remMap S (fun _ => True) logUnit U c) 0)
    (hDerivRows : ∀ c : LBond S, HasFDerivAt (PairConcrete.remMap S (fun _ => True) logUnit U c)
      (RemainderLink.Lseq S (fun _ => True) logUnit U c) 0)
    (hReal : ∀ᶠ A : realTorusForms S hG in 𝓝 (0 : realTorusForms S hG),
      ∀ c, relativeAverage S U A.val c ∈ G.lie)
    (hQSurj : ∀ ν : LBond S → Mat, (∀ c, ν c ∈ G.lie) →
      ∃ A : Forms[S], (∀ μ x, A μ x ∈ G.lie) ∧ Qseq S (fun _ => True) logUnit U A = ν)
    (δ : realTorusForms S hG) (hδ : Qseq S (fun _ => True) logUnit U δ.val = 0) :
    ∃ γ : ℝ → realTorusForms S hG, γ 0 = 0 ∧ AnalyticAt ℝ γ 0 ∧ HasDerivAt γ δ 0 ∧
      ∀ᶠ t : ℝ in 𝓝 0, relativeAverage S U (γ t).val = 0 := by
  obtain ⟨hX, hXQ⟩ := relativeAverage_expansion_at_zero_of_rows S U hRows hDerivRows
  let Q := (Qseq S (fun _ => True) logUnit U).toContinuousLinearMap
  have hAnalytic : AnalyticAt ℝ (relativeAverage S U) 0 := hX.restrictScalars
  have hDeriv : HasFDerivAt (relativeAverage S U) (Q.restrictScalars ℝ) 0 := hXQ.restrictScalars ℝ
  apply Critical.critical_analytic_curve_of_submodules (realTorusForms S hG)
    (realConstraintData S hG) hAnalytic (relativeAverage_zero S U) hDeriv hReal _ δ hδ
  intro ν
  obtain ⟨A, hA, hq⟩ := hQSurj ν.val ν.property
  exact ⟨⟨A, hA⟩, hq⟩

end

end CoreLean.RetainedVariational
