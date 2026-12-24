module

public import CoreLean.RetainedAdmissiblePrincipalLog
public import CoreLean.RelativeAverageG

@[expose] public section

/-! Group membership of principal site factors with Lie-valued logarithms. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages MultiscaleAverages LatticePaths BlockPaths RelativeAverage Logarithm
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "slitLog" => (fun W : GLN => principalLog (W : Mat))

private theorem expMeanLogWith_eq_exp_lie (S : SeqDom) (log : GLN → Mat) (W : Pts (hS S) → GLN) :
    expMeanLogWith S log W =
      expU (Complex.I • (((S.L : ℂ) ^ 4)⁻¹ • ∑ x, (1 / Complex.I : ℂ) • log (W x))) := by
  unfold expMeanLogWith
  rw [← Finset.smul_sum, smul_smul, smul_smul]
  congr 2
  field_simp [Complex.I_ne_zero]

/-- The principal site factor lies in the real group when the principal
logarithm of each ratio has a real Lie-algebra exponent. -/
theorem expMeanLogWith_principal_mem_carrier (S : SeqDom) (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (W : Pts (hS S) → GLN)
    (hLie : ∀ x, (1 / Complex.I : ℂ) • slitLog (W x) ∈ G.lie) :
    expMeanLogWith S slitLog W ∈ G.carrier := by
  rw [expMeanLogWith_eq_exp_lie]
  apply exp_mem_of_lie G
  let w : ℝ := ((S.L : ℝ) ^ 4)⁻¹
  have hw : (w : ℂ) = ((S.L : ℂ) ^ 4)⁻¹ := by
    simp only [w, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast]
  rw [← hw]
  exact G.smul_mem_lie
    (sum_mem_lie G hGc Finset.univ (fun x => (1 / Complex.I : ℂ) • slitLog (W x))
      (fun x _ => hLie x)) w

/-- The principal site factor lies in the complexified group when the
principal logarithm of each ratio has a complex Lie-algebra exponent. -/
theorem expMeanLogWith_principal_mem_complexified (S : SeqDom) (G : GaugeGroup N)
    (hG : G.LieInput) (W : Pts (hS S) → GLN)
    (hLie : ∀ x, (1 / Complex.I : ℂ) • slitLog (W x) ∈ G.lieC) :
    expMeanLogWith S slitLog W ∈ G.complexified := by
  rw [expMeanLogWith_eq_exp_lie]
  apply Subgroup.subset_closure
  refine ⟨_, ?_, rfl⟩
  exact (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sum_mem fun x _ => hLie x)

end

end CoreLean.RetainedGauge
