module

public import CoreLean.WalkVectorDirichletSizeThreshold
public import CoreLean.WalkXKernel
public import CoreLean.HolderNorm

@[expose] public section

/-! Size and decay conditions in the mixed walk estimate. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SFBounds Transports
open scoped Matrix.Norms.L2Operator

/-- The rate losses in the mixed estimates fit the rate of the walk
theorem once the original and clipped spacing losses are small. -/
theorem walk_mixed_decay_conditions {d εS εT : ℝ} (hd : 0 < d)
    (hεS : 0 ≤ εS) (hεT : 0 ≤ εT) (hS : εS ≤ d / 2 ^ 20) (hT : εT ≤ d / 2 ^ 20) :
    let ρ := d / 16
    let τ := d / 64
    let σ := d / 128
    let δ := d / 512
    let γ := d / 128
    let r := d / 2 ^ 15
    let t := d / 2 ^ 11
    0 < ρ ∧ 0 < τ ∧ 0 < σ ∧ 0 < δ ∧ 0 < γ ∧ 0 < r ∧ 0 < t ∧
    τ ≤ ρ / 2 ∧ σ + 2 * εT ≤ τ ∧ εT ≤ σ / 4 ∧
    δ + εS + εT ≤ σ / 2 ∧ γ ≤ ρ / 2 ∧ εS ≤ γ / 2 ∧
    σ + εS ≤ ρ / 2 ∧ σ + εT ≤ (ρ - γ) / 2 ∧
    r ≤ δ ∧ r + εS ≤ t / 2 ∧ r ≤ (ρ / 2 - εS) / 2 ∧
    r + εS ≤ ρ / 2 := by
  dsimp only
  norm_num at hS hT
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith only [hd, hεS, hεT, hS, hT]
-- The same threshold controls the cutoff geometry and the Neumann ratio.
/-- The spacing estimate in the walk theorem follows from the uniform
size bound on the original lattice. -/
theorem walk_spacing_comparison (S : SeqDom) {d : ℝ}
    (hε : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ d / 2 ^ 20)
    (y z : Bp S) :
    aB S z ≤ (S.L : ℝ) * aB S y * Real.exp ((d / 2 ^ 20) * dB S y z) := by
  refine (aB_up S y z).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hε (dB_nonneg S y z)))
    (mul_nonneg (by positivity) (aB_pos S y).le)

/-- At a fixed block scale a stronger transported modulus bounds every
smaller exponent, including exponent zero. -/
theorem walk_holder_le_of_le_exponent {N : ℕ} {S : SeqDom}
    (U : Config N (SequenceAverages.N0 S)) (j : ℕ) {β β' : ℝ} (hβ : β ≤ β')
    (f : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) :
    holderNorm S.L j U β (fun (_ : Unit) x => f x) ≤
      holderNorm S.L j U β' (fun (_ : Unit) x => f x) := by
  refine (holderNorm_le_iff holderNorm_nonneg).2 ?_
  intro _ x x' γ hne hd hγ
  let t := (Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j
  have ht : 0 < t := by
    dsimp only [t]
    exact div_pos (by exact_mod_cast Transports.d1_pos hne) (pow_pos (by exact_mod_cast S.Lpos) _)
  have ht' : t ≤ 1 := by
    dsimp only [t]
    apply (div_le_one (pow_pos (by exact_mod_cast S.Lpos) _)).2
    exact_mod_cast hd
  have he := Real.rpow_le_rpow_of_exponent_ge ht ht' (neg_le_neg hβ)
  exact (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans
    (le_holderNorm (L := S.L) (j := j) (U := U) (β := β')
      (f := fun (_ : Unit) x => f x) () hne hd hγ)

end WalkLocal
end CoreLean
