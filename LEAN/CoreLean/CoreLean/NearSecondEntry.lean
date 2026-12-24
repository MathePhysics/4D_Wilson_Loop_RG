module

public import CoreLean.NearIII
public import CoreLean.LCM4

@[expose] public section

/-! # `prop:near-pairs`, the second entry

"for the second entry we take `K = 0`, `ψ = 0`, and `p = J(e^{ia₀𝓗})` at the interior bonds of `X` in
Definition `def:local-divergence-form`": the bound of the current at the interior bonds suffices.
* `second_size_of_interior_bound`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **A form bounded by `α₀a_j^{-3}` at the interior bonds of `X` is of the size `α₀` at scale `j` on `X`** (as
`second_size_of_bound`; only the interior bonds enter `def:local-divergence-form`), with `K = 0`,
`ψ = 0`, `p = J`. -/
theorem second_size_of_interior_bound (S : SeqDom) (hG : G.LieInput) (βd : ℝ) (X : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 S)) (J : Form1 N (SequenceAverages.N0 S)) {j : ℕ} {c₀ : ℝ}
    (hc₀ : 0 ≤ c₀) (hJl : ∀ μ x, J μ x ∈ G.lieC)
    (hJ : ∀ μ x, IsInteriorBond S (fineSet S X) μ x → sp S.L S.k j ^ 3 * ‖J μ x‖ ≤ c₀) :
    IsOfSize S hG βd X U j c₀ (formValue S X (restrictForm S X J)) := by
  classical
  have hl := Lattices.sp_pos (k := S.k) S.Lpos j
  have hl3 : 0 < sp S.L S.k j ^ 3 := by positivity
  set p := formValue S X (restrictForm S X J) with hp
  refine ⟨hc₀, 0, 0, p, ⟨fun _ _ _ _ _ => (G.lieCSubmodule hG).zero_mem, fun _ _ => (G.lieCSubmodule hG).zero_mem,
    fun μ x hI => ?_, fun μ x _ => ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ _ _ => neg_zero.symm⟩⟩
  · have hb : (μ, x) ∈ supportBondSet S (fineSet S X) := hI.1
    simp only [p, formValue, dite_eq_left hb, restrictForm]
    exact hJl μ x
  · rw [WalkFamilies.Ds2_zero, WalkFamilies.D0_zero]; simp
  · have : sup2On S X (0 : Form2 N (SequenceAverages.N0 S)) ≤ 0 :=
      (supOn_le_iff le_rfl).2 fun _ _ => by simp
    nlinarith [sq_nonneg (sp S.L S.k j)]
  · have : holder2On S X j U βd (0 : Form2 N (SequenceAverages.N0 S)) ≤ 0 :=
      (holderNormOn_le_iff le_rfl).2 fun _ _ _ _ _ _ _ _ => by simp [Ad]
    nlinarith [sq_nonneg (sp S.L S.k j)]
  · have : sup0On S X (0 : Form0 N (SequenceAverages.N0 S)) ≤ 0 :=
      (supOn_le_iff le_rfl).2 fun _ _ => by simp
    nlinarith [sq_nonneg (sp S.L S.k j)]
  · have : holder0On S X j U βd (0 : Form0 N (SequenceAverages.N0 S)) ≤ 0 :=
      (holderNormOn_le_iff le_rfl).2 fun _ _ _ _ _ _ _ _ => by simp [Ad]
    nlinarith [sq_nonneg (sp S.L S.k j)]
  · have hsup : supInteriorOn S X p ≤ c₀ / sp S.L S.k j ^ 3 := by
      refine (supOn_le_iff (div_nonneg hc₀ hl3.le)).2 fun q hI => ?_
      have hb : (q.1, q.2) ∈ supportBondSet S (fineSet S X) := hI.1
      simp only [p, formValue, dite_eq_left hb, restrictForm]
      rw [le_div_iff₀ hl3, mul_comm]
      exact hJ q.1 q.2 hI
    have := mul_le_mul_of_nonneg_left hsup hl3.le
    rwa [mul_div_cancel₀ _ hl3.ne'] at this

end RetainedSmallField
end CoreLean

end
