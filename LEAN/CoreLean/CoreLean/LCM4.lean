module

public import CoreLean.LCM3
public import CoreLean.LP4a

@[expose] public section

/-! # `lem:critical-membership`, LCM4: the size of the current

Proof of `lem:critical-membership`: "In (iii) the plaquettes are those of (i), and `J(U)` is of the size `α₀` by the
first property after Definition `def:local-divergence-form`": with `K = 0`, `ψ = 0`, `p = J(U)`, the size is
`a_j³‖J(U)‖_∞ ≤ α₀` on the interior bonds of `X`. The proof of `cube_second_size` (LP4a) with the unit `a_j` of the
scale in place of the units of the bonds.
* `second_size_of_bound`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **A form bounded by `α₀a_j^{-3}` on the bonds of `X` is of the size `α₀` at scale `j` on `X`**, with `K = 0`,
`ψ = 0`, `p = J`. -/
theorem second_size_of_bound (S : SeqDom) (hG : G.LieInput) (βd : ℝ) (X : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 S)) (J : Form1 N (SequenceAverages.N0 S)) {j : ℕ} {c₀ : ℝ}
    (hc₀ : 0 ≤ c₀) (hJl : ∀ μ x, J μ x ∈ G.lieC)
    (hJ : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → sp S.L S.k j ^ 3 * ‖J μ x‖ ≤ c₀) :
    IsOfSize S hG βd X U j c₀ (formValue S X (restrictForm S X J)) := by
  classical
  have hl := Lattices.sp_pos (k := S.k) S.Lpos j
  have hl3 : 0 < sp S.L S.k j ^ 3 := by positivity
  set p := formValue S X (restrictForm S X J) with hp
  refine ⟨hc₀, 0, 0, p, ⟨fun _ _ _ _ _ => (G.lieCSubmodule hG).zero_mem, fun _ _ => (G.lieCSubmodule hG).zero_mem,
    fun μ x hI => ?_, fun μ x _ => ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ _ _ => neg_zero.symm⟩⟩
  · have hb : (μ, x) ∈ supportBondSet S (fineSet S X) := hI.1
    simp only [p, formValue, dif_pos hb, restrictForm]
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
      simp only [p, formValue, dif_pos hb, restrictForm]
      rw [le_div_iff₀ hl3, mul_comm]
      exact hJ q.1 q.2 hI.1
    have := mul_le_mul_of_nonneg_left hsup hl3.le
    rwa [mul_div_cancel₀ _ hl3.ne'] at this

end RetainedSmallField
end CoreLean

end
