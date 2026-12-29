module

public import CoreLean.WilsonLoop.Core.UnitLatticeHolomorphy
public import CoreLean.WilsonLoop.ForMathlib.Analysis.CStarAlgebra.Matrix.DotProduct
public import CoreLean.WilsonLoop.ForMathlib.Analysis.CStarAlgebra.Matrix.SchurTest

/-!
# The bounds of the matrix of the unit lattice at the complex pairs, uniform in the torus

The analyticity of the unit lattice of a step (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`thm:unit-lattice`(iii)) states that at the pairs `(e^{ia₀A'}U, 𝐉)` of the complex domain about
`(U, J(U))`, with `V^{(n)} = M^n(e^{ia₀A'}U)`, the form `Δ^{(n)}` is holomorphic in `(A', 𝐉)` "and
(ii) holds there": the kernel of `C^* Δ^{(n)} C` decays exponentially,
`‖Γ(b, b')‖ ≤ κ_C e^{-θ|b - b'|_∞}`, with constants depending on `L` and `G` only.  Upstream
proves this bound of the entries of its matrix `GamV` (`RetainedUnit.pair_entry_bound`,
`UnitLatticeIIIProof.lean`).

This file states it at the sequences of a step (`IsStepSequence`), as
`exists_analyticAt_GamV_of_isStepSequence` (`Core/UnitLatticeHolomorphy.lean`) states the
holomorphy, and deduces from it by the test of Schur that the matrix is bounded on `ℓ²` uniformly
in the torus, the level, the field and the pair: this is the bounded holomorphic function of the
Cauchy estimates of Supplement `S-lem:top-taylor`(ii), for the form `Γ` of the levels
(`ZeroCouplingSetting.exists_levelOperatorBounds`).

## Main statements

* `CoreLean.RetainedUnit.exists_norm_GamV_le_of_isStepSequence`: there are `a, κ_C, θ > 0` and
  `M_c ≥ L`, depending on `L` and `G` only, such that at every sequence of a step with the block
  size `M ≥ M_c`, every field `U ∈ 𝔘(α)`, `0 ≤ α`, `M α ≤ a' ≤ a`, and every pair `p` of
  `PairDomain` with `a'`, the entries of `GamV` at `p` satisfy
  `‖Γ(i, j)‖ ≤ κ_C e^{-θ|b_i - b_j|_∞}`.
* `CoreLean.RetainedUnit.exists_l2_opNorm_GamV_le_of_isStepSequence`: in the same setting, the
  `ℓ²` operator norm of `GamV` at `p` is at most a constant `W` depending on `L` and `G` only; so
  is the bilinear form, `‖x ⬝ᵥ Γ y‖ ≤ W ‖x‖₂ ‖y‖₂` (`Matrix.norm_dotProduct_mulVec_le`).

## Implementation notes

* **The hypotheses of upstream's theorem** are derived from those of a step as for the holomorphy
  (`forall_pairDomain_of_isStepSequence`).  Upstream's `unit_lattice_iii` contains the same bound
  but assumes `L ≥ 28`, which its proof does not use; `pair_entry_bound` does not.
* **The test of Schur.**  The row and column sums of `κ_C e^{-θ|b_i - b_j|_∞}` over the
  coordinates of `𝖻^*(Λ)` are at most `κ_C · 4 dim 𝔤 (2/(1 - e^{-θ/4}))⁴` (upstream's
  `sum_exp_IdxO_le`), uniformly in the torus; the test of Schur for matrices
  (`Matrix.l2_opNorm_le_of_sum_norm_apply_le`) bounds the operator norm by this sum.

## References

* Core, `thm:unit-lattice`(ii), (iii), `def:regular-pairs`, `def:unit-form`.
* Supplement (`BALABAN_SUPPLEMENT.tex`), `S-lem:top-taylor`(ii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace RetainedUnit

open Lattices MultiscaleAverages SequenceAverages RetainedGauge

variable {N : ℕ} {G : GaugeGroup N} [NeZero N] (hG : G.LieInput)

/-- **The entries of the matrix of the unit lattice at the pairs of `thm:unit-lattice`(iii)
decay exponentially, uniformly in the torus** (Core, `thm:unit-lattice`(iii): "(ii) holds
there"): for a compact connected `G` there are numbers `a, κ_C, θ > 0` and `M_c ≥ L`, depending on
`L` and `G` only, such that for every sequence of domains `S` of a step of the order `n` with the
scale factor `L` and the block size `M ≥ M_c`, every regular field `U ∈ 𝔘(α)` with `0 ≤ α`, every
`a'` with `M α ≤ a' ≤ a`, every pair `p = (A', 𝐉)` of `PairDomain` about `(U, J(U))` with `a'`, and
every set `Λ` of points of the torus, the entries of upstream's matrix `GamV` of the form on the
functions on `𝖻^*(Λ)` at `(e^{ia₀A'}U, 𝐉)`, with `V^{(n)} = M^n(e^{ia₀A'}U)` and the Dirichlet
domain the torus, satisfy `‖Γ(i, j)‖ ≤ κ_C e^{-θ|b_i - b_j|_∞}`.

This is upstream's `pair_entry_bound` at the sequences of a step
(`forall_pairDomain_of_isStepSequence`); the constants are chosen before the sequence, so the
bound is uniform in the size `m_T` of the torus, the number of the steps `k`, the level `n`, the
field, the pair and `Λ`.

Only the kernel of `C^* Δ^{(n)} C` is bounded here.  The other half of (ii) at the pairs, the
decay of the covariance `C^{(n)}(Λ) = Γ⁻¹`, is not restated; upstream proves it in
`unit_lattice_iii`, under the hypothesis `L ≥ 28`, which its proof does not use. -/
theorem exists_norm_GamV_le_of_isStepSequence [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (L : ℕ) :
    ∃ a > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ θ > (0 : ℝ), ∃ Mc ≥ L, ∀ S : SeqDom, S.L = L →
      ∀ {n : ℕ}, IsStepSequence S n Mc →
      ∀ (U : Config N (SequenceAverages.N0 S)) {α : ℝ}, 0 ≤ α → RegularField S hG U α →
      ∀ {a' : ℝ}, ((S.L ^ S.mM : ℕ) : ℝ) * α ≤ a' → a' ≤ a →
      ∀ p ∈ PairDomain hG (oldSeq S n) U a', ∀ (Λ : Set (Tor (ellT S.L S.mT)))
        (i j : IdxO hG S n Λ),
        ‖GamV hG S n Set.univ (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) •
            p.1)) p.2 (Vq (hS S) S.mT S.k (AverageHolo.moveC U
              (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)) n) Λ i j‖ ≤
          κ * Real.exp (-(θ * Blocks.dinf i.1.1.2 j.1.1.2)) := by
  -- without a sequence of domains of the scale factor `L` the statement is empty
  by_cases hL : ∃ R₀ : SeqDom, R₀.L = L
  swap
  · exact ⟨1, one_pos, 1, one_pos, 1, one_pos, L, le_rfl, fun S hSL ↦ absurd ⟨S, hSL⟩ hL⟩
  obtain ⟨R₀, rfl⟩ := hL
  obtain ⟨M₁, R₁, ϱ, a, κ, θ, ha, hκ, hθ, H⟩ :=
    pair_entry_bound hG G.isClosed_mats G.isConnected_carrier NeZero.one_le R₀
  exact ⟨a, ha, κ, hκ, θ, hθ, unitLatticeBlockSize R₀.L M₁ R₁ ϱ, le_unitLatticeBlockSize _ _ _ _,
    forall_pairDomain_of_isStepSequence hG H⟩

/-- **The matrix of the unit lattice at the pairs of `thm:unit-lattice`(iii) is bounded on `ℓ²`,
uniformly in the torus** (Core, `thm:unit-lattice`(ii), (iii); the bounded holomorphic function of
the Cauchy estimates of Supplement `S-lem:top-taylor`(ii)): for a compact connected `G` there are
numbers `a > 0`, `W ≥ 0` and `M_c ≥ L`, depending on `L` and `G` only, such that for every sequence
of domains `S` of a step of the order `n` with the scale factor `L` and the block size `M ≥ M_c`,
every regular field `U ∈ 𝔘(α)` with `0 ≤ α`, every `a'` with `M α ≤ a' ≤ a`, every pair
`p = (A', 𝐉)` of `PairDomain` about `(U, J(U))` with `a'`, and every set `Λ` of points of the
torus, upstream's matrix `GamV` of the form on the functions on `𝖻^*(Λ)` at `(e^{ia₀A'}U, 𝐉)`,
with `V^{(n)} = M^n(e^{ia₀A'}U)` and the Dirichlet domain the torus, has `ℓ²` operator norm at most
`W`.  Its bilinear form is then bounded, `‖x ⬝ᵥ Γ y‖ ≤ W ‖x‖₂ ‖y‖₂`
(`Matrix.norm_dotProduct_mulVec_le`).

The entries decay as `κ_C e^{-θ|b_i - b_j|_∞}` (`exists_norm_GamV_le_of_isStepSequence`), whose
row and column sums are at most `W = κ_C · 4 dim 𝔤 (2/(1 - e^{-θ/4}))⁴` (`sum_exp_IdxO_le`,
`Blocks.dinf_comm`), and the test of Schur applies (`Matrix.l2_opNorm_le_of_sum_norm_apply_le`).

Only the kernel of `C^* Δ^{(n)} C` is bounded here.  The other half of (ii) at the pairs, the
decay of the covariance `C^{(n)}(Λ) = Γ⁻¹`, is not restated; upstream proves it in
`unit_lattice_iii`, under the hypothesis `L ≥ 28`, which its proof does not use. -/
theorem exists_l2_opNorm_GamV_le_of_isStepSequence [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (L : ℕ) :
    ∃ a > (0 : ℝ), ∃ W ≥ (0 : ℝ), ∃ Mc ≥ L, ∀ S : SeqDom, S.L = L →
      ∀ {n : ℕ}, IsStepSequence S n Mc →
      ∀ (U : Config N (SequenceAverages.N0 S)) {α : ℝ}, 0 ≤ α → RegularField S hG U α →
      ∀ {a' : ℝ}, ((S.L ^ S.mM : ℕ) : ℝ) * α ≤ a' → a' ≤ a →
      ∀ p ∈ PairDomain hG (oldSeq S n) U a', ∀ Λ : Set (Tor (ellT S.L S.mT)),
        ‖GamV hG S n Set.univ (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) •
            p.1)) p.2 (Vq (hS S) S.mT S.k (AverageHolo.moveC U
              (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)) n) Λ‖ ≤ W := by
  obtain ⟨a, ha, κ, hκ, θ, hθ, Mc, hMc, H⟩ := exists_norm_GamV_le_of_isStepSequence hG L
  set W := κ * (4 * Module.finrank ℝ (HS hG) * (2 / (1 - Real.exp (-(θ / 4)))) ^ 4)
  have hW : 0 ≤ W := by positivity
  refine ⟨a, ha, W, hW, Mc, hMc, fun S hSL n hstep U α hα hU a' hMα ha' p hp Λ ↦ ?_⟩
  have hsum : ∀ i₀ : IdxO hG S n Λ, ∑ j : IdxO hG S n Λ,
      κ * Real.exp (-(θ * Blocks.dinf i₀.1.1.2 j.1.1.2)) ≤ W := fun i₀ ↦ by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_exp_IdxO_le hG S n Λ i₀.1.1.2 hθ) hκ.le
  refine Matrix.l2_opNorm_le_of_sum_norm_apply_le _ hW (fun i ↦ ?_) (fun j ↦ ?_)
  · exact (Finset.sum_le_sum fun j _ ↦ H S hSL hstep U hα hU hMα ha' p hp Λ i j).trans (hsum i)
  · refine (Finset.sum_le_sum fun i _ ↦ ?_).trans (hsum j)
    rw [Blocks.dinf_comm]
    exact H S hSL hstep U hα hU hMα ha' p hp Λ i j

end RetainedUnit

end CoreLean
