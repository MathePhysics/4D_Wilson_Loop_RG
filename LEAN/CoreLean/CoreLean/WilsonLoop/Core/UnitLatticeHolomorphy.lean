module

public import CoreLean.UnitLatticeIIIHolo
public import CoreLean.UnitLatticeIIIPos
public import CoreLean.WilsonLoop.Core.UnitLatticeConditions
public import CoreLean.WilsonLoop.GaugeGroup.Connected

/-!
# The holomorphy of the matrix of the unit lattice of a step, in upstream's terms

The analyticity of the unit lattice of a step (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`thm:unit-lattice`(iii)) states that at the pairs `(e^{ia₀A'}U, 𝐉)` of the domain about
`(U, J(U))` (`A'` and `𝐉` with values in `𝔤^c`, `a(x)|A'| ≤ a₉`, `a(x)³|𝐉 - J(U)| ≤ a₉`,
`a(x)²|∂A'| ≤ a₉`), with `V^{(n)} = M^n(e^{ia₀A'}U)`, the form `Δ^{(n)}` and the covariance
`C^{(n)}(Λ)` are holomorphic functions of `(A', 𝐉)`, and that the bounds of (ii) hold there.
Upstream's `GamV` is the matrix of the form `C^* Δ^{(n)} C` on the functions on `𝖻^*(Λ)` with
values in `𝔤^c`, in the coordinates of an orthonormal basis of `𝔤`; upstream proves the
holomorphy of its entries at the pairs of its `PairDomain` (`RetainedUnit.pair_entry_analytic`,
`UnitLatticeIIIHolo.lean`), at a regular field with a positive constant and a Dirichlet domain of
cells.

This file states upstream's theorem in the form of `exists_GamR_decay_of_isStepAt`
(`Core/UnitLatticeDecay.lean`): at the sequences of a step (`IsStepSequence`) with the block size
`M ≥ M_c`, `M_c = unitLatticeBlockSize` of upstream's numbers, at every regular field `U ∈ 𝔘(α)`,
`0 ≤ α`, `M α ≤ a`, the Dirichlet domain the torus.  Our form is read from these entries in
`Core/UnitFormAnalytic.lean`.

## Main statements

* `CoreLean.RetainedUnit.zero_mem_pairDomain`: the pairs `(0, 𝐉)` with `𝐉` in `𝔤^c` near `J(U)`
  lie in `PairDomain`; `zero_current_mem_pairDomain`: so does the background pair `(0, J(U))`, at
  every `a > 0`.
* `CoreLean.RetainedUnit.pos_of_mem_pairDomain`: `PairDomain U a` is empty at `a ≤ 0`.
* `CoreLean.RetainedUnit.forall_pairDomain_of_isStepSequence`: a property of the pairs proved in
  the form of upstream's statements at the pairs of `thm:unit-lattice`(iii) (`pair_entry_analytic`,
  `pair_entry_bound`) holds at the sequences of a step with the block size `M ≥ M_c`.
* `CoreLean.RetainedUnit.exists_analyticAt_GamV_of_isStepSequence`: there are `a > 0` and
  `M_c ≥ L`, depending on `L` and `G` only, such that at every sequence of a step with the block
  size `M ≥ M_c`, every field `U ∈ 𝔘(α)`, `0 ≤ α`, `M α ≤ a' ≤ a`, and every pair `p` of
  `PairDomain` with `a'`, the entries of `GamV` at `(e^{ia₀A'}U, 𝐉)` with
  `V^{(n)} = M^n(e^{ia₀A'}U)` are holomorphic in `(A', 𝐉)` at `p`, for every `Λ`.

## Implementation notes

* **The hypotheses of upstream's theorem.**  The regularity constant is made positive
  (`exists_pos_regularField_of_mul_le`); the conditions on the block size and the separation
  follow from `M ≥ M_c` (`IsStepSequence.unitLatticeBlockSize_le`); the torus is a wide Dirichlet
  domain.  Upstream's `unit_lattice_iii` assumes `L ≥ 28` besides, which its proof does not use;
  `pair_entry_analytic`, which gives the holomorphy alone, does not, and is the theorem used here.
* **The domain.**  `PairDomain` is defined by strict inequalities (`< a`), the Core's domain by
  `≤ a₉`; the open domain is the one on which holomorphy is stated, and the two agree up to the
  choice of `a`.

## References

* Core, `thm:unit-lattice`(iii), `def:regular-pairs`, `def:unit-form`, `def:step-setting`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace RetainedUnit

open Lattices MultiscaleAverages SequenceAverages RetainedGauge

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable [NeZero N] (hG : G.LieInput)

omit [NeZero N] in
/-- **The pairs `(0, 𝐉)` with `𝐉` near `J(U)` lie in the domain of `thm:unit-lattice`(iii)**
(Core, `def:regular-pairs`): if `𝐉` takes its values in `𝔤^c` and `a(x)³ |𝐉(x) - J(U)(x)| < a`
at every bond, `a(x)` the spacing of the block of `x`, then `(0, 𝐉) ∈ PairDomain U a`; the other
two quantities of the domain vanish at `A' = 0`. -/
theorem zero_mem_pairDomain {S : SeqDom} {U : Config N (SequenceAverages.N0 S)} {a : ℝ}
    (ha : 0 < a) {J : Form1 N (SequenceAverages.N0 S)}
    (hJ : ∀ μ x, J μ x ∈ G.lieC ∧ WalkLocal.vectorBlockSpacing S x ^ 3 *
      ‖J μ x - current (PairConcrete.aC S) hG U μ x‖ < a) :
    ((0 : Form1 N (SequenceAverages.N0 S)), J) ∈ PairDomain hG S U a := by
  refine ⟨fun μ x ↦ ⟨(G.lieCSubmodule hG).zero_mem, (hJ μ x).1⟩,
    fun μ x ↦ ⟨?_, (hJ μ x).2, fun ν ↦ ?_⟩⟩
  · change WalkLocal.vectorBlockSpacing S x * ‖(0 : Mat)‖ < a
    rwa [norm_zero, mul_zero]
  · change WalkLocal.vectorBlockSpacing S x ^ 2 *
      ‖((SequenceAverages.a0 S : ℝ) : ℂ)⁻¹ • (Ad (U ν x) (0 : Mat) - (0 : Mat))‖ < a
    simpa [Ad] using ha

omit [NeZero N] in
/-- **The background pair lies in the domain of `thm:unit-lattice`(iii)**: if the current `J(U)`
takes its values in `𝔤^c`, then `(0, J(U)) ∈ PairDomain U a` for every `a > 0`
(`zero_mem_pairDomain`). -/
theorem zero_current_mem_pairDomain {S : SeqDom} {U : Config N (SequenceAverages.N0 S)} {a : ℝ}
    (ha : 0 < a) (hJ : ∀ μ x, current (PairConcrete.aC S) hG U μ x ∈ G.lieC) :
    ((0 : Form1 N (SequenceAverages.N0 S)), current (PairConcrete.aC S) hG U) ∈
      PairDomain hG S U a :=
  zero_mem_pairDomain hG ha fun μ x ↦ ⟨hJ μ x, by rwa [sub_self, norm_zero, mul_zero]⟩

omit [NeZero N] in
/-- **The domain of `thm:unit-lattice`(iii) is empty at `a ≤ 0`**: a pair of `PairDomain U a`
satisfies `a(x) ‖A'(x)‖ < a` at every bond, with `a(x) > 0`. -/
theorem pos_of_mem_pairDomain {S : SeqDom} {U : Config N (SequenceAverages.N0 S)} {a : ℝ}
    {p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)}
    (hp : p ∈ PairDomain hG S U a) : 0 < a :=
  (mul_nonneg (WalkLocal.vectorBlockSpacing_pos _ _).le (norm_nonneg _)).trans_lt (hp.2 0 0).1

omit [NeZero N] in
/-- **Upstream's statements at the pairs of `thm:unit-lattice`(iii) hold at the sequences of a
step**: a property `P` of the pairs, proved in the form of upstream's `pair_entry_analytic` and
`pair_entry_bound` (at the sequences with the scale factor `L`, the block size `M ≥ M₁`, the
separation `6 L R₁ M₁ ≤ R M`, `ϱ ≤ R M`, every wide Dirichlet domain which is the torus or a union
of cells, every regular field `U ∈ 𝔘(α₀)` with `α₀ > 0` and `M α₀ ≤ a' ≤ a`, and every pair of
`PairDomain` with `a'`), holds at every sequence of a step with the block size
`M ≥ M_c = unitLatticeBlockSize L M₁ R₁ ϱ`, every field `U ∈ 𝔘(α)` with `0 ≤ α` and
`M α ≤ a' ≤ a`, and every pair of `PairDomain` with `a'`, the Dirichlet domain the torus.

The conditions on the block size and the separation follow from `M ≥ M_c`
(`IsStepSequence.unitLatticeBlockSize_le`), and the regularity constant is made positive
(`exists_pos_regularField_of_mul_le`; `PairDomain` is empty at `a' ≤ 0`,
`pos_of_mem_pairDomain`). -/
theorem forall_pairDomain_of_isStepSequence {L M₁ R₁ : ℕ} {ϱ a : ℝ}
    {P : ∀ (S : SeqDom) (n : ℕ), Set (Tor (ellT S.L S.mT)) → Config N (SequenceAverages.N0 S) →
      Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) →
      ∀ Λ : Set (Tor (ellT S.L S.mT)), IdxO hG S n Λ → IdxO hG S n Λ → Prop}
    (H : ∀ (S : SeqDom) (n : ℕ), S.L = L → n < S.k → M₁ ≤ S.L ^ S.mM →
      6 * S.L * R₁ * M₁ ≤ S.R * S.L ^ S.mM → ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      ∀ ΩD : Set (Tor (ellT S.L S.mT)), (oldSeq S n).IsWide ΩD →
        (ΩD = Set.univ ∨ ∃ C : Set (Tor (ellT S.L S.mT)),
          C ⊆ Lattices.Lat (ellT S.L S.mT) (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k 0) ∧
          ΩD = ⋃ c ∈ C, Lattices.cell (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k 0) c) →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 < α₀ → RegularField S hG U α₀ →
      ∀ {a' : ℝ}, ((S.L ^ S.mM : ℕ) : ℝ) * α₀ ≤ a' → a' ≤ a →
      ∀ p ∈ PairDomain hG (oldSeq S n) U a', ∀ (Λ : Set (Tor (ellT S.L S.mT)))
        (i j : IdxO hG S n Λ), P S n ΩD U p Λ i j) :
    ∀ S : SeqDom, S.L = L → ∀ {n : ℕ}, IsStepSequence S n (unitLatticeBlockSize L M₁ R₁ ϱ) →
      ∀ (U : Config N (SequenceAverages.N0 S)) {α : ℝ}, 0 ≤ α → RegularField S hG U α →
      ∀ {a' : ℝ}, ((S.L ^ S.mM : ℕ) : ℝ) * α ≤ a' → a' ≤ a →
      ∀ p ∈ PairDomain hG (oldSeq S n) U a', ∀ (Λ : Set (Tor (ellT S.L S.mT)))
        (i j : IdxO hG S n Λ), P S n Set.univ U p Λ i j := by
  intro S hSL n hstep U α hα hU a' hMα ha' p hp Λ i j
  rw [← hSL] at hstep
  obtain ⟨-, hM₁, hRM6, hϱ⟩ := hstep.unitLatticeBlockSize_le
  obtain ⟨α₀, hα₀, hMα₀, hU₀⟩ :=
    exists_pos_regularField_of_mul_le hG hU hMα (pos_of_mem_pairDomain hG hp)
  exact H S n hSL hstep.lt_k hM₁ hRM6 hϱ Set.univ (Or.inl rfl) (Or.inl rfl) U α₀ hα₀ hU₀ hMα₀
    ha' p hp Λ i j

/-- **`thm:unit-lattice`(iii) in upstream's terms, at the sequences of a step** (Core,
`thm:unit-lattice`(iii)): for a compact connected `G` there are numbers `a > 0` and `M_c ≥ L`,
depending on `L` and `G` only, such that for every sequence of domains `S` of a step of the order
`n` with the scale factor `L` and the block size `M ≥ M_c` (`IsStepSequence S n M_c`), every
regular field `U ∈ 𝔘(α)` of the torus with `0 ≤ α`, every `a'` with `M α ≤ a' ≤ a`, every pair `p`
of `PairDomain` about `(U, J(U))` with `a'`, and every set `Λ` of points of the torus, the entries
of upstream's matrix `GamV` of the form on the functions on `𝖻^*(Λ)` at the pair
`(e^{ia₀q.1}U, q.2)`, with `V^{(n)} = M^n(e^{ia₀q.1}U)` and the Dirichlet domain the torus, are
holomorphic functions of `q = (A', 𝐉)` at `p`.

This is upstream's `pair_entry_analytic` at the sequences of a step
(`forall_pairDomain_of_isStepSequence`). -/
theorem exists_analyticAt_GamV_of_isStepSequence [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (L : ℕ) :
    ∃ a > (0 : ℝ), ∃ Mc ≥ L, ∀ S : SeqDom, S.L = L → ∀ {n : ℕ}, IsStepSequence S n Mc →
      ∀ (U : Config N (SequenceAverages.N0 S)) {α : ℝ}, 0 ≤ α → RegularField S hG U α →
      ∀ {a' : ℝ}, ((S.L ^ S.mM : ℕ) : ℝ) * α ≤ a' → a' ≤ a →
      ∀ p ∈ PairDomain hG (oldSeq S n) U a', ∀ (Λ : Set (Tor (ellT S.L S.mT)))
        (i j : IdxO hG S n Λ),
        AnalyticAt ℂ (fun q : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) ↦
          GamV hG S n Set.univ (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) •
            q.1)) q.2 (Vq (hS S) S.mT S.k (AverageHolo.moveC U
              (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • q.1)) n) Λ i j) p := by
  -- without a sequence of domains of the scale factor `L` the statement is empty
  by_cases hL : ∃ R₀ : SeqDom, R₀.L = L
  swap
  · exact ⟨1, one_pos, L, le_rfl, fun S hSL ↦ absurd ⟨S, hSL⟩ hL⟩
  obtain ⟨R₀, rfl⟩ := hL
  obtain ⟨M₁, R₁, ϱ, a, ha, H⟩ :=
    pair_entry_analytic hG G.isClosed_mats G.isConnected_carrier NeZero.one_le R₀
  exact ⟨a, ha, unitLatticeBlockSize R₀.L M₁ R₁ ϱ, le_unitLatticeBlockSize _ _ _ _,
    forall_pairDomain_of_isStepSequence hG H⟩

end RetainedUnit

end CoreLean
