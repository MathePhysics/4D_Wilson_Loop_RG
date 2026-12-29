module

public import CoreLean.WilsonLoop.Core.CurrentLinearPart
public import CoreLean.WilsonLoop.Core.LandauConfigLine
public import CoreLean.WilsonLoop.Lattice.CurrentAnalytic

/-!
# The pairs of the complex lines in the domain of `thm:unit-lattice`(iii)

Supplement `S-lem:top-taylor`(ii) reads the operators of the unit lattice at the pairs
`(U(τ), J(τ))`, `U(τ) = e^{ia₀A(τ)}` and `J(τ) = J(U(τ))` its current: "by (i) the pair
`(U(τ), J(τ))`, with the form `A' = A(τ)`, is regular on the wide class with the constants
`(0, α₁, γ)`", `α₁ = 6B₆ρ₀` and `γ = 6B₆ρ₀ + C₈(2(6B₆ρ₀)² + (6B₆ρ₀)³)` (Core `def:regular-pairs`,
`lem:current-expansion`).  This file proves it for the complex lines of the configuration in the
Landau gauge on the tori of the chain (`ZeroCouplingSetting.IsLandauLine`), at every level: the
pair lies in upstream's domain `PairDomain` of `thm:unit-lattice`(iii) about the trivial
configuration, on the old sequence of the step of the level, with the constants of the source
(`512N` in place of `C₈ = 1024N`), uniformly in the torus, the level and the step.

## Main statements

* `CoreLean.WalkLocal.vectorBlockSpacing_le_top`, `vectorBlockSpacing_eq_top`: the spacing of a
  site is at most `a₀ L^k`, the spacing of the top level, and is that spacing at the sites of the
  top domain.
* `CoreLean.WalkLocal.landauValueNorm_le_of_pow_mul_le`: the value norm of the order `-k` from the
  bounds at the sites.
* `CoreLean.WalkLocal.landauFieldNorm_le_of_mul_le`: the field norm from the bounds in the weights
  of a larger spacing.
* `CoreLean.RetainedUnit.landauValueNorm_current_moveC_oneC_le`: for a form `A` with values in
  `𝔤^c` whose values, differences and `D^*DA` are bounded by `ε` in the weights of a spacing `W`
  above those of the sequence, the current of `e^{ia₀A}` has the norm of the order `-3` at most
  `ε + 512N(2ε² + ε³)`: the remainder of the current is bounded in the weights
  (`norm_current_expMul_oneC_sub_le_of_mul_le`).
* `CoreLean.RetainedUnit.mem_pairDomain_oneC_moveC`: such a form lies, with its current, in
  `PairDomain 1 a` for `ε + 512N(2ε² + ε³) < a` (`mem_pairDomain_of_landauFieldNorm_lt`).
* `CoreLean.WilsonLoop.ZeroCouplingSetting.IsLandauLine.mem_pairDomain`: the pair
  `(A(τ), J(e^{ia₀A(τ)}))` of a complex line lies in `PairDomain 1 a` of the old sequence of the
  step of every level `j + 1 ≤ n + 1`, as soon as `ε = B₆|τ|‖B‖_∞` is so small that
  `ε + 512N(2ε² + ε³) < a`; `exists_radius_landauLine` gives a disc on which it is.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.IsLandauLine.top_mul_norm_le`, `top_sq_mul_norm_Dfw_le`,
  `top_pow_mul_norm_Ds2_D1_le`: the values, the differences and `D^*DA` of a line in the units of
  the top level.

## Implementation notes

* **The weights.**  The sequences of the tori of the chain have a single layer: every site lies in
  the top domain, so the spacing of the norm of the line is `a₀ L^{n+1}` at every site
  (`vectorBlockSpacing_eq_top`), and the spacings of the old sequence of every level are at most it
  (`vectorBlockSpacing_le_top`).  The remainder of the current is bounded in these weights, which
  makes the bound uniform in the step: the unweighted `norm_current_expMul_oneC_sub_le` would cost
  a factor `(a(x)/a₀)³`.
* **The sequences.**  The line lives on the sequence of the top level, `levelSeqDom n`; the domain
  is that of the old sequence of the step `j` of the sequence of the level, `levelSeqDom j`.  Both
  have the fine lattice `N0` of the torus and the fine spacing `a₀` of the scales of the torus,
  which are definitionally the same.

## References

* Supplement `S-lem:top-taylor`(i), (ii).
* Core `def:regular-pairs`, `lem:current-expansion`, `eq:current-remainder`,
  `thm:unit-lattice`(iii).
-/

@[expose] public section

open Filter Metric
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

/-! ### The spacings of the top level -/

namespace WalkLocal

open Lattices

/-- The spacing of a site is at least the fine spacing `a₀`. -/
theorem a0_le_vectorBlockSpacing (S : SeqDom) (x : Site (SequenceAverages.N0 S)) :
    SequenceAverages.a0 S ≤ vectorBlockSpacing S x := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  exact le_mul_of_one_le_right (SequenceAverages.a0_pos S).le (one_le_pow₀ hL)

/-- The spacing of a site is at most `a₀ L^k`, the spacing of the top level. -/
theorem vectorBlockSpacing_le_top (S : SeqDom) (x : Site (SequenceAverages.N0 S)) :
    vectorBlockSpacing S x ≤ SequenceAverages.a0 S * (S.L : ℝ) ^ S.k := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (S.toDomSeq.sc_le x))
    (SequenceAverages.a0_pos S).le

/-- At a site of the top domain `Ω_k` the spacing is `a₀ L^k`. -/
theorem vectorBlockSpacing_eq_top (S : SeqDom) {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ S.toDomSeq.Ω S.k) :
    vectorBlockSpacing S x = SequenceAverages.a0 S * (S.L : ℝ) ^ S.k := by
  unfold vectorBlockSpacing Blocks.DomSeq.sc
  classical
  rw [Nat.findGreatest_eq hx]
  rfl

/-- **A bound of the value norm of the order `-k` from the bounds at the sites**: if
`a(x)^k ‖f_i(x)‖ ≤ M` at every site, the norm `sup a(x)^k ‖f_i(x)‖` (the weight `1`) is at most
`M`.  The converse of `vectorBlockSpacing_pow_mul_norm_le_landauValueNorm`. -/
theorem landauValueNorm_le_of_pow_mul_le [NeZero N] {S : SeqDom} {ι : Type*} [Nonempty ι] (k : ℕ)
    (f : ι → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) {M : ℝ}
    (h : ∀ i x, vectorBlockSpacing S x ^ k * ‖f i x‖ ≤ M) :
    landauValueNorm (S := S) (fun _ ↦ 1) (-k) f ≤ M :=
  landauValueNorm_le _ _ f fun i x ↦ by
    simpa [landauSiteWeight, Real.rpow_natCast] using h i x

/-- **The field norm from the bounds in the weights of a larger spacing**: if `W` is at least the
spacing of every site, and `W ‖A(x)‖ ≤ ε`, `W² ‖D_ν A_μ(x)‖ ≤ ε` at every site, the field norm of
`A` (`sup a(x)|A(x)|` and `sup a(x)²|∇_U A(x)|`) is at most `ε`. -/
theorem landauFieldNorm_le_of_mul_le [NeZero N] {S : SeqDom} {U : Config N (SequenceAverages.N0 S)}
    {A : Form1 N (SequenceAverages.N0 S)} {W ε : ℝ} (hW : ∀ x, vectorBlockSpacing S x ≤ W)
    (h₀ : ∀ μ x, W * ‖A μ x‖ ≤ ε)
    (h₁ : ∀ ν μ x, W ^ 2 * ‖Dfw (PairConcrete.aC S) U ν (A μ) x‖ ≤ ε) :
    landauFieldNorm U (fun _ ↦ 1) A ≤ ε := by
  refine max_le ?_ ?_
  · have h := landauValueNorm_le_of_pow_mul_le (S := S) 1 A fun μ x ↦ by
      rw [pow_one]
      exact (mul_le_mul_of_nonneg_right (hW x) (norm_nonneg _)).trans (h₀ μ x)
    simpa using h
  · have h := landauValueNorm_le_of_pow_mul_le (S := S) 2
      (fun p : Fin 4 × Fin 4 ↦ Dfw (PairConcrete.aC S) U p.1 (A p.2)) fun p x ↦
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (vectorBlockSpacing_pos S x).le (hW x) 2)
          (norm_nonneg _)).trans (h₁ p.1 p.2 x)
    simpa using h

end WalkLocal

/-! ### A form near `0` and its current in the domain -/

namespace RetainedUnit

open RelativeAverage WalkLocal

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : Lattices.SeqDom}
  {A : Form1 N (SequenceAverages.N0 S)} {W ε : ℝ}

/-- **The current of a form near `0`, in the weights of the regular pairs** (Core
`lem:current-expansion`, `eq:current-remainder`, `def:regular-pairs`): let `W` be at least the
spacing of every site of `S`.  If `A` takes its values in `𝔤^c` and its values, its differences
and `D^*DA` at `1` satisfy `W ‖A(x)‖ ≤ ε`, `W² ‖D_ν A_μ(x)‖ ≤ ε` and `a(x)³ ‖D^*DA(x)‖ ≤ ε`, with
`ε ≤ (48√N)⁻¹`, then the current of `e^{ia₀A}` has the norm of the order `-3` at most
`ε + 512N(2ε² + ε³)`: it is `D^*DA` plus a remainder of at most `512N(2ε² + ε³)` in the weight
`a(x)³` (`norm_current_expMul_oneC_sub_le_of_mul_le`, with `a₀ ≤ a(x) ≤ W`). -/
theorem landauValueNorm_current_moveC_oneC_le (hA : A ∈ lieForms hG)
    (hW : ∀ x, vectorBlockSpacing S x ≤ W) (h₀ : ∀ μ x, W * ‖A μ x‖ ≤ ε)
    (h₁ : ∀ ν μ x, W ^ 2 * ‖Dfw (PairConcrete.aC S) oneC ν (A μ) x‖ ≤ ε)
    (h₃ : ∀ μ x, vectorBlockSpacing S x ^ 3 *
      ‖Ds2 (PairConcrete.aC S) oneC (D1 (PairConcrete.aC S) oneC A) μ x‖ ≤ ε)
    (hε : ε ≤ 1 / (48 * Real.sqrt N)) :
    landauValueNorm (S := S) (fun _ ↦ 1) (-3)
        (current (PairConcrete.aC S) hG (AverageHolo.moveC oneC (PairConcrete.aC S • A))) ≤
      ε + 512 * N * (2 * ε ^ 2 + ε ^ 3) := by
  have hA' := (mem_lieForms hG).1 hA
  have ha0 : PairConcrete.aC S ≠ 0 :=
    Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  have ha₀ : ‖PairConcrete.aC S‖ ≤ W := by
    obtain ⟨x⟩ : Nonempty (Site (SequenceAverages.N0 S)) := inferInstance
    rw [PairConcrete.aC, Complex.norm_real, Real.norm_of_nonneg (SequenceAverages.a0_pos S).le]
    exact (a0_le_vectorBlockSpacing S x).trans (hW x)
  have hmove : AverageHolo.moveC oneC (PairConcrete.aC S • A) =
      expMul (PairConcrete.aC S) A oneC := by
    funext ν y
    simp [AverageHolo.moveC, expMul, mul_smul]
  rw [hmove]
  refine landauValueNorm_le_of_pow_mul_le 3 _ fun μ x ↦ ?_
  have hw := vectorBlockSpacing_pos S x
  have hrem := WilsonLoop.norm_current_expMul_oneC_sub_le_of_mul_le _ hG ha0 hA' ha₀ h₀ h₁ hε μ x
  have hrem' : vectorBlockSpacing S x ^ 3 *
      ‖current (PairConcrete.aC S) hG (expMul (PairConcrete.aC S) A oneC) μ x -
        WilsonLoop.dStarD (PairConcrete.aC S) oneC A μ x‖ ≤ 512 * N * (2 * ε ^ 2 + ε ^ 3) :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le (hW x) 3) (norm_nonneg _)).trans hrem
  have htri := norm_le_insert' (current (PairConcrete.aC S) hG
    (expMul (PairConcrete.aC S) A oneC) μ x) (WilsonLoop.dStarD (PairConcrete.aC S) oneC A μ x)
  have h3 := h₃ μ x
  rw [← WilsonLoop.dStarD_apply] at h3
  calc vectorBlockSpacing S x ^ 3 *
        ‖current (PairConcrete.aC S) hG (expMul (PairConcrete.aC S) A oneC) μ x‖
      ≤ vectorBlockSpacing S x ^ 3 * ‖WilsonLoop.dStarD (PairConcrete.aC S) oneC A μ x‖ +
        vectorBlockSpacing S x ^ 3 *
          ‖current (PairConcrete.aC S) hG (expMul (PairConcrete.aC S) A oneC) μ x -
            WilsonLoop.dStarD (PairConcrete.aC S) oneC A μ x‖ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left htri (by positivity)
    _ ≤ ε + 512 * N * (2 * ε ^ 2 + ε ^ 3) := add_le_add h3 hrem'

/-- **A form near `0` and its current lie in the domain of `thm:unit-lattice`(iii) about `1`**
(Core `def:regular-pairs`, `lem:current-expansion`): under the hypotheses of
`landauValueNorm_current_moveC_oneC_le`, with `ε + 512N(2ε² + ε³) < a`, the pair `(A, J(e^{ia₀A}))`
lies in `PairDomain 1 a` (`mem_pairDomain_of_landauFieldNorm_lt`): the field norm of `A` is at most
`ε`, the norm of the order `-3` of the current at most `ε + 512N(2ε² + ε³)`, and `J(1) = 0`. -/
theorem mem_pairDomain_oneC_moveC (hA : A ∈ lieForms hG) {a : ℝ}
    (hW : ∀ x, vectorBlockSpacing S x ≤ W) (h₀ : ∀ μ x, W * ‖A μ x‖ ≤ ε)
    (h₁ : ∀ ν μ x, W ^ 2 * ‖Dfw (PairConcrete.aC S) oneC ν (A μ) x‖ ≤ ε)
    (h₃ : ∀ μ x, vectorBlockSpacing S x ^ 3 *
      ‖Ds2 (PairConcrete.aC S) oneC (D1 (PairConcrete.aC S) oneC A) μ x‖ ≤ ε)
    (hε : ε ≤ 1 / (48 * Real.sqrt N)) (hεa : ε + 512 * N * (2 * ε ^ 2 + ε ^ 3) < a) :
    (A, current (PairConcrete.aC S) hG (AverageHolo.moveC oneC (PairConcrete.aC S • A))) ∈
      PairDomain hG S oneC a := by
  have hA' := (mem_lieForms hG).1 hA
  have hε₀ : 0 ≤ ε := by
    obtain ⟨x⟩ : Nonempty (Site (SequenceAverages.N0 S)) := inferInstance
    exact (mul_nonneg ((vectorBlockSpacing_pos S x).le.trans (hW x)) (norm_nonneg _)).trans
      (h₀ 0 x)
  have hR : 0 ≤ 512 * (N : ℝ) * (2 * ε ^ 2 + ε ^ 3) := by positivity
  -- the field norm of `A`
  have hF : landauFieldNorm oneC (fun _ ↦ 1) A ≤ ε := landauFieldNorm_le_of_mul_le hW h₀ h₁
  refine mem_pairDomain_of_landauFieldNorm_lt hG (fun μ x ↦ ⟨hA' μ x, current_mem_lieC _ hG
    (AverageHolo.moveC_mem_complexified hG (fun _ _ ↦ G.complexified.one_mem)
      (fun ν y ↦ (G.lieCSubmodule hG).smul_mem _ (hA' ν y))) μ x⟩) (hF.trans_lt (by linarith)) ?_
  rw [current_oneC, sub_zero]
  exact (landauValueNorm_current_moveC_oneC_le hG hA hW h₀ h₁ h₃ hε).trans_lt hεa

end RetainedUnit

/-! ### The pairs of the complex lines -/

namespace WilsonLoop.ZeroCouplingSetting

open RelativeAverage _root_.CoreLean.GaugeGroup

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  {P : ZeroCouplingSetting G L} {n m : ℕ}
  {B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace}
  {ρ B₆ : ℝ} {A : ℂ → Form1 N (SequenceAverages.N0 (P.levelSeqDom n m n le_rfl))}

/-- Every site of the torus lies in the top domain of the sequence of the top level. -/
theorem mem_toDomSeq_Ω_levelSeqDom_top
    (x : Site (SequenceAverages.N0 (P.levelSeqDom n m n le_rfl))) :
    x ∈ (P.levelSeqDom n m n le_rfl).toDomSeq.Ω (P.levelSeqDom n m n le_rfl).k := by
  rw [DomainSeq.mem_toSeqDom_toDomSeq_Ω]
  unfold levelTorus DomainSeq.torus
  simp

/-- At every site of the sequence of the top level the spacing is that of the top level. -/
theorem vectorBlockSpacing_levelSeqDom_top_eq_mul
    (x : Site (SequenceAverages.N0 (P.levelSeqDom n m n le_rfl))) :
    WalkLocal.vectorBlockSpacing (P.levelSeqDom n m n le_rfl) x =
      SequenceAverages.a0 (P.levelSeqDom n m n le_rfl) *
        ((P.levelSeqDom n m n le_rfl).L : ℝ) ^ (P.levelSeqDom n m n le_rfl).k :=
  WalkLocal.vectorBlockSpacing_eq_top _ (mem_toDomSeq_Ω_levelSeqDom_top x)

/-- **The line in the units of the top level** (Supplement `S-lem:top-taylor`(i)):
`a_{n+1} ‖A(τ)‖_∞ ≤ B₆|τ|‖B‖_∞`. -/
theorem IsLandauLine.top_mul_norm_le (h : P.IsLandauLine n m B ρ B₆ A) {τ : ℂ}
    (hτ : τ ∈ ball (0 : ℂ) ρ) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 (P.levelSeqDom n m n le_rfl))) :
    SequenceAverages.a0 (P.levelSeqDom n m n le_rfl) *
        ((P.levelSeqDom n m n le_rfl).L : ℝ) ^ (P.levelSeqDom n m n le_rfl).k * ‖A τ μ x‖ ≤
      B₆ * ‖τ‖ * ‖B‖ := by
  rw [← vectorBlockSpacing_levelSeqDom_top_eq_mul x]
  exact ((WalkLocal.vectorBlockSpacing_mul_norm_le_landauFieldNorm oneC (A τ) μ x).trans
    (RetainedVariational.landauFieldNorm_le_backgroundFieldNorm _ _)).trans (h.norm_le τ hτ)

/-- **The differences of the line in the units of the top level** (Supplement
`S-lem:top-taylor`(i)): `a_{n+1}² ‖∇A(τ)‖_∞ ≤ B₆|τ|‖B‖_∞`. -/
theorem IsLandauLine.top_sq_mul_norm_Dfw_le (h : P.IsLandauLine n m B ρ B₆ A) {τ : ℂ}
    (hτ : τ ∈ ball (0 : ℂ) ρ) (ν μ : Fin 4)
    (x : Site (SequenceAverages.N0 (P.levelSeqDom n m n le_rfl))) :
    (SequenceAverages.a0 (P.levelSeqDom n m n le_rfl) *
        ((P.levelSeqDom n m n le_rfl).L : ℝ) ^ (P.levelSeqDom n m n le_rfl).k) ^ 2 *
        ‖Dfw (PairConcrete.aC (P.levelSeqDom n m n le_rfl)) oneC ν (A τ μ) x‖ ≤
      B₆ * ‖τ‖ * ‖B‖ := by
  rw [← vectorBlockSpacing_levelSeqDom_top_eq_mul x]
  exact ((WalkLocal.vectorBlockSpacing_sq_mul_norm_Dfw_le_landauFieldNorm oneC (A τ) ν μ x).trans
    (RetainedVariational.landauFieldNorm_le_backgroundFieldNorm _ _)).trans (h.norm_le τ hτ)

/-- **`D^*D` of the line in the units of the top level** (Supplement `S-lem:top-taylor`(i)):
`a_{n+1}³ ‖D^*DA(τ)‖_∞ ≤ B₆|τ|‖B‖_∞`. -/
theorem IsLandauLine.top_pow_mul_norm_Ds2_D1_le (h : P.IsLandauLine n m B ρ B₆ A) {τ : ℂ}
    (hτ : τ ∈ ball (0 : ℂ) ρ) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 (P.levelSeqDom n m n le_rfl))) :
    (SequenceAverages.a0 (P.levelSeqDom n m n le_rfl) *
        ((P.levelSeqDom n m n le_rfl).L : ℝ) ^ (P.levelSeqDom n m n le_rfl).k) ^ 3 *
        ‖Ds2 (PairConcrete.aC (P.levelSeqDom n m n le_rfl)) oneC
          (D1 (PairConcrete.aC (P.levelSeqDom n m n le_rfl)) oneC (A τ)) μ x‖ ≤
      B₆ * ‖τ‖ * ‖B‖ := by
  rw [← vectorBlockSpacing_levelSeqDom_top_eq_mul x]
  exact ((WalkLocal.vectorBlockSpacing_pow_mul_norm_le_landauValueNorm
    (S := P.levelSeqDom n m n le_rfl) 3 (Ds2 (PairConcrete.aC (P.levelSeqDom n m n le_rfl)) oneC
      (D1 (PairConcrete.aC (P.levelSeqDom n m n le_rfl)) oneC (A τ))) μ x).trans
    (RetainedVariational.landauValueNorm_Ds2_D1_le_backgroundFieldNorm _ _)).trans (h.norm_le τ hτ)

/-- **The pair of a complex line lies in the domain of `thm:unit-lattice`(iii) at every level**
(Supplement `S-lem:top-taylor`(ii): "by (i) the pair `(U(τ), J(τ))` ... is regular on the wide
class with the constants `(0, α₁, γ)`"; Core `def:regular-pairs`, `lem:current-expansion`): for a
complex line `A` through `B` on the disc of radius `ρ` with the constant `B₆` (`IsLandauLine`), a
point `τ` of the disc and `ε = B₆|τ|‖B‖_∞` with `ε ≤ (48√N)⁻¹` and `ε + 512N(2ε² + ε³) < a`, the
pair `(A(τ), J(e^{ia₀A(τ)}))` lies in the domain `PairDomain 1 a` of the old sequence of the step
`j` of the sequence of every level `j + 1 ≤ n + 1`.  The condition on `τ` does not depend on the
torus, the level nor the step. -/
theorem IsLandauLine.mem_pairDomain (h : P.IsLandauLine n m B ρ B₆ A) {j : ℕ} (hj : j ≤ n)
    {τ : ℂ} (hτ : τ ∈ ball (0 : ℂ) ρ) {a : ℝ} (hε : B₆ * ‖τ‖ * ‖B‖ ≤ 1 / (48 * Real.sqrt N))
    (ha : B₆ * ‖τ‖ * ‖B‖ + 512 * N * (2 * (B₆ * ‖τ‖ * ‖B‖) ^ 2 + (B₆ * ‖τ‖ * ‖B‖) ^ 3) < a) :
    (A τ, current (PairConcrete.aC (RetainedUnit.oldSeq (P.levelSeqDom n m j hj) j))
      G.lieInput_of_compactSpace (AverageHolo.moveC oneC
        (PairConcrete.aC (RetainedUnit.oldSeq (P.levelSeqDom n m j hj) j) • A τ))) ∈
      RetainedUnit.PairDomain G.lieInput_of_compactSpace
        (RetainedUnit.oldSeq (P.levelSeqDom n m j hj) j) oneC a := by
  have hW := fun x ↦ (RetainedUnit.vectorBlockSpacing_oldSeq_le (P.levelSeqDom n m j hj) j x).trans
    (WalkLocal.vectorBlockSpacing_le_top (P.levelSeqDom n m j hj) x)
  exact RetainedUnit.mem_pairDomain_oneC_moveC
    (S := RetainedUnit.oldSeq (P.levelSeqDom n m j hj) j) _ (h.mem_lieForms τ hτ) hW
    (h.top_mul_norm_le hτ) (h.top_sq_mul_norm_Dfw_le hτ) (fun μ x ↦
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (WalkLocal.vectorBlockSpacing_pos _ x).le
        (hW x) 3) (norm_nonneg _)).trans (h.top_pow_mul_norm_Ds2_D1_le hτ μ x)) hε ha

/-- **A disc on which the pairs of the complex lines are small** (Supplement `S-lem:top-taylor`(ii),
"we choose `ρ₀` so small that"): for `ρ₀ > 0`, `B₆ ≥ 0` and `a > 0` there is a radius `0 < ρ ≤ ρ₀`,
depending on them and on `N` only, such that `ε = B₆|τ|b`, `0 ≤ b ≤ 1`, satisfies for `|τ| < ρ` the
two conditions `ε ≤ (48√N)⁻¹` and `ε + 512N(2ε² + ε³) < a` of `IsLandauLine.mem_pairDomain`. -/
theorem exists_radius_landauLine (N : ℕ) [NeZero N] {ρ₀ B₆ a : ℝ} (hρ₀ : 0 < ρ₀) (hB₆ : 0 ≤ B₆)
    (ha : 0 < a) :
    ∃ ρ > (0 : ℝ), ρ ≤ ρ₀ ∧ ∀ τ ∈ ball (0 : ℂ) ρ, ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
      B₆ * ‖τ‖ * b ≤ 1 / (48 * Real.sqrt N) ∧
        B₆ * ‖τ‖ * b + 512 * N * (2 * (B₆ * ‖τ‖ * b) ^ 2 + (B₆ * ‖τ‖ * b) ^ 3) < a := by
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  set δ := min (1 / (48 * Real.sqrt N)) (min 1 (a / (2 * (1 + 1536 * N))))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min one_pos (by positivity))
  -- every `ε ∈ [0, δ]` satisfies the conditions of `IsLandauLine.mem_pairDomain`
  have hsmall : ∀ ε : ℝ, 0 ≤ ε → ε ≤ δ →
      ε ≤ 1 / (48 * Real.sqrt N) ∧ ε + 512 * N * (2 * ε ^ 2 + ε ^ 3) < a := fun ε hε₀ hεδ ↦ by
    have h1 : ε ≤ 1 := hεδ.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : ε * (2 * (1 + 1536 * N)) ≤ a :=
      (le_div_iff₀ (by positivity)).1 (hεδ.trans ((min_le_right _ _).trans (min_le_right _ _)))
    refine ⟨hεδ.trans (min_le_left _ _), ?_⟩
    have h3 : 2 * ε ^ 2 + ε ^ 3 ≤ 3 * ε := by nlinarith [mul_le_mul_of_nonneg_left h1 hε₀]
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 512 * N)]
  refine ⟨min ρ₀ (δ / (B₆ + 1)), lt_min hρ₀ (div_pos hδ (by linarith)), min_le_left _ _,
    fun τ hτ b hb₀ hb ↦ ?_⟩
  have hτρ := mem_ball_zero_iff.1 hτ
  have h₀ : 0 ≤ B₆ * ‖τ‖ * b := by positivity
  have h₁ : B₆ * ‖τ‖ * b ≤ δ := by
    refine (mul_le_of_le_one_right (by positivity) hb).trans ?_
    calc B₆ * ‖τ‖ ≤ B₆ * (δ / (B₆ + 1)) :=
          mul_le_mul_of_nonneg_left (hτρ.le.trans (min_le_right _ _)) hB₆
      _ ≤ δ := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith)]
          nlinarith
  exact hsmall _ h₀ h₁
end WilsonLoop.ZeroCouplingSetting

end CoreLean
