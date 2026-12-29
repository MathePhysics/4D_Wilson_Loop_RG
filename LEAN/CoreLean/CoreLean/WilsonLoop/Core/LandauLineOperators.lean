module

public import CoreLean.WilsonLoop.Core.LandauLinePairDomain
public import CoreLean.WilsonLoop.Core.RegularFieldLandauOperators

/-!
# The Landau operators along the complex lines of the background

Supplement `S-lem:top-taylor`(ii): along a complex line `A(τ) = 𝓗_k(τB)` of the background the pair
`(U(τ), J(τ))`, `U(τ) = e^{ia₀A(τ)}`, is regular on the wide class of the gauge field `1` with the
constants `(0, α₁, γ)`, so that Core `thm:landau-operators` gives the operators of the pair, their
holomorphy in the pair and their kernel bounds, uniformly in `τ`.  This file proves this part of
`S-lem:top-taylor`(ii) for the lines on the tori of the chain (`ZeroCouplingSetting.IsLandauLine`):
the operators `G`, `H` and `(QGQ^*)⁻¹` of `thm:landau-operators`.

**The rest of `S-lem:top-taylor`(ii) is open**: the operators `Q`, `Q'`, `G'`, `(Q'G'²Q'^*)⁻¹` and
`R` at the pair (Core `lem:average-kernels`, `thm:propagators`(iv), (vi), (vii)), the holomorphy of
the operators in `τ`, and the bounds `‖X^{[n]}‖ ≤ C β_n` of their coefficients.

## Main statements

* `ZeroCouplingSetting.exists_retainedLandauOperatorsAt_isLandauLine`: the conclusion of
  `thm:landau-operators` at the pairs `(e^{ia₀A(τ)}, J)` with an independent small current `J`, on
  a disc and with constants which do not depend on the level, the torus, the field nor the sequence.
* `ZeroCouplingSetting.exists_retainedLandauOperatorsAt_isLandauLine_current`: the same at the
  current `J(τ)` of `e^{ia₀A(τ)}`.

## Implementation notes

*The sequence.*  The line lives on the sequence of the top level.  The operators are those of any
sequence of domains `D` over the scales of the torus with the block size and the separation of the
setting; the fine lattice is the same.  The torus sequences of all the orders `j ≤ n + 1`
(`DomainSeq.torus`) are among them, the order `n + 1` of the top level included.

*The disc.*  The field `B` is arbitrary and the condition is `|τ|‖B‖_∞ < ρ`.  This is
the source's disc `|τ| ≤ ρ₀/‖b‖`, as `‖B‖_∞ ≤ 2‖b‖` for its plane wave.  The line `A(τ)` is given on
a disc of any radius `r`, and `τ` lies in it.

*The current.*  The source takes `J = J(τ)`.  Upstream's theorem has an arbitrary current, and the
expansions in the current at a fixed configuration use this.

## References

* Supplement `S-lem:top-taylor`(i), (ii).
* Core `def:regular-pairs`, `thm:landau-operators`(i), (iii), `lem:current-expansion`.
-/

@[expose] public section

open Filter Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open RelativeAverage WalkLocal RetainedVariational _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace

section Line

variable {P : ZeroCouplingSetting G L} {n m : ℕ}
  {B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace}
  {ρ B₆ : ℝ} {A : ℂ → Form1 N (SequenceAverages.N0 (P.levelSeqDom n m n le_rfl))}
  (D : DomainSeq (P.chainScales n m) P.e Scales.le_mT_torusChain P.R)

/-- **The form of a complex line is regular about `1`** (Supplement `S-lem:top-taylor`(ii); Core
`def:regular-pairs`(iii)), with the constant `B₆|τ|‖B‖_∞`, on every sequence of domains of the
torus. -/
theorem IsLandauLine.regCovFieldOn (h : P.IsLandauLine n m B ρ B₆ A) {τ : ℂ}
    (hτ : τ ∈ ball (0 : ℂ) ρ) :
    RegCovFieldOn D.toSeqDom Set.univ (oneC : Config N (SequenceAverages.N0 D.toSeqDom))
      (PairConcrete.aC D.toSeqDom • A τ) (B₆ * ‖τ‖ * ‖B‖) :=
  reg_cov_field_of_landau_norm D.toSeqDom oneC (A τ)
    (landauFieldNorm_le_of_mul_le (vectorBlockSpacing_le_top D.toSeqDom)
      (h.top_mul_norm_le hτ) (h.top_sq_mul_norm_Dfw_le hτ))

/-- **The current of a complex line in the units of a sequence of domains** (Supplement
`S-lem:top-taylor`(i), (ii); Core `lem:current-expansion`): with `ε = B₆|τ|‖B‖_∞ ≤ (48√N)⁻¹`,
`a(x)³ ‖J(τ)(x)‖ ≤ ε + 512N(2ε² + ε³)`. -/
theorem IsLandauLine.vectorBlockSpacing_pow_mul_norm_current_le (h : P.IsLandauLine n m B ρ B₆ A)
    {τ : ℂ} (hτ : τ ∈ ball (0 : ℂ) ρ) (hε : B₆ * ‖τ‖ * ‖B‖ ≤ 1 / (48 * Real.sqrt N))
    (μ : Fin 4) (x : Site (SequenceAverages.N0 D.toSeqDom)) :
    vectorBlockSpacing D.toSeqDom x ^ 3 * ‖current (PairConcrete.aC D.toSeqDom) h𝔤
        (AverageHolo.moveC oneC (PairConcrete.aC D.toSeqDom • A τ)) μ x‖ ≤
      B₆ * ‖τ‖ * ‖B‖ + 512 * N * (2 * (B₆ * ‖τ‖ * ‖B‖) ^ 2 + (B₆ * ‖τ‖ * ‖B‖) ^ 3) := by
  have hW : ∀ x, vectorBlockSpacing D.toSeqDom x ≤
      SequenceAverages.a0 (P.levelSeqDom n m n le_rfl) *
        ((P.levelSeqDom n m n le_rfl).L : ℝ) ^ (P.levelSeqDom n m n le_rfl).k :=
    vectorBlockSpacing_le_top D.toSeqDom
  have h₃ : ∀ μ x, vectorBlockSpacing D.toSeqDom x ^ 3 * ‖Ds2 (PairConcrete.aC D.toSeqDom) oneC
      (D1 (PairConcrete.aC D.toSeqDom) oneC (A τ)) μ x‖ ≤ B₆ * ‖τ‖ * ‖B‖ := fun μ x ↦
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (vectorBlockSpacing_pos _ x).le (hW x) 3)
      (norm_nonneg _)).trans (h.top_pow_mul_norm_Ds2_D1_le hτ μ x)
  have hJ := RetainedUnit.landauValueNorm_current_moveC_oneC_le (S := D.toSeqDom) h𝔤
    (h.mem_lieForms τ hτ) hW (h.top_mul_norm_le hτ) (h.top_sq_mul_norm_Dfw_le hτ) h₃ hε
  exact (vectorBlockSpacing_pow_mul_norm_le_landauValueNorm (S := D.toSeqDom) 3 _ μ x).trans hJ

end Line

/-- The radius `ρ` of `|τ|‖B‖_∞ < ρ` on which a line is small enough (`exists_radius_landauLine` at
the field `B/‖B‖_∞`). -/
private theorem exists_radius_landauLine_mul (N : ℕ) [NeZero N] {B₆ a : ℝ} (hB₆ : 0 ≤ B₆)
    (ha : 0 < a) :
    ∃ ρ > (0 : ℝ), ∀ (τ : ℂ) (b : ℝ), 0 ≤ b → ‖τ‖ * b < ρ →
      B₆ * ‖τ‖ * b ≤ 1 / (48 * Real.sqrt N) ∧
        B₆ * ‖τ‖ * b + 512 * N * (2 * (B₆ * ‖τ‖ * b) ^ 2 + (B₆ * ‖τ‖ * b) ^ 3) < a := by
  obtain ⟨ρ, hρ, -, h⟩ := exists_radius_landauLine N one_pos hB₆ ha
  refine ⟨ρ, hρ, fun τ b hb hτ ↦ ?_⟩
  have hn : ‖((‖τ‖ * b : ℝ) : ℂ)‖ = ‖τ‖ * b := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have := h ((‖τ‖ * b : ℝ) : ℂ) (by rwa [mem_ball_zero_iff, hn]) 1 zero_le_one le_rfl
  rwa [hn, mul_one, ← mul_assoc] at this

/-- **`thm:landau-operators` along the complex lines of the background** (the part of Supplement
`S-lem:top-taylor`(ii) on `G`, `H` and `(QGQ^*)⁻¹`, without the holomorphy in `τ` and the bounds of
the coefficients; Core `thm:landau-operators`(i), (iii)): there are the constants `K` of
`thm:landau-operators` and `a > 0`, depending on `L` and `G` only, and for a constant `B₆` a radius
`ρ > 0`, such that in the regime, for every complex line `A(τ)` through any field `B` on every torus
of the chain, every sequence of domains `D` of the torus, every `τ` in the disc of the line with
`|τ|‖B‖_∞ < ρ` and every current `J` with values in `𝔤^c` and `a(x)³ ‖J(x)‖ ≤ γ ≤ a`, the conclusion
of `thm:landau-operators` holds at the pair `(e^{ia₀A(τ)}, J)` about the gauge field `1`: the
operators exist, are holomorphic in the pair, and have the kernel bounds with the constants `K`. -/
theorem exists_retainedLandauOperatorsAt_isLandauLine [ConnectedSpace G.carrier] :
    ∃ K : LandauOperatorsConstants, ∃ a > (0 : ℝ), ∀ {B₆ : ℝ}, 0 ≤ B₆ →
      ∃ ρ > (0 : ℝ), ∀ᶠ P in regime G L, ∀ (n m : ℕ)
        {B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
          LieSpace G.lieInput_of_compactSpace}
        {A : ℂ → Form1 N (SequenceAverages.N0 (P.levelSeqDom n m n le_rfl))} {r : ℝ},
        P.IsLandauLine n m B r B₆ A →
        ∀ (D : DomainSeq (P.chainScales n m) P.e Scales.le_mT_torusChain P.R),
        ∀ τ ∈ ball (0 : ℂ) r, ‖τ‖ * ‖B‖ < ρ →
        ∀ (J : Form1 N (SequenceAverages.N0 D.toSeqDom)) {γ : ℝ},
          0 ≤ γ → γ ≤ a → (∀ μ x, J μ x ∈ G.lieC) →
          (∀ μ x, vectorBlockSpacing D.toSeqDom x ^ 3 * ‖J μ x‖ ≤ γ) →
          RetainedLandauOperatorsAt (S := D.toSeqDom) G.lieInput_of_compactSpace Set.univ oneC
            (PairConcrete.aC D.toSeqDom • A τ) J γ K.δ K.B K.Bβ K.Bmix := by
  obtain ⟨K, a, ha, Mc, -, H⟩ := exists_retainedLandauOperatorsAt_of_regularField (G := G) h𝔤 L
  refine ⟨K, a / 2, half_pos ha, fun {B₆} hB₆ ↦ ?_⟩
  obtain ⟨ρ, hρ, hsmall⟩ := exists_radius_landauLine_mul N hB₆ (half_pos ha)
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [eventually_regime_iff.2 ⟨1, one_pos, Mc, fun P _ h ↦ h⟩]
    with P hP n m B A r hA D τ hτ hτB J γ hγ hγa hJl hJ
  have hε₀ : 0 ≤ B₆ * ‖τ‖ * ‖B‖ := by positivity
  have hε := (hsmall τ ‖B‖ (norm_nonneg _) hτB).2
  have hr : 0 ≤ 512 * (N : ℝ) * (2 * (B₆ * ‖τ‖ * ‖B‖) ^ 2 + (B₆ * ‖τ‖ * ‖B‖) ^ 3) := by positivity
  exact H D.toSeqDom rfl hP oneC le_rfl ha.le (RetainedGauge.regular_oneC D.toSeqDom h𝔤 0 le_rfl)
    _ J hε₀ hγ (by linarith) (hA.regCovFieldOn D hτ)
    (fun μ x ↦ (G.lieCSubmodule h𝔤).smul_mem _ ((mem_lieForms h𝔤).1 (hA.mem_lieForms τ hτ) μ x))
    hJl hJ

/-- **`thm:landau-operators` at the pairs `(U(τ), J(τ))` of the background** (the part of Supplement
`S-lem:top-taylor`(ii) on `G`, `H` and `(QGQ^*)⁻¹`, without the holomorphy in `τ` and the bounds of
the coefficients): the case of `exists_retainedLandauOperatorsAt_isLandauLine` where `J(τ)` is the
current of `U(τ) = e^{ia₀A(τ)}`.  The field `B` is arbitrary, and `τ`
is restricted by `|τ|‖B‖_∞ < ρ`, with a radius which depends on `B₆`, `L` and `G` only. -/
theorem exists_retainedLandauOperatorsAt_isLandauLine_current [ConnectedSpace G.carrier] :
    ∃ K : LandauOperatorsConstants, ∃ a > (0 : ℝ), ∀ {B₆ : ℝ}, 0 ≤ B₆ →
      ∃ ρ > (0 : ℝ), ∀ᶠ P in regime G L, ∀ (n m : ℕ)
        {B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
          LieSpace G.lieInput_of_compactSpace}
        {A : ℂ → Form1 N (SequenceAverages.N0 (P.levelSeqDom n m n le_rfl))} {r : ℝ},
        P.IsLandauLine n m B r B₆ A →
        ∀ (D : DomainSeq (P.chainScales n m) P.e Scales.le_mT_torusChain P.R),
        ∀ τ ∈ ball (0 : ℂ) r, ‖τ‖ * ‖B‖ < ρ →
          RetainedLandauOperatorsAt (S := D.toSeqDom) G.lieInput_of_compactSpace Set.univ oneC
            (PairConcrete.aC D.toSeqDom • A τ)
            (current (PairConcrete.aC D.toSeqDom) G.lieInput_of_compactSpace
              (AverageHolo.moveC oneC (PairConcrete.aC D.toSeqDom • A τ)))
            a K.δ K.B K.Bβ K.Bmix := by
  obtain ⟨K, a, ha, H⟩ := exists_retainedLandauOperatorsAt_isLandauLine (G := G) (L := L)
  refine ⟨K, a, ha, fun {B₆} hB₆ ↦ ?_⟩
  obtain ⟨ρ₁, hρ₁, H⟩ := H hB₆
  obtain ⟨ρ₂, hρ₂, hsmall⟩ := exists_radius_landauLine_mul N hB₆ ha
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, ?_⟩
  filter_upwards [H] with P H n m B A r hA D τ hτ hτB
  obtain ⟨hε, hεa⟩ := hsmall τ ‖B‖ (norm_nonneg _) (hτB.trans_le (min_le_right _ _))
  have hAl := (mem_lieForms h𝔤).1 (hA.mem_lieForms τ hτ)
  exact H n m hA D τ hτ (hτB.trans_le (min_le_left _ _)) _ ha.le le_rfl
    (current_mem_lieC _ h𝔤 (AverageHolo.moveC_mem_complexified h𝔤
      (fun _ _ ↦ G.complexified.one_mem) fun ν y ↦ (G.lieCSubmodule h𝔤).smul_mem _ (hAl ν y)))
    fun μ x ↦ (hA.vectorBlockSpacing_pow_mul_norm_current_le D hτ hε μ x).trans hεa.le

end CoreLean.WilsonLoop.ZeroCouplingSetting
