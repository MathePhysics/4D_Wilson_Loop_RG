module

public import CoreLean.WilsonLoop.Core.FeynmanGaugeVertex
public import CoreLean.WilsonLoop.Core.LatticeBubbleLaplacianFactor
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.CellOperatorTrace

/-!
# The vector bubble of the Feynman gauge functional

Supplement `S-lem:angular-coefficient`, step "Expansion", with `S-eq:chart-change`,
`S-eq:vertex-symbols`, `S-lem:naive-continuum` and `S-eq:bubble`: the bubble of the Feynman gauge
family `𝐇 + D Dᵀ` (`bareFeynmanGaugeSymbols`), whose numerator is the fibre trace of its two
vertices of first order (`oneLoopBubbleNumerator`), is `κ D(ξ) I_v(ξ) D(ξ)^*` up to a function
with an affine part at `0`, with the lattice bubble `I_v` of the vector numerator
(`vectorBubbleNumerator`) and `D(ξ) = diag(e^{iξ_μ/2})` (`midpointPhase`).

## The vertex

The vertex of first order of `𝐇 + D Dᵀ` at the plane waves is
`s₁(p', p)_ν[X] = e^{-ip_ν/2} (D(p' + p) v(p', p)_ν D(p')^*) ⊗ ⁅X, ·⁆` with
`v(ℓ, ξ)_ν = -i W(ℓ, ξ)_ν + ½ (s(ℓ) - s(ℓ + ξ)) E_νν` (`bareFeynmanGaugeSymbols_s₁_apply`,
`feynmanGaugeMidpointVertex`, in `FeynmanGaugeVertex`): the vector vertex `W` of `M̃` of
`S-eq:vertex-symbols` in the midpoint phases, plus the term of the change of chart of
`S-eq:chart-change`, with the sign of the chart `X ↦ e^{iX} U` of the Lean family.

## The bubble

With `ad = -i ⁅·, ·⁆` and `(dim 𝔤)⁻¹ Σ_a tr(⁅X_a, ⁅X_a, ·⁆⁆) = -κ`
(`inv_finrank_mul_sum_trace_extendAd_comp_self`), the numerator is
`N(p', p) = κ D(p) (N_v(p', p) + (s(p') - s(p' + p)) G(p', p)) D(p)^*`
(`oneLoopBubbleNumerator_bareFeynmanGaugeSymbols`), where
`G(ℓ, ξ)_μν = (i/2)(W_νν,μ - W_μμ,ν) + ¼ (s(ℓ) - s(ℓ + ξ)) δ_μν` (`vectorChartNumerator`) collects
the cross terms and the square of the term of the changes of chart.  The bubble of
`(s(ℓ) - s(ℓ + ξ)) G` is a difference of two integrals with one propagator, which has an affine
part (`admitsAffinePart_latticeBubble_laplacianDiff_smul`), and conjugating by `D(ξ)` keeps an
affine part (`Asymptotics.AdmitsAffinePart.midpointPhase_mul_mul_conjTranspose`).  So
`B_v(ξ) - κ D(ξ) I_v(ξ) D(ξ)^*` has an affine part at `0`
(`admitsAffinePart_vectorBubble_sub_midpointPhase_mul_mul_conjTranspose`).  The numerator of the
infrared lemma comes from `M̃` alone: `N_v + (s(ℓ) - s(ℓ + ξ)) G` itself is not even.

## Main definitions

* `vectorChartNumerator ℓ ξ`: the part of the numerator of the bubble which carries the factor
  `s(ℓ) - s(ℓ + ξ)`.

## Main statements

* `oneLoopBubbleNumerator_bareFeynmanGaugeSymbols`: `N = κ D (N_v + (s - s') G) D^*`.
* `latticeBubble_oneLoopBubbleNumerator_bareFeynmanGaugeSymbols`: the bubble is
  `κ D(ξ) I_{N_v + (s - s') G}(ξ) D(ξ)^*`.
* `admitsAffinePart_vectorBubble_sub_midpointPhase_mul_mul_conjTranspose`:
  `B_v(ξ) - κ D(ξ) I_v(ξ) D(ξ)^*` has an affine part at `0`.

## Implementation notes

The numerator `N_v + (s(p') - s(p' + p)) G` was checked numerically against the Lean symbols at
random momenta (`~/git/YM/worklog/numerics/vector-vertex/`, `vcc-check3.py`).

## References

* Supplement `S-lem:angular-coefficient` (step "Expansion"), `S-eq:chart-change`,
  `S-eq:vertex-symbols`, `S-lem:naive-continuum`, `S-eq:bubble`, `S-lem:infrared`.
-/

@[expose] public section

open Filter Asymptotics Matrix MeasureTheory Representation EuclideanSpace CoreLean.MomentumSymbols
open scoped Topology Real Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

/-! ### The numerator of the vector bubble -/

section Numerator

/-- **The part of the numerator of the vector bubble with the factor `s(ℓ) - s(ℓ + ξ)`**
(Supplement `S-eq:chart-change`, `S-eq:bubble`):
`G(ℓ, ξ) = (i/2) (ĝ cᵀ - c ĝᵀ) + ¼ (s(ℓ) - s(ℓ + ξ)) · 1`, with the convective vertex
`ĝ = (2ℓ + ξ)^` (`ghostVertexSymbol`) and `c = (cos(ξ_ν/2))_ν`: the cross terms of the vertex
`W` with the term of the changes of chart, `(i/2)(W_νν,μ - W_μμ,ν)` (`vectorVertexSymbol_self`),
and the square of that term. -/
def vectorChartNumerator (ℓ ξ : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 4) (Fin 4) ℂ :=
  (Complex.I / 2) • (realOuterBilin (Fin 4) (ghostVertexSymbol ℓ ξ)
        (WithLp.toLp 2 fun ν ↦ Real.cos (ξ ν / 2)) -
      realOuterBilin (Fin 4) (WithLp.toLp 2 fun ν ↦ Real.cos (ξ ν / 2)) (ghostVertexSymbol ℓ ξ)) +
    ((Del0 ℓ.ofLp - Del0 (ℓ + ξ).ofLp) / 4) • (1 : Matrix (Fin 4) (Fin 4) ℂ)

theorem vectorChartNumerator_apply (ℓ ξ : EuclideanSpace ℝ (Fin 4)) (μ ν : Fin 4) :
    vectorChartNumerator ℓ ξ μ ν =
      Complex.I / 2 * (Real.cos (ξ ν / 2) * ghostVertexSymbol ℓ ξ μ -
          Real.cos (ξ μ / 2) * ghostVertexSymbol ℓ ξ ν : ℝ) +
        if μ = ν then (((Del0 ℓ.ofLp - Del0 (ℓ + ξ).ofLp) / 4 : ℝ) : ℂ) else 0 := by
  simp only [vectorChartNumerator, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    realOuterBilin_apply, vecMulVec_apply, Function.comp_apply, Matrix.one_apply, smul_eq_mul,
    Complex.real_smul, mul_ite, mul_one, mul_zero]
  push_cast
  ring_nf

/-- **The trace over the components of the two vertices of first order**:
`tr(v(ℓ + ξ, -ξ)_μ v(ℓ, ξ)_ν) = -(N_v(ℓ, ξ) + (s(ℓ) - s(ℓ + ξ)) G(ℓ, ξ))_μν`
(`feynmanGaugeMidpointVertex`, `vectorBubbleNumerator`, `vectorChartNumerator`), from
`W(ℓ + ξ, -ξ)_σρ = W(ℓ, ξ)_ρσ` (`vectorVertexSymbol_add_neg`) and `(-i)² = -1`. -/
theorem trace_feynmanGaugeMidpointVertex_mul (ℓ ξ : EuclideanSpace ℝ (Fin 4)) (μ ν : Fin 4) :
    (feynmanGaugeMidpointVertex (ℓ + ξ) (-ξ) μ * feynmanGaugeMidpointVertex ℓ ξ ν).trace =
      -(vectorBubbleNumerator ℓ ξ +
        (Del0 ℓ.ofLp - Del0 (ℓ + ξ).ofLp) • vectorChartNumerator ℓ ξ) μ ν := by
  have hW (ρ σ : Fin 4) : vectorVertexSymbol (ℓ + ξ) (-ξ) ρ σ = vectorVertexSymbol ℓ ξ σ ρ :=
    vectorVertexSymbol_add_neg ℓ ξ σ ρ
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, feynmanGaugeMidpointVertex_apply, hW,
    add_neg_cancel_right, vectorBubbleNumerator_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sum_apply, realOuterBilin_apply, vecMulVec_apply, Function.comp_apply,
    vectorChartNumerator_apply, Complex.real_smul]
  simp only [add_mul, mul_add, Finset.sum_add_distrib, ite_and, ite_mul, mul_ite, zero_mul,
    mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, vectorVertexSymbol_self, PiLp.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm (f := fun i x ↦ -Complex.I * ((vectorVertexSymbol ℓ ξ x i).ofLp μ : ℂ) *
    (-Complex.I * ((vectorVertexSymbol ℓ ξ x i).ofLp ν : ℂ)))]
  have hmain : ∀ a b : ℂ, -Complex.I * a * (-Complex.I * b) = -(a * b) := fun a b ↦ by
    linear_combination (a * b) * Complex.I_mul_I
  simp only [hmain, Finset.sum_neg_distrib, eq_comm (a := ν)]
  push_cast
  split_ifs <;> ring

/-- **The part of the numerator with the factor `s(ℓ) - s(ℓ + ξ)` is smooth**: a combination of
outer products of the smooth vectors `(2ℓ + ξ)^` and `(cos(ξ_ν/2))_ν` (`realOuterBilin`) and of
`s`. -/
theorem contDiff_vectorChartNumerator {n : WithTop ℕ∞} :
    ContDiff ℝ n (Function.uncurry vectorChartNumerator) := by
  have hg : ContDiff ℝ n fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      ghostVertexSymbol x.1 x.2 :=
    contDiff_latticeMomentum.comp (by fun_prop)
  have hc : ContDiff ℝ n fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      (WithLp.toLp 2 fun ν ↦ Real.cos (x.2 ν / 2) : EuclideanSpace ℝ (Fin 4)) := by
    have h : ContDiff ℝ n fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
        fun ν ↦ Real.cos (x.2 ν / 2) :=
      contDiff_pi.2 fun ν ↦ Real.contDiff_cos.comp
        ((((EuclideanSpace.proj ν : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff).comp
          contDiff_snd).div_const 2)
    exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp h
  have hB {u v : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
      (hu : ContDiff ℝ n u) (hv : ContDiff ℝ n v) :
      ContDiff ℝ n fun x ↦ realOuterBilin (Fin 4) (u x) (v x) :=
    ((realOuterBilin (Fin 4)).contDiff.comp hu).clm_apply hv
  have hs : ContDiff ℝ n fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      (Del0 x.1.ofLp - Del0 (x.1 + x.2).ofLp) / 4 :=
    ((contDiff_Del0_ofLp.comp contDiff_fst).sub
      (contDiff_Del0_ofLp.comp (contDiff_fst.add contDiff_snd))).div_const 4
  exact (((hB hg hc).sub (hB hc hg)).const_smul (Complex.I / 2)).add (hs.smul contDiff_const)

/-- **The part of the numerator with the factor `s(ℓ) - s(ℓ + ξ)` is periodic** in `ℓ` modulo
`2π ℤ⁴`, as `(2ℓ + ξ)^` (`ghostVertexSymbol_add_of_mem_cubicLattice`) and `s`
(`Del0_ofLp_add_of_mem_cubicLattice`) are. -/
theorem vectorChartNumerator_add_of_mem_cubicLattice (ℓ ξ : EuclideanSpace ℝ (Fin 4))
    {γ : EuclideanSpace ℝ (Fin 4)} (hγ : γ ∈ cubicLattice (Fin 4) π) :
    vectorChartNumerator (ℓ + γ) ξ = vectorChartNumerator ℓ ξ := by
  rw [vectorChartNumerator, vectorChartNumerator, ghostVertexSymbol_add_of_mem_cubicLattice ℓ ξ hγ,
    Del0_ofLp_add_of_mem_cubicLattice ℓ hγ, add_right_comm,
    Del0_ofLp_add_of_mem_cubicLattice (ℓ + ξ) hγ]

/-- The midpoint phases of two vertices which compose cancel in the trace:
`tr(D(ξ) A D(η)^* D(η) B D(ξ)^*) = tr(A B)`, `D` being unitary. -/
theorem trace_midpointPhase_mul_mul_conjTranspose_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ξ η : EuclideanSpace ℝ ι) (A B : Matrix ι ι ℂ) :
    (midpointPhase ξ * A * (midpointPhase η)ᴴ * (midpointPhase η * B * (midpointPhase ξ)ᴴ)).trace =
      (A * B).trace := by
  rw [show midpointPhase ξ * A * (midpointPhase η)ᴴ * (midpointPhase η * B * (midpointPhase ξ)ᴴ) =
      midpointPhase ξ * (A * ((midpointPhase η)ᴴ * midpointPhase η) * B) * (midpointPhase ξ)ᴴ by
    simp only [Matrix.mul_assoc], conjTranspose_midpointPhase_mul, Matrix.mul_one, trace_mul_cycle,
    conjTranspose_midpointPhase_mul, Matrix.one_mul]

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-- **The numerator of the vector bubble of `B_F`** (Supplement `S-lem:angular-coefficient`, steps
"Expansion" and "Traces"; `S-eq:bubble`, `S-eq:chart-change`): the fibre trace
`N(p', p)_{μν} = (dim 𝔤)⁻¹ Σ_a tr(s₁'(p' + p, p)_{μa} s₁(p', p)_{νa})` of the vertices of first
order of `𝐇 + D Dᵀ` (`oneLoopBubbleNumerator`) is
`κ D(p) (N_v(p', p) + (s(p') - s(p' + p)) G(p', p)) D(p)^*`, with the vector numerator `N_v`
(`vectorBubbleNumerator`) and the part `G` of the changes of chart (`vectorChartNumerator`).  The
vertices are `e^{∓ip/2} (D v D^*) ⊗ ⁅X, ·⁆` (`bareFeynmanGaugeSymbols_s₁_apply`,
`bareFeynmanGaugeSymbols_s₁'_eq`), so that the trace splits into a trace over the components,
`tr(v(p' + p, -p)_μ v(p', p)_ν)` (`trace_feynmanGaugeMidpointVertex_mul`), and the Killing trace
`(dim 𝔤)⁻¹ Σ_a tr(⁅X_a, ⁅X_a, ·⁆⁆) = -κ` (`inv_finrank_mul_sum_trace_extendAd_comp_self`). -/
theorem oneLoopBubbleNumerator_bareFeynmanGaugeSymbols (p' p : EuclideanSpace ℝ (Fin 4)) :
    oneLoopBubbleNumerator (bareFeynmanGaugeSymbols hG).s₁ (bareFeynmanGaugeSymbols hG).s₁' p' p =
      killingConstant hG • (midpointPhase p * (vectorBubbleNumerator p' p +
        (Del0 p'.ofLp - Del0 (p' + p).ofLp) • vectorChartNumerator p' p) *
          (midpointPhase p)ᴴ) := by
  ext μ ν
  simp only [oneLoopBubbleNumerator, of_apply, bareFeynmanGaugeSymbols_s₁'_eq,
    bareFeynmanGaugeSymbols_s₁_apply, smul_mul_smul_comm, Module.End.mul_eq_comp,
    cellOperator_smul_comp_fst, map_smul, trace_cellOperator_smul_fst, add_neg_cancel_right,
    trace_midpointPhase_mul_mul_conjTranspose_mul, trace_feynmanGaugeMidpointVertex_mul,
    smul_eq_mul, ← Finset.mul_sum, mul_left_comm _ (_ * _)]
  rw [mul_left_comm (_ : ℂ)⁻¹, inv_finrank_mul_sum_trace_extendAd_comp_self, Matrix.smul_apply,
    midpointPhase_mul_mul_conjTranspose_apply, PiLp.neg_apply, Complex.real_smul, neg_div,
    Complex.ofReal_neg, mul_neg, neg_neg]
  ring

end Numerator

/-! ### The vector bubble -/

section Bubble

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-- **The vector bubble of `B_F` is `κ D I_{N_v + (s - s') G} D^*`** (Supplement
`S-lem:angular-coefficient`, steps "Expansion" and "Traces"; `S-eq:bubble`): the lattice bubble of
the fibre trace of the vertices of first order of `𝐇 + D Dᵀ` is
`κ D(ξ) I_{N_v + (s(ℓ) - s(ℓ + ξ)) G}(ξ) D(ξ)^*`
(`oneLoopBubbleNumerator_bareFeynmanGaugeSymbols`).  The conjugation by `D(ξ)` is invertible
(`midpointPhaseConj`), so that the identity holds at every `ξ` (`latticeBubble_eq_map_equiv`). -/
theorem latticeBubble_oneLoopBubbleNumerator_bareFeynmanGaugeSymbols
    (ξ : EuclideanSpace ℝ (Fin 4)) :
    latticeBubble (oneLoopBubbleNumerator (bareFeynmanGaugeSymbols hG).s₁
        (bareFeynmanGaugeSymbols hG).s₁') ξ =
      killingConstant hG • (midpointPhase ξ * latticeBubble (fun ℓ ξ ↦ vectorBubbleNumerator ℓ ξ +
        (Del0 ℓ.ofLp - Del0 (ℓ + ξ).ofLp) • vectorChartNumerator ℓ ξ) ξ * (midpointPhase ξ)ᴴ) := by
  rw [show oneLoopBubbleNumerator (bareFeynmanGaugeSymbols hG).s₁
      (bareFeynmanGaugeSymbols hG).s₁' = fun ℓ ξ ↦ killingConstant hG •
        midpointPhaseConj ξ (vectorBubbleNumerator ℓ ξ +
          (Del0 ℓ.ofLp - Del0 (ℓ + ξ).ofLp) • vectorChartNumerator ℓ ξ) from
    funext₂ (oneLoopBubbleNumerator_bareFeynmanGaugeSymbols hG), latticeBubble_smul]
  exact congrArg _ (latticeBubble_eq_map_equiv ((midpointPhaseConj ξ).restrictScalars ℝ)
    fun _ ↦ rfl)

/-- **The vector bubble of `B_F` is `κ D I_v D^*` up to an affine part** (Supplement
`S-lem:angular-coefficient`, step "Expansion", with `S-eq:chart-change`, `S-eq:bubble` and
`S-lem:infrared`, last assertion): `B_v(ξ) - κ D(ξ) I_v(ξ) D(ξ)^*` has an affine part at `0`,
`I_v` the lattice bubble of the vector numerator (`vectorBubbleNumerator`) and
`D(ξ) = diag(e^{iξ_μ/2})` (`midpointPhase`).

The bubble is `κ D(ξ) I_{N_v + (s - s') G}(ξ) D(ξ)^*`
(`latticeBubble_oneLoopBubbleNumerator_bareFeynmanGaugeSymbols`); near `0` the two integrands are
integrable (`IsLatticeBubbleNumerator.integrableOn_cube_latticeBubbleIntegrand`,
`integrableOn_cube_latticeBubbleIntegrand_laplacianDiff_smul`), so that
`I_{N_v + (s - s') G} = I_v + I_{(s - s') G}`; the bubble of `(s(ℓ) - s(ℓ + ξ)) G`, with `G`
smooth and periodic, is a difference of integrals with one propagator and has an affine part
(`admitsAffinePart_latticeBubble_laplacianDiff_smul`), which the conjugation by `D(ξ)` keeps
(`Asymptotics.AdmitsAffinePart.midpointPhase_mul_mul_conjTranspose`). -/
theorem admitsAffinePart_vectorBubble_sub_midpointPhase_mul_mul_conjTranspose :
    AdmitsAffinePart ℝ (fun ξ ↦
        latticeBubble (oneLoopBubbleNumerator (bareFeynmanGaugeSymbols hG).s₁
            (bareFeynmanGaugeSymbols hG).s₁') ξ -
          killingConstant hG •
            (midpointPhase ξ * latticeBubble vectorBubbleNumerator ξ * (midpointPhase ξ)ᴴ))
      0 (𝓝 0) := by
  have hper (ℓ ξ : EuclideanSpace ℝ (Fin 4)) (γ) (hγ : γ ∈ cubicLattice (Fin 4) π) :=
    vectorChartNumerator_add_of_mem_cubicLattice ℓ ξ hγ
  have h := ((admitsAffinePart_latticeBubble_laplacianDiff_smul hper
    contDiff_vectorChartNumerator).midpointPhase_mul_mul_conjTranspose le_rfl).const_smul
      (killingConstant hG)
  refine h.congr' ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 4))
    (div_pos Real.pi_pos three_pos)] with ξ hξ
  rw [mem_closedBall_zero_iff] at hξ
  rw [latticeBubble_oneLoopBubbleNumerator_bareFeynmanGaugeSymbols, latticeBubble_add
    ((isLatticeBubbleNumerator_vectorBubbleNumerator (ι := Fin 4)
      ).integrableOn_cube_latticeBubbleIntegrand hξ)
    (integrableOn_cube_latticeBubbleIntegrand_laplacianDiff_smul
      (contDiff_vectorChartNumerator (n := 0)).continuous hper ξ)]
  simp only [Matrix.mul_add, Matrix.add_mul, smul_add, add_sub_cancel_left]

end Bubble

end CoreLean.WilsonLoop
