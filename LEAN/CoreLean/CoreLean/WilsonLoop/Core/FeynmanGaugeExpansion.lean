module

public import CoreLean.WilsonLoop.Core.FeynmanGaugeVectorBubble

/-!
# The expansion of the polarisation of the Feynman gauge functional

Supplement `S-lem:angular-coefficient`, step "Expansion", with `S-eq:chart-change` and the remark
after `S-lem:angular-coefficient` ("The affine part of `Ψ_F` vanishes"): the polarisation of
`B_F` is, for each of its two families, a tadpole minus a lattice bubble
(`feynmanGaugeSymbol_eq_tadpole_sub_bubble`), and

`-½ (T_v(ξ) - B_v(ξ)) + (T_gh(ξ) - B_gh(ξ))`
`= 2κ (¼ (I_v(ξ) - I_v(0)) - ½ (I_gh(ξ) - I_gh(0))) + O(|ξ|²)`

(`feynmanGaugeTadpoleBubble_sub_feynmanBubbles_isBigO`, `Core/FeynmanGaugeAffinePart.lean`).  The
proof is the source's: the increments `I(ξ) - I(0)` carry the logarithm, everything else has an
affine part `a₀ + a₁ ξ` up to `O(|ξ|²)` (`HasAffinePart`, `AdmitsAffinePart`), and this affine
part vanishes.  This file has the pieces.

* **The ghost bubble** is `κ D I_gh D^*` exactly
  (`latticeBubble_oneLoopBubbleNumerator_bareGhostSymbols`), `D(ξ) = diag(e^{iξ_μ/2})`, and the
  change of phases of its increment costs `O(|ξ|²)` (`isBigO_ghostBubble_sub_increment`).
* **The vector bubble**, through the change of chart `S-eq:chart-change`, is `κ D I_{N'} D^*` up
  to an affine part, with a numerator `N'` of the infrared lemma with the quadratic part of the
  continuum vertices (`exists_isLatticeBubbleNumerator_hasAffinePart_vectorBubble_sub`, with
  `N' = vectorBubbleNumerator`: `Core/FeynmanGaugeVectorBubble.lean`, from the formula for the
  vertex of first order of `𝐇 + D Dᵀ`, `bareFeynmanGaugeSymbols_s₁_apply` in
  `Core/FeynmanGaugeVertex.lean`, which rests on two sorried steps: the derivatives of the
  plaquette coefficients of the Hessian, `fderiv_plaqHessOp_plaqExpChart_zero_single`, and a
  trigonometric identity, `levelHessianVertexMatrix_add_covariantDerivativeVertexMatrix`); since
  the increments of two bubbles with the same quadratic part agree up to `O(|ξ|²)`,
  `B_v - κ (I_v(ξ) - I_v(0))` has an affine part (`admitsAffinePart_vectorBubble_sub_increment`).
* **The tadpoles** have an affine part (`S-lem:infrared`, last assertion;
  `hasAffinePart_latticeTadpole`), their numerators being smooth
  (`contDiff_oneLoopTadpoleNumerator_bareFeynmanGaugeSymbols`,
  `contDiff_oneLoopTadpoleNumerator_bareGhostSymbols`: `S-lem:naive-continuum`, "trigonometric
  polynomials").
* **The affine part vanishes**
  (`eq_zero_of_hasAffinePart_feynmanGaugeTadpoleBubble_sub_feynmanBubbles`, the remark after
  `S-lem:angular-coefficient`, in `Core/FeynmanGaugeAffinePart.lean`, which puts the pieces of
  this file together).

## Main statements

* `eventually_nhdsNE_zero_momentumDist_pos`: near `0`, `ξ ≠ 0` implies `ξ ≢ 0`.
* `admitsAffinePart_vectorBubble_sub_increment`: `B_v - κ (I_v(ξ) - I_v(0))` has an affine
  part at `0`.
* `isBigO_ghostBubble_sub_increment`: `B_gh = κ D I_gh(0) D^* + κ (I_gh(ξ) - I_gh(0)) + O(|ξ|²)`.

## References

* Supplement `S-lem:angular-coefficient` (step "Expansion"), `S-eq:chart-change`, `S-eq:bubble`,
  `S-eq:vertex-symbols`, `S-lem:naive-continuum`, `S-lem:infrared`, the remark after
  `S-lem:angular-coefficient`.
-/

@[expose] public section

open Filter Asymptotics Matrix
open scoped Topology Real Matrix.Norms.L2Operator ContDiff

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

/-- **Near `0`, a momentum `ξ ≠ 0` is not a point of the lattice `2π ℤ^ι`**: for `|ξ| < π`,
`ξ` lies in the Brillouin zone, where `d(ξ) = |ξ|` (`momentumDist_of_mem_cube`). -/
theorem eventually_nhdsNE_zero_momentumDist_pos {ι : Type*} [Fintype ι] :
    ∀ᶠ ξ : EuclideanSpace ℝ ι in 𝓝[≠] 0, 0 < momentumDist ξ := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : EuclideanSpace ℝ ι) Real.pi_pos)]
    with ξ hξ hξπ
  rw [mem_closedBall_zero_iff] at hξπ
  rw [momentumDist_of_mem_cube fun μ ↦ ?_]
  · exact norm_pos_iff.2 hξ
  · simpa using (PiLp.norm_apply_le ξ μ).trans hξπ

/-! ### The two families of `B_F` near `ξ = 0` -/

section Families

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-- **The vector bubble of `B_F` through the change of chart** (Supplement `S-eq:chart-change`,
`S-eq:vertex-symbols`, `S-lem:naive-continuum`, `S-eq:bubble`; `S-lem:angular-coefficient`, steps
"Expansion", "Continuum vertices" and "Traces"): there is a numerator `N'` of the infrared lemma
(`IsLatticeBubbleNumerator`) whose quadratic part is that of the continuum vertices,
`4 · conv + mag` (the quadratic part of `vectorBubbleNumerator`,
`isLatticeBubbleNumerator_vectorBubbleNumerator`), such that the bubble `B_v` of the Feynman
gauge family `𝐇 + D Dᵀ` (`oneLoopBubbleNumerator`, `bareFeynmanGaugeSymbols`) is
`κ D(ξ) I_{N'}(ξ) D(ξ)^*` up to a function with an affine part at `0`, `D(ξ) = diag(e^{iξ_μ/2})`
(`midpointPhase`).

In the source, `N'` is the fibre trace of the vertices `V¹` of `M̃ + E` of `S-eq:chart-change`
in the midpoint phases (`S-eq:vertex-symbols`), with the product of the continuum vertices of
`S-lem:naive-continuum` as quadratic part ("Their `N₂` is the product of the linear parts of the
two vertices").  The vertices of first order of `𝐇 + D Dᵀ = T^{-T}(M̃ + E)T^{-1}` are those of
`M̃` plus the first-order part of `T^{-T} s T^{-1}`, `T = 1 - (i/2) ad b + O(b²)`, whose symbol
carries the factor `s(ℓ) - s(ℓ + ξ)`, `E` being of second order; this factor cancels a
propagator, so that the difference of the bubbles is an integral with one propagator, which has
an affine part (`S-lem:infrared`, last assertion; `hasAffinePart_latticeTadpole`).  The witness
has to come from `M̃`: the fibre trace of the vertices of first order of `𝐇 + D Dᵀ` itself is not
even, so that it is not a numerator of the infrared lemma.

The existential is a convenience, not extra freedom: the statement holds for some `N'` with the
quadratic part `4 · conv + mag` iff it holds for `N' := vectorBubbleNumerator`
(`isLatticeBubbleNumerator_vectorBubbleNumerator`).  Indeed `I_{N'} - I_v` is the constant
`I_{N'}(0) - I_v(0)` up to `O(|ξ|²)`
(`IsLatticeBubbleNumerator.isBigO_latticeBubble_increment_sub`), and `κ D(ξ) c D(ξ)^*` is smooth
for a constant `c` (`contDiff_midpointPhase_mul_mul_conjTranspose`).
Stated with some `N'`, it does not depend on the conventions of the charts at higher order
(implementation notes of `Core/FeynmanVertexSymbols.lean`); our evaluation of `V¹` is
`vectorVertexSymbol`.

The proof takes `N' := vectorBubbleNumerator`
(`admitsAffinePart_vectorBubble_sub_midpointPhase_mul_mul_conjTranspose`, along `𝓝 0`): the
numerator of `B_v` is `κ D (N_v + (s(ℓ) - s(ℓ + ξ)) G) D^*`
(`oneLoopBubbleNumerator_bareFeynmanGaugeSymbols`), from the formula for the vertices of first
order of `𝐇 + D Dᵀ` (`bareFeynmanGaugeSymbols_s₁_apply`), and the bubble of
`(s(ℓ) - s(ℓ + ξ)) G` is a difference of integrals with one propagator
(`admitsAffinePart_latticeBubble_laplacianDiff_smul`). -/
theorem exists_isLatticeBubbleNumerator_hasAffinePart_vectorBubble_sub :
    ∃ N' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ,
      IsLatticeBubbleNumerator N'
          ((Fintype.card (Fin 4) : ℝ) • BubbleNumerator.convective (realOuterBilin (Fin 4)) +
            BubbleNumerator.magnetic (realOuterBilin (Fin 4))) ∧
        AdmitsAffinePart ℝ (fun ξ ↦
            latticeBubble (oneLoopBubbleNumerator (bareFeynmanGaugeSymbols hG).s₁
                (bareFeynmanGaugeSymbols hG).s₁') ξ -
              killingConstant hG • (midpointPhase ξ * latticeBubble N' ξ * (midpointPhase ξ)ᴴ))
          0 (𝓝[≠] 0) :=
  ⟨vectorBubbleNumerator, isLatticeBubbleNumerator_vectorBubbleNumerator,
    (admitsAffinePart_vectorBubble_sub_midpointPhase_mul_mul_conjTranspose hG).mono
      nhdsWithin_le_nhds⟩

/-- **The vector bubble of `B_F` is `κ (I_v(ξ) - I_v(0))` up to an affine part** (Supplement
`S-lem:angular-coefficient`, step "Expansion", with `S-eq:chart-change` and `S-lem:infrared`):
`B_v(ξ) - κ (I_v(ξ) - I_v(0))` has an affine part at `0`, `I_v` the lattice bubble of
`vectorBubbleNumerator`.  From `B_v = κ D I_{N'} D^* + (affine)`
(`exists_isLatticeBubbleNumerator_hasAffinePart_vectorBubble_sub`):
`κ D(ξ) I_{N'}(0) D(ξ)^*` is smooth (`contDiff_midpointPhase_mul_mul_conjTranspose`), the change
of phases of the increment costs `O(|ξ|²)` (`isBigO_midpointPhase_mul_mul_conjTranspose_sub`),
and the increments of `I_{N'}` and `I_v`, with the same quadratic part, agree up to `O(|ξ|²)`
(`IsLatticeBubbleNumerator.isBigO_latticeBubble_increment_sub`). -/
theorem admitsAffinePart_vectorBubble_sub_increment :
    AdmitsAffinePart ℝ (fun ξ ↦
        latticeBubble (oneLoopBubbleNumerator (bareFeynmanGaugeSymbols hG).s₁
            (bareFeynmanGaugeSymbols hG).s₁') ξ -
          killingConstant hG •
            (latticeBubble vectorBubbleNumerator ξ - latticeBubble vectorBubbleNumerator 0))
      0 (𝓝[≠] 0) := by
  obtain ⟨N', hN', h⟩ := exists_isLatticeBubbleNumerator_hasAffinePart_vectorBubble_sub hG
  set κ := killingConstant hG
  have hc := ((contDiff_midpointPhase_mul_mul_conjTranspose (latticeBubble N' 0)).contDiffAt
    (x := 0)).admitsAffinePart.mono (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hD := isBigO_midpointPhase_mul_mul_conjTranspose_sub
    (hN'.isBigO_latticeBubble_sub_latticeBubble_zero.mono (nhdsWithin_le_nhds (s := {0}ᶜ)))
  simp only [← sq] at hD
  have hI := (hN'.isBigO_latticeBubble_increment_sub
    isLatticeBubbleNumerator_vectorBubbleNumerator).mono (nhdsWithin_le_nhds (s := {0}ᶜ))
  refine (h.add (hc.const_smul κ)).congr_of_isBigO
    (((hD.const_smul_left κ).add (hI.const_smul_left κ)).congr ?_ fun ξ ↦ by simp)
  intro ξ
  simp only [Pi.smul_apply, mul_sub, sub_mul]
  module

/-- **The ghost bubble of `B_F` near `0`** (Supplement `S-lem:angular-coefficient`, steps
"Expansion" and "Traces"): `B_gh(ξ) = κ D(ξ) I_gh(0) D(ξ)^* + κ (I_gh(ξ) - I_gh(0)) + O(|ξ|²)`.
The ghost bubble is `κ D I_gh D^*` exactly
(`latticeBubble_oneLoopBubbleNumerator_bareGhostSymbols`), and conjugating the increment
`I_gh(ξ) - I_gh(0) = O(|ξ|)` by `D(ξ)` costs `O(|ξ|²)`
(`isBigO_midpointPhase_mul_mul_conjTranspose_sub`). -/
theorem isBigO_ghostBubble_sub_increment :
    (fun ξ : EuclideanSpace ℝ (Fin 4) ↦
      latticeBubble (oneLoopBubbleNumerator (bareGhostSymbols hG).s₁
          (bareGhostSymbols hG).s₁') ξ -
        killingConstant hG •
          (midpointPhase ξ * latticeBubble ghostBubbleNumerator 0 * (midpointPhase ξ)ᴴ) -
        killingConstant hG •
          (latticeBubble ghostBubbleNumerator ξ - latticeBubble ghostBubbleNumerator 0))
      =O[𝓝 0] fun ξ ↦ ‖ξ‖ ^ 2 := by
  have hD := (isBigO_midpointPhase_mul_mul_conjTranspose_sub
    (isLatticeBubbleNumerator_ghostBubbleNumerator (ι := Fin 4)
      ).isBigO_latticeBubble_sub_latticeBubble_zero).const_smul_left (killingConstant hG)
  simp only [← sq] at hD
  refine hD.congr_left fun ξ ↦ ?_
  rw [latticeBubble_oneLoopBubbleNumerator_bareGhostSymbols, Pi.smul_apply, mul_sub, sub_mul]
  module

end Families

end CoreLean.WilsonLoop
