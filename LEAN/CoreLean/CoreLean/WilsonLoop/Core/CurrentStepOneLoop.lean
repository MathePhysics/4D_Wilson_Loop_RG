module

public import CoreLean.WilsonLoop.Core.ChainTorusSides
public import CoreLean.WilsonLoop.Core.CurrentTermSplit
public import CoreLean.WilsonLoop.Core.OneLoopFibreShift
public import CoreLean.WilsonLoop.Core.PolarisationSplitSum
public import CoreLean.WilsonLoop.Core.WindowLoopBounds
public import CoreLean.WilsonLoop.Core.WindowVertexTrace

/-!
# The vertex and the loop of the term of the current as one-loop integrals

Supplement `S-prop:current-terms`, steps (c)–(e) of its proof.  The symbol of the term of the
current of the level `j` is the symbol `currentStepSymbol j` of the vertex `⟨j₁ B, Θ₁ B⟩` and the
loop `½ 𝓕_{jj}[j₁ B, j₁ B]` of the determinant of the step (`Core/CurrentSplit.lean`).  The source
writes it along the leg `j₁ = Q_{j+1}^T Δ_{j+1} B` (`S-eq:current-leg`) as
`⟨Δ_{j+1} B, τ B⟩ + ½ ⟨Δ_{j+1} B, R̃ Δ_{j+1} B⟩` (`S-eq:current-polarisation-split`), with the
vertex `τ = Q_{j+1} Θ₁` and the loop `R̃ = Q_{j+1} 𝓕_{jj} Q_{j+1}^T`, computes `τ` and `R̃` at
`U = 1` as one-loop integrals whose integrands have the degrees `(a, b)` at `(q, q + p)` with
`a + b ≤ 2` (step (d)), bounds them by `S-lem:one-loop-lipschitz`, and shows that `τ` annihilates
the gradients (step (e)).

From the trace calculation and the estimates of step (d) this file derives the two torus means
(`exists_planeWaveSymbol_vertex_add_loop_eq_torusMean`) and the split of `currentStepSymbol j`
along the minimal form (`exists_currentPolarisationSplit_currentStepSymbol`). The means converge
to the integrals by `S-lem:infinite-volume`, with the bounds of `S-lem:one-loop-lipschitz`.

## Main statements

* `ZeroCouplingSetting.exists_oneLoopFibreSymbol_windowVertexTrace` gives the symbols and
  estimates of the two orders in the trace of the vertex.
* `ZeroCouplingSetting.exists_oneLoopFibreSymbol_blochFibreIntegrand_windowLoopFamily` gives them
  for the loop, as the one-loop integrand of the family `B ↦ Γ̃^{(j)}(1, Qᵀ B)`
  (`Core/WindowLoopBounds.lean`).
* `ZeroCouplingSetting.exists_oneLoopFibreSymbol_windowCurrentTrace` combines the two for the
  explicit traces.
* `ZeroCouplingSetting.exists_oneLoopFibreSymbol_windowMatrix` puts both orders
  in the convention of `S-sec:symbols` by a change of summation variable.
* `ZeroCouplingSetting.exists_oneLoopFibreSymbol_vertex_add_loop` derives the finite
  split and pure-gauge identity on the tori.
* `ZeroCouplingSetting.exists_planeWaveSymbol_vertex_add_loop_eq_torusMean`: **steps (c)–(e) on the
  tori**: there is `M ≥ 0` such that in the regime, at every level `j`, the coset sums of the
  symbol of the vertex and the loop at a momentum `p ≢ 0` of the chain are
  `Δ̂(p)^* τ_m(p) + τ_m(p)^* Δ̂(p) + Δ̂(p)^* R̃_m(p) Δ̂(p)` for large `m`, with `τ_m`, `R̃_m` the
  means over the momenta of sums of one-loop integrands of total degree at most `2` and the
  constant `M` (`IsOneLoopIntegrandSum 2 M`), jointly continuous off their singular points, and
  the integral of the integrand of the vertex annihilates the gradients.
* `ZeroCouplingSetting.currentStepSymbol_momentum_eq_of_eventually_eq`: then `currentStepSymbol j`
  at the momentum of a label `q ≠ 0` is `Δ̂^* τ + τ^* Δ̂ + Δ̂^* R̃ Δ̂` with the integrals `τ`, `R̃`
  (`S-lem:infinite-volume` along the chain).
* `ZeroCouplingSetting.currentStepSymbol_eq_zero`: `currentStepSymbol j` vanishes at the momenta
  of no label `q ≠ 0` of the chain.
* `ZeroCouplingSetting.exists_currentPolarisationSplit_currentStepSymbol`: **the split of the
  steps (c)–(e)**, with the constant `c + 2c/π`, `c = (2π)^{-4} C_I M`.

## Implementation notes

* The finite summands are `windowVertexTrace` and `windowLoopTrace`. They use the same
  family `windowStepGamma` as the independent-current determinant. The two orders of
  differentiation may produce different internal shifts. Their periodic symbols with the
  degree-two bounds are given pointwise off `ℤψ_q`.
* **The vertex vanishes on the gradients at every momentum**: the source's `τ(p) v(p) = 0`
  (step (e)) follows for the integral at every `θ` from the finite identity for the vertex sum.
  The corresponding identity for the full second order holds independently on every torus
  (`eventually_annihilates_planeWaveSymbol_windowCurrentVertex_add_loop`).
* **The split is cut off to the momenta of the chain** (`CurrentPolarisationSplit.ofEqOn`): the
  symbol `currentStepSymbol j` is `0` at the momenta of no label, where the integrals need not
  vanish.

## References

* Supplement `S-prop:current-terms` (steps (c)–(f) of its proof), `S-eq:current-leg`,
  `S-eq:current-polarisation-split`, `S-eq:theta-trace`, `S-lem:one-loop-lipschitz`,
  `S-lem:infinite-volume`, `S-lem:coercive-step`, `S-sec:symbols` ("Symbols", "Bloch norms").
-/

@[expose] public section

open Filter Matrix Function CoreLean.MomentumSymbols
open scoped Topology Real Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-! ### Steps (c)–(e) on the tori of the chain -/

/-- **Symbols and uniform estimates of the vertex on the fibres** (Supplement
`S-prop:current-terms` (d), `S-eq:theta-trace`, `S-lem:one-loop-lipschitz`).
At each character off the external subgroup, the trace is a sum of terms with internal lines at
`χ, χ + ψ_q` and at `χ - ψ_q, χ`, of total degree at most two. The constant is uniform in the step
and in the regime.

The trace is `-½` times the one-loop integrand of the mixed derivative of
`(x, y) ↦ Γ̃^{(j)}(U(x), Q_{j+1}ᵀ y)` (`eventually_windowVertexTrace_eq_mixedFibreIntegrand`), whose
operators have one-loop bounds to the first order in the background and in the current
(`exists_eventually_isWindowVertexJet`). -/
theorem exists_oneLoopFibreSymbol_windowVertexTrace [ConnectedSpace G.carrier] :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ j : ℕ,
      ∃ τ τ' : OneLoopFibreSymbol atTop (fun m ↦ (P.chainScales j m).cellNum (j + 1))
          4 (Matrix (Fin 4) (Fin 4) ℂ) 2 M,
        ∀ᶠ m in atTop, ∀ q : Site ((P.chainScales j m).cellNum (j + 1)), q ≠ 0 →
          ∀ χ, χ ∉ AddSubgroup.zmultiples (planeWave q) →
            P.windowVertexTrace j m q χ = τ.fibre m q χ + τ'.fibre m q (χ - planeWave q) :=
  exists_oneLoopFibreSymbol_windowVertexTrace_of_isOneLoopMixedJet
    exists_eventually_isWindowVertexJet

/-- **Symbols and uniform estimates of the explicit fibre traces**
(Supplement `S-prop:current-terms` (d), `S-eq:theta-trace`, `S-lem:one-loop-lipschitz`).
At each character off the external subgroup, both traces are sums of terms with
internal lines at `χ, χ + ψ_q` and at `χ - ψ_q, χ`. Each order has total degree at
most two. The constant is uniform in the step and in the regime.

The loop is `-½` times the one-loop integrand of the family `windowLoopFamily`
(`eventually_windowLoopTrace_eq_blochFibreIntegrand`). The equalities are pointwise, before
any sum over characters. -/
theorem exists_oneLoopFibreSymbol_windowCurrentTrace [ConnectedSpace G.carrier] :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ j : ℕ,
      ∃ τ τ' ρ ρ' : OneLoopFibreSymbol atTop (fun m ↦ (P.chainScales j m).cellNum (j + 1))
          4 (Matrix (Fin 4) (Fin 4) ℂ) 2 M,
        ∀ᶠ m in atTop, ∀ q : Site ((P.chainScales j m).cellNum (j + 1)), q ≠ 0 →
          ∀ χ, χ ∉ AddSubgroup.zmultiples (planeWave q) →
            P.windowVertexTrace j m q χ = τ.fibre m q χ + τ'.fibre m q (χ - planeWave q) ∧
            P.windowLoopTrace j m q χ = ρ.fibre m q χ + ρ'.fibre m q (χ - planeWave q) := by
  obtain ⟨M, hM, hv⟩ := exists_oneLoopFibreSymbol_windowVertexTrace (G := G) (L := L)
  obtain ⟨M', hM', hl⟩ :=
    exists_oneLoopFibreSymbol_blochFibreIntegrand_windowLoopFamily (G := G) (L := L)
  have hr : ‖-(2 : ℝ)⁻¹‖ * M' ≤ M + M' := by
    rw [norm_neg, norm_inv, Real.norm_two]
    linarith
  refine ⟨M + M', add_nonneg hM hM', ?_⟩
  filter_upwards [hv, hl, eventually_windowLoopTrace_eq_blochFibreIntegrand] with P hv hl he j
  obtain ⟨τ, τ', hτ⟩ := hv j
  obtain ⟨ρ, ρ', hρ⟩ := hl j
  refine ⟨τ.mono (le_add_of_nonneg_right hM'), τ'.mono (le_add_of_nonneg_right hM'),
    (ρ.constSMul (-(2 : ℝ)⁻¹)).mono hr, (ρ'.constSMul (-(2 : ℝ)⁻¹)).mono hr, ?_⟩
  filter_upwards [hτ, hρ] with m hτ hρ q hq χ hχ
  exact ⟨hτ q hq χ hχ, by rw [he j m q χ hχ, hρ q hq χ hχ, smul_add]; rfl⟩

/-- **The symbols of the vertex and the loop** (Supplement `S-prop:current-terms` (c)–(d),
`S-eq:theta-trace`). The sums off the external subgroup are prescribed separately
by the matrices of `Q Θ₁` and `Q 𝓕_{jj} Qᵀ`, before inserting the minimal symbol.
Subtracting the external character preserves the sum and gives both orders the same
internal momenta. The constants add. -/
theorem exists_oneLoopFibreSymbol_windowMatrix [ConnectedSpace G.carrier] :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ j : ℕ,
      ∃ τ ρ : OneLoopFibreSymbol atTop (fun m ↦ (P.chainScales j m).cellNum (j + 1))
          4 (Matrix (Fin 4) (Fin 4) ℂ) 2 M,
        ∀ᶠ m in atTop, ∀ q : Site ((P.chainScales j m).cellNum (j + 1)), q ≠ 0 →
          ∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave q), τ.fibre m q χ =
            P.windowVertexMatrix j m q ∧
          ∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave q), ρ.fibre m q χ =
            P.windowLoopMatrix j m q := by
  obtain ⟨M, hM, h⟩ := exists_oneLoopFibreSymbol_windowCurrentTrace (G := G) (L := L)
  refine ⟨M + M, add_nonneg hM hM, ?_⟩
  filter_upwards [h, eventually_sum_windowVertexTrace, eventually_sum_windowLoopTrace]
    with P hP hsumτ hsumρ j
  obtain ⟨τ, τ', ρ, ρ', ht⟩ := hP j
  refine ⟨τ.add τ', ρ.add ρ', ?_⟩
  filter_upwards [ht] with m hm q hq
  exact ⟨(τ.sum_add_eq_of_shift τ' fun χ hχ ↦ (hm q hq χ hχ).1).trans (hsumτ j m q),
    (ρ.sum_add_eq_of_shift ρ' fun χ hχ ↦ (hm q hq χ hχ).2).trans (hsumρ j m q)⟩

/-- **The finite trace calculation** (Supplement `S-prop:current-terms` (c)–(e),
`S-eq:current-leg`, `S-eq:theta-trace`, `S-sec:symbols`). The summands of `Q Θ₁` and
`Q 𝓕_{jj} Qᵀ` have periodic symbols of total degree at most two with a uniform constant.
On large tori the vertex sum kills the gradient, and the polarisation is the normalised
sum of the split along `Δ̂`. Only the sums off the external subgroup are prescribed.

The annihilation clause is the finite identity “Θ₁ B = 0 by (c)” of step (e), summed over
the cosets other than `ℤψ_q` and followed by `Q`. The identity for the integral is deduced
from it by `OneLoopFibreSymbol.infiniteVolumeIntegral_mulVec_eq_zero`.
The independent-current calculation
`eventually_polarisation_levelCurrentLogDet_bondGradient` proves this on each block, so
`eventually_windowVertexMatrix_mulVec_d1sym` gives it for the matrix of `Q Θ₁`.
For the combined symbol, `eventually_annihilates_planeWaveSymbol_windowCurrentVertex_add_loop`
proves the identity directly from gauge covariance, with the average in `windowConfig` and
the frozen `H₁` in `stepUnitForm`. This checks the split on gradients but does not recover
the vertex identity from it, since `Δ̂` itself annihilates gradients.

The leg and the finite trace formula hold for all nonzero modes, including those of
order two (`eventually_planeWaveSymbol_eq_sum_windowCurrentTrace`). The plane-wave
form is sesquilinear, so the external labels need not be distinct. -/
theorem exists_oneLoopFibreSymbol_vertex_add_loop [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ j : ℕ,
      ∃ τ ρ : OneLoopFibreSymbol atTop (fun m ↦ (P.chainScales j m).cellNum (j + 1))
          4 (Matrix (Fin 4) (Fin 4) ℂ) 2 M,
        ∀ᶠ m in atTop, ∀ q : Site ((P.chainScales j m).cellNum (j + 1)), q ≠ 0 →
          (∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave q), τ.fibre m q χ) *ᵥ
              d1sym (momentum q) = 0 ∧
          planeWaveSymbol (fun B ↦ P.windowCurrentVertex j m j le_rfl q B +
              P.windowCurrentLoop j m j le_rfl q B) q =
            (((P.chainScales j m).cellNum (j + 1) : ℂ) ^ 4)⁻¹ •
              ∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave q),
                polarisationSplitForm (minimalSymbol (Blocks.half L (j + 1)) (momentum q))
                  (τ.fibre m q χ) (τ.fibre m q χ) (ρ.fibre m q χ) := by
  obtain ⟨M, hM, h⟩ := exists_oneLoopFibreSymbol_windowMatrix (G := G) (L := L)
  refine ⟨M, hM, ?_⟩
  filter_upwards [h, eventually_sum_windowVertexTrace, eventually_sum_windowLoopTrace,
    eventually_planeWaveSymbol_eq_sum_windowCurrentTrace hsimple,
    eventually_windowVertexMatrix_mulVec_d1sym hsimple] with P hP hsumτ hsumρ hsplit hzero j
  obtain ⟨τ, ρ, hτρ⟩ := hP j
  refine ⟨τ, ρ, ?_⟩
  filter_upwards [hτρ] with m hm q hq
  obtain ⟨hτ, hρ⟩ := hm q hq
  refine ⟨by rw [hτ]; exact hzero j m q, (hsplit j m q hq).trans ?_⟩
  simp only [← polarisationSplitForm_sum, hτ, hρ, hsumτ, hsumρ]

/-- **The coset sums of the symbol of the vertex and the loop are means of one-loop integrands**
(Supplement `S-prop:current-terms`, steps (c)–(e) of its proof; `S-sec:symbols`, "Symbols": "the
second-order coefficient in `t` of each quantity of this section, restricted to `X_𝒪`, is
`Σ_{p' ∈ 𝒪 ∪ (-𝒪)} 𝓜(p', p)` … For `N` larger than the ranges of the local operators the fibre of
each operator at `U = 1` is its infinite-volume symbol"): there is `M ≥ 0`, depending on `L` and
`G` only, such that in the regime, at every level `j`, there are integrands `τ` (the vertex) and
`R̃` (the loop) with

* (d) `τ` and `R̃` are sums of one-loop integrands of total degree at most `2` whose constants add
  up to at most `M` (`IsOneLoopIntegrandSum 2 M`: "every integrand has degrees `(a, b)` at
  `(q, q + p)` with `a + b ≤ 2`, and its `p`-derivative raises `b` by at most one or falls on a
  regular factor"), jointly continuous off their singular points (the hypothesis of
  `S-lem:infinite-volume`);
* (e) the integral `τ(θ) = ∫ τ(q, θ) dq / (2π)⁴` annihilates the gradients, `τ(θ) v(θ) = 0`;
* (c) on the tori `𝕋_m` of the chain, `m` large, at every label `q ≠ 0` of `T^{(j+1)}`, of
  momentum `p`, the symbol at the plane wave of `q` of the vertex and the loop
  (`windowCurrentVertex`, `windowCurrentLoop`) is
  `Δ̂(p)^* τ_m(p) + τ_m(p)^* Δ̂(p) + Δ̂(p)^* R̃_m(p) Δ̂(p)` (`polarisationSplitForm`,
  `S-eq:current-polarisation-split`), with `Δ̂ = Δ̂_{j+1}` the symbol of the minimal form
  (`minimalSymbol`; the leg `j₁ = Q_{j+1}^T Δ_{j+1} B`, `S-eq:current-leg`) and
  `τ_m(p) = N_m^{-4} Σ_{p' ∉ ℤp} τ(p', p)`, `R̃_m(p) = N_m^{-4} Σ_{p' ∉ ℤp} R̃(p', p)` the means
  over the momenta of `T^{(j+1)}` on `𝕋_m`.

In the statement `τ` and `R̃` (`ρ`) stay existential: it does not say which integrands they are.
In the proof they are the symbols of the two finite traces `windowVertexTrace` and
`windowLoopTrace`, prescribed at every internal character by
`exists_oneLoopFibreSymbol_windowCurrentTrace`. For the integral, the contribution with internal
lines `χ - ψ_q, χ` is reindexed by `OneLoopFibreSymbol.sum_add_eq_of_shift`. The two orders then
have the same singular set.

The finite step is `exists_oneLoopFibreSymbol_vertex_add_loop`.  (c) The leg is `j₁ = 𝐇(1) A₁`
(`eventually_windowCurrentLeg_eq_hessLin`), which is `Q_{j+1}^T Δ_{j+1} B` by the Lagrange condition
of the minimiser `H_{j+1} B` (`eventually_windowCurrentLeg_planeWaveField`). The vertex
`⟨j₁ B, Θ₁ B⟩` and the loop `½ 𝓕_{jj}[j₁, j₁]` then have
the symbols `Δ̂^* τ + τ^* Δ̂` and `Δ̂^* R̃ Δ̂`, with `τ` the symbol of `Q_{j+1} Θ₁` and `R̃` that of
`Q_{j+1} 𝓕_{jj} Q_{j+1}^T`; along the leg, the symmetric `K(U, j)` does not change `𝓕_{jj}`
(`PairConcrete.Data.hessianDifferenceForm_apply_swap_of_U_eq_one`), and
`K(U, J(U)) = 𝐇 - h` (`hessianDifference_current_of_connected`).  `Θ₁` and `𝓕_{jj}` are those of
the corrected form of the step (`stepUnitForm`, `H₁` kept at `(U, J(U))`, a tentative source
error): `Θ(U)` reads `H₁(U, J(U))`, so that `Θ₁` gains the term of `∂_j H₁[𝐇(1) A₁]` (which in the
current term cancels the part `K(1, 𝐇(1) A₁)` of `∂_U h(1)[A₁]`), and `𝓕_{jj}` lacks the
contribution of the quadratic part `-2 ⟨∂_j H₁[j] h C̃^{(2)}(B'), j⟩` of `Δ(1, j)`; the counting
of the singular factors is unchanged.  (d) By
`S-eq:theta-trace`, `Θ₁` and `𝓕_{jj}` are traces of products of the symbols of the regular
factors and of the singular factors, whose products with the regular factors keep their degrees
(`IsOneLoopIntegrandSum.bilinear`); at `U = 1` the gauge parameter `φ` is the singular factor
`(∂^T ∂)⁻¹ ∂^T` on the non-constant modes
(`PairConcrete.Data.gaugeParameter_planeWave_of_U_eq_one`), and the coset sums of
the traces are means over the momenta (`sum_not_mem_zmultiples_planeWave_eq_torusMean`).  (e) On a
pure gauge field `A₁` is a gradient, and `Θ₁` annihilates the gradients by the covariance of `Θ`. -/
theorem exists_planeWaveSymbol_vertex_add_loop_eq_torusMean [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ j,
      ∃ τ ρ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ,
        IsOneLoopIntegrandSum 2 M τ ∧ IsOneLoopIntegrandSum 2 M ρ ∧
        ContinuousOn (uncurry τ)
          {x | 0 < momentumDist x.1 ∧ 0 < momentumDist (x.1 + x.2) ∧ 0 < momentumDist x.2} ∧
        ContinuousOn (uncurry ρ)
          {x | 0 < momentumDist x.1 ∧ 0 < momentumDist (x.1 + x.2) ∧ 0 < momentumDist x.2} ∧
        (∀ θ, infiniteVolumeIntegral τ (WithLp.toLp 2 θ) *ᵥ d1sym θ = 0) ∧
        ∀ᶠ m in atTop, ∀ q : Site ((P.chainScales j m).cellNum (j + 1)), q ≠ 0 →
          planeWaveSymbol (fun B ↦ P.windowCurrentVertex j m j le_rfl q B +
              P.windowCurrentLoop j m j le_rfl q B) q =
            polarisationSplitForm (minimalSymbol (Blocks.half L (j + 1)) (momentum q))
              (torusMean (momentumMultiples (torusMomentum q)) (τ · (torusMomentum q))
                ((P.chainScales j m).cellNum (j + 1)))
              (torusMean (momentumMultiples (torusMomentum q)) (τ · (torusMomentum q))
                ((P.chainScales j m).cellNum (j + 1)))
              (torusMean (momentumMultiples (torusMomentum q)) (ρ · (torusMomentum q))
                ((P.chainScales j m).cellNum (j + 1))) := by
  obtain ⟨M, hM, h⟩ := exists_oneLoopFibreSymbol_vertex_add_loop (L := L) hsimple
  refine ⟨M, hM, ?_⟩
  filter_upwards [h] with P hP j
  obtain ⟨τ, ρ, hsum⟩ := hP j
  refine ⟨τ.symbol, ρ.symbol, τ.bound, ρ.bound, τ.continuousOn, ρ.continuousOn, ?_, ?_⟩
  · intro θ
    exact τ.infiniteVolumeIntegral_mulVec_eq_zero zero_le_two le_rfl
      (by unfold d1sym; fun_prop) momentumPeriodic_d1sym (by ext; simp [d1sym])
      (hsum.mono fun m hm q hq ↦ (hm q hq).1) (WithLp.toLp 2 θ)
  · filter_upwards [hsum, τ.eventually_polarisationSplitForm_torusMean_eq ρ
      (minimalSymbol (Blocks.half L (j + 1)))] with m hm he q hq
    exact (hm q hq).2.trans (he q hq).symm

/-! ### The limit along the chain -/

/-- **The coset sums at a fixed momentum of the chain** (read with `atMomentum`): if on the tori
`𝕋_m`, `m` large, the symbol of the vertex and the loop at every label `q ≠ 0` is
`Δ̂^* τ_m + τ_m^* Δ̂ + Δ̂^* R̃_m Δ̂` at the momentum of `q`, then at the momentum `p` of a label
`q₀ ≠ 0` of one torus `𝕋_{m₀}` the coset sums `currentStepWindowSymbol j m p` are eventually these
means at `p` (`eventually_atMomentum_momentum_eq`): the label of momentum `p` persists on the later
tori (`Scales.tendsto_cellNum_torusChain_torusSides`, `eventually_exists_momentum_eq`). -/
theorem eventually_currentStepWindowSymbol_momentum_eq
    {τ ρ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ} {j : ℕ}
    (h : ∀ᶠ m in atTop, ∀ q : Site ((P.chainScales j m).cellNum (j + 1)), q ≠ 0 →
      planeWaveSymbol (fun B ↦ P.windowCurrentVertex j m j le_rfl q B +
          P.windowCurrentLoop j m j le_rfl q B) q =
        polarisationSplitForm (minimalSymbol (Blocks.half L (j + 1)) (momentum q))
          (torusMean (momentumMultiples (torusMomentum q)) (τ · (torusMomentum q))
            ((P.chainScales j m).cellNum (j + 1)))
          (torusMean (momentumMultiples (torusMomentum q)) (τ · (torusMomentum q))
            ((P.chainScales j m).cellNum (j + 1)))
          (torusMean (momentumMultiples (torusMomentum q)) (ρ · (torusMomentum q))
            ((P.chainScales j m).cellNum (j + 1))))
    {m₀ : ℕ} {q₀ : Site ((P.chainScales j m₀).cellNum (j + 1))} (hq₀ : q₀ ≠ 0) :
    ∀ᶠ m in atTop, P.currentStepWindowSymbol j m (momentum q₀) =
      polarisationSplitForm (minimalSymbol (Blocks.half L (j + 1)) (momentum q₀))
        (torusMean (momentumMultiples (torusMomentum q₀)) (τ · (torusMomentum q₀))
          ((P.chainScales j m).cellNum (j + 1)))
        (torusMean (momentumMultiples (torusMomentum q₀)) (τ · (torusMomentum q₀))
          ((P.chainScales j m).cellNum (j + 1)))
        (torusMean (momentumMultiples (torusMomentum q₀)) (ρ · (torusMomentum q₀))
          ((P.chainScales j m).cellNum (j + 1))) := by
  have h' := eventually_atMomentum_momentum_eq (N := fun m ↦ (P.chainScales j m).cellNum (j + 1))
    (f := fun m q ↦ if q = 0 then 0 else planeWaveSymbol
      (fun B ↦ P.windowCurrentVertex j m j le_rfl q B + P.windowCurrentLoop j m j le_rfl q B) q)
    (g := fun m p ↦ polarisationSplitForm (minimalSymbol (Blocks.half L (j + 1)) p)
      (torusMean (momentumMultiples (.toLp 2 p)) (τ · (.toLp 2 p))
        ((P.chainScales j m).cellNum (j + 1)))
      (torusMean (momentumMultiples (.toLp 2 p)) (τ · (.toLp 2 p))
        ((P.chainScales j m).cellNum (j + 1)))
      (torusMean (momentumMultiples (.toLp 2 p)) (ρ · (.toLp 2 p))
        ((P.chainScales j m).cellNum (j + 1))))
    (h.mono fun m hm q hq ↦ by simp only [hq, ↓reduceIte, hm q hq, toLp_momentum]) hq₀
    ((Scales.tendsto_cellNum_torusChain_torusSides (j + 1) m₀ q₀).eventually
      (eventually_exists_momentum_eq q₀))
  simpa only [currentStepWindowSymbol, toLp_momentum] using h'

/-- **The symbol of the vertex and the loop at the momentum of a label** (Supplement
`S-lem:infinite-volume` along the chain, for the split of `S-prop:current-terms`): if the coset sums
at the momentum `p` of a label `q ≠ 0` are eventually `Δ̂^* τ_m + τ_m^* Δ̂ + Δ̂^* R̃_m Δ̂` with the
means `τ_m`, `R̃_m` of two integrands of `S-lem:infinite-volume` of degree `2`, then
`currentStepSymbol j p` is `Δ̂^* τ + τ^* Δ̂ + Δ̂^* R̃ Δ̂` with their integrals
(`IsInfiniteVolumeIntegrand.tendsto_torusMean_torusChain`). -/
theorem currentStepSymbol_momentum_eq_of_eventually_eq
    {τ ρ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ}
    (hτ : IsInfiniteVolumeIntegrand {0, 1} 2 τ) (hρ : IsInfiniteVolumeIntegrand {0, 1} 2 ρ)
    {j m₀ : ℕ} {q : Site ((P.chainScales j m₀).cellNum (j + 1))} (hq : q ≠ 0)
    (h : ∀ᶠ m in atTop, P.currentStepWindowSymbol j m (momentum q) =
      polarisationSplitForm (minimalSymbol (Blocks.half L (j + 1)) (momentum q))
        (torusMean (momentumMultiples (torusMomentum q)) (τ · (torusMomentum q))
          ((P.chainScales j m).cellNum (j + 1)))
        (torusMean (momentumMultiples (torusMomentum q)) (τ · (torusMomentum q))
          ((P.chainScales j m).cellNum (j + 1)))
        (torusMean (momentumMultiples (torusMomentum q)) (ρ · (torusMomentum q))
          ((P.chainScales j m).cellNum (j + 1)))) :
    P.currentStepSymbol j (momentum q) =
      polarisationSplitForm (minimalSymbol (Blocks.half L (j + 1)) (momentum q))
        (infiniteVolumeIntegral τ (torusMomentum q)) (infiniteVolumeIntegral τ (torusMomentum q))
        (infiniteVolumeIntegral ρ (torusMomentum q)) := by
  have hp := torusMomentum_mem_torusMomenta q
  have tτ := hτ.tendsto_torusMean_torusChain zero_le_two (by norm_num) hq
    (isClosed_momentumMultiples hp) (countable_momentumMultiples hp) subset_rfl
  have tρ := hρ.tendsto_torusMean_torusChain zero_le_two (by norm_num) hq
    (isClosed_momentumMultiples hp) (countable_momentumMultiples hp) subset_rfl
  rw [currentStepSymbol]
  refine Tendsto.limUnder_eq (Tendsto.congr' (h.mono fun _ e ↦ e.symm) ?_)
  exact tendsto_const_nhds.polarisationSplitForm tτ tτ tρ

/-- **The symbol of the vertex and the loop vanishes off the momenta of the labels**: at a momentum
`θ` of no label `q ≠ 0` of `T^{(j+1)}` on a torus of the chain, the coset sums vanish, and so does
their limit. -/
theorem currentStepSymbol_eq_zero {j : ℕ} {θ : Fin 4 → ℝ}
    (hθ : ∀ m₀ (q : Site ((P.chainScales j m₀).cellNum (j + 1))), q ≠ 0 → momentum q ≠ θ) :
    P.currentStepSymbol j θ = 0 := by
  have h : (fun m ↦ P.currentStepWindowSymbol j m θ) = fun _ ↦ 0 := by
    funext m
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    by_cases hq0 : q = 0
    · simp [hq0]
    · exact absurd (Finset.mem_filter.1 hq).2 (hθ m q hq0)
  rw [currentStepSymbol, h, tendsto_const_nhds.limUnder_eq]

/-! ### Steps (c)–(e): the split of the symbol -/

/-- **The split of the symbol of the vertex and the loop** (Supplement `S-prop:current-terms`,
steps (c)–(e) of its proof): there is a constant `C ≥ 0`, depending on `L` and `G` only, such that
in the regime, for every level `j`, the symbol of `B ↦ ⟨j₁ B, Θ₁ B⟩ + ½ 𝓕_{jj}[j₁ B, j₁ B]`
(`currentStepSymbol`) is `Δ̂_{j+1}^* τ + τ'^* Δ̂_{j+1} + Δ̂_{j+1}^* R̃ Δ̂_{j+1}` along the symbol of
the minimal form, with vertices and a loop which have the bounds of steps (d)–(e)
(`CurrentPolarisationSplit`).  In the source the leg is `j₁ = Q_{j+1}^T Δ_{j+1} B`
(`S-eq:current-leg`), the vertex `τ = Q_{j+1} Θ₁` and the loop `R̃ = Q_{j+1} 𝓕_{jj} Q_{j+1}^T`,
bounded by `S-lem:one-loop-lipschitz` and `S-lem:coercive-step`, and `τ` annihilates the
gradients because `Θ₁` does (step (e)).  `Θ₁` and `𝓕_{jj}` are those of the corrected form of the
step (`stepUnitForm`, `H₁` kept at `(U, J(U))`, a tentative source error; see
`exists_planeWaveSymbol_vertex_add_loop_eq_torusMean`).

The coset sums are means of one-loop integrands of total degree at most `2`
(`exists_planeWaveSymbol_vertex_add_loop_eq_torusMean`), which converge to their integrals
(`currentStepSymbol_momentum_eq_of_eventually_eq`); off the momenta of the chain the symbol vanishes
(`currentStepSymbol_eq_zero`).  The integrals are bounded by `c = (2π)^{-4} C_I M` and the vertex is
`c`-Lipschitz at `0` (`IsOneLoopIntegrandSum.norm_infiniteVolumeIntegral_le`,
`.norm_infiniteVolumeIntegral_sub_le`, `S-lem:one-loop-lipschitz`), so that they give a split of
the constant `c + 2c/π` (`CurrentPolarisationSplit.ofEqOn`). -/
theorem exists_currentPolarisationSplit_currentStepSymbol [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ j,
      Nonempty (CurrentPolarisationSplit (P.currentStepSymbol j)
        (minimalSymbol (Blocks.half L (j + 1))) C) := by
  obtain ⟨M, hM, h⟩ := exists_planeWaveSymbol_vertex_add_loop_eq_torusMean (L := L) hsimple
  set c := ((2 * π) ^ Fintype.card (Fin 4))⁻¹ * (oneLoopConst (Fin 4) * M)
  have hc : 0 ≤ c := by
    have := oneLoopConst_nonneg (ι := Fin 4)
    positivity
  refine ⟨c + 2 * c / π, by positivity, ?_⟩
  filter_upwards [h] with P hP j
  obtain ⟨τ, ρ, hτ, hρ, hτc, hρc, hτv, heq⟩ := hP j
  have hD : (2 : ℝ) ≤ Fintype.card (Fin 4) - 2 := by norm_num
  -- the integral of the vertex is a vertex of the constant `c`
  have hT : IsCurrentVertex (fun θ ↦ infiniteVolumeIntegral τ (WithLp.toLp 2 θ)) c := by
    refine ⟨hτv, fun θ hθ ↦ ?_, fun θ ↦ hτ.norm_infiniteVolumeIntegral_le hD _⟩
    have hn : ‖(WithLp.toLp 2 θ : EuclideanSpace ℝ (Fin 4))‖ = (∑ μ, θ μ ^ 2) ^ (1 / 2 : ℝ) := by
      simpa using norm_toLp_rpow θ 1
    have hθπ : ‖(WithLp.toLp 2 θ : EuclideanSpace ℝ (Fin 4))‖ ≤ π := by
      rw [hn, ← Real.sqrt_eq_rpow, Real.sqrt_le_left Real.pi_pos.le]
      exact hθ
    have := hτ.norm_infiniteVolumeIntegral_sub_le hD hθπ
    rw [WithLp.toLp_zero, ← hn]
    linarith
  refine ⟨CurrentPolarisationSplit.ofEqOn (S := {θ | ∃ m₀,
    ∃ q : Site ((P.chainScales j m₀).cellNum (j + 1)), q ≠ 0 ∧ momentum q = θ})
    (ρ := fun θ ↦ infiniteVolumeIntegral ρ (WithLp.toLp 2 θ)) hc ?_ ?_ hT hT
    fun θ ↦ hρ.norm_infiniteVolumeIntegral_le hD _⟩
  · rintro θ ⟨m₀, q, hq, rfl⟩
    exact P.currentStepSymbol_momentum_eq_of_eventually_eq (hτ.isInfiniteVolumeIntegrand hτc)
      (hρ.isInfiniteVolumeIntegrand hρc) hq
      (P.eventually_currentStepWindowSymbol_momentum_eq heq hq)
  · exact fun θ hθ ↦ P.currentStepSymbol_eq_zero fun m₀ q hq e ↦ hθ ⟨m₀, q, hq, e⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop
