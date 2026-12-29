module

public import CoreLean.WilsonLoop.Core.ChainAtMomentum
public import CoreLean.WilsonLoop.Core.CurrentStepOneLoop
public import CoreLean.WilsonLoop.Core.LevelNormalisationFibreIntegrand
public import CoreLean.WilsonLoop.Core.MinimalSymbolContinuous
public import CoreLean.WilsonLoop.Core.PolarisationSplitSymbol

/-!
# The limit of the coset sums of the terms of the current

Supplement `S-lem:infinite-volume` for the terms of the current (`S-prop:current-terms`; Step 2 of
`S-prop:one-loop-window`): on the torus `𝕋_m` of the chain of the step `j + 1`, whose top lattice is
`T^{(j+1)}`, the coset sum `|T^{(j+1)}|⁻¹ Π^{(m)}_{𝒥^{(j)}}` at the momentum of a label `θ`
(`currentWindowSymbol`) converges along the chain to the symbol `Π^{(j)}_𝒥` (`currentTermSymbol`).

The proof follows that of the top level (`tendsto_topWindowSymbol`), through the same general
steps:

* the term of the current is `log Z^{(j)} - (F_{j+1} - F_j)` on the cosets
  (`windowCurrentTerm_eq_sum_sub_add`, `S-eq:current-term`), and each part has its one-loop
  integrand as sum over the fibres
  (`eventually_hasPlaneWaveFibreSum_sum_levelBlochLogNormalisation`,
  `eventually_hasPlaneWaveFibreSum_windowFunctional`), so the symbol of the coset sum is
  `K⁻⁴ Σ_{χ ∉ ℤψ_q}` of `levelCurrentFibreIntegrand`
  (`eventually_hasPlaneWaveFibreSum_windowCurrentTerm`);
* these sums are those of a representative with a symbol, an integrand of `S-lem:infinite-volume`
  (`exists_isTorusSymbolAlong_sum_eq_sum_levelCurrentFibreIntegrand`, from the finite
  trace calculation `exists_oneLoopFibreSymbol_vertex_add_loop`), so they are the means over the
  momenta of that integrand
  (`exists_isInfiniteVolumeIntegrand_torusMean_eq_sum_levelCurrentFibreIntegrand`);
* means of an integrand at the labels of a momentum converge along the chain
  (`IsInfiniteVolumeIntegrand.tendsto_atMomentum_torusChain`).

## Main definitions

* `ZeroCouplingSetting.levelCurrentFibreIntegrand P n m q j χ`: the one-loop integrand of the term
  of the current of the level `j`, `𝓜_{Z^{(j)}} - 𝓜_{j+1} + 𝓜_j`.

## Main statements

* `ZeroCouplingSetting.eventually_hasPlaneWaveFibreSum_windowCurrentTerm`: **the symbol of the
  coset sum of `𝒥^{(j)}` is `K⁻⁴ Σ_{χ ∉ ℤψ_q} 𝓜_𝒥(χ)`**;
  `eventually_hasPlaneWaveFibreSum_windowCurrentTermOn`: the same pair by pair, on a set of pairs.
* `exists_isTorusSymbolAlong_sum_eq_sum_levelCurrentFibreIntegrand`: these sums are those of a
  representative whose symbol has singularities of degree at most `2`.
* `exists_isInfiniteVolumeIntegrand_torusMean_eq_sum_levelCurrentFibreIntegrand`: so they are the
  means of that integrand.
* `exists_isInfiniteVolumeIntegrand_planeWaveSymbol_windowCurrentTerm_eq_torusMean`: the coset
  sums are these means.
* `ZeroCouplingSetting.tendsto_currentWindowSymbol`: the coset sums of the terms of the current
  converge along the chain.

## Implementation notes

The representative from the split and `levelCurrentFibreIntegrand` both give the polarisation
of the current term. We compare their sums using `HasPlaneWaveFibreSum.sum_eq`, so equality
at individual characters is unnecessary.

## References

* Supplement `S-sec:symbols` ("Symbols"), `S-lem:infinite-volume`, `S-eq:current-term`,
  `S-prop:current-terms`, `S-prop:one-loop-window` (Step 2).
-/

@[expose] public section

open Filter Finset
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-- **The one-loop integrand of the term of the current of the level `j`** at the plane wave of `q`
and the fibre `χ` (Supplement `S-sec:symbols`, "Symbols", for
`𝒥^{(j)}_𝒪 = log Z^{(j)}_𝒪 - (F_{j+1,𝒪} - F_{j,𝒪})`, `S-eq:current-term`): the integrand of the
normalisation of the step `j + 1` (`levelNormalisationFibreIntegrand`) minus that of the functional
of the level `j + 1` plus that of the level `j` (`levelFibreIntegrand`).  Only its sums over the
characters of each pair `𝒪 ≠ ℤψ_q` are canonical
(`eventually_hasPlaneWaveFibreSum_windowCurrentTermOn`). -/
def levelCurrentFibreIntegrand (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (j : Fin (n + 1)) (χ : AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  P.levelNormalisationFibreIntegrand n m q j χ - P.levelFibreIntegrand n m q (j + 1) χ +
    P.levelFibreIntegrand n m q j χ

/-- **The term of the current on a set of pairs has its one-loop integrand on the characters of
these pairs as sum over the fibres** (Supplement `S-sec:symbols`, "Symbols", pair by pair: "the
second-order coefficient in `t` of each quantity of this section, restricted to `X_𝒪`, is
`Σ_{p' ∈ 𝒪 ∪ (-𝒪)} 𝓜(p', p)`", for `𝒥^{(j)}`): in the regime, on every torus of the chain,
at every label `q` of `T^{(n+1)}`, every level `j ≤ n` and every set `s` of
pairs `𝒪 ≠ ℤp`, `Σ_{𝒪 ∈ s} 𝒥^{(j)}_𝒪(U(B))` (`windowCurrentTermOn`) is of class `C²` at `0` and
its symbol at `q` is `K⁻⁴ Σ_χ 𝓜_𝒥(χ)` over the characters `χ` of the pairs of `s`, for
`𝓜_𝒥 = levelCurrentFibreIntegrand`: it is `log Z^{(j)} - (F_{j+1} - F_j)` on the pairs of `s`
(`windowCurrentTermOn_eq_sum_sub_add`), whose parts have their integrands on these characters as
sums over the fibres (`eventually_hasPlaneWaveFibreSum_sum_levelBlochLogNormalisation_of_subset`,
`eventually_hasPlaneWaveFibreSum_windowFunctionalOn`).  So the integrand is canonical pair by pair:
its sums over the characters of each pair `𝒪 ≠ ℤp` are the symbols of the restrictions of
`𝒥^{(j)}` to the pairs. -/
theorem eventually_hasPlaneWaveFibreSum_windowCurrentTermOn [ConnectedSpace G.carrier] :
    ∀ᶠ P : ZeroCouplingSetting G L in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : Fin (n + 1)),
          ∀ s ⊆ (planeWave q).nonzeroBlochPairs,
          HasPlaneWaveFibreSum (P.windowCurrentTermOn n m q j s) q
            ({χ | (planeWave q).blochPair χ ∈ s}.indicator
              (P.levelCurrentFibreIntegrand n m q j)) := by
  filter_upwards [eventually_hasPlaneWaveFibreSum_sum_levelBlochLogNormalisation_of_subset,
    eventually_hasPlaneWaveFibreSum_windowFunctionalOn] with P hZ hF n m q j s hs
  rw [P.windowCurrentTermOn_eq_sum_sub_add n m q j.is_le s]
  refine (((hZ n m q j s hs).sub (hF n m q (j + 1) (by omega) s hs)).add
    (hF n m q j (by omega) s hs)).congr_integrand fun χ _ ↦ ?_
  simp only [← Set.indicator_sub', ← Set.indicator_add']
  rfl

/-- **The coset sum of the term of the current has its one-loop integrand as sum over the fibres**
(Supplement `S-sec:symbols`, "Symbols": `Π^N(p) = N^{-4} Σ_{p' ∉ ℤp} 𝓜(p', p)`, for `𝒥^{(j)}`):
in the regime, on every torus of the chain, at every label `q` of
`T^{(n+1)}` and every level `j ≤ n`, `𝒥^{(j)}(U(B))` summed over the cosets `𝒪 ≠ ℤp`
(`windowCurrentTerm`) is of class `C²` at `0` and its symbol at `q` is `K⁻⁴ Σ_{χ ∉ ℤψ_q} 𝓜_𝒥(χ)`
for `𝓜_𝒥 = levelCurrentFibreIntegrand` (`eventually_hasPlaneWaveFibreSum_windowCurrentTermOn` on
all the pairs `𝒪 ≠ ℤp`). -/
theorem eventually_hasPlaneWaveFibreSum_windowCurrentTerm [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : Fin (n + 1)),
          HasPlaneWaveFibreSum (P.windowCurrentTerm n m q j) q
            (P.levelCurrentFibreIntegrand n m q j) := by
  filter_upwards [eventually_hasPlaneWaveFibreSum_windowCurrentTermOn] with P hP n m q j
  exact (hP n m q j _ subset_rfl).of_indicator_nonzeroBlochPairs

/-- **The integrand of the current has the sums over the fibres of a representative with a
symbol** (Supplement `S-sec:symbols`, "Symbols": "for `N` larger than the ranges of the local
operators the fibre of each operator at `U = 1` is its infinite-volume symbol";
`S-prop:current-terms`, steps (c)–(e): "for `B` of momentum `p` each trace is
`∫ Tr 𝓜(q, p) d⁴q / (2π)^4` by Lemma `S-lem:infinite-volume`, with `𝓜(q, p)` the product of
the symbols of its factors", singular factors of total degree at most `2`,
`S-lem:one-loop-lipschitz`): in the regime, for every level `j` there are functions `g_m(q, χ)` on
the labels and the characters of the top lattice `T^{(j+1)}` of the tori `𝕋_m` of the chain of
the step `j + 1`, and an integrand `𝓜_j` with singularities of degree at most `2` at the points
`p' ≡ 0, ∓p` (`IsInfiniteVolumeIntegrand {-1, 0, 1} 2`), such that `𝓜_j` is the symbol of `g`
along the chain (`IsTorusSymbolAlong`), and for `m` large, at every label `q ≠ 0`, the sums of
`g_m(q, ·)` and of `levelCurrentFibreIntegrand` over the fibres `χ ∉ ℤψ_q` agree.

Take `g` to be the split of the vertex and loop summands of
`exists_oneLoopFibreSymbol_vertex_add_loop` along the leg `Δ̂`.
By `S-eq:current-term-determinant` and (c), its sum gives the same polarisation
as the current term. The drift vanishes since `Θ(1) = 0`. The split has a periodic symbol
because the leg does, and the leg is bounded on compact sets so it preserves the degree
of the singularities. We enlarge the singular set from `0, -p` to `0, ∓p` by inclusion.

The summands come from `windowVertexTrace` and `windowLoopTrace` by reindexing one order
of the internal lines on each coset (`exists_oneLoopFibreSymbol_windowCurrentTrace`). Their symbol
estimates are `exists_oneLoopFibreSymbol_windowVertexTrace` and
`exists_oneLoopFibreSymbol_blochFibreIntegrand_windowLoopFamily`. Only the sums of `g` and of
`levelCurrentFibreIntegrand` are identified. -/
theorem exists_isTorusSymbolAlong_sum_eq_sum_levelCurrentFibreIntegrand
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ j : ℕ,
      ∃ (g : ∀ m : ℕ, Site ((P.chainScales j m).cellNum (j + 1)) →
          AddChar (Site ((P.chainScales j m).cellNum (j + 1))) ℂ → Matrix (Fin 4) (Fin 4) ℂ)
        (M : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ),
        IsInfiniteVolumeIntegrand {-1, 0, 1} 2 M ∧
        IsTorusSymbolAlong atTop (fun m ↦ (P.chainScales j m).cellNum (j + 1)) {-1, 0, 1}
          (fun m q' q ↦ g m q (planeWave q')) M ∧
        ∀ᶠ m in atTop, ∀ q : Site ((P.chainScales j m).cellNum (j + 1)), q ≠ 0 →
          ∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave q), g m q χ =
            ∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave q),
              P.levelCurrentFibreIntegrand j m q (Fin.last j) χ := by
  obtain ⟨M, _, h⟩ := exists_oneLoopFibreSymbol_vertex_add_loop (L := L) hsimple
  filter_upwards [h, eventually_windowCurrentTerm_eq_windowCurrentLogDet_add,
    eventually_polarisation_windowCurrentLogDet, eventually_hasPlaneWaveFibreSum_windowCurrentTerm]
    with P hP hJ hpol hF j
  obtain ⟨τ, ρ, hsum⟩ := hP j
  let Δ := fun p : EuclideanSpace ℝ (Fin 4) ↦ minimalSymbol (Blocks.half L (j + 1)) p.ofLp
  have hc : ContinuousOn Δ {p | 0 < momentumDist p} :=
    ((continuous_minimalSymbol _).comp (by fun_prop)).continuousOn
  have hs : ({0, 1} : Finset ℤ) ⊆ {-1, 0, 1} := subset_insert _ _
  let g := fun m q χ ↦ polarisationSplitForm (Δ (torusMomentum q))
    (τ.fibre m q χ) (τ.fibre m q χ) (ρ.fibre m q χ)
  have ht := τ.isInfiniteVolumeIntegrand
  refine ⟨g, _, (ht.polarisationSplitForm ht ρ.isInfiniteVolumeIntegrand hc).mono hs,
    (τ.isSymbol.polarisationSplitForm τ.isSymbol ρ.isSymbol hc
      (momentumPeriodic_minimalSymbol _)).mono hs, ?_⟩
  filter_upwards [hsum] with m hm q hq
  -- Both representatives give the same normalised sum by (b)–(c).
  have hχ := hF j m q (Fin.last j)
  refine HasPlaneWaveFibreSum.sum_eq (g := g m q) ⟨hχ.contDiffAt, ?_⟩ hχ
  obtain ⟨c, hc'⟩ := hJ j m j le_rfl q
  rw [Fin.val_last, planeWaveSymbol_congr hc', planeWaveSymbol_add_const,
    planeWaveSymbol_congr_polarisation (hpol j m j le_rfl q)]
  simpa [g, Δ, momentum_eq_ofLp_torusMomentum, windowCurrentDrift,
    P.levelCurrentGradient_one hsimple, levelCurrentPairing] using (hm q hq).2

/-- **The sums over the fibres of the integrand of the current are means over the momenta of one
integrand** (Supplement `S-sec:symbols`, "Symbols": "We put
`Π^N(p) := N^{-4} Σ_{p' ∉ ℤp} 𝓜(p', p)`"; `S-prop:current-terms`, steps (c)–(e)): in the regime,
for every level `j` there is an integrand `𝓜_j` with singularities of degree at most `2` at the
points `p' ≡ 0, ∓p` (`IsInfiniteVolumeIntegrand {-1, 0, 1} 2`) such that on the tori `𝕋_m` of the
chain of the step `j + 1`, `m` large, at every label `q ≠ 0` of `T^{(j+1)}`, of momentum `p`, the
mean `N_m^{-4} Σ_{p' ∉ ℤp} 𝓜_j(p', p)` is `N_m^{-4} Σ_{χ ∉ ℤψ_q}` of
`levelCurrentFibreIntegrand`.

`𝓜_j` is the symbol of a representative with the same sums over the fibres
(`exists_isTorusSymbolAlong_sum_eq_sum_levelCurrentFibreIntegrand`), whose sums are the means of
its symbol (`IsTorusSymbolAlong.eventually_torusMean_eq_of_eventually_sum_eq`). -/
theorem exists_isInfiniteVolumeIntegrand_torusMean_eq_sum_levelCurrentFibreIntegrand
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ j : ℕ,
      ∃ M : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ,
        IsInfiniteVolumeIntegrand {-1, 0, 1} 2 M ∧
        ∀ᶠ m in atTop, ∀ q : Site ((P.chainScales j m).cellNum (j + 1)), q ≠ 0 →
          torusMean (momentumMultiples (torusMomentum q)) (M · (torusMomentum q))
              ((P.chainScales j m).cellNum (j + 1)) =
            (((P.chainScales j m).cellNum (j + 1) : ℂ) ^ 4)⁻¹ •
              ∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave q),
                P.levelCurrentFibreIntegrand j m q (Fin.last j) χ := by
  filter_upwards [exists_isTorusSymbolAlong_sum_eq_sum_levelCurrentFibreIntegrand hsimple]
    with P hP j
  obtain ⟨g, M, hM, hg, hsum⟩ := hP j
  refine ⟨M, hM, ?_⟩
  filter_upwards [hg.eventually_torusMean_eq_of_eventually_sum_eq (R := fun _ _ ↦ True)
    (hsum.mono fun _ hm q hq _ ↦ hm q hq)] with m hm q hq
  exact hm q hq trivial

/-- **The coset sums of the terms of the current are means over the momenta of one integrand**
(Supplement `S-sec:symbols`, "Symbols", `S-prop:current-terms`): in the regime, for every level `j`
there is an integrand `𝓜_j` with singularities of degree at most `2` at the points `p' ≡ 0, ∓p`
such that on the tori `𝕋_m` of the chain of the step `j + 1`, `m` large, at every label `q ≠ 0` of
`T^{(j+1)}`, the symbol of the coset sum of `𝒥^{(j)}` at `q` is the mean of `𝓜_j` over the momenta
of `T^{(j+1)}` off `ℤp` (`eventually_hasPlaneWaveFibreSum_windowCurrentTerm`,
`exists_isInfiniteVolumeIntegrand_torusMean_eq_sum_levelCurrentFibreIntegrand`). -/
theorem exists_isInfiniteVolumeIntegrand_planeWaveSymbol_windowCurrentTerm_eq_torusMean
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ j : ℕ,
      ∃ M : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ,
        IsInfiniteVolumeIntegrand {-1, 0, 1} 2 M ∧
        ∀ᶠ m in atTop, ∀ q : Site ((P.chainScales j m).cellNum (j + 1)), q ≠ 0 →
          planeWaveSymbol (P.windowCurrentTerm j m q j) q =
            torusMean (momentumMultiples (torusMomentum q)) (M · (torusMomentum q))
              ((P.chainScales j m).cellNum (j + 1)) := by
  filter_upwards [exists_isInfiniteVolumeIntegrand_torusMean_eq_sum_levelCurrentFibreIntegrand
    hsimple, eventually_hasPlaneWaveFibreSum_windowCurrentTerm] with P hM hF j
  obtain ⟨M, hM, hmean⟩ := hM j
  refine ⟨M, hM, ?_⟩
  filter_upwards [hmean] with m hm q hq
  have h := (hF j m q (Fin.last j)).planeWaveSymbol_eq
  rw [hm q hq]
  exact h

/-- **The coset sums of the terms of the current converge along the chain** (Supplement
`S-lem:infinite-volume`; Step 2 of `S-prop:one-loop-window`: the sums of the levels "converge to
the alias sums of the symbols of `S-prop:current-terms`"): in the regime, for every level `j` and
every label `θ` of `T^{(j+1)}` on a torus `𝕋_{m₀}` of the chain of the step `j + 1`, the coset sums
at `momentum θ` converge to `Π^{(j)}_𝒥(momentum θ)` as `m → ∞`.  At `θ = 0` the coset sums vanish
(`currentWindowSymbol_zero`), and so does the limit.

At `θ ≠ 0` the coset sums are, at the labels of the momentum of `θ`, the means of one integrand
(`exists_isInfiniteVolumeIntegrand_planeWaveSymbol_windowCurrentTerm_eq_torusMean`), which
converge along the chain (`IsInfiniteVolumeIntegrand.tendsto_atMomentum_torusChain`). -/
theorem tendsto_currentWindowSymbol [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ j m₀ : ℕ,
      ∀ θ : Site ((P.chainScales j m₀).cellNum (j + 1)),
        Tendsto (fun m ↦ P.currentWindowSymbol j m (momentum θ)) atTop
          (𝓝 (P.currentTermSymbol j (momentum θ))) := by
  filter_upwards [exists_isInfiniteVolumeIntegrand_planeWaveSymbol_windowCurrentTerm_eq_torusMean
    hsimple] with P hP j m₀ θ
  rcases eq_or_ne θ 0 with rfl | hθ
  · -- no cosets are formed at the momentum `0`
    have h0 : momentum (0 : Site ((P.chainScales j m₀).cellNum (j + 1))) = 0 :=
      momentum_eq_zero_iff.2 rfl
    simp only [h0, currentWindowSymbol_zero, currentTermSymbol_zero]
    exact tendsto_const_nhds
  obtain ⟨M, hM, hMeq⟩ := hP j
  have hθd := momentumDist_torusMomentum_pos_iff.2 hθ
  have h : Tendsto (fun m ↦ P.currentWindowSymbol j m (momentum θ)) atTop
      (𝓝 (infiniteVolumeIntegral M (torusMomentum θ))) := by
    refine hM.tendsto_atMomentum_torusChain (by norm_num) hθ ?_
    filter_upwards [hMeq] with m hm q hq
    have hq0 : q ≠ 0 := momentumDist_torusMomentum_pos_iff.1 (hq ▸ hθd)
    simp only [hq0, ↓reduceIte]
    rw [hm q hq0, hq]
  rwa [currentTermSymbol, h.limUnder_eq]

end ZeroCouplingSetting

end CoreLean.WilsonLoop
