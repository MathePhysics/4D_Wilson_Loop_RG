module

public import CoreLean.WilsonLoop.Core.ChainTorusSides
public import CoreLean.WilsonLoop.Core.InfiniteVolumeAtMomentum

/-!
# Coset sums read at a momentum along the chain

The symbols of the one-loop window are limits along the chain `𝔗_∞` of the tori `𝕋_m` of objects
indexed by the labels of a lattice `T^{(i)}` of each torus, read at a fixed momentum `p` of one
torus `𝕋_{m₀}` (`atMomentum`): the coset sums of Supplement `S-sec:symbols`
(`ZeroCouplingSetting.topWindowSymbol`, `ZeroCouplingSetting.currentWindowSymbol`).  On the later
tori the momentum `p` is that of exactly one label, so that an identity between such objects which
holds at the labels of momentum `p` holds for their values at `p`; and if these values are the
means over the momenta of an integrand of `S-lem:infinite-volume`, they converge to its integral.
Both statements hold along any filter of sides tending to `torusSides {p}`
(`eventually_atMomentum_eq_of_tendsto_torusSides`,
`IsInfiniteVolumeIntegrand.tendsto_atMomentum_of_tendsto_torusSides`); here they are specialised
to the chain (`Scales.tendsto_cellNum_torusChain_torusSides`).

## Main statements

* `eventually_atMomentum_eq_of_torusMomentum_eq`: if on the later tori of the chain a family takes
  the value `a m` at the labels with the momentum of a label `q` of `𝕋_{m₀}`, its value at the
  momentum of `q` is eventually `a m`.
* `IsInfiniteVolumeIntegrand.tendsto_of_eventually_eq_torusMean_torusChain`: a sequence which is
  eventually the means `N_m^{-#ι} Σ_{p' ∉ ℤp} 𝓜(p', p)` along the chain converges to the integral.
* `IsInfiniteVolumeIntegrand.tendsto_atMomentum_torusChain`: **the coset sums read at the momentum
  of a label `q ≠ 0` converge along the chain**, when they are the means of an integrand at the
  labels of that momentum (Supplement `S-lem:infinite-volume`).

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols`, `S-lem:infinite-volume`,
  `S-prop:top-level`, `S-prop:one-loop-window` (Step 2).
-/

@[expose] public section

open Filter Topology

namespace CoreLean.WilsonLoop

namespace Scales

variable {d L : ℕ} {hL : Odd L} {h3 : 3 ≤ L} {n e i m₀ : ℕ} {α : Type*} [AddCommMonoid α]

/-- **A family which takes the value `a m` at the labels of a momentum takes it at the momentum**,
along the chain: if on the later tori `𝕋_m` of the chain the family `g m` of the labels of
`T^{(i)}` is `a m` at the labels with the momentum of a label `q` of `T^{(i)}` on `𝕋_{m₀}`, then
its value at the momentum of `q` (`atMomentum`) is eventually `a m`
(`eventually_atMomentum_eq_of_tendsto_torusSides` along
`Scales.tendsto_cellNum_torusChain_torusSides`). -/
theorem eventually_atMomentum_eq_of_torusMomentum_eq
    {g : ∀ m, (Fin d → ZMod ((torusChain L hL h3 n e m).cellNum i)) → α}
    {q : Fin d → ZMod ((torusChain L hL h3 n e m₀).cellNum i)} {a : ℕ → α}
    (hg : ∀ᶠ m in atTop, ∀ q' : Fin d → ZMod ((torusChain L hL h3 n e m).cellNum i),
      torusMomentum q' = torusMomentum q → g m q' = a m) :
    ∀ᶠ m in atTop, atMomentum (g m) (momentum q) = a m :=
  eventually_atMomentum_eq_of_tendsto_torusSides (tendsto_cellNum_torusChain_torusSides i m₀ q) hg

end Scales

namespace IsInfiniteVolumeIntegrand

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] {K : Finset ℤ} {s : ℝ}
  {M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E} {L : ℕ} {hL : Odd L} {h3 : 3 ≤ L}
  {n e i m₀ : ℕ}

/-- **A sequence which is eventually the means of an integrand along the chain converges to its
integral** (Supplement `S-lem:infinite-volume`, along the chain): for an integrand `𝓜` with
singularities of degree at most `s < #ι` and a label `q ≠ 0` of `T^{(i)}` on a torus `𝕋_{m₀}` of
the chain, of momentum `p`, a sequence which is eventually `N_m^{-#ι} Σ_{p' ∉ ℤp} 𝓜(p', p)`, the
mean over the momenta of `T^{(i)}` on `𝕋_m`, tends to `∫_{[-π, π]^ι} 𝓜(p', p) dp' / (2π)^#ι`
(`IsInfiniteVolumeIntegrand.tendsto_of_eventually_eq_torusMean` along
`Scales.tendsto_cellNum_torusChain_torusSides`). -/
theorem tendsto_of_eventually_eq_torusMean_torusChain (hM : IsInfiniteVolumeIntegrand K s M)
    (hs₀ : 0 ≤ s) (hs : s < Fintype.card ι)
    {q : ι → ZMod ((Scales.torusChain L hL h3 n e m₀).cellNum i)} (hq : q ≠ 0) {f : ℕ → E}
    (hf : ∀ᶠ m in atTop, f m = torusMean (momentumMultiples (torusMomentum q))
      (M · (torusMomentum q)) ((Scales.torusChain L hL h3 n e m).cellNum i)) :
    Tendsto f atTop (𝓝 (infiniteVolumeIntegral M (torusMomentum q))) :=
  have hp := torusMomentum_mem_torusMomenta q
  hM.tendsto_of_eventually_eq_torusMean hs₀ hs (momentumDist_torusMomentum_pos_iff.2 hq)
    (isClosed_momentumMultiples hp) (countable_momentumMultiples hp) subset_rfl
    (Scales.tendsto_cellNum_torusChain_torusSides i m₀ q) hf

end IsInfiniteVolumeIntegrand

namespace IsInfiniteVolumeIntegrand

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {K : Finset ℤ} {s : ℝ} {M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → E} {L : ℕ}
  {hL : Odd L} {h3 : 3 ≤ L} {n e i m₀ : ℕ}

/-- **The coset sums read at the momentum of a label converge along the chain** (Supplement
`S-lem:infinite-volume`, for the coset sums of `S-sec:symbols` along the chain; `S-prop:top-level`,
Step 2 of `S-prop:one-loop-window`): if on the later tori `𝕋_m` of the chain the family `g m` of
the labels of `T^{(i)}` is, at the labels with the momentum `p` of a label `q ≠ 0` of `𝕋_{m₀}`, the
mean `N_m^{-d} Σ_{p' ∉ ℤp} 𝓜(p', p)` of an integrand with singularities of degree at most
`s < d`, then its values at `p` (`atMomentum`) tend to `∫_{[-π, π]^d} 𝓜(p', p) dp' / (2π)^d`
(`tendsto_atMomentum_of_tendsto_torusSides` along
`Scales.tendsto_cellNum_torusChain_torusSides`). -/
theorem tendsto_atMomentum_torusChain (hM : IsInfiniteVolumeIntegrand K s M) (hs : s < d)
    {g : ∀ m, (Fin d → ZMod ((Scales.torusChain L hL h3 n e m).cellNum i)) → E}
    {q : Fin d → ZMod ((Scales.torusChain L hL h3 n e m₀).cellNum i)} (hq : q ≠ 0)
    (hg : ∀ᶠ m in atTop, ∀ q' : Fin d → ZMod ((Scales.torusChain L hL h3 n e m).cellNum i),
      torusMomentum q' = torusMomentum q →
        g m q' = torusMean (momentumMultiples (torusMomentum q)) (M · (torusMomentum q))
          ((Scales.torusChain L hL h3 n e m).cellNum i)) :
    Tendsto (fun m ↦ atMomentum (g m) (momentum q)) atTop
      (𝓝 (infiniteVolumeIntegral M (torusMomentum q))) :=
  hM.tendsto_atMomentum_of_tendsto_torusSides hs hq
    (Scales.tendsto_cellNum_torusChain_torusSides i m₀ q) hg

end IsInfiniteVolumeIntegrand

end CoreLean.WilsonLoop
