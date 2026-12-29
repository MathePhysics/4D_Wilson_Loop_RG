module

public import CoreLean.WilsonLoop.Core.InfiniteVolume
public import CoreLean.WilsonLoop.Core.PlaneWaveSymbol
public import CoreLean.WilsonLoop.Core.TorusMomentumPolarisation

/-!
# The infinite-volume limit of the coset sums read at a momentum

The coset sums of Supplement `S-sec:symbols` are formed on each torus `(ℤ/N)^d` at the labels
`q ≢ 0`, and read at a fixed momentum `ξ` by `atMomentum`, which takes the value at the label of
momentum `ξ`, and `0` if there is none.  If on the tori of large side the coset sum at every label
`q ≠ 0` is the mean `N^{-d} Σ_{p' ∉ ℤp} 𝓜(p', p)` of one integrand `𝓜` at the momentum `p` of `q`,
then `S-lem:infinite-volume` gives the limit of the sums read at `ξ` as `N → ∞` through the sides
`N` of which `ξ` is a momentum (`torusSides {ξ}`): the labels of momentum `ξ` persist along this
filter (`eventually_exists_torusMomentum_eq`), and the limit is `∫ 𝓜(p', ξ) dp' / (2π)^d` at the
momenta `ξ ≢ 0` of a label.  The same holds along any filter whose sides tend to `torusSides {ξ}`,
such as the chain of tori of `S-prop:one-loop-window`.  At the other momenta the sums read at `ξ`
vanish, so that they converge at every `ξ`, to their `limUnder`.

## Main statements

* `CoreLean.WilsonLoop.eventually_exists_momentum_eq`: along `torusSides {ξ}` the momentum `ξ` of
  a label is the momentum of a label of each torus.
* `CoreLean.WilsonLoop.eventually_atMomentum_eq_of_tendsto_torusSides`: along any filter of sides
  tending to `torusSides {ξ}`, a family which is `a` at the labels of momentum `ξ` is `a` at `ξ`.
* `CoreLean.WilsonLoop.IsInfiniteVolumeIntegrand.tendsto_atMomentum_of_tendsto_torusSides`: **the
  coset sums read at the momentum of a label `q ≠ 0` converge to the integral along any filter of
  sides tending to `torusSides {ξ}`** (`S-lem:infinite-volume`), such as the chain of tori.
* `CoreLean.WilsonLoop.eventually_atMomentum_momentum_eq`: a family on the labels which is
  eventually a function of the momentum is eventually that function at `ξ`.
* `CoreLean.WilsonLoop.IsInfiniteVolumeIntegrand.tendsto_atMomentum_momentum`: **the coset sums
  read at the momentum of a label `q ≠ 0` converge to the integral** (`S-lem:infinite-volume`).
* `CoreLean.WilsonLoop.IsInfiniteVolumeIntegrand.tendsto_atMomentum_limUnder`: they converge at
  every momentum, to their limit.

## References

* Supplement `S-sec:symbols` ("Symbols"), `S-lem:infinite-volume`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace CoreLean.WilsonLoop

variable {d : ℕ}

/-- **Along `torusSides {ξ}` the momentum `ξ` of a label is the momentum of a label of each
torus** (`eventually_exists_torusMomentum_eq`). -/
theorem eventually_exists_momentum_eq {N : ℕ} [NeZero N] (q : Fin d → ZMod N) :
    ∀ᶠ N' : ℕ+ in torusSides {WithLp.toLp 2 (momentum q)},
      ∃ q' : Fin d → ZMod N', momentum q' = momentum q :=
  (eventually_exists_torusMomentum_eq q).mono fun _ ⟨q', hq'⟩ ↦
    ⟨q', by rw [momentum_eq_ofLp_torusMomentum, hq', momentum_eq_ofLp_torusMomentum]⟩

/-- **A family which takes the value `a b` at the labels of a momentum takes it at the
momentum**: if along a filter `l` the sides `σ b` tend to `torusSides {p}` for the momentum `p` of
a label `q₀`, and the family `g b` of the labels of `(ℤ/σ b)^d` is eventually `a b` at the labels
of momentum `p`, then its value at `p` (`atMomentum`) is eventually `a b`: along `torusSides {p}`
the momentum `p` is that of a label (`eventually_exists_torusMomentum_eq`), and the value at the
momentum of a label is the value at the label (`atMomentum_momentum`). -/
theorem eventually_atMomentum_eq_of_tendsto_torusSides {α β : Type*} [AddCommMonoid α]
    {l : Filter β} {σ : β → ℕ+} {N₀ : ℕ} [NeZero N₀] {q₀ : Fin d → ZMod N₀}
    (hσ : Tendsto σ l (torusSides {torusMomentum q₀})) {g : ∀ b, (Fin d → ZMod (σ b)) → α}
    {a : β → α}
    (hg : ∀ᶠ b in l, ∀ q : Fin d → ZMod (σ b), torusMomentum q = torusMomentum q₀ → g b q = a b) :
    ∀ᶠ b in l, atMomentum (g b) (momentum q₀) = a b := by
  filter_upwards [hg, hσ.eventually (eventually_exists_torusMomentum_eq q₀)] with b hb hex
  obtain ⟨q, hq⟩ : ∃ q : Fin d → ZMod (σ b), torusMomentum q = torusMomentum q₀ := hex
  have hp : momentum q = momentum q₀ := by
    rw [momentum_eq_ofLp_torusMomentum, hq, momentum_eq_ofLp_torusMomentum]
  rw [← hp, atMomentum_momentum, hb q hq]

/-- **A family on the labels which is eventually a function of the momentum is eventually that
function at the momentum of a label, read with `atMomentum`**: if along a filter the values
`f i q` at the labels `q ≠ 0` of the tori `(ℤ/N_i)^d` are eventually `g i` at the momentum of `q`,
and the momentum `ξ` of a label `q₀ ≠ 0` is eventually the momentum of a label of `(ℤ/N_i)^d`
(`eventually_exists_momentum_eq` along `torusSides {ξ}`), then `f i` read at `ξ` is eventually
`g i ξ`. -/
theorem eventually_atMomentum_momentum_eq {α κ : Type*} [AddCommMonoid α] {l : Filter κ}
    {N : κ → ℕ} [∀ i, NeZero (N i)] {f : ∀ i, (Fin d → ZMod (N i)) → α}
    {g : κ → (Fin d → ℝ) → α}
    (hf : ∀ᶠ i in l, ∀ q : Fin d → ZMod (N i), q ≠ 0 → f i q = g i (momentum q))
    {N₀ : ℕ} [NeZero N₀] {q₀ : Fin d → ZMod N₀} (hq₀ : q₀ ≠ 0)
    (hex : ∀ᶠ i in l, ∃ q : Fin d → ZMod (N i), momentum q = momentum q₀) :
    ∀ᶠ i in l, atMomentum (f i) (momentum q₀) = g i (momentum q₀) := by
  filter_upwards [hf, hex] with i hi ⟨q, hq⟩
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hq₀ (momentum_eq_zero_iff.1 (hq.symm.trans (momentum_eq_zero_iff.2 rfl)))
  rw [← hq, atMomentum_momentum, hi q hq0]

namespace IsInfiniteVolumeIntegrand

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {K : Finset ℤ}
  {s : ℝ} {M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → E}
  {f : ∀ N : ℕ+, (Fin d → ZMod N) → E}

/-- **The coset sums read at the momentum of a label converge to the integral, along any filter
of sides** (Supplement `S-lem:infinite-volume`, for the coset sums of `S-sec:symbols`): if along
a filter `l` the sides `σ b` tend to `torusSides {p}` for the momentum `p` of a label `q₀ ≠ 0`,
and the family `g b` of the labels of `(ℤ/σ b)^d` is eventually, at the labels of momentum `p`,
the mean `(σ b)^{-d} Σ_{p' ∉ ℤp} 𝓜(p', p)` of an integrand with singularities of degree at most
`s < d`, then its values at `p` (`atMomentum`) tend to `∫_{[-π, π]^d} 𝓜(p', p) dp' / (2π)^d`
(`eventually_atMomentum_eq_of_tendsto_torusSides`,
`IsInfiniteVolumeIntegrand.tendsto_of_eventually_eq_torusMean`).  The filter is `torusSides {p}`
itself in `tendsto_atMomentum_momentum`, and the chain of tori in
`IsInfiniteVolumeIntegrand.tendsto_atMomentum_torusChain`. -/
theorem tendsto_atMomentum_of_tendsto_torusSides (hM : IsInfiniteVolumeIntegrand K s M)
    (hs : s < d) {β : Type*} {l : Filter β} {σ : β → ℕ+} {N₀ : ℕ} [NeZero N₀]
    {q₀ : Fin d → ZMod N₀} (hq₀ : q₀ ≠ 0) (hσ : Tendsto σ l (torusSides {torusMomentum q₀}))
    {g : ∀ b, (Fin d → ZMod (σ b)) → E}
    (hg : ∀ᶠ b in l, ∀ q : Fin d → ZMod (σ b), torusMomentum q = torusMomentum q₀ →
      g b q = torusMean (momentumMultiples (torusMomentum q₀)) (M · (torusMomentum q₀)) (σ b)) :
    Tendsto (fun b ↦ atMomentum (g b) (momentum q₀)) l
      (𝓝 (infiniteVolumeIntegral M (torusMomentum q₀))) := by
  have hp := torusMomentum_mem_torusMomenta q₀
  -- the degree may be taken `≥ 0` (`mono_degree`), and `d > 0` as there is a label `q₀ ≠ 0`
  have hd : (0 : ℝ) < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · exact absurd (Subsingleton.elim q₀ 0) hq₀
    · exact_mod_cast h
  exact (hM.mono_degree (le_max_left s 0)).tendsto_of_eventually_eq_torusMean (le_max_right _ _)
    (by simpa using max_lt hs hd) (momentumDist_torusMomentum_pos_iff.2 hq₀)
    (isClosed_momentumMultiples hp) (countable_momentumMultiples hp) subset_rfl hσ
    (eventually_atMomentum_eq_of_tendsto_torusSides hσ hg)

/-- **The coset sums read at the momentum of a label converge to the integral**
(Supplement `S-lem:infinite-volume`, for the coset sums of `S-sec:symbols`): if on the tori of
large side the value `f N q` at every label `q ≠ 0` is the mean `N^{-d} Σ_{p' ∉ ℤp} 𝓜(p', p)` at
the momentum `p` of `q`, for an integrand `𝓜` with singularities of degree at most `s < d`, then
at the momentum `ξ` of a label `q₀ ≠ 0` of one torus the values `f N` at `ξ` tend to
`∫_{[-π, π]^d} 𝓜(p', ξ) dp' / (2π)^d` as `N → ∞` through the sides of which `ξ` is a momentum
(`tendsto_atMomentum_of_tendsto_torusSides` along `torusSides {ξ}`). -/
theorem tendsto_atMomentum_momentum (hM : IsInfiniteVolumeIntegrand K s M) (hs : s < d)
    (hf : ∀ᶠ N : ℕ+ in atTop, ∀ q : Fin d → ZMod N, q ≠ 0 →
      f N q = torusMean (momentumMultiples (torusMomentum q)) (M · (torusMomentum q)) N)
    {N₀ : ℕ} [NeZero N₀] {q₀ : Fin d → ZMod N₀} (hq₀ : q₀ ≠ 0) :
    Tendsto (fun N : ℕ+ ↦ atMomentum (f N) (momentum q₀))
      (torusSides {WithLp.toLp 2 (momentum q₀)})
      (𝓝 (infiniteVolumeIntegral M (torusMomentum q₀))) := by
  rw [toLp_momentum]
  refine hM.tendsto_atMomentum_of_tendsto_torusSides hs hq₀ tendsto_id ?_
  filter_upwards [torusSides_le_atTop _ hf] with N hN q hq
  have hp : momentum q = momentum q₀ := by
    rw [momentum_eq_ofLp_torusMomentum, hq, momentum_eq_ofLp_torusMomentum]
  rw [hN q fun h ↦ hq₀ (momentum_eq_zero_iff.1 (hp ▸ momentum_eq_zero_iff.2 h)), hq]
  rfl

/-- **The coset sums read at a momentum converge** (Supplement `S-lem:infinite-volume`): under
the hypotheses of `tendsto_atMomentum_momentum`, if moreover `f N 0 = 0` (no cosets are formed
at `ξ ≡ 0`), the values `f N` at any momentum `ξ` converge along `torusSides {ξ}`, to their limit:
at the momentum of a label `q₀ ≠ 0` by `tendsto_atMomentum_momentum`, and at the other momenta
they vanish. -/
theorem tendsto_atMomentum_limUnder (hM : IsInfiniteVolumeIntegrand K s M) (hs : s < d)
    (hf : ∀ᶠ N : ℕ+ in atTop, ∀ q : Fin d → ZMod N, q ≠ 0 →
      f N q = torusMean (momentumMultiples (torusMomentum q)) (M · (torusMomentum q)) N)
    (hf₀ : ∀ N, f N 0 = 0) (ξ : Fin d → ℝ) :
    Tendsto (fun N : ℕ+ ↦ atMomentum (f N) ξ) (torusSides {WithLp.toLp 2 ξ})
      (𝓝 (limUnder (torusSides {WithLp.toLp 2 ξ}) fun N : ℕ+ ↦ atMomentum (f N) ξ)) := by
  rcases (torusSides {WithLp.toLp 2 ξ}).eq_or_neBot with h | h
  · rw [h]
    exact tendsto_bot
  refine tendsto_nhds_limUnder ?_
  by_cases hξ : ∃ (N₀ : ℕ+) (q₀ : Fin d → ZMod N₀), q₀ ≠ 0 ∧ momentum q₀ = ξ
  · obtain ⟨N₀, q₀, hq₀, rfl⟩ := hξ
    exact ⟨_, hM.tendsto_atMomentum_momentum hs hf hq₀⟩
  · -- the values at `ξ` vanish: a label of momentum `ξ` is `0`
    refine ⟨0, tendsto_const_nhds.congr fun N ↦ (Finset.sum_eq_zero fun q hq ↦ ?_).symm⟩
    by_cases hq0 : q = 0
    · rw [hq0, hf₀]
    · exact absurd ⟨N, q, hq0, (Finset.mem_filter.1 hq).2⟩ hξ

end IsInfiniteVolumeIntegrand

end CoreLean.WilsonLoop
