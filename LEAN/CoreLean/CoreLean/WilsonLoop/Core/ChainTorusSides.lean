module

public import CoreLean.WilsonLoop.Core.InfiniteVolume
public import CoreLean.WilsonLoop.Core.TorusChain

/-!
# The tori of the chain through the momenta of one torus

The limits of `S-lem:infinite-volume` are taken as `N → ∞` through the sides `N` of the tori which
have a fixed momentum `p` (`torusSides {p}`), while the symbols of the one-loop window are limits
along the chain `𝔗_∞` of the tori `𝕋_m` (`S-prop:one-loop-window`, Step 2; `S-prop:top-level`).
The tori of the chain cover each other, so that a momentum of `𝕋_{m₀}` is a momentum of every
`𝕋_m`, `m ≥ m₀`, and their sides tend to infinity: along the chain the sides tend to
`torusSides {p}`, and the means over the momenta of `S-lem:infinite-volume` converge along the
chain.

## Main statements

* `CoreLean.WilsonLoop.tendsto_torusSides_iff`: a family of sides tends to `torusSides A` iff it
  tends to infinity and eventually has the points of `A` among its momenta.
* `CoreLean.WilsonLoop.torusMomenta_le_of_dvd`: the momenta of a torus are momenta of the tori of
  the multiples of its side.
* `CoreLean.WilsonLoop.Scales.tendsto_cellNum_torusChain_torusSides`: along the chain the sides
  of the lattices `T^{(i)}` tend to `torusSides {p}` for every momentum `p` of `T^{(i)}` on one
  torus of the chain.
* `CoreLean.WilsonLoop.IsInfiniteVolumeIntegrand.tendsto_torusMean_torusChain`:
  **`S-lem:infinite-volume` along the chain**: for a momentum `p ≢ 0` of `T^{(i)}` on a torus of
  the chain, the means over the momenta of `T^{(i)}` off a closed countable set `S ⊇ ℤp` converge
  along the chain to the integral.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-lem:infinite-volume`, `S-prop:top-level`,
  `S-prop:one-loop-window` (Step 2); [WL] Section 4.1 (the chain `𝔗_∞`).
-/

@[expose] public section

open Set Filter Topology EuclideanSpace
open scoped Real

namespace CoreLean.WilsonLoop

variable {ι : Type*}

/-- **A family of sides tends to `torusSides A` iff it tends to infinity and eventually has the
points of `A` among its momenta.** -/
theorem tendsto_torusSides_iff {α : Type*} {l : Filter α} {N : α → ℕ+}
    {A : Set (EuclideanSpace ℝ ι)} :
    Tendsto N l (torusSides A) ↔ Tendsto N l atTop ∧ ∀ᶠ a in l, A ⊆ torusMomenta ι (N a) := by
  rw [torusSides, tendsto_inf, tendsto_principal]
  rfl

/-- **A family of sides which tends to infinity, and eventually has the points of `A` among its
momenta, tends to `torusSides A`.** -/
theorem tendsto_torusSides {α : Type*} {l : Filter α} {N : α → ℕ+}
    {A : Set (EuclideanSpace ℝ ι)} (hN : Tendsto N l atTop)
    (hA : ∀ᶠ a in l, A ⊆ torusMomenta ι (N a)) : Tendsto N l (torusSides A) :=
  tendsto_torusSides_iff.2 ⟨hN, hA⟩

/-- **The momenta of a torus are momenta of the tori of the multiples of its side**:
`(2π/N) ℤ^ι ⊆ (2π/N') ℤ^ι` for `N ∣ N'`, `N' ≠ 0`. -/
theorem torusMomenta_le_of_dvd {N N' : ℕ} [NeZero N'] (h : N ∣ N') :
    torusMomenta ι N ≤ torusMomenta ι N' := by
  obtain ⟨k, rfl⟩ := h
  have : NeZero k := ⟨right_ne_zero_of_mul (NeZero.ne (N * k))⟩
  simpa [torusMomenta, div_div] using
    cubicLattice_le_cubicLattice_div_natCast (ι := ι) (a := π / N) k

namespace Scales

variable {L : ℕ} {hL : Odd L} {h3 : 3 ≤ L} {n e : ℕ}

/-- **On the chain the lattices `T^{(i)}` of the earlier tori divide those of the later ones**:
`2L^{e+m₀+1+(n+1)-i} ∣ 2L^{e+m+1+(n+1)-i}` for `m₀ ≤ m` (truncated subtraction). -/
theorem cellNum_torusChain_dvd (i : ℕ) {m₀ m : ℕ} (h : m₀ ≤ m) :
    (torusChain L hL h3 n e m₀).cellNum i ∣ (torusChain L hL h3 n e m).cellNum i := by
  simp only [cellNum, torusChain_k, torusChain_mT]
  exact Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow L (by omega))

/-- **A momentum of a lattice `T^{(i)}` of a torus of the chain is a momentum of the same lattice
of every later torus**: for `m₀ ≤ m` and a label `q₀` of `T^{(i)}` of `𝕋_{m₀}`, some label of
`T^{(i)}` of `𝕋_m` has the momentum of `q₀` (`cellNum_torusChain_dvd`). -/
theorem exists_torusMomentum_eq_torusChain_of_le (i : ℕ) {m₀ m : ℕ} (h : m₀ ≤ m)
    (q₀ : ι → ZMod ((torusChain L hL h3 n e m₀).cellNum i)) :
    ∃ q : ι → ZMod ((torusChain L hL h3 n e m).cellNum i), torusMomentum q = torusMomentum q₀ :=
  exists_torusMomentum_eq_of_mem_torusMomenta
    (torusMomenta_le_of_dvd (cellNum_torusChain_dvd i h) (torusMomentum_mem_torusMomenta q₀))

/-- **Along the chain the sides of the lattices `T^{(i)}` tend to infinity.** -/
theorem tendsto_cellNum_torusChain (i : ℕ) :
    Tendsto (fun m ↦ (torusChain L hL h3 n e m).cellNum i) atTop atTop := by
  refine tendsto_atTop_mono (fun m ↦ ?_) (tendsto_sub_atTop_nat i)
  simp only [cellNum, torusChain_k, torusChain_mT]
  calc m - i ≤ L ^ (m - i) := (Nat.lt_pow_self (by omega)).le
    _ ≤ L ^ (e + m + 1 + (n + 1) - i) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ 2 * L ^ (e + m + 1 + (n + 1) - i) := Nat.le_mul_of_pos_left _ two_pos

/-- **Along the chain the sides of the lattices `T^{(i)}` tend to `torusSides {p}`** for the
momentum `p` of a label of `T^{(i)}` on one torus `𝕋_{m₀}` of the chain: the later tori cover
`𝕋_{m₀}` (`cellNum_torusChain_dvd`), and their sides tend to infinity. -/
theorem tendsto_cellNum_torusChain_torusSides (i m₀ : ℕ)
    (q : ι → ZMod ((torusChain L hL h3 n e m₀).cellNum i)) :
    Tendsto (fun m ↦ (⟨(torusChain L hL h3 n e m).cellNum i, NeZero.pos _⟩ : ℕ+)) atTop
      (torusSides {torusMomentum q}) := by
  refine tendsto_torusSides
    (tendsto_atTop.2 fun N ↦ tendsto_atTop.1 (tendsto_cellNum_torusChain i) N) ?_
  filter_upwards [eventually_ge_atTop m₀] with m hm
  exact singleton_subset_iff.2
    (torusMomenta_le_of_dvd (cellNum_torusChain_dvd i hm) (torusMomentum_mem_torusMomenta q))

end Scales

/-- **`S-lem:infinite-volume` along the chain**: for an integrand `𝓜` with singularities of
degree at most `s < #ι` (`IsInfiniteVolumeIntegrand`), a label `q ≠ 0` of the lattice `T^{(i)}`
on a torus `𝕋_{m₀}` of the chain, of momentum `p`, and a closed countable set `S ⊇ ℤp + 2πℤ^ι`
of omitted momenta, the means `N_m^{-#ι} Σ_{p' ∉ S} 𝓜(p', p)` over the momenta of `T^{(i)}` on
the tori `𝕋_m` of the chain converge to `∫_{[-π, π]^ι} 𝓜(p', p) dp' / (2π)^#ι`
(`IsInfiniteVolumeIntegrand.tendsto_of_eventually_eq_torusMean`, along
`Scales.tendsto_cellNum_torusChain_torusSides`). -/
theorem IsInfiniteVolumeIntegrand.tendsto_torusMean_torusChain [Fintype ι] [DecidableEq ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {K : Finset ℤ} {s : ℝ}
    {M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E} (hM : IsInfiniteVolumeIntegrand K s M)
    (hs₀ : 0 ≤ s) (hs : s < Fintype.card ι) {L : ℕ} {hL : Odd L} {h3 : 3 ≤ L} {n e i m₀ : ℕ}
    {q : ι → ZMod ((Scales.torusChain L hL h3 n e m₀).cellNum i)} (hq : q ≠ 0)
    {S : Set (EuclideanSpace ℝ ι)} (hS : IsClosed S) (hSc : S.Countable)
    (hpS : (momentumMultiples (torusMomentum q) : Set _) ⊆ S) :
    Tendsto (fun m ↦
      torusMean S (M · (torusMomentum q)) ((Scales.torusChain L hL h3 n e m).cellNum i)) atTop
      (𝓝 (infiniteVolumeIntegral M (torusMomentum q))) :=
  hM.tendsto_of_eventually_eq_torusMean hs₀ hs (momentumDist_torusMomentum_pos_iff.2 hq) hS hSc
    hpS (Scales.tendsto_cellNum_torusChain_torusSides i m₀ q) (.of_forall fun _ ↦ rfl)

end CoreLean.WilsonLoop
