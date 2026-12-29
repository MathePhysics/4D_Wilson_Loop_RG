module

public import Mathlib.MeasureTheory.Group.Integral
public import CoreLean.WilsonLoop.Core.InfiniteVolumeIntegrand
public import CoreLean.WilsonLoop.Core.TorusStep

/-!
# Sums over the momenta of a torus and their limit in infinite volume

The second-order coefficient of a quantity of the one-loop window, on a torus of side `N`, is a
sum over the momenta `p' ∈ (2π/N) ℤ^d mod 2π` of the torus of a one-loop integrand `𝓜(p', p)`
with internal lines at `p'` and `p' + p`; the sum omits the momenta of the coset `ℤp` and is
normalised by the number `N^d` of momenta,
`Π^N(p) = N^{-d} Σ_{p' ∉ ℤp} 𝓜(p', p)`.  Supplement `S-lem:infinite-volume` takes its limit as
`N → ∞`: the integral `∫_{[-π, π]^d} 𝓜(p', p) d^dp' / (2π)^d`, continuous in `p ≢ 0`.

## Main definitions

* `CoreLean.WilsonLoop.momentumMultiples p`: the subgroup `ℤp + 2π ℤ^ι`, the momenta of the
  coset `ℤp` modulo `2π`.
* `CoreLean.WilsonLoop.finiteVolumeSum M N p`: `Π^N(p)`.
* `CoreLean.WilsonLoop.infiniteVolumeIntegral M p`: `∫_{[-π, π]^ι} 𝓜(p', p) dp' / (2π)^#ι`.

The hypotheses of the lemma on `𝓜` are `CoreLean.WilsonLoop.IsInfiniteVolumeIntegrand K s M`
(`Core/InfiniteVolumeIntegrand.lean`): joint continuity off the singular points and
singularities of degree at most `s` at the points `p' ≡ -kp`, `k ∈ K`, uniformly for `p` in
compact sets; the source's case is `K = {0, 1}`.

## Main statements

* `CoreLean.WilsonLoop.IsInfiniteVolumeIntegrand.tendsto_torusMean`: the sums over the momenta
  off any closed countable set `S ⊇ ℤp + 2π ℤ^ι` converge to the integral as `N → ∞` through the
  `N` with `p ∈ (2π/N) ℤ^d`; `CoreLean.WilsonLoop.tendsto_finiteVolumeSum`: so does `Π^N(p)`, the
  case `S = ℤp + 2π ℤ^ι` (`S-lem:infinite-volume`, the limit);
  `CoreLean.WilsonLoop.IsInfiniteVolumeIntegrand.tendsto_of_eventually_eq_torusMean`: so does any
  quantity which is eventually such a mean, along any filter whose sides tend to `torusSides {p}`.
* `CoreLean.WilsonLoop.continuousOn_infiniteVolumeIntegral`: the limit is continuous in
  `p ≢ 0` (`S-lem:infinite-volume`, the continuity).
* `CoreLean.WilsonLoop.eqOn_of_eqOn_iUnion_torusMomenta`: an identity between continuous
  functions of `p ≢ 0` which holds at the momenta of all the tori holds for every `p ≢ 0`
  (`S-lem:infinite-volume`, the consequence).  At those momenta the filter `torusSides {p}` of
  the limit is not trivial (`CoreLean.WilsonLoop.torusSides_singleton_neBot`).

## Implementation notes

* **Dimension, degree, singular points.**  The source takes `d = 4`, singularities of degree `2`
  and the singular points `0, -p`.  Here the index type `ι` is any finite type, the degree any
  `s < #ι`, the range in which `|p'|^{-s}` is locally integrable, and the singular points are
  `-kp` for `k` in any finite set `K` of integers, with any closed countable set of omitted
  momenta containing `ℤp`: this is the form in which the lemma is used, with the three singular
  points `0, ∓p₀` in `prop:top-level` (e) and with further omitted momenta in Step 2 of
  `prop:one-loop-window`.
* **The hypotheses.**  "Singularities of degree at most `s` at `p' ∈ {0, -p} mod 2π`, uniformly
  for `p` in compact subsets of `ℝ^d ∖ 2πℤ^d`" is read as the bound
  `‖𝓜(p', p)‖ ≤ C_L Σ_{k ∈ K} d(p' + kp)^{-s}` for `p` in a compact set `L` of momenta `p ≢ 0`
  and `p'` in the Brillouin zone off the singular points, with `d` the distance to `2π ℤ^d`
  (`CoreLean.WilsonLoop.momentumDist`).  With the joint continuity and `s ≥ 0` this is
  equivalent to the local bounds near the singular points
  (`CoreLean.WilsonLoop.isInfiniteVolumeIntegrand_iff_local`), since `𝓜` is bounded on the
  compact set of the `(p', p)` at distance at least `r` from them.  No periodicity of `𝓜` in `p'` is
  assumed: the momenta of the torus are taken in `(-π, π]^d` and the integral over `[-π, π]^d`.
* **The proof.**  The limit is `CoreLean.WilsonLoop.tendsto_torusMean`, by dominated convergence
  for step functions.  The source's proof instead cuts out `r`-neighbourhoods of the singular
  points and counts the momenta in them.  For the continuity, the weights
  `w_k = d(p' + kp)^{-s} / Σ_{j ∈ K} d(p' + jp)^{-s}` split `𝓜` into terms `w_k 𝓜` with a single
  singularity each, `‖w_k 𝓜‖ ≤ C d(p' + kp)^{-s}`; after the translation `p' ↦ p' - kp` the
  term `k` is dominated by a fixed multiple of `d(p')^{-s}` on a ball, uniformly for `p` near
  `p₀`, and dominated convergence applies to each term.  The source instead uses the uniform
  convergence of `𝓜(·, p)` off the `r`-neighbourhoods of the singular points.

## References

* Balaban supplement, `lem:infinite-volume` and the definition of `Π^N` before it
  (Section "Cosets" and "Symbols" of the one-loop window); the lemma is applied in
  `prop:top-level` (e) and in Step 2 of the proof of `prop:one-loop-window`
  (`CoreLean.WilsonLoop.exists_gaussianTotal_symbol_sub_oneLoop_le`).
* [WL] `lem:infinite-volume`, the coefficients in infinite volume of the families of regular
  terms, which is a different statement
  (`CoreLean.WilsonLoop.exists_tendsto_zeroCouplingMoment`).
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology EuclideanSpace Function
open scoped Real

namespace CoreLean.WilsonLoop

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E]

/-! ### The omitted momenta -/

/-- **The momenta `ℤp + 2π ℤ^ι` of the coset `ℤp`** modulo `2π`, omitted from the sum `Π^N(p)`. -/
noncomputable def momentumMultiples (p : EuclideanSpace ℝ ι) : AddSubgroup (EuclideanSpace ℝ ι) :=
  AddSubgroup.zmultiples p ⊔ cubicLattice ι π

/-- `p` is a multiple of itself. -/
theorem mem_momentumMultiples_self (p : EuclideanSpace ℝ ι) : p ∈ momentumMultiples p :=
  AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples p)

/-- The lattice `2π ℤ^ι` consists of multiples of `p` modulo `2π`. -/
theorem cubicLattice_le_momentumMultiples (p : EuclideanSpace ℝ ι) :
    cubicLattice ι π ≤ momentumMultiples p :=
  le_sup_right

/-- A momentum off `ℤp + 2π ℤ^ι` is off the points `-kp` modulo `2π`. -/
theorem momentumDist_add_zsmul_pos_of_notMem_momentumMultiples [Fintype ι]
    {p q : EuclideanSpace ℝ ι} (hq : q ∉ momentumMultiples p) (k : ℤ) :
    0 < momentumDist (q + k • p) :=
  momentumDist_pos_iff.2 fun h ↦ hq (by
    simpa using (momentumMultiples p).sub_mem (cubicLattice_le_momentumMultiples p h)
      (zsmul_mem (mem_momentumMultiples_self p) k))

/-- For a momentum `p` of the torus of side `N`, the multiples of `p` modulo `2π` are momenta of
the torus. -/
theorem momentumMultiples_le_torusMomenta {N : ℕ} [NeZero N] {p : EuclideanSpace ℝ ι}
    (hp : p ∈ torusMomenta ι N) : momentumMultiples p ≤ torusMomenta ι N :=
  sup_le (AddSubgroup.zmultiples_le.2 hp) (cubicLattice_le_cubicLattice_div_natCast N)

/-- For a momentum `p` of a torus, `ℤp + 2π ℤ^ι` is closed, as a subset of the discrete lattice
`(2π/N) ℤ^ι`. -/
theorem isClosed_momentumMultiples [Finite ι] {N : ℕ} [NeZero N] {p : EuclideanSpace ℝ ι}
    (hp : p ∈ torusMomenta ι N) :
    IsClosed (momentumMultiples p : Set (EuclideanSpace ℝ ι)) :=
  isClosed_of_subset_discrete_closed (momentumMultiples_le_torusMomenta hp)
    (isDiscrete_iff_discreteTopology.2 discreteTopology_cubicLattice) isClosed_cubicLattice

/-- For a momentum `p` of a torus, `ℤp + 2π ℤ^ι` is countable. -/
theorem countable_momentumMultiples [Finite ι] {N : ℕ} [NeZero N] {p : EuclideanSpace ℝ ι}
    (hp : p ∈ torusMomenta ι N) :
    (momentumMultiples p : Set (EuclideanSpace ℝ ι)).Countable :=
  (countable_coe_iff.1 countable_cubicLattice).mono (momentumMultiples_le_torusMomenta hp)

variable [Fintype ι]


/-! ### The limit -/

variable [NormedSpace ℝ E]

/-- **The sum `Π^N(p) = N^{-#ι} Σ_{p' ∉ ℤp} 𝓜(p', p)`** over the momenta `p'` of the torus of
side `N` off the coset `ℤp` modulo `2π` (Balaban supplement, before `lem:infinite-volume`). -/
noncomputable def finiteVolumeSum [DecidableEq ι]
    (M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E) (N : ℕ) [NeZero N]
    (p : EuclideanSpace ℝ ι) : E :=
  torusMean (momentumMultiples p) (M · p) N

/-- **The integral `∫_{[-π, π]^ι} 𝓜(p', p) dp' / (2π)^#ι`**, the limit of `Π^N(p)`
(`tendsto_finiteVolumeSum`; Balaban supplement, `lem:infinite-volume`). -/
noncomputable def infiniteVolumeIntegral (M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E)
    (p : EuclideanSpace ℝ ι) : E :=
  ((2 * π) ^ Fintype.card ι)⁻¹ • ∫ q in cube ι π, M q p

variable {K : Finset ℤ} {s : ℝ} {M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}

/-- **`S-lem:infinite-volume`, the limit, with any omitted momenta** (Balaban supplement, in the
form used in `prop:top-level` (e) and Step 2 of `prop:one-loop-window`): for an integrand `𝓜`
with singularities of degree at most `s < #ι` (`IsInfiniteVolumeIntegrand`), a momentum `p ≢ 0`
and a closed countable set `S ⊇ ℤp + 2π ℤ^ι`, the mean `N^{-#ι} Σ_{p' ∉ S} 𝓜(p', p)` over the
momenta of the torus of side `N` tends to `∫_{[-π, π]^ι} 𝓜(p', p) dp' / (2π)^#ι` as `N → ∞`
through the `N` with `p ∈ (2π/N) ℤ^ι` (`torusSides {p}`). -/
theorem IsInfiniteVolumeIntegrand.tendsto_torusMean [DecidableEq ι] [CompleteSpace E]
    (hM : IsInfiniteVolumeIntegrand K s M) (hs₀ : 0 ≤ s) (hs : s < Fintype.card ι)
    {p : EuclideanSpace ℝ ι} (hp : 0 < momentumDist p) {S : Set (EuclideanSpace ℝ ι)}
    (hS : IsClosed S) (hSc : S.Countable) (hpS : (momentumMultiples p : Set _) ⊆ S) :
    Tendsto (fun N : ℕ+ ↦ torusMean S (M · p) N)
      (torusSides {p}) (𝓝 (infiniteVolumeIntegral M p)) := by
  have := nonempty_of_momentumDist_pos hp
  have hSK (q) (hq : q ∉ S) (k : ℤ) : 0 < momentumDist (q + k • p) :=
    momentumDist_add_zsmul_pos_of_notMem_momentumMultiples (fun h ↦ hq (hpS h)) k
  obtain ⟨C, hC⟩ := hM.exists_norm_le {p} isCompact_singleton (by simpa)
  exact (WilsonLoop.tendsto_torusMean (a := (· • p)) hs₀ hs hS hSc
    (fun q hq k _ ↦ hSK q hq k) (fun q hq ↦ hM.continuousAt_left hp fun k _ ↦ hSK q hq k)
    (fun q hq hqS ↦ hC p rfl q hq fun k _ ↦ hSK q hqS k)).mono_left
      (torusSides_le_of_subset_closure <| image_subset_iff.2 fun k _ ↦
        zsmul_mem (AddSubgroup.subset_closure rfl) k)

/-- **`S-lem:infinite-volume` for the quantities which are means over the momenta**: if along a
filter `l` the sides `N(a)` tend to `torusSides {p}`, `p ≢ 0`, and a quantity `F(a)` is
eventually the mean `N(a)^{-#ι} Σ_{p' ∉ S} 𝓜(p', p)` of an integrand with singularities of degree
at most `s < #ι`, then `F(a)` tends to `∫_{[-π, π]^ι} 𝓜(p', p) dp' / (2π)^#ι`
(`IsInfiniteVolumeIntegrand.tendsto_torusMean`).  This is the form in which the coset sums of
`S-sec:symbols` converge, along `torusSides {p}` itself or along the chain of tori. -/
theorem IsInfiniteVolumeIntegrand.tendsto_of_eventually_eq_torusMean [DecidableEq ι]
    [CompleteSpace E] (hM : IsInfiniteVolumeIntegrand K s M) (hs₀ : 0 ≤ s)
    (hs : s < Fintype.card ι) {p : EuclideanSpace ℝ ι} (hp : 0 < momentumDist p)
    {S : Set (EuclideanSpace ℝ ι)} (hS : IsClosed S) (hSc : S.Countable)
    (hpS : (momentumMultiples p : Set _) ⊆ S) {α : Type*} {l : Filter α} {N : α → ℕ+}
    (hN : Tendsto N l (torusSides {p})) {F : α → E}
    (hF : ∀ᶠ a in l, F a = torusMean S (M · p) (N a)) :
    Tendsto F l (𝓝 (infiniteVolumeIntegral M p)) :=
  ((hM.tendsto_torusMean hs₀ hs hp hS hSc hpS).comp hN).congr' (hF.mono fun _ h ↦ h.symm)

/-- **`S-lem:infinite-volume`, the limit** (Balaban supplement): for an integrand `𝓜` with
singularities of degree at most `s < #ι` (`IsInfiniteVolumeIntegrand`) and a momentum `p ≢ 0`,
`Π^N(p) = N^{-#ι} Σ_{p' ∉ ℤp} 𝓜(p', p) → ∫_{[-π, π]^ι} 𝓜(p', p) dp' / (2π)^#ι` as `N → ∞`
through the `N` with `p ∈ (2π/N) ℤ^ι` (`torusSides {p}`).  (If there is no such `N`, the filter
is `⊥` and the statement is empty; otherwise it is not, `torusSides_singleton_neBot`.) -/
theorem tendsto_finiteVolumeSum [DecidableEq ι] [CompleteSpace E]
    (hM : IsInfiniteVolumeIntegrand K s M) (hs₀ : 0 ≤ s) (hs : s < Fintype.card ι)
    {p : EuclideanSpace ℝ ι} (hp : 0 < momentumDist p) :
    Tendsto (fun N : ℕ+ ↦ finiteVolumeSum M N p)
      (torusSides {p}) (𝓝 (infiniteVolumeIntegral M p)) := by
  rcases (torusSides {p}).eq_or_neBot with h | h
  · rw [h]
    exact tendsto_bot
  obtain ⟨N₀, hN₀⟩ := torusSides_neBot_iff.1 h
  rw [singleton_subset_iff] at hN₀
  exact hM.tendsto_torusMean hs₀ hs hp (isClosed_momentumMultiples hN₀)
    (countable_momentumMultiples hN₀) subset_rfl

/-! ### The continuity -/

section Continuity

/-- The weight `w_k(q, p) = d(q + kp)^{-s} / Σ_{j ∈ K} d(q + jp)^{-s}` of the singular point
`-kp`: the weights of `k ∈ K` are a partition of unity off the singular points
(`sum_weight_smul`), and `w_k 𝓜` has the singularity at `-kp` only (`norm_weight_smul_le`). -/
private noncomputable def weight (K : Finset ℤ) (s : ℝ) (k : ℤ)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : ℝ :=
  momentumDist (x.1 + k • x.2) ^ (-s) / ∑ j ∈ K, momentumDist (x.1 + j • x.2) ^ (-s)

private theorem weight_nonneg (k : ℤ) (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    0 ≤ weight K s k x :=
  div_nonneg (Real.rpow_nonneg (momentumDist_nonneg _) _)
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (momentumDist_nonneg _) _)

private theorem weight_le_one {k : ℤ} (hk : k ∈ K) (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    weight K s k x ≤ 1 :=
  div_le_one_of_le₀ (Finset.single_le_sum (f := fun j ↦ momentumDist (x.1 + j • x.2) ^ (-s))
    (fun _ _ ↦ Real.rpow_nonneg (momentumDist_nonneg _) _) hk)
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (momentumDist_nonneg _) _)

private theorem measurable_weight (K : Finset ℤ) (s : ℝ) (k : ℤ) :
    Measurable (weight (ι := ι) K s k) := by
  have hd : Measurable (momentumDist (ι := ι)) := continuous_momentumDist.measurable
  unfold weight
  fun_prop

/-- The weights are continuous off the singular points. -/
private theorem continuousAt_weight {k : ℤ} (hk : k ∈ K)
    {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hx : ∀ j ∈ K, 0 < momentumDist (x.1 + j • x.2)) : ContinuousAt (weight K s k) x := by
  have hterm (j : ℤ) (hj : j ∈ K) :
      ContinuousAt (fun x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        momentumDist (x.1 + j • x.2) ^ (-s)) x :=
    (continuous_momentumDist.comp (continuous_fst.add (continuous_snd.const_smul j))
      ).continuousAt.rpow_const (Or.inl (hx j hj).ne')
  exact (hterm k hk).div (tendsto_finsetSum K hterm)
    (Finset.sum_pos (fun j hj ↦ Real.rpow_pos_of_pos (hx j hj) _) ⟨k, hk⟩).ne'

/-- Off the singular points the weights split `𝓜(q, p)`; if `K = ∅`, `𝓜` vanishes on the
Brillouin zone. -/
private theorem sum_weight_smul (hM : IsInfiniteVolumeIntegrand K s M) {q p : EuclideanSpace ℝ ι}
    (hp : 0 < momentumDist p) (hq : q ∈ cube ι π) (hqK : ∀ k ∈ K, 0 < momentumDist (q + k • p)) :
    ∑ k ∈ K, weight K s k (q, p) • M q p = M q p := by
  obtain rfl | hK := K.eq_empty_or_nonempty
  · obtain ⟨C, hC⟩ := hM.exists_norm_le {p} isCompact_singleton (by simpa)
    simpa [eq_comm] using hC p rfl q hq hqK
  rw [← Finset.sum_smul]
  unfold weight
  rw [← Finset.sum_div, div_self (Finset.sum_pos (fun j hj ↦ Real.rpow_pos_of_pos (hqK j hj) _)
    hK).ne', one_smul]

/-- `w_k 𝓜` has the singularity at `-kp` only. -/
private theorem norm_weight_smul_le {k : ℤ} {q p : EuclideanSpace ℝ ι} {C : ℝ}
    (h : ‖M q p‖ ≤ C * ∑ j ∈ K, momentumDist (q + j • p) ^ (-s)) :
    ‖weight K s k (q, p) • M q p‖ ≤ max C 0 * momentumDist (q + k • p) ^ (-s) := by
  have hD := Finset.sum_nonneg fun j (_ : j ∈ K) ↦
    Real.rpow_nonneg (momentumDist_nonneg (q + j • p)) (-s)
  rw [norm_smul, Real.norm_of_nonneg (weight_nonneg k _)]
  calc weight K s k (q, p) * ‖M q p‖
      ≤ weight K s k (q, p) * (max C 0 * ∑ j ∈ K, momentumDist (q + j • p) ^ (-s)) :=
        mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hD))
          (weight_nonneg k _)
    _ = max C 0 * (weight K s k (q, p) * ∑ j ∈ K, momentumDist (q + j • p) ^ (-s)) := by ring
    _ ≤ max C 0 * momentumDist (q + k • p) ^ (-s) := by
        refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
        unfold weight
        rcases eq_or_ne (∑ j ∈ K, momentumDist (q + j • p) ^ (-s)) 0 with h₀ | h₀
        · simp only [h₀, mul_zero]
          exact Real.rpow_nonneg (momentumDist_nonneg _) _
        · exact (div_mul_cancel₀ _ h₀).le

private theorem integrableOn_weight_smul (hM : IsInfiniteVolumeIntegrand K s M)
    (hs : s < Fintype.card ι) {k : ℤ} (hk : k ∈ K) {p : EuclideanSpace ℝ ι}
    (hp : 0 < momentumDist p) :
    IntegrableOn (fun q ↦ weight K s k (q, p) • M q p) (cube ι π) := by
  refine Integrable.mono' (hM.integrableOn_cube hs hp).norm
    (((measurable_weight K s k).comp (measurable_id.prodMk measurable_const)
      ).aestronglyMeasurable.smul (hM.aestronglyMeasurable hp).restrict) (.of_forall fun q ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (weight_nonneg k _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (weight_le_one hk _)

/-- **The split of the integral by the weights**, the term `k` translated by `-kp`. -/
private theorem integral_cube_eq_sum (hM : IsInfiniteVolumeIntegrand K s M) [CompleteSpace E]
    (hs : s < Fintype.card ι) {p : EuclideanSpace ℝ ι} (hp : 0 < momentumDist p) :
    ∫ q in cube ι π, M q p = ∑ k ∈ K,
      ∫ y, (cube ι π).indicator (fun q ↦ weight K s k (q, p) • M q p) (y - k • p) := by
  have := nonempty_of_momentumDist_pos hp
  have h (k : ℤ) : ∫ y, (cube ι π).indicator (fun q ↦ weight K s k (q, p) • M q p) (y - k • p) =
      ∫ q in cube ι π, weight K s k (q, p) • M q p := by
    rw [integral_sub_right_eq_self ((cube ι π).indicator _) (k • p),
      integral_indicator measurableSet_cube]
  rw [Finset.sum_congr rfl fun k _ ↦ h k,
    ← integral_finsetSum K fun k hk ↦ integrableOn_weight_smul hM hs hk hp]
  refine setIntegral_congr_ae measurableSet_cube ?_
  filter_upwards [ae_momentumDist_add_zsmul_pos K p] with q hqK hq
  exact (sum_weight_smul hM hp hq hqK).symm

/-- **The continuity of the term `k`**: after the translation by `-kp` it is dominated by a fixed
multiple of `d(y)^{-s}` on a ball, uniformly for `p'` near `p`, and it is continuous in `p'` at
almost every `y`. -/
private theorem continuousAt_integral_weight_smul [CompleteSpace E]
    (hM : IsInfiniteVolumeIntegrand K s M) (hs : s < Fintype.card ι) {k : ℤ} (hk : k ∈ K)
    {p : EuclideanSpace ℝ ι} (hp : 0 < momentumDist p) :
    ContinuousAt (fun p' ↦ ∫ y, (cube ι π).indicator
      (fun q ↦ weight K s k (q, p') • M q p') (y - k • p')) p := by
  have := nonempty_of_momentumDist_pos hp
  set r := momentumDist p / 2 with hr
  have hr₀ : 0 < r := half_pos hp
  have hball (p' : EuclideanSpace ℝ ι) (hp' : p' ∈ closedBall p r) : 0 < momentumDist p' := by
    have := momentumDist_sub_norm_le p (p' - p)
    rw [add_sub_cancel] at this
    rw [mem_closedBall, dist_eq_norm] at hp'
    linarith
  obtain ⟨C, hC⟩ := hM.exists_norm_le (closedBall p r) (isCompact_closedBall p r) hball
  set R := π * √(Fintype.card ι : ℝ) + |(k : ℝ)| * (‖p‖ + r)
  refine continuousAt_of_dominated
    (bound := (closedBall 0 R).indicator fun y ↦ max C 0 * momentumDist y ^ (-s)) ?_ ?_ ?_ ?_
  · filter_upwards [ball_mem_nhds p hr₀] with p' hp'
    exact ((((measurable_weight K s k).comp (measurable_id.prodMk measurable_const)
      ).aestronglyMeasurable.smul
      (hM.aestronglyMeasurable (hball p' (ball_subset_closedBall hp')))).indicator
        measurableSet_cube).comp_measurePreserving (measurePreserving_sub_right volume (k • p'))
  · filter_upwards [ball_mem_nhds p hr₀] with p' hp'
    replace hp' := ball_subset_closedBall hp'
    filter_upwards [ae_momentumDist_add_zsmul_pos (K.image (· - k)) p'] with y hy
    by_cases hyc : y - k • p' ∈ cube ι π
    · have hyK (j : ℤ) (hj : j ∈ K) : 0 < momentumDist (y - k • p' + j • p') := by
        rw [show y - k • p' + j • p' = y + (j - k) • p' by rw [sub_smul]; abel]
        exact hy _ (Finset.mem_image_of_mem _ hj)
      have hyR : y ∈ closedBall 0 R := by
        rw [mem_closedBall_zero_iff]
        have h₁ := mem_closedBall_zero_iff.1 (cube_subset_closedBall hyc)
        have h₂ : ‖p'‖ ≤ ‖p‖ + r := by
          have := norm_le_norm_add_norm_sub' p' p
          rw [mem_closedBall, dist_eq_norm] at hp'
          linarith
        calc ‖y‖ = ‖(y - k • p') + k • p'‖ := by rw [sub_add_cancel]
          _ ≤ ‖y - k • p'‖ + |(k : ℝ)| * ‖p'‖ := by
              rw [← Real.norm_eq_abs, ← norm_zsmul ℝ k p']
              exact norm_add_le _ _
          _ ≤ R := add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))
      rw [indicator_of_mem hyc, indicator_of_mem hyR]
      have h := norm_weight_smul_le (k := k) (hC p' hp' _ hyc hyK)
      rwa [sub_add_cancel] at h
    · rw [indicator_of_notMem hyc, norm_zero]
      exact indicator_nonneg (fun y _ ↦ mul_nonneg (le_max_right _ _)
        (Real.rpow_nonneg (momentumDist_nonneg _) _)) y
  · exact IntegrableOn.integrable_indicator (((locallyIntegrable_rpow_neg_momentumDist
      hs).integrableOn_isCompact (isCompact_closedBall 0 R)).const_mul _) measurableSet_closedBall
  filter_upwards [ae_momentumDist_add_zsmul_pos (K.image (· - k)) p,
    (measurePreserving_sub_right volume (k • p)).quasiMeasurePreserving.ae
      (compl_mem_ae_iff.2 (volume_frontier_cube (ι := ι) (a := π)))] with y hy hyf
  have hc : Continuous fun p' : EuclideanSpace ℝ ι ↦ y - k • p' :=
    continuous_const.sub (continuous_id.const_smul k)
  rw [← mem_compl_iff, compl_frontier_eq_union_interior] at hyf
  rcases hyf with hyi | hye
  · refine ContinuousAt.congr ?_ (eventuallyEq_of_mem
      (hc.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hyi)) fun p' hp' ↦
        (indicator_of_mem (interior_subset hp') (fun q ↦ weight K s k (q, p') • M q p')).symm)
    have hyK (j : ℤ) (hj : j ∈ K) : 0 < momentumDist (y - k • p + j • p) := by
      rw [show y - k • p + j • p = y + (j - k) • p by rw [sub_smul]; abel]
      exact hy _ (Finset.mem_image_of_mem _ hj)
    exact ((continuousAt_weight hk (x := (y - k • p, p)) hyK).smul (hM.continuousAt hp hyK)).comp
      (f := fun p' ↦ (y - k • p', p')) (hc.prodMk continuous_id).continuousAt
  · exact continuousAt_const.congr (eventuallyEq_of_mem
      (hc.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hye)) fun p' hp' ↦
        (indicator_of_notMem (interior_subset hp') _).symm)

/-- **`S-lem:infinite-volume`, the continuity** (Balaban supplement): for an integrand `𝓜` with
singularities of degree at most `s < #ι` (`IsInfiniteVolumeIntegrand`), the limit
`∫_{[-π, π]^ι} 𝓜(p', p) dp' / (2π)^#ι` of `Π^N(p)` is continuous in `p ≢ 0`. -/
theorem continuousOn_infiniteVolumeIntegral [CompleteSpace E]
    (hM : IsInfiniteVolumeIntegrand K s M) (hs : s < Fintype.card ι) :
    ContinuousOn (infiniteVolumeIntegral M) {p | 0 < momentumDist p} := by
  intro p (hp : 0 < momentumDist p)
  refine ContinuousAt.continuousWithinAt (ContinuousAt.const_smul ?_ _)
  refine ContinuousAt.congr (f := fun p' ↦ ∑ k ∈ K, ∫ y, (cube ι π).indicator
    (fun q ↦ weight K s k (q, p') • M q p') (y - k • p')) ?_ ?_
  · exact tendsto_finsetSum K fun k hk ↦ continuousAt_integral_weight_smul hM hs hk hp
  filter_upwards [continuous_momentumDist.continuousAt.eventually (lt_mem_nhds hp)] with p' hp'
  exact (integral_cube_eq_sum hM hs hp').symm

end Continuity

/-! ### The momenta of all the tori are dense -/

/-- **`S-lem:infinite-volume`, the consequence**: an identity between continuous functions of
`p ≢ 0` (such as the limits `infiniteVolumeIntegral`, `continuousOn_infiniteVolumeIntegral`)
which holds at the momenta `p ≢ 0` of all the tori, `p ∈ ⋃_N (2π/N) ℤ^ι`, holds for every
`p ≢ 0`, these momenta being dense (`EuclideanSpace.dense_iUnion_cubicLattice_div`). -/
theorem eqOn_of_eqOn_iUnion_torusMomenta {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {f g : EuclideanSpace ℝ ι → Y} (hf : ContinuousOn f {p | 0 < momentumDist p})
    (hg : ContinuousOn g {p | 0 < momentumDist p})
    (h : EqOn f g ({p | 0 < momentumDist p} ∩ ⋃ N : ℕ+, (torusMomenta ι N : Set _))) :
    EqOn f g {p | 0 < momentumDist p} :=
  h.of_subset_closure hf hg inter_subset_left
    ((dense_iUnion_cubicLattice_div Real.pi_pos).open_subset_closure_inter
      (isOpen_lt continuous_const continuous_momentumDist))

end CoreLean.WilsonLoop
