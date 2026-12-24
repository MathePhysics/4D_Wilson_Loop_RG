module

public import CoreLean.WilsonLoop.Core.MomentumDist
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# The integrands of the infinite-volume limit

The one-loop integrands `𝓜(p', p)` to which `S-lem:infinite-volume` of the Balaban supplement
applies are jointly continuous off the singular points `p' ≡ -kp` (`k` in a finite set `K` of
integers; `K = {0, 1}` in the source) and have singularities of degree at most `s` there,
uniformly for `p` in compact sets of momenta `p ≢ 0`.  This file defines this class of
integrands and its API; the limit itself is in `Core/InfiniteVolume.lean`.

## Main definitions

* `CoreLean.WilsonLoop.IsInfiniteVolumeIntegrand K s M`: joint continuity off the singular
  points, and the bound `‖𝓜(p', p)‖ ≤ C_L Σ_{k ∈ K} d(p' + kp)^{-s}` on the Brillouin zone,
  uniformly for `p` in compact sets `L` of momenta `p ≢ 0`.
* `CoreLean.WilsonLoop.IsInfiniteVolumeIntegrand.HasLocalBound K s M`: the source's form of the
  bound, `‖𝓜(p', p)‖ ≤ C_L d(p' + kp)^{-s}` near each singular point, uniformly for `p` in compact
  sets (`HasLocalBoundOn K s M L` on one set `L`).
* `CoreLean.WilsonLoop.IsInfiniteVolumeIntegrand.SingularPointsSeparated K L`: the singular points
  are distinct modulo `2π` for `p ∈ L`.

## Main statements

* `CoreLean.WilsonLoop.isInfiniteVolumeIntegrand_pair_iff`: for `K = {0, 1}`, the global bound
  as `‖𝓜(p', p)‖ ≤ C_L (d(p')^{-s} + d(p' + p)^{-s})`;
  `CoreLean.WilsonLoop.isInfiniteVolumeIntegrand_pair_iff_local`: for `s ≥ 0` these are the
  hypotheses of `S-lem:infinite-volume` as the source states them.
* `CoreLean.WilsonLoop.IsInfiniteVolumeIntegrand.of_local`,
  `CoreLean.WilsonLoop.IsInfiniteVolumeIntegrand.hasLocalBoundOn`,
  `CoreLean.WilsonLoop.isInfiniteVolumeIntegrand_iff_local`: the local bound gives the global one,
  and conversely for `s ≥ 0` when the singular points are separated.
* `CoreLean.WilsonLoop.IsInfiniteVolumeIntegrand.of_pair_rpow`: a bound
  `‖𝓜(p', p)‖ ≤ C_L d(p')^{-a} d(p' + p)^{-b}` gives singularities of degree `max(a, b)`.
* The class is closed under sums, differences, scalar multiples and enlarging `K` or `s`
  (`IsInfiniteVolumeIntegrand.add`, `.sub`, `.const_smul`, `.sum`, `.mono`, `.mono_degree`).
* `IsInfiniteVolumeIntegrand.continuousAt`, `.aestronglyMeasurable`, `.integrableOn_cube`: the
  regularity used in the proof of the lemma.

## References

* Balaban supplement, `lem:infinite-volume`, and "Bloch norms" (a singular factor of degree `s`
  has fibre norm at most `C d(q)^{-s}`).
-/

open Set Metric MeasureTheory Filter Topology EuclideanSpace Function
open scoped Real

namespace CoreLean.WilsonLoop

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E]

/-- **The hypotheses of `S-lem:infinite-volume`** on a one-loop integrand `𝓜(p', p)` (Balaban
supplement), with singularities of degree at most `s` (`2` in the source) at the points
`p' ≡ -kp`, `k ∈ K` (`K = {0, 1}` in the source, `isInfiniteVolumeIntegrand_pair_iff`).  For
`s ≥ 0` and separated singular points the global bound `exists_norm_le` is equivalent, given the
joint continuity, to bounds near the singular points only (`isInfiniteVolumeIntegrand_iff_local`).
-/
structure IsInfiniteVolumeIntegrand (K : Finset ℤ) (s : ℝ)
    (M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E) : Prop where
  /-- `𝓜` is jointly continuous where `p ≢ 0` and `p' ≢ -kp` for `k ∈ K`, modulo `2π`. -/
  continuousOn : ContinuousOn (uncurry M)
    {x | 0 < momentumDist x.2 ∧ ∀ k ∈ K, 0 < momentumDist (x.1 + k • x.2)}
  /-- The singularities have degree at most `s`, uniformly for `p` in compact sets `L` of momenta
  `p ≢ 0`: `‖𝓜(p', p)‖ ≤ C Σ_{k ∈ K} d(p' + kp)^{-s}` for `p ∈ L` and `p'` in the Brillouin zone
  off the singular points, with `d` the distance to `2π ℤ^ι` (`momentumDist`). -/
  exists_norm_le : ∀ L : Set (EuclideanSpace ℝ ι), IsCompact L →
    (∀ p ∈ L, 0 < momentumDist p) → ∃ C, ∀ p ∈ L, ∀ q ∈ cube ι π,
      (∀ k ∈ K, 0 < momentumDist (q + k • p)) →
        ‖M q p‖ ≤ C * ∑ k ∈ K, momentumDist (q + k • p) ^ (-s)

variable {K K' : Finset ℤ} {s s' : ℝ} {M N : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}

/-! ### The source's form -/

/-- For `K = {0, 1}` the regular set is `{(p', p) | p ≢ 0, p' ≢ 0, p' ≢ -p}`. -/
private theorem setOf_pair_eq : {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι |
    0 < momentumDist x.2 ∧ ∀ k ∈ ({0, 1} : Finset ℤ), 0 < momentumDist (x.1 + k • x.2)} =
    {x | 0 < momentumDist x.1 ∧ 0 < momentumDist (x.1 + x.2) ∧ 0 < momentumDist x.2} := by
  ext x
  change (_ ∧ _) ↔ (_ ∧ _ ∧ _)
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, zero_smul,
    add_zero, one_smul]
  tauto

/-- **The hypotheses of `S-lem:infinite-volume` with the singular points `p' ∈ {0, -p}`**, in
their global form: joint continuity where `p ≢ 0` and `p' ∉ {0, -p}` modulo `2π`, and
`‖𝓜(p', p)‖ ≤ C (d(p')^{-s} + d(p' + p)^{-s})` uniformly for `p` in compact sets of momenta
`p ≢ 0`.  The source states the bound near the singular points only; for `s ≥ 0` the two forms
agree (`isInfiniteVolumeIntegrand_pair_iff_local`). -/
theorem isInfiniteVolumeIntegrand_pair_iff :
    IsInfiniteVolumeIntegrand {0, 1} s M ↔
      ContinuousOn (uncurry M)
        {x | 0 < momentumDist x.1 ∧ 0 < momentumDist (x.1 + x.2) ∧ 0 < momentumDist x.2} ∧
      ∀ L : Set (EuclideanSpace ℝ ι), IsCompact L → (∀ p ∈ L, 0 < momentumDist p) →
        ∃ C, ∀ p ∈ L, ∀ q ∈ cube ι π, 0 < momentumDist q → 0 < momentumDist (q + p) →
          ‖M q p‖ ≤ C * (momentumDist q ^ (-s) + momentumDist (q + p) ^ (-s)) := by
  have hall (q p : EuclideanSpace ℝ ι) : (∀ k ∈ ({0, 1} : Finset ℤ),
      0 < momentumDist (q + k • p)) ↔ 0 < momentumDist q ∧ 0 < momentumDist (q + p) := by
    simp
  have hsum (q p : EuclideanSpace ℝ ι) : ∑ k ∈ ({0, 1} : Finset ℤ), momentumDist (q + k • p) ^ (-s)
      = momentumDist q ^ (-s) + momentumDist (q + p) ^ (-s) := by
    simp [Finset.sum_pair (zero_ne_one (α := ℤ))]
  constructor
  · rintro ⟨hc, hb⟩
    refine ⟨hc.mono setOf_pair_eq.superset,
      fun L hL hL₀ ↦ (hb L hL hL₀).imp fun C hC p hp q hq h₀ h₁ ↦ ?_⟩
    rw [← hsum]
    exact hC p hp q hq ((hall q p).2 ⟨h₀, h₁⟩)
  · rintro ⟨hc, hb⟩
    refine ⟨hc.mono setOf_pair_eq.subset,
      fun L hL hL₀ ↦ (hb L hL hL₀).imp fun C hC p hp q hq hqK ↦ ?_⟩
    rw [hsum]
    exact hC p hp q hq ((hall q p).1 hqK).1 ((hall q p).1 hqK).2

/-- **The global hypotheses with the singular points `{0, -p}` give an integrand of
`S-lem:infinite-volume`** (`isInfiniteVolumeIntegrand_pair_iff`). -/
theorem IsInfiniteVolumeIntegrand.of_pair
    (hc : ContinuousOn (uncurry M)
      {x | 0 < momentumDist x.1 ∧ 0 < momentumDist (x.1 + x.2) ∧ 0 < momentumDist x.2})
    (hb : ∀ L : Set (EuclideanSpace ℝ ι), IsCompact L → (∀ p ∈ L, 0 < momentumDist p) →
      ∃ C, ∀ p ∈ L, ∀ q ∈ cube ι π, 0 < momentumDist q → 0 < momentumDist (q + p) →
        ‖M q p‖ ≤ C * (momentumDist q ^ (-s) + momentumDist (q + p) ^ (-s))) :
    IsInfiniteVolumeIntegrand {0, 1} s M :=
  isInfiniteVolumeIntegrand_pair_iff.2 ⟨hc, hb⟩

/-- **Products of singular factors of the degrees `a` at `p' ≡ 0` and `b` at `p' ≡ -p` are
integrands of `S-lem:infinite-volume` of every degree `s ≥ a, b`**: if `𝓜` is jointly continuous
off the singular points and `‖𝓜(p', p)‖ ≤ C_L d(p')^{-a} d(p' + p)^{-b}` uniformly for `p` in
compact sets `L` of momenta `p ≢ 0`, then `𝓜` has singularities of degree `max(a, b)`, not
`a + b`: near one singular point the other factor is bounded, since the two are `d(p) ≥ δ_L > 0`
apart.  This is the form of the symbols of `prop:current-terms` (`a + b ≤ 2`) and of
`prop:bare-polarisation` (terms `d^{-a} d'^{-b}` with `a, b ≤ 3`, `a + b = 4`, Steps 2 and 3 of
`prop:one-loop-window`) to which the Balaban supplement applies the lemma. -/
theorem IsInfiniteVolumeIntegrand.of_pair_rpow {a b : ℝ} (has : a ≤ s) (hbs : b ≤ s)
    (hc : ContinuousOn (uncurry M)
      {x | 0 < momentumDist x.1 ∧ 0 < momentumDist (x.1 + x.2) ∧ 0 < momentumDist x.2})
    (hb : ∀ L : Set (EuclideanSpace ℝ ι), IsCompact L → (∀ p ∈ L, 0 < momentumDist p) →
      ∃ C, ∀ p ∈ L, ∀ q ∈ cube ι π, 0 < momentumDist q → 0 < momentumDist (q + p) →
        ‖M q p‖ ≤ C * (momentumDist q ^ (-a) * momentumDist (q + p) ^ (-b))) :
    IsInfiniteVolumeIntegrand {0, 1} s M := by
  refine .of_pair hc fun L hL hL₀ ↦ ?_
  obtain ⟨C, hC⟩ := hb L hL hL₀
  obtain ⟨δ, hδ, hδL⟩ := hL.exists_forall_le' continuous_momentumDist.continuousOn hL₀
  set D := π * √(Fintype.card ι : ℝ)
  set c := max C 0
  set A₁ := max ((δ / 2) ^ (-a)) (D ^ (-a))
  set A₂ := max ((δ / 2) ^ (-b)) (D ^ (-b))
  refine ⟨c * (A₁ * D ^ (s - b) + D ^ (s - a) * A₂), fun p hp q hq hq₀ hqp ↦ ?_⟩
  have hsep : δ ≤ momentumDist q + momentumDist (q + p) := by
    have h := momentumDist_add_le (-q) (q + p)
    rw [neg_add_cancel_left, momentumDist_neg] at h
    linarith [hδL p hp]
  have hw := Real.rpow_nonneg (momentumDist_nonneg q) (-s)
  have hz := Real.rpow_nonneg (momentumDist_nonneg (q + p)) (-s)
  have hM : ‖M q p‖ ≤ c * (momentumDist q ^ (-a) * momentumDist (q + p) ^ (-b)) :=
    (hC p hp q hq hq₀ hqp).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (mul_nonneg (Real.rpow_nonneg hq₀.le _) (Real.rpow_nonneg hqp.le _)))
  rcases le_or_gt (δ / 2) (momentumDist q) with hfar | hnear
  · -- far from `p' ≡ 0`: the factor `d(p')^{-a}` is bounded
    have h₁ := Real.rpow_le_max_of_mem_Icc (half_pos hδ) ⟨hfar, momentumDist_le q⟩ (-a)
    have h₂ := rpow_neg_momentumDist_le_mul_rpow_neg hqp hbs
    calc ‖M q p‖ ≤ c * (A₁ * (D ^ (s - b) * momentumDist (q + p) ^ (-s))) := hM.trans <| by gcongr
      _ ≤ c * (A₁ * D ^ (s - b) + D ^ (s - a) * A₂) *
          (momentumDist q ^ (-s) + momentumDist (q + p) ^ (-s)) := by
          rw [← mul_assoc A₁, mul_assoc c]
          gcongr
          · exact le_add_of_nonneg_right (by positivity)
          · exact le_add_of_nonneg_left hw
  · -- near `p' ≡ 0`: the factor `d(p' + p)^{-b}` is bounded
    have h₁ := Real.rpow_le_max_of_mem_Icc (half_pos hδ)
      ⟨by linarith, momentumDist_le (q + p)⟩ (-b)
    have h₂ := rpow_neg_momentumDist_le_mul_rpow_neg hq₀ has
    calc ‖M q p‖ ≤ c * (D ^ (s - a) * momentumDist q ^ (-s) * A₂) := hM.trans <| by gcongr
      _ ≤ c * (A₁ * D ^ (s - b) + D ^ (s - a) * A₂) *
          (momentumDist q ^ (-s) + momentumDist (q + p) ^ (-s)) := by
          rw [mul_right_comm _ _ A₂, mul_assoc c]
          gcongr
          · exact le_add_of_nonneg_left (by positivity)
          · exact le_add_of_nonneg_right hz

/-! ### The local form of the bound -/

namespace IsInfiniteVolumeIntegrand

/-- **The local form of the bound of `S-lem:infinite-volume` on a set `L` of momenta**: there are
`r > 0` and `C` with `‖𝓜(p', p)‖ ≤ C d(p' + kp)^{-s}` for `p ∈ L`, `p'` in the Brillouin zone off
the singular points, `k ∈ K` and `d(p' + kp) < r`. -/
def HasLocalBoundOn (K : Finset ℤ) (s : ℝ) (M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E)
    (L : Set (EuclideanSpace ℝ ι)) : Prop :=
  ∃ r > 0, ∃ C, ∀ p ∈ L, ∀ q ∈ cube ι π, (∀ j ∈ K, 0 < momentumDist (q + j • p)) →
    ∀ k ∈ K, momentumDist (q + k • p) < r → ‖M q p‖ ≤ C * momentumDist (q + k • p) ^ (-s)

/-- **Singularities of degree at most `s` at the points `p' ≡ -kp`, `k ∈ K`, uniformly for `p` in
compact subsets** (Balaban supplement, `lem:infinite-volume`, with "degree `s`" meaning a fibre
norm at most `C d^{-s}`, as in "Bloch norms"): the local bound `HasLocalBoundOn K s M L` holds on
every compact set `L` of momenta `p ≢ 0`. -/
def HasLocalBound (K : Finset ℤ) (s : ℝ) (M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E) :
    Prop :=
  ∀ L : Set (EuclideanSpace ℝ ι), IsCompact L → (∀ p ∈ L, 0 < momentumDist p) →
    HasLocalBoundOn K s M L

/-- **The singular points `p' ≡ -kp`, `k ∈ K`, are distinct modulo `2π` for every `p ∈ L`**:
`d((j - k)p) > 0` for `j ≠ k` in `K`.  For `K = {0, 1}` this is `p ≢ 0`
(`singularPointsSeparated_pair`); for `K = {-1, 0, 1}` (`prop:top-level` (e)) it is `2p ≢ 0`. -/
def SingularPointsSeparated (K : Finset ℤ) (L : Set (EuclideanSpace ℝ ι)) : Prop :=
  ∀ p ∈ L, ∀ j ∈ K, ∀ k ∈ K, j ≠ k → 0 < momentumDist ((j - k) • p)

theorem SingularPointsSeparated.mono {L L' : Set (EuclideanSpace ℝ ι)}
    (h : SingularPointsSeparated K L) (hL : L' ⊆ L) : SingularPointsSeparated K L' :=
  fun p hp ↦ h p (hL hp)

/-- The singular points `0` and `-p` are separated for every `p ≢ 0`. -/
theorem singularPointsSeparated_pair :
    SingularPointsSeparated {0, 1} {p : EuclideanSpace ℝ ι | 0 < momentumDist p} := by
  intro p hp j hj k hk hjk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj hk
  rcases hj with rfl | rfl <;> rcases hk with rfl | rfl
  · exact absurd rfl hjk
  · simpa [momentumDist_neg] using hp
  · simpa using hp
  · exact absurd rfl hjk

/-- **From bounds near the singular points to the global bound** (`S-lem:infinite-volume`,
"singularities of degree at most `s`, uniformly for `p` in compact subsets"): if `𝓜` is jointly
continuous off the singular points and satisfies the local bound `HasLocalBound K s M`, then it
satisfies the global bound: away from the singular points, at distance at least `r`, it is
bounded, by compactness, and `Σ_k d(p' + kp)^{-s}` is bounded below, as `r ≤ d ≤ π √#ι` there.
The set `K` must not be empty: for `K = ∅` the global bound says `𝓜 = 0` on the Brillouin zone,
and the local bound says nothing. -/
theorem of_local (hK : K.Nonempty)
    (hc : ContinuousOn (uncurry M)
      {x | 0 < momentumDist x.2 ∧ ∀ k ∈ K, 0 < momentumDist (x.1 + k • x.2)})
    (hloc : HasLocalBound K s M) :
    IsInfiniteVolumeIntegrand K s M where
  continuousOn := hc
  exists_norm_le L hL hL₀ := by
    obtain ⟨r, hr, C, hC⟩ := hloc L hL hL₀
    have hT : IsCompact ((cube ι π ×ˢ L) ∩
        {x | ∀ k ∈ K, r ≤ momentumDist (x.1 + k • x.2)}) := by
      refine (isCompact_cube.prod hL).inter_right ?_
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦ isClosed_le continuous_const
        (continuous_momentumDist.comp (continuous_fst.add (continuous_snd.const_smul k)))
    obtain ⟨B, hB⟩ := hT.exists_bound_of_continuousOn (hc.mono fun x hx ↦
      ⟨hL₀ _ hx.1.2, fun k hk ↦ hr.trans_le (hx.2 k hk)⟩)
    obtain ⟨k₀, hk₀⟩ := hK
    set D := π * √(Fintype.card ι : ℝ)
    set A := max (r ^ s) (D ^ s)
    have hA : 0 ≤ A := (Real.rpow_nonneg hr.le _).trans (le_max_left _ _)
    refine ⟨max C 0 + max B 0 * A, fun p hp q hq hqK ↦ ?_⟩
    have hterm (k : ℤ) (hk : k ∈ K) : momentumDist (q + k • p) ^ (-s) ≤
        ∑ j ∈ K, momentumDist (q + j • p) ^ (-s) :=
      Finset.single_le_sum (f := fun j ↦ momentumDist (q + j • p) ^ (-s))
        (fun _ _ ↦ Real.rpow_nonneg (momentumDist_nonneg _) _) hk
    have hsum : 0 ≤ ∑ j ∈ K, momentumDist (q + j • p) ^ (-s) :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (momentumDist_nonneg _) _
    by_cases hnear : ∃ k ∈ K, momentumDist (q + k • p) < r
    · obtain ⟨k, hk, hkr⟩ := hnear
      calc ‖M q p‖ ≤ C * momentumDist (q + k • p) ^ (-s) := hC p hp q hq hqK k hk hkr
        _ ≤ max C 0 * ∑ j ∈ K, momentumDist (q + j • p) ^ (-s) :=
            mul_le_mul (le_max_left _ _) (hterm k hk)
              (Real.rpow_nonneg (momentumDist_nonneg _) _) (le_max_right _ _)
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right (mul_nonneg (le_max_right _ _) hA)) hsum
    have hfar (k : ℤ) (hk : k ∈ K) : r ≤ momentumDist (q + k • p) :=
      not_lt.1 fun h ↦ hnear ⟨k, hk, h⟩
    have hone : 1 ≤ A * momentumDist (q + k₀ • p) ^ (-s) := by
      rw [Real.rpow_neg (momentumDist_nonneg _), ← div_eq_mul_inv,
        one_le_div (Real.rpow_pos_of_pos (hqK k₀ hk₀) _)]
      exact Real.rpow_le_max_of_mem_Icc hr ⟨hfar k₀ hk₀, momentumDist_le _⟩ s
    calc ‖M q p‖ ≤ max B 0 := (hB (q, p) ⟨⟨hq, hp⟩, hfar⟩).trans (le_max_left _ _)
      _ ≤ max B 0 * (A * momentumDist (q + k₀ • p) ^ (-s)) :=
          le_mul_of_one_le_right (le_max_right _ _) hone
      _ ≤ max B 0 * A * ∑ j ∈ K, momentumDist (q + j • p) ^ (-s) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hterm k₀ hk₀) hA)
            (le_max_right _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (le_max_right _ _)) hsum

/-- **From the global bound to bounds near the singular points**, for `s ≥ 0` and singular points
separated on the compact set `L`: near `-kp` the other singular points are at distance at least
`r`, so that the terms `j ≠ k` of the global bound are at most the term `k`.  Both conditions are
needed: for `s < 0` the function `1` satisfies the global bound and not the local one, and so
does `d(p')^{-s/2} d(p' + 2p)^{-s/2}` with `K = {0, 2}` near a `p` with `2p ≡ 0`. -/
theorem hasLocalBoundOn (hM : IsInfiniteVolumeIntegrand K s M) (hs : 0 ≤ s)
    {L : Set (EuclideanSpace ℝ ι)} (hL : IsCompact L) (hL₀ : ∀ p ∈ L, 0 < momentumDist p)
    (hsep : SingularPointsSeparated K L) : HasLocalBoundOn K s M L := by
  obtain ⟨C, hC⟩ := hM.exists_norm_le L hL hL₀
  have hr : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ j ∈ K, ∀ k ∈ K, j ≠ k → ∀ p ∈ L,
      2 * r ≤ momentumDist ((j - k) • p) := by
    refine (eventually_all_finset K).2 fun j hj ↦ (eventually_all_finset K).2 fun k hk ↦ ?_
    by_cases hjk : j = k
    · exact .of_forall fun _ h ↦ absurd hjk h
    obtain ⟨δ, hδ, hδL⟩ := hL.exists_forall_le'
      (continuous_momentumDist.comp (continuous_const_smul (j - k))).continuousOn
      fun p hp ↦ hsep p hp j hj k hk hjk
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (half_pos hδ))] with r hr _ p hp
    have := hδL p hp
    simp only [comp_apply] at this
    linarith
  obtain ⟨r, hrL, hr₀⟩ := (hr.and self_mem_nhdsWithin).exists
  refine ⟨r, hr₀, max C 0 * K.card, fun p hp q hq hqK k hk hkr ↦ ?_⟩
  have hle (j : ℤ) (hj : j ∈ K) :
      momentumDist (q + j • p) ^ (-s) ≤ momentumDist (q + k • p) ^ (-s) := by
    refine Real.rpow_le_rpow_of_nonpos (hqK k hk) ?_ (neg_nonpos.2 hs)
    by_cases hjk : j = k
    · rw [hjk]
    have h := momentumDist_add_le (q + j • p) (-(q + k • p))
    rw [momentumDist_neg, show q + j • p + -(q + k • p) = (j - k) • p by rw [sub_smul]; abel] at h
    linarith [hrL j hj k hk hjk p hp]
  calc ‖M q p‖ ≤ C * ∑ j ∈ K, momentumDist (q + j • p) ^ (-s) := hC p hp q hq hqK
    _ ≤ max C 0 * ∑ j ∈ K, momentumDist (q + k • p) ^ (-s) :=
        mul_le_mul (le_max_left _ _) (Finset.sum_le_sum hle)
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (momentumDist_nonneg _) _)
          (le_max_right _ _)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- **An integrand of `S-lem:infinite-volume` has the local bound** for `s ≥ 0` and singular
points separated at every `p ≢ 0`. -/
theorem hasLocalBound (hM : IsInfiniteVolumeIntegrand K s M) (hs : 0 ≤ s)
    (hsep : SingularPointsSeparated K {p : EuclideanSpace ℝ ι | 0 < momentumDist p}) :
    HasLocalBound K s M :=
  fun _ hL hL₀ ↦ hM.hasLocalBoundOn hs hL hL₀ (hsep.mono hL₀)

end IsInfiniteVolumeIntegrand

open IsInfiniteVolumeIntegrand in
/-- **The global and the local form of the hypotheses of `S-lem:infinite-volume` agree** for
`s ≥ 0` and singular points which are separated at every `p ≢ 0`: `IsInfiniteVolumeIntegrand`
holds iff `𝓜` is jointly continuous off the singular points and has singularities of degree at
most `s` at each of them, uniformly for `p` in compact sets of momenta `p ≢ 0`. -/
theorem isInfiniteVolumeIntegrand_iff_local (hK : K.Nonempty) (hs : 0 ≤ s)
    (hsep : SingularPointsSeparated K {p : EuclideanSpace ℝ ι | 0 < momentumDist p}) :
    IsInfiniteVolumeIntegrand K s M ↔
      ContinuousOn (uncurry M)
        {x | 0 < momentumDist x.2 ∧ ∀ k ∈ K, 0 < momentumDist (x.1 + k • x.2)} ∧
      HasLocalBound K s M :=
  ⟨fun hM ↦ ⟨hM.continuousOn, hM.hasLocalBound hs hsep⟩, fun ⟨hc, hloc⟩ ↦ .of_local hK hc hloc⟩

open IsInfiniteVolumeIntegrand in
/-- **The hypotheses of `S-lem:infinite-volume` as the source states them**, for `s ≥ 0`: joint
continuity where `p ≢ 0` and `p' ∉ {0, -p}` modulo `2π`, and singularities of degree at most `s`
at `p' ≡ 0` and `p' ≡ -p`, uniformly for `p` in compact sets of momenta `p ≢ 0`. -/
theorem isInfiniteVolumeIntegrand_pair_iff_local (hs : 0 ≤ s) :
    IsInfiniteVolumeIntegrand {0, 1} s M ↔
      ContinuousOn (uncurry M)
        {x | 0 < momentumDist x.1 ∧ 0 < momentumDist (x.1 + x.2) ∧ 0 < momentumDist x.2} ∧
      HasLocalBound {0, 1} s M := by
  rw [isInfiniteVolumeIntegrand_iff_local (Finset.insert_nonempty _ _) hs
    singularPointsSeparated_pair, setOf_pair_eq]

namespace IsInfiniteVolumeIntegrand

/-! ### Operations -/

/-- `0` is an integrand of `S-lem:infinite-volume`. -/
theorem zero : IsInfiniteVolumeIntegrand K s (0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E) where
  continuousOn := continuousOn_const
  exists_norm_le _ _ _ := ⟨0, fun _ _ _ _ _ ↦ by simp⟩

/-- A sum of integrands of `S-lem:infinite-volume` is one. -/
theorem add (hM : IsInfiniteVolumeIntegrand K s M) (hN : IsInfiniteVolumeIntegrand K s N) :
    IsInfiniteVolumeIntegrand K s (M + N) where
  continuousOn := hM.continuousOn.add hN.continuousOn
  exists_norm_le L hL hL₀ := by
    obtain ⟨C₁, h₁⟩ := hM.exists_norm_le L hL hL₀
    obtain ⟨C₂, h₂⟩ := hN.exists_norm_le L hL hL₀
    refine ⟨C₁ + C₂, fun p hp q hq hqK ↦ ?_⟩
    rw [Pi.add_apply, Pi.add_apply, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h₁ p hp q hq hqK) (h₂ p hp q hq hqK))

/-- A scalar multiple of an integrand of `S-lem:infinite-volume` is one. -/
theorem const_smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    (hM : IsInfiniteVolumeIntegrand K s M) (c : 𝕜) : IsInfiniteVolumeIntegrand K s (c • M) where
  continuousOn := hM.continuousOn.const_smul c
  exists_norm_le L hL hL₀ := by
    obtain ⟨C, hC⟩ := hM.exists_norm_le L hL hL₀
    refine ⟨‖c‖ * C, fun p hp q hq hqK ↦ ?_⟩
    rw [Pi.smul_apply, Pi.smul_apply, mul_assoc]
    exact (norm_smul_le c _).trans (mul_le_mul_of_nonneg_left (hC p hp q hq hqK) (norm_nonneg c))

/-- The negative of an integrand of `S-lem:infinite-volume` is one. -/
theorem neg (hM : IsInfiniteVolumeIntegrand K s M) : IsInfiniteVolumeIntegrand K s (-M) where
  continuousOn := hM.continuousOn.neg
  exists_norm_le L hL hL₀ := by
    obtain ⟨C, hC⟩ := hM.exists_norm_le L hL hL₀
    exact ⟨C, fun p hp q hq hqK ↦ by simpa using hC p hp q hq hqK⟩

/-- The difference of two integrands of `S-lem:infinite-volume` is one. -/
theorem sub (hM : IsInfiniteVolumeIntegrand K s M) (hN : IsInfiniteVolumeIntegrand K s N) :
    IsInfiniteVolumeIntegrand K s (M - N) :=
  sub_eq_add_neg M N ▸ hM.add hN.neg

/-- A finite sum of integrands of `S-lem:infinite-volume` is one. -/
theorem sum {J : Type*} {t : Finset J} {M : J → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}
    (h : ∀ j ∈ t, IsInfiniteVolumeIntegrand K s (M j)) :
    IsInfiniteVolumeIntegrand K s (∑ j ∈ t, M j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero
  | insert j t hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j t)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- **Enlarging the set of singular points**: an integrand with the singular points `-kp`,
`k ∈ K`, has them for `k ∈ K' ⊇ K`. -/
theorem mono (hM : IsInfiniteVolumeIntegrand K s M) (hKK' : K ⊆ K') :
    IsInfiniteVolumeIntegrand K' s M where
  continuousOn := hM.continuousOn.mono fun _ hx ↦ ⟨hx.1, fun k hk ↦ hx.2 k (hKK' hk)⟩
  exists_norm_le L hL hL₀ := by
    obtain ⟨C, hC⟩ := hM.exists_norm_le L hL hL₀
    refine ⟨max C 0, fun p hp q hq hqK ↦ ?_⟩
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun k ↦ momentumDist (q + k • p) ^ (-s)) hKK'
      fun _ _ _ ↦ Real.rpow_nonneg (momentumDist_nonneg _) _
    exact (hC p hp q hq fun k hk ↦ hqK k (hKK' hk)).trans (mul_le_mul (le_max_left _ _) hsum
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (momentumDist_nonneg _) _)
      (le_max_right _ _))

/-- **Raising the degree**: singularities of degree at most `s` have degree at most `s' ≥ s`,
as `d ≤ π √#ι`. -/
theorem mono_degree (hM : IsInfiniteVolumeIntegrand K s M) (hss' : s ≤ s') :
    IsInfiniteVolumeIntegrand K s' M where
  continuousOn := hM.continuousOn
  exists_norm_le L hL hL₀ := by
    obtain ⟨C, hC⟩ := hM.exists_norm_le L hL hL₀
    set D := π * √(Fintype.card ι : ℝ)
    refine ⟨max C 0 * D ^ (s' - s), fun p hp q hq hqK ↦ ?_⟩
    have hle (k : ℤ) (hk : k ∈ K) : momentumDist (q + k • p) ^ (-s) ≤
        D ^ (s' - s) * momentumDist (q + k • p) ^ (-s') :=
      rpow_neg_momentumDist_le_mul_rpow_neg (hqK k hk) hss'
    calc ‖M q p‖ ≤ C * ∑ k ∈ K, momentumDist (q + k • p) ^ (-s) := hC p hp q hq hqK
      _ ≤ max C 0 * ∑ k ∈ K, D ^ (s' - s) * momentumDist (q + k • p) ^ (-s') :=
          mul_le_mul (le_max_left _ _) (Finset.sum_le_sum hle)
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (momentumDist_nonneg _) _)
            (le_max_right _ _)
      _ = _ := by rw [← Finset.mul_sum, mul_assoc]

/-! ### Regularity -/

/-- `𝓜` is jointly continuous at each point off the singular set. -/
theorem continuousAt (hM : IsInfiniteVolumeIntegrand K s M) {q p : EuclideanSpace ℝ ι}
    (hp : 0 < momentumDist p) (hq : ∀ k ∈ K, 0 < momentumDist (q + k • p)) :
    ContinuousAt (uncurry M) (q, p) := by
  refine hM.continuousOn.continuousAt (Filter.Eventually.and ?_ ?_)
  · exact (continuous_momentumDist.comp continuous_snd).continuousAt.eventually (lt_mem_nhds hp)
  · exact eventually_forall_momentumDist_pos K
      (f := fun k (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ↦ x.1 + k • x.2)
      (fun k _ ↦ (continuous_fst.add (continuous_snd.const_smul k)).continuousAt) hq

/-- `𝓜(·, p)` is continuous off the singular points. -/
theorem continuousAt_left (hM : IsInfiniteVolumeIntegrand K s M) {q p : EuclideanSpace ℝ ι}
    (hp : 0 < momentumDist p) (hq : ∀ k ∈ K, 0 < momentumDist (q + k • p)) :
    ContinuousAt (M · p) q :=
  (hM.continuousAt hp hq).comp (f := fun x ↦ (x, p)) (by fun_prop)

/-- `𝓜(q, ·)` is continuous at the `p` for which `q` is off the singular points. -/
theorem continuousAt_right (hM : IsInfiniteVolumeIntegrand K s M) {q p : EuclideanSpace ℝ ι}
    (hp : 0 < momentumDist p) (hq : ∀ k ∈ K, 0 < momentumDist (q + k • p)) :
    ContinuousAt (M q) p :=
  (hM.continuousAt hp hq).comp (f := fun x ↦ (q, x)) (by fun_prop)

/-- `𝓜(·, p)` is almost everywhere strongly measurable for `p ≢ 0`, being continuous off the
countable set of the singular points. -/
theorem aestronglyMeasurable (hM : IsInfiniteVolumeIntegrand K s M) {p : EuclideanSpace ℝ ι}
    (hp : 0 < momentumDist p) : AEStronglyMeasurable (M · p) := by
  have := nonempty_of_momentumDist_pos hp
  set V := {q : EuclideanSpace ℝ ι | ∀ k ∈ K, 0 < momentumDist (q + k • p)}
  have hV : IsOpen V := isOpen_iff_mem_nhds.2 fun q hq ↦
    eventually_forall_momentumDist_pos K (f := fun k (q : EuclideanSpace ℝ ι) ↦ q + k • p)
      (fun k _ ↦ (continuous_id.add continuous_const).continuousAt) hq
  have h := ContinuousOn.aestronglyMeasurable (μ := volume) (s := V)
    (fun q hq ↦ (hM.continuousAt_left hp hq).continuousWithinAt) hV.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem (ae_momentumDist_add_zsmul_pos K p)] at h

/-- **`𝓜(·, p)` is integrable on the Brillouin zone** for `p ≢ 0`, being dominated there by
`C Σ_{k ∈ K} d(p' + kp)^{-s}` with `s < #ι`. -/
theorem integrableOn_cube (hM : IsInfiniteVolumeIntegrand K s M) (hs : s < Fintype.card ι)
    {p : EuclideanSpace ℝ ι} (hp : 0 < momentumDist p) : IntegrableOn (M · p) (cube ι π) := by
  have := nonempty_of_momentumDist_pos hp
  obtain ⟨C, hC⟩ := hM.exists_norm_le {p} isCompact_singleton (by simpa)
  refine Integrable.mono' (((locallyIntegrable_sum_rpow_neg_momentumDist_add hs K
    (· • p)).integrableOn_isCompact isCompact_cube).const_mul C)
      (hM.aestronglyMeasurable hp).restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_cube,
    ae_restrict_of_ae (ae_momentumDist_add_zsmul_pos K p)] with q hq hqK
  exact hC p rfl q hq hqK

end IsInfiniteVolumeIntegrand

end CoreLean.WilsonLoop
