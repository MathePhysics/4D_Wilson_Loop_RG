module

public import CoreLean.WilsonLoop.Core.InfiniteVolumeIntegrand
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.FiniteDimension
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public meta import Mathlib.Tactic.Positivity.Core

/-!
# Monomials in the distances to the singular points

Supplement `S-prop:bare-polarisation`, Step 2, and "Bloch norms": the bounds of the terms of a
one-loop integrand are products of powers `d(p' + kp)^{e_k}` of the distances to the singular
points `p' ≡ -kp`, `k ∈ K`, with negative exponents at the propagators and positive ones at the
differences `D₀`, whose symbols vanish at zero momentum.  The degree of such a term is the largest
of the singular exponents `-e_k`, not their sum, when the singular points are separated.  This
file gives these monomials, their products, and their bound by the sum
`Σ_{k ∈ K} d(p' + kp)^{-s}` of `S-lem:infinite-volume`, so that the degrees of a product of
factors are counted with `Asymptotics.IsBigO` by adding exponents.

## Main definitions

* `momentumMonomial K e`: the function `(p', p) ↦ ∏_{k ∈ K} d(p' + kp)^{e k}`.

## Main statements

* `momentumMonomial_mul_le`, `isBigO_momentumMonomial_mul`: the product of two monomials is at
  most the monomial of the sum of the exponents.
* `momentumMonomial_single`, `momentumMonomial_single_eq`: a single power `d(p' + kp)^a`,
  `k ∈ K`, is a monomial.
* `isBigO_momentumMonomial_sum`: **a monomial whose singular exponents are at least `-s`, at
  separated singular points, is `O(Σ_{k ∈ K} d(p' + kp)^{-s})`** on the regular pairs.
* `isBigO_momentumMonomial_of_le`: off the singular points, a monomial is bounded by those of
  smaller exponents.
* `Asymptotics.IsBigO.toContinuousLinearMap_comp_momentumMonomial`: the degrees of a composite of
  linear maps add up; `Asymptotics.IsBigO.toContinuousLinearMap_comp_mul_momentumMonomial`: so do
  the weighted degrees, with a weight `u(p', p)` in front of the monomial, for the vertices which
  vanish at zero momenta.
* `Mathlib.Meta.Positivity.evalMomentumMonomial`: the monomials are nonnegative, for
  `positivity`.
* `isBigO_momentumMonomial_sum_of_adjacent`: the count of the degrees on `{-1, 0, 1}` for
  monomials singular at two adjacent points.
* `isBigO_sum_rpow_neg_momentumDist_of_subset`: the sum `Σ_{k ∈ J} d(p' + kp)^{-s}` over fewer
  singular points is bounded by the sum over more.
* `IsInfiniteVolumeIntegrand.singularPointsSeparated_neg_pair`: the singular points `p' ≡ p, 0`
  are separated when `p ≢ 0`.
* `isBigO_fst_one`, `isBigO_snd_one`: on the regular pairs of the Brillouin zone with `p` in a
  compact set, the momenta are bounded.

## References

* Supplement `S-prop:bare-polarisation` (Step 2), `S-lem:infinite-volume`, "Bloch norms".
-/

@[expose] public section

open Asymptotics Filter Set
open scoped Real

namespace CoreLean.WilsonLoop

open IsInfiniteVolumeIntegrand (SingularPointsSeparated)

variable {ι : Type*} [Fintype ι] {K : Finset ℤ}

/-- **The monomial in the distances to the singular points** `p' ≡ -kp`, `k ∈ K`:
`(p', p) ↦ ∏_{k ∈ K} d(p' + kp)^{e k}`, with `d` the distance to `2π ℤ^ι` (`momentumDist`).
Negative exponents are singular factors (propagators), positive ones vanishing factors
(differences `D₀`). -/
noncomputable def momentumMonomial (K : Finset ℤ) (e : ℤ → ℝ)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : ℝ :=
  ∏ k ∈ K, momentumDist (x.1 + k • x.2) ^ e k

theorem momentumMonomial_nonneg (e : ℤ → ℝ) (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    0 ≤ momentumMonomial K e x :=
  Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (momentumDist_nonneg _) _

@[simp]
theorem momentumMonomial_zero (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    momentumMonomial K 0 x = 1 := by
  simp [momentumMonomial]

/-- The bounded functions are `O` of the monomial of the exponent `0`. -/
theorem isBigO_one_momentumMonomial_zero {l : Filter (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)} :
    (fun _ ↦ (1 : ℝ)) =O[l] momentumMonomial K 0 :=
  (isBigO_refl _ l).congr_right fun x ↦ (momentumMonomial_zero x).symm

/-- **A single power is a monomial**: `d(p' + kp)^a` for `k ∈ K`. -/
theorem momentumMonomial_single {k : ℤ} (hk : k ∈ K) (a : ℝ)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    momentumMonomial K (Pi.single k a) x = momentumDist (x.1 + k • x.2) ^ a := by
  rw [momentumMonomial, Finset.prod_eq_single k (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd hk h),
    Pi.single_eq_same]

/-- **The product of two monomials is at most the monomial of the sum of the exponents**, with
equality off the singular points (`Real.le_rpow_add`). -/
theorem momentumMonomial_mul_le (e e' : ℤ → ℝ) (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    momentumMonomial K e x * momentumMonomial K e' x ≤ momentumMonomial K (e + e') x := by
  rw [momentumMonomial, momentumMonomial, momentumMonomial, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (momentumDist_nonneg _) _)
    (Real.rpow_nonneg (momentumDist_nonneg _) _)) fun _ _ ↦ Real.le_rpow_add
      (momentumDist_nonneg _) _ _

/-- The product rule of the monomials as `IsBigO`, along every filter. -/
theorem isBigO_momentumMonomial_mul {α : Type*} (l : Filter α)
    (m : α → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (e e' : ℤ → ℝ) :
    (fun y ↦ momentumMonomial K e (m y) * momentumMonomial K e' (m y)) =O[l]
      fun y ↦ momentumMonomial K (e + e') (m y) :=
  IsBigO.of_bound 1 <| Eventually.of_forall fun y ↦ by
    rw [one_mul, Real.norm_of_nonneg (mul_nonneg (momentumMonomial_nonneg _ _)
      (momentumMonomial_nonneg _ _)), Real.norm_of_nonneg (momentumMonomial_nonneg _ _)]
    exact momentumMonomial_mul_le _ _ _

/-- **A single power along a translate is a monomial**: if `q(x) = p' + kp`, `k ∈ K`, then
`d(q(x))^a` is the monomial with the exponent `a` at `k`. -/
theorem momentumMonomial_single_eq {k : ℤ} (hk : k ∈ K)
    {q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hq : ∀ x, q x = x.1 + k • x.2) (a : ℝ) :
    (fun x ↦ momentumDist (q x) ^ a) = momentumMonomial K (Pi.single k a) :=
  funext fun x ↦ by rw [momentumMonomial_single hk, hq]

/-- **A monomial is bounded by the monomials of smaller exponents** on the pairs off the singular
points: `d ≤ π √|ι|` (`rpow_neg_momentumDist_le_mul_rpow_neg`). -/
theorem isBigO_momentumMonomial_of_le {l : Filter (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    (hl : ∀ᶠ x in l, ∀ k ∈ K, 0 < momentumDist (x.1 + k • x.2)) {e e' : ℤ → ℝ}
    (he : ∀ k ∈ K, e' k ≤ e k) :
    momentumMonomial K e =O[l] momentumMonomial K e' := by
  refine IsBigO.of_bound (∏ k ∈ K, (π * √(Fintype.card ι : ℝ)) ^ (e k - e' k))
    (hl.mono fun x hx ↦ ?_)
  rw [Real.norm_of_nonneg (momentumMonomial_nonneg _ _),
    Real.norm_of_nonneg (momentumMonomial_nonneg _ _), momentumMonomial, momentumMonomial,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (momentumDist_nonneg _) _)
    fun k hk ↦ ?_
  have h := rpow_neg_momentumDist_le_mul_rpow_neg (hx k hk) (neg_le_neg (he k hk))
  rwa [neg_neg, neg_neg, sub_neg_eq_add, neg_add_eq_sub] at h

/-- **The sum of the singular factors over a subset is bounded by the sum over the set**:
`Σ_{k ∈ J} d(p' + kp)^{-s} ≤ Σ_{k ∈ K} d(p' + kp)^{-s}` for `J ⊆ K`, the terms being
nonnegative. -/
theorem isBigO_sum_rpow_neg_momentumDist_of_subset {J : Finset ℤ} (hJK : J ⊆ K) (s : ℝ)
    (l : Filter (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) :
    (fun x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ∑ k ∈ J, momentumDist (x.1 + k • x.2) ^ (-s)) =O[l]
      fun x ↦ ∑ k ∈ K, momentumDist (x.1 + k • x.2) ^ (-s) :=
  IsBigO.of_bound 1 <| Eventually.of_forall fun x ↦ by
    have hnn (k : ℤ) : 0 ≤ momentumDist (x.1 + k • x.2) ^ (-s) :=
      Real.rpow_nonneg (momentumDist_nonneg _) _
    rw [one_mul, Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ hnn k),
      Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ hnn k)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hJK fun k _ _ ↦ hnn k

/-- The singular points `p` and `0` are separated for every `p ≢ 0`: the twin of
`IsInfiniteVolumeIntegrand.singularPointsSeparated_pair` for the singular points of the
vertices at the conjugate plane waves. -/
theorem IsInfiniteVolumeIntegrand.singularPointsSeparated_neg_pair :
    SingularPointsSeparated {-1, 0} {p : EuclideanSpace ℝ ι | 0 < momentumDist p} := by
  intro p hp j hj k hk hjk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj hk
  rcases hj with rfl | rfl <;> rcases hk with rfl | rfl
  · exact absurd rfl hjk
  · simpa [momentumDist_neg] using hp
  · simpa using hp
  · exact absurd rfl hjk

/-- The singular points of a subset are separated if those of the set are. -/
theorem IsInfiniteVolumeIntegrand.SingularPointsSeparated.subset {J : Finset ℤ}
    {L : Set (EuclideanSpace ℝ ι)} (h : SingularPointsSeparated K L) (hJK : J ⊆ K) :
    SingularPointsSeparated J L :=
  fun p hp j hj k hk hjk ↦ h p hp j (hJK hj) k (hJK hk) hjk

/-- The monomial over `J` is `O(Σ_{k ∈ J} d(p' + kp)^{-s})` on the regular pairs of `J`, by
induction on `J`: each new singular factor is at a point separated from the previous ones
(`isBigO_rpow_neg_mul_rpow_neg_sum`). -/
private theorem isBigO_momentumMonomial_sum_self {J : Finset ℤ} (hJ : J.Nonempty)
    {L : Set (EuclideanSpace ℝ ι)} (hL : IsCompact L) (hsep : SingularPointsSeparated J L)
    {e : ℤ → ℝ} {s : ℝ} (he : ∀ k ∈ J, -s ≤ e k) :
    momentumMonomial J e =O[𝓟 (regularPairs J L)]
      fun x ↦ ∑ k ∈ J, momentumDist (x.1 + k • x.2) ^ (-s) := by
  induction hJ using Finset.Nonempty.cons_induction with
  | singleton k =>
    have h := isBigO_rpow_neg_momentumDist_sum (K := {k}) (Finset.mem_singleton_self k)
      (a := -e k) (s := s) (by linarith [he k (Finset.mem_singleton_self k)]) L
    have hM : momentumMonomial (ι := ι) {k} e = fun x ↦ momentumDist (x.1 + k • x.2) ^ e k :=
      funext fun x ↦ by simp [momentumMonomial]
    simpa only [neg_neg, hM] using h
  | cons k J hk hJ ih =>
    have hk₀ : k ∈ Finset.cons k J hk := Finset.mem_cons_self k J
    have hkJ : ∀ i ∈ J, -s ≤ e i := fun i hi ↦ he i (Finset.mem_cons_of_mem hi)
    have hsub : regularPairs (Finset.cons k J hk) L ⊆ regularPairs J L :=
      regularPairs_mono (Finset.subset_cons hk) subset_rfl
    have ihJ := (ih (hsep.subset (Finset.subset_cons hk)) hkJ).mono (principal_mono.2 hsub)
    have hmul := (isBigO_refl (fun x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      momentumDist (x.1 + k • x.2) ^ e k) (𝓟 (regularPairs (Finset.cons k J hk) L))).mul ihJ
    simp only [Finset.mul_sum] at hmul
    refine (IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ ?_)).trans
      (hmul.trans (IsBigO.fun_sum fun i hi ↦ ?_))
    · rw [one_mul, momentumMonomial, momentumMonomial, Finset.prod_cons]
    · have hi₀ : i ∈ Finset.cons k J hk := Finset.mem_cons_of_mem hi
      have hki : k ≠ i := fun h ↦ hk (h ▸ hi)
      have h := isBigO_rpow_neg_mul_rpow_neg_sum hk₀ hi₀ (a := -e k) (b := s) (s := s)
        (by linarith [he k hk₀]) le_rfl hL fun p hp ↦ hsep p hp k hk₀ i hi₀ hki
      simpa only [neg_neg] using h

/-- **A monomial whose singular exponents are at least `-s`, at separated singular points, is
`O(Σ_{k ∈ K} d(p' + kp)^{-s})`** on the regular pairs with `p` in a compact set `L` (Supplement
`S-prop:bare-polarisation`, Step 2: the five terms of `I(ℓ, ξ)` are "of degree at most `3`"; and
`S-lem:infinite-volume`): if the exponents `e k`, `k ∈ J`, are at least `-s`, the singular
points of `J` are separated on `L`, and the exponents off `J` are nonnegative, the monomial has
degree at most `s`; near one singular point the other factors are bounded. -/
theorem isBigO_momentumMonomial_sum {J : Finset ℤ} (hJK : J ⊆ K) (hJ : J.Nonempty)
    {L : Set (EuclideanSpace ℝ ι)} (hL : IsCompact L) (hsep : SingularPointsSeparated J L)
    {e : ℤ → ℝ} {s : ℝ} (he : ∀ k ∈ J, -s ≤ e k) (he' : ∀ k ∈ K, k ∉ J → 0 ≤ e k) :
    momentumMonomial K e =O[𝓟 (regularPairs K L)]
      fun x ↦ ∑ k ∈ K, momentumDist (x.1 + k • x.2) ^ (-s) := by
  set D := π * √(Fintype.card ι : ℝ)
  have hJ' := (isBigO_momentumMonomial_sum_self hJ hL hsep he).mono
    (principal_mono.2 (regularPairs_mono hJK subset_rfl))
  -- the factors off `J` are bounded by `D ^ e k`
  have hrest : momentumMonomial (K \ J) e =O[𝓟 (regularPairs K L)] fun _ ↦ (1 : ℝ) :=
    IsBigO.of_bound (∏ k ∈ K \ J, D ^ e k) <| Eventually.of_forall fun x ↦ by
      rw [norm_one, mul_one, Real.norm_of_nonneg (momentumMonomial_nonneg _ _)]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (momentumDist_nonneg _) _)
        fun k hk ↦ ?_
      rw [Finset.mem_sdiff] at hk
      exact Real.rpow_le_rpow (momentumDist_nonneg _) (momentumDist_le _) (he' k hk.1 hk.2)
  have h := (hJ'.trans (isBigO_sum_rpow_neg_momentumDist_of_subset hJK s _)).mul hrest
  simp only [mul_one] at h
  refine IsBigO.trans (IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ ?_)) h
  rw [one_mul, momentumMonomial, momentumMonomial, momentumMonomial,
    ← Finset.prod_sdiff hJK, mul_comm]

/-! ### Composites of linear maps -/

/-- **The degrees of a composite add up**: if `f = O(∏ d^{e})` and `g = O(∏ d^{e'})` in operator
norm, then `f ∘ₗ g = O(∏ d^{e + e'})` (`IsBigO.toContinuousLinearMap_comp`,
`isBigO_momentumMonomial_mul`). -/
theorem _root_.Asymptotics.IsBigO.toContinuousLinearMap_comp_momentumMonomial
    {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    {l : Filter (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → F →ₗ[𝕜] G}
    {g : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → E →ₗ[𝕜] F} {e e' : ℤ → ℝ}
    (hf : (fun x ↦ LinearMap.toContinuousLinearMap (f x)) =O[l] momentumMonomial K e)
    (hg : (fun x ↦ LinearMap.toContinuousLinearMap (g x)) =O[l] momentumMonomial K e') :
    (fun x ↦ LinearMap.toContinuousLinearMap (f x ∘ₗ g x)) =O[l] momentumMonomial K (e + e') :=
  (hf.toContinuousLinearMap_comp hg).trans (isBigO_momentumMonomial_mul l id e e')

/-! ### Weighted monomials

The vertices which vanish at zero momenta (Supplement `S-prop:bare-polarisation`, Step 2:
`|𝐇₁| ≤ C (a + a')`) are bounded by a weight `u(p', p)` which is not a monomial in the distances
`d(p' + kp)`; the bounds of the products then carry the product of the weights in front of the
monomial. -/

section Weighted

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G]
  [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
  {l : Filter (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
  {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → F →ₗ[𝕜] G}
  {g : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → E →ₗ[𝕜] F} {e e' : ℤ → ℝ}
  {u v : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}

/-- **The weighted degrees of a composite add up**: if `f = O(u ∏ d^{e})` and `g = O(v ∏ d^{e'})`
in operator norm, then `f ∘ₗ g = O(u v ∏ d^{e + e'})`. -/
theorem _root_.Asymptotics.IsBigO.toContinuousLinearMap_comp_mul_momentumMonomial
    (hf : (fun x ↦ LinearMap.toContinuousLinearMap (f x)) =O[l]
      fun x ↦ u x * momentumMonomial K e x)
    (hg : (fun x ↦ LinearMap.toContinuousLinearMap (g x)) =O[l]
      fun x ↦ v x * momentumMonomial K e' x) :
    (fun x ↦ LinearMap.toContinuousLinearMap (f x ∘ₗ g x)) =O[l]
      fun x ↦ u x * v x * momentumMonomial K (e + e') x := by
  refine (hf.toContinuousLinearMap_comp hg).trans
    (IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ ?_))
  have hm := momentumMonomial_nonneg (K := K) e x
  have hm' := momentumMonomial_nonneg (K := K) e' x
  rw [one_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg hm,
    Real.norm_of_nonneg hm', Real.norm_of_nonneg (momentumMonomial_nonneg _ _),
    mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (momentumMonomial_mul_le e e' x) (by positivity)

end Weighted

/-- **A weighted monomial is bounded by the weighted monomials of smaller exponents** on the
pairs off the singular points (`isBigO_momentumMonomial_of_le`). -/
theorem isBigO_mul_momentumMonomial_of_le {l : Filter (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    (hl : ∀ᶠ x in l, ∀ k ∈ K, 0 < momentumDist (x.1 + k • x.2)) {e e' : ℤ → ℝ}
    (he : ∀ k ∈ K, e' k ≤ e k) (u : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) :
    (fun x ↦ u x * momentumMonomial K e x) =O[l] fun x ↦ u x * momentumMonomial K e' x :=
  (isBigO_refl u l).mul (isBigO_momentumMonomial_of_le hl he)

/-- **Monomials with singular exponents at two adjacent points** (Supplement
`S-prop:bare-polarisation`, Step 2: the terms of `I(ℓ, ξ)` are singular at `ℓ = 0` and at one of
`ℓ = ∓ξ`): on the regular pairs of `{-1, 0, 1}` with `p` in a compact set `L` of momenta
`p ≢ 0`, a monomial with the exponents at least `-s` at `0` and at `j = ±1`, and nonnegative at
`-j`, is `O(Σ_{k ∈ {0, ±1}} d(p' + kp)^{-s})`; the singular points `0` and `-jp` are separated
(`isBigO_momentumMonomial_sum`). -/
theorem isBigO_momentumMonomial_sum_of_adjacent {L : Set (EuclideanSpace ℝ ι)} (hL : IsCompact L)
    (hL₀ : ∀ p ∈ L, 0 < momentumDist p) {e : ℤ → ℝ} {j : ℤ} (hj : j = 1 ∨ j = -1) {s : ℝ}
    (h₀ : -s ≤ e 0) (hj' : -s ≤ e j) (hj'' : 0 ≤ e (-j)) :
    momentumMonomial {-1, 0, 1} e =O[𝓟 (regularPairs {-1, 0, 1} L)]
      fun x ↦ ∑ k ∈ ({-1, 0, 1} : Finset ℤ), momentumDist (x.1 + k • x.2) ^ (-s) := by
  have hsep : SingularPointsSeparated {0, j} L := by
    intro p hp a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases hj with rfl | rfl <;> rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | exact absurd rfl hab | simpa [momentumDist_neg] using hL₀ p hp
  refine isBigO_momentumMonomial_sum (J := {0, j}) ?_ (Finset.insert_nonempty _ _) hL hsep
    ?_ ?_
  · rcases hj with rfl | rfl <;> decide
  · simpa using ⟨h₀, hj'⟩
  · intro k hk hkJ
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk hkJ
    rcases hj with rfl | rfl <;> rcases hk with rfl | rfl | rfl <;> simp_all

/-! ### The momenta of the regular pairs -/

/-- On the pairs with `p'` in the Brillouin zone, `p'` is bounded. -/
theorem isBigO_fst_one {S : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    (hS : S ⊆ Prod.fst ⁻¹' EuclideanSpace.cube ι π) :
    (Prod.fst : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) =O[𝓟 S]
      fun _ ↦ (1 : ℝ) :=
  continuous_id.isBigO_one_of_mapsTo (g := Prod.fst) EuclideanSpace.isCompact_cube fun _ hx ↦ hS hx

/-- On the pairs with `p` in a compact set `L`, `p` is bounded. -/
theorem isBigO_snd_one {S : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    {L : Set (EuclideanSpace ℝ ι)} (hL : IsCompact L) (hS : S ⊆ Prod.snd ⁻¹' L) :
    (Prod.snd : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) =O[𝓟 S]
      fun _ ↦ (1 : ℝ) :=
  continuous_id.isBigO_one_of_mapsTo (g := Prod.snd) hL fun _ hx ↦ hS hx

/-- If `p'` and `p` are bounded, so is the momentum `p' + kp`. -/
theorem isBigO_add_zsmul_one {l : Filter (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    (hfst : (Prod.fst : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) =O[l]
      fun _ ↦ (1 : ℝ))
    (hsnd : (Prod.snd : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) =O[l]
      fun _ ↦ (1 : ℝ))
    {k : ℤ} {q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hq : ∀ x, q x = x.1 + k • x.2) :
    q =O[l] fun _ ↦ (1 : ℝ) :=
  (hfst.add (hsnd.const_smul_left (k : ℝ))).congr_left fun x ↦ by
    simp [hq, Int.cast_smul_eq_zsmul]

end CoreLean.WilsonLoop

namespace Mathlib.Meta.Positivity

open Lean Meta Qq CoreLean.WilsonLoop

/-- The `positivity` extension for `momentumMonomial K e x`: a product of powers of distances, it
is nonnegative (`momentumMonomial_nonneg`). -/
@[positivity momentumMonomial _ _ _]
meta def evalMomentumMonomial : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@momentumMonomial $ι $instι $K $ex $x) =>
    assertInstancesCommute
    pure (.nonnegative q(momentumMonomial_nonneg (K := $K) $ex $x))
  | _, _, _ => throwError "not momentumMonomial"

end Mathlib.Meta.Positivity
