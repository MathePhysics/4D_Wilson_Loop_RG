module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Weighted sums for an exponentially localised multilinear form

Let `T` be a multilinear form in functions `F i` on a finite set of edges, which is small when one
of its arguments is supported far away: `‖T F‖ ≤ K e^{-δ t} ∏ ‖F j‖` if some `F i` vanishes at the
edges of distance less than `t`. If the edges are divided into shells, on which the arguments may
grow as long as the distance does, then
`‖T F‖ ≤ K ∏_i ∑_σ φ_i(σ) e^{-(δ / m) D_i(σ)}`,
where `φ_i(σ)` bounds `F i` on the shell `σ`, `D_i(σ)` is a lower bound of the distances there, and
`m` is the number of the arguments.

## Main definitions

* `MultilinearMap.IsExpLocalized T K δ d`: the localisation of `T`.

## Main statements

* `MultilinearMap.norm_apply_le_mul_prod_sum_of_localized`: the bound.
* `MultilinearMap.norm_apply_le_mul_sum_powerset_of_localized`: the bound for one outer shell,
  expanded over the set `s` of the arguments whose outer part is taken.

## Implementation notes

The largest of the `m` distances is at least their mean, so that the exponential factorises over
the arguments, and the sum over the shells of all arguments is a product. In the one-run estimate
`CoreLean.RetainedNear.perX_bound` this is done for the shells of a cube of `ℤ⁴`; here the edges
and the shells are arbitrary finite types.

A Mathlib candidate, for `Mathlib/Analysis/Normed/Module/Multilinear/Basic.lean`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`), `lem:cell-cancellation`, Step 2,
  `eq:cell-cancellation-weighted`.
* Core (`BALABAN_CORE.tex`), `lem:near-cancellation`, Step 1.
-/

public section

open Finset Real

namespace MultilinearMap

variable {R S κ ι τ G : Type*} [Fintype κ] [Fintype ι] [Fintype τ] [Semiring R] [Semiring S]
  {θ : R →+* S} {E : ι → Type*} [∀ c, SeminormedAddCommGroup (E c)] [∀ c, Module R (E c)]
  [SeminormedAddCommGroup G] [Module S G]

/-- **Exponential localisation** of a multilinear form in functions on a set of edges, with the
constant `K`, the rate `δ` and the distances `d c` of the edges:
`‖T F‖ ≤ K e^{-δ t} ∏_j ‖F j‖` if one of the arguments vanishes at the edges `c` with `d c < t`.
This is the bound (b) of Core, `lem:near-cancellation`, for the derivatives of a function of a set
`X`, with `d c` the distance of the edge `c` from `X`. -/
@[expose] def IsExpLocalized (T : MultilinearMap θ (fun _ : κ ↦ ∀ c, E c) G) (K δ : ℝ)
    (d : ι → ℝ) : Prop :=
  ∀ (F : κ → ∀ c, E c) (i : κ) (t : ℝ), (∀ c, F i c ≠ 0 → t ≤ d c) →
    ‖T F‖ ≤ K * exp (-δ * t) * ∏ j, ‖F j‖

/-- **Weighted sums for a localised multilinear form.** On the shell `σ` the argument `F i` is
at most `φ i σ`, and its edges have at least the distance `D i σ`. -/
theorem norm_apply_le_mul_prod_sum_of_localized [Nonempty κ]
    (T : MultilinearMap θ (fun _ : κ ↦ ∀ c, E c) G) {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    {d : ι → ℝ} (hT : T.IsExpLocalized K δ d)
    (shell : ι → τ) {φ D : κ → τ → ℝ} (hφ : ∀ i σ, 0 ≤ φ i σ) (F : κ → ∀ c, E c)
    (hF : ∀ i c, ‖F i c‖ ≤ φ i (shell c)) (hD : ∀ i c, F i c ≠ 0 → D i (shell c) ≤ d c) :
    ‖T F‖ ≤ K * ∏ i, ∑ σ, φ i σ * exp (-(δ / Fintype.card κ) * D i σ) := by
  classical
  -- the restriction of `F i` to the shell `σ`
  set P : κ → τ → ∀ c, E c := fun i σ c ↦ if shell c = σ then F i c else 0
  have hsum : F = fun i ↦ ∑ σ, P i σ := by
    ext i c
    simp [P, Finset.sum_apply]
  have hP (i : κ) (σ : τ) : ‖P i σ‖ ≤ φ i σ := by
    refine (pi_norm_le_iff_of_nonneg (hφ i σ)).2 fun c ↦ ?_
    by_cases hc : shell c = σ
    · simpa [P, hc] using hF i c
    · simpa [P, hc] using hφ i σ
  -- one term, by the argument of the largest distance
  have hterm (ρ : κ → τ) :
      ‖T fun i ↦ P i (ρ i)‖ ≤ K * ∏ i, φ i (ρ i) * exp (-(δ / Fintype.card κ) * D i (ρ i)) := by
    obtain ⟨i₀, -, hi₀⟩ := exists_max_image univ (fun i ↦ D i (ρ i)) univ_nonempty
    have hsupp : ∀ c, P i₀ (ρ i₀) c ≠ 0 → D i₀ (ρ i₀) ≤ d c := fun c hc ↦ by
      by_cases h : shell c = ρ i₀
      · rw [← h]
        exact hD i₀ c (by simpa [P, h] using hc)
      · exact absurd (by simp [P, h]) hc
    have hcard : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
    have hmean : ∑ i, D i (ρ i) ≤ Fintype.card κ * D i₀ (ρ i₀) := by
      simpa using sum_le_card_nsmul univ (fun i ↦ D i (ρ i)) _ hi₀
    have hexp : exp (-δ * D i₀ (ρ i₀)) ≤ ∏ i, exp (-(δ / Fintype.card κ) * D i (ρ i)) := by
      rw [← exp_sum, ← mul_sum, exp_le_exp, neg_mul, neg_mul, neg_le_neg_iff, div_mul_eq_mul_div,
        div_le_iff₀ hcard]
      calc δ * ∑ i, D i (ρ i) ≤ δ * (Fintype.card κ * D i₀ (ρ i₀)) := by gcongr
        _ = _ := by ring
    calc ‖T fun i ↦ P i (ρ i)‖ ≤ K * exp (-δ * D i₀ (ρ i₀)) * ∏ i, ‖P i (ρ i)‖ :=
          hT _ i₀ _ hsupp
      _ ≤ K * (∏ i, exp (-(δ / Fintype.card κ) * D i (ρ i))) * ∏ i, φ i (ρ i) := by
          gcongr with i
          exact hP i _
      _ = _ := by rw [prod_mul_distrib]; ring
  calc ‖T F‖ = ‖∑ ρ : κ → τ, T fun i ↦ P i (ρ i)‖ := by
        conv_lhs => rw [hsum]
        rw [T.map_sum]
    _ ≤ ∑ ρ : κ → τ, K * ∏ i, φ i (ρ i) * exp (-(δ / Fintype.card κ) * D i (ρ i)) :=
        norm_sum_le_of_le _ fun ρ _ ↦ hterm ρ
    _ = _ := by rw [← mul_sum, Fintype.prod_sum]

/-- **The weighted bound with an outer part.** The edges with `shell c = none` are the outer ones,
at which `F i` is at most `f' i` and the distance at least `D₀`; the inner shells contribute at
most `A i` to the argument `i`. Then `‖T F‖` is at most the sum over the sets `s` of arguments of
`K ∏_{i ∉ s} A i ∏_{i ∈ s} f' i e^{-(δ / m) D₀}`. Each argument of `s` has the factor of the
outer distance; for `s ≠ ∅` and `D₀ ≥ 0` their product is at most `e^{-(δ / m) D₀}`. -/
theorem norm_apply_le_mul_sum_powerset_of_localized [Nonempty κ] [DecidableEq κ]
    (T : MultilinearMap θ (fun _ : κ ↦ ∀ c, E c) G) {K δ D₀ : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    {d : ι → ℝ} (hT : T.IsExpLocalized K δ d)
    (shell : ι → Option τ) {φ : κ → τ → ℝ} {D : τ → ℝ} {f' A : κ → ℝ}
    (hφ : ∀ i σ, 0 ≤ φ i σ) (hf' : ∀ i, 0 ≤ f' i) (F : κ → ∀ c, E c)
    (hin : ∀ i c σ, shell c = some σ → ‖F i c‖ ≤ φ i σ ∧ D σ ≤ d c)
    (hout : ∀ i c, shell c = none → ‖F i c‖ ≤ f' i ∧ D₀ ≤ d c)
    (hA : ∀ i, ∑ σ, φ i σ * exp (-(δ / Fintype.card κ) * D σ) ≤ A i) :
    ‖T F‖ ≤ K * ∑ s : Finset κ,
      (∏ i ∈ s, f' i * exp (-(δ / Fintype.card κ) * D₀)) * ∏ i ∈ sᶜ, A i := by
  have h := T.norm_apply_le_mul_prod_sum_of_localized hK hδ hT shell
    (φ := fun i σ ↦ σ.elim (f' i) (φ i)) (D := fun _ σ ↦ σ.elim D₀ D)
    (fun i σ ↦ by cases σ; exacts [hf' i, hφ i _]) F
    (fun i c ↦ by
      cases hc : shell c
      exacts [(hout i c hc).1, (hin i c _ hc).1])
    (fun i c _ ↦ by
      cases hc : shell c
      exacts [(hout i c hc).2, (hin i c _ hc).2])
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hK)
  rw [← Fintype.prod_add]
  refine prod_le_prod₀ (fun i _ ↦ sum_nonneg fun σ _ ↦ ?_) fun i _ ↦ ?_
  · cases σ
    exacts [mul_nonneg (hf' i) (exp_pos _).le, mul_nonneg (hφ i _) (exp_pos _).le]
  · rw [Fintype.sum_option]
    exact add_le_add_right (hA i) _

end MultilinearMap
