module

public import CoreLean.RetainedNearAnalytic
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section

/-! # `prop:near-derivatives`(ii): Cauchy's estimate for the iterated derivatives

Proof of `prop:near-derivatives`(ii): "Cauchy's estimate on the polydisc of the radius `r_*`, applied to each of the
linear expressions of which `‖·‖_X` is the supremum, gives […]" and "the term of the partition is
`∂_{s₁} ⋯ ∂_{s_r}φ(0)`, and Cauchy's estimate bounds it by `S∏_p(2r‖h_p‖_X/α₂)`."

The estimate is proved once for a function `f` holomorphic on the set `{p < R}` of a function `p` with
`p(y + tv) ⩽ p(y) + |t|p(v)` (the norm of the data, or `‖·‖_X`), with values measured by a supremum `q` of the norms of
a family of continuous linear maps (`IsSupOf`: the norm of `ℂ`, or `‖·‖_X`): if `q ∘ f ⩽ M` on `{p < R}` and
`p(y) + nρ < R`, then `q(Dⁿf(y)[v₁, …, vₙ]) ⩽ Mρ^{−n}∏ᵢp(vᵢ)`. The proof is by induction on `n`, one direction at a
time: `Dⁿ⁺¹f(y)[v₀, v'] = ∂_t Dⁿf(y + tv₀)[v']|_{t=0}`, bounded by one-variable Cauchy's estimate on the circle of the
radius `ρ`, on which the induction hypothesis holds.
* `IsSupOf`, `IsSupOf.smul_le`, `cauchy_iter`, `cauchy_iter_prod`. -/

open Set Filter Metric
open scoped Topology

noncomputable section

namespace CoreLean
namespace RetainedSmallField

variable {E F G' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [CompleteSpace F] [NormedAddCommGroup G'] [NormedSpace ℂ G']

/-- **`q` is the supremum of the norms of the maps `L k`.** -/
def IsSupOf {ι : Type*} (L : ι → F →L[ℂ] G') (q : F → ℝ) : Prop :=
  (∀ x k, ‖L k x‖ ≤ q x) ∧ ∀ x γ, 0 ≤ γ → (∀ k, ‖L k x‖ ≤ γ) → q x ≤ γ

/-- **Cauchy's estimate for the iterated derivatives**, with the directions normalised by `p ⩽ 1`. -/
theorem cauchy_iter {ι : Type*} (L : ι → F →L[ℂ] G') (f : E → F) (p : E → ℝ)
    (hp : ∀ y v (t : ℂ), p (y + t • v) ≤ p y + ‖t‖ * p v) {q : F → ℝ} (hq : IsSupOf L q) {R M ρ : ℝ}
    (hρ : 0 < ρ) (hf : ∀ y, p y < R → AnalyticAt ℂ f y) (hb : ∀ y, p y < R → q (f y) ≤ M) :
    ∀ (n : ℕ) (y : E), p y + n * ρ < R → ∀ v : Fin n → E, (∀ i, p (v i) ≤ 1) →
      ∀ k, ‖L k (iteratedFDeriv ℂ n f y v)‖ ≤ M / ρ ^ n := by
  have hU : AnalyticOnNhd ℂ f {y | p y < R} := fun y hy => hf y hy
  intro n
  induction n with
  | zero =>
    intro y hy v _ k
    rw [iteratedFDeriv_zero_apply, pow_zero, div_one]
    exact (hq.1 _ k).trans (hb y (by simpa using hy))
  | succ n ih =>
    intro y hy v hv k
    have hn0 : (0 : ℝ) ≤ n * ρ := mul_nonneg (Nat.cast_nonneg n) hρ.le
    have hy' : p y + ρ + n * ρ < R := by push_cast at hy; linarith only [hy]
    have hin : ∀ t : ℂ, ‖t‖ ≤ ρ → p (y + t • v 0) ≤ p y + ρ := fun t ht => by
      have h1 : ‖t‖ * p (v 0) ≤ ρ := by
        rcases le_or_gt (p (v 0)) 0 with h | h
        · exact (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg t) h).trans hρ.le
        · exact (mul_le_of_le_one_right (norm_nonneg t) (hv 0)).trans ht
      linarith only [hp y (v 0) t, h1]
    have hd : ∀ t : ℂ, ‖t‖ ≤ ρ → HasDerivAt (fun t : ℂ => L k (iteratedFDeriv ℂ n f (y + t • v 0) (Fin.tail v)))
        (L k (iteratedFDeriv ℂ (n + 1) f (y + t • v 0) (Fin.cons (v 0) (Fin.tail v)))) t := fun t ht =>
      (L k).hasFDerivAt.comp_hasDerivAt t
        (RetainedNear.hasDerivAt_line hU y (v 0) n (Fin.tail v) (show p (y + t • v 0) < R by
          linarith only [hin t ht, hy', hn0]))
    have hdiff : DiffContOnCl ℂ (fun t : ℂ => L k (iteratedFDeriv ℂ n f (y + t • v 0) (Fin.tail v))) (ball 0 ρ) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball 0 hρ.ne']
      intro t ht
      rw [mem_closedBall, dist_zero_right] at ht
      exact (hd t ht).differentiableAt.differentiableWithinAt
    have hsph : ∀ t ∈ sphere (0 : ℂ) ρ,
        ‖L k (iteratedFDeriv ℂ n f (y + t • v 0) (Fin.tail v))‖ ≤ M / ρ ^ n := fun t ht => by
      rw [mem_sphere, dist_zero_right] at ht
      exact ih _ (by linarith only [hin t ht.le, hy']) _ (fun i => hv i.succ) k
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hdiff hsph
    have h0 := (hd 0 (by rw [norm_zero]; exact hρ.le)).deriv
    rw [zero_smul, add_zero, Fin.cons_self_tail] at h0
    rw [h0, div_div, ← pow_succ] at hc
    exact hc

omit [CompleteSpace F] in
/-- `q(tx) ⩽ |t|q(x)` for a supremum of norms of linear maps. -/
theorem IsSupOf.smul_le {ι : Type*} {L : ι → F →L[ℂ] G'} {q : F → ℝ} (hq : IsSupOf L q) (hq0 : ∀ x, 0 ≤ q x)
    (t : ℂ) (x : F) : q (t • x) ≤ ‖t‖ * q x :=
  hq.2 _ _ (mul_nonneg (norm_nonneg t) (hq0 x)) fun k => by
    rw [map_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (hq.1 x k) (norm_nonneg t)

/-- **Cauchy's estimate for the iterated derivatives**: `‖L_k Dⁿf(y)[v]‖ ⩽ Mρ^{−n}∏ᵢp(vᵢ)`. -/
theorem cauchy_iter_prod {ι : Type*} (L : ι → F →L[ℂ] G') (f : E → F) (p : E → ℝ)
    (hp : ∀ y v (t : ℂ), p (y + t • v) ≤ p y + ‖t‖ * p v) (hp0 : p 0 ≤ 0) (hpnn : ∀ v, 0 ≤ p v)
    {q : F → ℝ} (hq : IsSupOf L q) {R M ρ : ℝ} (hρ : 0 < ρ) (hf : ∀ y, p y < R → AnalyticAt ℂ f y)
    (hb : ∀ y, p y < R → q (f y) ≤ M) (n : ℕ) (y : E) (hy : p y + n * ρ < R) (v : Fin n → E) (k : ι) :
    ‖L k (iteratedFDeriv ℂ n f y v)‖ ≤ M / ρ ^ n * ∏ i, p (v i) := by
  have hε : ∀ ε : ℝ, 0 < ε → ‖L k (iteratedFDeriv ℂ n f y v)‖ ≤ M / ρ ^ n * ∏ i, (p (v i) + ε) := fun ε hε => by
    have hc : ∀ i, 0 < p (v i) + ε := fun i => by linarith only [hpnn (v i), hε]
    have hw : ∀ i, p ((((p (v i) + ε)⁻¹ : ℝ) : ℂ) • v i) ≤ 1 := fun i => by
      have h := hp 0 (v i) ((((p (v i) + ε)⁻¹ : ℝ) : ℂ))
      rw [zero_add, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hc i).le)] at h
      have h2 : (p (v i) + ε)⁻¹ * p (v i) ≤ 1 := by
        rw [inv_mul_le_iff₀ (hc i)]; linarith only [hε]
      linarith only [h, h2, hp0]
    have hb' := cauchy_iter L f p hp hq hρ hf hb n y hy _ hw k
    rw [ContinuousMultilinearMap.map_smul_univ, map_smul, norm_smul, norm_prod] at hb'
    have hprod : ∏ i, ‖(((p (v i) + ε)⁻¹ : ℝ) : ℂ)‖ = (∏ i, (p (v i) + ε))⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun i _ => by
        rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hc i).le)]
    rw [hprod] at hb'
    have hpos : 0 < ∏ i, (p (v i) + ε) := Finset.prod_pos fun i _ => hc i
    rw [inv_mul_le_iff₀ hpos] at hb'
    linarith only [hb']
  have hcont : Continuous fun ε : ℝ => M / ρ ^ n * ∏ i, (p (v i) + ε) :=
    continuous_const.mul (continuous_finsetProd (f := fun i (ε : ℝ) => p (v i) + ε) Finset.univ
      fun i _ => continuous_const.add continuous_id)
  have ht := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simp only [add_zero] at ht
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun ε hε0 => hε ε hε0)

end RetainedSmallField
end CoreLean

end
