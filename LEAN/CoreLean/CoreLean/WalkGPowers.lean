/-
The powers of `R_G` and the series `Σ_R` (BALABAN_CORE.tex, the proof of `thm:walks`, the step "the series": "By
Lemma~\ref{lem:composition}, `Rⁿ` has the block bound `(c_Σ^{n-1}b_Rⁿ, 0, 2^{-12}δ)`, and `c_Σb_R ≤ ½` … So `Σ_R`
converges … and `Σ_R - I` and its transpose have the block bound `(2b_R, 0, 2^{-12}δ)` … For `J` supported in `Δ(y')`
the block norms of `Σ_RJ` are at most `2e^{-2^{-12}δd(y'', y')}‖J‖_∞`"), in abstract form, with block norms `nrm`:

* `KB`: the kernel bound `[Tf]_y ≤ bΣ_{y'}e^{-δd(y, y')}[f]_{y'}`;
* `KB_pow`: `R^{n+1}` has `(cⁿb^{n+1}, δ/2)` if `R` has `(b, δ)` and `Σ_z e^{-(δ/2)d(y, z)} ≤ c` (half of each exponential
  gives `e^{-(δ/2)d(y, y')}` by the triangle inequality, the other half is summed);
* `KB_series`: `Σ_{n≥0}R^{n+1} = Σ_R - I` has `(2b, δ/2)` when `cb ≤ ½`, for continuous and subadditive block norms;
-/
module

public import CoreLean.WalkGRemainder

@[expose] public section

open Finset

noncomputable section

namespace CoreLean
namespace WalkGSeries

section Powers

variable {β : Type*} [Fintype β] {V : Type*}

/-- The kernel bound `[Tf]_y ≤ bΣ_{y'}e^{-δd(y, y')}[f]_{y'}`. -/
def KB (nrm : V → β → ℝ) (d : β → β → ℝ) (T : V → V) (b δ : ℝ) : Prop :=
  ∀ f y, nrm (T f) y ≤ b * ∑ y', Real.exp (-(δ * d y y')) * nrm f y'

variable {nrm : V → β → ℝ} {d : β → β → ℝ}

/-- `Σ_z e^{-δd(y, z)}e^{-(δ/2)d(z, y')} ≤ ce^{-(δ/2)d(y, y')}`. -/
lemma chain_two (hd : ∀ y y', 0 ≤ d y y') (htri : ∀ y z y', d y y' ≤ d y z + d z y') {δ c : ℝ} (hδ : 0 ≤ δ)
    (hsum : ∀ y, ∑ z, Real.exp (-(δ / 2 * d y z)) ≤ c) (y y' : β) :
    ∑ z, Real.exp (-(δ * d y z)) * Real.exp (-(δ / 2 * d z y')) ≤ c * Real.exp (-(δ / 2 * d y y')) := by
  calc ∑ z, Real.exp (-(δ * d y z)) * Real.exp (-(δ / 2 * d z y'))
      ≤ ∑ z, Real.exp (-(δ / 2 * d y z)) * Real.exp (-(δ / 2 * d y y')) := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h1 := htri y z y'
        have h2 := hd y z
        nlinarith
    _ = (∑ z, Real.exp (-(δ / 2 * d y z))) * Real.exp (-(δ / 2 * d y y')) := by rw [Finset.sum_mul]
    _ ≤ c * Real.exp (-(δ / 2 * d y y')) := mul_le_mul_of_nonneg_right (hsum y) (Real.exp_pos _).le

variable [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- **The powers**: `R^{n+1}` has the kernel bound `(cⁿb^{n+1}, δ/2)`. -/
theorem KB_pow (hn : ∀ f y, 0 ≤ nrm f y) (hd : ∀ y y', 0 ≤ d y y') (htri : ∀ y z y', d y y' ≤ d y z + d z y')
    {δ b c : ℝ} (hδ : 0 ≤ δ) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : ∀ y, ∑ z, Real.exp (-(δ / 2 * d y z)) ≤ c)
    (R : V →L[ℂ] V) (hR : KB nrm d R b δ) (n : ℕ) : KB nrm d ⇑(R ^ (n + 1)) (c ^ n * b ^ (n + 1)) (δ / 2) := by
  induction n with
  | zero =>
    intro f y
    simp only [zero_add, pow_one, pow_zero, one_mul]
    refine (hR f y).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y' _ => ?_) hb)
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (hn _ _)
    have := hd y y'
    nlinarith
  | succ n ih =>
    intro f y
    rw [pow_succ', ContinuousLinearMap.mul_apply]
    set X := fun y' => Real.exp (-(δ / 2 * d y y')) * nrm f y'
    calc nrm (R ((R ^ (n + 1)) f)) y ≤ b * ∑ z, Real.exp (-(δ * d y z)) * nrm ((R ^ (n + 1)) f) z := hR _ y
      _ ≤ b * ∑ z, Real.exp (-(δ * d y z)) *
            (c ^ n * b ^ (n + 1) * ∑ y', Real.exp (-(δ / 2 * d z y')) * nrm f y') :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left (ih f z) (Real.exp_pos _).le) hb
      _ = c ^ n * b ^ (n + 2) * ∑ y', (∑ z, Real.exp (-(δ * d y z)) * Real.exp (-(δ / 2 * d z y'))) * nrm f y' := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun z _ => ?_
          ring
      _ ≤ c ^ n * b ^ (n + 2) * ∑ y', c * Real.exp (-(δ / 2 * d y y')) * nrm f y' :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y' _ =>
            mul_le_mul_of_nonneg_right (chain_two hd htri hδ hsum y y') (hn _ _)) (by positivity)
      _ = c ^ (n + 1) * b ^ (n + 1 + 1) * ∑ y', Real.exp (-(δ / 2 * d y y')) * nrm f y' := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y' _ => ?_
          ring

/-- **The series** `Σ_R - I = Σ_{n≥0}R^{n+1}` has the kernel bound `(2b, δ/2)` when `cb ≤ ½`, for continuous and
subadditive block norms. -/
theorem KB_series (hn : ∀ f y, 0 ≤ nrm f y) (hd : ∀ y y', 0 ≤ d y y') (htri : ∀ y z y', d y y' ≤ d y z + d z y')
    (hcont : ∀ y, Continuous fun f => nrm f y) (hsub : ∀ (s : Finset ℕ) (g : ℕ → V) y, nrm (∑ n ∈ s, g n) y ≤
      ∑ n ∈ s, nrm (g n) y)
    {δ b c : ℝ} (hδ : 0 ≤ δ) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : ∀ y, ∑ z, Real.exp (-(δ / 2 * d y z)) ≤ c)
    (hcb : c * b ≤ 1 / 2) (R : V →L[ℂ] V) (hR : KB nrm d R b δ) (hs : Summable fun n : ℕ => R ^ (n + 1)) :
    KB nrm d ⇑(∑' n : ℕ, R ^ (n + 1)) (2 * b) (δ / 2) := by
  intro f y
  set X := ∑ y', Real.exp (-(δ / 2 * d y y')) * nrm f y' with hXd
  have hX : 0 ≤ X := Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (hn _ _)
  clear_value X
  have hpart : ∀ K, nrm (∑ n ∈ Finset.range K, (R ^ (n + 1)) f) y ≤ 2 * b * X := fun K => by
    refine (hsub _ _ y).trans ?_
    calc ∑ n ∈ Finset.range K, nrm ((R ^ (n + 1)) f) y ≤ ∑ n ∈ Finset.range K, c ^ n * b ^ (n + 1) * X :=
          Finset.sum_le_sum fun n _ => (KB_pow hn hd htri hδ hb hc hsum R hR n f y).trans_eq (by rw [hXd])
      _ = b * (∑ n ∈ Finset.range K, (c * b) ^ n) * X := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun n _ => ?_
          ring
      _ ≤ b * 2 * X := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hb) hX
          exact (Finset.sum_le_sum fun n _ => pow_le_pow_left₀ (by positivity) hcb n).trans
            (sum_geometric_two_le K)
      _ = 2 * b * X := by ring
  have ht : Filter.Tendsto (fun K => ∑ n ∈ Finset.range K, (R ^ (n + 1)) f) Filter.atTop
      (nhds ((∑' n : ℕ, R ^ (n + 1)) f)) := by
    have h1 := (hs.hasSum.mapL (ContinuousLinearMap.apply ℂ V f)).tendsto_sum_nat
    simpa using h1
  exact le_of_tendsto ((hcont y).tendsto _ |>.comp ht) (Filter.Eventually.of_forall hpart)

end Powers

end WalkGSeries
end CoreLean

end
