module

public import CoreLean.WilsonLoop.Cluster.Expansion

/-!
# The occurrences of the clusters of a hard-core gas

In the expansion `exp (Σ_Γ Φ(Γ)) = Π_Γ Σ_{n ≥ 0} Φ(Γ)ⁿ / n!` of the exponential of the cluster
expansion, a cluster `Γ` *occurs* `n ≥ 1` times with the weight `Φ(Γ)ⁿ / n!`.  [WL] (`sec:count`,
the occurrence vertices `(Γ, n)`; `prop:rooted-sums`(iii)) bounds the sums of `|Φ(Γ)|ⁿ / n!` over
the occurrences of the clusters which meet a set `N` of polymers, with weights `e^{d(Γ)}`, by the
rooted bound of Kotecký and Preiss (`HardCoreGas.tsum_norm_clusterWeight_mul_exp_le`): if
`|Φ(Γ)| ≤ X` on these clusters, `Σ_{n ≥ 1} |Φ(Γ)|ⁿ / n! ≤ e^X |Φ(Γ)|`.

## Main statements

* `ENNReal.tsum_indicator_pow_div_factorial_le`: `Σ_{n ≥ 1} xⁿ / n! ≤ x eˣ` for `x ≥ 0`.
* `HardCoreGas.norm_clusterWeight_mul_exp_le_of_mem`: a single cluster which contains a polymer
  `q` has `|Φ(Γ)| e^{d(Γ)} ≤ h̄(q) e^{a(q) + d(q)}`.
* `HardCoreGas.tsum_occurrence_le`: the occurrences of the clusters which meet `N` satisfy
  `Σ_{(Γ, n), n ≥ 1} (|Φ(Γ)|ⁿ / n!) e^{d(Γ)} ≤ e^X Σ_{q ∈ N} h̄(q) e^{a(q) + d(q)}`.

## References

* [WL] `Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:count`,
  `prop:rooted-sums`(iii).
* [FV] S. Friedli, Y. Velenik, *Statistical Mechanics of Lattice Systems*, Theorem 5.4.
-/

@[expose] public section

open Finset

open scoped ENNReal Nat

noncomputable section

/-- **The exponential series without its constant term** is at most `x eˣ`:
`Σ_{n ≥ 1} xⁿ / n! ≤ x eˣ` for `x ≥ 0`, termwise from `xⁿ⁺¹ / (n + 1)! ≤ x · xⁿ / n!`. -/
theorem ENNReal.tsum_indicator_pow_div_factorial_le {x : ℝ} (hx : 0 ≤ x) :
    ∑' n : ℕ, {n : ℕ | 1 ≤ n}.indicator (fun n ↦ ENNReal.ofReal (x ^ n / n !)) n ≤
      ENNReal.ofReal (x * Real.exp x) := by
  refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
  rcases N with _ | N
  · simp
  rw [sum_range_succ', Set.indicator_of_notMem (by simp), add_zero]
  rw [sum_congr rfl fun i _ ↦
    Set.indicator_of_mem (show i + 1 ∈ {n : ℕ | 1 ≤ n} from Nat.le_add_left 1 i) _]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∑ i ∈ range N, x ^ (i + 1) / (i + 1)! ≤ ∑ i ∈ range N, x * (x ^ i / i !) := by
        refine sum_le_sum fun i _ ↦ ?_
        rw [pow_succ', Nat.factorial_succ, Nat.cast_mul, mul_div_assoc, div_mul_eq_div_div_swap]
        exact mul_le_mul_of_nonneg_left (div_le_self (by positivity)
          (by exact_mod_cast Nat.le_add_left 1 i)) hx
    _ = x * ∑ i ∈ range N, x ^ i / i ! := (mul_sum _ _ _).symm
    _ ≤ x * Real.exp x := mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hx N) hx

namespace CoreLean.WilsonLoop

namespace HardCoreGas

variable {Q : Type*} (G : HardCoreGas Q) {hbar d a : Q → ℝ}

/-- **A cluster which contains a polymer** `q` has `|Φ(Γ)| e^{d(Γ)} ≤ h̄(q) e^{a(q) + d(q)}`, under
the condition of Kotecký and Preiss with `|c| ≤ h̄`: the rooted bound
(`tsum_norm_clusterWeight_mul_exp_le`) at the set `{q}`. -/
theorem norm_clusterWeight_mul_exp_le_of_mem (hc : ∀ q, ‖G.activity q‖ ≤ hbar q)
    (hKP : G.KP (fun q => hbar q * Real.exp (d q)) a) {Γ : Multiset Q} {q : Q} (hq : q ∈ Γ) :
    ‖G.clusterWeight Γ‖ * Real.exp (Γ.map d).sum ≤ hbar q * Real.exp (a q + d q) := by
  have hN : Summable fun q' : ({q} : Set Q) => hbar q' * Real.exp (a q' + d q') :=
    Summable.of_finite
  have h := (G.summable_norm_clusterWeight_mul_exp hc hKP hN).le_tsum Γ
    fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) _
  rw [Set.indicator_of_mem (show Γ ∈ {Γ : Multiset Q | ∃ q' ∈ Γ, q' ∈ ({q} : Set Q)} from
    ⟨q, hq, Set.mem_singleton q⟩)] at h
  exact h.trans ((G.tsum_norm_clusterWeight_mul_exp_le hc hKP hN).trans_eq
    (tsum_singleton q fun q' ↦ hbar q' * Real.exp (a q' + d q')))

/-- **The occurrences of the clusters which meet a set of polymers** ([WL] `prop:rooted-sums`(iii),
its proof; [FV, Theorem 5.4]): let `|c| ≤ h̄`, let `h̄ e^d` and `a` satisfy the condition of
Kotecký and Preiss, and let `N` be a set of polymers with `Σ_{q ∈ N} h̄(q) e^{a(q) + d(q)} < ∞`
on whose clusters `|Φ(Γ)| ≤ X`.  Then the occurrences `(Γ, n)`, `n ≥ 1`, of the clusters `Γ` which
meet `N` satisfy
`Σ_{(Γ, n)} (|Φ(Γ)|ⁿ / n!) e^{d(Γ)} ≤ e^X Σ_{q ∈ N} h̄(q) e^{a(q) + d(q)}`,
with `d(Γ) = Σ_{q ∈ Γ} d(q)`. -/
theorem tsum_occurrence_le (hc : ∀ q, ‖G.activity q‖ ≤ hbar q)
    (hKP : G.KP (fun q => hbar q * Real.exp (d q)) a) {N : Set Q}
    (hN : Summable fun q : N => hbar q * Real.exp (a q + d q)) {X : ℝ}
    (hX : ∀ Γ : Multiset Q, (∃ q ∈ Γ, q ∈ N) → ‖G.clusterWeight Γ‖ ≤ X) :
    ∑' v : Multiset Q × ℕ, {v : Multiset Q × ℕ | (∃ q ∈ v.1, q ∈ N) ∧ 1 ≤ v.2}.indicator
      (fun v ↦ ENNReal.ofReal (‖G.clusterWeight v.1‖ ^ v.2 / v.2 !) *
        ENNReal.ofReal (Real.exp (v.1.map d).sum)) v ≤
      ENNReal.ofReal (Real.exp X * ∑' q : N, hbar q * Real.exp (a q + d q)) := by
  set S := {Γ : Multiset Q | ∃ q ∈ Γ, q ∈ N}
  set f : Multiset Q → ℝ := fun Γ ↦ ‖G.clusterWeight Γ‖ * Real.exp (Γ.map d).sum
  have hf0 : ∀ Γ, 0 ≤ S.indicator f Γ := Set.indicator_nonneg fun _ _ ↦ by positivity
  -- for a fixed cluster, the sum over its occurrences
  have key : ∀ Γ, ∑' n : ℕ, {v : Multiset Q × ℕ | v.1 ∈ S ∧ 1 ≤ v.2}.indicator
      (fun v ↦ ENNReal.ofReal (‖G.clusterWeight v.1‖ ^ v.2 / v.2 !) *
        ENNReal.ofReal (Real.exp (v.1.map d).sum)) (Γ, n) ≤
      ENNReal.ofReal (Real.exp X) * ENNReal.ofReal (S.indicator f Γ) := by
    intro Γ
    by_cases hΓ : Γ ∈ S
    swap
    · simp [Set.indicator_of_notMem, hΓ]
    have hn : ∀ n : ℕ, {v : Multiset Q × ℕ | v.1 ∈ S ∧ 1 ≤ v.2}.indicator
        (fun v ↦ ENNReal.ofReal (‖G.clusterWeight v.1‖ ^ v.2 / v.2 !) *
          ENNReal.ofReal (Real.exp (v.1.map d).sum)) (Γ, n) =
        {n : ℕ | 1 ≤ n}.indicator (fun n ↦ ENNReal.ofReal (‖G.clusterWeight Γ‖ ^ n / n !)) n *
          ENNReal.ofReal (Real.exp (Γ.map d).sum) := by
      intro n
      by_cases h1 : 1 ≤ n
      · rw [Set.indicator_of_mem (show (Γ, n) ∈ {v : Multiset Q × ℕ | v.1 ∈ S ∧ 1 ≤ v.2} from
          ⟨hΓ, h1⟩), Set.indicator_of_mem (show n ∈ {n : ℕ | 1 ≤ n} from h1)]
      · rw [Set.indicator_of_notMem (show (Γ, n) ∉ {v : Multiset Q × ℕ | v.1 ∈ S ∧ 1 ≤ v.2} from
          fun h ↦ h1 h.2), Set.indicator_of_notMem (show n ∉ {n : ℕ | 1 ≤ n} from h1), zero_mul]
    simp only [hn, ENNReal.tsum_mul_right, Set.indicator_of_mem hΓ, f]
    have hx := norm_nonneg (G.clusterWeight Γ)
    calc _ ≤ ENNReal.ofReal (‖G.clusterWeight Γ‖ * Real.exp ‖G.clusterWeight Γ‖) *
          ENNReal.ofReal (Real.exp (Γ.map d).sum) :=
          mul_le_mul_left (ENNReal.tsum_indicator_pow_div_factorial_le hx) _
      _ ≤ ENNReal.ofReal (Real.exp X * ‖G.clusterWeight Γ‖) *
          ENNReal.ofReal (Real.exp (Γ.map d).sum) := by
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hX Γ hΓ)) hx
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            mul_assoc]
  calc ∑' v : Multiset Q × ℕ, _ = ∑' (Γ : Multiset Q) (n : ℕ), _ := tsum_prod'
    _ ≤ ∑' Γ, ENNReal.ofReal (Real.exp X) * ENNReal.ofReal (S.indicator f Γ) :=
        tsum_le_tsum key
    _ = ENNReal.ofReal (Real.exp X) * ENNReal.ofReal (∑' Γ, S.indicator f Γ) := by
        rw [ENNReal.tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg hf0
          (G.summable_norm_clusterWeight_mul_exp hc hKP hN)]
    _ ≤ ENNReal.ofReal (Real.exp X) *
          ENNReal.ofReal (∑' q : N, hbar q * Real.exp (a q + d q)) := by
        gcongr
        exact G.tsum_norm_clusterWeight_mul_exp_le hc hKP hN
    _ = _ := (ENNReal.ofReal_mul (Real.exp_pos X).le).symm

end HardCoreGas

end CoreLean.WilsonLoop
