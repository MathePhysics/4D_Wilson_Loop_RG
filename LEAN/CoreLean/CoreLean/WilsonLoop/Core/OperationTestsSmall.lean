module

public import CoreLean.WilsonLoop.Core.AdmissibleDepthBound
public import CoreLean.WilsonLoop.Core.LabelDataReal

/-!
# The size of the fields of a component at small couplings

`lem:operation-tests` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) applies
`lem:label-data-real` to the fields of a component at which the tests of the operation do not
vanish. Their size (`Label.labelDataSize`) contains the sum `∑_{h ≤ j < n} δ'_j` over the stages.
It is small for small couplings although the number `N` of the stages is not bounded: `N` is at most
a power of `log ĝ_n⁻²` (`lem:component-sizes`(iv)), and the coupling beats every such power.

## Main statements

* `CoreLean.WilsonLoop.AdmissibleConstants.eventually_sum_opThreshold_le`: `∑_{h ≤ j < n} δ'_j` is
  small.
* `CoreLean.WilsonLoop.AdmissibleConstants.exists_labelDataSize_le`: the size is small.

## References

* Core, `lem:operation-tests` (its proof), `lem:label-data-real`, `lem:component-sizes`(iv),
  `def:admissible`.
-/

@[expose] public section

open Filter

open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop.AdmissibleConstants

variable (a : AdmissibleConstants)

/-- **The thresholds `δ'_j` of the stages are summable at small couplings** (Core,
`lem:operation-tests`, `lem:component-sizes`(iv)): for `c > 0` the bound `∑_{h ≤ j < n} δ'_j ≤ c`
holds at every order `n` of every admissible system with a small last coupling, for the old order
`h = n - N(n)`.  Each term is at most `c/N(n)`, as `N(n) ≤ log ĝ_n⁻² ≤ log ĝ_j⁻²`. -/
theorem eventually_sum_opThreshold_le {L : ℕ} (hL : 1 < L) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → ∀ n ≤ S.k,
        ∑ j ∈ Finset.Ico (n - S.depth a ĝ n) n, a.opThreshold ĝ j ≤ c := by
  filter_upwards [a.eventually_mul_depth_le_rpow hL 1 one_pos,
    a.eventually_forall_ref (((tendsto_couplingThreshold a.A₁ (a.p₁ + 1)).eventually
      (ge_mem_nhds hc)).and (eventually_mem_set.2 (Ioo_mem_nhdsGT zero_lt_one)))]
    with γ hN hδ S ĝ h hg hSL n hn
  have hN := hN h hg hSL n hn
  rw [one_mul, Real.rpow_one] at hN
  have key (j : ℕ) (hj : j ∈ Finset.Ico (n - S.depth a ĝ n) n) :
      (S.depth a ĝ n : ℝ) * a.opThreshold ĝ j ≤ c := by
    have hjn := (Finset.mem_Ico.1 hj).2.le
    obtain ⟨h₁, h₂⟩ := hδ h hg j (hjn.trans hn)
    have hx := Real.log_zpow_neg_two_pos h₂.1 h₂.2
    refine (mul_le_mul_of_nonneg_right (hN.trans (h.log_ref_anti hjn hn))
      (couplingThreshold_nonneg a.A₁_pos.le h₂.1.le hx.le)).trans (le_trans (le_of_eq ?_) h₁)
    rw [couplingThreshold, couplingThreshold, Real.rpow_add_one hx.ne']
    ring
  rcases Nat.eq_zero_or_pos (S.depth a ĝ n) with h0 | h0
  · simpa [h0] using hc.le
  have h0' : (0 : ℝ) < S.depth a ĝ n := by exact_mod_cast h0
  refine (Finset.sum_le_card_nsmul _ _ (c / S.depth a ĝ n)
    fun j hj ↦ (le_div_iff₀' h0').2 (key j hj)).trans ?_
  rw [Nat.card_Ico, nsmul_eq_mul]
  calc ((n - (n - S.depth a ĝ n) : ℕ) : ℝ) * (c / S.depth a ĝ n)
      ≤ S.depth a ĝ n * (c / S.depth a ĝ n) := by
        gcongr
        omega
    _ = c := mul_div_cancel₀ _ h0'.ne'

/-- **The size of the fields of a component is small at small couplings** (Core, the proof of
`lem:operation-tests`, with `lem:label-data-real`): for the block size `M`, the constant `a_⋆`, a
rate `δ > 0`, a number `B` and a bound `c > 0` there is `γ₀ > 0`, such that the following holds for
every admissible system with `ĝ_k ≤ γ₀`, at every order `n`, for the operation with the thresholds
and the depth of `def:admissible`: `δ'_j ≤ c` for `j ≤ n`, and the size `labelDataSize` at `B ε_n`
is at most `c`. -/
theorem exists_labelDataSize_le {L : ℕ} (hL : 1 < L) (M : ℕ) {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c)
    (aStar B : ℝ) :
    ∃ γ₀ > (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → S.L = L → S.M = M →
      ĝ S.k ≤ γ₀ → ∀ P : ROperationParams, P.aStar = aStar → ∀ n ≤ S.k,
        P.oldOrder n < n → P.depth = S.depth a ĝ n → (∀ i ≤ n, P.δ' i = a.opThreshold ĝ i) →
        (∀ j ≤ n, P.δ' j ≤ c) ∧ Label.labelDataSize S.toCubeSystem P n δ (B * S.ε n) ≤ c := by
  have hr : 1 < a.r := one_lt_two.trans_le a.two_le_r
  have hc4 : 0 < c / 4 := by positivity
  have hthr (A₀ p q : ℝ) : ∀ᶠ g in 𝓝[>] (0 : ℝ), q * couplingThreshold A₀ p g ≤ c / 4 := by
    have := (tendsto_couplingThreshold A₀ p).const_mul q
    rw [mul_zero] at this
    exact this.eventually (ge_mem_nhds hc4)
  obtain ⟨γ₀, hγ₀, hsum, h⟩ := (eventually_mem_nhdsWithin.and
    ((a.eventually_sum_opThreshold_le hL hc4).and (a.eventually_forall_ref
      (((hthr a.A₁ a.p₁ 1).and (hthr a.A₀ a.p₀ ((M : ℝ) ^ 7 * B))).and
        ((hthr 1 0 1).and
          (eventually_mul_exp_le_couplingThreshold aStar 0 one_pos hδ hr)))))).exists
  refine ⟨γ₀, hγ₀, fun S ĝ hS hSL hSM hg P hPa n hn hold hN hδ' ↦ ?_⟩
  obtain ⟨⟨-, h₄⟩, -⟩ := h hS hg n hn
  have hthr' (j : ℕ) (hj : j ≤ n) : P.δ' j ≤ c / 4 := by
    rw [hδ' j hj, opThreshold]
    linarith [(h hS hg j (hj.trans hn)).1.1]
  refine ⟨fun j hj ↦ (hthr' j hj).trans (by linarith), ?_⟩
  have h₄' : (S.M : ℝ) ^ 7 * (B * S.ε n) ≤ c / 4 := by
    rw [hS.ε_eq n hn, hSM]
    linarith
  have h₅ : P.aStar * Real.exp (-(δ * (S.L * S.M * S.R (P.oldOrder n + 1)))) ≤ c / 4 := by
    have hi := (Nat.succ_le_of_lt hold).trans hn
    obtain ⟨-, h₅, h₆⟩ := h hS hg _ hi
    rw [hPa]
    refine (h₆ _ ((hS.log_rpow_le_R hi).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) ?_))).trans
      (by linarith)
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (mul_ne_zero S.L_pos.ne' (pow_pos S.L_pos _).ne')
  have h₆ : ∑ j ∈ Finset.Ico (P.oldOrder n) n, P.δ' j ≤ c / 4 := by
    rw [OperationParams.oldOrder, hN]
    exact (Finset.sum_congr rfl fun j hj ↦ hδ' j (Finset.mem_Ico.1 hj).2.le).trans_le
      (hsum hS hg hSL n hn)
  rw [Label.labelDataSize]
  linarith [hthr' n le_rfl]

end CoreLean.WilsonLoop.AdmissibleConstants
