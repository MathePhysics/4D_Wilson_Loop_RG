module

public import CoreLean.WilsonLoop.Core.LastTestsConditions

/-!
# The radii of the spaces of pairs are small for small couplings

Core `prop:box-denominator` ("The extension") applies `prop:box-general` to outer fields with
plaquettes of the order `α_{0,n}`, moved by exponents of the order `α_{1,n}`, and uses that
"`B₈ M^{16} ε'`, `M⁵ R_n ε'` [are] small for small couplings", `ε' ≥ C α_{1,n}`.  By
`def:parameters` the radii are `α_{i,n} = C^α_i ĝ_n (log ĝ_n⁻²)^{q_i}`, and `R_n` is at most
`L (log ĝ_n⁻²)^r`.  So every multiple of `R_n (α_{0,n} + α_{1,n})` tends to zero with the
coupling.  All conditions of the extension on the radii follow from this one bound, with the
factor chosen after `M`.

## Main statements

* `CoreLean.WilsonLoop.AdmissibleConstants.exists_pairRadius_bound`: the bound at every order of
  every admissible system with a small last coupling.

## References

* Core, `def:parameters`, `def:admissible`, `lem:last-tests-conditions`, `prop:box-denominator`
  ("The extension").
-/

@[expose] public section

open Filter

open scoped Topology

namespace CoreLean.WilsonLoop

/-- **The radii of the spaces of pairs are small for small couplings** (Core, `def:parameters`; used
in `prop:box-denominator`, "The extension"): for all `D ≥ 0` and `e > 0` there is `γ₀ > 0` such that
`D R_n (α_{0,n} + α_{1,n}) ≤ e` at every order `n` of every admissible system with the scale factor
`L` and `ĝ_k ≤ γ₀`.  `D` may depend on the block size `M`. -/
theorem AdmissibleConstants.exists_pairRadius_bound (a : AdmissibleConstants) (L : ℕ) {D e : ℝ}
    (hD : 0 ≤ D) (he : 0 < e) :
    ∃ γ₀ > (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → S.L = L →
      ĝ S.k ≤ γ₀ → ∀ n ≤ S.k, D * S.R n * (S.α₀ n + S.α₁ n) ≤ e := by
  have hlog := (Real.tendsto_log_zpow_nhdsGT_zero_atTop (n := -2) (by norm_num)).eventually
    ((tendsto_rpow_atTop (two_pos.trans_le a.two_le_r)).eventually_ge_atTop 1)
  obtain ⟨γ₀, hγ₀, h⟩ := (eventually_mem_nhdsWithin.and (a.eventually_forall_ref (hlog.and
    ((eventually_mul_R_mul_couplingThreshold_le L a.r a.q₀ hD a.Cα₀_pos.le (half_pos he)).and
      (eventually_mul_R_mul_couplingThreshold_le L a.r a.q₁ hD a.Cα₁_pos.le
        (half_pos he)))))).exists
  refine ⟨γ₀, hγ₀, fun S ĝ hS hL hg n hn ↦ ?_⟩
  obtain ⟨hx, h₀, h₁⟩ := h hS hg n hn
  have hR := hS.R_le_mul_log_rpow hn hx
  rw [hL] at hR
  rw [mul_add, hS.α₀_eq n hn, hS.α₁_eq n hn]
  linarith [h₀ _ hR, h₁ _ hR]

end CoreLean.WilsonLoop
