module

public import CoreLean.WilsonLoop.Core.LabelDataReal
public import CoreLean.WilsonLoop.Core.WilsonTermsSmall

/-!
# The bound `η_c` of the local Wilson part at a complex pair — `prop:wilson-local-complex`

The change of the local Wilson part of a treated component between the averages `V` and `e^{i𝔠}V` is
bounded in the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) by the number `η_c`.  It is a sum of
four terms: the change near the old region, the terms with the change of the coupling, the part of
the order at least two in the fields, and a number `ω'` which is smaller than every power of the
coupling and is explicit here.

## Main definitions

* `CoreLean.WilsonLoop.wilsonOldPlaquetteBound`: the number `β_h`.
* `CoreLean.WilsonLoop.pairMoveBound`: the number `b_0 = K_⋄^{N+1}(1 + C₂₄M⁷)r_⋄`.
* `CoreLean.WilsonLoop.wilsonComplexBound`: the number `η_c`.

## Main statements

In the namespace `CoreLean.WilsonLoop.AdmissibleConstants`:

* `eventually_R_oldOrder_succ_le_mul`: `R_{h+1} ≤ L R_n` at small couplings.
* `exists_wilsonComplexBound_le`: `η_c` is small at small couplings (`sorry`).

## References

* Core, `prop:wilson-local-complex`, `lem:label-data-complex`, `cor:label-data-orders`,
  `lem:component-sizes`, `def:admissible`, `eq:chain-exponents`.
-/

@[expose] public section

open Filter

open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The number `η_c` -/

/-- **The number `β_h`** (Core, `prop:wilson-local-complex`):
`(1 + κ_s)ε_h + C(ϑL^{-N} + δ'_n + ∑_{h ≤ j < n} δ'_j)`, `ϑ = C₂₄M⁷ε`. -/
def wilsonOldPlaquetteBound (C : CubeSystem) (P : ROperationParams) (n : ℕ)
    (C₀ C₂₄ κs εh ε : ℝ) : ℝ :=
  (1 + κs) * εh + C₀ * (C₂₄ * (C.M : ℝ) ^ 7 * ε * ((C.L : ℝ) ^ P.depth)⁻¹ + P.δ' n +
    ∑ j ∈ Finset.Ico (P.oldOrder n) n, P.δ' j)

/-- **The number `K_⋄^{N+1}(1 + C₂₄M⁷)r_⋄`** (Core, `lem:label-data-complex`, the bound `b_0`); the
number `ρ_⋄` of `cor:label-data-orders` is `2L²B₆` times it. -/
def pairMoveBound (C : CubeSystem) (P : OperationParams) (C₂₄ Kc rd : ℝ) : ℝ :=
  Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rd)

/-- **The number `η_c` of `prop:wilson-local-complex`** (Core), for the coupling `g = g_n`, the
threshold `εh = ε_h` of the order `h = n - N`, the bound `β = β_max` of the decrements, the bound
`ε` of the plaquettes of `V`, the radius `rd = r_⋄` and the bound `ρ = ρ_c` of `𝔠`. -/
def wilsonComplexBound (C : CubeSystem) (P : ROperationParams) (n : ℕ)
    (C₀ δ C₂₄ Kc κs g εh β ε rd ρ : ℝ) : ℝ :=
  C₀ * (g ^ 2)⁻¹ * (C.L * C.M * C.R (P.oldOrder n + 1)) ^ 4 *
      ((wilsonOldPlaquetteBound C P n C₀ C₂₄ κs εh ε +
          C₂₄ * (C.M : ℝ) ^ 7 * ρ * ((C.L : ℝ) ^ P.depth)⁻¹) *
          (C₂₄ * (C.M : ℝ) ^ 7 * ρ * ((C.L : ℝ) ^ P.depth)⁻¹) +
        P.δ' n * (C₂₄ * (C.M : ℝ) ^ 7 * ε + C₂₄ * (C.M : ℝ) ^ 7 * ρ) *
          ((C.L : ℝ) ^ P.depth)⁻¹) +
    C₀ * (P.depth + 1) * β * (C.L * C.M * C.R n) ^ 4 * P.depth *
      (Label.labelDataSize C P n δ ε + pairMoveBound C P.toOperationParams C₂₄ Kc rd) *
      (Label.labelDataSize C P n δ ε + pairMoveBound C P.toOperationParams C₂₄ Kc rd + P.δ' n) +
    C₀ * (C.L * C.M * C.R n) ^ 4 * P.depth * Kc ^ (2 * P.depth + 2) * (C.M : ℝ) ^ 14 *
      (g ^ 2)⁻¹ * P.δ' n ^ 2 * ρ / rd +
    C₀ * (P.depth + 1) * (g ^ 2)⁻¹ * (C.L * C.M * C.R (P.oldOrder n + 1)) ^ 4 *
      Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1))))

/-! ### `R_{h+1} ≤ L R_n` -/

/-- **`R_{h+1} ≤ L R_n`** for the old order `h = n - N(n) < n` at small couplings (Core,
`cor:label-data-orders`(iii), "`R_j ≤ LR_n` by rounding the radii to powers of `L`";
`lem:component-sizes`(i)). -/
theorem AdmissibleConstants.eventually_R_oldOrder_succ_le_mul (a : AdmissibleConstants) {L : ℕ}
    (hL : 1 < L) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → ∀ n ≤ S.k, n - S.depth a ĝ n < n →
        S.R (n - S.depth a ĝ n + 1) ≤ S.L * S.R n := by
  have hr : 0 < a.r := two_pos.trans_le a.two_le_r
  have hL' : (1 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨η, hη⟩ : ∃ η, η = (L : ℝ) ^ a.r⁻¹ - 1 := ⟨_, rfl⟩
  have hη₀ : 0 < η := hη ▸ sub_pos.2 (Real.one_lt_rpow hL' (inv_pos.2 hr))
  have hηr : (1 + η) ^ a.r = L := by
    rw [hη, add_sub_cancel, ← Real.rpow_mul (by linarith), inv_mul_cancel₀ hr.ne', Real.rpow_one]
  filter_upwards [a.eventually_mul_depth_le_rpow hL (2 / η) one_pos,
    a.eventually_forall_log_ref (eventually_ge_atTop 1)] with γ hN hx S ĝ h hg hSL n hn hold
  have hN := hN h hg hSL n hn
  have hx := hx h hg n hn
  rw [Real.rpow_one, div_mul_eq_mul_div, div_le_iff₀ hη₀] at hN
  obtain ⟨l, hl⟩ : ∃ l, l = n - S.depth a ĝ n + 1 := ⟨_, rfl⟩
  have hln : l ≤ n := by omega
  rw [← hl]
  have hlog : Real.log (ĝ l ^ (-2 : ℤ)) ≤ (1 + η) * Real.log (ĝ n ^ (-2 : ℤ)) := by
    obtain rfl | hlt := hln.eq_or_lt
    · nlinarith
    · have h₁ := h.log_ref_le_add hlt hn
      have h₂ : (0 : ℝ) < (n - l : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hlt
      have h₃ := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * (n - l : ℕ))
      have h₄ : ((n - l : ℕ) : ℝ) ≤ S.depth a ĝ n := by
        exact_mod_cast (by omega : n - l ≤ S.depth a ĝ n)
      linarith
  have hR : (S.R n : ℝ) = (S.L : ℝ) ^ S.eR n := by simp [CubeSystem.R]
  have key : (S.R l : ℝ) ≤ (S.L : ℝ) ^ (S.eR n + 1) := by
    refine h.R_le_pow (hln.trans hn) ?_
    calc Real.log (ĝ l ^ (-2 : ℤ)) ^ a.r ≤ ((1 + η) * Real.log (ĝ n ^ (-2 : ℤ))) ^ a.r := by
          have := hx.trans (h.log_ref_anti hln hn)
          gcongr
      _ = S.L * Real.log (ĝ n ^ (-2 : ℤ)) ^ a.r := by
          rw [Real.mul_rpow (by linarith) (by linarith), hηr, hSL]
      _ ≤ S.L * S.R n := by gcongr; exact h.log_rpow_le_R hn
      _ = _ := by rw [hR, pow_succ']
  rw [pow_succ', ← hR] at key
  exact_mod_cast key

/-! ### The limit -/

/-- **`η_c` tends to zero with `γ`** (Core, `prop:wilson-local-complex`, the last clause and "The
size of `η_c`").  For constants `a` of an admissible system, `L`, `M`, `a_⋆`, constants `C₀`, `δ`,
`C₂₄`, `K_⋄` of `η_c`, numbers `A`, `b` and a bound `η > 0` there is `γ₀ > 0`, such that `η_c ≤ η`
at every order of every admissible system with `ĝ_k ≤ γ₀`, for `ε ≤ A α_{0,n}`, `ρ_c ≤ A α_{1,n}`
and decrements of at most `b`.

The proposition allows every `ε ≤ r_⋄` and `ρ_c ≤ ¼r_⋄`, and at these the first and the third term
do not tend to zero.  The Core estimates `η_c` at the sizes of the pairs: "By the depth of
Definition (admissible), `L^{-N} ≤ ℓ_n^{-(p₀+q₁+7r+1)}`, so that the first term of `η_c` is at most
`C M^{14} ℓ_n^{p₀+q₁+4r+2} L^{-N} ≤ C M^{14} ℓ_n^{-3r+1}`, `ε_h`, `δ'_j`, and `ρ_c` being `ĝ` times
powers of the logarithm; the second carries no factor `g_n^{-2}` and is `ĝ_n` times a power of
`ℓ_n`; and the third is `ĝ_n^{1/2}` times a power of `ℓ_n`, `K_⋄^{N+1}` being a power of `ℓ_n`."
The radii `α_{0,n}`, `α_{1,n}` are these sizes.  The conditions `0 ≤ p₀` and `0 ≤ q₀ ≤ q₁` are those
of `eq:chain-exponents` which the estimate uses.

`sorry`: open, issue #339. -/
theorem AdmissibleConstants.exists_wilsonComplexBound_le (a : AdmissibleConstants)
    (hp₀ : 0 ≤ a.p₀) (hq₀ : 0 ≤ a.q₀) (hq : a.q₀ ≤ a.q₁) {L : ℕ} (hL : 1 < L) (M : ℕ)
    {C₀ δ C₂₄ Kc : ℝ} (hC₀ : 0 ≤ C₀) (hδ : 0 < δ) (hC₂₄ : 0 ≤ C₂₄) (hKc : 1 ≤ Kc) (aStar : ℝ)
    {A b η : ℝ} (hA : 0 ≤ A) (hη : 0 < η) :
    ∃ γ₀ > (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → S.L = L → S.M = M →
      ĝ S.k ≤ γ₀ → ∀ P : ROperationParams, P.aStar = aStar → ∀ n ≤ S.k,
      P.oldOrder n < n → P.depth = S.depth a ĝ n →
      (∀ j, P.oldOrder n ≤ j → j ≤ n → P.δ' j = a.opThreshold ĝ j) →
      ∀ {β ε ρ : ℝ}, 0 ≤ β → β ≤ b → 0 ≤ ε → ε ≤ A * S.α₀ n → 0 ≤ ρ → ρ ≤ A * S.α₁ n →
      wilsonComplexBound S.toCubeSystem P n C₀ δ C₂₄ Kc S.κs (S.coupling n) (S.ε (P.oldOrder n))
        β ε √(ĝ n) ρ ≤ η := by
  sorry

end CoreLean.WilsonLoop
