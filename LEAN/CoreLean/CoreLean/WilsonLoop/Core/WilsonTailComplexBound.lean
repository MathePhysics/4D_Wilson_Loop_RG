module

public import CoreLean.WilsonLoop.Core.CascadeFactor
public import CoreLean.WilsonLoop.Core.WilsonPartNumbers
public import CoreLean.WilsonLoop.Core.WilsonTermsSmall

/-!
# The right side of `lem:wilson-tail-complex` tends to zero with the coupling

The bound of the change of the tail of the Wilson part between two complex pairs has two terms.  The
first has the factor `g_n⁻²` and the exponentially small factor `e^{-δMR_n/32}` of the brackets, the
second the bound `β_max` of the decrements of `g⁻²` and the size `b₀` of the move of the
configurations.  With `r_⋄ = ĝ_n^{1/2}` both tend to zero with the coupling.

## Main definitions

* `CoreLean.WilsonLoop.wilsonTailComplexBound`: the right side of the lemma.

## Main statements

* `CoreLean.WilsonLoop.AdmissibleConstants.exists_wilsonTailComplexBound_le`: it tends to zero.
* `CoreLean.WilsonLoop.AdmissibleConstants.eventually_wilsonTail_couplings`: the conditions on the
  couplings of the bracket with the position-dependent coupling.

## References

* Core, `lem:wilson-tail-complex`, `lem:label-data-complex`, `def:admissible`.
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-- **The right side of `lem:wilson-tail-complex`** (Core), for the coupling `g = g_n`, the bound
`β = β_max` of the decrements, the number `𝒩 = 𝒩_𝖻` of the sites of `X^∼` outside `W_h` in the units
of their layers and the radius `rd = r_⋄`, with `b₀ = K_⋄^{N+1}(1 + C₂₄M⁷)r_⋄` (`labelMoveSize`):

`C N g_n⁻²(𝒩_𝖻 + (LMR_{h+1})⁴)(a_⋆ + b₀)² e^{-δMR_n/32} + C(N + 1)β_max 𝒩_𝖻 (a_⋆ + b₀)b₀`.

The Core has the rate `δ₂/8`, and `t_X` in the place of `a_⋆` in the second term. -/
def wilsonTailComplexBound (C : CubeSystem) (P : ROperationParams) (n : ℕ)
    (C₀ δ C₂₄ Kc g β 𝒩 rd : ℝ) : ℝ :=
  C₀ * P.depth * (g ^ 2)⁻¹ * (𝒩 + (C.L * C.M * C.R (P.oldOrder n + 1)) ^ 4) *
      (P.aStar + labelMoveSize C P.toOperationParams Kc C₂₄ rd) ^ 2 *
        Real.exp (-(δ * C.M * C.R n / 32)) +
    C₀ * (P.depth + 1) * β * 𝒩 * (P.aStar + labelMoveSize C P.toOperationParams Kc C₂₄ rd) *
      labelMoveSize C P.toOperationParams Kc C₂₄ rd

namespace AdmissibleConstants

/-- The two terms at one coupling, for `x = log ĝ_n⁻²`, `s = x^{4r}` and `e = e^{-x/8}`. -/
private theorem wilsonTailComplexBound_le {C : CubeSystem} {P : ROperationParams} {n : ℕ}
    {C₀ δ C₂₄ Kc g β b 𝒩 rd t x s e B Q : ℝ} (hC₀ : 0 ≤ C₀) (ht : 0 < t) (hg : t ≤ g)
    (hx : 1 ≤ x) (he : 0 < e) (he₁ : e ≤ 1) (hte : t ≤ e) (hN : (P.depth : ℝ) ≤ x)
    (hV : (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4 ≤ Q * s)
    (h𝒩₀ : 0 ≤ 𝒩) (h𝒩 : 𝒩 ≤ 3 * P.depth * (100 * (C.L * C.M * C.R (P.oldOrder n + 1))) ^ 4)
    (hexp : Real.exp (-(δ * C.M * C.R n / 32)) ≤ t ^ 3) (hβ : 0 ≤ β) (hβb : β ≤ b)
    (hm₀ : 0 ≤ labelMoveSize C P.toOperationParams Kc C₂₄ rd)
    (hm : labelMoveSize C P.toOperationParams Kc C₂₄ rd ≤ B * e) :
    wilsonTailComplexBound C P n C₀ δ C₂₄ Kc g β 𝒩 rd ≤
      (C₀ * (4 * 100 ^ 4 * Q) * (P.aStar + B) ^ 2 +
        2 * C₀ * b * (3 * 100 ^ 4 * Q) * (P.aStar + B) * B) * (x ^ 2 * s * e) := by
  have ha := P.aStar_pos.le
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left (hm₀.trans hm) he
  have hmB : labelMoveSize C P.toOperationParams Kc C₂₄ rd ≤ B :=
    hm.trans (mul_le_of_le_one_right hB he₁)
  have hQ : 0 ≤ Q * s := le_trans (by positivity) hV
  have h𝒩x : 𝒩 ≤ 3 * 100 ^ 4 * x * (Q * s) := by
    refine h𝒩.trans ?_
    rw [mul_pow]
    calc _ ≤ 3 * x * (100 ^ 4 * (Q * s)) := by gcongr
      _ = _ := by ring
  have hsum : 𝒩 + (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4 ≤ 4 * 100 ^ 4 * x * (Q * s) := by
    nlinarith [mul_le_mul_of_nonneg_right hx hQ]
  have hb : 0 ≤ b := hβ.trans hβb
  rw [wilsonTailComplexBound, add_mul]
  refine add_le_add ?_ ?_
  · calc _ ≤ C₀ * x * (t ^ 2)⁻¹ * (4 * 100 ^ 4 * x * (Q * s)) * (P.aStar + B) ^ 2 * t ^ 3 := by
          gcongr
      _ = C₀ * (4 * 100 ^ 4) * (Q * s) * (P.aStar + B) ^ 2 * x ^ 2 * t := by field_simp
      _ ≤ C₀ * (4 * 100 ^ 4) * (Q * s) * (P.aStar + B) ^ 2 * x ^ 2 * e := by gcongr
      _ = _ := by ring
  · calc _ ≤ C₀ * (x + x) * b * (3 * 100 ^ 4 * x * (Q * s)) * (P.aStar + B) * (B * e) := by
          gcongr
      _ = _ := by ring

/-- **The right side of `lem:wilson-tail-complex` tends to zero with `γ`** (Core, the last clause):
for constants `a` of an admissible system, `L`, `M`, `a_⋆`, constants `C₀`, `δ`, `C₂₄`, `K_⋄` of the
lemma, a bound `b` of the decrements and `η > 0` there is `γ₀ > 0`, such that the right side with
`r_⋄ = ĝ_n^{1/2}` is at most `η` at every order `n` of every admissible system with `ĝ_k ≤ γ₀`.

The number `𝒩_𝖻` has the bound `3N(100LMR_{h+1})⁴` of `Label.IsSmallOld.wilsonCount_bodyDomain_le`.
Then `N`, `R_{h+1}` and `𝒩_𝖻` are at most powers of `ℓ_n = log ĝ_n⁻²`, `e^{-δMR_n/32}` is smaller
than every power of `ĝ_n`, as `R_n ≥ ℓ_n^r` with `r ≥ 2`, and `b₀` is `ĝ_n^{1/2}` times a power of
`ℓ_n`.  The number `a_⋆` is fixed: the factor `b₀` alone makes the second term small. -/
theorem exists_wilsonTailComplexBound_le (a : AdmissibleConstants) {L : ℕ}
    (hL : 1 < L) (M : ℕ) {C₀ δ C₂₄ Kc : ℝ} (hC₀ : 0 ≤ C₀) (hδ : 0 < δ) (hC₂₄ : 0 ≤ C₂₄)
    (hKc : 1 ≤ Kc) (aStar b : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ γ₀ > (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → S.L = L → S.M = M →
      ĝ S.k ≤ γ₀ → ∀ P : ROperationParams, P.aStar = aStar → ∀ n ≤ S.k,
      P.oldOrder n < n → P.depth = S.depth a ĝ n →
      ∀ {β 𝒩 : ℝ}, 0 ≤ β → β ≤ b → 0 ≤ 𝒩 →
      𝒩 ≤ 3 * P.depth * (100 * (S.L * S.M * S.R (P.oldOrder n + 1))) ^ 4 →
      wilsonTailComplexBound S.toCubeSystem P n C₀ δ C₂₄ Kc (S.coupling n) β 𝒩 √(ĝ n) ≤ η := by
  have hr := a.two_le_r
  set B : ℝ := Kc * (1 + C₂₄ * (M : ℝ) ^ 7) with hB
  set Q : ℝ := (L * M * (2 ^ a.r * L)) ^ 4 with hQ
  have hlim : ∀ᶠ x : ℝ in atTop, (C₀ * (4 * 100 ^ 4 * Q) * (aStar + B) ^ 2 +
      2 * C₀ * b * (3 * 100 ^ 4 * Q) * (aStar + B) * B) *
        (x ^ (2 + 4 * a.r) * Real.exp (-(1 / 8) * x)) ≤ η := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 + 4 * a.r) (1 / 8)
      (by norm_num)).const_mul (C₀ * (4 * 100 ^ 4 * Q) * (aStar + B) ^ 2 +
        2 * C₀ * b * (3 * 100 ^ 4 * Q) * (aStar + B) * B)
    rw [mul_zero] at h
    exact h.eventually (ge_mem_nhds hη)
  obtain ⟨γ₀, hγ₀, hR, hN, hm, hx, he⟩ := (eventually_mem_nhdsWithin.and
    ((a.eventually_R_oldOrder_succ_le hL).and ((a.eventually_mul_depth_le_rpow hL 1 one_pos).and
      ((a.eventually_labelMoveSize_le hL hKc hC₂₄).and
        ((a.eventually_forall_log_ref ((eventually_ge_atTop 1).and hlim)).and
          (a.eventually_forall_ref (eventually_mul_exp_le_couplingThreshold 1 0 one_pos
            (by positivity : 0 < δ / 96) (one_lt_two.trans_le hr)))))))).exists
  refine ⟨γ₀, hγ₀, fun S ĝ hS hSL hSM hg P hPa n hn hold hdep β 𝒩 hβ hβb h𝒩₀ h𝒩 ↦ ?_⟩
  have hR := hR hS hg hSL n hn (by rwa [OperationParams.oldOrder, hdep] at hold)
  have hN := hN hS hg hSL n hn
  have hm := hm hS hg hSL n hn P.toOperationParams hdep
  obtain ⟨hx, hη'⟩ := hx hS hg n hn
  have he := he hS hg n hn (S.M * S.R n) ((hS.log_rpow_le_R hn).trans
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast (pow_pos S.L_pos _ : 0 < S.M))))
  have ht := hS.ref_pos hn
  rw [one_mul, Real.rpow_one, ← hdep] at hN
  rw [couplingThreshold, Real.rpow_zero, one_mul, one_mul, mul_one] at he
  rw [← hdep] at hR
  have hte := (Real.mul_self_sqrt ht.le).symm
  rw [sqrt_eq_exp_log_zpow ht, ← Real.exp_add] at hte
  set x := Real.log (ĝ n ^ (-2 : ℤ)) with hxdef
  have hx₀ : 0 < x := one_pos.trans_le hx
  refine (wilsonTailComplexBound_le (b := b) (t := ĝ n) (x := x) (s := (x ^ a.r) ^ 4)
    (e := Real.exp (-(1 / 8) * x)) (B := B) (Q := Q) hC₀ ht (hS.ref_le_coupling n hn) hx
    (Real.exp_pos _) (Real.exp_le_one_iff.2 (by linarith))
    (hte.trans_le (Real.exp_le_exp.2 (by linarith))) hN ?_ h𝒩₀ h𝒩 ?_
    hβ hβb ?_ (by rw [hB, ← hSM]; exact hm)).trans ?_
  · rw [hQ, ← mul_pow, ← hSM, ← hSL]
    calc _ ≤ ((S.L : ℝ) * S.M * (2 ^ a.r * S.L * x ^ a.r)) ^ 4 := by
          gcongr
          rw [hSL]
          exact hR
      _ = _ := by ring
  · calc _ = Real.exp (-(δ / 96 * (S.M * S.R n))) ^ 3 := by
          rw [← Real.exp_nat_mul]; push_cast; ring_nf
      _ ≤ _ := by gcongr
  · have := zero_le_one.trans hKc
    rw [labelMoveSize]
    positivity
  · rw [hPa]
    refine le_of_eq_of_le ?_ hη'
    rw [Real.rpow_add hx₀, show (4 * a.r) = a.r * (4 : ℕ) by push_cast; ring,
      Real.rpow_mul_natCast hx₀.le, Real.rpow_two]

/-- **The conditions of the first bracket on the couplings, for `γ` small** (Core,
`eq:cascade-factor-bounds`, `lem:wilson-tail`), for the depth of `def:admissible` and decrements of
`g_i⁻²` of at most `b`.  The first is the third bound of `eq:cascade-factor-bounds` at `l = n`, for
every `n ≤ k`. -/
theorem eventually_wilsonTail_couplings (a : AdmissibleConstants) {L : ℕ}
    (hL : 1 < L) (b : ℝ) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → ∀ n ≤ S.k,
        (1 + a.β₀) * √(S.depth a ĝ n : ℝ) ≤ Real.log (ĝ n ^ (-2 : ℤ)) ∧
          ĝ S.k ≤ Real.exp (-(9 * b)) := by
  filter_upwards [a.eventually_mul_depth_le_rpow hL 2 two_pos,
    a.eventually_forall_log_ref (eventually_ge_atTop (0 : ℝ)),
    nhdsWithin_le_nhds (eventually_le_nhds (Real.exp_pos (-(9 * b))))] with γ h₁ h₂ h₃ S ĝ hS hg hSL
    n hn
  refine ⟨hS.one_add_mul_sqrt_le_log_ref le_rfl hn (h₂ hS hg n hn) ?_, hg.trans h₃⟩
  rw [← Real.rpow_two]
  exact h₁ hS hg hSL n hn

end AdmissibleConstants

end CoreLean.WilsonLoop
