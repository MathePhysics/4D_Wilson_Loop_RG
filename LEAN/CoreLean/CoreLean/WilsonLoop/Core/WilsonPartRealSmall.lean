module

public import CoreLean.WilsonLoop.Core.BoxShellCount
public import CoreLean.WilsonLoop.Core.LumpedTerm
public import CoreLean.WilsonLoop.Core.WilsonBodyOuterAtConstructionPairs
public import CoreLean.WilsonLoop.Core.WilsonPartRealBound
public import CoreLean.WilsonLoop.Core.WilsonTermsSmall

/-!
# The errors of the action of a component at a real pair for small couplings

`HasSupportMovedMinimiser.exists_re_wilsonPart_le` bounds the Wilson part `𝖶_X` of a component at a
real pair by the action of the old region and by the errors of `prop:lumped-real` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`): `ω'`, `ω'_1`, `η_W(ε)`, `ω_5`, `ω_T` and
`6(N + 1)β_max 𝒩_𝖻 t²`.  Here the sum of these errors is at most `C(log ĝ_n⁻²)^{4r+1}` for small
couplings.

All the errors but the last one tend to zero with `γ`: each has an exponential
`e^{-cMR_n}`, which is smaller than every power of `ĝ_n`, or it is a part of `η_W(ε)`.  The last one
does not: `t = 2B₃a_⋆` is fixed.  It is at most a multiple of `N²(LMR_{h+1})⁴`, and `N²` is at most
`log ĝ_n⁻²`.

The plaquettes of the averages of the pair are at most `ε = 2ρ_{0,n}`
(`lem:component-hypotheses`(i)), a multiple of `α_{0,n}` with the exponent `q₀`.  So `η_W(ε)` is
small by the depth of `def:admissible`, whose exponent `p₀ + q₁ + 7r + 1` is larger than
`q₀ + 2r + ½` for `q₀ ≤ q₁`.

## Main statements

* `CoreLean.WilsonLoop.AdmissibleConstants.exists_wilsonPartErrors_le`: the bound of the errors.
* `CoreLean.WilsonLoop.Label.AreSmallOld.norm_bodyOuterAction_le`: the bound of the action in the
  cubes of the body outside the inner part, the number `ω'_T`.
* `CoreLean.WilsonLoop.AdmissibleConstants.exists_bodyOuterErrors_le`: this number for small
  couplings.

## References

* Core, `prop:lumped-real`, `prop:wilson-terms`, `lem:component-hypotheses`(i), `def:admissible`,
  `lem:component-sizes`(iv).
-/

@[expose] public section

open Filter

open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

namespace AdmissibleConstants

/-- The errors with an exponential at one coupling `t ≤ g`, for `x = log t⁻²` and `s = x^{4r}`. -/
private theorem expErrors_le {Ct d x s t g V Vn 𝒩 Q ω D F e A α : ℝ} (hCt : 0 ≤ Ct) (hd₀ : 0 ≤ d)
    (hd : d ≤ x) (hx : 1 ≤ x) (ht : 0 < t) (ht₁ : t ≤ 1) (hg : t ≤ g) (hV₀ : 0 ≤ V)
    (hV : V ≤ Q * s) (hVn₀ : 0 ≤ Vn) (hVn : Vn ≤ V) (h𝒩₀ : 0 ≤ 𝒩) (h𝒩 : 𝒩 ≤ 3 * d * (100 ^ 4 * V))
    (hω₀ : 0 ≤ ω) (hD : 0 ≤ D) (hω : ω ≤ D * t ^ 3) (hF : 0 ≤ F) (he₀ : 0 ≤ e) (he : e ≤ t ^ 3)
    (hA : 0 ≤ A) :
    360 * (Ct * d * (g ^ 2)⁻¹ * V) * ω * (F + 20 * ω) +
        2 * ((g ^ 2)⁻¹ * (360 * (Ct * V) * ω * (F + 20 * ω))) +
        A * ((g ^ 2)⁻¹ * 𝒩 + d * (g ^ 2)⁻¹ * V + (g ^ 2)⁻¹ * Vn) * α ^ 2 * e ≤
      (1080 * Ct * Q * D * (F + 20 * D) + A * (3 * 100 ^ 4 + 2) * Q * α ^ 2) * (t * (x * s)) := by
  have hx₀ : 0 < x := one_pos.trans_le hx
  have hQs : 0 ≤ Q * s := hV₀.trans hV
  have hωD : ω ≤ D := hω.trans (mul_le_of_le_one_right hD (pow_le_one₀ ht.le ht₁))
  have hgt : (g ^ 2)⁻¹ ≤ (t ^ 2)⁻¹ := by gcongr
  have hg₀ : 0 ≤ (g ^ 2)⁻¹ := by positivity
  have h₁ : 360 * (Ct * d * (g ^ 2)⁻¹ * V) * ω * (F + 20 * ω) ≤
      360 * Ct * Q * D * (F + 20 * D) * (t * (x * s)) := by
    calc _ ≤ 360 * (Ct * x * (t ^ 2)⁻¹ * (Q * s)) * (D * t ^ 3) * (F + 20 * D) := by gcongr
      _ = _ := by field_simp
  have h₂ : 2 * ((g ^ 2)⁻¹ * (360 * (Ct * V) * ω * (F + 20 * ω))) ≤
      720 * Ct * Q * D * (F + 20 * D) * (t * (x * s)) := by
    calc _ ≤ 2 * ((t ^ 2)⁻¹ * (360 * (Ct * (Q * s)) * (D * t ^ 3) * (F + 20 * D))) := by gcongr
      _ = 720 * Ct * D * (F + 20 * D) * t * (1 * (Q * s)) := by field_simp; ring
      _ ≤ 720 * Ct * D * (F + 20 * D) * t * (x * (Q * s)) := by gcongr
      _ = _ := by ring
  have h₃ : (g ^ 2)⁻¹ * 𝒩 + d * (g ^ 2)⁻¹ * V + (g ^ 2)⁻¹ * Vn ≤
      (t ^ 2)⁻¹ * ((3 * 100 ^ 4 + 2) * (x * (Q * s))) := by
    have h : 𝒩 + d * V + Vn ≤ (3 * 100 ^ 4 + 2) * (x * (Q * s)) := by
      have h₄ : d * V ≤ x * (Q * s) := by gcongr
      have h₅ : Vn ≤ x * (Q * s) := (hVn.trans hV).trans (le_mul_of_one_le_left hQs hx)
      linarith only [h𝒩, h₄, h₅]
    calc _ = (g ^ 2)⁻¹ * (𝒩 + d * V + Vn) := by ring
      _ ≤ _ := by gcongr
  have h₆ : A * ((g ^ 2)⁻¹ * 𝒩 + d * (g ^ 2)⁻¹ * V + (g ^ 2)⁻¹ * Vn) * α ^ 2 * e ≤
      A * (3 * 100 ^ 4 + 2) * Q * α ^ 2 * (t * (x * s)) := by
    calc _ ≤ A * ((t ^ 2)⁻¹ * ((3 * 100 ^ 4 + 2) * (x * (Q * s)))) * α ^ 2 * t ^ 3 := by gcongr
      _ = _ := by field_simp
  linarith only [h₁, h₂, h₆]

/-- **The errors of the Wilson part of a component at a real pair for small couplings** (Core,
`prop:lumped-real`, the number `η_L` without `ω'_T`): for constants `a` of an admissible system with
`p₁ ≤ q₀ ≤ q₁` and `p₀ ≥ 0`, the blocking factor `L`, the block size `M`, the constant `a_⋆` and the
constants of `HasSupportMovedMinimiser.exists_re_wilsonPart_le`, the errors in this theorem at
`ε = B α_{0,n}` are at most `C(log ĝ_n⁻²)^{4r+1}`, at every order `n` of every admissible system
with a small last coupling, for the operation with the threshold `δ'_n` and the depth of
`def:admissible`.  The number `C` does not depend on `γ`. -/
theorem exists_wilsonPartErrors_le (a : AdmissibleConstants) {L : ℕ} (hL : 1 < L) (M : ℕ)
    (hp₁ : a.p₁ ≤ a.q₀) (hq : a.q₀ ≤ a.q₁) (hp₀ : 0 ≤ a.p₀) {C₁ Cs C₀ C₂ c A B₃ δ δ₂ B F b : ℝ}
    (hC₁ : 0 ≤ C₁) (hCs : 0 ≤ Cs) (hC₀ : 0 ≤ C₀) (hC₂ : 0 ≤ C₂) (hc : 0 < c) (hA : 0 ≤ A)
    (hB₃ : 0 ≤ B₃) (hδ : 0 < δ) (hδ₂ : 0 < δ₂) (hB : 0 ≤ B) (hF : 0 ≤ F) (hb : 0 ≤ b)
    {aStar : ℝ} (ha : 0 ≤ aStar) (T : ℝ) :
    ∃ Cη : ℝ, 0 ≤ Cη ∧ ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄,
      S.IsAdmissible a ĝ → ĝ S.k ≤ γ → S.L = L → S.M = M → ∀ P : ROperationParams,
      P.aStar = aStar → ∀ n ≤ S.k, P.oldOrder n < n → P.depth = S.depth a ĝ n →
      P.δ' n = a.opThreshold ĝ n → ∀ {β 𝒩 : ℝ}, 0 ≤ β → β ≤ b → 0 ≤ 𝒩 →
      𝒩 ≤ 3 * P.depth * (100 * (S.L * S.M * S.R (P.oldOrder n + 1)) : ℝ) ^ 4 →
      let ε := B * S.α₀ n
      let ωo := C₁ * Label.oldRegionDeviation S.toCubeSystem P n B₃ Cs C₀ ε *
        Real.exp (-(δ / 2 * (L * S.M * S.R (P.oldOrder n + 1))))
      360 * (Label.treatedCouplingConst S.L * P.depth * (S.coupling n ^ 2)⁻¹ *
              (S.L * S.M * S.R (P.oldOrder n + 1) : ℝ) ^ 4) * ωo * (F + 20 * ωo) +
          2 * ((S.coupling n ^ 2)⁻¹ * (360 * (16 * 100 ^ 4 * (S.L : ℝ) ^ 8 *
            (S.L * S.M * S.R (P.oldOrder n + 1) : ℝ) ^ 4) * ωo * (F + 20 * ωo))) +
          wilsonTermsBound S.toCubeSystem P n C₂ c (S.coupling n) ε +
          A * ((S.coupling n ^ 2)⁻¹ * 𝒩 + P.depth * (S.coupling n ^ 2)⁻¹ *
              (S.L * S.M * S.R (P.oldOrder n + 1) : ℝ) ^ 4 +
            (S.coupling n ^ 2)⁻¹ * (S.L * S.M * S.R n) ^ 4) * P.aStar ^ 2 *
              Real.exp (-(δ₂ * S.M * S.R n / 8)) +
          6 * (P.depth + 1) * β * 𝒩 * T ^ 2 ≤
        Cη * Real.log (ĝ n ^ (-2 : ℤ)) ^ (4 * a.r + 1) := by
  have hr := a.two_le_r
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (L * M * (2 ^ a.r * L)) ^ 4 := ⟨_, rfl⟩
  have hQ₀ : 0 ≤ Q := hQ ▸ by positivity
  obtain ⟨Ct, hCt⟩ : ∃ Ct : ℝ, Ct = Label.treatedCouplingConst L := ⟨_, rfl⟩
  have hCt₀ : 0 ≤ Ct := by rw [hCt, Label.treatedCouplingConst]; positivity
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = C₁ * (2 * (Cs * (2 * (B₃ * aStar)) + (1 + C₀ * 1))) := ⟨_, rfl⟩
  have hD₀ : 0 ≤ D := hD ▸ by positivity
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = B * a.Cα₀ := ⟨_, rfl⟩
  have hE₀ : 0 ≤ E := hE ▸ mul_nonneg hB a.Cα₀_pos.le
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = 2 ^ a.r * L := ⟨_, rfl⟩
  have hK₁₀ : 0 ≤ K₁ := hK₁ ▸ by positivity
  -- the common rate of the exponentials
  obtain ⟨ρ, hρ, hρc, hρδ, hρδ₂⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ c ∧ ρ ≤ δ / 2 ∧ ρ ≤ δ₂ / 8 :=
    ⟨min c (min (δ / 2) (δ₂ / 8)), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨5 + 18 * b * 100 ^ 4 * Q * T ^ 2, by positivity, ?_⟩
  have hthr (A₀ p : ℝ) : ∀ᶠ g in 𝓝[>] (0 : ℝ), couplingThreshold A₀ p g ≤ 1 :=
    (tendsto_couplingThreshold A₀ p).eventually (ge_mem_nhds one_pos)
  have hs₀ : 4 * a.r + 1 + 2 * a.q₀ - 2 * a.depthExponent < 0 := by
    rw [depthExponent]
    linarith only [hr, hq, hp₀]
  have hpow : ∀ᶠ x : ℝ in atTop, C₂ * (L * M * K₁) ^ 4 * (M ^ 7 * E) * (a.A₁ + M ^ 7 * E) *
      x ^ (4 * a.r + 1 + 2 * a.q₀ - 2 * a.depthExponent) ≤ 1 := by
    have h := (tendsto_rpow_neg_atTop (neg_pos.2 hs₀)).const_mul
      (C₂ * (L * M * K₁) ^ 4 * (M ^ 7 * E) * (a.A₁ + M ^ 7 * E))
    rw [mul_zero, neg_neg] at h
    exact h.eventually (ge_mem_nhds one_pos)
  filter_upwards [a.eventually_R_oldOrder_succ_le hL,
    a.eventually_mul_depth_le_rpow hL 2 (q := 1 / 2) (by norm_num),
    a.eventually_forall_log_ref ((eventually_ge_atTop 1).and hpow),
    a.eventually_forall_ref ((hthr (C₂ * (M * K₁) ^ 4 * a.A₁ ^ 3 / aStar)
        (4 * a.r + 1 + 3 * a.p₁)).and ((hthr (C₂ * (M * K₁) ^ 4 * (M ^ 6 * E) * a.A₁ ^ 2)
        (4 * a.r + 1 + a.q₀ + 2 * a.p₁)).and (hthr (C₂ * (M * K₁) ^ 4 * aStar) (4 * a.r + 1)))),
    a.eventually_forall_ref ((hthr (1080 * Ct * Q * D * (F + 20 * D) +
        A * (3 * 100 ^ 4 + 2) * Q * aStar ^ 2) (4 * a.r + 1)).and
      ((hthr a.A₁ a.p₁).and ((hthr (M ^ 7 * E) a.q₀).and
        (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)))))),
    a.eventually_forall_ref (eventually_mul_exp_le_couplingThreshold 1 0 one_pos
      (by positivity : 0 < ρ / 3) (one_lt_two.trans_le hr))]
    with γ hR hN hx hW hS₁ hexp S ĝ hS hg hSL hSM P hPa n hn hold hdep hδ' β 𝒩 hβ hβb h𝒩₀ h𝒩
  intro ε ωo
  have hold' := hold
  rw [OperationParams.oldOrder, hdep] at hold'
  have hR := hR hS hg hSL n hn hold'
  have hN := hN hS hg hSL n hn
  obtain ⟨hx₁, hx₂⟩ := hx hS hg n hn
  obtain ⟨hW₁, hW₂, hW₃⟩ := hW hS hg n hn
  obtain ⟨hS₁, hδ₁, hε₁, ht₀, ht₁⟩ := hS₁ hS hg n hn
  have hM₁ : (1 : ℝ) ≤ S.M := by exact_mod_cast (pow_pos S.L_pos _ : 0 < S.M)
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hexp : Real.exp (-(ρ * (S.M * S.R n))) ≤ ĝ n ^ 3 := by
    have h := hexp hS hg n hn _ ((hS.log_rpow_le_R hn).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) hM₁))
    rw [couplingThreshold, Real.rpow_zero, one_mul, one_mul, mul_one] at h
    calc Real.exp (-(ρ * (S.M * S.R n))) = Real.exp (-(ρ / 3 * (S.M * S.R n))) ^ 3 := by
          rw [← Real.exp_nat_mul]
          ring_nf
      _ ≤ _ := by gcongr
  obtain ⟨x, hxd⟩ : ∃ x, x = Real.log (ĝ n ^ (-2 : ℤ)) := ⟨_, rfl⟩
  simp only [couplingThreshold] at hW₁ hW₂ hW₃ hS₁ hδ₁ hε₁
  rw [← hxd] at hR hN hx₁ hx₂ hW₁ hW₂ hW₃ hS₁ hδ₁ hε₁ ⊢
  rw [← hdep] at hR hN
  have hx₀ : 0 < x := one_pos.trans_le hx₁
  have h4 : (x ^ a.r) ^ 4 * x = x ^ (4 * a.r + 1) := by
    rw [Real.rpow_add_one hx₀.ne', ← Real.rpow_natCast (x ^ a.r), ← Real.rpow_mul hx₀.le]
    norm_num [mul_comm]
  have hN₂ : ((P.depth : ℝ) + 1) * P.depth ≤ x := by
    have h : ((P.depth : ℝ) + 1) * P.depth ≤ (2 * P.depth) ^ 2 := by
      have : (P.depth : ℝ) ≤ P.depth ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero _
      linarith only [this, sq_nonneg (P.depth : ℝ)]
    refine h.trans ((pow_le_pow_left₀ (by positivity) hN 2).trans_eq ?_)
    rw [← Real.rpow_mul_natCast hx₀.le]
    norm_num
  have hNx : (P.depth : ℝ) ≤ x := by
    refine le_trans ?_ hN₂
    linarith only [mul_self_nonneg (P.depth : ℝ)]
  have hRR : (S.R n : ℝ) ≤ S.R (P.oldOrder n + 1) := by
    exact_mod_cast S.toCubeSystem.R_le_R hold hn
  have hV : (S.L * S.M * S.R (P.oldOrder n + 1) : ℝ) ^ 4 ≤ Q * (x ^ a.r) ^ 4 := by
    rw [hQ, ← mul_pow, ← hSM, ← hSL]
    calc _ ≤ ((S.L : ℝ) * S.M * (2 ^ a.r * S.L * x ^ a.r)) ^ 4 := by
          gcongr
          rw [hSL]
          exact hR
      _ = _ := by ring
  have hεE : ε = E * ĝ n * x ^ a.q₀ := by
    rw [show ε = B * S.α₀ n from rfl, hS.α₀_eq n hn, couplingThreshold, hE, hxd]
    ring
  have hδE : P.δ' n = a.A₁ * ĝ n * x ^ a.p₁ := by rw [hδ', opThreshold, couplingThreshold, hxd]
  -- the terms of `prop:wilson-terms`
  have hηW : wilsonTermsBound S.toCubeSystem P n C₂ c (S.coupling n) ε ≤ 4 := by
    have hLN : x ^ a.depthExponent ≤ (S.L : ℝ) ^ P.depth := by
      have h := CubeSystem.zpow_neg_depthPrime_le (C := S.toCubeSystem) (a := a) (ĝ := ĝ) (j := n)
        (CubeSystem.exists_zpow_neg_le _ _ (by rw [← hxd]; exact hx₀))
      rw [← hxd] at h
      refine ((CubeSystem.zpow_neg_le_rpow_neg_iff hx₀).1 h).trans ?_
      rw [hdep]
      exact pow_le_pow_right₀ (by exact_mod_cast S.L_pos) CubeSystem.depthPrime_le_depth
    have H := wilsonTermsBound_le (C := S.toCubeSystem) (P := P) (n := n) (c := c)
      (ε := ε) (E := E) (K₁ := K₁) hC₂ ht₀ (hS.ref_le_coupling n hn) hx₁ hE₀ a.A₁_pos.le hp₁
      (hR.trans_eq (by rw [hK₁])) hNx hLN hδE hεE
      ((Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hρc (by positivity)))).trans
        hexp)
    rw [hPa, hSL, hSM] at H
    linarith only [H, hW₁, hW₂, hW₃, hx₂]
  -- the number `ω_o`
  have hε₀ : 0 ≤ ε := by rw [hεE]; positivity
  have hdev₀ : 0 ≤ Label.oldRegionDeviation S.toCubeSystem P n B₃ Cs C₀ ε := by
    have := P.δ'_pos n
    have := P.aStar_pos
    rw [Label.oldRegionDeviation]
    positivity
  have hdev : C₁ * Label.oldRegionDeviation S.toCubeSystem P n B₃ Cs C₀ ε ≤ D := by
    rw [hD, Label.oldRegionDeviation, hPa]
    have h₁ : P.δ' n ≤ 1 := hδE.trans_le hδ₁
    have h₂ : (S.M : ℝ) ^ 7 * ε ≤ 1 := by
      rw [hεE, hSM]
      refine le_trans (le_of_eq ?_) hε₁
      ring
    gcongr
  have hω₀ : 0 ≤ ωo := by positivity
  have hω : ωo ≤ D * ĝ n ^ 3 := by
    refine mul_le_mul hdev (le_trans (Real.exp_le_exp.2 (neg_le_neg ?_)) hexp)
      (Real.exp_pos _).le hD₀
    refine mul_le_mul hρδ ?_ (by positivity) (by positivity)
    rw [← hSL]
    calc (S.M * S.R n : ℝ) ≤ S.M * S.R (P.oldOrder n + 1) := by gcongr
      _ ≤ S.L * (S.M * S.R (P.oldOrder n + 1)) := le_mul_of_one_le_left (by positivity) hL₁
      _ = _ := by ring
  have hmain := expErrors_le (Ct := Ct) (d := P.depth) (x := x) (s := (x ^ a.r) ^ 4) (t := ĝ n)
    (g := S.coupling n) (Vn := (S.L * S.M * S.R n : ℝ) ^ 4) (𝒩 := 𝒩) (A := A) (α := aStar)
    (e := Real.exp (-(δ₂ * S.M * S.R n / 8))) (F := F) hCt₀ (Nat.cast_nonneg _) hNx hx₁ ht₀ ht₁.le
    (hS.ref_le_coupling n hn) (by positivity) hV (by positivity) (by gcongr) h𝒩₀
    (h𝒩.trans_eq (by ring)) hω₀ hD₀ hω hF (Real.exp_pos _).le
    ((Real.exp_le_exp.2 (neg_le_neg ((mul_le_mul_of_nonneg_right hρδ₂
      (by positivity : (0 : ℝ) ≤ S.M * S.R n)).trans_eq (by ring)))).trans hexp) hA
  have hx4 : 1 ≤ x ^ (4 * a.r + 1) := Real.one_le_rpow hx₁ (by linarith only [hr])
  have hmain' := hmain.trans (le_trans (le_of_eq (by rw [← h4]; ring)) hS₁)
  -- the second term has a smaller constant
  have hCt' : (16 * 100 ^ 4 * (S.L : ℝ) ^ 8 : ℝ) ≤ Ct := by
    rw [hCt, Label.treatedCouplingConst, hSL]
    have : (0 : ℝ) ≤ (L : ℝ) ^ 8 := by positivity
    linarith only [this]
  have h2nd : 2 * ((S.coupling n ^ 2)⁻¹ * (360 * (16 * 100 ^ 4 * (S.L : ℝ) ^ 8 *
      (S.L * S.M * S.R (P.oldOrder n + 1) : ℝ) ^ 4) * ωo * (F + 20 * ωo))) ≤
      2 * ((S.coupling n ^ 2)⁻¹ * (360 * (Ct *
        (S.L * S.M * S.R (P.oldOrder n + 1) : ℝ) ^ 4) * ωo * (F + 20 * ωo))) := by gcongr
  -- the term which is not small
  have hlast : 6 * ((P.depth : ℝ) + 1) * β * 𝒩 * T ^ 2 ≤
      18 * b * 100 ^ 4 * Q * T ^ 2 * x ^ (4 * a.r + 1) := by
    calc _ ≤ 6 * ((P.depth : ℝ) + 1) * b * (3 * P.depth * (100 ^ 4 * (Q * (x ^ a.r) ^ 4))) *
          T ^ 2 := by
          gcongr
          refine h𝒩.trans ?_
          rw [mul_pow]
          gcongr
      _ = 18 * b * 100 ^ 4 * Q * T ^ 2 * ((x ^ a.r) ^ 4 * ((P.depth + 1) * P.depth)) := by ring
      _ ≤ 18 * b * 100 ^ 4 * Q * T ^ 2 * ((x ^ a.r) ^ 4 * x) := by gcongr
      _ = _ := by rw [h4]
  rw [show Label.treatedCouplingConst S.L = Ct by rw [hCt, hSL], hPa]
  linarith only [hmain', h2nd, hηW, hlast, hx4]

/-- **The number `ω'_T` for small couplings** (Core, `prop:lumped-real`), in the form of
`Label.AreSmallOld.norm_bodyOuterAction_le`: it is at most `C(log ĝ_n⁻²)^{4r+1}`, with a number `C`
which does not depend on `γ`. -/
theorem exists_bodyOuterErrors_le (a : AdmissibleConstants) (L M : ℕ) {A δ₂ δ₅ b : ℝ}
    (hA : 0 ≤ A) (hδ₂ : 0 < δ₂) (hδ₅ : 0 < δ₅) (hb : 0 ≤ b) {aStar : ℝ} (ha : 0 ≤ aStar) (T : ℝ) :
    ∃ Cη : ℝ, 0 ≤ Cη ∧ ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄,
      S.IsAdmissible a ĝ → ĝ S.k ≤ γ → S.L = L → S.M = M → ∀ n ≤ S.k,
      ∀ {β : ℝ}, 0 ≤ β → β ≤ b →
      A * ((S.coupling n ^ 2)⁻¹ * (500 * (S.M * S.R n : ℝ)) ^ 4 *
            (aStar ^ 2 * Real.exp (-(δ₂ / 8 * (S.M * S.R n))) +
              aStar * Real.exp (-(δ₅ / 2 * (S.M * S.R n))))) +
          3 * β * (500 * (S.M * S.R n : ℝ)) ^ 4 * T ^ 2 ≤
        Cη * Real.log (ĝ n ^ (-2 : ℤ)) ^ (4 * a.r + 1) := by
  have hr := a.two_le_r
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (500 * (M * L)) ^ 4 := ⟨_, rfl⟩
  have hQ₀ : 0 ≤ Q := hQ ▸ by positivity
  obtain ⟨ρ, hρ, hρ₂, hρ₅⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ δ₂ / 8 ∧ ρ ≤ δ₅ / 2 :=
    ⟨min (δ₂ / 8) (δ₅ / 2), by positivity, min_le_left _ _, min_le_right _ _⟩
  refine ⟨1 + 3 * b * Q * T ^ 2, by positivity, ?_⟩
  filter_upwards [a.eventually_forall_log_ref (eventually_ge_atTop 1),
    a.eventually_forall_ref ((tendsto_couplingThreshold (A * Q * (aStar ^ 2 + aStar))
      (4 * a.r + 1)).eventually (ge_mem_nhds one_pos)),
    a.eventually_forall_ref (eventually_mul_exp_le_couplingThreshold 1 0 one_pos
      (by positivity : 0 < ρ / 3) (one_lt_two.trans_le hr))]
    with γ hx hthr hexp S ĝ hS hg hSL hSM n hn β hβ hβb
  have hx := hx hS hg n hn
  have hthr := hthr hS hg n hn
  have ht₀ := hS.ref_pos hn
  have hM₁ : (1 : ℝ) ≤ S.M := by exact_mod_cast (pow_pos S.L_pos _ : 0 < S.M)
  have hexp : Real.exp (-(ρ * (S.M * S.R n))) ≤ ĝ n ^ 3 := by
    have h := hexp hS hg n hn _ ((hS.log_rpow_le_R hn).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) hM₁))
    rw [couplingThreshold, Real.rpow_zero, one_mul, one_mul, mul_one] at h
    calc Real.exp (-(ρ * (S.M * S.R n))) = Real.exp (-(ρ / 3 * (S.M * S.R n))) ^ 3 := by
          rw [← Real.exp_nat_mul]
          ring_nf
      _ ≤ _ := by gcongr
  have hexp' {σ : ℝ} (hσ : ρ ≤ σ) : Real.exp (-(σ * (S.M * S.R n))) ≤ ĝ n ^ 3 :=
    (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hσ (by positivity)))).trans hexp
  have hR := hS.R_le_mul_log_rpow hn (Real.one_le_rpow hx (by linarith only [hr]))
  obtain ⟨x, hxd⟩ : ∃ x, x = Real.log (ĝ n ^ (-2 : ℤ)) := ⟨_, rfl⟩
  rw [couplingThreshold] at hthr
  rw [← hxd] at hx hthr hR ⊢
  have hx₀ : 0 < x := one_pos.trans_le hx
  have h4 : (x ^ a.r) ^ 4 * x = x ^ (4 * a.r + 1) := by
    rw [Real.rpow_add_one hx₀.ne', ← Real.rpow_natCast (x ^ a.r), ← Real.rpow_mul hx₀.le]
    norm_num [mul_comm]
  have hx4 : 1 ≤ x ^ (4 * a.r + 1) := Real.one_le_rpow hx (by linarith only [hr])
  have hV : (500 * (S.M * S.R n : ℝ)) ^ 4 ≤ Q * x ^ (4 * a.r + 1) := by
    calc _ ≤ (500 * (S.M * (S.L * x ^ a.r)) : ℝ) ^ 4 * 1 := by rw [mul_one]; gcongr
      _ ≤ (500 * (S.M * (S.L * x ^ a.r)) : ℝ) ^ 4 * x := by gcongr
      _ = _ := by rw [hQ, ← h4, hSL, hSM]; ring
  have h₁ : A * ((S.coupling n ^ 2)⁻¹ * (500 * (S.M * S.R n : ℝ)) ^ 4 *
      (aStar ^ 2 * Real.exp (-(δ₂ / 8 * (S.M * S.R n))) +
        aStar * Real.exp (-(δ₅ / 2 * (S.M * S.R n))))) ≤ 1 := by
    have hgt : (S.coupling n ^ 2)⁻¹ ≤ (ĝ n ^ 2)⁻¹ := by
      have := hS.ref_le_coupling n hn
      gcongr
    calc _ ≤ A * ((ĝ n ^ 2)⁻¹ * (Q * x ^ (4 * a.r + 1)) *
          (aStar ^ 2 * ĝ n ^ 3 + aStar * ĝ n ^ 3)) := by
          gcongr
          exacts [hexp' hρ₂, hexp' hρ₅]
      _ = A * Q * (aStar ^ 2 + aStar) * ĝ n * x ^ (4 * a.r + 1) := by field_simp
      _ ≤ 1 := hthr
  have h₂ : 3 * β * (500 * (S.M * S.R n : ℝ)) ^ 4 * T ^ 2 ≤
      3 * b * Q * T ^ 2 * x ^ (4 * a.r + 1) := by
    calc _ ≤ 3 * b * (Q * x ^ (4 * a.r + 1)) * T ^ 2 := by gcongr
      _ = _ := by ring
  linarith only [h₁, h₂, hx4]

end AdmissibleConstants

namespace Label

open Cubes CubeGrid Finset

open scoped Matrix.Norms.L2Operator

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-- The cubes of the body outside the inner part, with one layer about them, lie in the body. -/
theorem enlargeSites_bodyOuterSites_subset (X : Finset (C.pi n ℓ.ord_le).Idx) :
    (C.pi n ℓ.ord_le).enlargeSites 1 (ℓ.bodyOuterSites X) ⊆ ℓ.bodyDomain X 0 := by
  rw [bodyOuterSites, enlargeSites_unionSites]
  intro x hx
  obtain ⟨q, hq, hqx⟩ := mem_enlarge.1 (mem_unionSites.1 hx)
  exact (mem_filter.1 hq).2.1 (mem_unionSites.2 (mem_enlarge.2 ⟨q, mem_singleton_self q, hqx⟩))

/-- The cubes of the body outside the inner part do not meet the component. -/
theorem disjoint_bodyOuterSites (X : Finset (C.pi n ℓ.ord_le).Idx) :
    Disjoint (ℓ.bodyOuterSites X) ((C.pi n ℓ.ord_le).unionSites X) := by
  refine disjoint_left.2 fun x hx hxX ↦ ?_
  have h := (mem_filter.1 (mem_unionSites.1 hx)).2.2
  exact disjoint_left.1 h (mem_unionSites.2 (mem_singleton_self _))
    (ℓ.unionSites_subset_componentNbhd X hxX)

variable {G : GaugeGroup N} {P : ROperationParams} [NeZero N] [CompactSpace G.carrier]

/-- **The action in the cubes of the body outside the inner part** (Core, `prop:lumped-real`, the
bound of `ω'_T`): where the bound `HasWilsonBodyOuterBound` holds, it is at most
`A g_n⁻²(500MR_n)⁴(a_⋆² e^{-δ₂MR_n/8} + a_⋆ e^{-½δ₅MR_n}) + 3β(500MR_n)⁴t²`. -/
theorem AreSmallOld.norm_bodyOuterAction_le {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) {φ : ℕ → Site C.size → ℝ}
    (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG) (U : Config N C.size)
    (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)
    (H₁ H₂ H₃ : Form1 N C.size) {A δ₂ δ₅ aStar t β : ℝ} (hA : 0 ≤ A) (ha : 0 ≤ aStar)
    (h : h𝒳.HasWilsonBodyOuterBound hL 𝔫 R s X 𝒵 U f H₁ H₂ H₃ A δ₂ δ₅ aStar t)
    (hsep : ℓ.Separated) (hφ : ℓ.AreCutoffs φ) (hβ : |(𝔫.g (n - 1) ^ 2)⁻¹ - (𝔫.g n ^ 2)⁻¹| ≤ β) :
    ‖h𝒳.bodyOuterAction hL 𝔫 R s X φ 𝒵 U f H₁ H₂ H₃‖ ≤
      A * ((𝔫.g n ^ 2)⁻¹ * (500 * (C.M * C.R n : ℝ)) ^ 4 *
          (aStar ^ 2 * Real.exp (-(δ₂ / 8 * (C.M * C.R n))) +
            aStar * Real.exp (-(δ₅ / 2 * (C.M * C.R n))))) +
        3 * β * (500 * (C.M * C.R n : ℝ)) ^ 4 * t ^ 2 := by
  have hβ₀ : 0 ≤ β := (abs_nonneg _).trans hβ
  have hsub := enlargeSites_bodyOuterSites_subset (ℓ := ℓ) X
  have hcard := (h𝒳 X hX).sum_spacing_pow_le_of_subset_bodyDomain
    ((CubeGrid.subset_enlargeSites (C.pi n ℓ.ord_le) 1 _).trans hsub)
  refine (h hsep hφ hβ hsub (disjoint_bodyOuterSites X)
    (w := fun p ↦ (ℓ.bodyOuterSites X : Set (Site C.size)).indicator 1 p.1)
    fun p _ hp ↦ ?_).trans ?_
  · have hpY := Set.mem_of_indicator_ne_zero hp
    exact ⟨hpY, by simp [Set.indicator_of_mem hpY]⟩
  · gcongr

end Label

end CoreLean.WilsonLoop

end
