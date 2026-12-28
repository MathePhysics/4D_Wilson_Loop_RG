module

public import CoreLean.WilsonLoop.Core.StepArgRadii
public import CoreLean.WilsonLoop.Core.StepPolymerGamma
public import CoreLean.WilsonLoop.Core.StepWeightTerms

@[expose] public section

/-!
# The numbers of the parts of the new boundary term for one small `γ`

Core (`BALABAN_CORE.tex`), the proof of `thm:step-density` ("The conditions which hold for small `γ`"): the thresholds, the shifted data, the tail, the terms of the boundary fields, the radii of
the arguments, and the conditions of admissibility hold together for one small `γ`.

* `PartsNums`: the numbers of a step.
* `exists_gamma_partsNums`: **they hold for one small `γ`.**
-/

open Finset Filter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices WalkFamilies SeqDom RetainedSmallField

/-- **The numbers of the parts of a new boundary term.** The constants: `β` is the bound of the small terms, `cR`, `Crr` belong to the exponential factors of the ranges, `cJ` and `Kj` to the
Jacobian of the boundary fields, `W`, `c5'`, `B2'` to the admissibility, `c₂` bounds the radii. The numbers of the step: `E = ϑ_n/g_n`, the radii `t₀`, `n'`, `γ₀`, `θ`, the boundary field `δ`,
the bound `y` of the outer field, the threshold `ε^f`, and the radius `R` of the parameters of the walks. -/
structure PartsNums (𝔫 : FluctNums) (N d L eM : ℕ) (cA CA Cr κ E₀ K₁ K₂ cR Crr cJ Kj W c5' B2' c₂ β τ η ε' g ϑ E t₀ n' γ₀ θ δ y εf R : ℝ) (Rn : ℕ) : Prop where
  E_pos : 0 < E
  θ_pos : 0 < θ
  θ_le : θ ≤ 1
  δ_pos : 0 < δ
  δ_lt : δ < 1 / 32
  y_pos : 0 < y
  εf_pos : 0 < εf
  in_le : g * (5 / 3 * E) ≤ εf
  out_le : g * y ≤ εf
  y_le : y ≤ 2 * K₂ * E + 1
  /-- the bound of the inner integral -/
  act_le : 2 ^ 11 * PolymerGrid.C7 * epsHm cA E₀ ε' κ L ((L : ℝ) ^ eM) E (thM 𝔫.F N Cr ((L : ℝ) ^ eM) η) ≤ β
  /-- the inner integral, the shifted data, and the sum of the outer potentials -/
  inner : ∀ {S T : SeqDom} {Dd rr : ℝ}, S.L = L → S.mM = eM → T.L = L → T.mM = 𝔫.mw → cR * Rn ≤ 𝔫.F.δI / 8 * Dd → Real.exp (-(𝔫.F.δI / 16 * rr)) ≤ Crr * Real.exp (-(cR * Rn)) →
    InnerNums 𝔫.F S T N d 𝔫.CD cA CA Cr κ E₀ θ (K₁ * E) (K₂ * E) (g⁻¹ * δ) Dd E (2 * K₂ * E + 1) η R ε' ∧
    (∃ E₁ : ℝ, 1 ≤ E₁ ∧ E₀ * outerPotentialConst (𝔫.withThreshold εf) ((L : ℝ) ^ eM) (5 / 3 * E) y ≤ E₁ * (𝔫.C₁₀ * εf * ((L : ℝ) ^ eM) ^ 𝔫.q) ∧
      0 ≤ 𝔫.C₁₀ * εf * ((L : ℝ) ^ eM) ^ 𝔫.q + (𝔫.C₁₀ * E₀ * εf * ((L : ℝ) ^ eM) ^ 𝔫.q + τ) / E₁ ∧
      𝔫.C₁₀ * εf * ((L : ℝ) ^ eM) ^ 𝔫.q + (𝔫.C₁₀ * E₀ * εf * ((L : ℝ) ^ eM) ^ 𝔫.q + τ) / E₁ + 𝔫.F.tailEps T 𝔫.CD ((L : ℝ) ^ eM) κ rr E (2 * K₂ * E + 1) ≤ ε' ∧
      (E₁ + 32 * ((L : ℝ) ^ eM) ^ (8 : ℕ) * E ^ 2) *
        (𝔫.C₁₀ * εf * ((L : ℝ) ^ eM) ^ 𝔫.q + (𝔫.C₁₀ * E₀ * εf * ((L : ℝ) ^ eM) ^ 𝔫.q + τ) / E₁ + 𝔫.F.tailEps T 𝔫.CD ((L : ℝ) ^ eM) κ rr E (2 * K₂ * E + 1)) ≤ E₀ * ε') ∧
    activitySumConst κ L * ((E₀ * outerPotentialConst (𝔫.withThreshold εf) ((L : ℝ) ^ eM) (5 / 3 * E) y + (𝔫.C₁₀ * E₀ * εf * ((L : ℝ) ^ eM) ^ 𝔫.q + τ)) +
      tailCst 𝔫.F T ((L : ℝ) ^ eM) 𝔫.CD (4 / 5 * κ) kappaC * Real.exp (-(𝔫.F.δI / 16 * rr)) * (2 * K₂ * E + 1) ^ 2) ≤ 2 * β
  /-- the boundary fields -/
  ϑ_pos : 0 < ϑ
  ϑ_le : ϑ ≤ 1 / 64
  jac : cJ * δ ≤ ϑ
  jac_le : Kj * (δ / ϑ) ≤ β
  /-- the radii -/
  t₀_pos : 0 < t₀
  n'_pos : 0 < n'
  γ₀_pos : 0 < γ₀
  sum_le : t₀ + n' + γ₀ ≤ c₂
  mul_le : (1 + E ^ 2) * (t₀ + n' + γ₀) ≤ c₂
  cly : t₀ + n' + γ₀ ≤ 𝔫.cly
  /-- the admissibility -/
  R_ge : 1 ≤ R
  adm₁ : W * t₀ ≤ c5'
  adm₂ : 2 * (L : ℝ) ^ 2 * B2' * W * t₀ + (L : ℝ) ^ 2 * (1 + R) * n' < 𝔫.F.cGam'
  adm₃ : 16 * (L : ℝ) ^ 3 * (1 + R) * γ₀ < 𝔫.γ

/-- **The numbers of the parts for one small `γ`.** The order of the choices: the constants; the number `c₀` which bounds `c_θ` and `c_h`; `c_θ`, `c_h`; the bound `τ` of the old terms; the bound
`c₂` of the radii; and `γ`. -/
theorem exists_gamma_partsNums (D₀ : ThresholdData) (hp₀ : 1 / 2 < D₀.p₀) (hpq : D₀.p₀ + 2 < D₀.q₀) (hq₁ : D₀.q₁ = D₀.q₀) (𝔫 : FluctNums) {N d L e : ℕ}
    {cA CA Cr κ E₀ K₁ K₂ CW cR Crr cJ Kj W c5' B2' f CJ Cτ k₁ k₃ β : ℝ} (hL : 49 ≤ L) (hact : ActConst 𝔫.F N d cA CA Cr) (hC₁₀ : 0 < 𝔫.C₁₀) (hcly : 0 < 𝔫.cly) (hcG : 0 < 𝔫.F.cGam') (hγF : 0 < 𝔫.γ)
    (hE₀ : 1 ≤ E₀) (hκ : kappaL ≤ κ) (hκM : 2 ^ 17 * (4 * κ + 1) ≤ 𝔫.F.δI * (L : ℝ) ^ e) (hexp : CA * Real.exp (32 * (4 * κ + 1)) * Real.exp (-cA * (L : ℝ) ^ e) ≤ cA * (((L : ℝ) ^ e) ^ (4 : ℕ))⁻¹)
    (hCW : ∀ T : SeqDom, T.L = L → 𝔫.F.meanBd T 𝔫.CD ≤ CW) (hCW0 : 0 < CW) (hK₁ : 0 ≤ K₁) (hK₂ : 0 < K₂) (hCWK : 4 * (CW * K₁) ≤ 1) (hcR : 0 < cR) (hCrr : 0 ≤ Crr) (hcJ : 0 < cJ) (hKj : 0 ≤ Kj)
    (hW : 0 ≤ W) (hc5 : 0 < c5') (hB2 : 0 ≤ B2') (hf1 : 1 ≤ f) (hCJ : 1 ≤ CJ) (hCτ : 0 ≤ Cτ) (hk₁ : 0 < k₁) (hCk : Cτ * (D₀.A₀ / D₀.Cα₀) ≤ k₁) (hk₃ : k₁ + 1 ≤ k₃) (hβ : 0 < β) :
    ∃ η ε' c₀ : ℝ, 0 < c₀ ∧ ∀ {cθ ch : ℝ}, 0 < cθ → cθ ≤ c₀ → 0 < ch → ch ≤ c₀ → ∃ τ : ℝ, 0 < τ ∧ ∀ {c₂ : ℝ}, 0 < c₂ → ∃ γ₅ : ℝ, 0 < γ₅ ∧ γ₅ < 1 ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ →
      ∀ {s : StepNumbers} {C : CubeSystem}, s.IsAdmissible { D₀ with γ := γ, γ_pos := hγ } C → C.L = L → ∀ {n : ℕ}, n < C.k → ∀ {E a t₀ n' γ₀ θ δ y εf R : ℝ}, E = s.ϑ n / s.g n →
        a = s.α₀ (n + 1) + s.α₁ (n + 1) → t₀ = k₁ * a → n' = 2 * a + a → γ₀ = k₃ * a + a → θ = s.turnRadius C.k (2 * cθ) (n + 1) → δ = 2 * s.bdFieldRadius C.k ch (n + 1) →
        y = (1 + θ) * (K₂ * E + 5 * ((s.g n)⁻¹ * δ)) → εf = (8 / 3 + 2 * K₂) * s.ϑ n → R = E ^ 2 + CA * ((L : ℝ) ^ e) ^ (4 : ℕ) →
        PartsNums 𝔫 N d L e cA CA Cr κ E₀ K₁ K₂ cR Crr cJ Kj W c5' B2' c₂ β τ η ε' (s.g n) (s.ϑ n) E t₀ n' γ₀ θ δ y εf R (C.R (n + 1)) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hp0 : 0 < D₀.p₀ := one_half_pos.trans hp₀
  have hq0 : 0 ≤ D₀.q₀ := by linarith only [hp0, hpq]
  have hκe : (2 : ℝ) ^ 15 ≤ κ := hκ
  have hκ10 : 10 * (2 ^ 9 * (6 * Real.log 2 + 2)) ≤ κ := by linarith only [hκe, Real.log_two_lt_d9]
  have hCA0 : 0 ≤ CA := zero_le_two.trans hact.2.2.1
  obtain ⟨Kte, hKte0, hKte⟩ := exists_seqConst L 𝔫.mw (fun T => tailEpsCst 𝔫.F T 𝔫.CD ((L : ℝ) ^ e) κ) fun T T' h1 h2 => tailEpsCst_congr h1 h2 ..
  obtain ⟨Ktl, hKtl0, hKtl⟩ := exists_seqConst L 𝔫.mw (fun T => tailCst 𝔫.F T ((L : ℝ) ^ e) 𝔫.CD (4 / 5 * κ) kappaC) fun T T' h1 h2 => tailCst_congr h1 h2 ..
  obtain ⟨Ks, hKs⟩ : ∃ x, x = activitySumConst κ L := ⟨_, rfl⟩
  have hKs0 : 0 ≤ Ks := by rw [hKs]; exact activitySumConst_nonneg κ L
  obtain ⟨η, τ₀, c₀p, hη, hτ₀, hc₀p, HN⟩ := exists_gamma_polymerNums D₀ hp0 hq0 hq₁ (F := 𝔫.F) (N := N) (L := L) (eM := e) (Kte := Kte) (Ce := Crr) 𝔫 hC₁₀ hE₀ hact hL hκ10 hκM hexp hCW0 hK₁ hK₂ hCWK hcR
    hβ hKte0 hCrr
  obtain ⟨c₀s, τs, hc₀s, -, hτs, HSm⟩ := exists_gamma_smallTerms D₀ hp₀ hq₁ (K₂ := K₂) (Kt := Ks * Ktl) (Kc := 0) (Ku := 0) (Kj := Kj) (Cr := Crr) (cR := cR) (cJ := max cJ 1) hK₂ (mul_nonneg hKs0 hKtl0) le_rfl
    le_rfl hKj hCrr hcR (lt_max_of_lt_left hcJ) hβ
  obtain ⟨s₀, hs₀, HR⟩ := exists_radii_nums (L := L) (W := 0) (W' := W) (c₀ := 1) (C₀ := 0) (C₁ := 0) (C₂ := 0) (C₃ := 0) (c := 1) (c' := 1) (c5 := 1) (c5' := c5') (B2 := 0) (B2' := B2') (cG := 𝔫.F.cGam') (γ := 𝔫.γ)
    (b₁ := 1) hL1 le_rfl hW one_pos le_rfl le_rfl le_rfl le_rfl one_pos one_pos one_pos hc5 le_rfl hB2 hcG hγF one_pos
  refine ⟨η, τ₀, min (c₀p / 2) c₀s, by positivity, fun {cθ ch} hcθ hcθc hch hchc => ?_⟩
  have g1 : 2 * cθ ≤ c₀p := by linarith only [hcθc.trans (min_le_left _ _)]
  have g2 : ch ≤ c₀p := by linarith only [hchc.trans (min_le_left _ _), hc₀p]
  obtain ⟨τ, γ₁, hτ, hγ₁, hγ₁1, HN⟩ := HN (ε' := τ₀) (cθ := 2 * cθ) (ch := ch) (β' := β / (Ks + 1)) (εm := 1) hτ₀ le_rfl (by positivity) g1 hch g2 (by positivity) one_pos
  obtain ⟨γ₃, hγ₃, -, HSm⟩ := HSm hch (hchc.trans (min_le_right _ _))
  refine ⟨τ, hτ, fun {c₂} hc₂ => ?_⟩
  obtain ⟨γ₅, hγ₅, -, HE⟩ := exists_gamma_stepRadii D₀ hp0 hq₁ (by linarith only [hpq]) (Cs := CA * ((L : ℝ) ^ e) ^ (4 : ℕ)) (c := min c₂ (min 𝔫.cly s₀)) (cθ := cθ) (ch := ch) (τr := 1) hf1 hCJ hCτ hk₁ hCk hk₃
    (by positivity) (by positivity) hcθ hch one_pos
  refine ⟨min γ₁ (min γ₃ γ₅), by positivity, (min_le_left _ _).trans_lt hγ₁1, fun γ hγ hγm s C hs hCL n hk E a t₀ n' γ₀ θ δ y εf R hE ha ht hn' hγe hθe hδe hye hεf hR => ?_⟩
  obtain ⟨⟨n1, n2, n3, n4, n5, n6, n7⟩, ⟨z1, z2, z3, z4⟩, z5, HN⟩ := HN γ hγ (hγm.trans (min_le_left _ _)) hs hCL hk hE hθe hδe hye hεf
  obtain ⟨⟨u1, u2, u3, u4⟩, -, HSm⟩ := HSm γ hγ (hγm.trans ((min_le_right _ _).trans (min_le_left _ _))) hs hk hE hδe rfl rfl
  obtain ⟨⟨v1, v2, v3⟩, ⟨-, -, -⟩, -, v5, v6, -⟩ := HE γ hγ (hγm.trans ((min_le_right _ _).trans (min_le_right _ _))) hs (by omega) hk ha ht (ν₁ := a) rfl (γ₀ := k₃ * a) rfl (θ := 5 / 4 * s.turnRadius C.k cθ (n + 1)) rfl hθe
  rw [← hn', ← hγe] at v5 v6
  have hn0 : 0 < n' := by rw [hn']; linarith only [v2]
  have hγ0 : 0 < γ₀ := by rw [hγe]; linarith only [v1, v2, v3]
  have hsum0 : 0 ≤ t₀ + n' + γ₀ := by linarith only [v1, hn0, hγ0]
  have hM1 : 1 ≤ ((L : ℝ) ^ e) := one_le_pow₀ hL1
  have hR1 : 1 ≤ R := by
    have h1 := one_le_pow₀ hM1 (n := 4)
    have h2 := mul_le_mul hact.2.2.1 h1 zero_le_one hCA0
    rw [hR]
    linarith only [h2, sq_nonneg E]
  rw [← hE, ← hR] at v6
  have hE2 : 1 + E ^ 2 ≤ 1 + R := by
    rw [hR]
    have h2 : 0 ≤ CA * ((L : ℝ) ^ e) ^ (4 : ℕ) := by positivity
    linarith only [h2]
  obtain ⟨-, -, a1, a2, a3⟩ := HR v1.le hn0.le hγ0.le (zero_le_one.trans hR1) (v6.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hδ1 : δ ≤ s.ϑ n := by
    have h1 := mul_le_mul_of_nonneg_right (le_max_right cJ 1) n4.le
    linarith only [h1, u3]
  refine ⟨n1, n2, n3, n4, by linarith only [hδ1, u2], n6, z1, z3, z4, n7, z5, fun {S T Dd rr} hSL hSM hTL hTM hDd hrr => ?_, u1, u2,
    (mul_le_mul_of_nonneg_right (le_max_left cJ 1) n4.le).trans u3, u4, v1, hn0, hγ0, v5.trans (min_le_left _ _), (mul_le_mul_of_nonneg_right hE2 hsum0).trans (v6.trans (min_le_left _ _)),
    v5.trans ((min_le_right _ _).trans (min_le_left _ _)), hR1, a1, a2, a3⟩
  obtain ⟨k1, E₁, k2, k3, k4, k5, k6, k7, k8⟩ := HN (S := S) (T := T) (CD := 𝔫.CD) (Dd := Dd) (rr := rr) (ε₂ := τ) hSL hSM (hCW T hTL) hDd (hKte T hTL hTM) hrr hτ.le le_rfl
  refine ⟨hR ▸ k1, ⟨E₁, k2, k3, k4, k5, k6⟩, ?_⟩
  rw [← hKs, mul_add]
  have h1 := mul_le_mul_of_nonneg_left k8 hKs0
  have h2 : Ks * (β / (Ks + 1)) ≤ β := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith only [hKs0])]
    linarith only [mul_comm Ks β, hβ]
  obtain ⟨h3, -⟩ := HSm (l₁ := Real.exp (-(𝔫.F.δI / 16 * rr))) (l₂ := 0) (e₁ := 0) (x := 0) hrr (by positivity) hCrr le_rfl (by rw [mul_zero]; exact hτs.le)
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hKtl T hTL hTM) (Real.exp_pos (-(𝔫.F.δI / 16 * rr))).le) (sq_nonneg (2 * K₂ * E + 1))) hKs0
  have h5 : Ks * (Ktl * Real.exp (-(𝔫.F.δI / 16 * rr)) * (2 * K₂ * E + 1) ^ 2) = Ks * Ktl * Real.exp (-(𝔫.F.δI / 16 * rr)) * (2 * K₂ * E + 1) ^ 2 := by ring
  exact (add_le_add (h1.trans h2) (h4.trans (h5.le.trans h3))).trans (two_mul β).ge

end CoreLean.WilsonLoop

end
