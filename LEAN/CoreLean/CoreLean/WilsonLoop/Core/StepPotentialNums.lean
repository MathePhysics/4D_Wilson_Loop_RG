module

public import CoreLean.WilsonLoop.Core.StepBoundaryNums
public import CoreLean.WilsonLoop.Core.StepPolymerNums
public import CoreLean.WilsonLoop.Core.OuterPotentials
public import CoreLean.WilsonLoop.Core.TailData

@[expose] public section

/-!
# The potentials of a step for small `γ`

Core (`BALABAN_CORE.tex`), the proof of `thm:step-density`, "The condition of the shifted data": the potentials `𝐕°` of a step have the bound `ε_𝒬 = C₁₀ε^fM^q` of their form, and
only this number is multiplied by `t² = (ϑ_n/g_n)²` in the constant of the shifted data; the other parts of `𝐕°` are bounded by a fixed small number. So the constant `ε'_V` is a fixed
number `τ`, for all small `γ`, and no condition on the exponents `p₀`, `q₀` beyond those of the parts arises.

* `tailEpsCst`, `ActNums.tailEps_le`, `tailEpsCst_congr`: the number `ε^t_V` of the tail is a constant times `e^{-δ_Γr/16}T₂t`.
* `exists_wM_le`: the Gaussian factor of the mean is small for large thresholds.
* `exists_gamma_potential`: **the numbers of `𝐕°` in the form of `densityPot_isPot`, `densityPot_isArgPotential_zero`, and `HasPart.innerPolymer`.**
-/

open Filter
open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedUnit RetainedSmallField WalkBridge WalkLocal PartitionUnity MultiscaleAverages WalkFamilies

namespace WilsonLoop

/-- The constant of the number `ε^t_V` of the tail. -/
def tailEpsCst (F : ActNums) (T : SeqDom) (CD M κ : ℝ) : ℝ :=
  |2 ^ 9 * (8 * M ^ 4) * (countND F.RW * F.gammaTailC T CD * T.toContSeq.c1 (1 / 2) (F.δI / 4) * Real.exp (45 * (4 / 5 * κ + 1)) * Real.exp (F.δI / 8 * diamC T F.RW)) * (5 / 3)|

theorem tailEpsCst_nonneg (F : ActNums) (T : SeqDom) (CD M κ : ℝ) : 0 ≤ tailEpsCst F T CD M κ := abs_nonneg _

/-- **The constant depends on the numbers `L` and `M` of the sequence only.** -/
theorem tailEpsCst_congr {T T' : SeqDom} (h : T.L = T'.L) (hm : T.mM = T'.mM) (F : ActNums) (CD M κ : ℝ) : tailEpsCst F T CD M κ = tailEpsCst F T' CD M κ := by
  unfold tailEpsCst diamC
  rw [c1_eq h, gammaTailC_congr h, h, hm]

/-- **The number of the tail.** -/
theorem _root_.CoreLean.WalkFamilies.ActNums.tailEps_le (F : ActNums) (T : SeqDom) (CD M κ r : ℝ) {t T₂ : ℝ} (ht : 0 ≤ t) (hT₂ : 0 ≤ T₂) :
    F.tailEps T CD M κ r t T₂ ≤ tailEpsCst F T CD M κ * Real.exp (-(F.δI / 16 * r)) * T₂ * t := by
  have e : Real.exp (-(F.δI / 16 * (r - 2 * diamC T F.RW))) = Real.exp (F.δI / 8 * diamC T F.RW) * Real.exp (-(F.δI / 16 * r)) := by
    rw [← Real.exp_add]; ring_nf
  have h0 : 0 ≤ Real.exp (-(F.δI / 16 * r)) * T₂ * t := by positivity
  unfold ActNums.tailEps tailEpsCst
  rw [e]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right (le_abs_self _) h0).trans_eq (by ring))
  ring

/-- **The Gaussian factor of the mean** is small for large thresholds. -/
theorem exists_wM_le {cA M τ : ℝ} (hcA : 0 < cA) (hM : 0 < M) (hτ : 0 < τ) : ∃ E₁ : ℝ, ∀ t, E₁ ≤ t → wM cA M t ≤ τ := by
  have hg : 0 < 2 / 9 * gam2 cA M := by unfold gam2; positivity
  have h1 : Tendsto (fun t : ℝ => Real.exp (-(2 / 9 * gam2 cA M * t ^ 2))) atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_pow_atTop two_ne_zero).const_mul_atTop hg)
  obtain ⟨E₁, hE₁⟩ := eventually_atTop.1 (h1.eventually_le_const hτ)
  refine ⟨E₁, fun t ht => le_trans (le_of_eq ?_) (hE₁ t ht)⟩
  unfold wM
  congr 1
  ring

/-- **The numbers of the potentials of a step for small `γ`.** Let `E = ϑ_n/g_n`, `T = 2K₂E + 1` the bound of the outer field, and `ε^f = (8/3 + 2K₂)ϑ_n`. The potentials have the
constants `(E₁, ε₁)`, whose number `ε₁` contains the bound of the form without a factor `E²`; with the number `ε^t_V` of the tail they satisfy the two conditions on the shifted data for
the constant `ε'_V = τ`, and the potentials at the inner field zero are at most `τ`. -/
theorem exists_gamma_potential (D : ThresholdData) (hp₀ : 0 < D.p₀) (hq₁ : D.q₁ = D.q₀) (𝔫 : FluctNums) (hC₁₀ : 0 < 𝔫.C₁₀) {M E₀ K₂ Kt cR εm τ : ℝ} (hM : 1 ≤ M) (hE₀ : 1 ≤ E₀)
    (hK₂ : 0 < K₂) (hKt : 0 ≤ Kt) (hcR : 0 < cR) (hεm : 0 < εm) (hτ : 0 < τ) :
    ∃ γ₅ : ℝ, 0 < γ₅ ∧ γ₅ < 1 ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ → ∀ {s : StepNumbers} {C : CubeSystem}, s.IsAdmissible { D with γ := γ, γ_pos := hγ } C →
      ∀ {n : ℕ}, n < C.k → ∀ {E T εf : ℝ}, E = s.ϑ n / s.g n → T = 2 * K₂ * E + 1 → εf = (8 / 3 + 2 * K₂) * s.ϑ n →
        (0 < εf ∧ εf ≤ εm ∧ s.g n * T ≤ εf ∧ s.g n * (5 / 3 * E + T) ≤ εf) ∧
        ∀ {ε₂ te : ℝ}, 0 ≤ ε₂ → ε₂ ≤ τ / 8 → 0 ≤ te → te ≤ Kt * Real.exp (-(cR * C.R (n + 1))) * T * E → ∃ E₁ : ℝ, 1 ≤ E₁ ∧
          E₀ * outerPotentialConst (𝔫.withThreshold εf) M (5 / 3 * E) T ≤ E₁ * (𝔫.C₁₀ * εf * M ^ 𝔫.q) ∧
          0 ≤ 𝔫.C₁₀ * εf * M ^ 𝔫.q + (𝔫.C₁₀ * E₀ * εf * M ^ 𝔫.q + ε₂) / E₁ ∧
          𝔫.C₁₀ * εf * M ^ 𝔫.q + (𝔫.C₁₀ * E₀ * εf * M ^ 𝔫.q + ε₂) / E₁ + te ≤ τ ∧
          (E₁ + 32 * M ^ (8 : ℕ) * E ^ 2) * (𝔫.C₁₀ * εf * M ^ 𝔫.q + (𝔫.C₁₀ * E₀ * εf * M ^ 𝔫.q + ε₂) / E₁ + te) ≤ E₀ * τ ∧
          E₀ * outerPotentialConst (𝔫.withThreshold εf) M (5 / 3 * E) T + (𝔫.C₁₀ * E₀ * εf * M ^ 𝔫.q + ε₂) ≤ τ := by
  have hA₁ := D.A₁_pos
  have hA₀ := D.A₀_pos
  have hM0 : 0 < M := by linarith only [hM]
  have hE00 : 0 < E₀ := by linarith only [hE₀]
  -- the constants
  obtain ⟨ca, hca⟩ : ∃ x : ℝ, x = 𝔫.C₁₀ * (8 / 3 + 2 * K₂) * M ^ 𝔫.q := ⟨_, rfl⟩
  have hca0 : 0 < ca := by rw [hca]; positivity
  obtain ⟨KX, hKX⟩ : ∃ x : ℝ, x = 64 * M ^ 8 * (2 * K₂ + 1) * (8 / 3 + 2 * K₂) := ⟨_, rfl⟩
  have hKX0 : 0 ≤ KX := by rw [hKX]; positivity
  obtain ⟨KK, hKK⟩ : ∃ x : ℝ, x = ca * (3 * (E₀ * (1 + KX)) + 96 * M ^ 8 + 3) := ⟨_, rfl⟩
  have hKK0 : 0 < KK := by rw [hKK]; positivity
  obtain ⟨σ, hσ, σ1, σ2⟩ : ∃ x : ℝ, 0 < x ∧ x ≤ τ / (2 * KK) ∧ x ≤ εm / (8 / 3 + 2 * K₂) := ⟨min _ _, by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨γ₁, g1, g1', H₁⟩ := exists_gamma_outer D hp₀ hq₁ (E₁ := 1) (Ct := Kt * (2 * K₂ + 1) / min 1 ca) hcR (by positivity) le_rfl one_pos
  obtain ⟨γ₂, g2, -, H₂⟩ := exists_gamma_of_eventually ((eventually_ge_atTop (1 : ℝ)).and (eventually_radius_le (3 * D.p₀) (div_pos hσ (pow_pos hA₁ 3))))
  refine ⟨min γ₁ γ₂, lt_min g1 g2, (min_le_left _ _).trans_lt g1', fun γ hγ hγ5 {s C} hs {n} hn {E T εf} hE hT hεf => ?_⟩
  obtain ⟨-, h2, -, h4, -⟩ := H₁ γ hγ (hγ5.trans (min_le_left _ _)) hs hn
  rw [← hE] at h2 h4
  have hx := hs.ĝ_pos n hn.le
  have hg : 0 < s.g n := hx.trans_le (hs.ĝ_le_g n hn.le)
  obtain ⟨hℓ1, h3⟩ := H₂ _ hx ((hs.ĝ_le n hn.le).trans (hγ5.trans (min_le_right _ _)))
  rw [← eq_exp_logInv hx] at h3
  have hE0 : 0 < E := by linarith only [h2]
  have hE2 : 1 ≤ E ^ 2 := one_le_pow₀ h2
  have hEE : E ≤ E ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hE0.le h2
  have hgE : s.g n * E = s.ϑ n := by rw [hE, mul_div_cancel₀ _ hg.ne']
  have hϑ0 : 0 < s.ϑ n := by rw [← hgE]; positivity
  have hgϑ : s.g n ≤ s.ϑ n := by rw [← hgE]; exact le_mul_of_one_le_right hg.le h2
  -- `ϑE² ≤ σ`
  have hϑ : s.ϑ n = D.A₁ * s.ĝ n * logInv (s.ĝ n) ^ D.p₀ := by
    have h8 : s.ε n = D.A₀ * s.ĝ n * logInv (s.ĝ n) ^ D.p₀ := hs.ε_eq n hn.le
    have h9 : s.ϑ n = D.A₁ / D.A₀ * s.ε n := hs.ϑ_eq n hn.le
    rw [h9, h8]; field_simp
  obtain ⟨y, hy⟩ : ∃ y, y = logInv (s.ĝ n) ^ D.p₀ := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; exact Real.rpow_pos_of_pos (by linarith only [hℓ1]) _
  have hy3 : logInv (s.ĝ n) ^ (3 * D.p₀) = y ^ 3 := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith only [hℓ1])]; congr 1; push_cast; ring
  rw [← hy] at hϑ
  rw [hy3] at h3
  have hEhi : E ≤ D.A₁ * y := by
    have h7 := mul_le_mul_of_nonneg_left (hs.ĝ_le_g n hn.le) (show 0 ≤ D.A₁ * y by positivity)
    refine le_of_mul_le_mul_right ?_ hg
    linarith only [h7, hgE, hϑ]
  have hϑE : s.ϑ n * E ^ 2 ≤ σ := by
    have h5 := (le_div_iff₀' (pow_pos hA₁ 3)).1 h3
    calc s.ϑ n * E ^ 2 ≤ s.ϑ n * (D.A₁ * y) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hE0.le hEhi 2) hϑ0.le
      _ = D.A₁ ^ 3 * (s.ĝ n * y ^ 3) := by rw [hϑ]; ring
      _ ≤ σ := h5
  have hϑσ : s.ϑ n ≤ σ := (le_mul_of_one_le_right hϑ0.le hE2).trans hϑE
  -- the bound of the form
  obtain ⟨a, ha⟩ : ∃ a, a = 𝔫.C₁₀ * εf * M ^ 𝔫.q := ⟨_, rfl⟩
  have haϑ : a = ca * s.ϑ n := by rw [ha, hεf, hca]; ring
  have ha0 : 0 < a := by rw [haϑ]; positivity
  have haE : a * E ^ 2 ≤ ca * σ := by rw [haϑ, mul_assoc]; exact mul_le_mul_of_nonneg_left hϑE hca0.le
  have haE1 : a ≤ a * E ^ 2 := le_mul_of_one_le_right ha0.le hE2
  have hKKσ : KK * σ ≤ τ / 2 := by
    have h5 := (le_div_iff₀' (by positivity)).1 σ1
    linarith only [h5]
  refine ⟨⟨by rw [hεf]; positivity, ?_, ?_, ?_⟩, fun {ε₂ te} hε₂ hε₂' hte hte' => ?_⟩
  · rw [hεf]
    exact (mul_le_mul_of_nonneg_left (hϑσ.trans σ2) (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
  · rw [hT, hεf]
    have h5 : s.g n * (2 * K₂ * E + 1) = 2 * K₂ * s.ϑ n + s.g n := by rw [← hgE]; ring
    linarith only [h5, hgϑ, hϑ0]
  · rw [hT, hεf]
    have h5 : s.g n * (5 / 3 * E + (2 * K₂ * E + 1)) = (5 / 3 + 2 * K₂) * s.ϑ n + s.g n := by rw [← hgE]; ring
    linarith only [h5, hgϑ]
  -- the outer field
  have hT0 : 0 < T := by rw [hT]; positivity
  have hTE : T ≤ (2 * K₂ + 1) * E := by rw [hT]; linarith only [h2]
  obtain ⟨X, hX⟩ : ∃ X, X = 64 * M ^ 8 * T * (5 / 3 * E + T) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hXE : X ≤ KX * E ^ 2 := by
    calc X ≤ 64 * M ^ 8 * ((2 * K₂ + 1) * E) * ((8 / 3 + 2 * K₂) * E) := by
          rw [hX]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hTE (by positivity)) (by linarith only [hTE]) (by positivity) (by positivity)
      _ = KX * E ^ 2 := by rw [hKX]; ring
  have hconst : outerPotentialConst (𝔫.withThreshold εf) M (5 / 3 * E) T = a * (1 + X) := by rw [ha, hX]; rfl
  have e1 : 𝔫.C₁₀ * E₀ * εf * M ^ 𝔫.q = a * E₀ := by rw [ha]; ring
  rw [hconst, e1, ← ha]
  -- the tail
  have hta : te ≤ a := by
    have hm : 0 < min 1 ca := lt_min one_pos hca0
    have h5 : Kt * Real.exp (-(cR * C.R (n + 1))) * T * E ≤ Kt * (2 * K₂ + 1) * Real.exp (-(cR * C.R (n + 1))) * E ^ 2 := by
      have h6 := mul_le_mul_of_nonneg_left hTE (show 0 ≤ Kt * Real.exp (-(cR * C.R (n + 1))) * E by positivity)
      linarith only [h6]
    have h6 : Kt * (2 * K₂ + 1) * Real.exp (-(cR * C.R (n + 1))) * E ^ 2 ≤ min 1 ca * s.ϑ n := by
      have h7 := mul_le_mul_of_nonneg_left h4 hm.le
      refine le_trans (le_of_eq ?_) h7
      field_simp
    rw [haϑ]
    exact hte'.trans (h5.trans (h6.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hϑ0.le)))
  -- the constant `E₁`
  obtain ⟨E₁, hE₁⟩ : ∃ E₁, E₁ = E₀ * (1 + X) + ε₂ / a := ⟨_, rfl⟩
  have hq0 : 0 ≤ ε₂ / a := div_nonneg hε₂ ha0.le
  have hE₁0 : E₀ ≤ E₀ * (1 + X) := le_mul_of_one_le_right hE00.le (by linarith only [hX0])
  have hE₁1 : 1 ≤ E₁ := by rw [hE₁]; linarith only [hE₀, hE₁0, hq0]
  have hE₁p : 0 < E₁ := by linarith only [hE₁1]
  have haE₁ : a * E₁ = a * (E₀ * (1 + X)) + ε₂ := by rw [hE₁, mul_add, mul_div_cancel₀ _ ha0.ne']
  have hrest : (a * E₀ + ε₂) / E₁ ≤ a := by
    rw [div_le_iff₀ hE₁p, haE₁]
    linarith only [mul_le_mul_of_nonneg_left hE₁0 ha0.le]
  have hrest0 : 0 ≤ (a * E₀ + ε₂) / E₁ := by positivity
  have h3a : a + (a * E₀ + ε₂) / E₁ + te ≤ 3 * a := by linarith only [hrest, hta]
  -- the sizes
  have hmain : 3 * (a * (E₀ * (1 + X))) + 96 * M ^ 8 * E ^ 2 * a + 3 * a ≤ τ / 2 := by
    have k1 : a * (E₀ * (1 + X)) ≤ E₀ * (1 + KX) * (a * E ^ 2) := by
      have k2 : 1 + X ≤ (1 + KX) * E ^ 2 := by linarith only [hXE, hE2]
      have k3 := mul_le_mul_of_nonneg_left k2 (mul_nonneg ha0.le hE00.le)
      linarith only [k3]
    have k4 := mul_le_mul_of_nonneg_left haE (show 0 ≤ 3 * (E₀ * (1 + KX)) + 96 * M ^ 8 + 3 by positivity)
    have k5 : (3 * (E₀ * (1 + KX)) + 96 * M ^ 8 + 3) * (ca * σ) = KK * σ := by rw [hKK]; ring
    linarith only [k1, k4, k5, hKKσ, haE1]
  have hτE : τ ≤ E₀ * τ := le_mul_of_one_le_left hτ.le hE₀
  have hp1 : 0 ≤ a * (E₀ * (1 + X)) := by positivity
  have hp2 : 0 ≤ 96 * M ^ 8 * E ^ 2 * a := by positivity
  refine ⟨E₁, hE₁1, ?_, by positivity, ?_, ?_, ?_⟩
  · have h5 : E₀ * (a * (1 + X)) = a * (E₀ * (1 + X)) := by ring
    linarith only [h5, haE₁, hε₂]
  · linarith only [h3a, hmain, hp1, hp2, hτ]
  · refine (mul_le_mul_of_nonneg_left h3a (by positivity)).trans ?_
    linarith only [haE₁, hmain, hε₂', hτE, ha0, hτ]
  · have h5 : E₀ * (a * (1 + X)) = a * (E₀ * (1 + X)) := by ring
    have h6 := mul_le_mul_of_nonneg_left hE₁0 ha0.le
    linarith only [h5, h6, hmain, hp1, hp2, hε₂', ha0, hτ]

end WilsonLoop

end CoreLean

end
