module

public import CoreLean.WilsonLoop.Core.DensityTermIn
public import CoreLean.WilsonLoop.Core.StepRadiiOf
public import CoreLean.WilsonLoop.Core.StepTurnRadii
public import CoreLean.StepActNums

@[expose] public section

/-!
# The radii of the arguments of a step for small `γ`

Core (`BALABAN_CORE.tex`), the proof of `thm:step-density` ("The conditions which hold for small `γ`"): the radii of all the scales `l ≤ n + 1` are at most those of the scale `n + 1`,
the moves of a step are small against the radii of rotation, of the boundary fields, and of the anchors of the density, and the threshold of the fluctuation field satisfies the two
conditions of `thm:small-field-step`; the last one needs `p₀ > ½`.

* `exists_gamma_radii_le`: the radii of the scales `l ≤ n + 1`; `exists_gamma_eps_le`: the thresholds against the radii; `exists_gamma_args`: **the numbers `t₀`, `n'`, `γ₀` of the arguments.**
* `exists_gamma_gauges`: **the regularity of the backgrounds against the numbers of the gauges and of the arguments.**
* `nearFactor_le_exp`: the factor of the terms near the anchors; `exists_gamma_moves`: **the numbers `StepMoveNums`.**
* `exists_gamma_thresholds`: the thresholds `ε^f = Kϑ_n`.
-/

open Finset Filter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-- **The radii increase with the scale** for small `γ`, and the thresholds `ε_l` are at most a multiple of `α_{0,l}`. -/
theorem exists_gamma_radii_le (D : ThresholdData) (hq₀ : 0 ≤ D.q₀) (hq₁ : D.q₁ = D.q₀) (hpq : D.p₀ ≤ D.q₀) :
    ∃ γ₅ : ℝ, 0 < γ₅ ∧ γ₅ < 1 ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ → ∀ {s : StepNumbers} {C : CubeSystem}, s.IsAdmissible { D with γ := γ, γ_pos := hγ } C →
      ∀ {l m : ℕ}, l ≤ m → m ≤ C.k → 0 < s.α₀ l ∧ s.α₀ l ≤ s.α₀ m ∧ 0 < s.α₁ l ∧ s.α₁ l ≤ s.α₁ m ∧ s.ε l ≤ D.A₀ / D.Cα₀ * s.α₀ l := by
  have hA₀ := D.A₀_pos
  have hC₀ := D.Cα₀_pos
  have hC₁ := D.Cα₁_pos
  refine ⟨Real.exp (-(D.q₀ + 1)), Real.exp_pos _, Real.exp_lt_one_iff.2 (by linarith only [hq₀]), fun γ hγ hγ5 {s C} hs {l m} hlm hm => ?_⟩
  have hγ1 : γ < 1 := hγ5.trans_lt (Real.exp_lt_one_iff.2 (by linarith only [hq₀]))
  have hγq : γ ≤ Real.exp (-D.q₀) := hγ5.trans (Real.exp_le_exp.2 (by linarith only []))
  have hl := hlm.trans hm
  have hx := hs.ĝ_pos l hl
  have hℓ : 1 ≤ logInv (s.ĝ l) := by
    have h1 : Real.log (s.ĝ l) ≤ -(D.q₀ + 1) := (Real.log_le_iff_le_exp hx).2 ((hs.ĝ_le l hl).trans hγ5)
    rw [logInv_eq]
    linarith only [h1, hq₀]
  have hℓ0 : 0 < logInv (s.ĝ l) := by linarith only [hℓ]
  have h0 : ∀ j ≤ C.k, s.α₀ j = D.Cα₀ * s.ĝ j * logInv (s.ĝ j) ^ D.q₀ := hs.α₀_eq
  have h1 : ∀ j ≤ C.k, s.α₁ j = D.Cα₁ * s.ĝ j * logInv (s.ĝ j) ^ D.q₀ := hq₁ ▸ hs.α₁_eq
  have hε : s.ε l = D.A₀ * s.ĝ l * logInv (s.ĝ l) ^ D.p₀ := hs.ε_eq l hl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h0 l hl]; exact mul_pos (mul_pos hC₀ hx) (Real.rpow_pos_of_pos hℓ0 _)
  · rw [h0 l hl, h0 m hm]; exact hs.radius_mono hγ1 hC₀.le hq₀ hγq hlm hm
  · rw [h1 l hl]; exact mul_pos (mul_pos hC₁ hx) (Real.rpow_pos_of_pos hℓ0 _)
  · rw [h1 l hl, h1 m hm]; exact hs.radius_mono hγ1 hC₁.le hq₀ hγq hlm hm
  · rw [hε, h0 l hl]
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hℓ hpq) (mul_pos hA₀ hx).le).trans (le_of_eq ?_)
    field_simp

/-- **The thresholds are small against the radii of all higher scales** for small `γ`: `ε_l ≤ ηα_{0,m}` for `l ≤ m`, since `p₀ < q₀`. -/
theorem exists_gamma_eps_le (D : ThresholdData) (hp₀ : 0 < D.p₀) (hq₁ : D.q₁ = D.q₀) (hpq : D.p₀ < D.q₀) {η : ℝ} (hη : 0 < η) :
    ∃ γ₅ : ℝ, 0 < γ₅ ∧ γ₅ < 1 ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ → ∀ {s : StepNumbers} {C : CubeSystem}, s.IsAdmissible { D with γ := γ, γ_pos := hγ } C →
      ∀ {l m : ℕ}, l ≤ m → m ≤ C.k → 0 < s.ε l ∧ s.ε l ≤ η * s.α₀ m := by
  have hA₀ := D.A₀_pos
  have hC₀ := D.Cα₀_pos
  obtain ⟨γ₁, hγ₁, hγ₁1, H₁⟩ := exists_gamma_radii_le D (hp₀.trans hpq).le hq₁ hpq.le
  obtain ⟨γ₂, hγ₂, -, H₂⟩ := exists_gamma_of_eventually ((eventually_neg_power_le (sub_neg.2 hpq) (div_pos (mul_pos hη hC₀) hA₀)).and (eventually_gt_atTop 0))
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, (min_le_left _ _).trans_lt hγ₁1, fun γ hγ hγ5 {s C} hs {l m} hlm hm => ?_⟩
  have hl := hlm.trans hm
  have hx := hs.ĝ_pos l hl
  obtain ⟨h1, hℓ⟩ := H₂ (s.ĝ l) hx ((hs.ĝ_le l hl).trans (hγ5.trans (min_le_right _ _)))
  have h2 := (H₁ γ hγ (hγ5.trans (min_le_left _ _)) hs hlm hm).2.1
  have hε : s.ε l = D.A₀ * s.ĝ l * logInv (s.ĝ l) ^ D.p₀ := hs.ε_eq l hl
  have hα : s.α₀ l = D.Cα₀ * s.ĝ l * logInv (s.ĝ l) ^ D.q₀ := hs.α₀_eq l hl
  have e : logInv (s.ĝ l) ^ D.p₀ = logInv (s.ĝ l) ^ (D.p₀ - D.q₀) * logInv (s.ĝ l) ^ D.q₀ := by rw [← Real.rpow_add hℓ, sub_add_cancel]
  have h3 : 0 ≤ D.A₀ * s.ĝ l * logInv (s.ĝ l) ^ D.q₀ := mul_nonneg (mul_pos hA₀ hx).le (Real.rpow_nonneg hℓ.le _)
  refine ⟨?_, (le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_right h1 h3).trans (le_of_eq ?_))).trans (mul_le_mul_of_nonneg_left h2 hη.le)⟩
  · rw [hε]; exact mul_pos (mul_pos hA₀ hx) (Real.rpow_pos_of_pos hℓ _)
  · rw [hε, e]; ring
  · rw [hα]; field_simp

/-- **The radii of the arguments of a step for small `γ`.** With `A = α_{0,n+1} + α_{1,n+1}` the numbers `t₀ = k₁A`, `n' = k₂A`, `γ₀ = k₃A` bound the corresponding multiples of the radii of
all the scales `l ≤ n + 1`, and they are small against every fixed number also after the multiplication by `1 + R`, where `R = (ϑ_n/g_n)² + C_s` is the radius of the parameters of the
walks. All the conditions of admissibility, of the uncut walks, and of the pair spaces on `t₀`, `n'`, `γ₀` are of this form. -/
theorem exists_gamma_args (D : ThresholdData) (hp₀ : 0 < D.p₀) (hq₁ : D.q₁ = D.q₀) (hpq : D.p₀ ≤ D.q₀) {k₁ k₂ k₃ Cs c : ℝ} (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃) (hCs : 0 ≤ Cs) (hc : 0 < c) :
    ∃ γ₅ : ℝ, 0 < γ₅ ∧ γ₅ < 1 ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ → ∀ {s : StepNumbers} {C : CubeSystem}, s.IsAdmissible { D with γ := γ, γ_pos := hγ } C →
      ∀ {n : ℕ}, n < C.k → ∀ {A : ℝ}, A = s.α₀ (n + 1) + s.α₁ (n + 1) → 0 < k₁ * A ∧ 0 < k₂ * A ∧ 0 < k₃ * A ∧
        (∀ l ≤ n + 1, 0 < s.α₀ l ∧ 0 < s.α₁ l ∧ s.α₀ l + s.α₁ l ≤ A ∧ s.ε l ≤ D.A₀ / D.Cα₀ * A) ∧
        k₁ * A + k₂ * A + k₃ * A ≤ c ∧ (1 + ((s.ϑ n / s.g n) ^ 2 + Cs)) * (k₁ * A + k₂ * A + k₃ * A) ≤ c := by
  have hA₀ := D.A₀_pos
  have hC₀ := D.Cα₀_pos
  obtain ⟨γ₁, g1, g1', H₁⟩ := exists_gamma_outer D hp₀ hq₁ (E₁ := 1) (cR := 1) (Ct := 0) (Cs := 1 + Cs) (cs := c / (k₁ + k₂ + k₃)) one_pos le_rfl (by positivity) (by positivity)
  obtain ⟨γ₂, g2, -, H₂⟩ := exists_gamma_radii_le D (hp₀.le.trans hpq) hq₁ hpq
  refine ⟨min γ₁ γ₂, lt_min g1 g2, (min_le_left _ _).trans_lt g1', fun γ hγ hγ5 {s C} hs {n} hn {A} hA => ?_⟩
  obtain ⟨-, -, -, -, h5⟩ := H₁ γ hγ (hγ5.trans (min_le_left _ _)) hs hn
  have H := fun (l : ℕ) (hl : l ≤ n + 1) => H₂ γ hγ (hγ5.trans (min_le_right _ _)) hs hl hn
  obtain ⟨a1, -, a2, -, -⟩ := H (n + 1) le_rfl
  have hA0 : 0 < A := by rw [hA]; exact add_pos a1 a2
  rw [← hA] at h5
  have h6 := (le_div_iff₀' (by positivity)).1 h5
  have hE : 0 ≤ (s.ϑ n / s.g n) ^ 2 := sq_nonneg _
  have h7 : 0 ≤ ((s.ϑ n / s.g n) ^ 2 + Cs) * (k₁ * A + k₂ * A + k₃ * A) := by positivity
  have h8 : (1 + ((s.ϑ n / s.g n) ^ 2 + Cs)) * (k₁ * A + k₂ * A + k₃ * A) ≤ c := by linarith only [h6]
  refine ⟨mul_pos h₁ hA0, mul_pos h₂ hA0, mul_pos h₃ hA0, fun l hl => ?_, by linarith only [h7, h8], h8⟩
  obtain ⟨b1, b2, b3, b4, b5⟩ := H l hl
  refine ⟨b1, b3, by rw [hA]; exact add_le_add b2 b4, b5.trans (mul_le_mul_of_nonneg_left ?_ (div_pos hA₀ hC₀).le)⟩
  rw [hA]
  linarith only [b2, a2]

/-- **The regularity of the backgrounds for small `γ`.** The plaquettes of a background are regular with the numbers `τ_l = K_τε_l`, which are small against the numbers of the gauges of the
cubes, against the radii `rρ_{0,l}` of the pairs, and against the numbers `A = α_{0,n+1} + α_{1,n+1}` of the arguments; the radii `ρ_{0,l}`, `ρ_{1,l}` are at most multiples of `A`. -/
theorem exists_gamma_gauges (D : ThresholdData) (hp₀ : 0 < D.p₀) (hq₁ : D.q₁ = D.q₀) (hpq : D.p₀ < D.q₀) {Kτ f Mb cg Cg r : ℝ} (hK : 0 < Kτ) (hf : 0 < f) (hMb : 0 < Mb) (hcg : 0 < cg)
    (hCg : 0 ≤ Cg) (hr : 0 < r) :
    ∃ γ₅ : ℝ, 0 < γ₅ ∧ γ₅ < 1 ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ → ∀ {s : StepNumbers} {C : CubeSystem}, s.IsAdmissible { D with γ := γ, γ_pos := hγ } C →
      ∀ {n : ℕ}, n < C.k → ∀ {τ ρ₀ ρ₁ : ℕ → ℝ}, (∀ l ≤ n + 1, τ l = Kτ * s.ε l) → (∀ l ≤ n + 1, ρ₀ l = s.α₀ l / f) → (∀ l ≤ n + 1, ρ₁ l = s.α₁ l / f) → ∀ l ≤ n + 1,
        (0 < τ l ∧ Mb * τ (l - 1) ≤ cg ∧ Cg * τ (l - 1) ≤ r * ρ₀ l) ∧ τ l ≤ s.α₀ (n + 1) + s.α₁ (n + 1) ∧ 0 < ρ₀ l ∧ 0 < ρ₁ l ∧
          ρ₀ l ≤ (s.α₀ (n + 1) + s.α₁ (n + 1)) / f ∧ ρ₁ l ≤ (s.α₀ (n + 1) + s.α₁ (n + 1)) / f := by
  obtain ⟨η, hη, η1, η2, η3⟩ : ∃ x : ℝ, 0 < x ∧ x ≤ 1 / Kτ ∧ x ≤ cg / (Mb * Kτ) ∧ x ≤ r / (f * (Cg + 1) * Kτ) := by
    refine ⟨min (1 / Kτ) (min (cg / (Mb * Kτ)) (r / (f * (Cg + 1) * Kτ))), by positivity, ?_⟩
    simp only [min_le_iff, le_refl, true_or, or_true, and_self]
  obtain ⟨γ₁, hγ₁, hγ₁1, H₁⟩ := exists_gamma_eps_le D hp₀ hq₁ hpq hη
  obtain ⟨γ₂, hγ₂, -, H₂⟩ := exists_gamma_args D hp₀ hq₁ hpq.le one_pos one_pos one_pos le_rfl one_pos
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, (min_le_left _ _).trans_lt hγ₁1, fun γ hγ hγ5 {s C} hs {n} hn {τ ρ₀ ρ₁} hτ hρ₀ hρ₁ l hl => ?_⟩
  obtain ⟨-, -, -, h1, h2, -⟩ := H₂ γ hγ (hγ5.trans (min_le_right _ _)) hs hn rfl
  have H : ∀ {l m : ℕ}, l ≤ m → m ≤ C.k → 0 < s.ε l ∧ s.ε l ≤ η * s.α₀ m := fun h h' => H₁ γ hγ (hγ5.trans (min_le_left _ _)) hs h h'
  obtain ⟨a0, a1, a2, -⟩ := h1 l hl
  obtain ⟨b0, b1, b2, -⟩ := h1 (n + 1) le_rfl
  have hl' : l - 1 ≤ n + 1 := (Nat.sub_le _ _).trans hl
  obtain ⟨e0, e1⟩ := H (Nat.sub_le l 1) (hl.trans hn)
  obtain ⟨e2, e3⟩ := H hl hn
  have hA1 : s.α₀ (n + 1) ≤ 1 := by linarith only [h2, b0, b1]
  have hl1 : s.α₀ l ≤ 1 := by linarith only [h2, a2, a1, b0, b1]
  have k1 : ∀ {x y : ℝ}, 0 ≤ y → x ≤ η * y → Kτ * x ≤ y := fun {x y} hy hx => by
    have h3 := (le_div_iff₀ hK).1 η1
    have h4 := mul_le_mul_of_nonneg_right h3 hy
    have h5 := mul_le_mul_of_nonneg_left hx hK.le
    linarith only [h4, h5]
  rw [hτ l hl, hτ (l - 1) hl', hρ₀ l hl, hρ₁ l hl]
  refine ⟨⟨mul_pos hK e2, ?_, ?_⟩, (k1 b0.le e3).trans (by linarith only [b1]), div_pos a0 hf, div_pos a1 hf, ?_, ?_⟩
  · have h3 := (le_div_iff₀ (mul_pos hMb hK)).1 η2
    have h4 : s.ε (l - 1) ≤ η := e1.trans (mul_le_of_le_one_right hη.le hl1)
    have h5 := mul_le_mul_of_nonneg_left h4 (mul_pos hMb hK).le
    linarith only [h3, h5]
  · have h3 := (le_div_iff₀ (by positivity : 0 < f * (Cg + 1) * Kτ)).1 η3
    rw [mul_div_assoc', le_div_iff₀ hf]
    have h4 := mul_le_mul_of_nonneg_right h3 a0.le
    have h5 := mul_le_mul_of_nonneg_left e1 (by positivity : 0 ≤ f * (Cg + 1) * Kτ)
    have h6 : 0 ≤ f * Kτ * s.ε (l - 1) := by positivity
    linarith only [h4, h5, h6]
  · exact div_le_div_of_nonneg_right (by linarith only [a2, a1]) hf.le
  · exact div_le_div_of_nonneg_right (by linarith only [a2, a0]) hf.le

/-- `√e(4/L)^e ≤ 1` for `L ≥ 8`. -/
theorem sqrt_mul_pow_le {L : ℝ} (hL : 8 ≤ L) (e : ℕ) : Real.sqrt e * (4 / L) ^ e ≤ 1 := by
  have h1 : (4 / L) ^ e ≤ (1 / 2 : ℝ) ^ e := pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (by linarith only [hL])).2 (by linarith only [hL])) e
  have h2 : Real.sqrt e ≤ 2 ^ e := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h3 : (e : ℝ) ≤ 2 ^ e := by exact_mod_cast (Nat.lt_two_pow_self (n := e)).le
    have h4 : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ one_le_two
    calc (e : ℝ) ≤ 2 ^ e := h3
      _ ≤ (2 ^ e) ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by positivity) h4
  calc Real.sqrt e * (4 / L) ^ e ≤ 2 ^ e * (1 / 2 : ℝ) ^ e := mul_le_mul h2 h1 (by positivity) (by positivity)
    _ = 1 := by rw [← mul_pow]; norm_num

open Lattices in
/-- **The factor of the terms near the anchors** is at most `e^{-δR_{n+1}/8}`. -/
theorem nearFactor_le_exp {C : CubeSystem} {S : SeqDom} (hSL : S.L = C.L) {F : RetainedUnit.WalkNums} (hδ : 0 < F.δ) (n : ℕ) :
    nearFactor S n F (4 * Label.reach C n) ≤ Real.exp (-(F.δ / 8 * C.R (n + 1))) := by
  have hL : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (Nat.pow_pos C.L_pos : 0 < C.L ^ C.eM)
  have hR : (0 : ℝ) ≤ C.R (n + 1) := Nat.cast_nonneg _
  have e : ((4 * Label.reach C n : ℕ) : ℝ) / (S.L : ℝ) ^ n = 4 * (C.M * C.R (n + 1) * C.L) := by
    rw [hSL, Label.reach]
    push_cast
    have : (0 : ℝ) < C.L := by linarith only [hL]
    field_simp
    ring
  unfold nearFactor
  rw [e]
  refine Real.exp_le_exp.2 ?_
  have h1 : (C.R (n + 1) : ℝ) ≤ C.M * C.R (n + 1) * C.L := by
    have h2 := mul_le_mul_of_nonneg_right hM hR
    have h3 := le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hM) hR) hL
    linarith only [h2, h3]
  have h4 := mul_le_mul_of_nonneg_left h1 hδ.le
  linarith only [h4]

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The numbers of the moves of a step for small `γ`**: the forms have numbers less than `t_* = c_tα_{0,n}`, and less than `t_*X` near the region of the large fields, with a factor
`0 < X ≤ e^{-c_RR_{n+1}}` as `nearFactor` (`nearFactor_le_exp`); the radii of the density are those of `thm:step-density`, and the numbers of the anchor condition are at least multiples of the radii `α_{0,m}`. -/
theorem exists_gamma_moves (D : ThresholdData) (hp₀ : 0 < D.p₀) (hq₀ : 0 ≤ D.q₀) (hq₁ : D.q₁ = D.q₀) (L : ℕ) (hL : 8 ≤ L) {cθ ch cR c₀ C₀ ct cρ cmv : ℝ} (hcθ : 0 < cθ) (hch : 0 < ch)
    (hcR : 0 < cR) (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀) (hct : 0 < ct) (hcρ : 0 < cρ) (hcmv : 0 < cmv) :
    ∃ γ₅ : ℝ, 0 < γ₅ ∧ γ₅ < 1 ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ → ∀ {s : StepNumbers} {C : CubeSystem}, s.IsAdmissible { D with γ := γ, γ_pos := hγ } C → C.L = L →
      ∀ {n : ℕ}, n < C.k → ∀ {c : DensityConstants C G} {θmv : ℕ → ℝ}, (∀ i, 1 ≤ i → i ≤ n + 1 → c.rotationRadius i = s.turnRadius C.k cθ i) →
        (∀ i, c.boundaryFieldRadius i = s.bdFieldRadius C.k ch i) → (∀ m, 1 ≤ m → m ≤ n → c.collection.ρ₂ m = cρ * s.α₀ m) → (∀ m, 1 ≤ m → m ≤ n → cmv * s.α₀ m ≤ θmv m) →
          ∀ {X : ℝ}, 0 < X → X ≤ Real.exp (-(cR * C.R (n + 1))) → StepMoveNums c n c₀ C₀ (ct * s.α₀ n) X θmv := by
  have hA₀ := D.A₀_pos
  have hC₀' := D.Cα₀_pos
  have hβ := D.β₀_pos
  have hL8 : (8 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith only [hL8]
  obtain ⟨ac, hac⟩ : ∃ x : ℝ, x = ((L : ℝ) ^ 2 * 2 ^ 14 * 2 ^ 7)⁻¹ := ⟨_, rfl⟩
  have hac0 : 0 < ac := by rw [hac]; positivity
  obtain ⟨γ₁, g1, g1', H₁⟩ := exists_gamma_turn D hp₀ hq₀ hcθ hch hcR (C₁ := 16 * (C₀ * ct)) (C₂ := 8 * (C₀ * ct)) (C₃ := 4 * (C₀ * ct) * (8 / 7) / (ac * cρ)) (by positivity) (by positivity)
    (by positivity) (show (0 : ℝ) < 1 / 16 by norm_num)
  obtain ⟨γ₂, g2, -, H₂⟩ := exists_gamma_outer D hp₀ hq₁ (E₁ := 2 + 8 * ct * (1 + D.β₀) / cmv) hcR le_rfl le_rfl one_pos
  obtain ⟨γ₃, g3, -, H₃⟩ := exists_gamma_of_eventually ((eventually_ge_atTop (1 : ℝ)).and
    (eventually_radius_le D.q₀ (show 0 < min (c₀ / (ct * D.Cα₀)) (1 / (ac * cρ * D.Cα₀)) by positivity)))
  refine ⟨min γ₁ (min γ₂ γ₃), by positivity, (min_le_left _ _).trans_lt g1', fun γ hγ hγ5 {s C} hs hCL {n} hn {c θmv} hrot hfld hcol hmv {X} hX0 hXe => ?_⟩
  have hγ1 : γ < 1 := (hγ5.trans (min_le_left _ _)).trans_lt g1'
  have hLR : (C.L : ℝ) = L := by rw [hCL]
  obtain ⟨r1, r2⟩ := H₁ γ hγ (hγ5.trans (min_le_left _ _)) hs (hCL ▸ (by norm_num : 4 ≤ 8).trans hL)
  replace r2 := r2 hn
  obtain ⟨h1, h2, h3, -, -⟩ := H₂ γ hγ (hγ5.trans ((min_le_right _ _).trans (min_le_left _ _))) hs hn
  -- the radii
  have hα : ∀ m ≤ C.k, 0 < s.α₀ m ∧ ct * s.α₀ m ≤ c₀ ∧ ac * (cρ * s.α₀ m) ≤ 1 := fun m hm => by
    have hx := hs.ĝ_pos m hm
    obtain ⟨hℓ, h4⟩ := H₃ _ hx ((hs.ĝ_le m hm).trans (hγ5.trans ((min_le_right _ _).trans (min_le_right _ _))))
    rw [← eq_exp_logInv hx] at h4
    have e : s.α₀ m = D.Cα₀ * (s.ĝ m * logInv (s.ĝ m) ^ D.q₀) := (hs.α₀_eq m hm).trans (mul_assoc _ _ _)
    have h5 := (le_div_iff₀' (by positivity)).1 (h4.trans (min_le_left _ _))
    have h6 := (le_div_iff₀' (by positivity)).1 (h4.trans (min_le_right _ _))
    refine ⟨?_, ?_, ?_⟩
    · rw [e]; exact mul_pos hC₀' (mul_pos hx (Real.rpow_pos_of_pos (by linarith only [hℓ]) _))
    · rw [e]; linarith only [h5]
    · rw [e]; linarith only [h6]
  have hαX : s.α₀ n * X ≤ s.α₀ n * Real.exp (-(cR * C.R (n + 1))) := mul_le_mul_of_nonneg_left hXe (hα n hn.le).1.le
  replace r2 := fun i (hi : 1 ≤ i) (hin : i ≤ n) => show 16 * (C₀ * ct) * s.α₀ n / (C.L : ℝ) ^ (n - i) ≤ s.turnRadius C.k cθ i * 2⁻¹ ^ (n - i) ∧
      8 * (C₀ * ct) * (s.α₀ n * X) / (C.L : ℝ) ^ (n - i) ≤ s.bdFieldRadius C.k ch i * 2⁻¹ ^ (n + 1 - i) ∧
      4 * (C₀ * ct) * (8 / 7) / (ac * cρ) * (s.α₀ n * X) / (C.L : ℝ) ^ (n - i) ≤ s.α₀ i * 2⁻¹ ^ (n + 1 - i) from
    ⟨(r2 i hi hin).1, (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hαX (by positivity)) (by positivity)).trans (r2 i hi hin).2.1,
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hαX (by positivity)) (by positivity)).trans (r2 i hi hin).2.2⟩
  replace h3 := hXe.trans h3
  obtain ⟨E, hE⟩ : ∃ E, E = s.ϑ n / s.g n := ⟨_, rfl⟩
  rw [← hE] at h1 h2 h3
  have hq : 0 ≤ 8 * ct * (1 + D.β₀) / cmv := by positivity
  have hE2 : 2 ≤ E := by linarith only [h1, hq]
  have hXE : X * E ≤ 1 := by
    have h4 := (le_div_iff₀ (by positivity)).1 h3
    have h5 : E ≤ E ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith only [h2]) h2
    exact (mul_le_mul_of_nonneg_left h5 hX0.le).trans h4
  have hXc : 8 * ct * (1 + D.β₀) * X ≤ cmv := by
    have h4 : 8 * ct * (1 + D.β₀) / cmv * X ≤ 1 := by
      have h5 := mul_le_mul_of_nonneg_left (show 8 * ct * (1 + D.β₀) / cmv ≤ E by linarith only [h1]) hX0.le
      linarith only [h5, hXE]
    rw [div_mul_eq_mul_div, div_le_one hcmv] at h4
    exact h4
  have hac' : C.anchorConst = ac := by unfold CubeSystem.anchorConst; rw [hac, hLR]
  have hαn := hα n hn.le
  refine ⟨hC₀, mul_nonneg hct.le hαn.1.le, hαn.2.1, hX0, ?_, fun i => ?_, fun i hi hin => ?_, fun i hi hin => ?_, fun i hin => ?_, fun m hm hmn => ?_, fun m hm hmn => ?_, fun m hm hmn => ?_,
    fun m hm hmn => ?_⟩
  · have h4 := mul_le_mul_of_nonneg_left hE2 hX0.le
    linarith only [h4, hXE]
  · rw [hfld]; exact (r1 i).2.2.2
  · rw [hrot i hi hin]; exact (r1 i).1
  · rw [hrot i hi (hin.trans n.le_succ)]
    refine le_trans (le_of_eq ?_) (r2 i hi hin).1
    ring
  · rw [hfld]
    have h4 := (r2 (i + 1) (Nat.succ_pos i) hin).2.1
    have h5 : 0 ≤ s.bdFieldRadius C.k ch (i + 1) * 2⁻¹ ^ (n + 1 - (i + 1)) := mul_nonneg (r1 (i + 1)).2.2.1.le (by positivity)
    have h6 : 8 * (C₀ * (ct * s.α₀ n * X / (C.L : ℝ) ^ (n - (i + 1)))) = 8 * (C₀ * ct) * (s.α₀ n * X) / (C.L : ℝ) ^ (n - (i + 1)) := by ring
    linarith only [h4, h5, h6]
  · -- the anchor condition
    refine le_trans ?_ (hmv m hm hmn)
    have hm0 := (hα m (hmn.trans hn.le)).1
    have hgrow : s.α₀ n * (4 / (C.L : ℝ)) ^ (n - m) ≤ (1 + D.β₀) * s.α₀ m := by
      rcases Nat.eq_or_lt_of_le hmn with h | h
      · subst h
        rw [Nat.sub_self, pow_zero, mul_one]
        exact le_mul_of_one_le_left hm0.le (by linarith only [hβ])
      · have h8 := hs.radius_le hγ1 hC₀'.le hq₀ h hn.le
        have e1 : s.α₀ m = D.Cα₀ * s.ĝ m * logInv (s.ĝ m) ^ D.q₀ := hs.α₀_eq m (hmn.trans hn.le)
        have e2 : s.α₀ n = D.Cα₀ * s.ĝ n * logInv (s.ĝ n) ^ D.q₀ := hs.α₀_eq n hn.le
        rw [← e1, ← e2, show (n : ℝ) - m = ((n - m : ℕ) : ℝ) by rw [Nat.cast_sub hmn]] at h8
        have h9 := sqrt_mul_pow_le hL8 (n - m)
        rw [hLR]
        calc s.α₀ n * (4 / (L : ℝ)) ^ (n - m) ≤ (1 + D.β₀) * Real.sqrt ((n - m : ℕ) : ℝ) * s.α₀ m * (4 / (L : ℝ)) ^ (n - m) := mul_le_mul_of_nonneg_right h8 (by positivity)
          _ = (1 + D.β₀) * s.α₀ m * (Real.sqrt ((n - m : ℕ) : ℝ) * (4 / (L : ℝ)) ^ (n - m)) := by ring
          _ ≤ (1 + D.β₀) * s.α₀ m := mul_le_of_le_one_right (by positivity) h9
    calc 8 * (ct * s.α₀ n * X) * (4 / (C.L : ℝ)) ^ (n - m) = 8 * ct * X * (s.α₀ n * (4 / (C.L : ℝ)) ^ (n - m)) := by ring
      _ ≤ 8 * ct * X * ((1 + D.β₀) * s.α₀ m) := mul_le_mul_of_nonneg_left hgrow (by positivity)
      _ = 8 * ct * (1 + D.β₀) * X * s.α₀ m := by ring
      _ ≤ cmv * s.α₀ m := mul_le_mul_of_nonneg_right hXc hm0.le
  · rw [hcol m hm hmn, hac']
    exact mul_pos hac0 (mul_pos hcρ (hα m (hmn.trans hn.le)).1)
  · rw [hcol m hm hmn, hac']
    exact (hα m (hmn.trans hn.le)).2.2
  · rw [hcol m hm hmn, hac']
    have hm0 := (hα m (hmn.trans hn.le)).1
    have h4 := (r2 m hm hmn).2.2
    have e : n + 1 - m = n - m + 1 := by omega
    rw [e, pow_succ] at h4
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 7 / 8 * (ac * cρ) by positivity)
    have h6 : 7 / 8 * (ac * cρ) * (4 * (C₀ * ct) * (8 / 7) / (ac * cρ) * (s.α₀ n * X) / (C.L : ℝ) ^ (n - m)) = 4 * (C₀ * (ct * s.α₀ n * X / (C.L : ℝ) ^ (n - m))) := by
      field_simp
    have h7 : 0 ≤ 7 / 8 * (ac * cρ) * (s.α₀ m * 2⁻¹ ^ (n - m)) := by positivity
    rw [h6] at h5
    linarith only [h5, h7]

/-- **The thresholds of the fluctuation field for small `γ`** (`thm:small-field-step`): `c₁ε^f` is small, and the Gaussian factor at `ε^f/g_n` is at most `ε^f`, for `ε^f = Kϑ_n`. -/
theorem exists_gamma_thresholds (D : ThresholdData) (hp₀ : 1 / 2 < D.p₀) {K c₁ b : ℝ} (hK : 0 < K) (hc₁ : 0 < c₁) (hb : 0 < b) :
    ∃ γ₅ : ℝ, 0 < γ₅ ∧ γ₅ < 1 ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ → ∀ {s : StepNumbers} {C : CubeSystem}, s.IsAdmissible { D with γ := γ, γ_pos := hγ } C →
      ∀ {n : ℕ}, n ≤ C.k → c₁ * (K * s.ϑ n) ≤ b ∧ Real.exp (-(K * s.ϑ n / s.g n) ^ (2 : ℕ) / c₁) ≤ K * s.ϑ n := by
  have hA₀ := D.A₀_pos
  have hA₁ := D.A₁_pos
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = K * (2 / 3 * D.A₁) := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  obtain ⟨γ₅, g5, g5', H⟩ := exists_gamma_of_eventually ((eventually_ge_atTop (1 : ℝ)).and ((eventually_radius_le D.p₀ (show 0 < b / (c₁ * K * D.A₁) by positivity)).and
    (((tendsto_rpow_atTop (show 0 < D.p₀ by linarith only [hp₀])).eventually_ge_atTop (1 / (K * D.A₁))).and
      ((tendsto_rpow_atTop (show 0 < 2 * D.p₀ - 1 by linarith only [hp₀])).eventually_ge_atTop (c₁ / (2 * B ^ 2))))))
  refine ⟨γ₅, g5, g5', fun γ hγ hγ5 {s C} hs {n} hn => ?_⟩
  have hx := hs.ĝ_pos n hn
  have hg : 0 < s.g n := hx.trans_le (hs.ĝ_le_g n hn)
  obtain ⟨hℓ, h1, h2, h3⟩ := H _ hx ((hs.ĝ_le n hn).trans hγ5)
  have hexp := eq_exp_logInv hx
  rw [← hexp] at h1
  have hϑ : s.ϑ n = D.A₁ * s.ĝ n * logInv (s.ĝ n) ^ D.p₀ := by
    have h8 : s.ε n = D.A₀ * s.ĝ n * logInv (s.ĝ n) ^ D.p₀ := hs.ε_eq n hn
    have h9 : s.ϑ n = D.A₁ / D.A₀ * s.ε n := hs.ϑ_eq n hn
    rw [h9, h8]; field_simp
  obtain ⟨ℓ, hℓd⟩ : ∃ ℓ, ℓ = logInv (s.ĝ n) := ⟨_, rfl⟩
  rw [← hℓd] at hℓ h1 h2 h3 hexp hϑ
  have hℓ0 : 0 < ℓ := by linarith only [hℓ]
  obtain ⟨y, hy⟩ : ∃ y, y = ℓ ^ D.p₀ := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; exact Real.rpow_pos_of_pos hℓ0 _
  have hyy : y ^ 2 = ℓ ^ (2 * D.p₀ - 1) * ℓ := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hℓ0.le]
    nth_rewrite 3 [← Real.rpow_one ℓ]
    rw [← Real.rpow_add hℓ0]
    congr 1; push_cast; ring
  rw [← hy] at h1 h2 hϑ
  refine ⟨?_, ?_⟩
  · have h4 := (le_div_iff₀' (by positivity)).1 h1
    rw [hϑ]
    linarith only [h4]
  · have hE : B * y ≤ K * s.ϑ n / s.g n := by
      have h5 : Real.sqrt (3 / 2) ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      have h6 : s.g n ≤ 3 / 2 * s.ĝ n := (hs.g_le_ĝ n hn).trans (mul_le_mul_of_nonneg_right h5 hx.le)
      rw [le_div_iff₀ hg, hB, hϑ]
      have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ K * (2 / 3 * D.A₁) * y by positivity)
      linarith only [h7]
    have h4 : c₁ * (1 / 2 * ℓ) ≤ (K * s.ϑ n / s.g n) ^ 2 := by
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hE 2)
      rw [mul_pow, hyy]
      have h5 := (div_le_iff₀' (by positivity)).1 h3
      have h6 := mul_le_mul_of_nonneg_right h5 hℓ0.le
      linarith only [h6]
    have h7 : -(K * s.ϑ n / s.g n) ^ 2 / c₁ ≤ -(1 / 2) * ℓ := by
      rw [div_le_iff₀ hc₁]
      linarith only [h4]
    refine (Real.exp_le_exp.2 h7).trans ?_
    rw [← hexp, hϑ]
    have h8 := (div_le_iff₀' (by positivity)).1 h2
    have h9 := mul_le_mul_of_nonneg_left h8 hx.le
    linarith only [h9]

end CoreLean.WilsonLoop

end
