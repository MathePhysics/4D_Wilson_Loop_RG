module

public import CoreLean.WilsonLoop.Core.NewRFamily
public import CoreLean.WilsonLoop.Core.CreatedGamma
public import CoreLean.WilsonLoop.Core.CollectionDepths

@[expose] public section

/-!
# The radii of the constructions from the parameters

Core (`BALABAN_CORE.tex`), `eq:step-condition`, `eq:sets-in-spaces`, `lem:collection-depth`: the radii `ρ_{i,j} = α_{i,j}/f` and `ρ_{2,j} = cρ_{0,j}` of an admissible
system of parameters satisfy the hypotheses on the pairs of the constructions for small `γ`, and the pairs lie in the spaces with the radii `½f_Rα_{i,n+1}`.

* `StepNumbers.radii`: the radii; the scales above `k` have the radii of the scale `k`.
* `exists_gamma_radii`: they are valid, and the conditions `SetsInSpaces` hold.
* `exists_count_scales`: the number of the scales which are not yet collected is at most `a + b log ĝ_n^{-2}`.
-/

open Filter

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages WalkFamilies

/-- **The radii of the constructions** `ρ_{i,j} = α_{i,j}/f`, `ρ_{2,j} = cρ_{0,j}`. -/
def StepNumbers.radii (s : StepNumbers) (k : ℕ) (f c θ β CJ Cα : ℝ) : StepRadii where
  θ := θ
  β := β
  CJ := CJ
  Cα := Cα
  c := c
  ρ₀ i := s.α₀ (min i k) / f
  ρ₁ i := s.α₁ (min i k) / f

/-- A negative power of the logarithm is small. -/
theorem eventually_neg_power_le {q : ℝ} (hq : q < 0) {τ : ℝ} (hτ : 0 < τ) : ∀ᶠ ℓ : ℝ in atTop, ℓ ^ q ≤ τ := by
  have h := (tendsto_rpow_neg_atTop (neg_pos.2 hq)).eventually_le_const hτ
  rwa [neg_neg] at h

variable {D : ThresholdData} {s : StepNumbers} {C : CubeSystem}

/-- The growth of the radii `cĝ_i(log ĝ_i^{-2})^q`, continued by the constant above `k`. -/
theorem StepNumbers.IsAdmissible.radiusGrowth (h : s.IsAdmissible D C) (hγ : D.γ < 1) {c q f : ℝ} (hc : 0 ≤ c) (hq : 0 ≤ q) (hf : 0 < f) {α : ℕ → ℝ}
    (hα : ∀ j ≤ C.k, α j = c * s.ĝ j * logInv (s.ĝ j) ^ q) : (∀ i, 0 ≤ α (min i C.k) / f) ∧ RadiusGrowth fun i => α (min i C.k) / f := by
  have h0 : ∀ j ≤ C.k, 0 ≤ α j := fun j hj => by
    have h1 := h.ĝ_pos j hj
    rw [hα j hj]
    refine mul_nonneg (mul_nonneg hc h1.le) (Real.rpow_nonneg ?_ _)
    rw [logInv_eq]
    linarith only [Real.log_neg h1 ((h.ĝ_le j hj).trans_lt hγ)]
  have h1 : ∀ i, 0 ≤ α (min i C.k) / f := fun i => div_nonneg (h0 _ (min_le_right _ _)) hf.le
  refine ⟨h1, radiusGrowth_of_sqrt h1 (StepNumbers.one_add_β₀_sq (D := D)) fun i g hig => ?_⟩
  rw [Nat.cast_sub hig.le]
  have hb := D.β₀_pos
  have h2 : (1 : ℝ) ≤ (g : ℝ) - i := by
    have h3 : (i : ℝ) + 1 ≤ g := by exact_mod_cast hig
    linarith only [h3]
  have h4 : 1 ≤ Real.sqrt ((g : ℝ) - i) := Real.one_le_sqrt.2 h2
  rcases (min_le_min_right C.k hig.le).eq_or_lt with he | hlt
  · rw [← he]
    exact le_mul_of_one_le_left (h1 i) (one_le_mul_of_one_le_of_one_le (by linarith only [hb]) h4)
  · have h5 := h.radius_le hγ hc hq hlt (min_le_right g C.k)
    rw [← hα _ (min_le_right _ _), ← hα _ (min_le_right _ _)] at h5
    have h6 : ((min g C.k : ℕ) : ℝ) - (min i C.k : ℕ) ≤ (g : ℝ) - i := by
      have h7 : min g C.k + i ≤ g + min i C.k := by omega
      have h8 : ((min g C.k : ℕ) : ℝ) + i ≤ g + (min i C.k : ℕ) := by exact_mod_cast h7
      linarith only [h8]
    have h9 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h6) (show 0 ≤ 1 + D.β₀ by linarith only [hb])) (h0 _ (min_le_right i C.k))
    exact (div_le_div_of_nonneg_right (h5.trans h9) hf.le).trans_eq (mul_div_assoc _ _ _)

variable (D) in
/-- **The radii are valid, and the pairs of the constructions lie in the spaces of the new terms** (`eq:step-condition`, `eq:sets-in-spaces`), for small `γ`. The
margin `t` of the regular roots is at most a multiple of `ε̄`. -/
theorem exists_gamma_radii (hq₀ : 0 ≤ D.q₀) (hq₁ : D.q₁ = D.q₀) {N L mM m₁ R₁ : ℕ} (hN : 1 ≤ N) (hqr : D.p₀ + StepNumbers.rF D L + 1 < D.q₀) (hL : 1 ≤ L) (hmM : 1 ≤ mM) (hm₁ : m₁ ≤ mM)
    (hR₁ : L * (R₁ * L ^ m₁) ≤ L ^ mM) {θ β CJ Cα f c fR Ct c₅ cdl Crm : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 4) (hCJ : 1 ≤ CJ) (hCα : 1 ≤ Cα)
    (hc : 0 ≤ c) (hstep : (13 + 3 * (1024 * N)) * CJ * Cα * c ≤ θ * β / 4) (hCαα : D.Cα₀ ≤ Cα * D.Cα₁) (hf : 0 < f) (hfR : 0 < fR) (hff : 4 ≤ f * fR)
    (hfC : 8 * (Crm * D.Cα₁) ≤ f * fR * D.Cα₀) (hCt : 0 < Ct) (hc₅ : 0 < c₅) (hcdl : 0 < cdl) (hCrm : 0 < Crm) :
    ∃ γ₅ : ℝ, 0 < γ₅ ∧ γ₅ < 1 ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ → ∀ {s : StepNumbers} {C : CubeSystem}, s.IsAdmissible { D with γ := γ, γ_pos := hγ } C →
      (s.radii C.k f c θ β CJ Cα).IsValid N L ∧ ∀ {n : ℕ}, n < C.k → ∀ {S : SeqDom}, S.L = L → S.mM = mM → ∀ {t : ℕ → ℝ}, 0 < t (n + 1) →
        t (n + 1) ≤ Ct * s.εbar D L (n + 1) →
          SetsInSpaces N S n m₁ R₁ c₅ cdl Crm (s.radii C.k f c θ β CJ Cα) t (fR / 4 * s.α₀ (n + 1)) (fR / 4 * s.α₁ (n + 1)) (c * (s.α₀ n / f) / 2) := by
  have hC₀ := D.Cα₀_pos
  have hC₁ := D.Cα₁_pos
  have hA₀ := D.A₀_pos
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := zero_lt_one.trans_le hLR
  have hNR : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hN)
  have hM0 : (0 : ℝ) < (L : ℝ) ^ mM := pow_pos hL0 _
  obtain ⟨τ, hτ, τ1, τ2, τ3, τ4, τ5, τ6, τ7⟩ : ∃ x : ℝ, 0 < x ∧ x ≤ f / ((L : ℝ) ^ 2 * (1024 * Real.sqrt N)) ∧ x ≤ c₅ / (20 * (L : ℝ) ^ 4 * (L : ℝ) ^ mM) ∧
      x ≤ cdl / (2 * (L : ℝ) ^ mM) ∧ x ≤ cdl * f / (2 * (L : ℝ) ^ mM) ∧ x ≤ 1 / (512 * Real.sqrt N) ∧ x ≤ f / 512 ∧ x ≤ 1 := by
    refine ⟨min (f / ((L : ℝ) ^ 2 * (1024 * Real.sqrt N))) (min (c₅ / (20 * (L : ℝ) ^ 4 * (L : ℝ) ^ mM)) (min (cdl / (2 * (L : ℝ) ^ mM)) (min (cdl * f / (2 * (L : ℝ) ^ mM))
      (min (1 / (512 * Real.sqrt N)) (min (f / 512) 1))))), by positivity, ?_⟩
    simp only [min_le_iff, le_refl, true_or, or_true, and_self]
  -- the constant of `ε̄`
  obtain ⟨Ke, hKe⟩ : ∃ x : ℝ, x = Ct * ((2 : ℝ) ^ (7 + D.r) * (L : ℝ) ^ 2 * D.A₀) := ⟨_, rfl⟩
  have hKe0 : 0 < Ke := by rw [hKe]; positivity
  obtain ⟨γ₅, hγ₅, hγ1, H⟩ := exists_gamma_of_eventually ((eventually_ge_atTop (1 : ℝ)).and ((eventually_radius_le D.q₀ (div_pos hτ hC₀)).and
    ((eventually_radius_le D.q₀ (div_pos hτ hC₁)).and (eventually_neg_power_le (show D.p₀ + StepNumbers.rF D L + 1 - D.q₀ < 0 by linarith only [hqr])
      (div_pos (mul_pos (lt_min one_pos (div_pos hfR (mul_pos (by norm_num : (0 : ℝ) < 8) hCrm))) hC₀) hKe0)))))
  refine ⟨γ₅, hγ₅, hγ1, fun γ hγ hγ5 {s C} hs => ?_⟩
  have hγl : γ < 1 := hγ5.trans_lt hγ1
  have hα₀ : ∀ j ≤ C.k, s.α₀ j = D.Cα₀ * s.ĝ j * logInv (s.ĝ j) ^ D.q₀ := hs.α₀_eq
  have hα₁ : ∀ j ≤ C.k, s.α₁ j = D.Cα₁ * s.ĝ j * logInv (s.ĝ j) ^ D.q₀ := fun j hj => hq₁ ▸ hs.α₁_eq j hj
  have hsm : ∀ j ≤ C.k, 0 < s.α₀ j ∧ s.α₀ j ≤ τ ∧ s.α₁ j ≤ τ ∧ s.α₁ j = D.Cα₁ / D.Cα₀ * s.α₀ j := fun j hj => by
    have hx := hs.ĝ_pos j hj
    obtain ⟨h1, h2, h3, -⟩ := H _ hx ((hs.ĝ_le j hj).trans hγ5)
    rw [← eq_exp_logInv hx] at h2 h3
    rw [hα₀ j hj, hα₁ j hj]
    refine ⟨mul_pos (mul_pos hC₀ hx) (Real.rpow_pos_of_pos (zero_lt_one.trans_le h1) _), ?_, ?_, by field_simp⟩
    · rw [mul_assoc]; exact (le_div_iff₀' hC₀).1 h2
    · rw [mul_assoc]; exact (le_div_iff₀' hC₁).1 h3
  have g₀ := hs.radiusGrowth hγl hC₀.le hq₀ hf hα₀
  have g₁ := hs.radiusGrowth hγl hC₁.le hq₀ hf hα₁
  have hV : (s.radii C.k f c θ β CJ Cα).IsValid N L :=
    { half_le := hθ, lt_one := hθ1, β_nonneg := hβ0, β_le := hβ, one_le_CJ := hCJ, one_le_Cα := hCα, c_nonneg := hc, ρ₀_nonneg := g₀.1, ρ₁_nonneg := g₁.1
      growth₀ := g₀.2, growth₁ := g₁.2, step := hstep
      ρ₀_le := fun i => by
        obtain ⟨h1, -, -, h2⟩ := hsm _ (min_le_right i C.k)
        show s.α₀ (min i C.k) / f ≤ Cα * (s.α₁ (min i C.k) / f)
        rw [← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ hf.le
        rw [h2, ← mul_assoc, ← mul_div_assoc]
        exact le_mul_of_one_le_left h1.le ((one_le_div hC₀).2 hCαα)
      small := fun i => by
        obtain ⟨-, h1, h2, -⟩ := hsm _ (min_le_right i C.k)
        show (L : ℝ) ^ 2 * (s.α₀ (min i C.k) / f + s.α₁ (min i C.k) / f) ≤ 1 / (512 * Real.sqrt N)
        have h3 := (le_div_iff₀' (by positivity)).1 τ1
        rw [← add_div, ← mul_div_assoc, div_le_div_iff₀ hf (by positivity)]
        have h4 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (show 0 ≤ (L : ℝ) ^ 2 * (512 * Real.sqrt N) by positivity)
        linarith only [h3, h4] }
  refine ⟨hV, fun {n} hn {S} eL eM {t} ht hte => ?_⟩
  obtain ⟨a0, a0', a1', a1⟩ := hsm (n + 1) hn
  obtain ⟨hn0, -⟩ := hsm n hn.le
  have hmin : min (n + 1) C.k = n + 1 := min_eq_left hn
  -- the margin
  have hm : t (n + 1) ≤ min 1 (fR / (8 * Crm)) * s.α₀ (n + 1) := by
    have hx := hs.ĝ_pos (n + 1) hn
    obtain ⟨h1, -, -, h2⟩ := H _ hx ((hs.ĝ_le (n + 1) hn).trans hγ5)
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = logInv (s.ĝ (n + 1)) := ⟨_, rfl⟩
    rw [← hℓ] at h1 h2
    have hℓ0 : 0 < ℓ := zero_lt_one.trans_le h1
    have hε : s.ε (n + 1) = D.A₀ * s.ĝ (n + 1) * logInv (s.ĝ (n + 1)) ^ D.p₀ := hs.ε_eq (n + 1) hn
    have h3 : Ct * s.εbar D L (n + 1) = Ke * ℓ ^ (D.p₀ + StepNumbers.rF D L + 1 - D.q₀) * (s.ĝ (n + 1) * ℓ ^ D.q₀) := by
      have h4 : ℓ ^ (D.p₀ + StepNumbers.rF D L + 1 - D.q₀) * ℓ ^ D.q₀ = ℓ ^ D.p₀ * ℓ ^ StepNumbers.rF D L * ℓ := by
        rw [← Real.rpow_add hℓ0, sub_add_cancel, Real.rpow_add hℓ0, Real.rpow_add hℓ0, Real.rpow_one]
      unfold StepNumbers.εbar StepNumbers.δbar CoreLean.WilsonLoop.cascadeCoeff
      rw [hε, ← hℓ, hKe]
      calc _ = Ct * ((2 : ℝ) ^ (7 + D.r) * (L : ℝ) ^ 2 * D.A₀) * s.ĝ (n + 1) * (ℓ ^ D.p₀ * ℓ ^ StepNumbers.rF D L * ℓ) := by ring
        _ = _ := by rw [← h4]; ring
    have h5 := (le_div_iff₀' hKe0).1 h2
    have h6 : 0 ≤ s.ĝ (n + 1) * ℓ ^ D.q₀ := mul_nonneg hx.le (Real.rpow_nonneg hℓ0.le _)
    refine hte.trans (h3.trans_le ((mul_le_mul_of_nonneg_right h5 h6).trans_eq ?_))
    rw [hα₀ (n + 1) hn, ← hℓ]
    ring
  have hm1 : t (n + 1) ≤ τ := (hm.trans (mul_le_of_le_one_left a0.le (min_le_left _ _))).trans a0'
  have hm2 : Crm * t (n + 1) ≤ fR / 8 * s.α₀ (n + 1) := by
    have h1 := mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) a0.le)) hCrm.le
    refine h1.trans (le_of_eq ?_)
    field_simp
  have hr1 : (s.radii C.k f c θ β CJ Cα).ρ₁ (n + 1) = s.α₁ (n + 1) / f := by show s.α₁ (min (n + 1) C.k) / f = _; rw [hmin]
  have hr0 : (s.radii C.k f c θ β CJ Cα).ρ₀ (n + 1) = s.α₀ (n + 1) / f := by show s.α₀ (min (n + 1) C.k) / f = _; rw [hmin]
  have a1p : 0 < s.α₁ (n + 1) := by rw [a1]; positivity
  have hff' : 1 / f ≤ fR / 4 := by rw [div_le_div_iff₀ hf (by norm_num)]; linarith only [hff]
  exact
    { valid := by rw [eL]; exact hV
      one_le := by rw [eM]; exact hmM
      m₁_le := by rw [eM]; exact hm₁
      box := by rw [eL, eM]; exact hR₁
      t_pos := ht
      ρ₁_pos := by rw [hr1]; positivity
      layer := by
        rw [eM, eL]
        exact (mul_le_mul_of_nonneg_left (hm1.trans τ2) (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
      derived := by
        rw [eM, eL, hr1]
        have h1 := (le_div_iff₀' (by positivity)).1 (hm1.trans τ3)
        have h2 : (L : ℝ) ^ mM * (s.α₁ (n + 1) / f) ≤ cdl / 2 := by
          have h3 := (le_div_iff₀' (by positivity)).1 (a1'.trans τ4)
          rw [← mul_div_assoc, div_le_iff₀ hf]
          linarith only [h3]
        linarith only [h1, h2]
      t_le := by
        have h1 := (le_div_iff₀' (by positivity)).1 (hm1.trans τ5)
        linarith only [h1]
      ρ₁_le := by
        rw [hr1, div_le_iff₀ hf]
        linarith only [a1', τ6]
      a₀_ge := by
        rw [hr1, a1]
        have h1 : Crm * (D.Cα₁ / D.Cα₀ * s.α₀ (n + 1) / f) ≤ fR / 8 * s.α₀ (n + 1) := by
          have h2 : Crm * (D.Cα₁ / D.Cα₀) / f ≤ fR / 8 := by
            rw [← mul_div_assoc, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith only [hfC]
          calc _ = Crm * (D.Cα₁ / D.Cα₀) / f * s.α₀ (n + 1) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right h2 a0.le
        linarith only [h1, hm2]
      a₁_ge := by
        rw [hr1, div_eq_mul_one_div, mul_comm]
        exact mul_le_mul_of_nonneg_right hff' a1p.le
      second := by
        rw [hr0]
        refine (div_le_self (by positivity) hCJ).trans ?_
        rw [div_eq_mul_one_div, mul_comm]
        exact mul_le_mul_of_nonneg_right hff' a0.le
      ts_le := by
        show c * (s.α₀ n / f) / 2 ≤ c * (s.α₀ (min n C.k) / f)
        rw [min_eq_left hn.le]
        exact half_le_self (by positivity) }

/-- **The number of the scales which are not yet collected** (`lem:collection-depth`) is at most `a + b log ĝ_n^{-2}`. -/
theorem exists_count_scales {R : CollectionRadii} (h : s.IsAdmissible D C) (hγ : D.γ ≤ Real.exp (-(1 / 2))) (hq₀ : 0 ≤ D.q₀) (hq₁ : 0 ≤ D.q₁) {f c : ℝ} (hf : 0 < f) (hc : 0 < c)
    (hρ₀ : ∀ j ≤ C.k, R.ρ₀ j = s.α₀ j / f) (hρ₁ : ∀ j ≤ C.k, R.ρ₁ j = s.α₁ j / f) (hρ₂ : ∀ j ≤ C.k, R.ρ₂ j = c * R.ρ₀ j) {n : ℕ} (hn : n ≤ C.k) :
    ∃ Ns : ℕ, 1 ≤ Ns ∧ (Ns : ℝ) ≤ 1 + Real.log (2 * R.depthConstant D C f c ^ 2) / Real.log C.L + 1 / Real.log C.L * logInv (s.ĝ n) ∧
      ∀ j ≤ n, n - j < R.depth C j → n < j + Ns := by
  have hL : 0 < Real.log C.L := zero_lt_one.trans_le (one_le_log_L C)
  have hgn := h.ĝ_pos n hn
  have hCD : 1 ≤ R.depthConstant D C f c := by
    have h1 : (3 : ℝ) ≤ C.L := by exact_mod_cast C.three_le_L
    exact (by linarith only [h1] : (1 : ℝ) ≤ C.L).trans (R.L_le_depthConstant f c)
  have hℓ : 0 ≤ logInv (s.ĝ n) := by
    rw [logInv_eq]
    have h1 : D.γ < 1 := hγ.trans_lt (Real.exp_lt_one_iff.2 (by norm_num))
    linarith only [Real.log_neg hgn ((h.ĝ_le n hn).trans_lt h1)]
  have e : Real.log (2 * R.depthConstant D C f c ^ 2 * (s.ĝ n)⁻¹ ^ 2) / Real.log C.L =
      Real.log (2 * R.depthConstant D C f c ^ 2) / Real.log C.L + 1 / Real.log C.L * logInv (s.ĝ n) := by
    rw [Real.log_mul (by positivity) (by positivity), logInv]
    ring
  have h0 : 0 ≤ Real.log (2 * R.depthConstant D C f c ^ 2) / Real.log C.L :=
    div_nonneg (Real.log_nonneg (by have := one_le_pow₀ hCD (n := 2); linarith only [this])) hL.le
  refine ⟨⌊Real.log (2 * R.depthConstant D C f c ^ 2) / Real.log C.L + 1 / Real.log C.L * logInv (s.ĝ n)⌋₊ + 1, Nat.le_add_left _ _, ?_, fun j hj hlt => ?_⟩
  · have h1 := Nat.floor_le (add_nonneg h0 (mul_nonneg (one_div_nonneg.2 hL.le) hℓ))
    push_cast
    linarith only [h1]
  · have h1 := R.sub_le_of_lt_depth h hγ hq₀ hq₁ hf hc hj hn (hρ₀ j (hj.trans hn)) (hρ₁ j (hj.trans hn)) (hρ₂ j (hj.trans hn)) hlt
    rw [e] at h1
    have h2 := Nat.le_floor h1
    omega

end CoreLean.WilsonLoop

end
