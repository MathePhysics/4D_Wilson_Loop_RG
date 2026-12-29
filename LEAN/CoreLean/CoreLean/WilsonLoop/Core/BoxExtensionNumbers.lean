module

public import CoreLean.WilsonLoop.Core.BoxExpansionFamily

/-!
# The numbers of the extension of `I^r_X`

Core `prop:box-denominator`, "The extension": the conditions on the scales under which the integral
of the box is estimated at outer fields with plaquettes of the order `α_{0,n}`, moved by exponents
of the order `α_{1,n}`.  The size of the base of the exponent is here a multiple of
`ε₁ = D(M) (α_{0,n} + α_{1,n})` and not of `ε_n` as in `BoxExpansionNumbers.IntegralConditions`, and
half of the lower bound `κ''` of the form is left.

## Main definitions

* `CoreLean.WilsonLoop.BoxExpansionNumbers.ExtensionConditions`: the conditions.

## Main statements

* `CoreLean.WilsonLoop.AdmissibleConstants.eventually_box_boundary_le`: the linear term of `η_E`
  for a base of size one.
* `CoreLean.WilsonLoop.BoxExpansionNumbers.exists_extensionConditions`: they hold for small
  couplings, for every function `D(M)`.

## References

* Core, `prop:box-denominator` ("The integral", "The extension"), `def:parameters`.
-/

@[expose] public section

open Filter

open scoped Topology

namespace CoreLean.WilsonLoop

/-- **The linear term of `η_E` for a base of size one** (Core `prop:box-denominator`, "The
extension"): the factor `e^{-δ R_n}` of the boundary term beats `ε_n g_n⁻²`.  In
`AdmissibleConstants.eventually_box_linear_le` the base has the size `ε_n`. -/
theorem AdmissibleConstants.eventually_box_boundary_le (a : AdmissibleConstants) (B : ℕ)
    {C M₀ δ η : ℝ} (hC : 0 ≤ C) (hM₀ : 0 ≤ M₀) (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → ∀ n ≤ S.k, ∀ D : ℕ, D ≤ B →
        C * Real.exp (-(δ * S.R n)) * D * (M₀ * S.ε n / S.coupling n) / S.coupling n ≤ η := by
  have he := eventually_mul_exp_le_couplingThreshold 1 a.p₀ a.A₀_pos (half_pos hδ)
    (one_lt_two.trans_le a.two_le_r)
  filter_upwards [a.eventually_forall_ref he,
    a.eventually_mul_cube_div_sq_le (b := C * B * M₀) (by positivity) hη]
    with γ hγ hsmall S ĝ h hg n hn D hD
  have hR := hγ h hg n hn _ (h.log_rpow_le_R hn)
  rw [one_mul, ← h.ε_eq n hn] at hR
  have hε := S.ε_pos n hn
  have hc := h.coupling_pos hn
  have hR₂ : Real.exp (-(δ * S.R n)) ≤ S.ε n ^ 2 := by
    refine le_of_eq_of_le ?_ (pow_le_pow_left₀ (Real.exp_pos _).le hR 2)
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  refine le_trans ?_ (hsmall h hg n hn)
  calc
    _ ≤ C * S.ε n ^ 2 * B * (M₀ * S.ε n / S.coupling n) / S.coupling n := by gcongr
    _ = _ := by ring

namespace BoxExpansionNumbers

/-- **The conditions for the estimate of the integral at the complex outer fields** (Core
`prop:box-denominator`, "The extension") at the order `n` of the system `S`, with `D` bonds,
`d = dim 𝔤`, the multiplier `M₀` of the cut-offs, the radius `ε₁` of the outer fields, the numbers
`c₉`, `B₈` of `prop:free-data`, the bound `cα` of the radii of the space of pairs, and the constant
`Cσ` and the radius `rσ` of the Haar density. -/
structure ExtensionConditions (E : BoxExpansionNumbers) (N d : ℕ) (Cσ rσ M₀ c₉ B₈ cα ε₁ : ℝ)
    (S : ParameterSystem) (n D : ℕ) : Prop where
  radii_le : S.α₀ n + S.α₁ n ≤ cα
  /-- `prop:free-data` at the outer fields `e^{iB'} V`, `‖B'‖ ≤ ε₁`. -/
  pow_sixteen_le : B₈ * (S.M : ℝ) ^ 16 * (5 * ε₁) ≤ c₉
  pow_five_le : (S.M : ℝ) ^ 5 * S.R n * (5 * ε₁) ≤ c₉
  plaquette_le : B₈ * (S.M : ℝ) ^ 6 * (5 * ε₁) + 4 * ((1 + S.κs) * (M₀ * S.ε n)) ≤
    c₉ * (S.M : ℝ)⁻¹ ^ 10
  /-- `α + r ≤ 1`. -/
  size_add_radius_le : E.A * (S.M : ℝ) ^ 7 * ε₁ + E.r ≤ 1
  four_mul_cutoff_le : 4 * (M₀ * S.ε n) ≤ E.r
  two_mul_cutoff_lt : 2 * (M₀ * S.ε n) < Real.log 2
  cutoff_le : (1 + S.κs) * (M₀ * S.ε n) ≤ rσ
  /-- `η_E ≤ 1/4`. -/
  error_le : 2 * E.C₀ * (E.A * (S.M : ℝ) ^ 7 * ε₁) *
        Real.exp (-(3 * E.δ₂ * (S.M * S.R n))) * D * (M₀ * S.ε n / S.coupling n) / S.coupling n +
      32 * E.C_G * D * (M₀ * S.ε n) ^ 3 / (S.coupling n ^ 2 * E.r ^ 2) +
      Cσ * D * (M₀ * S.ε n) ^ 2 ≤ 1 / 4
  /-- The Gaussian mass outside the plateau of the cut-offs, for half of the lower bound. -/
  tail_le : 2 * (d : ℝ) * D * Real.exp (-((8 * (1600 * (S.M : ℝ)) ^ 5)⁻¹ / 2 *
      (M₀ * S.ε n / S.coupling n) ^ 2 / (2 * N * d))) ≤ 1 / 16
  cost_le : 1 / 2 * (d : ℝ) * D * (Real.log (2 * Real.pi) +
      max |Real.log ((8 * (1600 * (S.M : ℝ)) ^ 5)⁻¹ / 2)| |Real.log (E.C_H + 1)|) + 1 ≤
        (S.M : ℝ) ^ 5

/-- The cost of the Gaussian constant with half of the lower bound of the form: the additional
`log 2` is at most `log 2π`. -/
private theorem half_cost_le {d D M : ℕ} (hM : 0 < M) {C : ℝ}
    (h : 1 / 2 * (d : ℝ) * D * (Real.log (2 * Real.pi) +
      max (Real.log (8 * (1600 * (M : ℝ)) ^ 5)) |Real.log C|) + 1 ≤ 1 / 2 * (M : ℝ) ^ 5) :
    1 / 2 * (d : ℝ) * D * (Real.log (2 * Real.pi) +
      max |Real.log ((8 * (1600 * (M : ℝ)) ^ 5)⁻¹ / 2)| |Real.log C|) + 1 ≤ (M : ℝ) ^ 5 := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h₁ : 1 ≤ 8 * (1600 * (M : ℝ)) ^ 5 :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by linarith))
  have hlog : |Real.log ((8 * (1600 * (M : ℝ)) ^ 5)⁻¹ / 2)| =
      Real.log (8 * (1600 * (M : ℝ)) ^ 5) + Real.log 2 := by
    rw [Real.log_div (by positivity) two_ne_zero, Real.log_inv, ← neg_add', abs_neg,
      abs_of_nonneg (add_nonneg (Real.log_nonneg h₁) (Real.log_nonneg one_le_two))]
  have h2 : Real.log 2 ≤ Real.log (2 * Real.pi) :=
    Real.log_le_log two_pos (by linarith [Real.pi_gt_three])
  have h2' : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  set l := Real.log (8 * (1600 * (M : ℝ)) ^ 5)
  have hl : 0 ≤ l := Real.log_nonneg h₁
  have hm : max |Real.log ((8 * (1600 * (M : ℝ)) ^ 5)⁻¹ / 2)| |Real.log C| ≤
      max l |Real.log C| + Real.log 2 := by
    rw [hlog]
    exact max_le (by linarith [le_max_left l |Real.log C|])
      (by linarith [le_max_right l |Real.log C|])
  have hm₀ : 0 ≤ max l |Real.log C| := hl.trans (le_max_left _ _)
  calc
    _ ≤ 1 / 2 * (d : ℝ) * D * (2 * (Real.log (2 * Real.pi) + max l |Real.log C|)) + 2 := by
      gcongr
      · linarith
      · norm_num
    _ ≤ (M : ℝ) ^ 5 := by linarith

/-- **The choice of the constants of the extension** (Core `prop:box-denominator`, "The
extension"): first `M` large, then `M₀ A₀` large in terms of `M` if `p₀ = 0`, then the reference
couplings small in terms of `M`, `M₀` and the ratio `D(M)` of the radii.  `Mmin` and `ρmin` do not
depend on the function `D`. -/
theorem exists_extensionConditions (E : BoxExpansionNumbers) {N : ℕ} (hN : 0 < N) (d L : ℕ)
    {Cσ rσ c₉ B₈ cα : ℝ} (hCσ : 0 ≤ Cσ) (hrσ : 0 < rσ) (hc₉ : 0 < c₉) (hB₈ : 1 ≤ B₈)
    (hcα : 0 < cα) :
    ∃ (Mmin : ℕ) (ρmin : ℕ → ℝ), 0 < Mmin ∧ ∀ D : ℕ → ℝ, (∀ M, 0 ≤ D M) → ∀ M ≥ Mmin,
      ∀ M₀ > (0 : ℝ), ∀ a : AdmissibleConstants, 0 < a.p₀ ∨ a.p₀ = 0 ∧ ρmin M ≤ M₀ * a.A₀ →
      ∃ γ₀ > (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → S.M = M →
        S.L = L → S.κs ≤ 1 / 4 → ĝ S.k ≤ γ₀ → ∀ n ≤ S.k, ∀ b : ℕ, b ≤ 5 * (1600 * M) ^ 4 →
          E.ExtensionConditions N d Cσ rσ M₀ c₉ B₈ cα (D S.M * (S.α₀ n + S.α₁ n)) S n b := by
  obtain ⟨M₁, hM₁, hcost⟩ := exists_box_gaussian_log_cost_le d (E.C_H + 1) one_half_pos
  obtain ⟨M₂, ρmin, -, htail⟩ :=
    exists_box_gaussian_tail_le hN d (1 / 16) (by norm_num) 2 two_pos
  have hA := E.A_nonneg
  have hC₀ := E.C₀_nonneg
  have hCG := hC₀.trans E.C₀_le
  refine ⟨max M₁ M₂, ρmin, lt_max_of_lt_left hM₁, fun D hD M hM M₀ hM₀ a ha ↦ ?_⟩
  have hM' : 0 < M := hM₁.trans_le ((le_max_left _ _).trans hM)
  have hDM := hD M
  have hs : 0 < c₉ * (M : ℝ)⁻¹ ^ 10 := by positivity
  obtain ⟨γ₁, hγ₁, h₁⟩ := htail M ((le_max_right _ _).trans hM) M₀ hM₀ a ha
  -- the three terms of `η_E`
  obtain ⟨γ₂, hγ₂, hlin, hcub, hhaar⟩ := (eventually_mem_nhdsWithin.and
    ((a.eventually_box_boundary_le (5 * (1600 * M) ^ 4) (C := 2 * E.C₀) (δ := 3 * E.δ₂ * M)
      (η := 1 / 12) (by positivity) hM₀.le (by have := E.δ₂_pos; positivity) (by norm_num)).and
    ((a.eventually_box_cubic_le (5 * (1600 * M) ^ 4) E.r hCG hM₀.le
      (η := 1 / 12) (by norm_num)).and
    (a.eventually_box_haar_le (5 * (1600 * M) ^ 4) M₀ hCσ (η := 1 / 12) (by norm_num))))).exists
  -- one radius for the cut-offs, and one bound for the radii of the space of pairs
  obtain ⟨γ₃, hγ₃, h₃⟩ := a.exists_box_chart_radius (M₀ := M₀) hM₀
    (lt_min (lt_min (div_pos E.r_pos four_pos) hrσ)
      (lt_min (by norm_num : (0 : ℝ) < 1 / 4) (div_pos hs (by norm_num : (0 : ℝ) < 8))))
  obtain ⟨γ₄, hγ₄, h₄⟩ := a.exists_pairRadius_bound L
    (D := (512 * 801 * B₈ + E.A) * (M : ℝ) ^ 16 * D M) (by positivity)
    (lt_min (lt_min (half_pos hc₉) one_pos) (lt_min one_pos one_half_pos))
  obtain ⟨γ₅, hγ₅, h₅⟩ := a.exists_pairRadius_bound L (D := 1) zero_le_one hcα
  refine ⟨min γ₁ (min γ₂ (min γ₃ (min γ₄ γ₅))),
    lt_min hγ₁ (lt_min hγ₂ (lt_min hγ₃ (lt_min hγ₄ hγ₅))), ?_⟩
  rintro S ĝ hS rfl rfl hκ hg n hn b hb
  simp only [le_min_iff] at hg
  obtain ⟨hg₁, hg₂, hg₃, hg₄, hg₅⟩ := hg
  have hε := S.ε_pos n hn
  have hκ₀ := S.κs_pos
  have hα₀ := S.α₀_pos n hn
  have hα₁ := S.α₁_pos n hn
  have hR : (1 : ℝ) ≤ S.R n := by exact_mod_cast Nat.one_le_pow _ _ S.L_pos
  have hM1 : (1 : ℝ) ≤ S.M := by exact_mod_cast hM'
  have hc : 0 < M₀ * S.ε n := by positivity
  have hrad := h₃ hS hκ hg₃ n hn
  simp only [le_min_iff] at hrad
  obtain ⟨⟨hr₁, hr₂⟩, hr₃, hr₄⟩ := hrad
  have hc₁ : M₀ * S.ε n ≤ (1 + S.κs) * (M₀ * S.ε n) :=
    le_mul_of_one_le_left hc.le (by linarith)
  have hnum : BoxRadiusConditions S.M (S.R n) (D S.M * (S.α₀ n + S.α₁ n)) (c₉ / 2) B₈ 1 1 1 E.A :=
    .of_mul_le hM1 hR (by positivity) hB₈ hA le_rfl
      (le_of_eq_of_le (by ring) (h₄ hS rfl hg₄ n hn))
  have hr := E.r_le
  have hsize : E.A * (S.M : ℝ) ^ 7 * (D S.M * (S.α₀ n + S.α₁ n)) ≤ 1 / 2 := hnum.size_le
  refine
    { radii_le := (le_mul_of_one_le_left (by positivity) (by rwa [one_mul])).trans
        (h₅ hS rfl hg₅ n hn)
      pow_sixteen_le := hnum.pow_sixteen_le.trans (by linarith)
      pow_five_le := hnum.pow_five_le.trans (by linarith)
      plaquette_le := ?_
      size_add_radius_le := by linarith
      four_mul_cutoff_le := by linarith
      two_mul_cutoff_lt := by linarith [Real.log_two_gt_d9]
      cutoff_le := hr₂
      error_le := ?_
      tail_le := h₁ hS hg₁ n hn b hb
      cost_le := half_cost_le hM' (hcost S.M ((le_max_left _ _).trans hM) b hb) }
  · have h₆ : B₈ * (S.M : ℝ) ^ 6 * (5 * (D S.M * (S.α₀ n + S.α₁ n))) ≤
        c₉ * (S.M : ℝ)⁻¹ ^ 10 / 2 := by
      rw [inv_pow, ← div_eq_mul_inv, div_right_comm, le_div_iff₀ (by positivity)]
      exact le_of_eq_of_le (by ring) hnum.pow_sixteen_le
    linarith
  · have h₇ : 2 * E.C₀ * (E.A * (S.M : ℝ) ^ 7 * (D S.M * (S.α₀ n + S.α₁ n))) *
        Real.exp (-(3 * E.δ₂ * (S.M * S.R n))) * b * (M₀ * S.ε n / S.coupling n) /
          S.coupling n ≤ 1 / 12 := by
      have hcp := hS.coupling_pos hn
      refine le_trans ?_ (hlin hS hg₂ n hn b hb)
      have hα : 2 * E.C₀ * (E.A * (S.M : ℝ) ^ 7 * (D S.M * (S.α₀ n + S.α₁ n))) ≤ 2 * E.C₀ :=
        mul_le_of_le_one_right (by positivity) (by linarith)
      rw [← mul_assoc (3 * E.δ₂)]
      generalize 2 * E.C₀ * (E.A * (S.M : ℝ) ^ 7 * (D S.M * (S.α₀ n + S.α₁ n))) = x at hα ⊢
      gcongr
    linarith [hcub hS hg₂ n hn b hb, hhaar hS hg₂ n hn b hb]

end BoxExpansionNumbers

end CoreLean.WilsonLoop
