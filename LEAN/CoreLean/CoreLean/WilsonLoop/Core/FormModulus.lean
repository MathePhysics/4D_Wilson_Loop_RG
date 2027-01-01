module

public import CoreLean.WalkDomDiffGlue
public import CoreLean.WilsonLoop.Core.FlowCloseness
public import CoreLean.WilsonLoop.Core.ProductFormDifference

/-!
# The product of two forms, with a modulus of the first differences

A `1`-form `c` has the bound `q` at a site `x`, in the unit `a` and with the modulus `(r/M)^β`, if `N(c; x) ≤ q` and the
first differences of `c` change by at most `q(r/M)^β a⁻²` from `x` to a site at a distance `r ≤ M`, where `b = Ma₀ ≤ a`.
For the product `e^{ia₀X}e^{ia₀Y} = e^{ia₀𝔷}` the difference `𝔷 - Y` has such a bound which is linear in that of `X`, and
in which the modulus of `Y` occurs only with the small factor `N(X)`.  The fields near `x` are measured in the unit
`√(ab)`: this is what is known near the boundary of the support, where the first differences are not small in the unit
`a`.  The same holds for the conjugation `Ad_{e^{ia₀A}}D - D`, which is linear in both fields.

## Main statements

* `CoreLean.WilsonLoop.HasModulusAt.movedForm_sub_right`
* `CoreLean.WilsonLoop.HasModulusAt.conjForm_sub`

## References

* Core `lem:product`; `lem:collar-flow`, "(ii), the closeness" and "(ii), the Hölder supremum", on the commutators.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticeKappa

variable {N : ℕ} {G : GaugeGroup N} {S : Scales}

/-- **The bound `q` of a form at `x`** in the unit `a`, with the modulus `(r/M)^β` of its first differences at the
distances `r ≤ M` (Core, `eq:response`, `eq:flow-closeness`). -/
def HasModulusAt (β : ℝ) (U : Config N S.size) (c : Form1 N S.size) (a : ℝ) (M : ℕ) (x : Site S.size) (q : ℝ) : Prop :=
  unitNorm U c a x ≤ q ∧ ∀ z γ, IsShortest x z γ → d1 x z ≤ M →
    a ^ 2 * gradIncrement U c x z γ ≤ q * ((d1 x z : ℝ) / M) ^ β

/-- The conjugate `Ad_{e^{ia₀A}}D` of a form. -/
def conjForm (a₀ : ℝ) (A D : Form1 N S.size) : Form1 N S.size := fun μ x ↦
  Ad (expU ((Complex.I * (a₀ : ℂ)) • A μ x)) (D μ x)

variable {β a κ q : ℝ} {U : Config N S.size} {c c' : Form1 N S.size} {M : ℕ} {x : Site S.size}

theorem HasModulusAt.nonneg (ha : 0 ≤ a) (h : HasModulusAt β U c a M x q) : 0 ≤ q :=
  (unitNorm_nonneg ha).trans h.1

theorem HasModulusAt.mono {q' : ℝ} (h : HasModulusAt β U c a M x q) (hq : q ≤ q') : HasModulusAt β U c a M x q' :=
  ⟨h.1.trans hq, fun z γ hγ hd ↦ (h.2 z γ hγ hd).trans (mul_le_mul_of_nonneg_right hq (by positivity))⟩

theorem HasModulusAt.add {q' : ℝ} (ha : 0 ≤ a) (h : HasModulusAt β U c a M x q) (h' : HasModulusAt β U c' a M x q') :
    HasModulusAt β U (c + c') a M x (q + q') := by
  refine ⟨(unitNorm_add_le ha).trans (add_le_add h.1 h'.1), fun z γ hγ hd ↦ ?_⟩
  have h₁ := mul_le_mul_of_nonneg_left (gradIncrement_add_le (U := U) (c := c) (c' := c') (x := x) (z := z) (γ := γ))
    (sq_nonneg a)
  have h₂ := h.2 z γ hγ hd
  have h₃ := h'.2 z γ hγ hd
  linarith only [h₁, h₂, h₃]

theorem HasModulusAt.neg (h : HasModulusAt β U c a M x q) : HasModulusAt β U (-c) a M x q :=
  ⟨unitNorm_neg.trans_le h.1, fun z γ hγ hd ↦ by rw [gradIncrement_neg]; exact h.2 z γ hγ hd⟩

theorem HasModulusAt.smul (ha : 0 ≤ a) (h : HasModulusAt β U c a M x q) (w : ℂ) :
    HasModulusAt β U (w • c) a M x (‖w‖ * q) := by
  refine ⟨(unitNorm_smul_le ha w).trans (mul_le_mul_of_nonneg_left h.1 (norm_nonneg w)), fun z γ hγ hd ↦ ?_⟩
  have h₁ := mul_le_mul_of_nonneg_left (h.2 z γ hγ hd) (norm_nonneg w)
  rw [gradIncrement_smul_eq]
  linarith only [h₁]

/-- The norm of a form reads it on the bonds at `x` and at the neighbours `x + e_ν`. -/
theorem unitNorm_congr_star (h₀ : ∀ μ, c μ x = c' μ x) (h₁ : ∀ μ ν, c μ (x + unit _ ν) = c' μ (x + unit _ ν)) :
    unitNorm U c a x = unitNorm U c' a x := by
  simp only [unitNorm, gradU, Dfw, h₀, h₁]

/-- The increment of the first differences reads the form on the bonds at the two sites and at their neighbours. -/
theorem gradIncrement_congr_star {z : Site S.size} {γ : List (Bond S.size)} (h₀ : ∀ μ, c μ x = c' μ x)
    (h₁ : ∀ μ ν, c μ (x + unit _ ν) = c' μ (x + unit _ ν)) (h₂ : ∀ μ, c μ z = c' μ z)
    (h₃ : ∀ μ ν, c μ (z + unit _ ν) = c' μ (z + unit _ ν)) : gradIncrement U c x z γ = gradIncrement U c' x z γ := by
  simp only [gradIncrement, gradU, Dfw, h₀, h₁, h₂, h₃]

/-- The bound with a modulus reads the form on the bonds within the distance `M + 1` of `x`. -/
theorem HasModulusAt.congr (h : HasModulusAt β U c a M x q) (hc : ∀ μ y, d1 x y ≤ M + 1 → c' μ y = c μ y) :
    HasModulusAt β U c' a M x q := by
  have h₀ (z : Site S.size) (hz : d1 x z ≤ M) : (∀ μ, c' μ z = c μ z) ∧
      ∀ μ ν, c' μ (z + unit _ ν) = c μ (z + unit _ ν) :=
    ⟨fun μ ↦ hc μ z (hz.trans (Nat.le_succ _)), fun μ ν ↦ hc μ _
      ((Transports.d1_triangle x z _).trans (add_le_add hz (WalkLocal.d1_add_unit_le z ν)))⟩
  have hx := h₀ x (by rw [d1_self]; exact Nat.zero_le _)
  refine ⟨(unitNorm_congr_star hx.1 hx.2).trans_le h.1, fun z γ hγ hd ↦ ?_⟩
  rw [gradIncrement_congr_star hx.1 hx.2 (h₀ z hd).1 (h₀ z hd).2]
  exact h.2 z γ hγ hd

/-- The norm in the unit `κa` against that in the smaller unit `κ²a`. -/
theorem sq_mul_unitNorm_le (ha : 0 ≤ a) (hκ₁ : κ ≤ 1) :
    κ ^ 2 * unitNorm U c (κ * a) x ≤ unitNorm U c (κ ^ 2 * a) x := by
  unfold unitNorm
  have h₁ : κ ^ 2 * (κ * a) ≤ κ ^ 2 * a :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ha hκ₁) (sq_nonneg κ)
  have h₂ := mul_le_mul_of_nonneg_right h₁ (norm_nonneg (fun μ ↦ c μ x))
  linarith only [h₂]

/-- The norm in the unit `κa` is at most `κ` times that in the unit `a`, for `κ ≤ 1`. -/
theorem unitNorm_mul_unit_le' (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 1) : unitNorm U c (κ * a) x ≤ κ * unitNorm U c a x := by
  unfold unitNorm
  have h : κ ^ 2 ≤ κ := (sq κ).trans_le (mul_le_of_le_one_left hκ hκ₁)
  rw [mul_add, mul_pow]
  refine add_le_add (le_of_eq (by ring)) ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (sq_nonneg a)) (norm_nonneg _)

/-- **The norm of a form at the sites near `x`** is at most five times its bound at `x`. -/
theorem HasModulusAt.unitNorm_near_le [NeZero N] (hU : IsGField G U) (hβ : 0 ≤ β) (ha : 0 < a) (hM : 0 < M)
    (hMa : S.spacing 0 * M ≤ a) (h : HasModulusAt β U c a M x q) {p : Site S.size} (hp : d1 x p ≤ M) :
    unitNorm U c a p ≤ 5 * q := by
  have hq := h.nonneg ha.le
  have hM₀ : (0 : ℝ) < M := by exact_mod_cast hM
  have hgrad (w : Site S.size) (hw : d1 x w ≤ M) (i : Fin 4 × Fin 4) :
      a ^ 2 * ‖gradU (S.spacing 0 : ℂ) U c i w‖ ≤ 2 * q := by
    obtain ⟨γ, hγ⟩ := exists_shortest x w
    have h₁ : ((d1 x w : ℝ) / M) ^ β ≤ 1 :=
      Real.rpow_le_one (by positivity) (div_le_one_of_le₀ (by exact_mod_cast hw) hM₀.le) hβ
    have h₂ := (h.2 w γ hγ hw).trans (mul_le_of_le_one_right hq h₁)
    have h₃ : ‖Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U c i w) - gradU (S.spacing 0 : ℂ) U c i x‖ ≤
        gradIncrement U c x w γ :=
      norm_le_pi_norm (fun i ↦ Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U c i w) - gradU (S.spacing 0 : ℂ) U c i x) i
    have h₄ := norm_le_insert' (Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U c i w)) (gradU (S.spacing 0 : ℂ) U c i x)
    rw [G.opNorm_Ad (hU.hol_mem γ)] at h₄
    have h₅ := mul_le_mul_of_nonneg_left (h₄.trans (add_le_add le_rfl h₃)) (sq_nonneg a)
    have h₆ := (sq_mul_norm_gradU_le_unitNorm (U := U) (c := c) (x := x) ha.le i).trans h.1
    linarith only [h₂, h₅, h₆]
  obtain ⟨γ, hγ⟩ := exists_shortest x p
  refine (unitNorm_le_add ha.le (p := 3 * q) (q := 2 * q) (by positivity) (by positivity)
    (fun μ ↦ ?_) (hgrad p hp)).trans_eq (by ring)
  have h₁ := norm_transport_sub_le hU hγ (f := c μ) (δ := S.spacing 0 * (2 * q / a ^ 2)) fun w hw ν ↦ by
    rw [norm_Ad_sub_eq]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀' (by positivity)).2 (hgrad w (hw.trans hp) _)) (S.spacing_pos 0).le
  have h₂ := norm_le_insert' (Ad (U.hol γ) (c μ p)) (c μ x)
  rw [G.opNorm_Ad (hU.hol_mem γ)] at h₂
  have h₃ : S.spacing 0 * d1 x p ≤ a :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hp) (S.spacing_pos 0).le).trans hMa
  have h₄ := (mul_norm_le_unitNorm (U := U) (c := c) (x := x) ha.le μ).trans h.1
  have h₅ := mul_le_mul_of_nonneg_left (h₂.trans (add_le_add le_rfl h₁)) ha.le
  have h₆ : a * (d1 x p * (S.spacing 0 * (2 * q / a ^ 2))) = S.spacing 0 * d1 x p / a * (2 * q) := by field_simp
  have h₇ : S.spacing 0 * d1 x p / a * (2 * q) ≤ 1 * (2 * q) :=
    mul_le_mul_of_nonneg_right ((div_le_one ha).2 h₃) (by positivity)
  rw [mul_add, h₆] at h₅
  linarith only [h₄, h₅, h₇]

/-- The distance in the unit `κa`, for `a₀M = κ²a`, against the modulus. -/
private theorem spacing_mul_div_le (ha : 0 < a) (hκ : 0 < κ) (hM : 0 < M) (hMa : S.spacing 0 * M = κ ^ 2 * a)
    (hβ : 0 < β) (hβ₁ : β ≤ 1) {z : Site S.size} (hd : d1 x z ≤ M) :
    S.spacing 0 * d1 x z / (κ * a) ≤ κ * ((d1 x z : ℝ) / M) ^ β := by
  have hM₀ : (0 : ℝ) < M := by exact_mod_cast hM
  have h₁ : S.spacing 0 * d1 x z / (κ * a) = κ * ((d1 x z : ℝ) / M) := by
    have h₂ : S.spacing 0 = κ ^ 2 * a / M := by rw [eq_div_iff hM₀.ne']; exact hMa
    rw [h₂]; field_simp
  rw [h₁]
  refine mul_le_mul_of_nonneg_left ?_ hκ.le
  have h₂ := Real.rpow_le_rpow_of_exponent_ge' (by positivity : 0 ≤ (d1 x z : ℝ) / M)
    (div_le_one_of_le₀ (by exact_mod_cast hd) hM₀.le) hβ.le hβ₁
  rwa [Real.rpow_one] at h₂

/-- **The form of a product with a small factor, with a modulus** (Core, `lem:product`): let `a₀M = κ²a`, let `X` have
the bound `q₁` at `x`, with `N(X; x) ≤ 1/128` and `N(X; ·) ≤ q₂` in the unit `κa` near `x`, and let `Y` be small in the
same units, with the modulus `k` of its first differences at `x`.  Then `𝔷 - Y` has the bound `66000(q₁ + q₂k)`. -/
theorem HasModulusAt.movedForm_sub_right [NeZero N] (hU : IsGField G U) (ha : 0 < a) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hM : 0 < M) (hMa : S.spacing 0 * M = κ ^ 2 * a) (hβ : 0 < β) (hβ₁ : β ≤ 1) {X Y : Form1 N S.size} {q₁ q₂ k : ℝ}
    (hq₁ : 0 < q₁) (hX : HasModulusAt β U X a M x q₁) (hXx : unitNorm U X a x ≤ 1 / 128) (hq₂ : 0 < q₂)
    (hq₂' : q₂ ≤ 1 / 128) (hXp : ∀ p, d1 x p ≤ M → unitNorm U X (κ * a) p ≤ q₂) (hYx : unitNorm U Y a x ≤ 1 / 128)
    (hYp : ∀ p, d1 x p ≤ M → unitNorm U Y (κ * a) p ≤ 1 / 128) (hk : 0 ≤ k)
    (hY : ∀ z γ, IsShortest x z γ → d1 x z ≤ M → a ^ 2 * gradIncrement U Y x z γ ≤ k * ((d1 x z : ℝ) / M) ^ β) :
    HasModulusAt β U (movedForm (S.spacing 0) X Y - Y) a M x (66000 * (q₁ + q₂ * k)) := by
  have h₀ := S.spacing_pos 0
  have hM₀ : (0 : ℝ) < M := by exact_mod_cast hM
  have hM₁ : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hab : S.spacing 0 ≤ κ ^ 2 * a := (le_mul_of_one_le_right h₀.le hM₁).trans_eq hMa
  have hκ₂ : κ ^ 2 ≤ κ := (sq κ).trans_le (mul_le_of_le_one_left hκ.le hκ₁)
  have hκa : S.spacing 0 ≤ κ * a := hab.trans (mul_le_mul_of_nonneg_right hκ₂ ha.le)
  have haa : S.spacing 0 ≤ a := hκa.trans (mul_le_of_le_one_left ha.le hκ₁)
  have hqk : 0 ≤ q₂ * k := by positivity
  refine ⟨?_, fun z γ hγ hd ↦ ?_⟩
  · have h₁ := unitNorm_movedForm_sub_right_le hU haa hXx le_rfl hYx
    linarith only [h₁, hX.1, hq₁, hqk]
  · rcases Nat.eq_zero_or_pos (d1 x z) with h0 | h0
    · rw [gradIncrement_of_d1_eq_zero hγ h0, mul_zero]; positivity
    have hd₀ : (0 : ℝ) < d1 x z := by exact_mod_cast h0
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = ((d1 x z : ℝ) / M) ^ β := ⟨_, rfl⟩
    have hρ₀ : 0 < ρ := by rw [hρ]; positivity
    obtain ⟨q, hq⟩ : ∃ q : ℝ, q = min q₂ (5 * κ * q₁) := ⟨_, rfl⟩
    have hq₀ : 0 < q := by rw [hq]; positivity
    have hqq₂ : q ≤ q₂ := hq ▸ min_le_left _ _
    have hqq₁ : q ≤ 5 * κ * q₁ := hq ▸ min_le_right _ _
    obtain ⟨ω, hω⟩ : ∃ ω : ℝ, ω = κ * ρ + κ ^ 2 * k * ρ + κ ^ 2 * q₁ * ρ / q := ⟨_, rfl⟩
    have w₁ : 0 ≤ κ * ρ := by positivity
    have w₂ : 0 ≤ κ ^ 2 * k * ρ := by positivity
    have w₃ : 0 ≤ κ ^ 2 * q₁ * ρ / q := by positivity
    have hqω : q * ω = q * (κ * ρ) + q * (κ ^ 2 * k * ρ) + κ ^ 2 * q₁ * ρ := by rw [hω]; field_simp
    have h₁ := spacing_mul_div_le ha hκ hM hMa hβ hβ₁ hd
    rw [← hρ] at h₁
    have h₂ := hX.2 z γ hγ hd
    have h₃ := hY z γ hγ hd
    rw [← hρ] at h₂ h₃ ⊢
    have h₄ := sq_mul_gradIncrement_movedForm_sub_right_le (X := X) (Y := Y) hU hκa hγ hq₀.le (hqq₂.trans hq₂')
      (fun p hp ↦ by
        rw [hq]
        refine le_min (hXp p (hp.trans hd)) ((unitNorm_mul_unit_le' hκ.le hκ₁).trans ?_)
        have h₅ := mul_le_mul_of_nonneg_left (hX.unitNorm_near_le hU hβ.le ha hM
          (hMa.trans_le (mul_le_of_le_one_left ha.le (hκ₂.trans hκ₁))) (hp.trans hd)) hκ.le
        linarith only [h₅])
      (fun p hp ↦ hYp p (hp.trans hd)) (ω := ω) (h₁.trans (by rw [hω]; linarith only [w₂, w₃]))
      (by
        rw [hqω, mul_pow]
        have h₅ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg κ)
        have h₆ : 0 ≤ q * (κ * ρ) := by positivity
        have h₇ : 0 ≤ q * (κ ^ 2 * k * ρ) := by positivity
        linarith only [h₅, h₆, h₇])
      (by
        rw [hω, mul_pow]
        have h₅ := mul_le_mul_of_nonneg_left h₃ (sq_nonneg κ)
        linarith only [h₅, w₁, w₃])
    have h₅ := mul_le_mul_of_nonneg_right hqq₁ w₁
    have h₆ := mul_le_mul_of_nonneg_right hqq₂ w₂
    have h₇ : κ ^ 2 * (a ^ 2 * gradIncrement U (movedForm (S.spacing 0) X Y - Y) x z γ) ≤
        κ ^ 2 * (66000 * (q₁ + q₂ * k) * ρ) := by
      rw [hqω, mul_pow] at h₄
      have h₈ : 0 ≤ κ ^ 2 * (q₂ * k) * ρ := by positivity
      linarith only [h₄, h₅, h₆, h₈]
    exact le_of_mul_le_mul_left h₇ (by positivity)

/-- **The conjugate as the form of two products**: `Ad_{e^{ia₀A}}D = -log(e^{ia₀A}e^{-ia₀𝔷})/(ia₀)` with
`e^{ia₀𝔷} = e^{ia₀A}e^{ia₀D}`, at a bond where the two fields are small. -/
theorem conjForm_apply_eq [NeZero N] {A D : Form1 N S.size} {μ : Fin 4} {y : Site S.size}
    (hA : S.spacing 0 * ‖A μ y‖ ≤ 1 / 1024) (hD : S.spacing 0 * ‖D μ y‖ ≤ 1 / 1024) :
    conjForm (S.spacing 0) A D μ y =
      (-movedForm (S.spacing 0) A (-movedForm (S.spacing 0) A D)) μ y := by
  have h₀ := S.spacing_pos 0
  have hac : (S.spacing 0 : ℂ) ≠ 0 := by exact_mod_cast h₀.ne'
  have nsm (X : Matrix (Fin N) (Fin N) ℂ) : ‖(S.spacing 0 : ℂ) • X‖ = S.spacing 0 * ‖X‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h₀.le]
  have hM := mul_norm_movedForm_le (le_refl (S.spacing 0)) hA hD (by norm_num) (by norm_num)
  have hM' : S.spacing 0 * ‖(-movedForm (S.spacing 0) A D) μ y‖ ≤ 1 / 256 := by
    rw [Pi.neg_apply, Pi.neg_apply, norm_neg]; linarith only [hM]
  have hP := mul_norm_movedForm_le (le_refl (S.spacing 0)) hA hM' (by norm_num) le_rfl
  have hC : S.spacing 0 * ‖conjForm (S.spacing 0) A D μ y‖ < 1 / 4 := by
    have h₁ := norm_Ad_expU_sub_self_le (N := N) ((S.spacing 0 : ℂ) • D μ y) (X := (S.spacing 0 : ℂ) • A μ y)
      (by rw [nsm]; linarith only [hA])
    rw [smul_smul, nsm, nsm, Ad_smul] at h₁
    have h₂ := norm_le_norm_sub_add ((S.spacing 0 : ℂ) • Ad (expU ((Complex.I * (S.spacing 0 : ℂ)) • A μ y)) (D μ y))
      ((S.spacing 0 : ℂ) • D μ y)
    rw [nsm, nsm] at h₂
    have h₃ := mul_le_mul hD hA (by positivity) (by norm_num)
    change S.spacing 0 * ‖Ad (expU ((Complex.I * (S.spacing 0 : ℂ)) • A μ y)) (D μ y)‖ < 1 / 4
    linarith only [h₁, h₂, h₃, hD]
  refine (smul_right_injective _ hac) (eq_of_expU_I_smul_eq_of_small (N := N) ((nsm _).trans_lt hC) ?_ ?_)
  · rw [nsm, Pi.neg_apply, Pi.neg_apply, norm_neg]; linarith only [hP]
  · have e₁ := expU_movedForm (A := A) (A' := D) (μ := μ) (x := y) (by linarith only [hA]) (by linarith only [hD])
    have e₂ := expU_movedForm (A := A) (A' := -movedForm (S.spacing 0) A D) (μ := μ) (x := y)
      (by linarith only [hA]) (by linarith only [hM'])
    rw [Pi.neg_apply, Pi.neg_apply, smul_neg, ← CoreLean.expU_inv, e₁] at e₂
    rw [smul_smul, smul_smul, Pi.neg_apply, Pi.neg_apply, smul_neg, ← CoreLean.expU_inv, e₂, conjForm, ← Ad_smul,
      RelativeAverage.expU_Ad]
    group

section Small

variable {A D : Form1 N S.size} {a' : ℝ}

/-- The values near a site, in the unit `a₀`. -/
private theorem star_values [NeZero N] (hU : IsGField G U) (ha : S.spacing 0 ≤ a') {t : ℝ} {p : Site S.size}
    (h : unitNorm U c a' p ≤ t) : (∀ μ, S.spacing 0 * ‖c μ p‖ ≤ t) ∧
      ∀ μ ν, S.spacing 0 * ‖c μ (p + unit _ ν)‖ ≤ t :=
  ⟨fun μ ↦ (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans
      ((mul_norm_le_unitNorm ((S.spacing_pos 0).le.trans ha) μ).trans h),
    fun μ ν ↦ (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans ((mul_norm_add_unit_le hU ha ν μ).trans h)⟩

/-- The difference `Ad_{e^{ia₀A}}D - D` as a sum of two differences of products. -/
private theorem conj_sub_eq : -movedForm (S.spacing 0) A (-movedForm (S.spacing 0) A D) - D =
    (movedForm (S.spacing 0) A D - D) +
      -(movedForm (S.spacing 0) A (-movedForm (S.spacing 0) A D) - -movedForm (S.spacing 0) A D) := by abel

/-- The conjugate of a small field at a site. -/
theorem unitNorm_conj_small [NeZero N] (hU : IsGField G U) (ha : S.spacing 0 ≤ a')
    (hq : q ≤ 1 / 4096) (hA : unitNorm U A a' x ≤ q) (hD : unitNorm U D a' x ≤ 1 / 2048) :
    unitNorm U (conjForm (S.spacing 0) A D - D) a' x ≤ 24 * q := by
  have ha' : 0 ≤ a' := (S.spacing_pos 0).le.trans ha
  obtain ⟨A₁, A₂⟩ := star_values hU ha (hA.trans (hq.trans (by norm_num : (1 : ℝ) / 4096 ≤ 1 / 1024)))
  obtain ⟨D₁, D₂⟩ := star_values hU ha (hD.trans (by norm_num : (1 : ℝ) / 2048 ≤ 1 / 1024))
  have h₁ := unitNorm_movedForm_sub_right_le hU ha (hq.trans (by norm_num)) hA (hD.trans (by norm_num))
  have h₂ : unitNorm U (-movedForm (S.spacing 0) A D) a' x ≤ 1 / 128 := by
    have h₃ := unitNorm_add_le (U := U) (c := movedForm (S.spacing 0) A D - D) (c' := D) (x := x) ha'
    rw [sub_add_cancel] at h₃
    rw [unitNorm_neg]
    linarith only [h₁, h₃, hD, hq]
  have h₃ := unitNorm_movedForm_sub_right_le hU ha (hq.trans (by norm_num)) hA h₂
  rw [unitNorm_congr_star (c' := -movedForm (S.spacing 0) A (-movedForm (S.spacing 0) A D) - D)
    (fun μ ↦ congrArg (· - D μ x) (conjForm_apply_eq (A₁ μ) (D₁ μ)))
    (fun μ ν ↦ congrArg (· - D μ (x + unit _ ν)) (conjForm_apply_eq (A₂ μ ν) (D₂ μ ν))), conj_sub_eq]
  refine (unitNorm_add_le ha').trans ?_
  rw [unitNorm_neg]
  linarith only [h₁, h₃]

/-- The increments of the first differences of the conjugate of a small field. -/
private theorem gradIncrement_conj_small [NeZero N] (hU : IsGField G U) (ha : S.spacing 0 ≤ a')
    {z : Site S.size} {γ : List (Bond S.size)} (hγ : IsShortest x z γ) (hq₀ : 0 ≤ q) (hq : q ≤ 1 / 22000)
    (hA : ∀ p, d1 x p ≤ d1 x z → unitNorm U A a' p ≤ q)
    (hD : ∀ p, d1 x p ≤ d1 x z → unitNorm U D a' p ≤ 1 / 2048) {ω : ℝ} (hω : S.spacing 0 * d1 x z / a' ≤ ω)
    (hAi : a' ^ 2 * gradIncrement U A x z γ ≤ q * ω) (hDi : a' ^ 2 * gradIncrement U D x z γ ≤ ω / 2) :
    a' ^ 2 * gradIncrement U (conjForm (S.spacing 0) A D - D) x z γ ≤ 22000 * (q * ω) := by
  have ha₀ : 0 < a' := (S.spacing_pos 0).trans_le ha
  have hω₀ : 0 ≤ ω := le_trans (by have := (S.spacing_pos 0).le; positivity) hω
  have hx : d1 x x ≤ d1 x z := by rw [d1_self]; exact Nat.zero_le _
  have vA (p : Site S.size) (hp : d1 x p ≤ d1 x z) := star_values hU ha
    ((hA p hp).trans (hq.trans (by norm_num : (1 : ℝ) / 22000 ≤ 1 / 1024)))
  have vD (p : Site S.size) (hp : d1 x p ≤ d1 x z) := star_values hU ha
    ((hD p hp).trans (by norm_num : (1 : ℝ) / 2048 ≤ 1 / 1024))
  have h₁ := sq_mul_gradIncrement_movedForm_sub_right_le hU ha hγ hq₀ (hq.trans (by norm_num)) hA
    (fun p hp ↦ (hD p hp).trans (by norm_num)) hω hAi (hDi.trans (by linarith only [hω₀]))
  have h₂ (p : Site S.size) (hp : d1 x p ≤ d1 x z) :
      unitNorm U (-movedForm (S.spacing 0) A D) a' p ≤ 1 / 128 := by
    have h₃ := unitNorm_movedForm_sub_right_le hU ha (hq.trans (by norm_num)) (hA p hp)
      ((hD p hp).trans (by norm_num))
    have h₄ := unitNorm_add_le (U := U) (c := movedForm (S.spacing 0) A D - D) (c' := D) (x := p) ha₀.le
    rw [sub_add_cancel] at h₄
    rw [unitNorm_neg]
    linarith only [h₃, h₄, hD p hp, hq]
  have h₃ : a' ^ 2 * gradIncrement U (-movedForm (S.spacing 0) A D) x z γ ≤ ω := by
    have h₄ := mul_le_mul_of_nonneg_left (gradIncrement_add_le (U := U) (c := movedForm (S.spacing 0) A D - D)
      (c' := D) (x := x) (z := z) (γ := γ)) (sq_nonneg a')
    rw [sub_add_cancel] at h₄
    rw [gradIncrement_neg]
    have h₅ := mul_le_mul_of_nonneg_right hq hω₀
    linarith only [h₁, h₄, h₅, hDi]
  have h₄ := sq_mul_gradIncrement_movedForm_sub_right_le hU ha hγ hq₀ (hq.trans (by norm_num)) hA h₂ hω hAi h₃
  rw [gradIncrement_congr_star (c' := -movedForm (S.spacing 0) A (-movedForm (S.spacing 0) A D) - D)
    (fun μ ↦ congrArg (· - D μ x) (conjForm_apply_eq ((vA x hx).1 μ) ((vD x hx).1 μ)))
    (fun μ ν ↦ congrArg (· - D μ (x + unit _ ν)) (conjForm_apply_eq ((vA x hx).2 μ ν) ((vD x hx).2 μ ν)))
    (fun μ ↦ congrArg (· - D μ z) (conjForm_apply_eq ((vA z le_rfl).1 μ) ((vD z le_rfl).1 μ)))
    (fun μ ν ↦ congrArg (· - D μ (z + unit _ ν)) (conjForm_apply_eq ((vA z le_rfl).2 μ ν) ((vD z le_rfl).2 μ ν))),
    conj_sub_eq]
  have h₅ := mul_le_mul_of_nonneg_left (gradIncrement_add_le (U := U) (c := movedForm (S.spacing 0) A D - D)
    (c' := -(movedForm (S.spacing 0) A (-movedForm (S.spacing 0) A D) - -movedForm (S.spacing 0) A D)) (x := x)
    (z := z) (γ := γ)) (sq_nonneg a')
  rw [gradIncrement_neg] at h₅
  linarith only [h₁, h₄, h₅]

end Small

/-- The conjugation is linear in the second field. -/
private theorem conj_sub_smul {A D : Form1 N S.size} {w : ℝ} (hw : 0 < w) : conjForm (S.spacing 0) A D - D =
    (w : ℂ) • (conjForm (S.spacing 0) A ((w : ℂ)⁻¹ • D) - (w : ℂ)⁻¹ • D) := by
  have hwc : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  funext μ y
  simp only [Pi.sub_apply, Pi.smul_apply, conjForm, Ad_smul, smul_sub, smul_inv_smul₀ hwc]

/-- **The conjugation of a form, with a modulus** (Core, `lem:collar-flow`, the commutators of the integration): let
`a₀M = κ²a`, let `N(A; ·) ≤ q_A` near `x` in the unit `a`, with the modulus `k` of the first differences of `A` at `x`,
and let `D` have the bound `q` at `x`, and the bound `q_D` near `x` in the unit `κa`.  Then `Ad_{e^{ia₀A}}D - D` has the
bound `3·10⁸(q_A q + q_D k)`. -/
theorem HasModulusAt.conjForm_sub [NeZero N] (hU : IsGField G U) (ha : 0 < a) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hM : 0 < M) (hMa : S.spacing 0 * M = κ ^ 2 * a) (hβ : 0 < β) (hβ₁ : β ≤ 1) {A D : Form1 N S.size}
    {qA qD k : ℝ} (hqA : 0 < qA) (hqA' : qA ≤ 1 / 22000) (hA : ∀ p, d1 x p ≤ M → unitNorm U A a p ≤ qA) (hk : 0 ≤ k)
    (hAi : ∀ z γ, IsShortest x z γ → d1 x z ≤ M → a ^ 2 * gradIncrement U A x z γ ≤ k * ((d1 x z : ℝ) / M) ^ β)
    (hq : 0 < q) (hD : HasModulusAt β U D a M x q) (hqD : 0 < qD)
    (hDp : ∀ p, d1 x p ≤ M → unitNorm U D (κ * a) p ≤ qD) :
    HasModulusAt β U (conjForm (S.spacing 0) A D - D) a M x (300000000 * (qA * q + qD * k)) := by
  have h₀ := S.spacing_pos 0
  have hM₁ : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM₀ : (0 : ℝ) < M := zero_lt_one.trans_le hM₁
  have hab : S.spacing 0 ≤ κ ^ 2 * a := (le_mul_of_one_le_right h₀.le hM₁).trans_eq hMa
  have hκ₂ : κ ^ 2 ≤ κ := (sq κ).trans_le (mul_le_of_le_one_left hκ.le hκ₁)
  have hκa : S.spacing 0 ≤ κ * a := hab.trans (mul_le_mul_of_nonneg_right hκ₂ ha.le)
  have haa : S.spacing 0 ≤ a := hκa.trans (mul_le_of_le_one_left ha.le hκ₁)
  have hqk : 0 ≤ qD * k := by positivity
  have hqq : 0 ≤ qA * q := by positivity
  have hnw {w : ℝ} (hw : 0 < w) : ‖(w : ℂ)‖ = w := by rw [Complex.norm_real, Real.norm_of_nonneg hw.le]
  have hnw' {w : ℝ} (hw : 0 < w) : ‖(w : ℂ)⁻¹‖ = w⁻¹ := by rw [norm_inv, hnw hw]
  refine ⟨?_, fun z γ hγ hd ↦ ?_⟩
  · have hw : 0 < 2048 * q := by positivity
    have h₁ : unitNorm U (((2048 * q : ℝ) : ℂ)⁻¹ • D) a x ≤ 1 / 2048 := by
      refine (unitNorm_smul_le ha.le _).trans ?_
      rw [hnw' hw, inv_mul_le_iff₀ hw]
      linarith only [hD.1]
    have h₂ := unitNorm_conj_small hU haa (hqA'.trans (by norm_num))
      (hA x (by rw [d1_self]; exact Nat.zero_le _)) h₁
    rw [conj_sub_smul hw]
    refine (unitNorm_smul_le ha.le _).trans ?_
    rw [hnw hw]
    have h₃ := mul_le_mul_of_nonneg_left h₂ hw.le
    linarith only [h₃, hqq, hqk]
  · rcases Nat.eq_zero_or_pos (d1 x z) with h0 | h0
    · rw [gradIncrement_of_d1_eq_zero hγ h0, mul_zero]; positivity
    have hd₀ : (0 : ℝ) < d1 x z := by exact_mod_cast h0
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = ((d1 x z : ℝ) / M) ^ β := ⟨_, rfl⟩
    have hρ₀ : 0 < ρ := by rw [hρ]; positivity
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 2048 * min qD (5 * κ * q) := ⟨_, rfl⟩
    have hw₀ : 0 < w := by rw [hw]; positivity
    have hw₁ : w ≤ 2048 * qD := by rw [hw]; exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
    have hw₂ : w ≤ 10240 * q := by
      have h₁ : min qD (5 * κ * q) ≤ 5 * κ * q := min_le_right _ _
      have h₂ := mul_le_mul_of_nonneg_right hκ₁ hq.le
      rw [hw]; linarith only [h₁, h₂]
    obtain ⟨ω, hω⟩ : ∃ ω : ℝ, ω = κ * ρ + κ * k * ρ / qA + 2 * (κ ^ 2 * q * ρ / w) := ⟨_, rfl⟩
    have w₁ : 0 ≤ κ * ρ := by positivity
    have w₂ : 0 ≤ κ * k * ρ / qA := by positivity
    have w₃ : 0 ≤ κ ^ 2 * q * ρ / w := by positivity
    have hqω : κ * qA * ω = κ * qA * (κ * ρ) + κ ^ 2 * k * ρ + κ * qA * (2 * (κ ^ 2 * q * ρ / w)) := by
      rw [hω]; field_simp
    have h₁ := spacing_mul_div_le ha hκ hM hMa hβ hβ₁ hd
    rw [← hρ] at h₁
    have h₂ := hD.2 z γ hγ hd
    have h₃ := hAi z γ hγ hd
    rw [← hρ] at h₂ h₃ ⊢
    have h₄ := gradIncrement_conj_small (A := A) (D := (w : ℂ)⁻¹ • D) (q := κ * qA) hU hκa hγ (by positivity)
      ((mul_le_of_le_one_left hqA.le hκ₁).trans hqA')
      (fun p hp ↦ (unitNorm_mul_unit_le' hκ.le hκ₁).trans (mul_le_mul_of_nonneg_left (hA p (hp.trans hd)) hκ.le))
      (fun p hp ↦ by
        refine (unitNorm_smul_le (mul_pos hκ ha).le _).trans ?_
        rw [hnw' hw₀, inv_mul_le_iff₀ hw₀, hw]
        have h₅ := mul_le_mul_of_nonneg_left (hD.unitNorm_near_le hU hβ.le ha hM
          (hMa.trans_le (mul_le_of_le_one_left ha.le (hκ₂.trans hκ₁))) (hp.trans hd)) hκ.le
        have h₆ : unitNorm U D (κ * a) p ≤ min qD (5 * κ * q) :=
          le_min (hDp p (hp.trans hd)) ((unitNorm_mul_unit_le' hκ.le hκ₁).trans (by linarith only [h₅]))
        linarith only [h₆]) (ω := ω) (h₁.trans (by rw [hω]; linarith only [w₂, w₃]))
      (by
        rw [hqω, mul_pow]
        have h₅ := mul_le_mul_of_nonneg_left h₃ (sq_nonneg κ)
        have h₆ : 0 ≤ κ * qA * (κ * ρ) := by positivity
        have h₇ : 0 ≤ κ * qA * (2 * (κ ^ 2 * q * ρ / w)) := by positivity
        linarith only [h₅, h₆, h₇])
      (by
        rw [gradIncrement_smul_eq, hnw' hw₀, hω, mul_pow]
        have h₅ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ κ ^ 2 * w⁻¹)
        have h₆ : κ ^ 2 * w⁻¹ * (q * ρ) = κ ^ 2 * q * ρ / w := by field_simp
        rw [h₆] at h₅
        linarith only [h₅, w₁, w₂])
    have h₅ : w * (κ * qA * ω) = κ ^ 2 * (w * qA * ρ + w * k * ρ + 2 * κ * qA * q * ρ) := by
      rw [hqω]; field_simp
    have h₆ : w * qA * ρ + w * k * ρ + 2 * κ * qA * q * ρ ≤ (10242 * (qA * q) + 2048 * (qD * k)) * ρ := by
      have j₁ := mul_le_mul_of_nonneg_right hw₂ (by positivity : 0 ≤ qA * ρ)
      have j₂ := mul_le_mul_of_nonneg_right hw₁ (by positivity : 0 ≤ k * ρ)
      have j₃ := mul_le_mul_of_nonneg_right hκ₁ (by positivity : 0 ≤ 2 * (qA * q * ρ))
      linarith only [j₁, j₂, j₃]
    rw [conj_sub_smul hw₀, gradIncrement_smul_eq, hnw hw₀]
    have h₇ := mul_le_mul_of_nonneg_left h₄ hw₀.le
    have h₈ := mul_le_mul_of_nonneg_left h₆ (sq_nonneg κ)
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < κ ^ 2)
    have h₉ : 0 ≤ κ ^ 2 * (qA * q * ρ) := by positivity
    have h₁₀ : 0 ≤ κ ^ 2 * (qD * k * ρ) := by positivity
    rw [mul_pow] at h₇
    linarith only [h₇, h₅, h₈, h₉, h₁₀]

/-- **The bound of a form from its values near `x`**, with a factor which depends on the lattice. -/
theorem hasModulusAt_of_values [NeZero N] (hU : IsGField G U) (ha : S.spacing 0 ≤ a) (hM : 0 < M) (hβ : 0 ≤ β)
    (hβ₁ : β ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ μ y, d1 x y ≤ M + 1 → S.spacing 0 * ‖c μ y‖ ≤ ε) :
    HasModulusAt β U c a M x (4 * (a / S.spacing 0) ^ 2 * M * ε) := by
  have h₀ := S.spacing_pos 0
  have ha₀ := h₀.trans_le ha
  have hM₁ : (1 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = a / S.spacing 0 := ⟨_, rfl⟩
  have ht₁ : 1 ≤ t := by rw [ht]; exact (one_le_div h₀).2 ha
  have hat : a = t * S.spacing 0 := by rw [ht]; field_simp
  have hgrad (w : Site S.size) (hw : d1 x w ≤ M) (i : Fin 4 × Fin 4) :
      ‖gradU (S.spacing 0 : ℂ) U c i w‖ ≤ 2 * t ^ 2 * ε / a ^ 2 := by
    have h₁ : ‖Ad (U i.1 w) (c i.2 (w + unit _ i.1)) - c i.2 w‖ ≤ ‖c i.2 (w + unit _ i.1)‖ + ‖c i.2 w‖ :=
      (norm_sub_le _ _).trans_eq (by rw [G.opNorm_Ad (hU i.1 w)])
    have h₂ := h i.2 w (hw.trans (Nat.le_succ _))
    have h₃ := h i.2 (w + unit _ i.1) ((Transports.d1_triangle x w _).trans (add_le_add hw (WalkLocal.d1_add_unit_le w i.1)))
    have h₄ : S.spacing 0 * ‖gradU (S.spacing 0 : ℂ) U c i w‖ =
        ‖Ad (U i.1 w) (c i.2 (w + unit _ i.1)) - c i.2 w‖ := by
      rw [norm_Ad_sub_eq]
    have h₅ := mul_le_mul_of_nonneg_left (h₄.trans_le h₁) h₀.le
    rw [le_div_iff₀ (by positivity), hat]
    have h₇ : S.spacing 0 * (S.spacing 0 * ‖gradU (S.spacing 0 : ℂ) U c i w‖) ≤ 2 * ε := by
      linarith only [h₅, h₂, h₃]
    have h₆ := mul_le_mul_of_nonneg_left h₇ (sq_nonneg t)
    linarith only [h₆]
  have hx : d1 x x ≤ M := by rw [d1_self]; exact Nat.zero_le _
  have ht₂ : t ≤ t ^ 2 := le_self_pow₀ ht₁ two_ne_zero
  have hMε : t ^ 2 * ε ≤ t ^ 2 * ε * M := le_mul_of_one_le_right (by positivity) hM₁
  rw [← ht]
  refine ⟨(unitNorm_le_add ha₀.le (p := t ^ 2 * ε) (q := 2 * t ^ 2 * ε) (by positivity) (by positivity)
    (fun μ ↦ ?_) fun i ↦ ?_).trans ?_, fun z γ hγ hd ↦ ?_⟩
  · have h₁ := mul_le_mul_of_nonneg_left (h μ x (hx.trans (Nat.le_succ _))) (zero_le_one.trans ht₁)
    have h₂ := mul_le_mul_of_nonneg_right ht₂ hε
    rw [hat]
    linarith only [h₁, h₂]
  · have h₁ := hgrad x hx i
    rwa [le_div_iff₀' (by positivity)] at h₁
  · linarith only [hMε, (by positivity : 0 ≤ t ^ 2 * ε * M)]
  · rcases Nat.eq_zero_or_pos (d1 x z) with h0 | h0
    · rw [gradIncrement_of_d1_eq_zero hγ h0, mul_zero]; positivity
    have h₁ : gradIncrement U c x z γ ≤ 4 * t ^ 2 * ε / a ^ 2 := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ (norm_sub_le _ _).trans ?_
      rw [G.opNorm_Ad (hU.hol_mem γ)]
      refine (add_le_add (hgrad z hd i) (hgrad x hx i)).trans_eq (by ring)
    rw [le_div_iff₀' (by positivity)] at h₁
    have h₂ : 1 ≤ M * ((d1 x z : ℝ) / M) ^ β := by
      have h₃ : (1 : ℝ) / M ≤ (d1 x z : ℝ) / M := by gcongr; exact_mod_cast h0
      have h₄ := Real.rpow_le_rpow_of_exponent_ge' (by positivity : 0 ≤ (d1 x z : ℝ) / M)
        (div_le_one_of_le₀ (by exact_mod_cast hd) (zero_le_one.trans hM₁)) hβ hβ₁
      rw [Real.rpow_one] at h₄
      have h₅ := mul_le_mul_of_nonneg_left (h₃.trans h₄) (zero_le_one.trans hM₁)
      rwa [mul_one_div_cancel (zero_lt_one.trans_le hM₁).ne'] at h₅
    have h₃ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 4 * t ^ 2 * ε)
    linarith only [h₁, h₃]

end CoreLean.WilsonLoop

end

end
