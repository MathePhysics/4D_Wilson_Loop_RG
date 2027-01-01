module

public import CoreLean.WilsonLoop.Core.ProductForm
public import CoreLean.WilsonLoop.Core.RotatedDatum

/-!
# The change of a form under a rotation with small covariant differences

Let `λ` be a function on the sites with `‖λ‖ ≤ Λ`, `a‖∇_Uλ‖ ≤ Λ`, and `a²‖∇_U∇_Uλ‖ ≤ Λ` in the unit `a`.  The form
`ρ = Ad_{e^{iλ}}c - c` is then small with `Λ`: its norm is at most `64Λ N(c)`, and the increments of its first
covariant differences along a path are at most a constant times `Λ` times those of `c` and the change `M|z - x|a₀/a`
of `c` itself (Core, `lem:collar-flow`, `eq:flow-rho`).

With `λ' = Ad_{U(b)}λ(b₊)` and `c' = Ad_{U(b)}c(b₊)` the covariant difference of `ρ` along a bond `b` is
`(Ad_{e^{iλ'}} - 1)(c' - c) + (Ad_{e^{iλ'}} - Ad_{e^{iλ}})c`.  The increments follow from the bounds of the first and of
the second differences of `λ ↦ Ad_{e^{iλ}}c`, which are Cauchy's estimates.

## Main statements

* `CoreLean.WilsonLoop.unitNorm_rotated_sub_le`
* `CoreLean.WilsonLoop.sq_mul_gradIncrement_rotated_sub_le`

## References

* Core `lem:collar-flow`, `eq:flow-rho`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Metric Transports LatticeKappa Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The function `λ ↦ Ad_{e^{iλ}}c` -/

omit [NeZero N] in
theorem differentiable_Ad_expU (c : Mat) : Differentiable ℂ fun X : Mat ↦ Ad (expU (Complex.I • X)) c := by
  have h₁ : (fun X : Mat ↦ Ad (expU (Complex.I • X)) c) =
      fun X : Mat ↦ NormedSpace.exp (Complex.I • X) * c * NormedSpace.exp (-(Complex.I • X)) := by
    funext X
    rw [Ad, CoreLean.expU_inv, expU_val, expU_val]
  have h₂ : Differentiable ℂ (NormedSpace.exp : Mat → Mat) := fun X ↦
    (NormedSpace.exp_analytic (𝕂 := ℂ) X).differentiableAt
  have h₃ : Differentiable ℂ fun X : Mat ↦ Complex.I • X := differentiable_id.const_smul Complex.I
  rw [h₁]
  exact ((h₂.comp h₃).mul_const c).mul (h₂.comp h₃.neg)

theorem norm_Ad_expU_sub_Ad_expU_le {X Y : Mat} (c : Mat) (hX : ‖X‖ ≤ 1 / 16) (hY : ‖Y‖ ≤ 1 / 16) :
    ‖Ad (expU (Complex.I • Y)) c - Ad (expU (Complex.I • X)) c‖ ≤ 32 * ‖c‖ * ‖Y - X‖ := by
  refine (CauchyBanach.norm_sub_le_of_ball (F := fun X : Mat ↦ Ad (expU (Complex.I • X)) c) (R := 1 / 8)
    (M := 2 * ‖c‖) (by norm_num) (differentiable_Ad_expU c).differentiableOn (fun Z hZ ↦ ?_) (A := X) (A' := Y)
    (by linarith only [hX]) (by linarith only [hY])).trans_eq (by ring)
  have h₁ : ‖Z‖ ≤ 1 / 8 := (mem_ball_zero_iff.1 hZ).le
  have h₂ := norm_Ad_expU_mul_le (X := Z) (V := 1) h₁ (one_mem _) c
  rwa [mul_one] at h₂

theorem norm_Ad_expU_sub_self_le {X : Mat} (c : Mat) (hX : ‖X‖ ≤ 1 / 16) :
    ‖Ad (expU (Complex.I • X)) c - c‖ ≤ 32 * ‖c‖ * ‖X‖ := by
  have h₁ := norm_Ad_expU_sub_Ad_expU_le (X := 0) (Y := X) c (by rw [norm_zero]; norm_num) hX
  rwa [smul_zero, expU_zero, Ad_one, sub_zero] at h₁

/-- The second differences of `λ ↦ Ad_{e^{iλ}}c`. -/
theorem norm_Ad_expU_second_diff_le {X Y P P' : Mat} (c : Mat) (hX : ‖X‖ ≤ 1 / 64) (hY : ‖Y‖ ≤ 1 / 64)
    (hP : ‖P‖ ≤ 1 / 64) (hP' : ‖P'‖ ≤ 1 / 64) :
    ‖(Ad (expU (Complex.I • (Y + P'))) c - Ad (expU (Complex.I • Y)) c) -
        (Ad (expU (Complex.I • (X + P))) c - Ad (expU (Complex.I • X)) c)‖ ≤
      ‖c‖ * (2048 * ‖P‖ * ‖Y - X‖ + 32 * ‖P' - P‖) := by
  have h₁ : ‖(Ad (expU (Complex.I • (Y + P))) c - Ad (expU (Complex.I • Y)) c) -
      (Ad (expU (Complex.I • (X + P))) c - Ad (expU (Complex.I • X)) c)‖ ≤ 2048 * ‖c‖ * ‖P‖ * ‖Y - X‖ := by
    refine (CauchyBanach.norm_sub_le_of_ball
      (F := fun X : Mat ↦ Ad (expU (Complex.I • (X + P))) c - Ad (expU (Complex.I • X)) c) (R := 1 / 32)
      (M := 32 * ‖c‖ * ‖P‖) (by norm_num) ?_ (fun Z hZ ↦ ?_) (A := X) (A' := Y)
      (by linarith only [hX]) (by linarith only [hY])).trans_eq (by ring)
    · exact (((differentiable_Ad_expU c).comp (differentiable_id.add_const P)).sub
        (differentiable_Ad_expU c)).differentiableOn
    · have h₂ : ‖Z‖ ≤ 1 / 32 := (mem_ball_zero_iff.1 hZ).le
      have h₃ := norm_Ad_expU_sub_Ad_expU_le (X := Z) (Y := Z + P) c (by linarith only [h₂])
        ((norm_add_le Z P).trans (by linarith only [h₂, hP]))
      rwa [add_sub_cancel_left] at h₃
  have h₂ := norm_Ad_expU_sub_Ad_expU_le (X := Y + P) (Y := Y + P') c
    ((norm_add_le Y P).trans (by linarith only [hY, hP])) ((norm_add_le Y P').trans (by linarith only [hY, hP']))
  rw [add_sub_add_left_eq_sub] at h₂
  have h₃ := norm_add_le (Ad (expU (Complex.I • (Y + P'))) c - Ad (expU (Complex.I • (Y + P))) c)
    ((Ad (expU (Complex.I • (Y + P))) c - Ad (expU (Complex.I • Y)) c) -
      (Ad (expU (Complex.I • (X + P))) c - Ad (expU (Complex.I • X)) c))
  have h₄ : (Ad (expU (Complex.I • (Y + P'))) c - Ad (expU (Complex.I • (Y + P))) c) +
      ((Ad (expU (Complex.I • (Y + P))) c - Ad (expU (Complex.I • Y)) c) -
        (Ad (expU (Complex.I • (X + P))) c - Ad (expU (Complex.I • X)) c)) =
      (Ad (expU (Complex.I • (Y + P'))) c - Ad (expU (Complex.I • Y)) c) -
        (Ad (expU (Complex.I • (X + P))) c - Ad (expU (Complex.I • X)) c) := by abel
  rw [h₄] at h₃
  linarith only [h₁, h₂, h₃]

omit [NeZero N] in
/-- A conjugation carries the rotation by `λ` to the rotation by the conjugate of `λ`. -/
theorem Ad_Ad_expU (V : (Mat)ˣ) (X c : Mat) :
    Ad V (Ad (expU (Complex.I • X)) c) = Ad (expU (Complex.I • Ad V X)) (Ad V c) := by
  rw [← Ad_smul, RelativeAverage.expU_Ad, ← Ad_mul, ← Ad_mul, inv_mul_cancel_right]

/-! ### The form `ρ` -/

/-- **The form `ρ = Ad_{e^{iλ}}c - c`** (Core, `eq:flow-rho`). -/
def rotatedSub (l : Form0 N S.size) (c : Form1 N S.size) : Form1 N S.size :=
  AdF1 (fun x ↦ expU (Complex.I • l x)) c - c

variable {U : Config N S.size} {l : Form0 N S.size} {c : Form1 N S.size} {a Λ : ℝ}

omit [NeZero N] in
/-- The covariant difference of `ρ` along a bond. -/
theorem Ad_rotatedSub_sub (ν κ : Fin 4) (x : Site S.size) :
    Ad (U ν x) (rotatedSub l c κ (x + unit S.size ν)) - rotatedSub l c κ x =
      (Ad (expU (Complex.I • Ad (U ν x) (l (x + unit S.size ν))))
          (Ad (U ν x) (c κ (x + unit S.size ν)) - c κ x) -
        (Ad (U ν x) (c κ (x + unit S.size ν)) - c κ x)) +
      (Ad (expU (Complex.I • Ad (U ν x) (l (x + unit S.size ν)))) (c κ x) -
        Ad (expU (Complex.I • l x)) (c κ x)) := by
  change Ad (U ν x) (Ad (expU (Complex.I • l (x + unit S.size ν))) (c κ (x + unit S.size ν)) -
    c κ (x + unit S.size ν)) - (Ad (expU (Complex.I • l x)) (c κ x) - c κ x) = _
  rw [Ad_sub, Ad_Ad_expU, Ad_sub]
  abel

omit [NeZero N] in
/-- The size of a covariant difference of a function. -/
theorem norm_Ad_sub_le_of_Dfw {ν : Fin 4} {x : Site S.size} {f : Form0 N S.size} {q : ℝ}
    (h : ‖Dfw (S.spacing 0 : ℂ) U ν f x‖ ≤ q) : ‖Ad (U ν x) (f (x + unit S.size ν)) - f x‖ ≤ S.spacing 0 * q := by
  have h₁ : Ad (U ν x) (f (x + unit S.size ν)) - f x =
      (S.spacing 0 : ℂ) • Dfw (S.spacing 0 : ℂ) U ν f x := by
    rw [Dfw, smul_inv_smul₀ (by exact_mod_cast (S.spacing_pos 0).ne')]
  rw [h₁, norm_smul, Complex.norm_real, Real.norm_of_nonneg (S.spacing_pos 0).le]
  exact mul_le_mul_of_nonneg_left h (S.spacing_pos 0).le

/-- **The norm of `ρ`** (Core, `eq:flow-rho`) in the unit `a`: `N(ρ; x) ≤ 64 Λ N(c; x)`. -/
theorem unitNorm_rotated_sub_le (ha : S.spacing 0 ≤ a) (hΛ : Λ ≤ 1 / 64) {x : Site S.size} (hl : ‖l x‖ ≤ Λ)
    (hdl : ∀ ν, a * ‖Dfw (S.spacing 0 : ℂ) U ν l x‖ ≤ Λ) :
    unitNorm U (rotatedSub l c) a x ≤ 64 * Λ * unitNorm U c a x := by
  have h₀ := S.spacing_pos 0
  have hap := h₀.trans_le ha
  have hΛ₀ : 0 ≤ Λ := (norm_nonneg _).trans hl
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℝ, n₀ = a * ‖fun μ ↦ c μ x‖ := ⟨_, rfl⟩
  obtain ⟨n₁, hn₁⟩ : ∃ n₁ : ℝ, n₁ = a ^ 2 * ‖fun i ↦ gradU (S.spacing 0 : ℂ) U c i x‖ := ⟨_, rfl⟩
  have hn₀p : 0 ≤ n₀ := by rw [hn₀]; positivity
  have hn₁p : 0 ≤ n₁ := by rw [hn₁]; positivity
  have hN : unitNorm U c a x = n₀ + n₁ := by rw [hn₀, hn₁]; rfl
  have hc (κ : Fin 4) : a * ‖c κ x‖ ≤ n₀ := by
    rw [hn₀]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun μ ↦ c μ x) κ) hap.le
  have hdc (i : Fin 4 × Fin 4) : a ^ 2 * ‖gradU (S.spacing 0 : ℂ) U c i x‖ ≤ n₁ := by
    rw [hn₁]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i ↦ gradU (S.spacing 0 : ℂ) U c i x) i) (sq_nonneg a)
  rw [hN]
  refine (unitNorm_le_add hap.le (p := 32 * Λ * n₀) (q := 64 * Λ * n₁ + 32 * Λ * n₀) (by positivity)
    (by positivity) (fun κ ↦ ?_) (fun i ↦ ?_)).trans_eq (by ring)
  · have h₁ := norm_Ad_expU_sub_self_le (X := l x) (c κ x) (by linarith only [hl, hΛ])
    have h₂ := mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left hl (by positivity))) hap.le
    have h₃ := mul_le_mul_of_nonneg_left (hc κ) (by positivity : 0 ≤ 32 * Λ)
    change a * ‖Ad (expU (Complex.I • l x)) (c κ x) - c κ x‖ ≤ _
    linarith only [h₂, h₃]
  · obtain ⟨ν, κ⟩ := i
    obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ‖gradU (S.spacing 0 : ℂ) U c (ν, κ) x‖ := ⟨_, rfl⟩
    have hq₀ : 0 ≤ q := by rw [hq]; exact norm_nonneg _
    have h₁ := norm_Ad_sub_le_of_Dfw (U := U) (f := l) (q := Λ / a) (by rw [le_div_iff₀' hap]; exact hdl ν)
    have h₂ : ‖Ad (U ν x) (c κ (x + unit S.size ν)) - c κ x‖ = S.spacing 0 * q := by rw [hq]; exact norm_Ad_sub_eq ν κ
    have h₃ : ‖Ad (U ν x) (l (x + unit S.size ν))‖ ≤ 2 * Λ := by
      have h₄ := norm_add_le (Ad (U ν x) (l (x + unit S.size ν)) - l x) (l x)
      rw [sub_add_cancel] at h₄
      have h₅ : S.spacing 0 * (Λ / a) ≤ Λ := by
        rw [← mul_div_assoc, div_le_iff₀ hap, mul_comm]; exact mul_le_mul_of_nonneg_left ha hΛ₀
      linarith only [h₁, h₄, h₅, hl]
    have h₄ := norm_Ad_expU_sub_self_le (X := Ad (U ν x) (l (x + unit S.size ν)))
      (Ad (U ν x) (c κ (x + unit S.size ν)) - c κ x) (by linarith only [h₃, hΛ])
    have h₅ := norm_Ad_expU_sub_Ad_expU_le (X := l x) (Y := Ad (U ν x) (l (x + unit S.size ν))) (c κ x)
      (by linarith only [hl, hΛ]) (by linarith only [h₃, hΛ])
    have h₆ : S.spacing 0 * ‖gradU (S.spacing 0 : ℂ) U (rotatedSub l c) (ν, κ) x‖ ≤
        32 * (S.spacing 0 * q) * (2 * Λ) + 32 * ‖c κ x‖ * (S.spacing 0 * (Λ / a)) := by
      rw [← norm_Ad_sub_eq, Ad_rotatedSub_sub]
      refine (norm_add_le _ _).trans (add_le_add (h₄.trans ?_) (h₅.trans ?_))
      · rw [h₂]; exact mul_le_mul_of_nonneg_left h₃ (by positivity)
      · exact mul_le_mul_of_nonneg_left h₁ (by positivity)
    have h₇ : ‖gradU (S.spacing 0 : ℂ) U (rotatedSub l c) (ν, κ) x‖ ≤ 64 * Λ * q + 32 * ‖c κ x‖ * (Λ / a) := by
      refine le_of_mul_le_mul_left (h₆.trans_eq (by ring)) h₀
    have h₈ := mul_le_mul_of_nonneg_left h₇ (sq_nonneg a)
    have h₉ : a ^ 2 * (64 * Λ * q + 32 * ‖c κ x‖ * (Λ / a)) = 64 * Λ * (a ^ 2 * q) + 32 * Λ * (a * ‖c κ x‖) := by
      field_simp
    have h₁₀ := mul_le_mul_of_nonneg_left (hdc (ν, κ)) (by positivity : 0 ≤ 64 * Λ)
    have h₁₁ := mul_le_mul_of_nonneg_left (hc κ) (by positivity : 0 ≤ 32 * Λ)
    rw [← hq] at h₁₀
    linarith only [h₈, h₉, h₁₀, h₁₁]

/-- **The increments of the first differences of `ρ`** (Core, `eq:flow-rho`) along a shortest path from `x` to `z`,
in the unit `a`: at most `64Λ` times those of `c`, up to `160 ΛM|z - x|₁a₀/a`, for `N(c) ≤ M` at the sites which
are not farther from `x` than `z`. -/
theorem sq_mul_gradIncrement_rotated_sub_le (hU : IsGField G U) (ha : S.spacing 0 ≤ a) (hΛ : Λ ≤ 1 / 128)
    {x z : Site S.size} {γ : List (Bond S.size)} (hγ : IsShortest x z γ) (hl : ∀ y, ‖l y‖ ≤ Λ)
    (hdl : ∀ ν y, a * ‖Dfw (S.spacing 0 : ℂ) U ν l y‖ ≤ Λ)
    (hddl : ∀ ν κ y, a ^ 2 * ‖Dfw (S.spacing 0 : ℂ) U ν (Dfw (S.spacing 0 : ℂ) U κ l) y‖ ≤ Λ) {M : ℝ}
    (hM : ∀ p, d1 x p ≤ d1 x z → unitNorm U c a p ≤ M) :
    a ^ 2 * gradIncrement U (rotatedSub l c) x z γ ≤
      64 * Λ * (a ^ 2 * gradIncrement U c x z γ) + 160 * Λ * M * (S.spacing 0 * d1 x z / a) := by
  have h₀ := S.spacing_pos 0
  have hap := h₀.trans_le ha
  have hΛ₀ : 0 ≤ Λ := (norm_nonneg _).trans (hl x)
  have hM₀ : 0 ≤ M := (unitNorm_nonneg hap.le).trans (hM x (by rw [d1_self]; exact Nat.zero_le _))
  have hVγ : U.hol γ ∈ G.carrier := hU.hol_mem γ
  have hAdγ (X : Mat) : ‖Ad (U.hol γ) X‖ = ‖X‖ := G.opNorm_Ad hVγ X
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = S.spacing 0 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (d1 x z : ℝ) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = gradIncrement U c x z γ := ⟨_, rfl⟩
  have hg₀ : 0 ≤ g := by rw [hg]; exact gradIncrement_nonneg
  have hd₀ : 0 ≤ d := by rw [hd]; positivity
  rw [← ha₀] at h₀ ha
  have hr : a₀ / a ≤ 1 := (div_le_one hap).2 ha
  have hr₀ : 0 ≤ a₀ / a := by positivity
  rw [← ha₀, ← hd, ← hg, ← le_div_iff₀' (by positivity)]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ⟨ν, κ⟩ ↦ ?_
  -- the values at the two ends, those at `z` transported to `x`
  have hstep (y : Site S.size) : ‖Ad (U ν y) (l (y + unit S.size ν)) - l y‖ ≤ a₀ * (Λ / a) := by
    rw [ha₀]; exact norm_Ad_sub_le_of_Dfw (by rw [le_div_iff₀' hap]; exact hdl ν y)
  obtain ⟨lx, hlx⟩ : ∃ lx : Mat, lx = l x := ⟨_, rfl⟩
  obtain ⟨lz, hlz⟩ : ∃ lz : Mat, lz = Ad (U.hol γ) (l z) := ⟨_, rfl⟩
  obtain ⟨px, hpx⟩ : ∃ px : Mat, px = Ad (U ν x) (l (x + unit S.size ν)) - l x := ⟨_, rfl⟩
  obtain ⟨pz, hpz⟩ : ∃ pz : Mat, pz = Ad (U.hol γ) (Ad (U ν z) (l (z + unit S.size ν)) - l z) := ⟨_, rfl⟩
  obtain ⟨cx, hcx⟩ : ∃ cx : Mat, cx = c κ x := ⟨_, rfl⟩
  obtain ⟨cz, hcz⟩ : ∃ cz : Mat, cz = Ad (U.hol γ) (c κ z) := ⟨_, rfl⟩
  obtain ⟨qx, hqx⟩ : ∃ qx : Mat, qx = Ad (U ν x) (c κ (x + unit S.size ν)) - c κ x := ⟨_, rfl⟩
  obtain ⟨qz, hqz⟩ : ∃ qz : Mat, qz = Ad (U.hol γ) (Ad (U ν z) (c κ (z + unit S.size ν)) - c κ z) := ⟨_, rfl⟩
  have b₁ : ‖lx‖ ≤ Λ := by rw [hlx]; exact hl x
  have b₂ : ‖lz‖ ≤ Λ := by rw [hlz, hAdγ]; exact hl z
  have hΛa : a₀ * (Λ / a) ≤ Λ := by
    have h₁ := mul_le_mul_of_nonneg_right hr hΛ₀
    calc a₀ * (Λ / a) = a₀ / a * Λ := by ring
      _ ≤ Λ := by linarith only [h₁]
  have b₃ : ‖px‖ ≤ a₀ * (Λ / a) := by rw [hpx]; exact hstep x
  have b₄ : ‖pz‖ ≤ a₀ * (Λ / a) := by rw [hpz, hAdγ]; exact hstep z
  have b₅ : ‖lz - lx‖ ≤ d * (a₀ * (Λ / a)) := by
    rw [hlz, hlx, hd, ha₀]
    exact norm_transport_sub_le hU hγ (f := l) fun p _ μ ↦ norm_Ad_sub_le_of_Dfw (by
      rw [le_div_iff₀' hap]; exact hdl μ p)
  have b₆ : ‖pz - px‖ ≤ a₀ * (d * (a₀ * (Λ / a ^ 2))) := by
    have h₁ := norm_transport_sub_le hU hγ (f := Dfw (S.spacing 0 : ℂ) U ν l) (δ := S.spacing 0 * (Λ / a ^ 2))
      fun p _ μ ↦ norm_Ad_sub_le_of_Dfw (by rw [le_div_iff₀' (by positivity)]; exact hddl μ ν p)
    have h₂ (y : Site S.size) : Ad (U ν y) (l (y + unit S.size ν)) - l y =
        (S.spacing 0 : ℂ) • Dfw (S.spacing 0 : ℂ) U ν l y := by
      rw [Dfw, smul_inv_smul₀ (by exact_mod_cast (S.spacing_pos 0).ne')]
    rw [hpz, hpx, h₂, h₂, Ad_smul, ← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg
      (S.spacing_pos 0).le, hd, ha₀]
    exact mul_le_mul_of_nonneg_left h₁ (S.spacing_pos 0).le
  have b₇ : ‖cx‖ ≤ M / a := by
    rw [hcx, le_div_iff₀' hap]
    exact (mul_norm_le_unitNorm hap.le κ).trans (hM x (by rw [d1_self]; exact Nat.zero_le _))
  have b₈ : ‖cz - cx‖ ≤ M * (a₀ * d / a) / a := by
    rw [hcz, hcx, le_div_iff₀' hap, hd, ha₀]
    exact mul_norm_transport_sub_le hU hap hγ hM κ
  have b₉ : ‖qx‖ ≤ a₀ * (M / a ^ 2) := by
    rw [hqx, norm_Ad_sub_eq, ha₀]
    refine mul_le_mul_of_nonneg_left ?_ (S.spacing_pos 0).le
    rw [le_div_iff₀' (by positivity)]
    exact (sq_mul_norm_gradU_le_unitNorm hap.le _).trans (hM x (by rw [d1_self]; exact Nat.zero_le _))
  have b₁₀ : ‖qz - qx‖ ≤ a₀ * g := by
    have h₁ := norm_le_pi_norm (fun i ↦ Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U c i z) -
      gradU (S.spacing 0 : ℂ) U c i x) (ν, κ)
    rw [hqz, hqx, ← spacing_smul_gradU, ← spacing_smul_gradU, Ad_smul, ← smul_sub, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (S.spacing_pos 0).le, hg, ha₀]
    exact mul_le_mul_of_nonneg_left h₁ (S.spacing_pos 0).le
  have b₁₁ : ‖lx + px‖ ≤ 1 / 64 := (norm_add_le lx px).trans (by linarith only [b₁, b₃, hΛa, hΛ])
  have b₁₂ : ‖lz + pz‖ ≤ 1 / 64 := (norm_add_le lz pz).trans (by linarith only [b₂, b₄, hΛa, hΛ])
  have hls : ‖lz + pz‖ ≤ 2 * Λ := (norm_add_le lz pz).trans (by linarith only [b₂, b₄, hΛa])
  -- the four differences
  have t₁ := norm_Ad_expU_sub_self_le (X := lz + pz) (qz - qx) (by linarith only [b₁₂])
  have t₂ := norm_Ad_expU_sub_Ad_expU_le (X := lx + px) (Y := lz + pz) qx (by linarith only [b₁₁])
    (by linarith only [b₁₂])
  have t₃ := norm_Ad_expU_sub_Ad_expU_le (X := lz) (Y := lz + pz) (cz - cx) (by linarith only [b₂, hΛ])
    (by linarith only [b₁₂])
  have t₄ := norm_Ad_expU_second_diff_le (X := lx) (Y := lz) (P := px) (P' := pz) cx (by linarith only [b₁, hΛ])
    (by linarith only [b₂, hΛ]) (by linarith only [b₃, hΛa, hΛ]) (by linarith only [b₄, hΛa, hΛ])
  have e₁ : Ad (U.hol γ) (Ad (U ν z) (rotatedSub l c κ (z + unit S.size ν)) - rotatedSub l c κ z) -
      (Ad (U ν x) (rotatedSub l c κ (x + unit S.size ν)) - rotatedSub l c κ x) =
      (Ad (expU (Complex.I • (lz + pz))) (qz - qx) - (qz - qx)) +
      (Ad (expU (Complex.I • (lz + pz))) qx - Ad (expU (Complex.I • (lx + px))) qx) +
      (Ad (expU (Complex.I • (lz + pz))) (cz - cx) - Ad (expU (Complex.I • lz)) (cz - cx)) +
      ((Ad (expU (Complex.I • (lz + pz))) cx - Ad (expU (Complex.I • lz)) cx) -
        (Ad (expU (Complex.I • (lx + px))) cx - Ad (expU (Complex.I • lx)) cx)) := by
    have h₁ : lx + px = Ad (U ν x) (l (x + unit S.size ν)) := by rw [hlx, hpx, add_sub_cancel]
    have h₂ : lz + pz = Ad (U.hol γ) (Ad (U ν z) (l (z + unit S.size ν))) := by
      rw [hlz, hpz, ← Ad_add, add_sub_cancel]
    rw [h₁, h₂, hqz, hqx, hcz, hcx, hlz, hlx]
    simp only [Ad_rotatedSub_sub, Ad_add, Ad_sub, Ad_Ad_expU]
    abel
  have e₂ : a₀ * ‖Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U (rotatedSub l c) (ν, κ) z) -
      gradU (S.spacing 0 : ℂ) U (rotatedSub l c) (ν, κ) x‖ =
      ‖Ad (U.hol γ) (Ad (U ν z) (rotatedSub l c κ (z + unit S.size ν)) - rotatedSub l c κ z) -
        (Ad (U ν x) (rotatedSub l c κ (x + unit S.size ν)) - rotatedSub l c κ x)‖ := by
    rw [← spacing_smul_gradU, ← spacing_smul_gradU, Ad_smul, ← smul_sub, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (S.spacing_pos 0).le, ha₀]
  refine le_of_mul_le_mul_left ?_ h₀
  rw [e₂, e₁]
  have n₁ := t₁.trans (mul_le_mul (mul_le_mul_of_nonneg_left b₁₀ (by norm_num : (0 : ℝ) ≤ 32)) hls (norm_nonneg _)
    (by positivity))
  have n₂ : 32 * ‖qx‖ * ‖lz + pz - (lx + px)‖ ≤
      32 * (a₀ * (M / a ^ 2)) * (d * (a₀ * (Λ / a)) + a₀ * (d * (a₀ * (Λ / a ^ 2)))) := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left b₉ (by norm_num)) ?_ (norm_nonneg _) (by positivity)
    rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add b₅ b₆)
  have n₃ : 32 * ‖cz - cx‖ * ‖lz + pz - lz‖ ≤ 32 * (M * (a₀ * d / a) / a) * (a₀ * (Λ / a)) := by
    rw [add_sub_cancel_left]
    exact mul_le_mul (mul_le_mul_of_nonneg_left b₈ (by norm_num)) b₄ (norm_nonneg _) (by positivity)
  have n₄ : ‖cx‖ * (2048 * ‖px‖ * ‖lz - lx‖ + 32 * ‖pz - px‖) ≤
      M / a * (2048 * (a₀ * (Λ / a)) * (d * (a₀ * (Λ / a))) + 32 * (a₀ * (d * (a₀ * (Λ / a ^ 2))))) := by
    refine mul_le_mul b₇ (add_le_add ?_ (mul_le_mul_of_nonneg_left b₆ (by norm_num))) (by positivity)
      (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_left b₃ (by norm_num)) b₅ (norm_nonneg _) (by positivity)
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add n₁ (t₂.trans n₂))) (t₃.trans n₃))) (t₄.trans n₄)).trans ?_)
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = M * Λ * (a₀ * d / a) * (a₀ / a ^ 2) := ⟨_, rfl⟩
  have hk₀ : 0 ≤ k := by rw [hk]; positivity
  have k₁ : 32 * (a₀ * g) * (2 * Λ) + 32 * (a₀ * (M / a ^ 2)) * (d * (a₀ * (Λ / a)) + a₀ * (d * (a₀ * (Λ / a ^ 2)))) +
      32 * (M * (a₀ * d / a) / a) * (a₀ * (Λ / a)) +
      M / a * (2048 * (a₀ * (Λ / a)) * (d * (a₀ * (Λ / a))) + 32 * (a₀ * (d * (a₀ * (Λ / a ^ 2))))) =
      64 * Λ * (a₀ * g) + (32 + 32 * (a₀ / a) + 32 + 2048 * Λ + 32) * k := by
    rw [hk]; field_simp; ring
  have k₂ : a₀ * ((64 * Λ * (a ^ 2 * g) + 160 * Λ * M * (a₀ * d / a)) / a ^ 2) = 64 * Λ * (a₀ * g) + 160 * k := by
    rw [hk]; field_simp
  rw [k₁, k₂]
  have k₃ := mul_le_mul_of_nonneg_right (by linarith only [hr, hΛ] :
    32 + 32 * (a₀ / a) + 32 + 2048 * Λ + 32 ≤ (160 : ℝ)) hk₀
  linarith only [k₃]

end CoreLean.WilsonLoop

end

end
