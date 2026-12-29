module

public import CoreLean.StepNumbers
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.ExpPolynomial
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# The values of the constants of the regular terms — Core `thm:small-field-step`

Core `thm:small-field-step` (`Continuum Limit Drafts/BALABAN_CORE.tex`) gives the constants of the
regular terms of a step as explicit functions of the block size `M`, the rate `κ` and numbers of
earlier statements of the Core:
`ᾱ₁ = ½ min {γ^f(M), a₆, b / C₁₈}`, `ᾱ₀ = ᾱ₁ / (5 max {1, C₁₈} M B_r)` and
`E₀ = max {1, 3 C_det, 66 d (M + 1)⁴ e^{15κ}}`, with the radius
`γ^f(M) = min {min {L c'_Γ, γ} / (8 M (1 + C_A M⁴)), c_sp / 2}` of `eq:fluctuation-radius` and
`c_sp = c'_loc min {γ, c'_Γ} / M²` of the proof of `prop:localised-action`.  Upstream defines the
three expressions as functions of real numbers (`WalkFamilies.gamF`, `WalkFamilies.stepα₁`,
`WalkFamilies.stepα₀`, `WalkFamilies.stepE₀`) and uses them in its statement of the theorem
(`WalkFamilies.small_field_step`), with two numbers in the place of `c'_Γ`: one in `γ^f(M)`, the
other in `c_sp`; their properties are proved there inside the proofs which use them.

This file gives these expressions their lemmas, collects the numbers on which the values depend in
one structure, and proves the relations between the values which the proof of the theorem lists
("The numbers"), with the bounds which do not depend on the numbers of the Core.

## Main definitions

* `SmallFieldStepNumbers`: the numbers `C_A`, `c'_Γ` (twice), `γ_κ`, `c'_loc`, `a₆`, `b`, `C₁₈`,
  `B_r`, `d = dim 𝔤` and `N_𝒟 C_log` of the Core, with their signs and `γ_κ ≤ 1`.
* `SmallFieldStepNumbers.csp`, `γf`, `ᾱ₁`, `ᾱ₀`, `cloc`, `Cdet`, `E₀`: the numbers `c_sp`,
  `γ^f(M)`, `ᾱ₁`, `ᾱ₀`, `c_loc`, `C_det`, `E₀` at a block size `M` and a rate `κ`.
* `SmallFieldStepNumbers.cγ`, `cᾱ`: the numbers `c_γ` and `c` of the lower bounds
  `γ^f(M) ≥ c_γ M⁻⁵` and `ᾱ₀ ≥ c M⁻⁶`; `cᾱUnit`: the number `c` at `γ_κ = B_r = 1`.
* `SmallFieldStepNumbers.IsValues N L M κ E₀ ᾱ₀ ᾱ₁`: `E₀`, `ᾱ₀`, `ᾱ₁` are the values of the
  theorem for the numbers `N` at the block size `M` and the rate `κ`.

## Main statements

* `SmallFieldStepNumbers.Br_mul_ᾱ₀_add_ᾱ₁_le_γf`, `five_mul_C₁₈_mul_ᾱ₀_le`: the radii satisfy
  `eq:fluctuation-space-radii` with themselves as the radii of the old terms.
* `SmallFieldStepNumbers.space_admissible`: `4 M B_r ᾱ₀ + 2 ᾱ₁ < L c'_Γ` and `7 ᾱ₀ < γ_κ`.
* `SmallFieldStepNumbers.min_ᾱ₀_ᾱ₁`: `𝗆 = min {ᾱ₀, ᾱ₁} = ᾱ₀`; `cloc_le_csp`: `c_loc ≤ c_sp`.
* `SmallFieldStepNumbers.mul_ᾱ₁_le`, `mul_ᾱ₀_le`, `mul_ᾱ₀_add_ᾱ₁_le`: `M ᾱ₁ ≤ 1/16`,
  `M ᾱ₀ ≤ 1 / (80 M)` and `M (ᾱ₀ + ᾱ₁) ≤ γ_κ / 8`, whatever the numbers.
* `SmallFieldStepNumbers.div_pow_le_ᾱ₀`: `ᾱ₀ ≥ c M⁻⁶`, for fixed numbers the radii decrease as
  a power of the block size only.
* `SmallFieldStepNumbers.exists_forall_mul_exp_le_ᾱ₀`: `c e^{-δ M} ≤ ᾱ₀` for all large powers `M`
  of `L` (the number `M''(κ, B_r)` of the theorem), from upstream's `WalkFamilies.step_numbers`.
* `SmallFieldStepNumbers.exists_mul_exp_le_ᾱ₀`: `c e^{-δ M} ≤ ᾱ₀` for `M ≥ K (1 + log⁺ c_ᾱ⁻¹)`,
  with `K` independent of the numbers.
* `SmallFieldStepNumbers.posLog_inv_cᾱ_le`: `log⁺ c_ᾱ⁻¹ ≤ K + log B_r + log⁺ γ_κ⁻¹`, with
  `K = log⁺ (c_ᾱ|_{γ_κ = B_r = 1})⁻¹` formed from the numbers other than `γ_κ` and `B_r`.
* `SmallFieldStepNumbers.E₀_eq_stepE₀`: `E₀` is upstream's `WalkFamilies.stepE₀`.
* `SmallFieldStepNumbers.exists_isValues_iff`: numbers whose values are `E₀`, `ᾱ₀`, `ᾱ₁` exist iff
  `ᾱ₀ > 0`, `5 M ᾱ₀ ≤ ᾱ₁`, `M ᾱ₁ ≤ 1/16`, `E₀ ≥ 1` and `E₀ ≥ 66 (M + 1)⁴ e^{15κ}`.

## Implementation notes

* **The numbers are not tied to the statements which give them.**  A `SmallFieldStepNumbers` is
  any choice of numbers with the signs which the Core states.  That `a₆` is the number of
  `prop:space-stability`, `b` and `C₁₈` those of `prop:near-pairs`, and so on, is not part of the
  structure: a statement which gives the numbers of the Core provides it.  The lemmas here hold for
  every choice.  The numbers depend on the rate `κ`, through `γ_κ ≤ c_rl e^{-2¹⁷ κ}` (Core
  `thm:small-field-step`), so a bound for fixed numbers is not uniform in `κ`.
* **Two numbers `c'_Γ`.**  The Core forms `γ^f(M)` and `c_sp`, `c_loc` with one number `c'_Γ`, that
  of the local domains.  Upstream's statement of the theorem (`WalkFamilies.small_field_step`) forms
  `γ^f(M)` with the number `F.cGam'` of the domains and `c_sp`, `c_loc` with a second number `cΓ`;
  the structure has both (`cΓ'`, `cΓloc`), so that upstream's values are values here, and the
  Core's values are those with `cΓloc = cΓ'`.
* **`C_A ≥ 0`.**  The Core has `C_A ≥ 2` (`lem:activity-term`) and writes the lower bound of
  `γ^f(M)` with `16 C_A`; upstream's theorem gives `C_A ≥ 0`, with which `1 + C_A M⁴ ≤
  (1 + C_A) M⁴`, so `c_γ` is formed with `8 (1 + C_A)`, which is at most `16 C_A` when `C_A ≥ 1`.
* **`γ_κ ≤ 1`.**  The proof of `prop:localised-action` uses it ("where `γ ≤ 1`"); it gives the
  bounds of the radii which do not depend on the numbers.
* **Real arguments.**  The values are functions of real `L` and `M`, as upstream's `gamF`; the
  block size of a construction is `M = L^m`.
* The lower bound `γ^f(M) ≥ c_γ M⁻⁵` is also proved inside upstream's proof of `step_numbers`,
  for the numbers of that statement; it is stated here since the growth of the number `N_t` of the
  recursion of two runs reads it (Supplement `sec:age-weights`).

## References

* Core `thm:small-field-step` and its proof ("The numbers"), `eq:fluctuation-radius`,
  `eq:fluctuation-space-radii`, `prop:localised-action` and its proof,
  `eq:localised-space-radii`, `eq:localised-radii`,
  `lem:space-admissible`, `lem:determinant-polymers`, `lem:activity-term`, `prop:space-stability`,
  `prop:near-pairs`, `sec:constants`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WalkFamilies

/-! ### The expressions `γ^f`, `ᾱ₁`, `ᾱ₀` of upstream -/

variable {CA L M cΓ γ csp cs gf a₆ b α₁ C₁₈ Br x : ℝ}

/-- `γ^f > 0` (Core `eq:fluctuation-radius`). -/
theorem gamF_pos (hL : 0 < L) (hM : 0 < M) (hCA : 0 ≤ CA) (hcΓ : 0 < cΓ) (hγ : 0 < γ)
    (hcsp : 0 < csp) : 0 < gamF CA L M cΓ γ csp := by
  unfold gamF
  positivity

/-- `γ^f ≤ γ / (8 M)` (Core `eq:fluctuation-radius`). -/
theorem gamF_le_div (hCA : 0 ≤ CA) (hM : 0 < M) (hγ : 0 ≤ γ) :
    gamF CA L M cΓ γ csp ≤ γ / (8 * M) :=
  calc gamF CA L M cΓ γ csp ≤ min (L * cΓ) γ / (8 * M * (1 + CA * M ^ (4 : ℕ))) := min_le_left _ _
    _ ≤ γ / (8 * M * (1 + CA * M ^ (4 : ℕ))) :=
        div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
    _ ≤ γ / (8 * M) :=
        div_le_div_of_nonneg_left hγ (by positivity)
          (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))

/-- `γ^f ≤ c_sp / 2` (Core `eq:fluctuation-radius`). -/
theorem gamF_le_half : gamF CA L M cΓ γ csp ≤ csp / 2 :=
  min_le_right _ _

/-- **`γ^f(M) ≥ c_γ M⁻⁵`** for `M ≥ 1`, with `c_sp = c / M²` and
`c_γ = min {min {L c'_Γ, γ} / (8 (1 + C_A)), c / 2}` (Core, the proof of `thm:small-field-step`,
"The numbers"). -/
theorem div_pow_le_gamF (hL : 0 < L) (hCA : 0 ≤ CA) (hcΓ : 0 < cΓ) (hγ : 0 < γ) (hcs : 0 ≤ cs)
    (hM : 1 ≤ M) :
    min (min (L * cΓ) γ / (8 * (1 + CA))) (cs / 2) / M ^ (5 : ℕ) ≤
      gamF CA L M cΓ γ (cs / M ^ (2 : ℕ)) := by
  have hM0 : 0 < M := one_pos.trans_le hM
  have hm0 : 0 < min (L * cΓ) γ := lt_min (mul_pos hL hcΓ) hγ
  have h4 : 1 + CA * M ^ (4 : ℕ) ≤ (1 + CA) * M ^ (4 : ℕ) := by
    linarith [one_le_pow₀ (n := 4) hM]
  refine le_min ?_ ?_
  · calc min (min (L * cΓ) γ / (8 * (1 + CA))) (cs / 2) / M ^ (5 : ℕ)
        ≤ min (L * cΓ) γ / (8 * (1 + CA)) / M ^ (5 : ℕ) :=
          div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = min (L * cΓ) γ / (8 * M * ((1 + CA) * M ^ (4 : ℕ))) := by
          rw [div_div]
          ring_nf
      _ ≤ min (L * cΓ) γ / (8 * M * (1 + CA * M ^ (4 : ℕ))) :=
          div_le_div_of_nonneg_left hm0.le (by positivity)
            (mul_le_mul_of_nonneg_left h4 (by positivity))
  · calc min (min (L * cΓ) γ / (8 * (1 + CA))) (cs / 2) / M ^ (5 : ℕ)
        ≤ cs / 2 / M ^ (5 : ℕ) := div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ cs / 2 / M ^ (2 : ℕ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_right₀ hM (by norm_num))
      _ = cs / M ^ (2 : ℕ) / 2 := div_right_comm _ _ _

/-- `2 ᾱ₁ = min {γ^f, a₆, b}`. -/
theorem two_mul_stepα₁ : 2 * stepα₁ gf a₆ b = min gf (min a₆ b) := by
  unfold stepα₁
  ring

/-- `ᾱ₁ > 0`. -/
theorem stepα₁_pos (hgf : 0 < gf) (ha₆ : 0 < a₆) (hb : 0 < b) : 0 < stepα₁ gf a₆ b := by
  unfold stepα₁
  positivity

/-- `2 ᾱ₁ ≤ γ^f`. -/
theorem two_mul_stepα₁_le_left : 2 * stepα₁ gf a₆ b ≤ gf :=
  two_mul_stepα₁.trans_le (min_le_left _ _)

/-- `2 ᾱ₁ ≤ a₆`. -/
theorem two_mul_stepα₁_le_mid : 2 * stepα₁ gf a₆ b ≤ a₆ :=
  two_mul_stepα₁.trans_le ((min_le_right _ _).trans (min_le_left _ _))

/-- `2 ᾱ₁ ≤ b`, for the third number `b` of the minimum. -/
theorem two_mul_stepα₁_le_right : 2 * stepα₁ gf a₆ b ≤ b :=
  two_mul_stepα₁.trans_le ((min_le_right _ _).trans (min_le_right _ _))

/-- **`5 max {1, C₁₈} M B_r ᾱ₀ = ᾱ₁`.** -/
theorem mul_stepα₀ (hM : 0 < M) (hBr : 0 < Br) :
    5 * max 1 C₁₈ * M * Br * stepα₀ α₁ C₁₈ M Br = α₁ := by
  have : 0 < max 1 C₁₈ := one_pos.trans_le (le_max_left _ _)
  unfold stepα₀
  field_simp

/-- `ᾱ₀ > 0`. -/
theorem stepα₀_pos (hα₁ : 0 < α₁) (hM : 0 < M) (hBr : 0 < Br) : 0 < stepα₀ α₁ C₁₈ M Br := by
  have : 0 < max 1 C₁₈ := one_pos.trans_le (le_max_left _ _)
  unfold stepα₀
  positivity

/-- **`x ᾱ₀ ≤ ᾱ₁` for every `x ≤ 5 max {1, C₁₈} M B_r`**: the relations of the two radii (Core
`eq:fluctuation-space-radii`, `eq:localised-radii`) are of this form. -/
theorem mul_stepα₀_le (hα₁ : 0 ≤ α₁) (hM : 0 < M) (hBr : 0 < Br)
    (hx : x ≤ 5 * max 1 C₁₈ * M * Br) : x * stepα₀ α₁ C₁₈ M Br ≤ α₁ := by
  have h0 : 0 ≤ stepα₀ α₁ C₁₈ M Br := by
    have : 0 < max 1 C₁₈ := one_pos.trans_le (le_max_left _ _)
    unfold stepα₀
    positivity
  exact (mul_le_mul_of_nonneg_right hx h0).trans (mul_stepα₀ hM hBr).le

end WalkFamilies

namespace WilsonLoop

open WalkFamilies

/-- **The numbers of the Core on which the constants of the regular terms depend** (Core
`thm:small-field-step`, `eq:fluctuation-radius`, the proof of `prop:localised-action`): the number
`C_A` of `lem:activity-term`, the number `c'_Γ` of `lem:unit-inverse-walks` and the number `γ_κ`
of the local domains, the number `c'_Γ` with which `c_sp` and `c_loc` are formed (the same number in
the Core, a second one in upstream's statement of the theorem), the number `c'_loc` of the proof
of `prop:localised-action`, the number `a₆`
of `prop:space-stability`, the numbers `b`, `C₁₈` of `prop:near-pairs`, the constant `B_r ≥ 1` of
the spaces, the dimension `d` of the Lie algebra and the number `N_𝒟 C_log` of
`lem:determinant-polymers`, with the signs which the Core states.  The values of the theorem at a
block size and a rate are `SmallFieldStepNumbers.ᾱ₁`, `ᾱ₀`, `E₀`, `cloc`.

The structure does not say that the numbers are those of the statements named: see the module
docstring. -/
structure SmallFieldStepNumbers where
  /-- The number `C_A` of Core `lem:activity-term`. -/
  CA : ℝ
  /-- The number `c'_Γ` of Core `lem:unit-inverse-walks`, of the local domains. -/
  cΓ' : ℝ
  /-- The number `γ_κ` of the local domains (Core `thm:small-field-step`). -/
  γ : ℝ
  /-- The number `c'_Γ` with which `c_sp` and `c_loc` are formed (the proof of Core
  `prop:localised-action`).  In the Core it is `cΓ'`; upstream's statement of the theorem
  (`WalkFamilies.small_field_step`) has a second number `cΓ`. -/
  cΓloc : ℝ
  /-- The number `c'_loc` of the proof of Core `prop:localised-action`. -/
  cloc' : ℝ
  /-- The number `a₆` of Core `prop:space-stability`. -/
  a₆ : ℝ
  /-- The number `b` of Core `prop:near-pairs`. -/
  b : ℝ
  /-- The number `C₁₈` of Core `prop:near-pairs`. -/
  C₁₈ : ℝ
  /-- The constant `B_r` of the spaces of the pairs (Core `def:pair-space-layers`). -/
  Br : ℝ
  /-- The dimension `d = dim 𝔤`. -/
  d : ℕ
  /-- The number `N_𝒟 C_log` of Core `lem:determinant-polymers`. -/
  CD : ℝ
  /-- `C_A ≥ 0`. -/
  CA_nonneg : 0 ≤ CA
  /-- `c'_Γ > 0`. -/
  cΓ'_pos : 0 < cΓ'
  /-- `γ_κ > 0`. -/
  γ_pos : 0 < γ
  /-- `γ_κ ≤ 1` (the proof of Core `prop:localised-action`: "where `γ ≤ 1`"). -/
  γ_le_one : γ ≤ 1
  /-- `c'_Γ > 0`, for the number of `c_sp` and `c_loc`. -/
  cΓloc_pos : 0 < cΓloc
  /-- `c'_loc > 0`. -/
  cloc'_pos : 0 < cloc'
  /-- `a₆ > 0`. -/
  a₆_pos : 0 < a₆
  /-- `b > 0`. -/
  b_pos : 0 < b
  /-- `C₁₈ > 0`. -/
  C₁₈_pos : 0 < C₁₈
  /-- `B_r ≥ 1`. -/
  one_le_Br : 1 ≤ Br
  /-- `d ≥ 1`. -/
  d_pos : 0 < d
  /-- `N_𝒟 C_log ≥ 0`. -/
  CD_nonneg : 0 ≤ CD

namespace SmallFieldStepNumbers

variable (N : SmallFieldStepNumbers) (L M κ : ℝ)

/-! ### The values -/

/-- **The number `c_sp = c'_loc min {γ_κ, c'_Γ} / M²`** which bounds the radii of the pairs of the
new terms (the proof of Core `prop:localised-action`). -/
def csp : ℝ :=
  N.cloc' * min N.γ N.cΓloc / M ^ (2 : ℕ)

/-- **The radius `γ^f(M) = min {min {L c'_Γ, γ_κ} / (8 M (1 + C_A M⁴)), c_sp / 2}`** (Core
`eq:fluctuation-radius`). -/
def γf : ℝ :=
  gamF N.CA L M N.cΓ' N.γ (N.csp M)

/-- **The radius `ᾱ₁ = ½ min {γ^f(M), a₆, b / C₁₈}`** of the regular terms (Core
`thm:small-field-step`). -/
def ᾱ₁ : ℝ :=
  stepα₁ (N.γf L M) N.a₆ (N.b / N.C₁₈)

/-- **The radius `ᾱ₀ = ᾱ₁ / (5 max {1, C₁₈} M B_r)`** of the regular terms (Core
`thm:small-field-step`). -/
def ᾱ₀ : ℝ :=
  stepα₀ (N.ᾱ₁ L M) N.C₁₈ M N.Br

/-- **The number `c_loc = c'_loc min {𝗆, γ_κ, c'_Γ} / M²`** which bounds the constant of the
background, with `𝗆 = ᾱ₀` (the proof of Core `prop:localised-action`; `thm:small-field-step`: "the
setting of `prop:localised-action` with these numbers, `𝗆 = ᾱ₀`"). -/
def cloc : ℝ :=
  N.cloc' * min (N.ᾱ₀ L M) (min N.γ N.cΓloc) / M ^ (2 : ℕ)

/-- **The number `C_det = 2 (L M + 1)⁴ d e^{17 (κ₁ + 1)} N_𝒟 C_log`** of Core
`lem:determinant-polymers`, for `κ₁ = (23/20) κ + 2` (Core `thm:small-field-step`). -/
def Cdet : ℝ :=
  2 * (L * M + 1) ^ (4 : ℕ) * N.d * Real.exp (17 * (23 / 20 * κ + 2 + 1)) * N.CD

/-- **The bound `E₀ = max {1, 3 C_det, 66 d (M + 1)⁴ e^{15κ}}`** of the regular terms (Core
`thm:small-field-step`). -/
def E₀ : ℝ :=
  max 1 (max (3 * N.Cdet L M κ) (66 * N.d * (M + 1) ^ (4 : ℕ) * Real.exp (15 * κ)))

/-- **The number `c_γ = min {min {L c'_Γ, γ_κ} / (8 (1 + C_A)), ½ c'_loc min {γ_κ, c'_Γ}}`** of the
lower bound `γ^f(M) ≥ c_γ M⁻⁵` (Core, the proof of `thm:small-field-step`, "The numbers", where it
is written with `16 C_A` for `C_A ≥ 1`). -/
def cγ : ℝ :=
  min (min (L * N.cΓ') N.γ / (8 * (1 + N.CA))) (N.cloc' * min N.γ N.cΓloc / 2)

/-- **The number `min {c_γ, a₆, b / C₁₈} / (10 max {1, C₁₈} B_r)`** of the lower bound of `ᾱ₀` by
a multiple of `M⁻⁶` (Core, the proof of `thm:small-field-step`, "The numbers"). -/
def cᾱ : ℝ :=
  min (N.cγ L) (min N.a₆ (N.b / N.C₁₈)) / (10 * max 1 N.C₁₈ * N.Br)

/-- **The number `c_ᾱ` at `γ_κ = B_r = 1`**:
`min {c_γ|_{γ_κ = 1}, a₆, b / C₁₈} / (10 max {1, C₁₈})`, with
`c_γ|_{γ_κ = 1} = min {min {L c'_Γ, 1} / (8 (1 + C_A)), ½ c'_loc min {1, c'_Γ}}`.  It is formed from
`L`, `c'_Γ` (twice), `C_A`, `c'_loc`, `a₆`, `b` and `C₁₈` only, not from `γ_κ` or `B_r`, and
`c_ᾱ ≥ γ_κ c_ᾱ|_{γ_κ = B_r = 1} / B_r` (`mul_cᾱUnit_div_le_cᾱ`). -/
def cᾱUnit : ℝ :=
  min (min (min (L * N.cΓ') 1 / (8 * (1 + N.CA))) (N.cloc' * min 1 N.cΓloc / 2))
    (min N.a₆ (N.b / N.C₁₈)) / (10 * max 1 N.C₁₈)

variable {L M κ}

/-! ### The radius `γ^f(M)` -/

theorem Br_pos : 0 < N.Br :=
  one_pos.trans_le N.one_le_Br

theorem csp_pos (hM : 0 < M) : 0 < N.csp M := by
  have := N.cloc'_pos
  have := N.γ_pos
  have := N.cΓloc_pos
  unfold csp
  positivity

theorem γf_pos (hL : 0 < L) (hM : 0 < M) : 0 < N.γf L M :=
  gamF_pos hL hM N.CA_nonneg N.cΓ'_pos N.γ_pos (N.csp_pos hM)

/-- `γ^f(M) ≤ γ_κ / (8 M)`. -/
theorem γf_le_div (hM : 0 < M) : N.γf L M ≤ N.γ / (8 * M) :=
  gamF_le_div N.CA_nonneg hM N.γ_pos.le

/-- `γ^f(M) ≤ c_sp / 2`: the radii `B_r α'₀ + α'₁ ≤ γ^f` are at most `c_sp` (Core
`eq:fluctuation-radius`, `prop:localised-action`(ii)). -/
theorem γf_le_csp : N.γf L M ≤ N.csp M / 2 :=
  gamF_le_half

theorem cγ_pos (hL : 0 < L) : 0 < N.cγ L := by
  have := N.cloc'_pos
  have := N.γ_pos
  have := N.cΓ'_pos
  have := N.cΓloc_pos
  have := N.CA_nonneg
  unfold cγ
  positivity

/-- **`γ^f(M) ≥ c_γ M⁻⁵`** (Core, the proof of `thm:small-field-step`, "The numbers"). -/
theorem div_pow_le_γf (hL : 0 < L) (hM : 1 ≤ M) : N.cγ L / M ^ (5 : ℕ) ≤ N.γf L M :=
  div_pow_le_gamF hL N.CA_nonneg N.cΓ'_pos N.γ_pos
    (mul_nonneg N.cloc'_pos.le (le_min N.γ_pos.le N.cΓloc_pos.le)) hM

/-! ### The radii `ᾱ₀`, `ᾱ₁` -/

theorem ᾱ₁_pos (hL : 0 < L) (hM : 0 < M) : 0 < N.ᾱ₁ L M :=
  stepα₁_pos (N.γf_pos hL hM) N.a₆_pos (div_pos N.b_pos N.C₁₈_pos)

theorem ᾱ₀_pos (hL : 0 < L) (hM : 0 < M) : 0 < N.ᾱ₀ L M :=
  stepα₀_pos (N.ᾱ₁_pos hL hM) hM N.Br_pos

theorem cloc_pos (hL : 0 < L) (hM : 0 < M) : 0 < N.cloc L M := by
  have := N.cloc'_pos
  have := N.γ_pos
  have := N.cΓloc_pos
  have := N.ᾱ₀_pos hL hM
  unfold cloc
  positivity

/-- **`c_loc ≤ c_sp`** (the proof of Core `prop:localised-action`). -/
theorem cloc_le_csp (hM : 0 < M) : N.cloc L M ≤ N.csp M :=
  div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (min_le_right _ _) N.cloc'_pos.le) (by positivity)

/-- `2 ᾱ₁ ≤ γ^f(M)`. -/
theorem two_mul_ᾱ₁_le_γf : 2 * N.ᾱ₁ L M ≤ N.γf L M :=
  two_mul_stepα₁_le_left

/-- `2 ᾱ₁ ≤ a₆`: the radii are at most `a₆` (Core `prop:space-stability`). -/
theorem two_mul_ᾱ₁_le_a₆ : 2 * N.ᾱ₁ L M ≤ N.a₆ :=
  two_mul_stepα₁_le_mid

/-- **`C₁₈ ᾱ₁ ≤ b / 2`** (Core, the proof of `thm:small-field-step`, "The numbers"). -/
theorem C₁₈_mul_ᾱ₁_le : N.C₁₈ * N.ᾱ₁ L M ≤ N.b / 2 := by
  have h : 2 * N.ᾱ₁ L M ≤ N.b / N.C₁₈ := two_mul_stepα₁_le_right
  rw [le_div_iff₀ N.C₁₈_pos] at h
  linarith

/-- **`5 max {1, C₁₈} M B_r ᾱ₀ = ᾱ₁`.** -/
theorem mul_ᾱ₀ (hM : 0 < M) : 5 * max 1 N.C₁₈ * M * N.Br * N.ᾱ₀ L M = N.ᾱ₁ L M :=
  mul_stepα₀ hM N.Br_pos

/-- **`5 C₁₈ M ᾱ₀ ≤ ᾱ₁`**, the last condition of Core `eq:fluctuation-space-radii` with the radii
themselves as those of the old terms; it contains the last condition `4 C₁₈ M α'₀ ≤ α₁` of Core
`eq:localised-space-radii`, which is the fourth condition of Core `eq:localised-radii` at the
pairs of the space of the new terms. -/
theorem five_mul_C₁₈_mul_ᾱ₀_le (hL : 0 < L) (hM : 0 < M) :
    5 * N.C₁₈ * M * N.ᾱ₀ L M ≤ N.ᾱ₁ L M := by
  refine mul_stepα₀_le (N.ᾱ₁_pos hL hM).le hM N.Br_pos ?_
  calc 5 * N.C₁₈ * M ≤ 5 * max 1 N.C₁₈ * M := by
        gcongr
        exact le_max_right _ _
    _ ≤ 5 * max 1 N.C₁₈ * M * N.Br :=
        le_mul_of_one_le_right (by positivity) N.one_le_Br

/-- **`5 M ᾱ₀ ≤ ᾱ₁`**, whatever the numbers. -/
theorem five_mul_ᾱ₀_le (hL : 0 < L) (hM : 0 < M) : 5 * M * N.ᾱ₀ L M ≤ N.ᾱ₁ L M := by
  refine mul_stepα₀_le (N.ᾱ₁_pos hL hM).le hM N.Br_pos ?_
  calc 5 * M = 5 * 1 * M := by ring
    _ ≤ 5 * max 1 N.C₁₈ * M := by
        gcongr
        exact le_max_left _ _
    _ ≤ 5 * max 1 N.C₁₈ * M * N.Br :=
        le_mul_of_one_le_right (by positivity) N.one_le_Br

/-- `5 B_r ᾱ₀ ≤ ᾱ₁`, for `M ≥ 1`. -/
theorem five_mul_Br_mul_ᾱ₀_le (hL : 0 < L) (hM : 1 ≤ M) :
    5 * N.Br * N.ᾱ₀ L M ≤ N.ᾱ₁ L M := by
  have hM0 : 0 < M := one_pos.trans_le hM
  have hBr := N.Br_pos
  refine mul_stepα₀_le (N.ᾱ₁_pos hL hM0).le hM0 hBr ?_
  have h : (1 : ℝ) ≤ max 1 N.C₁₈ * M := one_le_mul_of_one_le_of_one_le (le_max_left _ _) hM
  calc 5 * N.Br = 5 * 1 * N.Br := by ring
    _ ≤ 5 * (max 1 N.C₁₈ * M) * N.Br := by gcongr
    _ = 5 * max 1 N.C₁₈ * M * N.Br := by ring

/-- `ᾱ₀ ≤ ᾱ₁`, for `M ≥ 1`. -/
theorem ᾱ₀_le_ᾱ₁ (hL : 0 < L) (hM : 1 ≤ M) : N.ᾱ₀ L M ≤ N.ᾱ₁ L M := by
  have hM0 : 0 < M := one_pos.trans_le hM
  have h := N.five_mul_ᾱ₀_le hL hM0
  have h0 := N.ᾱ₀_pos hL hM0
  nlinarith

/-- **`𝗆 = min {ᾱ₀, ᾱ₁} = ᾱ₀`** (Core `thm:small-field-step`: "`𝗆 = ᾱ₀`"), for `M ≥ 1`. -/
theorem min_ᾱ₀_ᾱ₁ (hL : 0 < L) (hM : 1 ≤ M) : min (N.ᾱ₀ L M) (N.ᾱ₁ L M) = N.ᾱ₀ L M :=
  min_eq_left (N.ᾱ₀_le_ᾱ₁ hL hM)

/-- `𝗆 = ᾱ₀ ≤ a₆` (Core `thm:fluctuation-integral`: "every `𝗆 ∈ (0, a₆]`"). -/
theorem ᾱ₀_le_a₆ (hL : 0 < L) (hM : 1 ≤ M) : N.ᾱ₀ L M ≤ N.a₆ := by
  have h := N.ᾱ₀_le_ᾱ₁ hL hM
  have h' := N.two_mul_ᾱ₁_le_a₆ (L := L) (M := M)
  have h0 := N.ᾱ₁_pos hL (one_pos.trans_le hM)
  linarith

/-- **`B_r ᾱ₀ + ᾱ₁ ≤ (6/5) ᾱ₁`** (Core, the proof of `thm:small-field-step`, "The numbers"). -/
theorem Br_mul_ᾱ₀_add_ᾱ₁_le (hL : 0 < L) (hM : 1 ≤ M) :
    N.Br * N.ᾱ₀ L M + N.ᾱ₁ L M ≤ 6 / 5 * N.ᾱ₁ L M := by
  have h := N.five_mul_Br_mul_ᾱ₀_le hL hM
  linarith

/-- **`B_r ᾱ₀ + ᾱ₁ ≤ γ^f(M)`**, the first condition of Core `eq:fluctuation-space-radii`. -/
theorem Br_mul_ᾱ₀_add_ᾱ₁_le_γf (hL : 0 < L) (hM : 1 ≤ M) :
    N.Br * N.ᾱ₀ L M + N.ᾱ₁ L M ≤ N.γf L M := by
  have h := N.Br_mul_ᾱ₀_add_ᾱ₁_le hL hM
  have h' := N.two_mul_ᾱ₁_le_γf (L := L) (M := M)
  have h0 := N.ᾱ₁_pos hL (one_pos.trans_le hM)
  linarith

/-- **`4 M B_r ᾱ₀ + 2 ᾱ₁ < L c'_Γ` and `7 ᾱ₀ < γ_κ`**, the hypotheses of Core
`lem:space-admissible` (the proof of `thm:small-field-step`, "The numbers"), from upstream's
`WalkFamilies.gamF_adm`. -/
theorem space_admissible (hL : 0 < L) (hM : 1 ≤ M) :
    4 * M * N.Br * N.ᾱ₀ L M + 2 * N.ᾱ₁ L M < L * N.cΓ' ∧ 7 * N.ᾱ₀ L M < N.γ := by
  have hM0 : 0 < M := one_pos.trans_le hM
  have h := gamF_adm hL hM N.CA_nonneg N.cΓ'_pos N.γ_pos N.one_le_Br (N.ᾱ₀_pos hL hM0)
    (N.ᾱ₁_pos hL hM0) (N.Br_mul_ᾱ₀_add_ᾱ₁_le_γf hL hM) le_rfl
    (mul_nonneg N.CA_nonneg (pow_nonneg hM0.le 4))
  simpa using h

/-- **`ᾱ₁ ≤ γ_κ / (16 M)`.** -/
theorem ᾱ₁_le_div (hM : 0 < M) : N.ᾱ₁ L M ≤ N.γ / (16 * M) := by
  have h := (N.two_mul_ᾱ₁_le_γf (L := L) (M := M)).trans (N.γf_le_div hM)
  have h' : N.γ / (16 * M) = N.γ / (8 * M) / 2 := by
    rw [div_div]
    ring_nf
  linarith

/-- **`M ᾱ₁ ≤ 1/16`**, whatever the numbers. -/
theorem mul_ᾱ₁_le (hM : 0 < M) : M * N.ᾱ₁ L M ≤ 1 / 16 := by
  have h := mul_le_mul_of_nonneg_left (N.ᾱ₁_le_div (L := L) hM) hM.le
  have h' : M * (N.γ / (16 * M)) = N.γ / 16 := by
    field_simp
  linarith [N.γ_le_one]

/-- **`M ᾱ₀ ≤ 1 / (80 M)`**, whatever the numbers: a bound `C M ᾱ₀ ≤ θ` of the radius by the
block size (the last condition of Core `eq:localised-radii`; Supplement `lem:scale-constituents`)
holds for `M ≥ C / (80 θ)`. -/
theorem mul_ᾱ₀_le (hL : 0 < L) (hM : 0 < M) : M * N.ᾱ₀ L M ≤ 1 / (80 * M) := by
  have h := N.five_mul_ᾱ₀_le hL hM
  have h' := N.mul_ᾱ₁_le (L := L) hM
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- **`M (ᾱ₀ + ᾱ₁) ≤ γ_κ / 8`**, for `M ≥ 1` (Core `eq:fluctuation-radius`: `ᾱ₁ ≤ ½ γ^f(M) ≤
γ_κ / (16 M)`): the radii of the regular terms are as small against the block size as `γ_κ`. -/
theorem mul_ᾱ₀_add_ᾱ₁_le (hL : 0 < L) (hM : 1 ≤ M) : M * (N.ᾱ₀ L M + N.ᾱ₁ L M) ≤ N.γ / 8 := by
  have hM0 : 0 < M := one_pos.trans_le hM
  have h₁ := mul_le_mul_of_nonneg_left (N.ᾱ₁_le_div (L := L) hM0) hM0.le
  have h₁' : M * (N.γ / (16 * M)) = N.γ / 16 := by
    field_simp
  have h₅ := N.five_mul_ᾱ₀_le hL hM0
  have hα := N.ᾱ₁_pos hL hM0
  have hγ := N.γ_pos
  nlinarith

/-- **`ᾱ₀ ≥ c M⁻⁶`** with `c = min {c_γ, a₆, b / C₁₈} / (10 max {1, C₁₈} B_r)` (Core, the proof of
`thm:small-field-step`, "The numbers"): for fixed numbers the radii of the regular terms decrease as
a power of the block size only.  The number `c` depends on the rate `κ` through `γ_κ`. -/
theorem div_pow_le_ᾱ₀ (hL : 0 < L) (hM : 1 ≤ M) : N.cᾱ L / M ^ (6 : ℕ) ≤ N.ᾱ₀ L M := by
  have hM0 : 0 < M := one_pos.trans_le hM
  have hBr := N.Br_pos
  have hmax : 0 < max 1 N.C₁₈ := one_pos.trans_le (le_max_left _ _)
  have hc := N.cγ_pos hL
  have hbC : 0 < N.b / N.C₁₈ := div_pos N.b_pos N.C₁₈_pos
  have hmin : 0 < min N.a₆ (N.b / N.C₁₈) := lt_min N.a₆_pos hbC
  have h5 : (1 : ℝ) ≤ M ^ (5 : ℕ) := one_le_pow₀ hM
  -- `min {c_γ, a₆, b / C₁₈} M⁻⁵ ≤ 2 ᾱ₁`
  have h₁ : min (N.cγ L) (min N.a₆ (N.b / N.C₁₈)) / M ^ (5 : ℕ) ≤ 2 * N.ᾱ₁ L M := by
    rw [ᾱ₁, two_mul_stepα₁]
    refine le_min ?_ ?_
    · exact (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)).trans
        (N.div_pow_le_γf hL hM)
    · exact (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)).trans
        (div_le_self hmin.le h5)
  have h₂ : N.cᾱ L / M ^ (6 : ℕ) =
      min (N.cγ L) (min N.a₆ (N.b / N.C₁₈)) / M ^ (5 : ℕ) / 2 / (5 * max 1 N.C₁₈ * M * N.Br) := by
    unfold cᾱ
    field_simp
    ring
  rw [h₂, ᾱ₀, stepα₀]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem cᾱ_pos (hL : 0 < L) : 0 < N.cᾱ L := by
  have hBr := N.Br_pos
  have hmax : 0 < max 1 N.C₁₈ := one_pos.trans_le (le_max_left _ _)
  have hc := N.cγ_pos hL
  have hbC : 0 < N.b / N.C₁₈ := div_pos N.b_pos N.C₁₈_pos
  have := N.a₆_pos
  unfold cᾱ
  positivity

/-- **`c e^{-δ M} ≤ ᾱ₀` for all large powers `M` of `L`** (Core `thm:small-field-step`: the
power `M''(κ, B_r)` of `L`; `prop:localised-action`: `C₂₀ e^{-δ₆ M / 2} ≤ 𝗆`), from upstream's
`WalkFamilies.step_numbers`. -/
theorem exists_forall_mul_exp_le_ᾱ₀ {L : ℕ} (hL : 2 ≤ L) (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      c * Real.exp (-δ * (L : ℝ) ^ m) ≤ N.ᾱ₀ L ((L : ℝ) ^ m) := by
  obtain ⟨m₀, h⟩ := step_numbers hL N.CA_nonneg N.cΓ'_pos N.γ_pos
    (cs := N.cloc' * min N.γ N.cΓloc)
    (mul_pos N.cloc'_pos (lt_min N.γ_pos N.cΓloc_pos)) N.a₆_pos (div_pos N.b_pos N.C₁₈_pos)
    N.one_le_Br (C₁₈ := N.C₁₈) (C₂₀ := max c 1) (lt_max_of_lt_right one_pos)
    (δ₆ := 2 * δ) (by positivity)
  refine ⟨m₀, fun m hm ↦ ?_⟩
  have h' := h m hm
  rw [mul_div_cancel_left₀ _ (two_ne_zero)] at h'
  exact (mul_le_mul_of_nonneg_right (le_max_left c 1) (Real.exp_pos _).le).trans h'

open scoped Real in
/-- **`c e^{-δ M} ≤ ᾱ₀` beyond a threshold linear in `log⁺ c_ᾱ⁻¹`** (Core, the proof of
`thm:small-field-step`, "The numbers", condition (b): `C₂₀ e^{-δ₆ M / 2} ≤ ᾱ₀`): there is `K ≥ 1`,
which depends on `c` and `δ` only, such that for all numbers `N`, `L > 0` and
`M ≥ K (1 + log⁺ c_ᾱ⁻¹)`, `c e^{-δ M} ≤ ᾱ₀`.  It is the quantitative form of
`exists_forall_mul_exp_le_ᾱ₀`: with `ᾱ₀ ≥ c_ᾱ M⁻⁶` (`div_pow_le_ᾱ₀`) the condition becomes
`c M⁶ e^{-δ M} ≤ c_ᾱ` (`Real.exists_mul_pow_mul_exp_neg_le_exp_neg`); `log⁺ c_ᾱ⁻¹` is bounded by
`posLog_inv_cᾱ_le`. -/
theorem exists_mul_exp_le_ᾱ₀ (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (N : SmallFieldStepNumbers) {L M : ℝ}, 0 < L →
      K * (1 + log⁺ (N.cᾱ L)⁻¹) ≤ M → c * Real.exp (-δ * M) ≤ N.ᾱ₀ L M := by
  obtain ⟨K, -, h⟩ := Real.exists_mul_pow_mul_exp_neg_le_exp_neg c 6 hδ
  refine ⟨max K 1, le_max_right _ _, fun N L M hL hKM ↦ ?_⟩
  have hp : 0 ≤ log⁺ (N.cᾱ L)⁻¹ := Real.posLog_nonneg
  have hM : 1 ≤ M := (one_le_mul_of_one_le_of_one_le (le_max_right _ _) (by linarith)).trans hKM
  have h₁ := (h hp ((mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans hKM)).trans
    (Real.exp_neg_posLog_inv_le (N.cᾱ_pos hL))
  refine le_trans ?_ (N.div_pow_le_ᾱ₀ hL hM)
  rw [le_div_iff₀ (by positivity), neg_mul]
  calc c * Real.exp (-(δ * M)) * M ^ 6 = c * M ^ 6 * Real.exp (-(δ * M)) := by ring
    _ ≤ _ := h₁

theorem cᾱUnit_pos (hL : 0 < L) : 0 < N.cᾱUnit L := by
  have := N.cloc'_pos
  have := N.cΓ'_pos
  have := N.cΓloc_pos
  have := N.CA_nonneg
  have := N.a₆_pos
  have hbC : 0 < N.b / N.C₁₈ := div_pos N.b_pos N.C₁₈_pos
  have hmax : 0 < max 1 N.C₁₈ := one_pos.trans_le (le_max_left _ _)
  unfold cᾱUnit
  positivity

/-- `min {x, γ} ≥ γ min {x, 1}` for `0 ≤ γ ≤ 1` and `x ≥ 0`. -/
private theorem mul_min_one_le_min {x γ : ℝ} (hx : 0 ≤ x) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    γ * min x 1 ≤ min x γ :=
  le_min ((mul_le_of_le_one_left (le_min hx zero_le_one) hγ1).trans (min_le_left _ _))
    ((mul_le_mul_of_nonneg_left (min_le_right _ _) hγ).trans_eq (mul_one γ))

/-- **`c_ᾱ ≥ γ_κ c_ᾱ|_{γ_κ = B_r = 1} / B_r`** (Core, the proof of `thm:small-field-step`, "The
numbers": `ᾱ₀ ≥ c M⁻⁶`, where `c` is a multiple of `γ_κ / B_r`), by `γ_κ ≤ 1`. -/
theorem mul_cᾱUnit_div_le_cᾱ (hL : 0 < L) : N.γ * N.cᾱUnit L / N.Br ≤ N.cᾱ L := by
  have hγ := N.γ_pos
  have hγ1 := N.γ_le_one
  have hBr := N.Br_pos
  have hmax : 0 < max 1 N.C₁₈ := one_pos.trans_le (le_max_left _ _)
  have hbC : 0 < N.b / N.C₁₈ := div_pos N.b_pos N.C₁₈_pos
  have := N.a₆_pos
  have := N.cloc'_pos
  have := N.CA_nonneg
  -- `γ c_γ|_{γ = 1} ≤ c_γ`
  have hcγ : N.γ * min (min (L * N.cΓ') 1 / (8 * (1 + N.CA))) (N.cloc' * min 1 N.cΓloc / 2) ≤
      N.cγ L := by
    rw [mul_min_of_nonneg _ _ hγ.le, cγ]
    refine min_le_min ?_ ?_
    · rw [← mul_div_assoc]
      gcongr
      exact mul_min_one_le_min (mul_pos hL N.cΓ'_pos).le hγ.le hγ1
    · rw [← mul_div_assoc, mul_left_comm]
      gcongr
      rw [min_comm 1, min_comm N.γ]
      exact mul_min_one_le_min N.cΓloc_pos.le hγ.le hγ1
  have hm : N.γ * min (min (min (L * N.cΓ') 1 / (8 * (1 + N.CA))) (N.cloc' * min 1 N.cΓloc / 2))
      (min N.a₆ (N.b / N.C₁₈)) ≤ min (N.cγ L) (min N.a₆ (N.b / N.C₁₈)) := by
    rw [mul_min_of_nonneg _ _ hγ.le]
    exact min_le_min hcγ (mul_le_of_le_one_left (by positivity) hγ1)
  rw [cᾱUnit, cᾱ, mul_div_assoc', div_div]
  exact div_le_div_of_nonneg_right hm (by positivity)

open scoped Real in
/-- **`log⁺ c_ᾱ⁻¹ ≤ log⁺ (c_ᾱ|_{γ_κ = B_r = 1})⁻¹ + log B_r + log⁺ γ_κ⁻¹`** (Core, the proof of
`thm:small-field-step`, "The numbers"): the threshold `K (1 + log⁺ c_ᾱ⁻¹)` of
`exists_mul_exp_le_ᾱ₀` is at most linear in `log B_r` and `log⁺ γ_κ⁻¹`, with a constant
(`cᾱUnit`) formed from the numbers other than `γ_κ` and `B_r`. -/
theorem posLog_inv_cᾱ_le (hL : 0 < L) :
    log⁺ (N.cᾱ L)⁻¹ ≤ log⁺ (N.cᾱUnit L)⁻¹ + Real.log N.Br + log⁺ N.γ⁻¹ := by
  have hBr := N.Br_pos
  refine (Real.posLog_inv_le_posLog_inv (by have := N.cᾱUnit_pos hL; have := N.γ_pos; positivity)
    (N.mul_cᾱUnit_div_le_cᾱ hL)).trans ?_
  rw [div_eq_mul_inv, mul_inv, mul_inv, inv_inv]
  refine Real.posLog_mul.trans ?_
  rw [← Real.posLog_eq_log (by rw [abs_of_pos hBr]; exact N.one_le_Br)]
  linarith [Real.posLog_mul (x := N.γ⁻¹) (y := (N.cᾱUnit L)⁻¹)]

/-! ### The bound `E₀` -/

theorem Cdet_nonneg (hLM : 0 ≤ L * M) : 0 ≤ N.Cdet L M κ := by
  have := N.CD_nonneg
  unfold Cdet
  positivity

/-- `E₀ ≥ 1` (Core `sec:constants`). -/
theorem one_le_E₀ : 1 ≤ N.E₀ L M κ :=
  le_max_left _ _

/-- `3 C_det ≤ E₀`. -/
theorem three_mul_Cdet_le_E₀ : 3 * N.Cdet L M κ ≤ N.E₀ L M κ :=
  (le_max_left _ _).trans (le_max_right _ _)

/-- `66 d (M + 1)⁴ e^{15κ} ≤ E₀`. -/
theorem mul_exp_le_E₀ : 66 * N.d * (M + 1) ^ (4 : ℕ) * Real.exp (15 * κ) ≤ N.E₀ L M κ :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- **`66 (M + 1)⁴ e^{15κ} ≤ E₀`**, whatever the numbers. -/
theorem sixty_six_mul_le_E₀ (hM : 0 ≤ M) :
    66 * (M + 1) ^ (4 : ℕ) * Real.exp (15 * κ) ≤ N.E₀ L M κ := by
  refine le_trans ?_ N.mul_exp_le_E₀
  have hd : (1 : ℝ) ≤ N.d := by exact_mod_cast N.d_pos
  have h : 0 ≤ (M + 1) ^ (4 : ℕ) * Real.exp (15 * κ) := by positivity
  nlinarith

/-- **`E₀` is upstream's `WalkFamilies.stepE₀`** at `M = L^m`, when `N_𝒟 C_log` is formed with the
numbers `F` of the activities. -/
theorem E₀_eq_stepE₀ (F : ActNums) (hCD : N.CD = countND F.RW * F.CL) (L m : ℕ) (κ : ℝ) :
    N.E₀ L ((L : ℝ) ^ m) κ = stepE₀ F N.d L m κ := by
  unfold E₀ Cdet stepE₀
  rw [hCD]
  push_cast
  rw [pow_succ']
  congr 3
  ring

end SmallFieldStepNumbers

/-! ### The values of the theorem -/

/-- **`E₀`, `ᾱ₀`, `ᾱ₁` are the values of Core `thm:small-field-step`** for the numbers `N` at the
block size `M` and the rate `κ`: `ᾱ₁ = ½ min {γ^f(M), a₆, b / C₁₈}`,
`ᾱ₀ = ᾱ₁ / (5 max {1, C₁₈} M B_r)` and `E₀ = max {1, 3 C_det, 66 d (M + 1)⁴ e^{15κ}}` ([WL]
`app:constants`, stage 4: "the constants `E₀`, `ᾱ₀`, `ᾱ₁` of the regular terms, which Core
`thm:small-field-step` gives in terms of the earlier constants"). -/
structure SmallFieldStepNumbers.IsValues (N : SmallFieldStepNumbers) (L M κ E₀ ᾱ₀ ᾱ₁ : ℝ) :
    Prop where
  /-- `ᾱ₁ = ½ min {γ^f(M), a₆, b / C₁₈}`. -/
  ᾱ₁_eq : ᾱ₁ = N.ᾱ₁ L M
  /-- `ᾱ₀ = ᾱ₁ / (5 max {1, C₁₈} M B_r)`. -/
  ᾱ₀_eq : ᾱ₀ = N.ᾱ₀ L M
  /-- `E₀ = max {1, 3 C_det, 66 d (M + 1)⁴ e^{15κ}}`. -/
  E₀_eq : E₀ = N.E₀ L M κ

namespace SmallFieldStepNumbers

/-- **The numbers `N` give their own values**: `E₀`, `ᾱ₀`, `ᾱ₁` of `N` at `M` and `κ` are values. -/
theorem isValues (N : SmallFieldStepNumbers) (L M κ : ℝ) :
    N.IsValues L M κ (N.E₀ L M κ) (N.ᾱ₀ L M) (N.ᾱ₁ L M) :=
  ⟨rfl, rfl, rfl⟩

namespace IsValues

variable {N : SmallFieldStepNumbers} {L M κ E₀ ᾱ₀ ᾱ₁ : ℝ} (h : N.IsValues L M κ E₀ ᾱ₀ ᾱ₁)
include h

theorem ᾱ₀_pos (hL : 0 < L) (hM : 0 < M) : 0 < ᾱ₀ :=
  h.ᾱ₀_eq ▸ N.ᾱ₀_pos hL hM

theorem ᾱ₁_pos (hL : 0 < L) (hM : 0 < M) : 0 < ᾱ₁ :=
  h.ᾱ₁_eq ▸ N.ᾱ₁_pos hL hM

/-- `E₀ ≥ 1` (Core `sec:constants`). -/
theorem one_le_E₀ : 1 ≤ E₀ :=
  h.E₀_eq ▸ N.one_le_E₀

/-- **`5 M ᾱ₀ ≤ ᾱ₁`** (Core `thm:small-field-step`: `ᾱ₀ = ᾱ₁ / (5 max {1, C₁₈} M B_r)`). -/
theorem five_mul_ᾱ₀_le (hL : 0 < L) (hM : 0 < M) : 5 * M * ᾱ₀ ≤ ᾱ₁ :=
  h.ᾱ₀_eq ▸ h.ᾱ₁_eq ▸ N.five_mul_ᾱ₀_le hL hM

/-- `ᾱ₀ ≤ ᾱ₁`, for `M ≥ 1`. -/
theorem ᾱ₀_le_ᾱ₁ (hL : 0 < L) (hM : 1 ≤ M) : ᾱ₀ ≤ ᾱ₁ :=
  h.ᾱ₀_eq ▸ h.ᾱ₁_eq ▸ N.ᾱ₀_le_ᾱ₁ hL hM

/-- **`𝗆 = min {ᾱ₀, ᾱ₁} = ᾱ₀`** (Core `thm:small-field-step`), for `M ≥ 1`. -/
theorem min_ᾱ₀_ᾱ₁ (hL : 0 < L) (hM : 1 ≤ M) : min ᾱ₀ ᾱ₁ = ᾱ₀ :=
  min_eq_left (h.ᾱ₀_le_ᾱ₁ hL hM)

/-- **`M ᾱ₁ ≤ 1/16`** (Core `eq:fluctuation-radius`: `ᾱ₁ ≤ ½ γ^f(M) ≤ γ_κ / (16 M)`, and
`γ_κ ≤ 1`). -/
theorem mul_ᾱ₁_le (hM : 0 < M) : M * ᾱ₁ ≤ 1 / 16 :=
  h.ᾱ₁_eq ▸ N.mul_ᾱ₁_le hM

/-- **`M ᾱ₀ ≤ 1 / (80 M)`.** -/
theorem mul_ᾱ₀_le (hL : 0 < L) (hM : 0 < M) : M * ᾱ₀ ≤ 1 / (80 * M) :=
  h.ᾱ₀_eq ▸ N.mul_ᾱ₀_le hL hM

/-- **`M (ᾱ₀ + ᾱ₁) ≤ γ_κ / 8`**, for `M ≥ 1`. -/
theorem mul_ᾱ₀_add_ᾱ₁_le (hL : 0 < L) (hM : 1 ≤ M) : M * (ᾱ₀ + ᾱ₁) ≤ N.γ / 8 :=
  h.ᾱ₀_eq ▸ h.ᾱ₁_eq ▸ N.mul_ᾱ₀_add_ᾱ₁_le hL hM

/-- **`ᾱ₀ ≥ c M⁻⁶`**, with the number `c` of `SmallFieldStepNumbers.cᾱ`, for `M ≥ 1`. -/
theorem div_pow_le_ᾱ₀ (hL : 0 < L) (hM : 1 ≤ M) : N.cᾱ L / M ^ (6 : ℕ) ≤ ᾱ₀ :=
  h.ᾱ₀_eq ▸ N.div_pow_le_ᾱ₀ hL hM

/-- **`E₀ ≥ 66 (M + 1)⁴ e^{15κ}`.** -/
theorem sixty_six_mul_le_E₀ (hM : 0 ≤ M) : 66 * (M + 1) ^ (4 : ℕ) * Real.exp (15 * κ) ≤ E₀ :=
  h.E₀_eq ▸ N.sixty_six_mul_le_E₀ hM

end IsValues

/-- **What the values of Core `thm:small-field-step` hold when the numbers are free**: for
`L > 0` and `M ≥ 1` there are numbers `N` whose values at the block size `M` and the rate `κ` are
`E₀`, `ᾱ₀`, `ᾱ₁` iff `ᾱ₀ > 0`, `5 M ᾱ₀ ≤ ᾱ₁`, `M ᾱ₁ ≤ 1/16`, `E₀ ≥ 1` and
`E₀ ≥ 66 (M + 1)⁴ e^{15κ}`.  So a statement which assumes the values for some numbers assumes
these relations and no more; the numbers of the Core satisfy more (their defining properties),
which is not stated. -/
theorem exists_isValues_iff {L M κ E₀ ᾱ₀ ᾱ₁ : ℝ} (hL : 0 < L) (hM : 1 ≤ M) :
    (∃ N : SmallFieldStepNumbers, N.IsValues L M κ E₀ ᾱ₀ ᾱ₁) ↔
      0 < ᾱ₀ ∧ 5 * M * ᾱ₀ ≤ ᾱ₁ ∧ M * ᾱ₁ ≤ 1 / 16 ∧ 1 ≤ E₀ ∧
        66 * (M + 1) ^ (4 : ℕ) * Real.exp (15 * κ) ≤ E₀ := by
  have hM0 : 0 < M := one_pos.trans_le hM
  refine ⟨fun ⟨N, h⟩ ↦ ⟨h.ᾱ₀_pos hL hM0, h.five_mul_ᾱ₀_le hL hM0, h.mul_ᾱ₁_le hM0, h.one_le_E₀,
    h.sixty_six_mul_le_E₀ hM0.le⟩, fun ⟨h₀, h₁, h₂, hE, h₃⟩ ↦ ?_⟩
  have hα₁ : 0 < ᾱ₁ := lt_of_lt_of_le (by positivity) h₁
  have hD : 0 < 2 * (L * M + 1) ^ (4 : ℕ) * Real.exp (17 * (23 / 20 * κ + 2 + 1)) := by positivity
  -- `γ_κ = 1`, `C_A = 0`, `L c'_Γ ≥ 1` and `c_sp = 1 / (4 M)` give `γ^f(M) = 1 / (8 M)`; then
  -- `a₆ = b = 2 ᾱ₁`, `C₁₈ = 1`, `B_r = ᾱ₁ / (5 M ᾱ₀)`, `d = 1` and `3 C_det = E₀`.
  let N : SmallFieldStepNumbers :=
    { CA := 0
      cΓ' := 1 + 1 / L
      γ := 1
      cΓloc := 1 + 1 / L
      cloc' := M / 4
      a₆ := 2 * ᾱ₁
      b := 2 * ᾱ₁
      C₁₈ := 1
      Br := ᾱ₁ / (5 * M * ᾱ₀)
      d := 1
      CD := E₀ / (3 * (2 * (L * M + 1) ^ (4 : ℕ) * Real.exp (17 * (23 / 20 * κ + 2 + 1))))
      CA_nonneg := le_rfl
      cΓ'_pos := by positivity
      γ_pos := one_pos
      γ_le_one := le_rfl
      cΓloc_pos := by positivity
      cloc'_pos := by positivity
      a₆_pos := by positivity
      b_pos := by positivity
      C₁₈_pos := one_pos
      one_le_Br := by rwa [one_le_div (by positivity)]
      d_pos := one_pos
      CD_nonneg := div_nonneg (zero_le_one.trans hE) (by positivity) }
  have hγf : N.γf L M = 1 / (8 * M) := by
    have h1 : min (L * (1 + 1 / L)) 1 = 1 := min_eq_right (by field_simp; linarith)
    have h2 : min (1 : ℝ) (1 + 1 / L) = 1 := min_eq_left (by linarith [one_div_pos.2 hL])
    simp only [SmallFieldStepNumbers.γf, SmallFieldStepNumbers.csp, WalkFamilies.gamF, N, h1, h2]
    rw [show M / 4 * 1 / M ^ (2 : ℕ) / 2 = 1 / (8 * M) by field_simp; ring,
      show 8 * M * (1 + 0 * M ^ (4 : ℕ)) = 8 * M by ring, min_self]
  have hᾱ₁ : N.ᾱ₁ L M = ᾱ₁ := by
    have h16 : 2 * ᾱ₁ ≤ 1 / (8 * M) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    rw [SmallFieldStepNumbers.ᾱ₁, WalkFamilies.stepα₁, hγf]
    simp only [N, div_one, min_self, min_eq_right h16]
    ring
  refine ⟨N, hᾱ₁.symm, ?_, ?_⟩
  · rw [SmallFieldStepNumbers.ᾱ₀, hᾱ₁, WalkFamilies.stepα₀]
    simp only [N, max_self]
    field_simp
  · have hC : 3 * N.Cdet L M κ = E₀ := by
      simp only [SmallFieldStepNumbers.Cdet, N, Nat.cast_one, mul_one]
      field_simp
    rw [SmallFieldStepNumbers.E₀, hC]
    simp only [N, Nat.cast_one, mul_one]
    rw [max_eq_left h₃, max_eq_right hE]

end SmallFieldStepNumbers

end WilsonLoop

end CoreLean
