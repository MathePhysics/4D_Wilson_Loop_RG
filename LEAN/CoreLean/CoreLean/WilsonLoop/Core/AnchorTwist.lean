module

public import CoreLean.WilsonLoop.Core.AnchorCutoff
public import CoreLean.WilsonLoop.Core.BoxFrameField
public import CoreLean.WilsonLoop.Core.BoxFrameUnits
public import CoreLean.WilsonLoop.Core.FlowCloseness
public import CoreLean.WilsonLoop.Core.LinkProductBounds
public import CoreLean.WilsonLoop.Core.OuterOperationForm
public import CoreLean.WilsonLoop.Core.RotatedForm

/-!
# A change of gauge at one anchor

Let `U` be a gauge field with a gauge `v` near the site `y` in which its form has small first differences with a Hölder bound. For a matrix `X` let `λ(z) = φ(z)Ad_{v(z)⁻¹v(y)}X` with a cut-off function `φ` at `y`. Then `λ(y) = X`, `λ` vanishes beyond a quarter of the unit `a_m`, and
the form `𝐀` with `U^{e^{iλ}} = e^{ia₀𝐀}U` has the values, the first differences, and the Hölder quotient of the first differences bounded by `C‖X‖` in the unit `a_m`.

The form is a holomorphic function of `X` which vanishes at `X = 0`. It is a product of moves which are bounded for `‖X‖ ≤ r₀`, so that the bound which is linear in `‖X‖` follows from the Schwarz lemma.

## Main definitions

* `siteTwistForm`: the form `𝐀` with `U^{e^{iλ}} = e^{ia₀𝐀}U`.
* `IsAnchorTwist`: the properties of the interpolation at a site.

## Main statements

* `IsBoxFrame.exists_isAnchorTwist`: the interpolation exists.

## References

* Core, `lem:twist-interpolation`, `lem:membership-twist`, for the first and second differences. The Hölder bound is an own addition.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticeKappa RelativeAverage

variable {N : ℕ}

/-- **The form of a change of gauge** `e^{iλ}`: the form `𝐀` with `U^{e^{iλ}} = e^{ia𝐀}U`. -/
def siteTwistForm {n : ℕ} (a : ℂ) (U : Config N n) (l : Form0 N n) : Form1 N n :=
  fun μ x ↦ a⁻¹ • psi (l x) (-Ad (U μ x) (l (x + unit n μ)))

/-- **The interpolation of a matrix at the site `y`** in the unit `a_m`: a function `λ` which depends linearly on its value `X` at `y`, vanishes beyond a quarter of the unit, and has its first and second differences, and for `‖X‖ ≤ r₀` the form of the change of gauge `e^{iλ}` with the Hölder quotient of
its first differences, bounded by `C‖X‖`. -/
structure IsAnchorTwist (S : Scales) (G : GaugeGroup N) (U : Config N S.size) (m : ℕ) (β C r₀ : ℝ) (y : Site S.size) (l : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Form0 N S.size) : Prop where
  self : ∀ X : Matrix (Fin N) (Fin N) ℂ, l X y = X
  zero : ∀ (X : Matrix (Fin N) (Fin N) ℂ) (z : Site S.size), S.L ^ m < 4 * dinf z y → l X z = 0
  mem_lieC : ∀ X ∈ G.lieC, ∀ z : Site S.size, l X z ∈ G.lieC
  mem_lie : ∀ X ∈ G.lie, ∀ z : Site S.size, l X z ∈ G.lie
  norm_le : ∀ (X : Matrix (Fin N) (Fin N) ℂ) (z : Site S.size), ‖l X z‖ ≤ ‖X‖
  diff_le : ∀ (X : Matrix (Fin N) (Fin N) ℂ) (ν : Fin 4) (z : Site S.size), S.spacing m * ‖Dfw (S.spacing 0 : ℂ) U ν (l X) z‖ ≤ C * ‖X‖
  second_diff_le : ∀ (X : Matrix (Fin N) (Fin N) ℂ) (μ ν : Fin 4) (z : Site S.size), S.spacing m ^ 2 * ‖Dfw (S.spacing 0 : ℂ) U μ (Dfw (S.spacing 0 : ℂ) U ν (l X)) z‖ ≤ C * ‖X‖
  link : ∀ X : Matrix (Fin N) (Fin N) ℂ, ‖X‖ ≤ r₀ → ∀ x : Site S.size, IsLinkBound U (S.spacing m) m β x (siteTwistForm (S.spacing 0 : ℂ) U (l X)) (C * ‖X‖)

/-! ### The product in the trivial background -/

section Product

variable [NeZero N] {S : Scales} {m : ℕ} {β κ t : ℝ} {x y : Site S.size} {φ : Site S.size → ℝ} {A : Form1 N S.size}

/-- **The form of the quotient of the values of a cut-off at the ends of a bond**: `e^{ia₀P} = e^{iφ(x)X}e^{-iφ(x+e_μ)X}`. -/
def cutoffForm (S : Scales) (φ : Site S.size → ℝ) (X : Matrix (Fin N) (Fin N) ℂ) : Form1 N S.size :=
  fun μ x ↦ (((S.spacing 0)⁻¹ * (φ x - φ (x + unit _ μ)) : ℝ) : ℂ) • X

omit [NeZero N] in
/-- The distance in the unit is at most its power with an exponent in `[0, 1]`. -/
private theorem ratio_le_rpow (hβ : β ≤ 1) {z : Site S.size} (hz : d1 x z ≤ S.L ^ m) : (d1 x z : ℝ) / (S.L : ℝ) ^ m ≤ ((d1 x z : ℝ) / (S.L : ℝ) ^ m) ^ β := by
  have hL : (0 : ℝ) < (S.L : ℝ) ^ m := pow_pos (by exact_mod_cast S.L_pos) m
  exact Real.self_le_rpow_of_le_one (by positivity) ((div_le_one hL).2 (by exact_mod_cast hz)) hβ

omit [NeZero N] in
private theorem gradU_one_eq (c : Form1 N S.size) (i : Fin 4 × Fin 4) (z : Site S.size) :
    gradU (S.spacing 0 : ℂ) 1 c i z = (S.spacing 0 : ℂ)⁻¹ • (c i.2 (z + unit _ i.1) - c i.2 z) := by
  have h : (1 : Config N S.size) i.1 z = 1 := rfl
  rw [gradU, Dfw, h, Ad_one]

omit [NeZero N] in
private theorem gradU_cutoffForm (X : Matrix (Fin N) (Fin N) ℂ) (i : Fin 4 × Fin 4) (z : Site S.size) :
    gradU (S.spacing 0 : ℂ) 1 (cutoffForm S φ X) i z = ((-(((S.spacing 0)⁻¹) ^ 2 * ((φ (z + unit _ i.1 + unit _ i.2) - φ (z + unit _ i.1)) - (φ (z + unit _ i.2) - φ z))) : ℝ) : ℂ) • X := by
  rw [gradU_one_eq]
  simp only [cutoffForm]
  rw [← sub_smul, smul_smul]
  congr 1
  push_cast
  ring

/-- **The bounds of the form of a cut-off** in the unit `a_m`. -/
theorem IsPointCutoff.isLinkBound_cutoffForm (H : IsPointCutoff S m κ y φ) (hβ : β ≤ 1) (X : Matrix (Fin N) (Fin N) ℂ) (x : Site S.size) :
    IsLinkBound 1 (S.spacing m) m β x (cutoffForm S φ X) (2 * κ * ‖X‖) := by
  have ha₀ : 0 < S.spacing 0 := S.spacing_pos 0
  have hL : (0 : ℝ) < (S.L : ℝ) ^ m := pow_pos (by exact_mod_cast S.L_pos) m
  have ha : S.spacing m = (S.L : ℝ) ^ m * S.spacing 0 := S.spacing_eq_pow_mul m
  have hκ : 0 ≤ κ := H.toIsUnitCutoff.nonneg
  have hX : 0 ≤ ‖X‖ := norm_nonneg X
  have hr (r : ℝ) : ‖((r : ℝ) : ℂ) • X‖ = |r| * ‖X‖ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨fun z _ ↦ ?_, fun z hz γ _ ↦ ?_⟩
  · refine (unitNorm_le_add (S.spacing_pos m).le (p := κ * ‖X‖) (q := κ * ‖X‖) (by positivity) (by positivity) (fun ν ↦ ?_) fun i ↦ ?_).trans_eq (by ring)
    · have h : (S.L : ℝ) ^ m * |φ (z + unit _ ν) - φ z| ≤ κ := H.diff_le z ν
      have e : S.spacing m * ‖cutoffForm S φ X ν z‖ = (S.L : ℝ) ^ m * |φ (z + unit _ ν) - φ z| * ‖X‖ := by
        rw [cutoffForm, hr, abs_mul, abs_of_pos (inv_pos.2 ha₀), abs_sub_comm, ha]
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_right h hX
    · have h := H.second_diff_le z i.1 i.2
      rw [gradU_cutoffForm, hr, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ((S.spacing 0)⁻¹)), ha]
      refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_right h hX)
      field_simp
  · obtain ⟨D, hD⟩ : ∃ D : Fin 4 × Fin 4 → Site S.size → ℝ, ∀ i w, D i w = (φ (w + unit _ i.1 + unit _ i.2) - φ (w + unit _ i.1)) - (φ (w + unit _ i.2) - φ w) := ⟨_, fun _ _ ↦ rfl⟩
    have hstep (i : Fin 4 × Fin 4) : |D i x - D i z| ≤ κ / ((S.L : ℝ) ^ m) ^ 3 * (d1 x z : ℝ) :=
      LipSteps.lip_of_steps (D i) (fun w ι ↦ (le_div_iff₀' (by positivity)).2 (by rw [hD, hD]; exact H.third_diff_le w i.1 i.2 ι)) x z
    have hd := ratio_le_rpow (S := S) (m := m) (x := x) hβ hz
    have hd₀ : 0 ≤ (d1 x z : ℝ) / (S.L : ℝ) ^ m := by positivity
    have hg : gradIncrement 1 (cutoffForm S φ X) x z γ ≤ ((S.spacing 0)⁻¹) ^ 2 * (κ / ((S.L : ℝ) ^ m) ^ 3 * (d1 x z : ℝ)) * ‖X‖ := by
      rw [gradIncrement_one]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
      rw [gradU_cutoffForm, gradU_cutoffForm, ← sub_smul, ← Complex.ofReal_sub, hr, ← hD, ← hD]
      refine mul_le_mul_of_nonneg_right ?_ hX
      rw [show -(((S.spacing 0)⁻¹) ^ 2 * D i z) - -(((S.spacing 0)⁻¹) ^ 2 * D i x) = ((S.spacing 0)⁻¹) ^ 2 * (D i x - D i z) by ring, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hstep i) (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left hg (mul_self_nonneg (S.spacing m))).trans ?_
    have e : S.spacing m * S.spacing m * (((S.spacing 0)⁻¹) ^ 2 * (κ / ((S.L : ℝ) ^ m) ^ 3 * (d1 x z : ℝ)) * ‖X‖) = κ * ‖X‖ * ((d1 x z : ℝ) / (S.L : ℝ) ^ m) := by
      rw [ha]
      field_simp
    rw [e]
    have h₁ : κ * ‖X‖ * ((d1 x z : ℝ) / (S.L : ℝ) ^ m) ≤ κ * ‖X‖ * ((d1 x z : ℝ) / (S.L : ℝ) ^ m) ^ β := mul_le_mul_of_nonneg_left hd (by positivity)
    have h₂ : 0 ≤ κ * ‖X‖ * ((d1 x z : ℝ) / (S.L : ℝ) ^ m) ^ β := by positivity
    linarith only [h₁, h₂]

/-- **The bounds of a form rotated by `e^{iφX}`** in the unit `a_m`, for a cut-off `φ` and a small matrix `X`. -/
theorem IsPointCutoff.isLinkBound_rotated (G : GaugeGroup N) (H : IsPointCutoff S m κ y φ) (hκ : 1 ≤ κ) (hβ : β ≤ 1) {X : Matrix (Fin N) (Fin N) ℂ} (hX : κ * ‖X‖ ≤ 1 / 128) (hA : IsLinkBound 1 (S.spacing m) m β x A t) :
    IsLinkBound 1 (S.spacing m) m β x (AdF1 (fun z ↦ expU (Complex.I • ((φ z : ℂ) • X))) A) (4 * t) := by
  have ha₀ : 0 < S.spacing 0 := S.spacing_pos 0
  have ham : 0 < S.spacing m := S.spacing_pos m
  have hL : (1 : ℝ) ≤ (S.L : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast S.L_pos)
  have ha : S.spacing m = (S.L : ℝ) ^ m * S.spacing 0 := S.spacing_eq_pow_mul m
  have ha₁ : S.spacing 0 ≤ S.spacing m := by
    rw [ha]
    exact le_mul_of_one_le_left ha₀.le hL
  have hX₀ : 0 ≤ ‖X‖ := norm_nonneg X
  have ht : 0 ≤ t := (unitNorm_nonneg ham.le).trans (hA.1 x (by simp [d1_self]))
  have hU : IsGField G (1 : Config N S.size) := fun _ _ ↦ G.carrier.one_mem
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = κ * ‖X‖ := ⟨_, rfl⟩
  have hΛ₁ : Λ ≤ 1 / 128 := hΛ ▸ hX
  have hΛ₀ : 0 ≤ Λ := hΛ ▸ mul_nonneg (zero_le_one.trans hκ) hX₀
  have hr (r : ℝ) : ‖((r : ℝ) : ℂ) • X‖ = |r| * ‖X‖ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨l, hl⟩ : ∃ l : Form0 N S.size, l = fun z ↦ (φ z : ℂ) • X := ⟨_, rfl⟩
  have e : AdF1 (fun z ↦ expU (Complex.I • ((φ z : ℂ) • X))) A = A + rotatedSub l A := by
    rw [rotatedSub, hl]
    exact (add_sub_cancel A _).symm
  -- the function and its differences
  have h₀ (z : Site S.size) : ‖l z‖ ≤ Λ := by
    have h : |φ z| ≤ 1 := by rw [abs_of_nonneg (H.mem_Icc z).1]; exact (H.mem_Icc z).2
    rw [hl, hΛ]
    exact (hr (φ z)).trans_le (mul_le_mul_of_nonneg_right (h.trans hκ) hX₀)
  have hD (ν : Fin 4) (z : Site S.size) : Dfw (S.spacing 0 : ℂ) 1 ν l z = (((S.spacing 0)⁻¹ * (φ (z + unit _ ν) - φ z) : ℝ) : ℂ) • X := by
    have h : (1 : Config N S.size) ν z = 1 := rfl
    rw [Dfw, h, Ad_one, hl]
    simp only
    rw [← sub_smul, smul_smul]
    congr 1
    push_cast
    ring
  have h₁ (ν : Fin 4) (z : Site S.size) : S.spacing m * ‖Dfw (S.spacing 0 : ℂ) 1 ν l z‖ ≤ Λ := by
    have h : (S.L : ℝ) ^ m * |φ (z + unit _ ν) - φ z| ≤ κ := H.diff_le z ν
    rw [hD, hr, abs_mul, abs_of_pos (inv_pos.2 ha₀), ha, hΛ]
    refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_right h hX₀)
    field_simp
  have h₂ (ν ι : Fin 4) (z : Site S.size) : S.spacing m ^ 2 * ‖Dfw (S.spacing 0 : ℂ) 1 ν (Dfw (S.spacing 0 : ℂ) 1 ι l) z‖ ≤ Λ := by
    have h := H.second_diff_le z ν ι
    have h' : (1 : Config N S.size) ν z = 1 := rfl
    have e₂ : Dfw (S.spacing 0 : ℂ) 1 ν (Dfw (S.spacing 0 : ℂ) 1 ι l) z = (((S.spacing 0)⁻¹ ^ 2 * ((φ (z + unit _ ν + unit _ ι) - φ (z + unit _ ν)) - (φ (z + unit _ ι) - φ z)) : ℝ) : ℂ) • X := by
      rw [Dfw, h', Ad_one, hD, hD, ← sub_smul, smul_smul]
      congr 1
      push_cast
      ring
    rw [e₂, hr, abs_mul, abs_of_nonneg (sq_nonneg ((S.spacing 0)⁻¹)), ha, hΛ]
    refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_right h hX₀)
    field_simp
  rw [e]
  refine ⟨fun z hz ↦ ?_, fun z hz γ hγ ↦ ?_⟩
  · have k₁ : unitNorm 1 (A + rotatedSub l A) (S.spacing m) z ≤ unitNorm 1 A (S.spacing m) z + unitNorm 1 (rotatedSub l A) (S.spacing m) z := unitNorm_add_le ham.le
    have k₂ : unitNorm 1 (rotatedSub l A) (S.spacing m) z ≤ 64 * Λ * unitNorm 1 A (S.spacing m) z := unitNorm_rotated_sub_le ha₁ (hΛ₁.trans (by norm_num)) (h₀ z) fun ν ↦ h₁ ν z
    have k₃ : unitNorm 1 A (S.spacing m) z ≤ t := hA.1 z hz
    have k₄ : 64 * Λ * unitNorm 1 A (S.spacing m) z ≤ 1 * unitNorm 1 A (S.spacing m) z := mul_le_mul_of_nonneg_right (by linarith only [hΛ₁]) (unitNorm_nonneg ham.le)
    linarith only [k₁, k₂, k₃, k₄, ht]
  · obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ((d1 x z : ℝ) / (S.L : ℝ) ^ m) ^ β := ⟨_, rfl⟩
    have hq₁ : (d1 x z : ℝ) / (S.L : ℝ) ^ m ≤ q := hq ▸ ratio_le_rpow (S := S) (m := m) (x := x) hβ hz
    have hq₀ : 0 ≤ q := (by positivity : 0 ≤ (d1 x z : ℝ) / (S.L : ℝ) ^ m).trans hq₁
    have k₁ : gradIncrement 1 (A + rotatedSub l A) x z γ ≤ gradIncrement 1 A x z γ + gradIncrement 1 (rotatedSub l A) x z γ := gradIncrement_add_le
    have k₂ : S.spacing m ^ 2 * gradIncrement 1 (rotatedSub l A) x z γ ≤ 64 * Λ * (S.spacing m ^ 2 * gradIncrement 1 A x z γ) + 160 * Λ * t * (S.spacing 0 * d1 x z / S.spacing m) :=
      sq_mul_gradIncrement_rotated_sub_le hU ha₁ hΛ₁ hγ h₀ h₁ h₂ fun p hp ↦ hA.1 p (hp.trans hz)
    have k₃ : S.spacing m * S.spacing m * gradIncrement 1 A x z γ ≤ t * q := hq ▸ hA.2 z hz γ hγ
    have k₄ : S.spacing 0 * d1 x z / S.spacing m = (d1 x z : ℝ) / (S.L : ℝ) ^ m := by
      rw [ha]
      field_simp
    have k₅ : t * ((d1 x z : ℝ) / (S.L : ℝ) ^ m) ≤ t * q := mul_le_mul_of_nonneg_left hq₁ ht
    have k₆ : 0 ≤ t * q := mul_nonneg ht hq₀
    have k₇ : 64 * Λ * (S.spacing m ^ 2 * gradIncrement 1 A x z γ) ≤ 1 * (t * q) := by
      rw [pow_two]
      exact mul_le_mul (by linarith only [hΛ₁]) k₃ (mul_nonneg (mul_self_nonneg _) gradIncrement_nonneg) zero_le_one
    have k₈ : 160 * Λ * t * (S.spacing 0 * d1 x z / S.spacing m) ≤ 2 * (t * q) := by
      rw [k₄, mul_assoc]
      exact mul_le_mul (by linarith only [hΛ₁]) k₅ (by positivity) (by norm_num)
    have k₉ := mul_le_mul_of_nonneg_left k₁ (mul_self_nonneg (S.spacing m))
    rw [pow_two] at k₂
    rw [← hq]
    linarith only [k₂, k₃, k₇, k₈, k₉, k₆]

/-- **The form of a change of gauge as a product** (Core, `lem:product`): over the field `V = e^{ia₀A}` the form of `e^{iφX}` is that of the product of `Ad_{e^{iφX}}A`, of the quotient of the values of `e^{iφX}`, and of `-A`. -/
theorem siteTwistForm_eq_movedForm (hφ : ∀ z, φ z ∈ Set.Icc (0 : ℝ) 1) {X : Matrix (Fin N) (Fin N) ℂ} (hX : ‖X‖ ≤ 1 / 16) {V : Config N S.size} {μ : Fin 4} {z : Site S.size} (hV : V μ z = expU ((Complex.I * (S.spacing 0 : ℂ)) • A μ z))
    (hA : S.spacing 0 * ‖A μ z‖ < 1 / 4) :
    siteTwistForm (S.spacing 0 : ℂ) V (fun w ↦ (φ w : ℂ) • X) μ z =
      movedForm (S.spacing 0) (AdF1 (fun w ↦ expU (Complex.I • ((φ w : ℂ) • X))) A) (movedForm (S.spacing 0) (cutoffForm S φ X) (-A)) μ z := by
  have ha₀ : 0 < S.spacing 0 := S.spacing_pos 0
  have ha₁ : (S.spacing 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha₀.ne'
  obtain ⟨E₁, hE₁⟩ : ∃ E : (Matrix (Fin N) (Fin N) ℂ)ˣ, E = expU (Complex.I • ((φ z : ℂ) • X)) := ⟨_, rfl⟩
  obtain ⟨E₂, hE₂⟩ : ∃ E : (Matrix (Fin N) (Fin N) ℂ)ˣ, E = expU (Complex.I • ((φ (z + unit _ μ) : ℂ) • X)) := ⟨_, rfl⟩
  have hP : S.spacing 0 * ‖cutoffForm S φ X μ z‖ < 1 / 4 := by
    have h : |φ z - φ (z + unit _ μ)| ≤ 1 := abs_le.2 ⟨by linarith only [(hφ z).1, (hφ (z + unit _ μ)).2], by linarith only [(hφ z).2, (hφ (z + unit _ μ)).1]⟩
    have e : S.spacing 0 * ‖cutoffForm S φ X μ z‖ = |φ z - φ (z + unit _ μ)| * ‖X‖ := by
      simp only [cutoffForm]
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 ha₀)]
      field_simp
    rw [e]
    have h' := mul_le_mul h hX (norm_nonneg X) zero_le_one
    linarith only [h']
  have h₁ : expU (Complex.I • -Ad (V μ z) ((φ (z + unit _ μ) : ℂ) • X)) = V μ z * E₂⁻¹ * (V μ z)⁻¹ := by
    rw [smul_neg, ← expU_inv, ← Ad_smul, expU_Ad, ← hE₂]
    group
  have h₂ : expU (Complex.I • ((S.spacing 0 : ℂ) • Ad E₁ (A μ z))) = E₁ * V μ z * E₁⁻¹ := by
    rw [smul_smul, ← Ad_smul, expU_Ad, hV]
  have h₃ : expU ((Complex.I * (S.spacing 0 : ℂ)) • cutoffForm S φ X μ z) = E₁ * E₂⁻¹ := by
    have e : (Complex.I * (S.spacing 0 : ℂ)) • cutoffForm S φ X μ z = Complex.I • ((φ z : ℂ) • X) + -(Complex.I • ((φ (z + unit _ μ) : ℂ) • X)) := by
      simp only [cutoffForm]
      rw [← sub_eq_add_neg, ← smul_sub, ← sub_smul, mul_smul, smul_smul (S.spacing 0 : ℂ)]
      congr 2
      push_cast
      field_simp
    have hc : Commute (Complex.I • ((φ z : ℂ) • X)) (-(Complex.I • ((φ (z + unit _ μ) : ℂ) • X))) :=
      ((((Commute.refl X).smul_left (φ z : ℂ)).smul_left Complex.I).smul_right (φ (z + unit _ μ) : ℂ)).smul_right Complex.I |>.neg_right
    rw [e, hE₁, hE₂, expU_inv]
    refine Units.ext ?_
    rw [Units.val_mul, expU_val, expU_val, expU_val]
    exact Matrix.exp_add_of_commute _ _ hc
  have h₄ : expU ((Complex.I * (S.spacing 0 : ℂ)) • (-A) μ z) = (V μ z)⁻¹ := by
    rw [hV, expU_inv]
    exact congrArg expU (smul_neg _ _)
  have h₅ : expU (Complex.I • ((S.spacing 0 : ℂ) • movedForm (S.spacing 0) (cutoffForm S φ X) (-A) μ z)) = E₁ * E₂⁻¹ * (V μ z)⁻¹ := by
    rw [smul_smul, expU_movedForm hP (by rw [show (-A) μ z = -A μ z from rfl, norm_neg]; exact hA), h₃, h₄]
  have key : expU (Complex.I • ((φ z : ℂ) • X)) * expU (Complex.I • -Ad (V μ z) ((φ (z + unit _ μ) : ℂ) • X)) =
      expU (Complex.I • ((S.spacing 0 : ℂ) • Ad E₁ (A μ z))) * expU (Complex.I • ((S.spacing 0 : ℂ) • movedForm (S.spacing 0) (cutoffForm S φ X) (-A) μ z)) := by
    rw [h₁, h₂, h₅, ← hE₁]
    group
  have key' := congrArg Units.val key
  rw [Units.val_mul, Units.val_mul, expU_val, expU_val, expU_val, expU_val] at key'
  rw [siteTwistForm, movedForm_apply, psi_eq_Log, psi_eq_Log, key', hE₁]
  rfl

/-! ### Congruence, change of the background, and the linear bound -/

/-- The bounds read the background field and the form on the bonds of a set which contains the sites within `L^j + 2` of `x`. -/
theorem IsLinkBound.congr_on {U U' : Config N S.size} {A' : Form1 N S.size} {a k : ℝ} {j : ℕ} {Λ : Finset (Site S.size)} (h : IsLinkBound U a j β x A k) (hU : EqOnBondsIn Λ U U') (hA : ∀ b ∈ bondsIn Λ, A' b.1 b.2 = A b.1 b.2)
    (hΛ : ∀ w : Site S.size, dinf x w ≤ S.L ^ j + 2 → w ∈ Λ) : IsLinkBound U' a j β x A' k := by
  have hi (p : Site S.size) (hp : d1 x p ≤ S.L ^ j) : IsInnerSite Λ p := isInnerSite_of_forall_dinf_le (r := S.L ^ j) hΛ ((dinf_le_d1 x p).trans hp)
  have hs (p : Site S.size) (hp : d1 x p ≤ S.L ^ j) : p ∈ Λ ∧ ∀ μ : Fin 4, p + unit S.size μ ∈ Λ :=
    ⟨(mem_bondsIn.1 (hi p hp 0).1).1, fun μ ↦ (mem_bondsIn.1 (hi p hp μ).1).2⟩
  refine ⟨fun z hz ↦ ?_, fun z hz γ hγ ↦ ?_⟩
  · rw [unitNorm_congr_of_isInnerSite hA (hi z hz), ← unitNorm_congr (c := A) (a := a) hU (hs z hz).1 (hs z hz).2]
    exact h.1 z hz
  · have hx : d1 x x ≤ S.L ^ j := by simp [d1_self]
    have hhol : U.hol γ = U'.hol γ := Config.hol_congr hU fun b hb ↦ by
      obtain ⟨h₁, h₂⟩ := between_of_shortest hγ b hb
      exact ⟨(hs _ (by omega)).1, (hs _ (by omega)).1⟩
    have e : gradIncrement U' A x z γ = gradIncrement U A x z γ := by
      simp only [gradIncrement, hhol, gradU_congr_of_eqOnBondsIn (c := A) hU (S.spacing 0 : ℂ) (hs x hx).1 (hs x hx).2, gradU_congr_of_eqOnBondsIn (c := A) hU (S.spacing 0 : ℂ) (hs z hz).1 (hs z hz).2]
    rw [gradIncrement_congr_of_isInnerSite hA (hi x hx) (hi z hz), e]
    exact h.2 z hz γ hγ

omit [NeZero N] in
/-- The bounds are covariant. -/
theorem IsLinkBound.of_gauge {U : Config N S.size} {u : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {c : Form1 N S.size} {a k : ℝ} {j : ℕ} (hu : ∀ z, (u z : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (h : IsLinkBound (U.gauge u) a j β x (AdF1 u c) k) : IsLinkBound U a j β x c k :=
  ⟨fun z hz ↦ (unitNorm_gauge (U := U) (c := c) a (hu z)).symm.trans_le (h.1 z hz), fun z hz γ hγ ↦ by
    rw [← gradIncrement_gauge (U := U) (c := c) (hu x) hγ]
    exact h.2 z hz γ hγ⟩

/-- **The bounds with the background `e^{ia₀A}`** from those with the trivial background. -/
theorem IsLinkBound.expMul_one (G : GaugeGroup N) {c : Form1 N S.size} {k : ℝ} (hc : IsLinkBound 1 (S.spacing m) m β x c k) (hA : IsLinkBound 1 (S.spacing m) m β x A t) (ht : t ≤ 1 / 32) (hβ : β ≤ 1) :
    IsLinkBound (expMul (S.spacing 0 : ℂ) A 1) (S.spacing m) m β x c (4 * k) := by
  have ha₀ : 0 < S.spacing 0 := S.spacing_pos 0
  have ham : 0 < S.spacing m := S.spacing_pos m
  have hL : (1 : ℝ) ≤ (S.L : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast S.L_pos)
  have ha : S.spacing m = (S.L : ℝ) ^ m * S.spacing 0 := S.spacing_eq_pow_mul m
  have ha₁ : S.spacing 0 ≤ S.spacing m := by
    rw [ha]
    exact le_mul_of_one_le_left ha₀.le hL
  have hU : IsGField G (1 : Config N S.size) := fun _ _ ↦ G.carrier.one_mem
  have hx : d1 x x ≤ S.L ^ m := by simp [d1_self]
  have hk : 0 ≤ k := (unitNorm_nonneg ham.le).trans (hc.1 x hx)
  have ht₀ : 0 ≤ t := (unitNorm_nonneg ham.le).trans (hA.1 x hx)
  refine ⟨fun z hz ↦ ?_, fun z hz γ hγ ↦ ?_⟩
  · have k₁ : unitNorm (expMul (S.spacing 0 : ℂ) A 1) c (S.spacing m) z ≤ (1 + 8 * t) * unitNorm 1 c (S.spacing m) z :=
      unitNorm_expMul_le hU ha₁ ht fun μ ↦ (mul_norm_le_unitNorm (U := 1) (c := A) (x := z) ham.le μ).trans (hA.1 z hz)
    have k₂ : (1 + 8 * t) * unitNorm 1 c (S.spacing m) z ≤ 2 * k := mul_le_mul (by linarith only [ht]) (hc.1 z hz) (unitNorm_nonneg ham.le) (by norm_num)
    linarith only [k₁, k₂, hk]
  · obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ((d1 x z : ℝ) / (S.L : ℝ) ^ m) ^ β := ⟨_, rfl⟩
    have hq₁ : (d1 x z : ℝ) / (S.L : ℝ) ^ m ≤ q := hq ▸ ratio_le_rpow (S := S) (m := m) (x := x) hβ hz
    have hd₀ : 0 ≤ (d1 x z : ℝ) / (S.L : ℝ) ^ m := by positivity
    have hd : S.spacing 0 * d1 x z ≤ S.spacing m := by
      rw [ha, mul_comm]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hz) ha₀.le
    have k₁ := sq_mul_abs_gradIncrement_expMul_sub_le (c := c) (m := k) hU ha₁ ht hγ hd (fun p hp ↦ hA.1 p (hp.trans hz)) fun p hp ↦ hc.1 p (hp.trans hz)
    have k₂ : S.spacing 0 * d1 x z / S.spacing m = (d1 x z : ℝ) / (S.L : ℝ) ^ m := by
      rw [ha]
      field_simp
    have k₃ : S.spacing m * S.spacing m * gradIncrement 1 c x z γ ≤ k * q := hq ▸ hc.2 z hz γ hγ
    have k₄ : 47 * t * k * ((d1 x z : ℝ) / (S.L : ℝ) ^ m) ≤ 2 * (k * q) := by
      rw [mul_assoc]
      exact mul_le_mul (by linarith only [ht]) (mul_le_mul_of_nonneg_left hq₁ hk) (by positivity) (by norm_num)
    have k₅ := mul_le_mul_of_nonneg_left (le_abs_self (gradIncrement (expMul (S.spacing 0 : ℂ) A 1) c x z γ - gradIncrement 1 c x z γ)) (sq_nonneg (S.spacing m))
    have k₆ : 0 ≤ k * q := mul_nonneg hk (hd₀.trans hq₁)
    rw [k₂] at k₁
    rw [pow_two] at k₁ k₅
    rw [← hq]
    linarith only [k₁, k₃, k₄, k₅, k₆]

omit [NeZero N] in
/-- **The linear bound from Schwarz's lemma**: a holomorphic family of forms which vanishes at `0` and has the bound `M` on the disc of radius `R > 1` has the bound `2M/R` at `1`. -/
theorem IsLinkBound.of_differentiableOn {U : Config N S.size} {F : ℂ → Form1 N S.size} {R M : ℝ} (hR : 1 < R) (hF : ∀ (μ : Fin 4) (z : Site S.size), DifferentiableOn ℂ (fun s ↦ F s μ z) (Metric.ball 0 R)) (h₀ : F 0 = 0)
    (h : ∀ s ∈ Metric.ball (0 : ℂ) R, IsLinkBound U (S.spacing m) m β x (F s) M) : IsLinkBound U (S.spacing m) m β x (F 1) (2 * (M / R)) := by
  have ham : 0 < S.spacing m := S.spacing_pos m
  have hR₀ : 0 < R := zero_lt_one.trans hR
  have h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) R := by rw [mem_ball_zero_iff, norm_one]; exact hR
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := Metric.mem_ball_self hR₀
  have hM : 0 ≤ M := (unitNorm_nonneg ham.le).trans ((h 0 h0).1 x (by simp [d1_self]))
  have key {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (g : ℂ → E) (hg : DifferentiableOn ℂ g (Metric.ball 0 R)) (hg₀ : g 0 = 0) {c B : ℝ} (hc : 0 < c) (hb : ∀ s ∈ Metric.ball (0 : ℂ) R, c * ‖g s‖ ≤ B) : c * ‖g 1‖ ≤ B / R := by
    have hm : Set.MapsTo g (Metric.ball 0 R) (Metric.closedBall (g 0) (B / c)) := fun s hs ↦ by
      rw [hg₀, mem_closedBall_zero_iff]
      exact (le_div_iff₀' hc).2 (hb s hs)
    have k := Complex.dist_le_div_mul_dist_of_mapsTo_ball hg hm h1
    rw [hg₀, dist_zero_right, dist_zero_right, norm_one, mul_one] at k
    refine (mul_le_mul_of_nonneg_left k hc.le).trans_eq ?_
    field_simp
  have hAd (W : (Matrix (Fin N) (Fin N) ℂ)ˣ) {f : ℂ → Matrix (Fin N) (Fin N) ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) : DifferentiableOn ℂ (fun s ↦ Ad W (f s)) (Metric.ball 0 R) :=
    (hf.const_mul (W : Matrix (Fin N) (Fin N) ℂ)).mul_const ((W⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)
  have hgrad (i : Fin 4 × Fin 4) (z : Site S.size) : DifferentiableOn ℂ (fun s ↦ gradU (S.spacing 0 : ℂ) U (F s) i z) (Metric.ball 0 R) :=
    ((hAd (U i.1 z) (hF i.2 (z + unit _ i.1))).sub (hF i.2 z)).const_smul ((S.spacing 0 : ℂ)⁻¹)
  have hz₀ (i : Fin 4 × Fin 4) (z : Site S.size) : gradU (S.spacing 0 : ℂ) U (F 0) i z = 0 := by
    rw [h₀]
    simp [gradU, Dfw, Ad]
  refine ⟨fun z hz ↦ ?_, fun z hz γ hγ ↦ ?_⟩
  · have k₁ : S.spacing m * ‖fun μ ↦ F 1 μ z‖ ≤ M / R := key (fun s μ ↦ F s μ z) (differentiableOn_pi.2 fun μ ↦ hF μ z) (by rw [h₀]; rfl) ham fun s hs ↦
      (le_add_of_nonneg_right (by positivity)).trans ((h s hs).1 z hz)
    have k₂ : S.spacing m ^ 2 * ‖fun i ↦ gradU (S.spacing 0 : ℂ) U (F 1) i z‖ ≤ M / R := key (fun s i ↦ gradU (S.spacing 0 : ℂ) U (F s) i z) (differentiableOn_pi.2 fun i ↦ hgrad i z) (funext fun i ↦ hz₀ i z) (pow_pos ham 2) fun s hs ↦
      (le_add_of_nonneg_left (by positivity)).trans ((h s hs).1 z hz)
    rw [unitNorm]
    linarith only [k₁, k₂]
  · have k₁ : S.spacing m * S.spacing m * gradIncrement U (F 1) x z γ ≤ M * ((d1 x z : ℝ) / (S.L : ℝ) ^ m) ^ β / R :=
      key (fun s i ↦ Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U (F s) i z) - gradU (S.spacing 0 : ℂ) U (F s) i x) (differentiableOn_pi.2 fun i ↦ (hAd (U.hol γ) (hgrad i z)).sub (hgrad i x))
        (funext fun i ↦ by simp only [hz₀]; simp [Ad]) (mul_pos ham ham) fun s hs ↦ (h s hs).2 z hz γ hγ
    have k₂ : 0 ≤ M * ((d1 x z : ℝ) / (S.L : ℝ) ^ m) ^ β / R := by positivity
    have e : 2 * (M / R) * ((d1 x z : ℝ) / (S.L : ℝ) ^ m) ^ β = 2 * (M * ((d1 x z : ℝ) / (S.L : ℝ) ^ m) ^ β / R) := by ring
    rw [e]
    linarith only [k₁, k₂]

/-! ### The form and the differences in the gauge of the box -/

/-- **The bounds of the form of `e^{iφX}` in the gauge of the box**, near the centre of the cut-off. -/
theorem IsPointCutoff.isLinkBound_siteTwistForm {G : GaugeGroup N} (H : IsPointCutoff S m (2 ^ 17) y φ) (hL : 16 ≤ S.L ^ m) (hβ : β ≤ 1) {V : Config N S.size} (hV : ∀ b ∈ bondsIn (siteBox y (4 * S.L ^ m)), V b.1 b.2 = expU ((Complex.I * (S.spacing 0 : ℂ)) • A b.1 b.2))
    {U : Config N S.size} {v : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hA : IsBoxFrame S G m β t (siteBox y (4 * S.L ^ m)) U v A) (ht : t ≤ (2 ^ 26)⁻¹) {X : Matrix (Fin N) (Fin N) ℂ} (hX : ‖X‖ ≤ (2 ^ 44)⁻¹) (hx : dinf x y ≤ 2 * S.L ^ m) :
    IsLinkBound V (S.spacing m) m β x (siteTwistForm (S.spacing 0 : ℂ) V fun w ↦ (φ w : ℂ) • X) (2 ^ 20)⁻¹ := by
  have ha₀ : 0 < S.spacing 0 := S.spacing_pos 0
  have hL₁ : (1 : ℝ) ≤ (S.L : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast S.L_pos)
  have ha : S.spacing m = (S.L : ℝ) ^ m * S.spacing 0 := S.spacing_eq_pow_mul m
  have ha₁ : S.spacing 0 ≤ S.spacing m := by
    rw [ha]
    exact le_mul_of_one_le_left ha₀.le hL₁
  have hU : IsGField G (1 : Config N S.size) := fun _ _ ↦ G.carrier.one_mem
  have hX₀ : 0 ≤ ‖X‖ := norm_nonneg X
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Finset (Site S.size), Λ = siteBox y (4 * S.L ^ m) := ⟨_, rfl⟩
  rw [← hΛ] at hV hA
  have hmem (w : Site S.size) (hw : dinf x w ≤ S.L ^ m + 2) : w ∈ Λ := by
    have h₁ := dinf_triangle w x y
    have h₂ := dinf_comm w x
    exact hΛ ▸ mem_siteBox.2 (by omega)
  have hi (p : Site S.size) (hp : d1 x p ≤ S.L ^ m) : IsInnerSite Λ p := isInnerSite_of_forall_dinf_le (r := S.L ^ m) hmem ((dinf_le_d1 x p).trans hp)
  have hx₀ : d1 x x ≤ S.L ^ m := by simp [d1_self]
  have h₁ : IsLinkBound 1 (S.spacing m) m β x A t :=
    ⟨fun z hz ↦ hA.unitNorm_le z (hi z hz), fun z hz γ hγ ↦ by
      rw [← pow_two]
      exact hA.gradIncrement_le x z γ (hi x hx₀) (hi z hz) hγ hz⟩
  have ht₀ : 0 ≤ t := (unitNorm_nonneg (S.spacing_pos m).le).trans (h₁.1 x hx₀)
  have h₂ : IsLinkBound 1 (S.spacing m) m β x (-A) t :=
    ⟨fun z hz ↦ unitNorm_neg.trans_le (h₁.1 z hz), fun z hz γ hγ ↦ by
      rw [gradIncrement_neg]
      exact h₁.2 z hz γ hγ⟩
  have h₃ : IsLinkBound 1 (S.spacing m) m β x (cutoffForm S φ X) (2 * 2 ^ 17 * ‖X‖) := H.isLinkBound_cutoffForm hβ X x
  have h₄ : IsLinkBound 1 (S.spacing m) m β x (AdF1 (fun z ↦ expU (Complex.I • ((φ z : ℂ) • X))) A) (4 * t) :=
    H.isLinkBound_rotated G (by norm_num) hβ (by norm_num at hX ⊢; linarith only [hX]) h₁
  have h₅ : IsLinkBound 1 (S.spacing m) m β x (movedForm (S.spacing 0) (cutoffForm S φ X) (-A)) (2 * (2 * 2 ^ 17 * ‖X‖ + t)) :=
    h₃.movedForm h₂ hU le_rfl hβ (by norm_num at hX ht ⊢; linarith only [hX, ht])
  have h₆ : IsLinkBound 1 (S.spacing m) m β x (movedForm (S.spacing 0) (AdF1 (fun z ↦ expU (Complex.I • ((φ z : ℂ) • X))) A) (movedForm (S.spacing 0) (cutoffForm S φ X) (-A))) (2 * (4 * t + 2 * (2 * 2 ^ 17 * ‖X‖ + t))) :=
    h₄.movedForm h₅ hU le_rfl hβ (by norm_num at hX ht ⊢; linarith only [hX, ht])
  have h₇ := h₆.expMul_one G h₁ (ht.trans (by norm_num)) hβ
  refine (h₇.congr_on (Λ := Λ) (fun b hb ↦ ?_) (fun b hb ↦ ?_) hmem).mono (by norm_num at hX ht ⊢; linarith only [hX, ht])
  · rw [hV b hb]
    exact mul_one _
  · refine siteTwistForm_eq_movedForm H.mem_Icc (hX.trans (by norm_num)) (hV b hb) ?_
    exact ((mul_le_mul_of_nonneg_right ha₁ (norm_nonneg _)).trans (hA.norm_le b hb)).trans_lt (ht.trans_lt (by norm_num))

/-- **The first and the second differences of `φX` in the gauge of the box**. -/
theorem IsPointCutoff.norm_Dfw_le {G : GaugeGroup N} (H : IsPointCutoff S m (2 ^ 17) y φ) (hL : 16 ≤ S.L ^ m) {V : Config N S.size} (hVG : IsGField G V) (hV : ∀ b ∈ bondsIn (siteBox y (4 * S.L ^ m)), V b.1 b.2 = expU ((Complex.I * (S.spacing 0 : ℂ)) • A b.1 b.2))
    {U : Config N S.size} {v : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hA : IsBoxFrame S G m β t (siteBox y (4 * S.L ^ m)) U v A) (ht : t ≤ (2 ^ 26)⁻¹) (X : Matrix (Fin N) (Fin N) ℂ) (z : Site S.size) :
    (∀ ν : Fin 4, S.spacing m * ‖Dfw (S.spacing 0 : ℂ) V ν (fun w ↦ (φ w : ℂ) • X) z‖ ≤ 2 ^ 25 * ‖X‖) ∧
      ∀ μ ν : Fin 4, S.spacing m ^ 2 * ‖Dfw (S.spacing 0 : ℂ) V μ (Dfw (S.spacing 0 : ℂ) V ν fun w ↦ (φ w : ℂ) • X) z‖ ≤ 2 ^ 25 * ‖X‖ := by
  have ha₀ : 0 < S.spacing 0 := S.spacing_pos 0
  have ham : 0 < S.spacing m := S.spacing_pos m
  have hL₁ : (1 : ℝ) ≤ (S.L : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast S.L_pos)
  have ha : S.spacing m = (S.L : ℝ) ^ m * S.spacing 0 := S.spacing_eq_pow_mul m
  have ha₁ : S.spacing 0 ≤ S.spacing m := by
    rw [ha]
    exact le_mul_of_one_le_left ha₀.le hL₁
  have ha₂ : (S.spacing 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha₀.ne'
  have hX₀ : 0 ≤ ‖X‖ := norm_nonneg X
  have hstep (w : Site S.size) (μ : Fin 4) : dinf (w + unit _ μ) y ≤ dinf w y + 1 ∧ dinf w y ≤ dinf (w + unit _ μ) y + 1 := by
    have h₁ := dinf_triangle (w + unit _ μ) w y
    have h₂ := dinf_triangle w (w + unit _ μ) y
    have h₃ := dinf_add_unit w μ
    have h₄ := dinf_comm w (w + unit _ μ)
    exact ⟨by omega, by omega⟩
  rcases le_or_gt (dinf z y) (2 * S.L ^ m) with hz | hz
  swap
  · -- away from the centre the function vanishes
    have hφ (w : Site S.size) (hw : dinf z y ≤ dinf w y + 2) : ((φ w : ℝ) : ℂ) • X = 0 := by
      rw [H.eq_zero w (by omega), Complex.ofReal_zero, zero_smul]
    have h₀ : ((φ z : ℝ) : ℂ) • X = 0 := hφ z (by omega)
    have h₁ (μ : Fin 4) : ((φ (z + unit _ μ) : ℝ) : ℂ) • X = 0 := hφ _ (by have := hstep z μ; omega)
    have h₂ (μ ν : Fin 4) : ((φ (z + unit _ μ + unit _ ν) : ℝ) : ℂ) • X = 0 := hφ _ (by have := hstep z μ; have := hstep (z + unit _ μ) ν; omega)
    have hAd (W : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Ad W (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by simp [Ad]
    refine ⟨fun ν ↦ ?_, fun μ ν ↦ ?_⟩
    · rw [Dfw, h₀, h₁, hAd, sub_zero, smul_zero, norm_zero, mul_zero]
      positivity
    · rw [Dfw, Dfw, Dfw, h₀, h₁, h₁, h₂, hAd, hAd, sub_zero, smul_zero, hAd, sub_zero, smul_zero, norm_zero, mul_zero]
      positivity
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Finset (Site S.size), Λ = siteBox y (4 * S.L ^ m) := ⟨_, rfl⟩
  rw [← hΛ] at hV hA
  have hmem (w : Site S.size) (hw : dinf w y ≤ 2 * S.L ^ m + 4) : w ∈ Λ := hΛ ▸ mem_siteBox.2 (by omega)
  have hb (w : Site S.size) (hw : dinf w y ≤ 2 * S.L ^ m + 3) (ν : Fin 4) : (ν, w) ∈ bondsIn Λ := mem_bondsIn.2 ⟨hmem w (by omega), hmem (w + unit _ ν) (by have := hstep w ν; omega)⟩
  have hi : IsInnerSite Λ z := fun ν ↦ ⟨hb z (by omega) ν, fun μ ↦ hb _ (by have := hstep z μ; omega) ν⟩
  have ht₀ : 0 ≤ t := (unitNorm_nonneg ham.le).trans (hA.unitNorm_le z hi)
  have hn (Y : Matrix (Fin N) (Fin N) ℂ) : ‖(S.spacing 0 : ℂ) • Y‖ = S.spacing 0 * ‖Y‖ := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha₀.le]
  have hn' (Y : Matrix (Fin N) (Fin N) ℂ) : ‖(S.spacing 0 : ℂ)⁻¹ • Y‖ = (S.spacing 0)⁻¹ * ‖Y‖ := by rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha₀.le]
  have hr (r : ℝ) (Y : Matrix (Fin N) (Fin N) ℂ) : ‖((r : ℝ) : ℂ) • Y‖ = |r| * ‖Y‖ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hsmall (w : Site S.size) (hw : dinf w y ≤ 2 * S.L ^ m + 3) (ν : Fin 4) : S.spacing 0 * ‖A ν w‖ ≤ 1 / 16 :=
    ((mul_le_mul_of_nonneg_right ha₁ (norm_nonneg _)).trans (hA.norm_le (ν, w) (hb w hw ν))).trans (ht.trans (by norm_num))
  have hφ₁ (w : Site S.size) : |φ w| ≤ 1 := by rw [abs_of_nonneg (H.mem_Icc w).1]; exact (H.mem_Icc w).2
  -- the commutator of a transport
  have hAd (w : Site S.size) (hw : dinf w y ≤ 2 * S.L ^ m + 3) (ν : Fin 4) (Y : Matrix (Fin N) (Fin N) ℂ) : S.spacing m * ((S.spacing 0)⁻¹ * ‖Ad (V ν w) Y - Y‖) ≤ ‖Y‖ := by
    have h₁ : ‖Ad (V ν w) Y - Y‖ ≤ 8 * (S.spacing 0 * ‖A ν w‖) * ‖Y‖ := by
      rw [hV (ν, w) (hb w hw ν), mul_smul, ← hn]
      exact norm_Ad_exp_sub_le_of_le_one (by rw [hn]; exact (hsmall w hw ν).trans (by norm_num)) Y
    have h₂ : S.spacing m * ‖A ν w‖ ≤ t := hA.norm_le (ν, w) (hb w hw ν)
    have h₃ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg ham.le (inv_nonneg.2 ha₀.le))
    have e : S.spacing m * (S.spacing 0)⁻¹ * (8 * (S.spacing 0 * ‖A ν w‖) * ‖Y‖) = 8 * (S.spacing m * ‖A ν w‖) * ‖Y‖ := by field_simp
    rw [e, mul_assoc] at h₃
    refine h₃.trans (mul_le_of_le_one_left (norm_nonneg Y) ?_)
    norm_num at ht
    linarith only [h₂, ht]
  obtain ⟨B, hB⟩ : ∃ B : Fin 4 → Site S.size → Matrix (Fin N) (Fin N) ℂ, ∀ ν w, B ν w = (S.spacing 0 : ℂ)⁻¹ • (Ad (V ν w) X - X) := ⟨_, fun _ _ ↦ rfl⟩
  have hB₁ (w : Site S.size) (hw : dinf w y ≤ 2 * S.L ^ m + 3) (ν : Fin 4) : S.spacing m * ‖B ν w‖ ≤ ‖X‖ := by
    rw [hB, hn']
    exact hAd w hw ν X
  have hB₂ (μ ν : Fin 4) : S.spacing m ^ 2 * ((S.spacing 0)⁻¹ * ‖B ν (z + unit _ μ) - B ν z‖) ≤ ‖X‖ := by
    have hw : dinf (z + unit _ μ) y ≤ 2 * S.L ^ m + 3 := by have := hstep z μ; omega
    have hw' : dinf z y ≤ 2 * S.L ^ m + 3 := by omega
    have h₁ : ‖Ad (V ν (z + unit _ μ)) X - Ad (V ν z) X‖ ≤ 32 * ‖X‖ * (S.spacing 0 * ‖A ν (z + unit _ μ) - A ν z‖) := by
      rw [hV (ν, z + unit _ μ) (hb _ hw ν), hV (ν, z) (hb z hw' ν), mul_smul, mul_smul, ← hn, smul_sub]
      exact CoreLean.WilsonLoop.norm_Ad_expU_sub_Ad_expU_le X (by rw [hn]; exact hsmall z hw' ν) (by rw [hn]; exact hsmall _ hw ν)
    have h₂ : S.spacing m ^ 2 * ((S.spacing 0)⁻¹ * ‖A ν (z + unit _ μ) - A ν z‖) ≤ t := by
      have h := (sq_mul_norm_gradU_le_unitNorm (U := 1) (c := A) (x := z) ham.le (μ, ν)).trans (hA.unitNorm_le z hi)
      rwa [gradU_one_eq, hn'] at h
    have e : B ν (z + unit _ μ) - B ν z = (S.spacing 0 : ℂ)⁻¹ • (Ad (V ν (z + unit _ μ)) X - Ad (V ν z) X) := by
      rw [hB, hB, ← smul_sub]
      congr 1
      abel
    rw [e, hn']
    have h₃ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg (sq_nonneg (S.spacing m)) (mul_nonneg (inv_nonneg.2 ha₀.le) (inv_nonneg.2 ha₀.le)))
    have e₁ : S.spacing m ^ 2 * ((S.spacing 0)⁻¹ * (S.spacing 0)⁻¹) * (32 * ‖X‖ * (S.spacing 0 * ‖A ν (z + unit _ μ) - A ν z‖)) = 32 * (S.spacing m ^ 2 * ((S.spacing 0)⁻¹ * ‖A ν (z + unit _ μ) - A ν z‖)) * ‖X‖ := by field_simp
    have e₂ : S.spacing m ^ 2 * ((S.spacing 0)⁻¹ * ((S.spacing 0)⁻¹ * ‖Ad (V ν (z + unit _ μ)) X - Ad (V ν z) X‖)) = S.spacing m ^ 2 * ((S.spacing 0)⁻¹ * (S.spacing 0)⁻¹) * ‖Ad (V ν (z + unit _ μ)) X - Ad (V ν z) X‖ := by ring
    rw [e₁] at h₃
    rw [e₂]
    refine h₃.trans (mul_le_of_le_one_left hX₀ ?_)
    norm_num at ht
    linarith only [h₂, ht]
  have hD (ν : Fin 4) (w : Site S.size) : Dfw (S.spacing 0 : ℂ) V ν (fun w ↦ (φ w : ℂ) • X) w = (((S.spacing 0)⁻¹ * (φ (w + unit _ ν) - φ w) : ℝ) : ℂ) • X + (φ (w + unit _ ν) : ℂ) • B ν w := by
    rw [Dfw, Ad_smul, hB]
    push_cast
    module
  have hdiff (w : Site S.size) (ν : Fin 4) : S.spacing m * |(S.spacing 0)⁻¹ * (φ (w + unit _ ν) - φ w)| ≤ 2 ^ 17 := by
    rw [abs_mul, abs_of_pos (inv_pos.2 ha₀), ha]
    refine Eq.trans_le ?_ (H.diff_le w ν)
    field_simp
  refine ⟨fun ν ↦ ?_, fun μ ν ↦ ?_⟩
  · rw [hD]
    have k₁ := norm_add_le ((((S.spacing 0)⁻¹ * (φ (z + unit _ ν) - φ z) : ℝ) : ℂ) • X) ((φ (z + unit _ ν) : ℂ) • B ν z)
    rw [hr, hr] at k₁
    have k₂ := mul_le_mul_of_nonneg_left k₁ ham.le
    have k₃ : S.spacing m * (|(S.spacing 0)⁻¹ * (φ (z + unit _ ν) - φ z)| * ‖X‖) ≤ 2 ^ 17 * ‖X‖ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hdiff z ν) hX₀
    have k₄ : S.spacing m * (|φ (z + unit _ ν)| * ‖B ν z‖) ≤ ‖X‖ := by
      rw [mul_left_comm]
      exact (mul_le_of_le_one_left (by positivity) (hφ₁ _)).trans (hB₁ z (by omega) ν)
    linarith only [k₂, k₃, k₄, hX₀]
  · have hw : dinf (z + unit _ μ) y ≤ 2 * S.L ^ m + 3 := by have := hstep z μ; omega
    obtain ⟨Q, hQ⟩ : ∃ Q : Matrix (Fin N) (Fin N) ℂ, Q = Ad (V μ z) (B ν (z + unit _ μ)) := ⟨_, rfl⟩
    have hP : Ad (V μ z) X = X + (S.spacing 0 : ℂ) • B μ z := by
      rw [hB, smul_smul, mul_inv_cancel₀ ha₂, one_smul, add_sub_cancel]
    have e : Dfw (S.spacing 0 : ℂ) V μ (Dfw (S.spacing 0 : ℂ) V ν fun w ↦ (φ w : ℂ) • X) z =
        (((S.spacing 0)⁻¹ ^ 2 * ((φ (z + unit _ μ + unit _ ν) - φ (z + unit _ μ)) - (φ (z + unit _ ν) - φ z)) : ℝ) : ℂ) • X +
          (((S.spacing 0)⁻¹ * (φ (z + unit _ μ + unit _ ν) - φ (z + unit _ μ)) : ℝ) : ℂ) • B μ z +
          (((S.spacing 0)⁻¹ * (φ (z + unit _ ν + unit _ μ) - φ (z + unit _ ν)) : ℝ) : ℂ) • Q +
          (φ (z + unit _ ν) : ℂ) • ((S.spacing 0 : ℂ)⁻¹ • (Q - B ν (z + unit _ μ))) +
          (φ (z + unit _ ν) : ℂ) • ((S.spacing 0 : ℂ)⁻¹ • (B ν (z + unit _ μ) - B ν z)) := by
      rw [Dfw, hD, hD, Ad_add, Ad_smul, Ad_smul, hP, ← hQ, add_right_comm z (unit _ ν) (unit _ μ)]
      push_cast
      match_scalars <;> field_simp <;> ring
    have hQn : ‖Q‖ = ‖B ν (z + unit _ μ)‖ := hQ ▸ SupportCont.opNorm_Ad_unitary (G.unitary _ (hVG μ z)) _
    have k₁ : S.spacing m ^ 2 * (|(S.spacing 0)⁻¹ ^ 2 * ((φ (z + unit _ μ + unit _ ν) - φ (z + unit _ μ)) - (φ (z + unit _ ν) - φ z))| * ‖X‖) ≤ 2 ^ 17 * ‖X‖ := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hX₀
      rw [abs_mul, abs_of_nonneg (sq_nonneg ((S.spacing 0)⁻¹)), ha]
      refine Eq.trans_le ?_ (H.second_diff_le z μ ν)
      field_simp
    have k₂ : S.spacing m ^ 2 * (|(S.spacing 0)⁻¹ * (φ (z + unit _ μ + unit _ ν) - φ (z + unit _ μ))| * ‖B μ z‖) ≤ 2 ^ 17 * ‖X‖ := by
      have h := mul_le_mul (hdiff (z + unit _ μ) ν) (hB₁ z (by omega) μ) (by positivity) (by norm_num)
      refine Eq.trans_le ?_ h
      ring
    have k₃ : S.spacing m ^ 2 * (|(S.spacing 0)⁻¹ * (φ (z + unit _ ν + unit _ μ) - φ (z + unit _ ν))| * ‖Q‖) ≤ 2 ^ 17 * ‖X‖ := by
      have h := mul_le_mul (hdiff (z + unit _ ν) μ) (hB₁ (z + unit _ μ) hw ν) (by positivity) (by norm_num)
      rw [hQn]
      refine Eq.trans_le ?_ h
      ring
    have k₄ : S.spacing m ^ 2 * (|φ (z + unit _ ν)| * ((S.spacing 0)⁻¹ * ‖Q - B ν (z + unit _ μ)‖)) ≤ ‖X‖ := by
      have h₁ := mul_le_mul_of_nonneg_left (hAd z (by omega) μ (B ν (z + unit _ μ))) ham.le
      rw [← hQ] at h₁
      have h₂ := h₁.trans (hB₁ (z + unit _ μ) hw ν)
      rw [mul_left_comm]
      refine (mul_le_of_le_one_left (by positivity) (hφ₁ _)).trans (Eq.trans_le ?_ h₂)
      ring
    have k₅ : S.spacing m ^ 2 * (|φ (z + unit _ ν)| * ((S.spacing 0)⁻¹ * ‖B ν (z + unit _ μ) - B ν z‖)) ≤ ‖X‖ := by
      rw [mul_left_comm]
      exact (mul_le_of_le_one_left (by positivity) (hφ₁ _)).trans (hB₂ μ ν)
    have h₅ (Y₁ Y₂ Y₃ Y₄ Y₅ : Matrix (Fin N) (Fin N) ℂ) : ‖Y₁ + Y₂ + Y₃ + Y₄ + Y₅‖ ≤ ‖Y₁‖ + ‖Y₂‖ + ‖Y₃‖ + ‖Y₄‖ + ‖Y₅‖ := by
      have q₁ := norm_add_le (Y₁ + Y₂ + Y₃ + Y₄) Y₅
      have q₂ := norm_add_le (Y₁ + Y₂ + Y₃) Y₄
      have q₃ := norm_add_le (Y₁ + Y₂) Y₃
      have q₄ := norm_add_le Y₁ Y₂
      linarith only [q₁, q₂, q₃, q₄]
    rw [e]
    refine (mul_le_mul_of_nonneg_left (h₅ _ _ _ _ _) (sq_nonneg (S.spacing m))).trans ?_
    rw [hr, hr, hr, hr, hr, hn', hn']
    linarith only [k₁, k₂, k₃, k₄, k₅, hX₀]

end Product

/-- **The interpolation exists in a local gauge**: the constants are absolute. -/
theorem IsBoxFrame.exists_isAnchorTwist [NeZero N] : ∃ t₀ C r₀ : ℝ, 0 < t₀ ∧ 0 < C ∧ 0 < r₀ ∧ ∀ {G : GaugeGroup N} (_ : G.LieInput) {S : Scales} {m : ℕ} {β t : ℝ} {y : Site S.size} {U : Config N S.size} {v : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : Form1 N S.size},
    IsGField G U → 16 ≤ S.L ^ m → 16 * S.L ^ m < S.size → 0 ≤ β → β ≤ 1 → t ≤ t₀ → IsBoxFrame S G m β t (siteBox y (4 * S.L ^ m)) U v A →
    ∃ l : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Form0 N S.size, IsAnchorTwist S G U m β C r₀ y l := by
  refine ⟨(2 ^ 26)⁻¹, 2 ^ 25, (2 ^ 45)⁻¹, by norm_num, by norm_num, by norm_num, ?_⟩
  intro G _ S m β t y U v A hU hL _ _ hβ ht hA
  have ham : 0 < S.spacing m := S.spacing_pos m
  obtain ⟨φ, H⟩ : ∃ φ : Site S.size → ℝ, IsPointCutoff S m (2 ^ 17) y φ := exists_isPointCutoff S hL y
  have hy : y ∈ siteBox y (4 * S.L ^ m) := mem_siteBox.2 (by rw [dinf_self]; exact Nat.zero_le _)
  -- the gauge, continued by `1`
  obtain ⟨w, hw⟩ : ∃ w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, w = fun z ↦ if z ∈ siteBox y (4 * S.L ^ m) then v z else 1 := ⟨_, rfl⟩
  have hwv (z : Site S.size) (hz : z ∈ siteBox y (4 * S.L ^ m)) : w z = v z := by rw [hw]; exact if_pos hz
  have hwG (z : Site S.size) : w z ∈ G.carrier := by
    by_cases hz : z ∈ siteBox y (4 * S.L ^ m)
    · rw [hwv z hz]
      exact hA.gauge_mem z hz
    · rw [hw]
      simp only [hz, if_false]
      exact G.carrier.one_mem
  have hwU (z : Site S.size) : (w z : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ := G.unitary _ (hwG z)
  obtain ⟨V, hVU⟩ : ∃ V : Config N S.size, V = U.gauge w := ⟨_, rfl⟩
  have hVG : IsGField G V := fun μ z ↦ by
    rw [hVU]
    exact G.carrier.mul_mem (G.carrier.mul_mem (hwG z) (hU μ z)) (G.carrier.inv_mem (hwG _))
  have hV (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn (siteBox y (4 * S.L ^ m))) : V b.1 b.2 = expU ((Complex.I * (S.spacing 0 : ℂ)) • A b.1 b.2) := by
    obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
    rw [← hA.gauge_eq b hb, hVU]
    simp only [Config.gauge, hwv _ h₁, hwv _ h₂]
  have hg (z : Site S.size) : (w z)⁻¹ * w y ∈ G.carrier := G.carrier.mul_mem (G.carrier.inv_mem (hwG z)) (hwG y)
  -- the function
  obtain ⟨l, hl⟩ : ∃ l : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Form0 N S.size, ∀ X z, l X z = (φ z : ℂ) • Ad ((w z)⁻¹ * w y) X :=
    ⟨{ toFun := fun X z ↦ (φ z : ℂ) • Ad ((w z)⁻¹ * w y) X
       map_add' := fun X Y ↦ funext fun z ↦ by rw [Ad_add, smul_add]; rfl
       map_smul' := fun c X ↦ funext fun z ↦ by rw [Ad_smul, smul_comm]; rfl }, fun _ _ ↦ rfl⟩
  have hgl (X : Matrix (Fin N) (Fin N) ℂ) : AdF0 w (l X) = fun z ↦ (φ z : ℂ) • Ad (w y) X := funext fun z ↦ by
    rw [AdF0, hl, Ad_smul, ← Ad_mul, mul_inv_cancel_left]
  have hXn (X : Matrix (Fin N) (Fin N) ℂ) : ‖Ad (w y) X‖ = ‖X‖ := SupportCont.opNorm_Ad_unitary (hwU y) X
  have hln (X : Matrix (Fin N) (Fin N) ℂ) (z : Site S.size) : ‖l X z‖ ≤ ‖X‖ := by
    rw [hl, norm_smul, Complex.norm_real, Real.norm_of_nonneg (H.mem_Icc z).1, SupportCont.opNorm_Ad_unitary (G.unitary _ (hg z))]
    exact mul_le_of_le_one_left (norm_nonneg X) (H.mem_Icc z).2
  have hl₀ (X : Matrix (Fin N) (Fin N) ℂ) (z : Site S.size) (hz : S.L ^ m < 4 * dinf z y) : l X z = 0 := by
    rw [hl, H.eq_zero z hz, Complex.ofReal_zero, zero_smul]
  have hgD (ν : Fin 4) (f : Form0 N S.size) (z : Site S.size) : ‖Dfw (S.spacing 0 : ℂ) V ν (AdF0 w f) z‖ = ‖Dfw (S.spacing 0 : ℂ) U ν f z‖ := by
    rw [hVU, Dfw_gauge]
    exact SupportCont.opNorm_Ad_unitary (hwU z) _
  have hgT (X : Matrix (Fin N) (Fin N) ℂ) : AdF1 w (siteTwistForm (S.spacing 0 : ℂ) U (l X)) = siteTwistForm (S.spacing 0 : ℂ) V fun z ↦ (φ z : ℂ) • Ad (w y) X := by
    rw [← hgl]
    funext μ z
    simp only [AdF1, siteTwistForm, AdF0, hVU, Config.gauge, Ad_gauge, Ad_smul, Ad_psi, Ad_neg]
  refine ⟨l, ⟨fun X ↦ ?_, hl₀, fun X hX z ↦ ?_, fun X hX z ↦ ?_, hln, fun X ν z ↦ ?_, fun X μ ν z ↦ ?_, fun X hX x ↦ ?_⟩⟩
  · rw [hl, H.eq_one_self, inv_mul_cancel, Ad_one, Complex.ofReal_one, one_smul]
  · rw [hl]
    exact (G.lieCSubmodule ‹G.LieInput›).smul_mem (φ z : ℂ) (GaugeGroup.Ad_mem_lieC_of_mem (hg z) hX)
  · rw [hl]
    exact G.smul_mem_lie (GaugeGroup.Ad_mem_lie (hg z) hX) (φ z)
  · rw [← hgD, hgl, ← hXn X]
    exact (H.norm_Dfw_le hL hVG hV hA ht (Ad (w y) X) z).1 ν
  · rw [← hgD, show AdF0 w (Dfw (S.spacing 0 : ℂ) U ν (l X)) = Dfw (S.spacing 0 : ℂ) V ν (AdF0 w (l X)) by rw [hVU, Dfw_gauge], hgl, ← hXn X]
    exact (H.norm_Dfw_le hL hVG hV hA ht (Ad (w y) X) z).2 μ ν
  · have hpsi : psi (0 : Matrix (Fin N) (Fin N) ℂ) 0 = 0 := psi_zero_left (by rw [norm_zero]; norm_num)
    have hT₀ : siteTwistForm (S.spacing 0 : ℂ) U (0 : Form0 N S.size) = 0 := by
      funext μ z
      have h : -Ad (U μ z) ((0 : Form0 N S.size) (z + unit _ μ)) = 0 := by simp [Ad]
      rw [siteTwistForm, h]
      exact (congrArg (fun Y ↦ (S.spacing 0 : ℂ)⁻¹ • Y) hpsi).trans (smul_zero _)
    rcases eq_or_ne X 0 with rfl | hX₀
    · rw [map_zero, hT₀, norm_zero, mul_zero]
      refine ⟨fun z _ ↦ unitNorm_zero.le, fun z _ γ _ ↦ ?_⟩
      rw [gradIncrement_zero, mul_zero, zero_mul]
    have hX₁ : 0 < ‖X‖ := norm_pos_iff.2 hX₀
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (2 ^ 44)⁻¹ / ‖X‖ := ⟨_, rfl⟩
    have hR₁ : 1 < R := by
      rw [hR, lt_div_iff₀ hX₁, one_mul]
      exact hX.trans_lt (by norm_num)
    have hs (s : ℂ) (hs : s ∈ Metric.ball (0 : ℂ) R) : ‖s • X‖ ≤ (2 ^ 44)⁻¹ := by
      rw [mem_ball_zero_iff, hR, lt_div_iff₀ hX₁] at hs
      rw [norm_smul]
      exact hs.le
    have key := IsLinkBound.of_differentiableOn (S := S) (m := m) (β := β) (x := x) (U := U) (F := fun s ↦ siteTwistForm (S.spacing 0 : ℂ) U (l (s • X))) (R := R) (M := (2 ^ 20)⁻¹) hR₁ (fun μ z s hs' ↦ ?_) ?_ fun s hs' ↦ ?_
    · rw [one_smul] at key
      refine key.mono (le_of_eq ?_)
      rw [hR]
      field_simp
    · have h₁ : AnalyticAt ℂ (fun s : ℂ ↦ l (s • X) z) s := by
        simp only [map_smul, Pi.smul_apply]
        exact analyticAt_id.smul analyticAt_const
      have h₂ : AnalyticAt ℂ (fun s : ℂ ↦ -Ad (U μ z) (l (s • X) (z + unit _ μ))) s := by
        simp only [map_smul, Pi.smul_apply, Ad_smul]
        exact (analyticAt_id.smul analyticAt_const).neg
      have h₃ : ‖l (s • X) z‖ + ‖-Ad (U μ z) (l (s • X) (z + unit _ μ))‖ ≤ 1 / 8 := by
        rw [norm_neg, SupportCont.opNorm_Ad_unitary (G.unitary _ (hU μ z))]
        have h := hs s hs'
        have h' : ((2 : ℝ) ^ 44)⁻¹ ≤ 1 / 16 := by norm_num
        linarith only [hln (s • X) z, hln (s • X) (z + unit _ μ), h, h']
      exact ((analyticAt_psi_comp h₁ h₂ h₃).const_smul (c := (S.spacing 0 : ℂ)⁻¹)).differentiableAt.differentiableWithinAt
    · simp only [zero_smul, map_zero]
      exact hT₀
    · rcases le_or_gt (dinf x y) (2 * S.L ^ m) with hx | hx
      · refine IsLinkBound.of_gauge (u := w) hwU ?_
        rw [hgT, ← hVU]
        exact H.isLinkBound_siteTwistForm hL hβ hV hA ht ((hXn (s • X)).trans_le (hs s hs')) hx
      · have h0 (μ : Fin 4) (z : Site S.size) (hz : dinf x z ≤ S.L ^ m + 1) : siteTwistForm (S.spacing 0 : ℂ) U (l (s • X)) μ z = (0 : Form1 N S.size) μ z := by
          have h₁ := dinf_triangle x z y
          have h₂ := dinf_triangle z (z + unit _ μ) y
          have h₃ := dinf_add_unit z μ
          have h₄ := dinf_comm z (z + unit _ μ)
          rw [← hT₀, siteTwistForm, siteTwistForm, hl₀ (s • X) z (by omega), hl₀ (s • X) (z + unit _ μ) (by omega)]
          rfl
        have h0' (p : Site S.size) (hp : d1 x p ≤ S.L ^ m) (μ : Fin 4) (z : Site S.size) (hz : dinf p z ≤ 1) : siteTwistForm (S.spacing 0 : ℂ) U (l (s • X)) μ z = (0 : Form1 N S.size) μ z :=
          h0 μ z (by have := dinf_triangle x p z; have := dinf_le_d1 x p; omega)
        refine ⟨fun z hz ↦ ?_, fun z hz γ _ ↦ ?_⟩
        · rw [unitNorm_congr_form (h0' z hz), unitNorm_zero]
          norm_num
        · rw [gradIncrement_congr_form (h0' x (by simp [d1_self])) (h0' z hz), gradIncrement_zero, mul_zero]
          positivity

end CoreLean.WilsonLoop

end
