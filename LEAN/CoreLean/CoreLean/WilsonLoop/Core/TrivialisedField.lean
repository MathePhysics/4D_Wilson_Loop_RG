module

public import CoreLean.WilsonLoop.Core.BasePlaquettes
public import CoreLean.WilsonLoop.Core.BoxFrames
public import CoreLean.WilsonLoop.Core.CurrentScaledForm
public import CoreLean.WilsonLoop.Core.PairSpaceGauge
public import CoreLean.WilsonLoop.Core.StepWordExpansion

/-!
# A gauge field which is made trivial near a set

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:second-pair-frame`: near the hole `𝒲₂` the
reference field is `U^v = e^{ia₀A}` in the gauge of a box.  With a cut-off function `θ_♭`, which
equals one near the hole and vanishes farther from it, the gauge field `U' = e^{ia₀(1 - θ_♭)A}` in
the box is trivial next to the hole and equals `U^v` far from it.  Here `U'` is defined by one
formula on all the bonds, `U' = e^{-ia₀θ_♭A}V`, for `V = U^v` in the box.  So `V = e^{ia₀θ_♭A}U'`,
the two fields agree at the bonds where `θ_♭` or `A` vanishes, and no choice of cases is necessary
at the boundary of a box.

The last two results are the bounds of `lem:second-pair-frame`(ii) for the plaquettes and the
current of `U'` in one box.  The unit `a_n` of the bounds of `A` and the unit `a` of the result are
different: `a ≤ a_h ≤ a_n`, with the unit `a_h` of the cut-off function.

## Main definitions

* `trivialisedField S θ A V`: the configuration `e^{-ia₀θA}V`.

## Main statements

* `expU_mul_trivialisedField`: `V = e^{ia₀θA}U'`.
* `trivialisedField_eq_expMul`: `U' = e^{ia₀(1 - θ)A}` at a bond where `V = e^{ia₀A}`.
* `IsBoxFrame.hs_plaq_trivialisedField_sub_one_le`: `|U'(∂p) - 1| ≤ 30 t (a₀/a)²`.
* `IsBoxFrame.pow_mul_norm_current_trivialisedField_le`: `a³‖J(U')(b)‖ ≤ a³‖J(U)(b)‖ + 100√N t`.

## References

* Core, `lem:second-pair-frame` and the part (ii) of its proof.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticeKappa

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : Scales} {θ : Site S.size → ℝ} {A : Form1 N S.size} {V : Config N S.size}
  {μ : Fin 4} {x : Site S.size}

variable (S) in
/-- **The field `U' = e^{-ia₀θA}V`** (Core, `lem:second-pair-frame`): where `V = e^{ia₀A}`, it is
`e^{ia₀(1 - θ)A}` (`trivialisedField_eq_expMul`), and where `θ` vanishes it is `V`. -/
def trivialisedField (θ : Site S.size → ℝ) (A : Form1 N S.size) (V : Config N S.size) :
    Config N S.size :=
  expMul (S.spacing 0 : ℂ) (-scaleForm (fun y ↦ (θ y : ℂ)) A) V

/-- `V = e^{ia₀θA}U'` on every bond. -/
theorem expU_mul_trivialisedField (θ : Site S.size → ℝ) (A : Form1 N S.size) (V : Config N S.size)
    (μ : Fin 4) (x : Site S.size) :
    expU ((Complex.I * (S.spacing 0 : ℂ)) • scaleForm (fun y ↦ (θ y : ℂ)) A μ x) *
      trivialisedField S θ A V μ x = V μ x := by
  rw [trivialisedField, expMul, Pi.neg_apply, Pi.neg_apply, smul_neg,
    RetainedSmallField.expU_neg,
    mul_inv_cancel_left]

/-- `U' = e^{ia₀(1 - θ)A}` at a bond where `V = e^{ia₀A}`. -/
theorem trivialisedField_eq_expMul (θ : Site S.size → ℝ)
    (hV : V μ x = expU ((Complex.I * (S.spacing 0 : ℂ)) • A μ x)) :
    trivialisedField S θ A V μ x =
      expMul (S.spacing 0 : ℂ) (scaleForm (fun y ↦ ((1 - θ y : ℝ) : ℂ)) A) 1 μ x := by
  rw [trivialisedField, expMul, expMul, hV, Pi.one_apply, Pi.one_apply, mul_one,
    ← expU_add_of_commute]
  · congr 1
    simp only [Pi.neg_apply, scaleForm_apply]
    push_cast
    module
  · simp only [Pi.neg_apply, scaleForm_apply, smul_neg, smul_smul]
    exact (((Commute.refl _).smul_left _).smul_right _).neg_left

/-- `U' = V` at a bond at whose first end `θA` vanishes. -/
theorem trivialisedField_of_eq_zero (h : scaleForm (fun y ↦ (θ y : ℂ)) A μ x = 0) :
    trivialisedField S θ A V μ x = V μ x := by
  rw [trivialisedField, expMul, Pi.neg_apply, Pi.neg_apply, h]
  simp

/-- **`U'` is trivial** at a bond where `V = e^{ia₀A}` and `θ = 1` (Core,
`lem:second-pair-frame`(i)). -/
theorem trivialisedField_eq_one (hθ : θ x = 1)
    (hV : V μ x = expU ((Complex.I * (S.spacing 0 : ℂ)) • A μ x)) :
    trivialisedField S θ A V μ x = 1 := by
  rw [trivialisedField_eq_expMul θ hV, expMul, scaleForm_apply]
  simp [hθ]

/-- `U'` is a gauge field if `V` is one and `A` has its values in `𝔤`. -/
theorem isGField_trivialisedField {G : GaugeGroup N} (hV : IsGField G V)
    (hA : ∀ μ x, A μ x ∈ G.lie) : IsGField G (trivialisedField S θ A V) := fun μ x ↦ by
  refine mul_mem ?_ (hV μ x)
  have e : (Complex.I * (S.spacing 0 : ℂ)) • (-scaleForm (fun y ↦ (θ y : ℂ)) A) μ x =
      Complex.I • ((-(S.spacing 0 * θ x) : ℝ) : ℂ) • A μ x := by
    simp only [Pi.neg_apply, scaleForm_apply]
    push_cast
    module
  rw [e]
  exact GaugeGroup.expU_I_smul_mem (G.smul_mem_lie (hA μ x) _)

section Box

variable {G : GaugeGroup N} {n h r₀ r₁ : ℕ} {β t a : ℝ} {Λ W : Finset (Site S.size)}
  {U : Config N S.size} {v : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

namespace IsBoxFrame

/-- In a box `U' = e^{ia₀(1 - θ)A}` for `V = U^v`. -/
theorem eqOnBondsIn_trivialisedField (hF : IsBoxFrame S G n β t Λ U v A) (θ : Site S.size → ℝ) :
    EqOnBondsIn Λ (trivialisedField S θ A (U.gauge v))
      (expMul (S.spacing 0 : ℂ) (scaleForm (fun y ↦ ((1 - θ y : ℝ) : ℂ)) A) 1) :=
  fun b hb ↦ trivialisedField_eq_expMul θ (hF.gauge_eq b hb)

variable [NeZero N]

/-- **The plaquettes of `U'` in a box** (Core, `lem:second-pair-frame`(ii), by `cor:moved-plaquette`
at the trivial configuration): in every unit `a` with `a₀ ≤ a ≤ a_h ≤ a_n` they are within
`30 t (a₀/a)²` of `1`, if `N(A; ·) ≤ t` in the unit `a_n`. -/
theorem hs_plaq_trivialisedField_sub_one_le (hF : IsBoxFrame S G n β t Λ U v A)
    (H : IsSiteCutoff S h r₀ r₁ W θ) (hh : h ≤ n) (ha₀ : S.spacing 0 ≤ a) (ha : a ≤ S.spacing h)
    (ht : t ≤ 1 / 1536) (hx : IsInnerSite Λ x) (μ ν : Fin 4) :
    hs (((plaq (trivialisedField S θ A (U.gauge v)) μ ν x : GLN) : Mat) - 1) ≤
      30 * t * (S.spacing 0 / a) ^ 2 := by
  have h₀ := S.spacing_pos 0
  have ha' := h₀.trans_le ha₀
  have hc : plaqCorners x μ ν ⊆ Λ := plaqCorners_subset_iff.2
    ⟨(mem_bondsIn.1 (hx μ).1).1, (mem_bondsIn.1 (hx μ).1).2, (mem_bondsIn.1 (hx ν).1).2,
      (mem_bondsIn.1 ((hx ν).2 μ)).2⟩
  have hN : unitNorm 1 (scaleForm (fun y ↦ ((1 - θ y : ℝ) : ℂ)) A) a x ≤ 3 * t := by
    refine (unitNorm_scaleForm_le_mul (φ := fun y ↦ 1 - θ y) (κ := 2) ha'.le (fun y ↦ ?_)
      fun ν ↦ ?_).trans ?_
    · have := H.mem_Icc y
      exact abs_le.2 ⟨by linarith [this.2], by linarith [this.1]⟩
    · rw [sub_sub_sub_cancel_left, ← neg_sub, mul_neg, abs_neg]
      exact H.mul_abs_inv_mul_sub_le ha x ν
    · have := (unitNorm_mono_unit (U := (1 : Config N S.size)) (c := A) (x := x) ha'.le
        (ha.trans (S.spacing_monotone hh))).trans (hF.unitNorm_le x hx)
      linarith
  rw [plaq_congr_of_bondsIn (hF.eqOnBondsIn_trivialisedField θ) hc]
  refine (hs_plaq_expMul_sub_one_le (G := G) (fun _ _ ↦ one_mem _) ha₀ le_rfl (by simp)
    (by linarith) (by simp [plaq_eq, SupportCont.hs_zero]) hN).trans_eq (by ring)

/-- **The current of `U'` in a box** (Core, `lem:second-pair-frame`(ii), by `eq:current-expansion`
at the trivial configuration): `a³‖J(U')(b)‖ ≤ a³‖J(U)(b)‖ + 100√N t` in every unit `a` with
`a₀ ≤ a ≤ a_h ≤ a_n`, if `A` and its first differences are at most `t` in the unit `a_n`.  The
current of `U^v = e^{ia₀A}` is `Ad_v J(U)`.  The Core bounds it by `t a_n⁻³`; a bound `t a⁻³` in the
unit `a` is sufficient. -/
theorem pow_mul_norm_current_trivialisedField_le (hG : G.LieInput)
    (hF : IsBoxFrame S G n β t Λ U v A) (H : IsSiteCutoff S h r₀ r₁ W θ)
    (hv : ∀ x, v x ∈ G.carrier) (hA : ∀ μ x, A μ x ∈ G.lie) (hh : h ≤ n) (ha₀ : S.spacing 0 ≤ a)
    (ha : a ≤ S.spacing h) (ht : √N * t ≤ 1 / 144) {b : Fin 4 × Site S.size}
    (hb : ∀ z, dinf b.2 z ≤ 1 → IsInnerSite Λ z) :
    a ^ 3 * ‖current (S.spacing 0 : ℂ) hG (trivialisedField S θ A (U.gauge v)) b.1 b.2‖ ≤
      a ^ 3 * ‖current (S.spacing 0 : ℂ) hG U b.1 b.2‖ + 100 * √N * t := by
  have h₀ := S.spacing_pos 0
  have ha' := h₀.trans_le ha₀
  have han := ha.trans (S.spacing_monotone hh)
  have hN : 0 < √N := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  set D : Finset (Site S.size) := siteNbhd {b.2} 1 with hD
  have mD {z} (hz : z ∈ D) : dinf b.2 z ≤ 1 := by
    obtain ⟨y, hy, hzy⟩ := mem_siteNbhd.1 hz
    rwa [mem_singleton.1 hy, dinf_comm] at hzy
  have hDΛ : D ⊆ Λ := fun z hz ↦ (mem_bondsIn.1 (hb z (mD hz) 0).1).1
  have hbD : b ∈ innerBondsIn D := mk_mem_innerBondsIn_siteNbhd (mem_singleton_self b.2) b.1
  obtain ⟨κ₁, κ₂, hκ, hκ₁, hκ₂⟩ := H.exists_add_le
  have hq : a * (S.spacing 0)⁻¹ ≤ (S.L : ℝ) ^ h := by
    rw [← div_eq_mul_inv, div_le_iff₀ h₀, ← S.spacing_eq_pow_mul h]
    exact ha
  have hq₀ : 0 ≤ a * (S.spacing 0)⁻¹ := by positivity
  have key := pow_mul_norm_current_scaleForm_le hG (a := (S.spacing 0 : ℂ))
    (φ := fun y ↦ ((1 - θ y : ℝ) : ℂ)) (A := A) (D := D) (w := a) (ε := t) (κ₁ := κ₁) (κ₂ := κ₂)
    (by exact_mod_cast h₀.ne') (fun μ x ↦ G.lie_subset_lieC (hA μ x))
    (by rwa [Complex.norm_real, Real.norm_of_nonneg h₀.le])
    (fun b hb ↦ (mul_le_mul_of_nonneg_right han (norm_nonneg _)).trans
      (hF.norm_le b (bondsIn_mono hDΛ hb)))
    (fun y ν μ hy ↦ (sq_mul_norm_gradU_le_unitNorm (U := (1 : Config N S.size)) (c := A) (x := y)
      ha'.le (ν, μ)).trans ((unitNorm_mono_unit ha'.le han).trans
        (hF.unitNorm_le y (hb y (mD (hy (mem_plaqCorners_self y ν μ)))))))
    (by rw [le_div_iff₀ (by positivity)]; linarith) (fun y ↦ ?_) (fun y ν ↦ ?_) (fun y ν μ ↦ ?_)
    hκ hbD
  · rw [current_congr_of_eqOnBondsIn _ hG ((hF.eqOnBondsIn_trivialisedField θ).mono hDΛ) hbD]
    refine key.trans_eq ?_
    have hU : EqOnBondsIn D (expMul (S.spacing 0 : ℂ) A 1) (U.gauge v) := fun b hb ↦ by
      rw [hF.gauge_eq b (bondsIn_mono hDΛ hb), expMul, Pi.one_apply, Pi.one_apply, mul_one]
    rw [current_congr_of_eqOnBondsIn _ hG hU hbD, current_gauge_of_mem_carrier _ hG U hv, AdF1,
      G.opNorm_Ad (hv _)]
  · have := H.mem_Icc y
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.2 ⟨by linarith [this.2], by linarith [this.1]⟩
  · refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hq (abs_nonneg _)).trans (hκ₁ y ν))
    rw [← Complex.ofReal_inv, ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_eq_abs, sub_sub_sub_cancel_left, ← neg_sub, mul_neg, abs_neg, abs_mul,
      abs_of_pos (inv_pos.2 h₀), mul_assoc]
  · refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hq₀ hq 2) (abs_nonneg _)).trans (hκ₂ y ν μ))
    simp only [← Complex.ofReal_inv, ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_eq_abs, sub_sub_sub_cancel_left]
    rw [abs_mul, abs_of_pos (by positivity : 0 < (S.spacing 0)⁻¹ * (S.spacing 0)⁻¹),
      abs_sub_comm (θ (y + unit _ ν) - _)]
    ring_nf

end IsBoxFrame

end Box

end CoreLean.WilsonLoop

end
