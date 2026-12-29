module

public import CoreLean.WilsonLoop.Core.BoxFrameField
public import CoreLean.WilsonLoop.Core.BoxFrames
public import CoreLean.WilsonLoop.Core.ChangeOfBackground
public import CoreLean.WilsonLoop.Core.TwoMovesCurl

/-!
# The bounds of a form and of its first differences near a site, in one unit

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) bounds the fields near the holes by
`N(c; x) + [c]_β(x)` (`eq:unit-norms`) in the unit of the site, and goes from one field to another
by a few operations: a product of exponentials (`lem:product`), a cut-off function, a gauge
transformation, a change of the background field, and a change of the unit.  Each of them needs the
norm `N(c; p)` at the sites `p` near `x` and the increments of the first differences along the
shortest paths from `x`.  This file collects the two bounds in a predicate and gives the operations.

## Main definitions

* `IsUnitBoundAt S U c j r β x m M`: `N(c; p) ≤ m` in the unit `a_j` at the sites within `r` of `x`,
  and the first differences of `c` have the modulus `M (|z - x|₁ / a_j)^β` along the shortest paths
  from `x` to these sites, for the background field `U`.

## Main statements

* `LocalisedSetting.isUnitBoundAt_of_unitHolder_le`, `IsUnitBoundAt.unitNorm_le_and_unitHolder_le`:
  the predicate and the numbers `N(c; x)` and `[c]_β(x)` of a setting.
* `IsUnitBoundAt.movedForm`: the form of a product of two exponentials.
* `IsUnitBoundAt.scaleForm`: the product with a cut-off function in a smaller unit.
* `IsUnitBoundAt.expMul`: the background field `e^{ia₀A}U` in place of `U`.
* `IsUnitBoundAt.gauge`, `IsUnitBoundAt.neg`, `IsUnitBoundAt.congr_form`,
  `IsUnitBoundAt.congr_config`.
* `IsBoxFrame.isUnitBoundAt_form`, `IsBoxFrame.isUnitBoundAt_frameForm`: the forms of a box
  (`eq:box-frame-field`, `eq:box-frame-holder`), and `IsUnitBoundAt.innerForm`: the form `𝒜°`.

## References

* Core `eq:unit-norms`, `lem:product`, `prop:second-configuration`(i), `lem:second-pair-frame`(i).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticeKappa LatticePaths Transports

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The bounds of a form near a site in the unit `a_j`** (the two terms of
`N(c; x) + [c]_β(x)`, Core, `eq:unit-norms`): `N(c; p) ≤ m` at the sites `p` with `|p - x|₁ ≤ r`,
and the increments of the first differences of `c` along the shortest paths from `x` to the sites
`z` with `|z - x|₁ ≤ r` are at most `M (|z - x|₁ / a_j)^β`, times `a_j²`. -/
structure IsUnitBoundAt (S : Scales) (U : Config N S.size) (c : Form1 N S.size) (j r : ℕ) (β : ℝ)
    (x : Site S.size) (m M : ℝ) : Prop where
  /-- The form and its first differences are bounded throughout the ball of radius `r`. -/
  unitNorm_le : ∀ p, d1 x p ≤ r → unitNorm U c (S.spacing j) p ≤ m
  /-- The transported first differences satisfy the Hölder bound from the centre `x`. -/
  gradIncrement_le : ∀ z γ, IsShortest x z γ → d1 x z ≤ r →
    S.spacing j ^ 2 * gradIncrement U c x z γ ≤ M * ((d1 x z : ℝ) / S.L ^ j) ^ β

variable {S : Scales} {G : GaugeGroup N} {U : Config N S.size} {c c' : Form1 N S.size}
  {j n h r : ℕ} {β β' m m' M M' : ℝ} {x : Site S.size}

/-! ### The moduli -/

/-- In `eq:unit-norms`, a distance of `d` bonds is `d / L^j` units of length `a_j`. -/
theorem Scales.spacing_zero_mul_div_spacing (S : Scales) (d : ℝ) (j : ℕ) :
    S.spacing 0 * d / S.spacing j = d / S.L ^ j := by
  have h := S.spacing_div_spacing 0 j
  rw [mul_comm, mul_div_assoc, h]
  simp [div_eq_mul_inv, zpow_neg]

/-- Within the smaller unit, reducing the unit and the exponent increases the Hölder
modulus in `eq:unit-norms`. -/
theorem Scales.div_L_pow_rpow_le (hhn : h ≤ n) (hβ₀ : 0 ≤ β) (hβ : β ≤ β') {d : ℕ}
    (hd : d ≤ S.L ^ h) :
    ((d : ℝ) / S.L ^ n) ^ β' ≤ ((d : ℝ) / S.L ^ h) ^ β := by
  have hL₀ : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  have hdh : (d : ℝ) / S.L ^ h ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hd
  have hdn : (d : ℝ) / S.L ^ n ≤ d / S.L ^ h := by
    gcongr
    exact_mod_cast S.L_pos
  refine (Real.rpow_le_rpow (by positivity) hdn (hβ₀.trans hβ)).trans ?_
  rcases (by positivity : 0 ≤ (d : ℝ) / S.L ^ h).eq_or_lt with h₀ | h₀
  · rw [← h₀]
    rcases hβ₀.eq_or_lt with rfl | hβ₀
    · exact (Real.rpow_zero _).symm ▸ Real.zero_rpow_le_one _
    · rw [Real.zero_rpow (hβ₀.trans_le hβ).ne', Real.zero_rpow hβ₀.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge h₀ hdh hβ

/-! ### The operations -/

namespace IsUnitBoundAt

/-- The bound on the unit norm is nonnegative by evaluation at the centre. -/
theorem nonneg (H : IsUnitBoundAt S U c j r β x m M) : 0 ≤ m :=
  (unitNorm_nonneg (S.spacing_pos j).le).trans (H.unitNorm_le x (by simp [d1_self]))

/-- The form at the bonds which the bounds read. -/
theorem mul_norm_le (H : IsUnitBoundAt S U c j r β x m M) (hU : IsGField G U) {p : Site S.size}
    (hp : d1 x p ≤ r) (ν : Fin 4) :
    S.spacing j * ‖c ν p‖ ≤ m ∧ ∀ μ, S.spacing j * ‖c ν (p + unit _ μ)‖ ≤ m :=
  ⟨(mul_norm_le_unitNorm (S.spacing_pos j).le ν).trans (H.unitNorm_le p hp), fun μ ↦
    (mul_norm_add_unit_le hU (S.spacing_monotone j.zero_le) μ ν).trans (H.unitNorm_le p hp)⟩

/-- The bounds with larger constants. -/
theorem mono (H : IsUnitBoundAt S U c j r β x m M) (hm : m ≤ m') (hM : M ≤ M') :
    IsUnitBoundAt S U c j r β x m' M' :=
  ⟨fun p hp ↦ (H.unitNorm_le p hp).trans hm, fun z γ hγ hz ↦
    (H.gradIncrement_le z γ hγ hz).trans (mul_le_mul_of_nonneg_right hM (by positivity))⟩

/-- The bounds of `-c` are those of `c`. -/
theorem neg (H : IsUnitBoundAt S U c j r β x m M) : IsUnitBoundAt S U (-c) j r β x m M :=
  ⟨fun p hp ↦ unitNorm_neg.trans_le (H.unitNorm_le p hp), fun z γ hγ hz ↦ by
    rw [gradIncrement_neg]
    exact H.gradIncrement_le z γ hγ hz⟩

/-- The bounds are gauge invariant. -/
theorem gauge_iff {v : Site S.size → GLN} (hv : ∀ x, v x ∈ G.carrier) :
    IsUnitBoundAt S (U.gauge v) (AdF1 v c) j r β x m M ↔ IsUnitBoundAt S U c j r β x m M := by
  have h₁ (p) := unitNorm_gauge (U := U) (c := c) (S.spacing j) (G.unitary _ (hv p))
  have h₂ {z γ} (hγ : IsShortest x z γ) :=
    gradIncrement_gauge (U := U) (c := c) (G.unitary _ (hv x)) hγ
  exact ⟨fun H ↦ ⟨fun p hp ↦ h₁ p ▸ H.unitNorm_le p hp,
      fun z γ hγ hz ↦ h₂ hγ ▸ H.gradIncrement_le z γ hγ hz⟩,
    fun H ↦ ⟨fun p hp ↦ (h₁ p).trans_le (H.unitNorm_le p hp),
      fun z γ hγ hz ↦ (h₂ hγ).symm ▸ H.gradIncrement_le z γ hγ hz⟩⟩

/-- **The bounds read the form at the bonds which leave the sites within `r` of `x` and their
neighbours.** -/
theorem congr_form (H : IsUnitBoundAt S U c j r β x m M)
    (hc : ∀ p, d1 x p ≤ r → ∀ ν, c ν p = c' ν p ∧ ∀ μ, c ν (p + unit _ μ) = c' ν (p + unit _ μ)) :
    IsUnitBoundAt S U c' j r β x m M := by
  have hg (p) (hp : d1 x p ≤ r) (i : Fin 4 × Fin 4) :
      gradU (S.spacing 0 : ℂ) U c i p = gradU (S.spacing 0 : ℂ) U c' i p := by
    simp only [gradU, Dfw]
    rw [(hc p hp i.2).1, (hc p hp i.2).2]
  refine ⟨fun p hp ↦ ?_, fun z γ hγ hz ↦ ?_⟩
  · have := H.unitNorm_le p hp
    simp only [unitNorm, hg p hp] at this ⊢
    rwa [show (fun μ ↦ c μ p) = fun μ ↦ c' μ p from funext fun μ ↦ (hc p hp μ).1] at this
  · simpa only [gradIncrement, hg x (by simp [d1_self]), hg z hz] using
      H.gradIncrement_le z γ hγ hz

/-- **The bounds read the background field in a set** in which the sites within `r` of `x` are
inner sites. -/
theorem congr_config (H : IsUnitBoundAt S U c j r β x m M) {U' : Config N S.size}
    {Λ : Finset (Site S.size)} (hx : ∀ p, d1 x p ≤ r → IsInnerSite Λ p)
    (hU : EqOnBondsIn Λ U U') : IsUnitBoundAt S U' c j r β x m M := by
  have hg (p) (hp : d1 x p ≤ r) (i : Fin 4 × Fin 4) :
      gradU (S.spacing 0 : ℂ) U c i p = gradU (S.spacing 0 : ℂ) U' c i p := by
    simp only [gradU, Dfw]
    rw [hU _ (hx p hp i.1).1]
  refine ⟨fun p hp ↦ ?_, fun z γ hγ hz ↦ ?_⟩
  · simpa only [unitNorm, hg p hp] using H.unitNorm_le p hp
  · have := H.gradIncrement_le z γ hγ hz
    have hin (p) (hp : d1 x p ≤ r) : p ∈ Λ := (mem_bondsIn.1 (hx p hp 0).1).1
    have hhol : U.hol γ = U'.hol γ := Config.hol_congr hU fun b hb ↦ by
      obtain ⟨h1, h2⟩ := between_of_shortest hγ b hb
      exact ⟨hin _ (by omega), hin _ (by omega)⟩
    simpa only [gradIncrement, hhol, hg x (by simp [d1_self]), hg z hz] using this

/-- **The form of a product of two exponentials** (`lem:product` in the unit `a_j`). -/
theorem movedForm (hU : IsGField G U) (hr : r ≤ S.L ^ j) (hβ₁ : β ≤ 1)
    (H : IsUnitBoundAt S U c j r β x m M) (H' : IsUnitBoundAt S U c' j r β x m' M')
    (hm : m + m' ≤ 1 / 512) :
    IsUnitBoundAt S U (movedForm (S.spacing 0) c c') j r β x (2 * (m + m'))
      (20 * (M + M') + 15 * (m + m')) := by
  have h₀ : S.spacing 0 ≤ S.spacing j := S.spacing_monotone j.zero_le
  have hL₀ : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  have hm₀ := H.nonneg
  have hm₀' := H'.nonneg
  refine ⟨fun p hp ↦ ?_, fun z γ hγ hz ↦ ?_⟩
  · have h₁ := H.unitNorm_le p hp
    have h₂ := H'.unitNorm_le p hp
    exact (unitNorm_movedForm_le hU h₀ (by linarith) (by linarith)).trans (by linarith)
  · have h₁ := H.gradIncrement_le z γ hγ hz
    have h₂ := H'.gradIncrement_le z γ hγ hz
    have key := sq_mul_gradIncrement_movedForm_le hU h₀ (A := c) (A' := c') (m := m + m')
      (by linarith) hγ (fun p hp ↦ (H.unitNorm_le p (hp.trans hz)).trans (by linarith))
      (fun p hp ↦ (H'.unitNorm_le p (hp.trans hz)).trans (by linarith))
    rw [Scales.spacing_zero_mul_div_spacing] at key
    have hρ : (d1 x z : ℝ) / S.L ^ j ≤ ((d1 x z : ℝ) / S.L ^ j) ^ β :=
      Real.self_le_rpow_of_le_one (by positivity)
        ((div_le_one (by positivity)).2 (by exact_mod_cast hz.trans hr)) hβ₁
    have h₃ : 7680 * (m + m') ^ 2 ≤ 15 * (m + m') := by nlinarith
    have h₄ := mul_le_mul h₃ hρ (by positivity) (by positivity)
    linarith

/-- **The product with a cut-off function in a smaller unit `a_h`**, with the ratio `a_h / a_n` of
the units as a factor, and with a smaller exponent (Core, the proof of
`prop:second-configuration`(i)). -/
theorem scaleForm {φ : Site S.size → ℝ} {κ : ℝ} (hU : IsGField G U) (hφ : IsUnitCutoff S h κ φ)
    (hhn : h ≤ n) (hr : r ≤ S.L ^ h) (hβ₀ : 0 ≤ β) (hβ : β ≤ β') (hβ₁ : β ≤ 1) (hM : 0 ≤ M)
    (H : IsUnitBoundAt S U c n r β' x m M) :
    IsUnitBoundAt S U (scaleForm (fun y ↦ (φ y : ℂ)) c) h r β x
      ((1 + κ) * (S.spacing h / S.spacing n * m))
      (S.spacing h / S.spacing n * (M + 3 * κ * m)) := by
  have hL₀ : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  have hn := S.spacing_pos n
  have hh := S.spacing_pos h
  have hhn' := S.spacing_monotone hhn
  have hm₀ := H.nonneg
  have hκ := hφ.nonneg
  refine ⟨fun p hp ↦ unitNorm_scaleForm_le hφ hhn' (H.unitNorm_le p hp), fun z γ hγ hz ↦ ?_⟩
  refine (sq_mul_gradIncrement_scaleForm_le hU hφ hhn' hγ
    fun p hp ↦ H.unitNorm_le p (hp.trans hz)).trans ?_
  rw [Scales.spacing_zero_mul_div_spacing, mul_assoc (S.spacing h / S.spacing n) (M + _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h₁ := (H.gradIncrement_le z γ hγ hz).trans
    (mul_le_mul_of_nonneg_left (Scales.div_L_pow_rpow_le hhn hβ₀ hβ (hz.trans hr)) hM)
  have hρ : (d1 x z : ℝ) / S.L ^ h ≤ ((d1 x z : ℝ) / S.L ^ h) ^ β :=
    Real.self_le_rpow_of_le_one (by positivity)
      ((div_le_one (by positivity)).2 (by exact_mod_cast hz.trans hr)) hβ₁
  have h₂ := mul_le_mul_of_nonneg_left hρ (by positivity : 0 ≤ 3 * κ * m)
  linarith

/-- **The background field `e^{ia₀A}U` in place of `U`**, for a field `A` with `N(A; ·) ≤ τ ≤ 1/32`
near `x`. -/
theorem expMul [NeZero N] {A : Form1 N S.size} {τ : ℝ} (hU : IsGField G U) (hr : r ≤ S.L ^ j)
    (hβ₁ : β ≤ 1) (hτ : τ ≤ 1 / 32)
    (hA : ∀ p, d1 x p ≤ r → unitNorm U A (S.spacing j) p ≤ τ)
    (H : IsUnitBoundAt S U c j r β x m M) :
    IsUnitBoundAt S (expMul (S.spacing 0 : ℂ) A U) c j r β x (2 * m) (M + 2 * m) := by
  have h₀ : S.spacing 0 ≤ S.spacing j := S.spacing_monotone j.zero_le
  have hj := S.spacing_pos j
  have hL₀ : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  have hm₀ := H.nonneg
  have hτ₀ : 0 ≤ τ := (unitNorm_nonneg hj.le).trans (hA x ((d1_self x).trans_le r.zero_le))
  refine ⟨fun p hp ↦ ?_, fun z γ hγ hz ↦ ?_⟩
  · refine (unitNorm_expMul_le hU h₀ hτ fun μ ↦
      (mul_norm_le_unitNorm hj.le μ).trans (hA p hp)).trans ?_
    exact mul_le_mul (by linarith) (H.unitNorm_le p hp) (unitNorm_nonneg hj.le) zero_le_two
  · have hd : (d1 x z : ℝ) / S.L ^ j ≤ 1 :=
      (div_le_one (by positivity)).2 (by exact_mod_cast hz.trans hr)
    have hd' := S.spacing_zero_mul_div_spacing (d1 x z) j
    have key := sq_mul_abs_gradIncrement_expMul_sub_le hU h₀ hτ hγ
      ((div_le_one hj).1 (hd'.trans_le hd)) (fun p hp ↦ hA p (hp.trans hz))
      (fun p hp ↦ H.unitNorm_le p (hp.trans hz))
    rw [hd'] at key
    have h₁ := (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)).trans key
    have h₂ := H.gradIncrement_le z γ hγ hz
    have h₃ : 47 * τ * m ≤ 2 * m := mul_le_mul_of_nonneg_right (by linarith) hm₀
    have h₄ := mul_le_mul h₃ (Real.self_le_rpow_of_le_one (by positivity) hd hβ₁) (by positivity)
      (by positivity)
    linarith

/-- **The bounds of the form `𝒜°`** (Core, `prop:second-configuration`(i)), in the unit `a_h` and
with the background field `U`, from those of `𝔞` in the unit `a_n` with the background field `U^v`:
in the gauge `v` it is `-θ_∂𝔞`. -/
theorem innerForm {θ : Site S.size → ℝ} {κ : ℝ} {v : Site S.size → GLN} (hU : IsGField G U)
    (hv : ∀ x, v x ∈ G.carrier) (hθ : IsUnitCutoff S h κ θ) (hhn : h ≤ n) (hr : r ≤ S.L ^ h)
    (hβ₀ : 0 ≤ β) (hβ : β ≤ β') (hβ₁ : β ≤ 1) (hM : 0 ≤ M)
    (H : IsUnitBoundAt S (U.gauge v) c n r β' x m M) :
    IsUnitBoundAt S U (innerForm θ v c) h r β x ((1 + κ) * (S.spacing h / S.spacing n * m))
      (S.spacing h / S.spacing n * (M + 3 * κ * m)) := by
  rw [← gauge_iff hv, AdF1_innerForm]
  exact (H.scaleForm (Config.gauge_mem hU hv) hθ hhn hr hβ₀ hβ hβ₁ hM).neg

end IsUnitBoundAt

/-! ### The numbers of a setting -/

section Setting

variable {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
  {𝔖 : LocalisedSetting he R he' R'} {ν : ℝ}

/-- **The bounds near a site from the numbers of the setting**: if `N(c; x) ≤ ν` and `[c]_β(x) ≤ ν`
at a site of `Y'`, then `N(c; ·) ≤ 5ν` within the unit `a(x)` of `x`. -/
theorem LocalisedSetting.isUnitBoundAt_of_unitHolder_le (hU : IsGField G U) (hβ : 0 ≤ β)
    (hx : x ∈ 𝔖.Y) (h : unitNorm U c (𝔖.D.spacingAt x) x ≤ ν) (hh : 𝔖.unitHolder β U c x ≤ ν) :
    IsUnitBoundAt S U c (𝔖.D.toDomSeq.sc x) (S.L ^ 𝔖.D.toDomSeq.sc x) β x (5 * ν) ν where
  unitNorm_le _ hp := 𝔖.unitNorm_le_of_unitHolder_le hU hβ hx h hh hp
  gradIncrement_le z γ hγ hz := by
    have hν : 0 ≤ ν := unitHolder_nonneg.trans hh
    rcases eq_or_ne x z with rfl | hne
    · rw [gradIncrement_of_d1_eq_zero hγ (d1_self x), mul_zero]
      positivity
    · exact (gradIncrement_le_unitHolder (𝔖.mem_X_of_d1_le hx hz) hne hz hγ).trans
        (mul_le_mul_of_nonneg_right hh (by positivity))

/-- **The numbers of the setting from the bounds near a site.** -/
theorem IsUnitBoundAt.unitNorm_le_and_unitHolder_le (hM : 0 ≤ M) {j : ℕ}
    (hj : 𝔖.D.toDomSeq.sc x = j) (H : IsUnitBoundAt S U c j (S.L ^ j) β x m M) :
    unitNorm U c (𝔖.D.spacingAt x) x ≤ m ∧ 𝔖.unitHolder β U c x ≤ M := by
  subst hj
  exact ⟨H.unitNorm_le x (by simp [d1_self]), (LocalisedSetting.unitHolder_le_iff hM).2
    fun z _ γ _ hz hγ ↦ H.gradIncrement_le z γ hγ hz⟩

end Setting

/-! ### The forms of a box -/

namespace IsBoxFrame

variable {t q : ℝ} {Λ : Finset (Site S.size)} {v : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {A Y B : Form1 N S.size}

/-- **The form `A` of a box**, `U^v = e^{ia₀A}`, with the background field `U^v`. -/
theorem isUnitBoundAt_form (hF : IsBoxFrame S G n β t Λ U v A) (hU : IsGField G U)
    (hv : ∀ x, v x ∈ G.carrier) (hr : r ≤ S.L ^ n) (hβ₁ : β ≤ 1)
    (hx : ∀ p, d1 x p ≤ r → IsInnerSite Λ p) (ht : t ≤ 1 / 128) :
    IsUnitBoundAt S (U.gauge v) A n r β x (2 * t) (2 * t) := by
  have h₀ : S.spacing 0 ≤ S.spacing n := S.spacing_monotone n.zero_le
  have hL₀ : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  have hx₀ : d1 x x ≤ r := by simp [d1_self]
  have ht₀ : 0 ≤ t :=
    (unitNorm_nonneg (S.spacing_pos n).le).trans (hF.unitNorm_le x (hx x hx₀))
  refine ⟨fun p hp ↦ unitNorm_le_of_eq_expU G h₀ (fun μ ↦ hF.gauge_eq (μ, p) (hx p hp μ).1)
    (hF.unitNorm_le p (hx p hp)) (by linarith), fun z γ hγ hz ↦ ?_⟩
  have key := sq_mul_gradIncrement_le_of_eq_expU (Config.gauge_mem hU hv) h₀ ht hγ
    (fun p hp μ ↦ hF.gauge_eq (μ, p) (hx p (hp.trans hz) μ).1)
    (fun p hp ↦ hF.unitNorm_le p (hx p (hp.trans hz)))
  rw [Scales.spacing_zero_mul_div_spacing] at key
  have h₁ := hF.gradIncrement_le x z γ (hx x hx₀) (hx z hz) hγ (hz.trans hr)
  have h₂ : 64 * t ^ 2 ≤ t := by nlinarith
  have hρ : (d1 x z : ℝ) / S.L ^ n ≤ ((d1 x z : ℝ) / S.L ^ n) ^ β :=
    Real.self_le_rpow_of_le_one (by positivity)
      ((div_le_one (by positivity)).2 (by exact_mod_cast hz.trans hr)) hβ₁
  have h₃ := mul_le_mul h₂ hρ (by positivity) ht₀
  linarith

/-- **The form `𝔞` of a box** (Core, `eq:box-frame-field`, `eq:box-frame-holder`), with the
background field `U^v`, if the two forms `Y = 𝔶₃` and `B = 𝐒₀` have the bound `q` with the
background field `U`. -/
theorem isUnitBoundAt_frameForm (hF : IsBoxFrame S G n β t Λ U v A) (hU : IsGField G U)
    (hv : ∀ x, v x ∈ G.carrier) (hr : r ≤ S.L ^ n) (hβ₁ : β ≤ 1)
    (hx : ∀ p, d1 x p ≤ r → IsInnerSite Λ p) (hY : IsUnitBoundAt S U Y n r β x q q)
    (hB : IsUnitBoundAt S U B n r β x q q) (hq : q + t ≤ 1 / 2048) :
    IsUnitBoundAt S (U.gauge v) (frameForm S v Y B A) n r β x (8 * (q + t)) (1200 * (q + t)) := by
  have h₀ : S.spacing 0 ≤ S.spacing n := S.spacing_monotone n.zero_le
  have hL₀ : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  have hq₀ := hY.nonneg
  have ht₀ : 0 ≤ t := (unitNorm_nonneg (S.spacing_pos n).le).trans
    (hF.unitNorm_le x (hx x (by simp [d1_self])))
  refine ⟨fun p hp ↦ ?_, fun z γ hγ hz ↦ ?_⟩
  · have h₁ := hY.unitNorm_le p hp
    have h₂ := hB.unitNorm_le p hp
    exact (unitNorm_frameForm_le hU hv h₀ (fun μ ↦ hF.gauge_eq (μ, p) (hx p hp μ).1)
      (hF.unitNorm_le p (hx p hp)) (by linarith)).trans (by linarith)
  · refine (sq_mul_gradIncrement_frameForm_le hU hv h₀ hγ
      (fun p hp μ ↦ hF.gauge_eq (μ, p) (hx p (hp.trans hz) μ).1)
      (fun p hp ↦ hF.unitNorm_le p (hx p (hp.trans hz))) (m := 2 * (q + t)) (fun p hp ↦ by
        linarith [hY.unitNorm_le p (hp.trans hz), hB.unitNorm_le p (hp.trans hz)]) (by linarith)
      ((S.spacing_zero_mul_div_spacing _ n).trans_le (Real.self_le_rpow_of_le_one (by positivity)
        ((div_le_one (by positivity)).2 (by exact_mod_cast hz.trans hr)) hβ₁))
      (hY.gradIncrement_le z γ hγ hz) (hB.gradIncrement_le z γ hγ hz)
      (hF.gradIncrement_le x z γ (hx x (by simp [d1_self])) (hx z hz) hγ (hz.trans hr))).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end IsBoxFrame

end CoreLean.WilsonLoop

end
