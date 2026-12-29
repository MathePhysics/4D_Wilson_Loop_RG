module

public import CoreLean.WilsonLoop.Core.BoundaryTransport
public import CoreLean.WilsonLoop.Core.CauchyConstituents
public import CoreLean.WilsonLoop.Core.CellsOn
public import CoreLean.WilsonLoop.Core.CovariantLinearMaps
public import CoreLean.WilsonLoop.Core.ProductForm
public import CoreLean.WilsonLoop.Core.ReferenceFieldLemmas
public import CoreLean.WilsonLoop.Core.SiteCutoff

/-!
# The field in a box and its removal near the hole

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of `prop:second-configuration`, "The
gauge of the base in a box" and "The transformation, the field, and the function".  In a box
`Λ_X` the reference field is `U^v = e^{ia₀A}` for a transformation `v` with values in `G`, and the
configuration of the first link is `W₃ = e^{ia₀𝔶₃}e^{ia₀𝐒₀}U`.  So `W₃^v = e^{ia₀𝔞}` with
`e^{ia₀𝔞(b)} = e^{ia₀Ad_v 𝔶₃(b)}e^{ia₀Ad_v 𝐒₀(b)}e^{ia₀A(b)}`.  The form
`𝒜°(b) = -θ_∂(b_-) Ad_{v(b_-)}⁻¹𝔞(b)` of `eq:second-objects` removes this field near the hole:
`(e^{ia₀𝒜°}W₃)^v = e^{ia₀(1 - θ_∂)𝔞}`.

## Main definitions

* `frameForm`: the form `𝔞`.
* `innerForm`: the form `𝒜°` of `eq:second-objects`, zero outside the boxes.

## Main statements

* `gauge_eq_expU_frameForm`: `W₃^v = e^{ia₀𝔞}`, and `𝔞` has its values in `𝔤^c`;
  `gauge_eq_expU_frameForm_mul`: the same with a further factor on the right.
* `expU_movedForm`, `mul_norm_movedForm_le`, `eq_of_expU_I_smul_eq`: the form of a product at a
  bond, and a small field is determined by its exponential.
* `unitNorm_scaleForm_le_mul`: the norm of the product of a form with a function.
* `unitNorm_frameForm_le`: `eq:box-frame-field`; `sq_mul_gradIncrement_frameForm_le`:
  `eq:box-frame-holder`.
* `gauge_expMul_innerForm`: the identity of (iv), `(e^{ia₀𝒜°}W₃)^v = e^{ia₀(1 - θ_∂)𝔞}`.
* `innerForm_eq_zero`: `𝒜°` vanishes beyond `8M_c a_h` from the hole.
* `unitNorm_scaleForm_le`, `sq_mul_gradIncrement_scaleForm_le`: the bounds of the product of a form
  with a cut-off function in a smaller unit, with the ratio of the units as a factor.
* `unitNorm_innerForm_le`, `sq_mul_gradIncrement_innerForm_le`: the bounds of (i), in the unit `a_h`
  with the factor `a_h / a_n`.

## Implementation notes

A modulus `(|z - x|₁ / a)^β` enters the statements as a number `ω` which is at least the ratio
`|z - x|₁ / a`, as `(|z - x|₁ / a)^β` is for `|z - x|₁ ≤ a` and `0 ≤ β ≤ 1`.  The norms are read at
the sites which are not farther from `x` than `z`; the box contains them with their neighbours when
`x` is deep enough in it.

## References

* Core `prop:second-configuration`, (i) and (iv), `eq:box-frame-field`, `eq:box-frame-holder`,
  `eq:second-objects`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticePaths LatticeKappa

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : Scales} {G : GaugeGroup N} {U : Config N S.size}
  {v : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {Y B A c c' : Form1 N S.size} {a : ℝ} {x z : Site S.size}

/-! ### The form of a product at a bond -/

/-- `e^{ia₀𝔷} = e^{ia₀A}e^{ia₀A'}` for the form `𝔷` of a product, at a bond where the two fields are
small. -/
theorem expU_movedForm {A A' : Form1 N S.size} {μ : Fin 4} (hA : S.spacing 0 * ‖A μ x‖ < 1 / 4)
    (hA' : S.spacing 0 * ‖A' μ x‖ < 1 / 4) :
    expU ((Complex.I * (S.spacing 0 : ℂ)) • movedForm (S.spacing 0) A A' μ x) =
      expU ((Complex.I * (S.spacing 0 : ℂ)) • A μ x) *
        expU ((Complex.I * (S.spacing 0 : ℂ)) • A' μ x) :=
  expU_inv_smul_psi (S.spacing_pos 0) hA hA'

/-- **The form of a product at a bond is at most twice the sum of the two fields**, in a unit
`a ≥ a₀` in which they are small. -/
theorem mul_norm_movedForm_le (ha : S.spacing 0 ≤ a) {A A' : Form1 N S.size} {μ : Fin 4}
    {η η' : ℝ} (hA : a * ‖A μ x‖ ≤ η) (hA' : a * ‖A' μ x‖ ≤ η') (hη : η ≤ 1 / 256)
    (hη' : η' ≤ 1 / 256) : a * ‖movedForm (S.spacing 0) A A' μ x‖ ≤ 2 * (η + η') := by
  have h₀ := S.spacing_pos 0
  have ha' := h₀.trans_le ha
  have small {X : Mat} {ε : ℝ} (hX : a * ‖X‖ ≤ ε) : S.spacing 0 * ‖X‖ ≤ ε :=
    (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans hX
  have k₁ := norm_movedForm_sub_sub_le h₀ A A' (μ := μ) (x := x)
    ((small hA).trans (by linarith)) ((small hA').trans (by linarith))
  have k₂ : ‖movedForm (S.spacing 0) A A' μ x‖ ≤
      ‖movedForm (S.spacing 0) A A' μ x - A' μ x - A μ x‖ + ‖A' μ x‖ + ‖A μ x‖ := by
    refine le_trans (le_of_eq (congrArg norm ?_)) (norm_add₃_le
      (a := movedForm (S.spacing 0) A A' μ x - A' μ x - A μ x) (b := A' μ x) (c := A μ x))
    abel
  have k₃ : 64 * S.spacing 0 * ‖A' μ x‖ * ‖A μ x‖ ≤ ‖A μ x‖ := by
    have := mul_le_mul_of_nonneg_right ((small hA').trans hη') (norm_nonneg (A μ x))
    linarith [norm_nonneg (A μ x)]
  have k₄ := mul_le_mul_of_nonneg_left (k₂.trans (add_le_add_left (add_le_add_left
    (k₁.trans k₃) _) _)) ha'.le
  have : 0 ≤ a * ‖A' μ x‖ := by positivity
  linarith

/-- A small field is determined by its exponential: `X = Y` if `e^{iaX} = e^{iaY}` and
`a‖X‖, a‖Y‖ ≤ 1/2`. -/
theorem eq_of_expU_I_smul_eq (ha : 0 < a) {X Y : Mat} (hX : a * ‖X‖ ≤ 1 / 2)
    (hY : a * ‖Y‖ ≤ 1 / 2)
    (h : expU ((Complex.I * (a : ℂ)) • X) = expU ((Complex.I * (a : ℂ)) • Y)) : X = Y := by
  have key {M : Mat} (hM : a * ‖M‖ ≤ 1 / 2) :
      (-Complex.I) • LogM ((expU ((Complex.I * (a : ℂ)) • M) : GLN) : Mat) = (a : ℂ) • M := by
    rw [mul_smul]
    refine neg_I_smul_LogM_expU ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
    exact hM.trans_lt (by linarith [Real.log_two_gt_d9])
  exact smul_right_injective _ (Complex.ofReal_ne_zero.2 ha.ne')
    ((key hX).symm.trans ((congrArg (fun g : GLN ↦ (-Complex.I) • LogM (g : Mat)) h).trans
      (key hY)))

/-! ### The field in a box -/

/-- **The form `𝔞` of the field in a box** (Core, the proof of `prop:second-configuration`, "The
gauge of the base in a box"), from the forms `Y = 𝔶₃`, `B = 𝐒₀` and `A`:
`e^{ia₀𝔞(b)} = e^{ia₀Ad_{v(b_-)}Y(b)} e^{ia₀Ad_{v(b_-)}B(b)} e^{ia₀A(b)}`. -/
def frameForm (S : Scales) (v : Site S.size → GLN) (Y B A : Form1 N S.size) : Form1 N S.size :=
  movedForm (S.spacing 0) (AdF1 v Y) (movedForm (S.spacing 0) (AdF1 v B) A)

/-- **`W^v = e^{ia₀𝔞}V`** at a bond where `U^v = e^{ia₀A}V` and the three fields are small, for
`W = e^{ia₀Y}e^{ia₀B}U`; and `𝔞` has its values in `𝔤^c`.  The Core uses this with `V = 1` for `W₃`
in a box (`gauge_eq_expU_frameForm`), and with `V` a gauge field for the pair of the second
configuration in its frame (`lem:second-pair-frame`). -/
theorem gauge_eq_expU_frameForm_mul [NeZero N] (hG : G.LieInput) (hv : v x ∈ G.carrier) {ν : Fin 4}
    {V : GLN} (hUA : (U.gauge v) ν x = expU ((Complex.I * (S.spacing 0 : ℂ)) • A ν x) * V)
    (hY : Y ν x ∈ G.lieC) (hB : B ν x ∈ G.lieC) (hA : A ν x ∈ G.lieC)
    (sY : S.spacing 0 * ‖Y ν x‖ ≤ 1 / 256) (sB : S.spacing 0 * ‖B ν x‖ ≤ 1 / 256)
    (sA : S.spacing 0 * ‖A ν x‖ ≤ 1 / 256) :
    (expMul (S.spacing 0 : ℂ) Y (expMul (S.spacing 0 : ℂ) B U)).gauge v ν x =
        expU ((Complex.I * (S.spacing 0 : ℂ)) • frameForm S v Y B A ν x) * V ∧
      frameForm S v Y B A ν x ∈ G.lieC := by
  have h₀ := S.spacing_pos 0
  have nY : ‖AdF1 v Y ν x‖ = ‖Y ν x‖ := G.opNorm_Ad hv _
  have nB : ‖AdF1 v B ν x‖ = ‖B ν x‖ := G.opNorm_Ad hv _
  obtain ⟨e₁, m₁, k₁⟩ := RetainedSmallField.psi_bond hG h₀ (A := AdF1 v B ν x) (z := A ν x)
    (by rw [nB]; linarith) (by linarith) (GaugeGroup.Ad_mem_lieC_of_mem hv hB) hA
  have k₂ : S.spacing 0 * ‖movedForm (S.spacing 0) (AdF1 v B) A ν x‖ ≤ 1 / 32 := by
    have k₃ := norm_movedForm_sub_sub_le h₀ (AdF1 v B) A (μ := ν) (x := x) (by rw [nB]; linarith)
      (by linarith)
    have k₄ := norm_le_insert' (movedForm (S.spacing 0) (AdF1 v B) A ν x - A ν x) (AdF1 v B ν x)
    have k₅ := norm_le_insert' (movedForm (S.spacing 0) (AdF1 v B) A ν x) (A ν x)
    rw [nB] at k₃ k₄
    have k₆ := mul_le_mul_of_nonneg_right sA (norm_nonneg (B ν x))
    have := norm_nonneg (B ν x)
    nlinarith
  obtain ⟨e₂, m₂, -⟩ := RetainedSmallField.psi_bond hG h₀ (A := AdF1 v Y ν x)
    (z := movedForm (S.spacing 0) (AdF1 v B) A ν x) (by rw [nY]; linarith) k₂
    (GaugeGroup.Ad_mem_lieC_of_mem hv hY) m₁
  refine ⟨?_, m₂⟩
  rw [frameForm, movedForm_apply, e₂, movedForm_apply, e₁, mul_assoc, mul_assoc, ← hUA]
  simp only [Config.gauge, expMul, AdF1, ← Ad_smul, ← expU_conj]
  group

/-- **`W₃^v = e^{ia₀𝔞}`** at a bond where `U^v = e^{ia₀A}` and the three fields are small, for
`W₃ = e^{ia₀Y}e^{ia₀B}U`; and `𝔞` has its values in `𝔤^c`. -/
theorem gauge_eq_expU_frameForm [NeZero N] (hG : G.LieInput) (hv : v x ∈ G.carrier) {ν : Fin 4}
    (hUA : (U.gauge v) ν x = expU ((Complex.I * (S.spacing 0 : ℂ)) • A ν x))
    (hY : Y ν x ∈ G.lieC) (hB : B ν x ∈ G.lieC) (hA : A ν x ∈ G.lieC)
    (sY : S.spacing 0 * ‖Y ν x‖ ≤ 1 / 256) (sB : S.spacing 0 * ‖B ν x‖ ≤ 1 / 256)
    (sA : S.spacing 0 * ‖A ν x‖ ≤ 1 / 256) :
    (expMul (S.spacing 0 : ℂ) Y (expMul (S.spacing 0 : ℂ) B U)).gauge v ν x =
        expU ((Complex.I * (S.spacing 0 : ℂ)) • frameForm S v Y B A ν x) ∧
      frameForm S v Y B A ν x ∈ G.lieC := by
  simpa using gauge_eq_expU_frameForm_mul (V := 1) hG hv (by rw [hUA, mul_one]) hY hB hA sY sB sA

variable {m t : ℝ}

/-- The three factors of the box form in a common background `U` (Core, `eq:box-frame-field`
and `lem:second-pair-frame`(ii)). Two applications of `lem:product` cost a factor of four. -/
theorem unitNorm_frameForm_le_of_le (hU : IsGField G U) (ha : S.spacing 0 ≤ a)
    (h : unitNorm U (AdF1 v Y) a x + unitNorm U (AdF1 v B) a x + unitNorm U A a x ≤ m)
    (hm : m ≤ 1 / 1024) : unitNorm U (frameForm S v Y B A) a x ≤ 4 * m := by
  have ha' := (S.spacing_pos 0).le.trans ha
  have nY : 0 ≤ unitNorm U (AdF1 v Y) a x := unitNorm_nonneg ha'
  have nB : 0 ≤ unitNorm U (AdF1 v B) a x := unitNorm_nonneg ha'
  have nA : 0 ≤ unitNorm U A a x := unitNorm_nonneg ha'
  have k := unitNorm_movedForm_le hU ha (A := AdF1 v B) (A' := A) (x := x)
    (by linarith) (by linarith)
  exact (unitNorm_movedForm_le hU ha (A := AdF1 v Y)
    (A' := movedForm (S.spacing 0) (AdF1 v B) A) (x := x)
    (by linarith) (by linarith)).trans (by linarith)

/-- **`eq:box-frame-field`** (Core, the proof of `prop:second-configuration`): at a site where
`U^v = e^{ia₀A}` on the bonds which leave it, `N(𝔞; x) ≤ 4 (N(𝔶₃; x) + N(𝐒₀; x) + 2t)`, with the
gauge field `U^v` for `𝔞`, if `N(A; x) ≤ t` with the trivial gauge field. -/
theorem unitNorm_frameForm_le (hU : IsGField G U) (hv : ∀ x, v x ∈ G.carrier)
    (ha : S.spacing 0 ≤ a)
    (hUA : ∀ μ, (U.gauge v) μ x = expU ((Complex.I * (S.spacing 0 : ℂ)) • A μ x))
    (hA : unitNorm 1 A a x ≤ t)
    (hm : unitNorm U Y a x + unitNorm U B a x + 2 * t ≤ 1 / 1024) :
    unitNorm (U.gauge v) (frameForm S v Y B A) a x ≤
      4 * (unitNorm U Y a x + unitNorm U B a x + 2 * t) := by
  have ha' := (S.spacing_pos 0).trans_le ha
  have hV : IsGField G (U.gauge v) := Config.gauge_mem hU hv
  have nY : 0 ≤ unitNorm U Y a x := unitNorm_nonneg ha'.le
  have nB : 0 ≤ unitNorm U B a x := unitNorm_nonneg ha'.le
  have nA : 0 ≤ unitNorm 1 A a x := unitNorm_nonneg ha'.le
  have hu : (v x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := G.unitary _ (hv x)
  have k₁ := unitNorm_le_of_eq_expU G ha hUA hA (by linarith)
  refine unitNorm_frameForm_le_of_le hV ha ?_ hm
  rw [unitNorm_gauge a hu, unitNorm_gauge a hu]
  exact add_le_add le_rfl k₁

/-- **`eq:box-frame-holder`** (Core, the proof of `prop:second-configuration`): the first
differences of `𝔞`, with the gauge field `U^v`, have the modulus `ω` along the shortest paths, if
those of `𝔶₃` and `𝐒₀` with the gauge field `U`, and of `A` with the trivial gauge field, have it.
The bounds are read at the sites which are not farther from `x` than `z`. -/
theorem sq_mul_gradIncrement_frameForm_le (hU : IsGField G U) (hv : ∀ x, v x ∈ G.carrier)
    (ha : S.spacing 0 ≤ a) {γ : List (Bond S.size)} (hγ : IsShortest x z γ)
    (hUA : ∀ p, d1 x p ≤ d1 x z → ∀ μ,
      (U.gauge v) μ p = expU ((Complex.I * (S.spacing 0 : ℂ)) • A μ p))
    (hA : ∀ p, d1 x p ≤ d1 x z → unitNorm 1 A a p ≤ t)
    (hm : ∀ p, d1 x p ≤ d1 x z → unitNorm U Y a p + unitNorm U B a p + 2 * t ≤ m)
    (hm' : m ≤ 1 / 1024) {ω HY HB HA : ℝ} (hω : S.spacing 0 * d1 x z / a ≤ ω)
    (iY : a ^ 2 * gradIncrement U Y x z γ ≤ HY * ω)
    (iB : a ^ 2 * gradIncrement U B x z γ ≤ HB * ω)
    (iA : a ^ 2 * gradIncrement 1 A x z γ ≤ HA * ω) :
    a ^ 2 * gradIncrement (U.gauge v) (frameForm S v Y B A) x z γ ≤
      (400 * (HY + HB + HA) + 200 * m) * ω := by
  have h₀ := S.spacing_pos 0
  have ha' := h₀.trans_le ha
  have hV : IsGField G (U.gauge v) := Config.gauge_mem hU hv
  have hx₀ : d1 x x ≤ d1 x z := by simp [d1, cd_zero]
  have hu (p : Site S.size) : (v p : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := G.unitary _ (hv p)
  have ht₀ : 0 ≤ t := (unitNorm_nonneg ha'.le).trans (hA x hx₀)
  have nY (p : Site S.size) : 0 ≤ unitNorm U Y a p := unitNorm_nonneg ha'.le
  have nB (p : Site S.size) : 0 ≤ unitNorm U B a p := unitNorm_nonneg ha'.le
  have hm₀ : 0 ≤ m := by linarith [hm x hx₀, nY x, nB x]
  have eY (p : Site S.size) := unitNorm_gauge (U := U) (c := Y) a (hu p)
  have eB (p : Site S.size) := unitNorm_gauge (U := U) (c := B) a (hu p)
  have kA (p : Site S.size) (hp : d1 x p ≤ d1 x z) : unitNorm (U.gauge v) A a p ≤ 2 * t :=
    unitNorm_le_of_eq_expU G ha (hUA p hp) (hA p hp) (by linarith [hm p hp, nY p, nB p])
  -- the product of the last two factors
  have j₁ := sq_mul_gradIncrement_le_of_eq_expU hV ha (by linarith [hm x hx₀, nY x, nB x]) hγ hUA hA
  have j₂ := sq_mul_gradIncrement_movedForm_le hV ha (A := AdF1 v B) (A' := A) (m := m)
    (by linarith) hγ (fun p hp ↦ by linarith [hm p hp, nY p, eB p])
    (fun p hp ↦ by linarith [hm p hp, nY p, nB p, kA p hp])
  -- the product with the first factor
  have j₃ := sq_mul_gradIncrement_movedForm_le hV ha (A := AdF1 v Y)
    (A' := movedForm (S.spacing 0) (AdF1 v B) A) (m := 2 * m) (by linarith) hγ
    (fun p hp ↦ by linarith [hm p hp, nB p, eY p, nY p]) fun p hp ↦ by
      have := unitNorm_movedForm_le hV ha (A := AdF1 v B) (A' := A) (x := p)
        (by linarith [hm p hp, nY p, eB p]) (by linarith [hm p hp, nY p, nB p, kA p hp])
      linarith [hm p hp, nY p, eB p, kA p hp]
  rw [gradIncrement_gauge (hu x) hγ] at j₂ j₃
  set ρ := S.spacing 0 * d1 x z / a
  have hρ : 0 ≤ ρ := by positivity
  have hω₀ : 0 ≤ ω := hρ.trans hω
  have iY₀ : 0 ≤ HY * ω := (mul_nonneg (sq_nonneg a) gradIncrement_nonneg).trans iY
  have ht : t ^ 2 ≤ m ^ 2 / 4 := by
    have : 2 * t ≤ m := by linarith [hm x hx₀, nY x, nB x]
    nlinarith
  have q₁ : t ^ 2 * ρ ≤ m ^ 2 / 4 * ω := mul_le_mul ht hω hρ (by positivity)
  have q₂ : m ^ 2 * ρ ≤ m ^ 2 * ω := mul_le_mul_of_nonneg_left hω (sq_nonneg m)
  have q₃ : m ^ 2 * ω ≤ 1 / 1024 * m * ω :=
    mul_le_mul_of_nonneg_right (by nlinarith) hω₀
  have : 0 ≤ m * ω := by positivity
  rw [frameForm]
  linarith

/-! ### A field times the cut-off function -/

variable {θ φ : Site S.size → ℝ} {κ : ℝ} {eMc h : ℕ} {W : Finset (Site S.size)}
  {𝔞 : Form1 N S.size}

/-- The covariant differences of a product with a function. -/
theorem gradU_scaleForm (μ ν : Fin 4) :
    gradU (S.spacing 0 : ℂ) U (scaleForm (fun y ↦ (θ y : ℂ)) c) (μ, ν) x =
      (θ (x + unit _ μ) : ℂ) • gradU (S.spacing 0 : ℂ) U c (μ, ν) x +
        (((S.spacing 0)⁻¹ * (θ (x + unit _ μ) - θ x) : ℝ) : ℂ) • c ν x := by
  simp only [gradU, Dfw, scaleForm_apply, Ad_smul]
  push_cast
  module

/-- The differences of a cut-off function in a unit `a ≤ a_h`: `a‖∂φ‖ ≤ κ`. -/
theorem IsUnitCutoff.mul_abs_inv_mul_sub_le (H : IsUnitCutoff S h κ φ) (ha : a ≤ S.spacing h)
    (x : Site S.size) (μ : Fin 4) :
    a * |(S.spacing 0)⁻¹ * (φ (x + unit _ μ) - φ x)| ≤ κ := by
  have h₀ := S.spacing_pos 0
  refine (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans (le_trans (le_of_eq ?_)
    (H.diff_le x μ))
  rw [abs_mul, abs_of_pos (inv_pos.2 h₀), S.spacing_eq_pow_mul h, mul_assoc,
    mul_inv_cancel_left₀ h₀.ne']

/-- The differences of the cut-off function `θ_♭` in a unit `a ≤ a_h`: `a‖∂θ‖ ≤ 2`. -/
theorem IsSiteCutoff.mul_abs_inv_mul_sub_le {r₀ r₁ : ℕ} (H : IsSiteCutoff S h r₀ r₁ W θ)
    (ha : a ≤ S.spacing h) (x : Site S.size) (μ : Fin 4) :
    a * |(S.spacing 0)⁻¹ * (θ (x + unit _ μ) - θ x)| ≤ 2 :=
  H.isUnitCutoff.mul_abs_inv_mul_sub_le ha x μ

/-- **The norm of a product with a function `φ`**, `|φ| ≤ 1`: `N(φc; x) ≤ (1 + κ) N(c; x)`, if the
differences of `φ` at `x` are at most `κ` in the unit `a` of the norm. -/
theorem unitNorm_scaleForm_le_mul {φ : Site S.size → ℝ} {κ : ℝ} (ha : 0 ≤ a)
    (hφ : ∀ y, |φ y| ≤ 1) (hκ : ∀ μ, a * |(S.spacing 0)⁻¹ * (φ (x + unit _ μ) - φ x)| ≤ κ) :
    unitNorm U (scaleForm (fun y ↦ (φ y : ℂ)) c) a x ≤ (1 + κ) * unitNorm U c a x := by
  have hκ₀ : 0 ≤ κ := (mul_nonneg ha (abs_nonneg _)).trans (hκ 0)
  have hn (p : Site S.size) : ‖(φ p : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real]
    exact hφ p
  have n₁ : 0 ≤ a * ‖fun ν ↦ c ν x‖ := by positivity
  refine (unitNorm_le_add ha (p := a * ‖fun ν ↦ c ν x‖)
    (q := a ^ 2 * ‖fun i ↦ gradU (S.spacing 0 : ℂ) U c i x‖ + κ * (a * ‖fun ν ↦ c ν x‖))
    n₁ (by positivity) (fun ν ↦ ?_) fun ⟨μ, ν⟩ ↦ ?_).trans ?_
  · rw [scaleForm_apply, norm_smul]
    refine mul_le_mul_of_nonneg_left ?_ ha
    exact (mul_le_of_le_one_left (norm_nonneg _) (hn x)).trans (norm_le_pi_norm (fun ν ↦ c ν x) ν)
  · rw [gradU_scaleForm]
    calc _ ≤ a ^ 2 * (1 * ‖gradU (S.spacing 0 : ℂ) U c (μ, ν) x‖ +
          |(S.spacing 0)⁻¹ * (φ (x + unit _ μ) - φ x)| * ‖c ν x‖) := by
          refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_))
            (sq_nonneg _)
          · rw [norm_smul]
            exact mul_le_mul_of_nonneg_right (hn _) (norm_nonneg _)
          · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      _ = a ^ 2 * ‖gradU (S.spacing 0 : ℂ) U c (μ, ν) x‖ +
          (a * |(S.spacing 0)⁻¹ * (φ (x + unit _ μ) - φ x)|) * (a * ‖c ν x‖) := by ring
      _ ≤ _ := by
        gcongr
        · exact norm_le_pi_norm (fun i ↦ gradU (S.spacing 0 : ℂ) U c i x) (μ, ν)
        · exact hκ μ
        · exact norm_le_pi_norm (fun ν ↦ c ν x) ν
  · have n₂ : 0 ≤ κ * (a ^ 2 * ‖fun i ↦ gradU (S.spacing 0 : ℂ) U c i x‖) := by positivity
    unfold unitNorm
    linarith

/-- **The norm in a smaller unit** `a ≤ a'` is at most `a / a'` times the norm in the unit `a'`. -/
theorem unitNorm_le_div_mul {a' : ℝ} (ha : 0 ≤ a) (ha' : 0 < a') (h : a ≤ a') :
    unitNorm U c a x ≤ a / a' * unitNorm U c a' x := by
  have h₁ : a ^ 2 ≤ a / a' * a' ^ 2 := by
    rw [show a / a' * a' ^ 2 = a * a' by field_simp, sq]
    exact mul_le_mul_of_nonneg_left h ha
  calc _ ≤ a / a' * a' * ‖fun μ ↦ c μ x‖ +
        a / a' * a' ^ 2 * ‖fun i ↦ gradU (S.spacing 0 : ℂ) U c i x‖ := by
        rw [div_mul_cancel₀ _ ha'.ne']
        unfold unitNorm
        gcongr
    _ = _ := by unfold unitNorm; ring

/-- **The norm of `φ𝔞` in the unit `a_h`**, for a cut-off function `φ` in this unit (Core, the proof
of `prop:second-configuration`, the bound of `N(𝒜°; x)`, with `φ = θ_∂`):
`N ≤ (1 + κ) (a_h / a) m`, if `N(𝔞; x) ≤ m` in a unit `a ≥ a_h`. -/
theorem unitNorm_scaleForm_le (H : IsUnitCutoff S h κ φ) (ha : S.spacing h ≤ a)
    (hm : unitNorm U 𝔞 a x ≤ m) :
    unitNorm U (scaleForm (fun y ↦ (φ y : ℂ)) 𝔞) (S.spacing h) x ≤
      (1 + κ) * (S.spacing h / a * m) := by
  have hh := S.spacing_pos h
  have hκ := H.nonneg
  refine (unitNorm_scaleForm_le_mul hh.le
    (fun y ↦ abs_le.2 ⟨by linarith [(H.mem_Icc y).1], (H.mem_Icc y).2⟩)
      (H.mul_abs_inv_mul_sub_le le_rfl x)).trans ?_
  gcongr
  exact (unitNorm_le_div_mul hh.le (hh.trans_le ha) ha).trans
    (mul_le_mul_of_nonneg_left hm (div_nonneg hh.le (hh.le.trans ha)))

/-- **The first differences of `φ𝔞` along a shortest path, in the unit `a_h`**, for a cut-off
function `φ` in this unit (Core, the proof of `prop:second-configuration`, the bound of
`[𝒜°]_β(x)`, with `φ = θ_∂`): the four terms of the difference of `φ∇𝔞 + (∂φ)𝔞`. -/
theorem sq_mul_gradIncrement_scaleForm_le (hU : IsGField G U) (H : IsUnitCutoff S h κ φ)
    (ha : S.spacing h ≤ a) {γ : List (Bond S.size)} (hγ : IsShortest x z γ)
    (hm : ∀ p, d1 x p ≤ d1 x z → unitNorm U 𝔞 a p ≤ m) :
    S.spacing h ^ 2 * gradIncrement U (scaleForm (fun y ↦ (φ y : ℂ)) 𝔞) x z γ ≤
      S.spacing h / a * (a ^ 2 * gradIncrement U 𝔞 x z γ +
        3 * κ * m * (S.spacing 0 * d1 x z / S.spacing h)) := by
  have h₀ := S.spacing_pos 0
  have hh := S.spacing_pos h
  have ha' := hh.trans_le ha
  have hm₀ : 0 ≤ m := (unitNorm_nonneg ha'.le).trans (hm x (by simp [d1, cd_zero]))
  have hκ := H.nonneg
  have hr : S.spacing h / a ≤ 1 := (div_le_one ha').2 ha
  have hL : (0 : ℝ) < (S.L : ℝ) ^ h := pow_pos (by exact_mod_cast S.L_pos) h
  have hLh : S.spacing h = (S.L : ℝ) ^ h * S.spacing 0 := S.spacing_eq_pow_mul h
  have i₀ : 0 ≤ gradIncrement U 𝔞 x z γ := gradIncrement_nonneg
  have hx := hm x (by simp [d1, cd_zero])
  set ρ := S.spacing 0 * d1 x z / S.spacing h with hρ
  have hρ₀ : 0 ≤ ρ := by positivity
  have hdL : (d1 x z : ℝ) / (S.L : ℝ) ^ h = ρ := by
    rw [hρ, hLh]
    field_simp
  rw [← le_div_iff₀' (by positivity)]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ⟨μ, ν⟩ ↦ ?_
  -- the four terms
  have e : Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U (scaleForm (fun y ↦ (φ y : ℂ)) 𝔞) (μ, ν) z) -
      gradU (S.spacing 0 : ℂ) U (scaleForm (fun y ↦ (φ y : ℂ)) 𝔞) (μ, ν) x =
      (φ (z + unit _ μ) : ℂ) • (Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U 𝔞 (μ, ν) z) -
          gradU (S.spacing 0 : ℂ) U 𝔞 (μ, ν) x) +
        ((φ (z + unit _ μ) - φ (x + unit _ μ) : ℝ) : ℂ) •
          gradU (S.spacing 0 : ℂ) U 𝔞 (μ, ν) x +
        (((S.spacing 0)⁻¹ * (φ (z + unit _ μ) - φ z) : ℝ) : ℂ) •
          (Ad (U.hol γ) (𝔞 ν z) - 𝔞 ν x) +
        (((S.spacing 0)⁻¹ * ((φ (z + unit _ μ) - φ z) - (φ (x + unit _ μ) - φ x)) : ℝ) : ℂ) •
          𝔞 ν x := by
    rw [gradU_scaleForm, gradU_scaleForm]
    simp only [Ad_add, Ad_smul]
    push_cast
    module
  have t₁ : ‖(φ (z + unit _ μ) : ℂ) • (Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U 𝔞 (μ, ν) z) -
      gradU (S.spacing 0 : ℂ) U 𝔞 (μ, ν) x)‖ ≤ 1 * gradIncrement U 𝔞 x z γ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (H.mem_Icc _).1]
    exact mul_le_mul (H.mem_Icc _).2 (norm_le_pi_norm (fun i ↦ Ad (U.hol γ)
      (gradU (S.spacing 0 : ℂ) U 𝔞 i z) - gradU (S.spacing 0 : ℂ) U 𝔞 i x) (μ, ν))
      (norm_nonneg _) zero_le_one
  have t₂ : ‖((φ (z + unit _ μ) - φ (x + unit _ μ) : ℝ) : ℂ) •
      gradU (S.spacing 0 : ℂ) U 𝔞 (μ, ν) x‖ ≤ κ * ρ * (m / a ^ 2) := by
    rw [norm_smul, Complex.norm_real]
    refine mul_le_mul ?_ ((le_div_iff₀' (by positivity)).2
      ((sq_mul_norm_gradU_le_unitNorm ha'.le _).trans hx)) (norm_nonneg _) (by positivity)
    rw [← hdL, Real.norm_eq_abs, abs_sub_comm]
    refine (H.abs_sub_le (x + unit _ μ) (z + unit _ μ)).trans_eq ?_
    simp only [d1, Pi.add_apply, add_sub_add_right_eq_sub]
  have t₃ : ‖(((S.spacing 0)⁻¹ * (φ (z + unit _ μ) - φ z) : ℝ) : ℂ) •
      (Ad (U.hol γ) (𝔞 ν z) - 𝔞 ν x)‖ ≤
        κ * (S.spacing h)⁻¹ * (m * (S.spacing 0 * d1 x z / a) / a) := by
    rw [norm_smul, Complex.norm_real]
    exact mul_le_mul ((le_div_iff₀' hh).2 (H.mul_abs_inv_mul_sub_le le_rfl z μ))
      ((le_div_iff₀' ha').2 (mul_norm_transport_sub_le hU ha' hγ hm ν)) (norm_nonneg _)
      (by positivity)
  have t₄ : ‖(((S.spacing 0)⁻¹ * ((φ (z + unit _ μ) - φ z) - (φ (x + unit _ μ) - φ x)) : ℝ) : ℂ) •
      𝔞 ν x‖ ≤ (S.spacing 0)⁻¹ * (κ * (d1 x z / ((S.L : ℝ) ^ h) ^ 2)) * (m / a) := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 h₀),
      abs_sub_comm]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (H.abs_diff_sub_diff_le x z μ) (by positivity))
      ((le_div_iff₀' ha').2 ((mul_norm_le_unitNorm ha'.le ν).trans hx)) (norm_nonneg _)
      (by positivity)
  refine (congrArg norm e).trans_le ((norm_add₄_le.trans
    (add_le_add (add_le_add (add_le_add t₁ t₂) t₃) t₄)).trans ?_)
  rw [le_div_iff₀' (by positivity)]
  set s := S.spacing h / a with hs
  have hs₀ : 0 ≤ s := by positivity
  have hs₂ : s ^ 2 ≤ s := by nlinarith
  have q₁ : S.spacing h ^ 2 * gradIncrement U 𝔞 x z γ =
      s ^ 2 * (a ^ 2 * gradIncrement U 𝔞 x z γ) := by rw [hs]; field_simp
  have q₂ : S.spacing h ^ 2 * (κ * ρ * (m / a ^ 2)) = s ^ 2 * (κ * m * ρ) := by rw [hs]; field_simp
  have q₃ : S.spacing h ^ 2 * (κ * (S.spacing h)⁻¹ * (m * (S.spacing 0 * d1 x z / a) / a)) =
      s ^ 2 * (κ * m * ρ) := by rw [hs, hρ]; field_simp
  have q₄ : S.spacing h ^ 2 * ((S.spacing 0)⁻¹ * (κ * (d1 x z / ((S.L : ℝ) ^ h) ^ 2)) * (m / a)) =
      s * (κ * m * ρ) := by rw [hs, hρ, hLh]; field_simp
  have k₁ : s ^ 2 * (a ^ 2 * gradIncrement U 𝔞 x z γ) ≤ s * (a ^ 2 * gradIncrement U 𝔞 x z γ) :=
    mul_le_mul_of_nonneg_right hs₂ (by positivity)
  have k₂ : s ^ 2 * (κ * m * ρ) ≤ s * (κ * m * ρ) := mul_le_mul_of_nonneg_right hs₂ (by positivity)
  rw [mul_add, mul_add, mul_add, one_mul, q₁, q₂, q₃, q₄]
  linarith

/-! ### The form `𝒜°` -/

/-- **The form `𝒜°` of the second link** (Core, `eq:second-objects`):
`𝒜°(b) = -θ_∂(b_-) Ad_{v(b_-)}⁻¹𝔞(b)`.  The Core sets it zero outside the boxes, where `v` and `𝔞`
are not defined; here it is zero there because `θ_∂` is, the hole being deep in the boxes
(`innerForm_eq_zero`). -/
def innerForm (θ : Site S.size → ℝ) (v : Site S.size → GLN) (𝔞 : Form1 N S.size) :
    Form1 N S.size :=
  fun μ x ↦ -((θ x : ℂ) • Ad (v x)⁻¹ (𝔞 μ x))

/-- In the gauge `v` the form `𝒜°` is `-θ_∂𝔞`. -/
theorem AdF1_innerForm : AdF1 v (innerForm θ v 𝔞) = -scaleForm (fun y ↦ (θ y : ℂ)) 𝔞 := by
  funext μ x
  simp only [AdF1, innerForm, scaleForm_apply, Pi.neg_apply, ← neg_smul, Ad_smul, ← Ad_mul,
    mul_inv_cancel, Ad_one]

/-- **`𝒜°` vanishes** on the bonds whose first end is farther than `8M_c a_h` from the hole. -/
theorem innerForm_eq_zero (H : IsHoleCutoff S eMc h W θ)
    (hx : x ∉ siteNbhd W (8 * S.L ^ eMc * S.L ^ h)) (μ : Fin 4) : innerForm θ v 𝔞 μ x = 0 := by
  simp [innerForm, H.eq_zero x hx]

/-- `𝒜°` has its values in `𝔤^c` where `𝔞` has. -/
theorem innerForm_mem (hG : G.LieInput) (hv : v x ∈ G.carrier) {μ : Fin 4}
    (h𝔞 : 𝔞 μ x ∈ G.lieC) : innerForm θ v 𝔞 μ x ∈ G.lieC :=
  (G.lieCSubmodule hG).neg_mem ((G.lieCSubmodule hG).smul_mem _
    (GaugeGroup.Ad_mem_lieC_of_mem (G.carrier.inv_mem hv) h𝔞))

/-- **The identity of (iv)** (Core, `prop:second-configuration`, after `eq:second-objects`):
`(e^{ia₀𝒜°}W)^v = e^{ia₀(1 - θ_∂)𝔞}` at a bond where `W^v = e^{ia₀𝔞}`. -/
theorem gauge_expMul_innerForm {W : Config N S.size} {μ : Fin 4}
    (hW : W.gauge v μ x = expU ((Complex.I * (S.spacing 0 : ℂ)) • 𝔞 μ x)) :
    (expMul (S.spacing 0 : ℂ) (innerForm θ v 𝔞) W).gauge v μ x =
      expU ((Complex.I * (S.spacing 0 : ℂ)) • ((1 - θ x : ℝ) : ℂ) • 𝔞 μ x) := by
  have e : (expMul (S.spacing 0 : ℂ) (innerForm θ v 𝔞) W).gauge v μ x =
      expU ((Complex.I * (S.spacing 0 : ℂ)) • AdF1 v (innerForm θ v 𝔞) μ x) * W.gauge v μ x := by
    simp only [Config.gauge, expMul, AdF1, ← Ad_smul, ← expU_conj]
    group
  rw [e, hW, AdF1_innerForm, ← expU_add_of_commute]
  · congr 1
    simp only [Pi.neg_apply, scaleForm_apply]
    push_cast
    module
  · simp only [Pi.neg_apply, scaleForm_apply, smul_neg]
    exact ((((Commute.refl (𝔞 μ x)).smul_left _).smul_left _).smul_right _).neg_left

private theorem gradU_neg (i : Fin 4 × Fin 4) :
    gradU (S.spacing 0 : ℂ) U (-c) i x = -gradU (S.spacing 0 : ℂ) U c i x :=
  congrFun (congrFun (map_neg (gradULinearMap (S.spacing 0) U) c) i) x

/-- `N(-c; x) = N(c; x)`. -/
theorem unitNorm_neg : unitNorm U (-c) a x = unitNorm U c a x := by
  have h₁ : ‖fun μ ↦ (-c) μ x‖ = ‖fun μ ↦ c μ x‖ := Pi.norm_congr fun μ ↦ norm_neg (c μ x)
  have h₂ : ‖fun i ↦ gradU (S.spacing 0 : ℂ) U (-c) i x‖ =
      ‖fun i ↦ gradU (S.spacing 0 : ℂ) U c i x‖ :=
    Pi.norm_congr fun i ↦ by rw [gradU_neg, norm_neg]
  rw [unitNorm, h₁, h₂, unitNorm]

/-- The increments of the first differences of `-c` are those of `c`. -/
theorem gradIncrement_neg {γ : List (Bond S.size)} :
    gradIncrement U (-c) x z γ = gradIncrement U c x z γ :=
  Pi.norm_congr fun i ↦ by
    rw [gradU_neg, gradU_neg, ← norm_neg]
    congr 1
    simp only [Ad, mul_neg, neg_mul]
    abel

/-- **The bound of `N(𝒜°; x)`** (Core, `prop:second-configuration`(i)), in the unit `a_h` and with
the gauge field `U`: at most `(1 + κ) (a_h / a) m`, if `N(𝔞; x) ≤ m` in the unit `a` with the gauge
field `U^v`. -/
theorem unitNorm_innerForm_le (H : IsUnitCutoff S h κ θ) (ha : S.spacing h ≤ a)
    (hv : v x ∈ G.carrier) (hm : unitNorm (U.gauge v) 𝔞 a x ≤ m) :
    unitNorm U (innerForm θ v 𝔞) (S.spacing h) x ≤ (1 + κ) * (S.spacing h / a * m) := by
  refine Eq.trans_le ?_ (unitNorm_scaleForm_le H ha hm)
  rw [← unitNorm_gauge _ (G.unitary _ hv), AdF1_innerForm, unitNorm_neg]

/-- **The bound of `[𝒜°]_β(x)`** (Core, `prop:second-configuration`(i)), in the unit `a_h` and with
the gauge field `U`: the increments of the first differences of `𝒜°` along the shortest paths, from
those of `𝔞` in the unit `a` with the gauge field `U^v`. -/
theorem sq_mul_gradIncrement_innerForm_le (hU : IsGField G U) (hv : ∀ x, v x ∈ G.carrier)
    (H : IsUnitCutoff S h κ θ) (ha : S.spacing h ≤ a) {γ : List (Bond S.size)}
    (hγ : IsShortest x z γ) (hm : ∀ p, d1 x p ≤ d1 x z → unitNorm (U.gauge v) 𝔞 a p ≤ m) :
    S.spacing h ^ 2 * gradIncrement U (innerForm θ v 𝔞) x z γ ≤
      S.spacing h / a * (a ^ 2 * gradIncrement (U.gauge v) 𝔞 x z γ +
        3 * κ * m * (S.spacing 0 * d1 x z / S.spacing h)) := by
  refine Eq.trans_le ?_ (sq_mul_gradIncrement_scaleForm_le (Config.gauge_mem hU hv) H ha hγ hm)
  rw [← gradIncrement_gauge (G.unitary _ (hv x)) hγ, AdF1_innerForm, gradIncrement_neg]

end CoreLean.WilsonLoop

end
