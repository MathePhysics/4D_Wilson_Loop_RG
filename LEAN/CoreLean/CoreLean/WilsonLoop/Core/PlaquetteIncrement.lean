module

public import CoreLean.WilsonLoop.Core.PlaquetteActionExpansion
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.Commutator
public import CoreLean.WilsonLoop.GaugeGroup.LieComplexify

/-!
# The change of the action of one plaquette under a move by a regular form

Let `U` be a gauge field on a lattice of spacing `a` whose plaquette `p = p_{μν}(x)` is close to the
identity, `|U(∂p) - 1| ≤ ϱ (a/t)²`, and let `ξ` be a `𝔤`-valued form of the size `ϱ` in the unit
`t ≥ a` at `p`: `t‖ξ‖ ≤ ϱ` at the bonds of `p` and `t²‖∇_U ξ‖ ≤ ϱ` for the two differences which
form `(D_U ξ)(p)`.  The change of the term of `p` in the action, when `U` is moved to `e^{iaξ}U`, is

`a(e^{iaξ}U(∂p)) - a(U(∂p)) = ½ a⁴ |𝔎(p)|² + a⁴ tr (𝔎(p) F(U)(p)) + O(ϱ³ (a/t)⁵)`,

with the `2`-form `𝔎(p) = (D_U ξ)(p) + i [ξ_μ(x), ξ_ν(x)]` (Supplement, `eq:plaquette-increment`).

## Main definitions

* `CoreLean.WilsonLoop.incrementForm`: the `2`-form `𝔎` of Supplement, `eq:plaquette-increment`.
* `CoreLean.WilsonLoop.incrementFactor`: the product `E₂₁` of the four exponentials, with
  `tr (e^{iaξ}U)(∂p) = tr (U(∂p) E₂₁)`.

## Main statements

* `CoreLean.WilsonLoop.re_ntr_sub_re_ntr_mul_eq`: the exact identity
  `Re tr P - Re tr (P E) = ½ |E - 1|² - Re tr ((E - 1)(P - 1))` for unitary `E`.
* `CoreLean.WilsonLoop.fourExponents_secondOrder_eq`, `CoreLean.WilsonLoop.norm_fourExponents_le`,
  `CoreLean.WilsonLoop.norm_fourExponents_remainder_le`: the algebra and the sizes of the four
  exponents of `E₂₁`.
* `CoreLean.WilsonLoop.norm_exp_four_sub_le`, `CoreLean.WilsonLoop.norm_incrementFactor_sub_le`:
  `E₂₁ - 1 = i a² 𝔎(p) + ρ` with `‖ρ‖ ≤ C ϱ² (a/t)³` (Core, `eq:four-exponentials`).
* `CoreLean.WilsonLoop.actionTerm_expMul_sub_eq`: the change of one plaquette as an exact identity;
  the pairing of `i a² 𝔎` with `Re U(∂p) - 1` vanishes (`re_ntr_smul_mul_sub_one_eq`).
* `CoreLean.WilsonLoop.IsPlaquetteFormBound.sq_mul_norm_incrementForm_le`: `t² ‖𝔎(p)‖ ≤ 4ϱ`.
* `CoreLean.WilsonLoop.exists_norm_actionTerm_expMul_sub_le`: Supplement, `eq:plaquette-increment`.

## Implementation notes

The error is one power of `a/t` better than that of the second-order expansion
`norm_actionTerm_expMul_sub_le` of `Core/PlaquetteActionExpansion.lean`, because the second-order
terms are kept exactly: the term with the commutators is the commutator `i[ξ_μ(x), ξ_ν(x)]` of `𝔎`,
and the term linear in the plaquette is the pairing with the curvature, `tr (𝔎 Im U(∂p)) =
a² tr (𝔎 F(U)(p))` for `𝔎 ∈ 𝔤` (the proof of Core, `lem:hessian`(i)).  This is what the sum over the
`(s t/a)⁴` plaquettes of a cube in the proof of Supplement, `lem:artefact-increment`, needs.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`), the proof of `lem:artefact-increment`, "The change of one
  plaquette", `eq:plaquette-increment`.
* Core (`BALABAN_CORE.tex`), `lem:product-plaquette`, `eq:four-exponentials`, `lem:action`(i),
  `lem:hessian`(i), `lem:norms`.
-/

@[expose] public section

open Matrix NormedSpace Complex
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N n : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Identities and bounds of matrices -/

/-- **The change of the action of a unitary matrix under a unitary factor** (Supplement, the proof
of `lem:artefact-increment`, by the cyclicity of the trace and Core, `lem:action`(i)): for a
matrix `P` and a unitary `E`, `Re tr P - Re tr (P E) = ½ |E - 1|² - Re tr ((E - 1)(P - 1))`. -/
theorem re_ntr_sub_re_ntr_mul_eq [NeZero N] {P E : Mat} (hE : E ∈ unitaryGroup (Fin N) ℂ) :
    (ntr P).re - (ntr (P * E)).re = 1 / 2 * hs (E - 1) ^ 2 - (ntr ((E - 1) * (P - 1))).re := by
  have hE' := plaquette_norm (NeZero.pos N) E hE
  have h : ntr (P * E) = ntr P + (ntr E - 1) + ntr ((E - 1) * (P - 1)) := by
    rw [ntr_mul_comm, show E * P = P + (E - 1) + (E - 1) * (P - 1) by noncomm_ring, ntr_add',
      ntr_add', ntr_sub, ntr_one]
  rw [h, add_re, add_re, sub_re, one_re]
  linarith

/-- `W - 1 = i Im W + (Re W - 1)` (`eq:real-imaginary`). -/
theorem val_sub_one_eq (W : GLN) : (W : Mat) - 1 = I • imW W + (reW W - 1) := by
  rw [imW, reW, smul_smul, show I * (1 / (2 * I)) = 1 / 2 by field_simp]
  module

/-- The reverse triangle inequality of the Hilbert–Schmidt norm: `|hs X - hs Y| ≤ hs (X - Y)`. -/
theorem abs_hs_sub_hs_le (X Y : Mat) : |hs X - hs Y| ≤ hs (X - Y) := by
  have h₁ := hs_add_le (X - Y) Y
  have h₂ := hs_add_le (Y - X) X
  rw [sub_add_cancel] at h₁
  rw [sub_add_cancel, SupportCont.hs_sub_comm] at h₂
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- The difference of the squares of the Hilbert–Schmidt norms:
`|hs X² - hs Y²| ≤ hs (X - Y) (hs X + hs Y)`. -/
theorem abs_hs_sq_sub_hs_sq_le (X Y : Mat) :
    |hs X ^ 2 - hs Y ^ 2| ≤ hs (X - Y) * (hs X + hs Y) := by
  have h0 : 0 ≤ hs X + hs Y := add_nonneg (hs_nonneg _) (hs_nonneg _)
  rw [sq_sub_sq, abs_mul, abs_of_nonneg h0, mul_comm (hs X + hs Y)]
  exact mul_le_mul_of_nonneg_right (abs_hs_sub_hs_le X Y) h0

/-! ### The product of the four exponentials -/

/-- A bound in the unit `t` read at the spacing `a`: `a^k x ≤ ϱ (a/t)^k` from `t^k x ≤ ϱ`. -/
theorem pow_mul_le_mul_div_pow {a t x ρ : ℝ} (k : ℕ) (ha : 0 ≤ a) (ht : 0 < t)
    (hx : t ^ k * x ≤ ρ) : a ^ k * x ≤ ρ * (a / t) ^ k := by
  calc a ^ k * x = (a / t) ^ k * (t ^ k * x) := by
        rw [← mul_assoc, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ ht.ne')]
    _ ≤ (a / t) ^ k * ρ := mul_le_mul_of_nonneg_left hx (by positivity)
    _ = ρ * (a / t) ^ k := mul_comm _ _

/-- **The second-order part of the four exponentials of `E₂₁`** (Supplement, the proof of
`lem:artefact-increment`): for the exponents `-a(h + ad')`, `-ah'`, `ah`, `a(h' + ad)`, whose sum is
`a²(d - d')` and the sum of whose six commutators is
`2a²[h, h'] - a³([d', h] + [h', d]) - a⁴[d', d]`,
the second-order expansion of Core, `eq:four-exponentials`, is
`1 + i a² ((d - d') + i[h, h']) - ½ (a²(d - d'))² + ½ a³ ([d', h] + [h', d]) + ½ a⁴ [d', d]`. -/
theorem fourExponents_secondOrder_eq {a : ℂ} {h h' d d' Y₁ Y₂ Y₃ Y₄ : Mat}
    (h₁ : Y₁ = a • (-h - a • d')) (h₂ : Y₂ = a • -h') (h₃ : Y₃ = a • h)
    (h₄ : Y₄ = a • (h' + a • d)) :
    1 + I • (Y₁ + Y₂ + Y₃ + Y₄) - (2 : ℂ)⁻¹ • (Y₁ + Y₂ + Y₃ + Y₄) ^ 2 -
        (2 : ℂ)⁻¹ • ((Y₁ * Y₂ - Y₂ * Y₁) + (Y₁ * Y₃ - Y₃ * Y₁) + (Y₁ * Y₄ - Y₄ * Y₁) +
          (Y₂ * Y₃ - Y₃ * Y₂) + (Y₂ * Y₄ - Y₄ * Y₂) + (Y₃ * Y₄ - Y₄ * Y₃)) =
      1 + I • (a ^ 2 • ((d - d') + I • (h * h' - h' * h))) - (2 : ℂ)⁻¹ • (a ^ 2 • (d - d')) ^ 2 +
        (a ^ 3 / 2) • ((d' * h - h * d') + (h' * d - d * h')) +
        (a ^ 4 / 2) • (d' * d - d * d') := by
  have hS : Y₁ + Y₂ + Y₃ + Y₄ = a ^ 2 • (d - d') := by
    simp only [h₁, h₂, h₃, h₄, smul_add, smul_sub, smul_neg, smul_smul]
    module
  have hC : (Y₁ * Y₂ - Y₂ * Y₁) + (Y₁ * Y₃ - Y₃ * Y₁) + (Y₁ * Y₄ - Y₄ * Y₁) +
      (Y₂ * Y₃ - Y₃ * Y₂) + (Y₂ * Y₄ - Y₄ * Y₂) + (Y₃ * Y₄ - Y₄ * Y₃) =
      (2 * a ^ 2) • (h * h' - h' * h) - a ^ 3 • ((d' * h - h * d') + (h' * d - d * h')) -
        a ^ 4 • (d' * d - d * d') := by
    simp only [h₁, h₂, h₃, h₄, smul_add, smul_sub, smul_neg, mul_add, add_mul, mul_sub, sub_mul,
      mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm, smul_smul]
    module
  have hI : I * (a ^ 2 * I) = -a ^ 2 := by
    rw [mul_comm, mul_assoc, I_mul_I]
    ring
  rw [hS, hC]
  simp only [smul_add, smul_sub, smul_smul, hI]
  module

/-- The sizes of the four exponents of `E₂₁`: for `t ‖h‖, t ‖h'‖ ≤ ϱ`, `t² ‖d‖, t² ‖d'‖ ≤ ϱ` and
`0 < a ≤ t`, the sum of their norms is at most `6 ϱ a/t`. -/
theorem norm_fourExponents_le {h h' d d' : Mat} {a t ρ : ℝ} (ha : 0 < a) (hat : a ≤ t)
    (hh : t * ‖h‖ ≤ ρ) (hh' : t * ‖h'‖ ≤ ρ) (hd : t ^ 2 * ‖d‖ ≤ ρ) (hd' : t ^ 2 * ‖d'‖ ≤ ρ) :
    ‖(a : ℂ) • (-h - (a : ℂ) • d')‖ + ‖(a : ℂ) • -h'‖ + ‖(a : ℂ) • h‖ +
        ‖(a : ℂ) • (h' + (a : ℂ) • d)‖ ≤ 6 * (ρ * (a / t)) := by
  have ht : 0 < t := ha.trans_le hat
  have hu0 : 0 ≤ a / t := (div_pos ha ht).le
  have hρ0 : 0 ≤ ρ := (mul_nonneg ht.le (norm_nonneg h)).trans hh
  have hna : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
  have e₁ : ‖(a : ℂ) • (-h - (a : ℂ) • d')‖ ≤ a * ‖h‖ + a ^ 2 * ‖d'‖ := by
    rw [norm_smul, hna]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) ha.le).trans_eq ?_
    rw [norm_neg, norm_smul, hna]
    ring
  have e₄ : ‖(a : ℂ) • (h' + (a : ℂ) • d)‖ ≤ a * ‖h'‖ + a ^ 2 * ‖d‖ := by
    rw [norm_smul, hna]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) ha.le).trans_eq ?_
    rw [norm_smul, hna]
    ring
  have e₂ : ‖(a : ℂ) • -h'‖ = a * ‖h'‖ := by rw [norm_smul, hna, norm_neg]
  have e₃ : ‖(a : ℂ) • h‖ = a * ‖h‖ := by rw [norm_smul, hna]
  have h₁ := pow_mul_le_mul_div_pow 1 ha.le ht (by simpa using hh)
  have h₁' := pow_mul_le_mul_div_pow 1 ha.le ht (by simpa using hh')
  have h₂ := pow_mul_le_mul_div_pow 2 ha.le ht hd
  have h₂' := pow_mul_le_mul_div_pow 2 ha.le ht hd'
  have hsq : ρ * (a / t) ^ 2 ≤ ρ * (a / t) := mul_le_mul_of_nonneg_left
    (pow_le_of_le_one hu0 ((div_le_one ht).2 hat) two_ne_zero) hρ0
  simp only [pow_one] at h₁ h₁'
  linarith

/-- The second-order terms of the four exponentials which are not in `i a² 𝔎`: for
`t ‖h‖, t ‖h'‖ ≤ ϱ`,
`t² ‖d‖, t² ‖d'‖ ≤ ϱ` and `0 < a ≤ t`,
`‖-½ (a²(d - d'))² + ½ a³ ([d', h] + [h', d]) + ½ a⁴ [d', d]‖ ≤ 5 ϱ² (a/t)³`. -/
theorem norm_fourExponents_remainder_le {h h' d d' : Mat} {a t ρ : ℝ} (ha : 0 < a) (hat : a ≤ t)
    (hh : t * ‖h‖ ≤ ρ) (hh' : t * ‖h'‖ ≤ ρ) (hd : t ^ 2 * ‖d‖ ≤ ρ) (hd' : t ^ 2 * ‖d'‖ ≤ ρ) :
    ‖-(2 : ℂ)⁻¹ • ((a : ℂ) ^ 2 • (d - d')) ^ 2 +
        ((a : ℂ) ^ 3 / 2) • ((d' * h - h * d') + (h' * d - d * h')) +
        ((a : ℂ) ^ 4 / 2) • (d' * d - d * d')‖ ≤ 5 * ρ ^ 2 * (a / t) ^ 3 := by
  have ht : 0 < t := ha.trans_le hat
  set u := a / t
  have hu0 : 0 ≤ u := (div_pos ha ht).le
  have hu1 : u ≤ 1 := (div_le_one ht).2 hat
  have hρ0 : 0 ≤ ρ := (mul_nonneg ht.le (norm_nonneg h)).trans hh
  have hna : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hα := pow_mul_le_mul_div_pow 1 ha.le ht (by simpa using hh)
  have hα' := pow_mul_le_mul_div_pow 1 ha.le ht (by simpa using hh')
  have hδ := pow_mul_le_mul_div_pow 2 ha.le ht hd
  have hδ' := pow_mul_le_mul_div_pow 2 ha.le ht hd'
  simp only [pow_one] at hα hα'
  have hu43 : u ^ 4 ≤ u ^ 3 := pow_le_pow_of_le_one hu0 hu1 (by norm_num)
  have hS : ‖-(2 : ℂ)⁻¹ • ((a : ℂ) ^ 2 • (d - d')) ^ 2‖ ≤ 2 * ρ ^ 2 * u ^ 3 := by
    have hS' : ‖(a : ℂ) ^ 2 • (d - d')‖ ≤ 2 * (ρ * u ^ 2) := by
      rw [norm_smul, norm_pow, hna]
      nlinarith [norm_sub_le d d', norm_nonneg (d - d')]
    rw [norm_smul, norm_neg, norm_inv, Complex.norm_ofNat]
    have := (norm_pow_le' _ two_pos).trans (pow_le_pow_left₀ (norm_nonneg _) hS' 2)
    nlinarith [sq_nonneg ρ]
  have hX₃ : ‖((a : ℂ) ^ 3 / 2) • ((d' * h - h * d') + (h' * d - d * h'))‖ ≤ 2 * ρ ^ 2 * u ^ 3 := by
    rw [norm_smul, norm_div, norm_pow, hna, Complex.norm_ofNat]
    have := (norm_add_le _ _).trans (add_le_add (norm_commutator_le d' h) (norm_commutator_le h' d))
    calc _ ≤ a ^ 3 / 2 * (2 * (‖d'‖ * ‖h‖) + 2 * (‖h'‖ * ‖d‖)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = a ^ 2 * ‖d'‖ * (a * ‖h‖) + a * ‖h'‖ * (a ^ 2 * ‖d‖) := by ring
      _ ≤ ρ * u ^ 2 * (ρ * u) + ρ * u * (ρ * u ^ 2) := by gcongr
      _ = _ := by ring
  have hX₄ : ‖((a : ℂ) ^ 4 / 2) • (d' * d - d * d')‖ ≤ ρ ^ 2 * u ^ 3 := by
    rw [norm_smul, norm_div, norm_pow, hna, Complex.norm_ofNat]
    calc _ ≤ a ^ 4 / 2 * (2 * (‖d'‖ * ‖d‖)) :=
          mul_le_mul_of_nonneg_left (norm_commutator_le d' d) (by positivity)
      _ = a ^ 2 * ‖d'‖ * (a ^ 2 * ‖d‖) := by ring
      _ ≤ ρ * u ^ 2 * (ρ * u ^ 2) := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg ρ]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  linarith

/-- **The expansion of the product of the four exponentials** (Supplement, the proof of
`lem:artefact-increment`, by Core, `eq:four-exponentials`): for `t ‖h‖, t ‖h'‖ ≤ ϱ`,
`t² ‖d‖, t² ‖d'‖ ≤ ϱ`, `ϱ ≤ 1` and `0 < a ≤ t`, the product
`E = e^{-ia(h + ad')} e^{-iah'} e^{iah} e^{ia(h' + ad)}` is
`E = 1 + i a² ((d - d') + i[h, h']) + ρ` with `‖ρ‖ ≤ (216 e⁶ + 5) ϱ² (a/t)³`. -/
theorem norm_exp_four_sub_le {h h' d d' : Mat} {a t ρ : ℝ} (ha : 0 < a) (hat : a ≤ t)
    (hρ : ρ ≤ 1) (hh : t * ‖h‖ ≤ ρ) (hh' : t * ‖h'‖ ≤ ρ) (hd : t ^ 2 * ‖d‖ ≤ ρ)
    (hd' : t ^ 2 * ‖d'‖ ≤ ρ) :
    ‖exp (I • ((a : ℂ) • (-h - (a : ℂ) • d'))) * exp (I • ((a : ℂ) • -h')) *
        exp (I • ((a : ℂ) • h)) * exp (I • ((a : ℂ) • (h' + (a : ℂ) • d))) - 1 -
        I • ((a : ℂ) ^ 2 • ((d - d') + I • (h * h' - h' * h)))‖ ≤
      (216 * Real.exp 6 + 5) * ρ ^ 2 * (a / t) ^ 3 := by
  have hT := norm_four_exp_sub_le ((a : ℂ) • (-h - (a : ℂ) • d')) ((a : ℂ) • -h')
    ((a : ℂ) • h) ((a : ℂ) • (h' + (a : ℂ) • d))
  rw [fourExponents_secondOrder_eq rfl rfl rfl rfl] at hT
  have ht : 0 < t := ha.trans_le hat
  have hρ0 : 0 ≤ ρ := (mul_nonneg ht.le (norm_nonneg h)).trans hh
  have hu0 : 0 ≤ a / t := (div_pos ha ht).le
  have hY := norm_fourExponents_le ha hat hh hh' hd hd'
  -- the remainder of degree three of the four exponentials
  have hφ : phi3 (‖(a : ℂ) • (-h - (a : ℂ) • d')‖ + ‖(a : ℂ) • -h'‖ + ‖(a : ℂ) • h‖ +
      ‖(a : ℂ) • (h' + (a : ℂ) • d)‖) ≤ 216 * Real.exp 6 * ρ ^ 2 * (a / t) ^ 3 := by
    refine (phi3_le (by positivity)).trans ?_
    have hs6 := hY.trans (show 6 * (ρ * (a / t)) ≤ 6 by nlinarith [(div_le_one ht).2 hat])
    calc _ ≤ (6 * (ρ * (a / t))) ^ 3 * Real.exp 6 := by gcongr
      _ = 216 * Real.exp 6 * ρ ^ 2 * (a / t) ^ 3 * ρ := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hρ
  rw [sub_sub]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans <| (add_le_add (hT.trans hφ)
    (Eq.trans_le ?_ (norm_fourExponents_remainder_le ha hat hh hh' hd hd'))).trans_eq (by ring)
  congr 1
  module

/-! ### The form `𝔎` and the factor `E₂₁` -/

/-- **The `2`-form `𝔎`** of Supplement, `eq:plaquette-increment`:
`𝔎(p_{μν}(x)) = (D_U ξ)(p) + i [ξ_μ(x), ξ_ν(x)]`, at the spacing `a`. -/
def incrementForm (a : ℂ) (U : Config N n) (ξ : Form1 N n) : Form2 N n :=
  fun μ ν x ↦ D1 a U ξ μ ν x + I • (ξ μ x * ξ ν x - ξ ν x * ξ μ x)

theorem incrementForm_apply (a : ℂ) (U : Config N n) (ξ : Form1 N n) (μ ν : Fin 4) (x : Site n) :
    incrementForm a U ξ μ ν x = D1 a U ξ μ ν x + I • (ξ μ x * ξ ν x - ξ ν x * ξ μ x) :=
  rfl

/-- `𝔎` has its values in `𝔤`, for a gauge field with values in `G`, a `𝔤`-valued form and a real
spacing. -/
theorem incrementForm_mem_lie (hG : G.LieInput) (a : ℝ) {U : Config N n}
    (hU : LatticeKappa.IsGField G U) {ξ : Form1 N n} (hξ : ∀ κ y, ξ κ y ∈ G.lie) (μ ν : Fin 4)
    (x : Site n) : incrementForm (a : ℂ) U ξ μ ν x ∈ G.lie := by
  have hD (κ κ' : Fin 4) : Dfw (a : ℂ) U κ (ξ κ') x ∈ G.lie := by
    rw [Dfw, show (a : ℂ)⁻¹ = ((a⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    exact G.smul_mem_lie (hG.sub_mem (G.Ad_mem_lie (hU κ x) (hξ _ _)) (hξ _ _)) _
  exact hG.add_mem _ (hG.sub_mem (hD μ ν) (hD ν μ)) _ (hG.bracket_mem _ (hξ μ x) _ (hξ ν x))

/-- **The factor `E₂₁ = E₂ E₁`** of Supplement, the proof of `lem:artefact-increment`: the product
of the exponentials of `i a` times the four exponents `pexp` of Core, `eq:product-exponents`, in the
order `A₃, A₄, A₁, A₂`.  By `lem:product-plaquette`, `(e^{iaξ}U)(∂p) = E₁ U(∂p) E₂`
(`ntr_plaq_expMul_eq`). -/
def incrementFactor (a : ℂ) (U : Config N n) (ξ : Form1 N n) (μ ν : Fin 4) (x : Site n) : Mat :=
  exp (I • (a • pexp ξ U μ ν x 2)) * exp (I • (a • pexp ξ U μ ν x 3)) *
    exp (I • (a • pexp ξ U μ ν x 0)) * exp (I • (a • pexp ξ U μ ν x 1))

/-- **The plaquette of the moved field** (Core, `lem:product-plaquette`, and the cyclicity of the
trace): `tr (e^{iaξ}U)(∂p) = tr (U(∂p) E₂₁)`. -/
theorem ntr_plaq_expMul_eq [NeZero n] (a : ℂ) (U : Config N n) (ξ : Form1 N n) (μ ν : Fin 4)
    (x : Site n) :
    ntr ((plaq (expMul a ξ U) μ ν x : GLN) : Mat) =
      ntr ((plaq U μ ν x : Mat) * incrementFactor a U ξ μ ν x) := by
  have h := (plaq_expMul_smul a ξ U μ ν x 1).1
  simp only [one_smul] at h
  have e (B : Mat) : (I * a) • B = I • (a • B) := by rw [smul_smul]
  rw [h, e, e, e, e, show ∀ X₁ X₂ P X₃ X₄ : Mat,
    X₁ * X₂ * P * X₃ * X₄ = (X₁ * X₂) * (P * X₃ * X₄) from fun _ _ _ _ _ ↦ by noncomm_ring,
    ntr_mul_comm, incrementFactor]
  simp only [pexp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.mul_assoc]

/-- The four exponents of a gauge field with values in `G` and a `𝔤`-valued form lie in `𝔤`. -/
theorem pexp_mem_lie {U : Config N n} (hU : LatticeKappa.IsGField G U) {ξ : Form1 N n}
    (hξ : ∀ κ y, ξ κ y ∈ G.lie) (μ ν : Fin 4) (x : Site n) (k : Fin 4) :
    pexp ξ U μ ν x k ∈ G.lie := by
  fin_cases k <;> simp only [pexp, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  exacts [hξ _ _, G.Ad_mem_lie (hU _ _) (hξ _ _), G.Ad_mem_lie (hU _ _) (G.neg_mem_lie (hξ _ _)),
    G.neg_mem_lie (hξ _ _)]

/-- `E₂₁` is unitary, for a gauge field with values in `G`, a `𝔤`-valued form and a real
spacing. -/
theorem incrementFactor_mem_unitaryGroup (a : ℝ) {U : Config N n}
    (hU : LatticeKappa.IsGField G U) {ξ : Form1 N n} (hξ : ∀ κ y, ξ κ y ∈ G.lie) (μ ν : Fin 4)
    (x : Site n) : incrementFactor (a : ℂ) U ξ μ ν x ∈ unitaryGroup (Fin N) ℂ := by
  have he (k : Fin 4) : exp (I • ((a : ℂ) • pexp ξ U μ ν x k)) ∈ unitaryGroup (Fin N) ℂ := by
    rw [smul_smul, ← expU_val]
    exact G.unitary _ ((pexp_mem_lie hU hξ μ ν x k).2 a)
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ (he 2) (he 3)) (he 0)) (he 1)

/-- **The expansion of `E₂₁`** (Supplement, the proof of `lem:artefact-increment`, by Core,
`eq:four-exponentials`): for a form of the size `ϱ ≤ 1` in the unit `t ≥ a` at the plaquette,
`E₂₁ = 1 + i a² 𝔎(p) + ρ` with `‖ρ‖ ≤ (216 e⁶ + 5) ϱ² (a/t)³`. -/
theorem norm_incrementFactor_sub_le [NeZero n] {U : Config N n} {ξ : Form1 N n} {a t ρ : ℝ}
    {μ ν : Fin 4} {x : Site n} (ha : 0 < a) (hat : a ≤ t) (hρ : ρ ≤ 1)
    (hξ : IsPlaquetteFormBound U ξ a t ρ μ ν x) :
    ‖incrementFactor (a : ℂ) U ξ μ ν x - 1 -
        I • ((a : ℂ) ^ 2 • incrementForm (a : ℂ) U ξ μ ν x)‖ ≤
      (216 * Real.exp 6 + 5) * ρ ^ 2 * (a / t) ^ 3 := by
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have h₂ := productExponent_two (a : ℂ) ha' ξ U μ ν x
  have h₃ := productExponent_three (a : ℂ) ha' ξ U μ ν x
  have e : incrementFactor (a : ℂ) U ξ μ ν x =
      exp (I • ((a : ℂ) • (-ξ μ x - (a : ℂ) • Dfw (a : ℂ) U ν (ξ μ) x))) *
        exp (I • ((a : ℂ) • -ξ ν x)) * exp (I • ((a : ℂ) • ξ μ x)) *
        exp (I • ((a : ℂ) • (ξ ν x + (a : ℂ) • Dfw (a : ℂ) U μ (ξ ν) x))) := by
    rw [incrementFactor, ← h₂, ← h₃]
    rfl
  rw [e, incrementForm_apply]
  exact norm_exp_four_sub_le ha hat hρ hξ.fst hξ.fth hξ.dfst hξ.dsnd

/-- **The size of `𝔎`** (Supplement, the proof of `lem:artefact-increment`): for a form of the size
`ϱ ≤ 1` in the unit `t` at the plaquette, `t² ‖𝔎(p)‖ ≤ 4 ϱ`. -/
theorem IsPlaquetteFormBound.sq_mul_norm_incrementForm_le [NeZero n] {U : Config N n}
    {ξ : Form1 N n} {a t ρ : ℝ} {μ ν : Fin 4} {x : Site n}
    (hξ : IsPlaquetteFormBound U ξ a t ρ μ ν x) (ht : 0 ≤ t) (hρ : ρ ≤ 1) :
    t ^ 2 * ‖incrementForm (a : ℂ) U ξ μ ν x‖ ≤ 4 * ρ := by
  have hρ0 : 0 ≤ ρ := (mul_nonneg ht (norm_nonneg _)).trans hξ.fst
  have hc : t ^ 2 * ‖I • (ξ μ x * ξ ν x - ξ ν x * ξ μ x)‖ ≤ 2 * ρ := by
    rw [norm_smul, norm_I, one_mul]
    have h₁ := (norm_sub_le _ _).trans (add_le_add (norm_mul_le (ξ μ x) (ξ ν x))
      (norm_mul_le (ξ ν x) (ξ μ x)))
    have h₂ := mul_le_mul hξ.fst hξ.fth (by positivity) hρ0
    calc _ ≤ t ^ 2 * (‖ξ μ x‖ * ‖ξ ν x‖ + ‖ξ ν x‖ * ‖ξ μ x‖) := by gcongr
      _ = 2 * ((t * ‖ξ μ x‖) * (t * ‖ξ ν x‖)) := by ring
      _ ≤ 2 * (ρ * ρ) := by gcongr
      _ ≤ 2 * ρ := by nlinarith
  rw [incrementForm_apply]
  nlinarith [hξ.sq_mul_norm_D1_le, norm_add_le (D1 (a : ℂ) U ξ μ ν x)
    (I • (ξ μ x * ξ ν x - ξ ν x * ξ μ x)), sq_nonneg t]

/-! ### The change of one plaquette -/

/-- `a⁴ tr (Z F(U)(p)) = a² tr (Z Im U(∂p))` for `Z ∈ 𝔤^c` (the proof of Core, `lem:hessian`(i)). -/
theorem pow_four_mul_ntr_mul_curv [NeZero N] (hG : G.LieInput) {a : ℂ} (ha : a ≠ 0)
    (U : Config N n) {Z : Mat} (hZ : Z ∈ G.lieC) (μ ν : Fin 4) (x : Site n) :
    a ^ 4 * ntr (Z * curv a hG U μ ν x) = a ^ 2 * ntr (Z * imW (plaq U μ ν x)) := by
  rw [curv, Matrix.mul_smul, ntr_smul, ntr_mul_proj hG hZ]
  field_simp

/-- The pairing of `i a² 𝔎` with the plaquette: for unitary `P` and `K ∈ 𝔤`,
`Re tr (i a² K (P - 1)) = -a² tr (K Im P)`, a real number; the part `Re P - 1` drops out since
`K` and `Re P - 1` are Hermitian. -/
theorem re_ntr_smul_mul_sub_one_eq [NeZero N] {K : Mat} (hK : K ∈ G.lie) {P : GLN}
    (hP : (P : Mat) ∈ unitaryGroup (Fin N) ℂ) (a : ℝ) :
    (ntr (I • ((a : ℂ) ^ 2 • K) * ((P : Mat) - 1))).re = -(a ^ 2 * (ntr (K * imW P)).re) := by
  have hB : (reW P - 1).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_sub, reW_herm hP, conjTranspose_one]
  have e : ntr (I • ((a : ℂ) ^ 2 • K) * ((P : Mat) - 1)) =
      -((a : ℂ) ^ 2 * ntr (K * imW P)) + I * (a : ℂ) ^ 2 * ntr (K * (reW P - 1)) := by
    rw [val_sub_one_eq P]
    simp only [mul_add, smul_mul_assoc, mul_smul_comm, ntr_add', ntr_smul, smul_smul]
    ring_nf
    rw [I_sq]
    ring
  rw [e, add_re, neg_re, ← ofReal_pow, re_ofReal_mul, mul_assoc, I_mul_re, im_ofReal_mul,
    im_ntr_mul_of_isHermitian hK.1 hB]
  ring

/-- **The change of one plaquette, exactly** (Supplement, the proof of `lem:artefact-increment`):
with `E₂₁ = 1 + i a² 𝔎(p) + R`,
`a(e^{iaξ}U(∂p)) - a(U(∂p)) - ½ a⁴ |𝔎(p)|² - a⁴ tr (𝔎(p) F(U)(p))` is the real number
`½ |E₂₁ - 1|² - ½ a⁴ |𝔎(p)|² - Re tr (R (U(∂p) - 1))`: by the cyclicity of the trace, Core,
`lem:action`(i), and `tr (𝔎 Im U(∂p)) = a² tr (𝔎 F(U)(p))` for `𝔎 ∈ 𝔤`. -/
theorem actionTerm_expMul_sub_eq [NeZero N] [NeZero n] (hG : G.LieInput) {U : Config N n}
    (hU : LatticeKappa.IsGField G U) {ξ : Form1 N n} (hξ : ∀ κ y, ξ κ y ∈ G.lie) {a : ℝ}
    (ha : a ≠ 0) (μ ν : Fin 4) (x : Site n) :
    actionTerm (expMul (a : ℂ) ξ U) μ ν x - actionTerm U μ ν x -
        ((a ^ 4 / 2 * hs (incrementForm (a : ℂ) U ξ μ ν x) ^ 2 : ℝ) : ℂ) -
        (a : ℂ) ^ 4 * ntr (incrementForm (a : ℂ) U ξ μ ν x * curv (a : ℂ) hG U μ ν x) =
      ((1 / 2 * hs (incrementFactor (a : ℂ) U ξ μ ν x - 1) ^ 2 -
          a ^ 4 / 2 * hs (incrementForm (a : ℂ) U ξ μ ν x) ^ 2 -
          (ntr ((incrementFactor (a : ℂ) U ξ μ ν x - 1 -
            I • ((a : ℂ) ^ 2 • incrementForm (a : ℂ) U ξ μ ν x)) *
              ((plaq U μ ν x : Mat) - 1))).re : ℝ) : ℂ) := by
  set P := plaq U μ ν x
  set K := incrementForm (a : ℂ) U ξ μ ν x
  set E := incrementFactor (a : ℂ) U ξ μ ν x
  have hPu : (P : Mat) ∈ unitaryGroup (Fin N) ℂ := plaq_mem_unitary hU.gauge μ ν x
  have hW : LatticeKappa.IsGField G (expMul (a : ℂ) ξ U) := fun κ y ↦
    G.carrier.mul_mem ((hξ κ y).2 a) (hU κ y)
  have hK : K ∈ G.lie := incrementForm_mem_lie hG a hU hξ μ ν x
  have hz : ntr (K * imW P) = ((ntr (K * imW P)).re : ℂ) :=
    Complex.ext rfl (by simp [im_ntr_mul_of_isHermitian hK.1 (imW_herm hPu)])
  -- `Re tr ((E - 1)(P - 1)) = Re tr (R (P - 1)) - a² tr (K Im P)`
  have hEP : (ntr ((E - 1) * ((P : Mat) - 1))).re =
      (ntr ((E - 1 - I • ((a : ℂ) ^ 2 • K)) * ((P : Mat) - 1))).re -
        a ^ 2 * (ntr (K * imW P)).re := by
    have e : (E - 1) * ((P : Mat) - 1) = (E - 1 - I • ((a : ℂ) ^ 2 • K)) * ((P : Mat) - 1) +
        I • ((a : ℂ) ^ 2 • K) * ((P : Mat) - 1) := by rw [← add_mul, sub_add_cancel]
    rw [e, ntr_add', add_re, re_ntr_smul_mul_sub_one_eq hK hPu a]
    ring
  have h := re_ntr_sub_re_ntr_mul_eq (P := (P : Mat))
    (incrementFactor_mem_unitaryGroup a hU hξ μ ν x)
  rw [pow_four_mul_ntr_mul_curv hG (ofReal_ne_zero.2 ha) U (GaugeGroup.lie_subset_lieC hK), hz,
    actionTerm, actionTerm, ntr_reW_of_unitary _ (plaq_mem_unitary hW.gauge μ ν x),
    ntr_reW_of_unitary _ hPu, ntr_plaq_expMul_eq, ← ofReal_pow, ← ofReal_mul, ← ofReal_one,
    ← ofReal_sub, ← ofReal_sub, ← ofReal_sub, ← ofReal_sub, ← ofReal_sub, ofReal_inj, ofReal_pow]
  rw [hEP] at h
  linarith

/-- **The change of one plaquette** (Supplement, `eq:plaquette-increment`): there is a constant `C`,
depending on `N` only, with the following property.  Let `U` be a gauge field with values in `G` on
a lattice of spacing `0 < a ≤ t`, let `ξ` be a `𝔤`-valued form, let `ϱ ≤ 1`, and at the plaquette
`p = p_{μν}(x)` let `|U(∂p) - 1| ≤ ϱ (a/t)²` and `ξ` be of the size `ϱ` in the unit `t`
(`IsPlaquetteFormBound`).  Then
`|a(e^{iaξ}U(∂p)) - a(U(∂p)) - ½ a⁴ |𝔎(p)|² - a⁴ tr (𝔎(p) F(U)(p))| ≤ C ϱ³ (a/t)⁵`.
The source's form is a `1`-form on a set of bonds; a `𝔤`-valued form on all the bonds is no loss,
since only its values at the bonds of `p` enter. -/
theorem exists_norm_actionTerm_expMul_sub_le [NeZero N] (hG : G.LieInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} [NeZero n] {U : Config N n}, LatticeKappa.IsGField G U →
      ∀ {ξ : Form1 N n}, (∀ κ y, ξ κ y ∈ G.lie) → ∀ {a t ρ : ℝ}, 0 < a → a ≤ t → ρ ≤ 1 →
      ∀ {μ ν : Fin 4} {x : Site n}, hs (((plaq U μ ν x : GLN) : Mat) - 1) ≤ ρ * (a / t) ^ 2 →
      IsPlaquetteFormBound U ξ a t ρ μ ν x →
      ‖actionTerm (expMul (a : ℂ) ξ U) μ ν x - actionTerm U μ ν x -
          ((a ^ 4 / 2 * hs (incrementForm (a : ℂ) U ξ μ ν x) ^ 2 : ℝ) : ℂ) -
          (a : ℂ) ^ 4 * ntr (incrementForm (a : ℂ) U ξ μ ν x * curv (a : ℂ) hG U μ ν x)‖ ≤
        C * ρ ^ 3 * (a / t) ^ 5 := by
  set C₁ : ℝ := 216 * Real.exp 6 + 5
  have hC₁ : 0 < C₁ := by positivity
  refine ⟨C₁ / 2 * (8 + C₁) + C₁, by positivity, ?_⟩
  intro n _ U hU ξ hξ a t ρ ha hat hρ μ ν x hP hξs
  have hN := NeZero.pos N
  rw [actionTerm_expMul_sub_eq hG hU hξ ha.ne' μ ν x, norm_real, Real.norm_eq_abs]
  set K := incrementForm (a : ℂ) U ξ μ ν x
  set X : Mat := I • ((a : ℂ) ^ 2 • K)
  set R : Mat := incrementFactor (a : ℂ) U ξ μ ν x - 1 - X
  -- the sizes
  have ht : 0 < t := ha.trans_le hat
  set u := a / t with hu
  have hu0 : 0 < u := div_pos ha ht
  have hu1 : u ≤ 1 := (div_le_one ht).2 hat
  have hρ0 : 0 ≤ ρ := (mul_nonneg ht.le (norm_nonneg _)).trans hξs.fst
  have hR : hs R ≤ C₁ * ρ ^ 2 * u ^ 3 :=
    (hs_le_opNorm hN R).trans (norm_incrementFactor_sub_le ha hat hρ hξs)
  have hX : hs X = a ^ 2 * hs K := by
    rw [RegularAverages.hs_smul, RegularAverages.hs_smul, norm_I, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg ha.le, one_mul]
  have hXb : hs X ≤ 4 * ρ * u ^ 2 := by
    rw [hX]
    exact pow_mul_le_mul_div_pow 2 ha.le ht ((mul_le_mul_of_nonneg_left (hs_le_opNorm hN K)
      (sq_nonneg t)).trans (hξs.sq_mul_norm_incrementForm_le ht.le hρ))
  -- the square
  have h₁ : |1 / 2 * hs (incrementFactor (a : ℂ) U ξ μ ν x - 1) ^ 2 - a ^ 4 / 2 * hs K ^ 2| ≤
      C₁ / 2 * (8 + C₁) * ρ ^ 3 * u ^ 5 := by
    have e : incrementFactor (a : ℂ) U ξ μ ν x - 1 = X + R := by simp only [R]; abel
    have hsq : a ^ 4 / 2 * hs K ^ 2 = 1 / 2 * hs X ^ 2 := by rw [hX]; ring
    have hd := abs_hs_sq_sub_hs_sq_le (X + R) X
    rw [add_sub_cancel_left] at hd
    rw [hsq, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), e]
    have hA : hs (X + R) ≤ hs X + hs R := hs_add_le X R
    have h0 := hs_nonneg R
    have hu5 : u ^ 6 ≤ u ^ 5 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
    have hρ4 : ρ ^ 4 ≤ ρ ^ 3 := pow_le_pow_of_le_one hρ0 hρ (by norm_num)
    calc 1 / 2 * |hs (X + R) ^ 2 - hs X ^ 2| ≤ 1 / 2 * (hs R * (2 * hs X + hs R)) :=
          mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_left (by linarith) h0))
            (by norm_num)
      _ ≤ 1 / 2 * (C₁ * ρ ^ 2 * u ^ 3 * (2 * (4 * ρ * u ^ 2) + C₁ * ρ ^ 2 * u ^ 3)) := by
        have := hs_nonneg X
        gcongr
      _ = C₁ / 2 * (8 * ρ ^ 3 * u ^ 5 + C₁ * (ρ ^ 4 * u ^ 6)) := by ring
      _ ≤ C₁ / 2 * (8 * ρ ^ 3 * u ^ 5 + C₁ * (ρ ^ 3 * u ^ 5)) := by gcongr
      _ = _ := by ring
  -- the remainder against the plaquette
  have h₂ : |(ntr (R * ((plaq U μ ν x : Mat) - 1))).re| ≤ C₁ * ρ ^ 3 * u ^ 5 :=
    (abs_re_le_norm _).trans <| (norm_ntr_mul_le _ _).trans <|
      (mul_le_mul hR hP (hs_nonneg _) (by positivity)).trans_eq (by ring)
  have h₃ := abs_sub
    (1 / 2 * hs (incrementFactor (a : ℂ) U ξ μ ν x - 1) ^ 2 - a ^ 4 / 2 * hs K ^ 2)
    (ntr (R * ((plaq U μ ν x : Mat) - 1))).re
  linarith

end CoreLean.WilsonLoop
