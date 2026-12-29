module

public import CoreLean.SS2
public import CoreLean.WilsonLoop.Core.FieldSize
public import CoreLean.WilsonLoop.Core.LinearGauge
public import CoreLean.WilsonLoop.Core.MovedPairConfig
public import CoreLean.WilsonLoop.Core.TwistBounds
public import CoreLean.WilsonLoop.GaugeGroup.TwistFunction

@[expose] public section

/-!
# The field of a twisted pair

`lem:membership-twist`(i) (Core, `BALABAN_CORE.tex`). For a pair `𝐔 = e^{ia₀A'}U` and a `0`-form `λ` with values in `𝔤^c` let `s = e^{iλ}`.
At a bond `b = (x, x')`, `𝐔^s(b)𝐔(b)⁻¹ = e^{iλ(x)}e^{-iAd_{𝐔(b)}λ(x')}`; so `𝐔^s = e^{ia₀𝐀}𝐔` with

  `a₀𝐀(b) = Ψ(λ(x), -Ad_{𝐔(b)}λ(x')) = Φ(λ(x), δ(b))`,   `Φ(X, δ) = Ψ(X, -X + δ)`,   `δ(b) = λ(x) - Ad_{𝐔(b)}λ(x')`.

## Main results

* `norm_twistFun_le`, `norm_twistFun_sub_le`, `norm_twistFun_add_sub_le`: the bounds `eq:twist-function` of `Φ`. The first two follow from
  `eq:product-lipschitz` at `(X, -X)`; the third is the lemma of Schwarz in both arguments.
* `twistForm`, `gauge_twist_eq`: the form `𝐀` and the identity `𝐔^s = e^{ia₀𝐀}𝐔`.
* `twist_site_bounds`: at a site at which `λ` has the numbers `m` and `A'` the number `ρ ≤ 1/64` in the unit `a_i`, those of `𝐀` are at
  most `9m` and `33m`.
-/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField RetainedVariational PairConcrete LatticePaths RelativeAverage
  RegularAverages RetainedGauge

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The function `Φ` -/

/-- `Φ(X, δ) = Ψ(X, -X + δ)`. -/
def twistFun (X δ : Mat) : Mat := psi X (-X + δ)

theorem twistFun_zero (X : Mat) : twistFun X 0 = 0 := by rw [twistFun, add_zero, psi_neg_self]

theorem Ad_twistFun (W : GLN) (X δ : Mat) : Ad W (twistFun X δ) = twistFun (Ad W X) (Ad W δ) := by
  rw [twistFun, Ad_psi, twistFun, Ad_add, Ad_neg]

/-- `‖Φ(X, δ') - Φ(X, δ)‖ ≤ 3‖δ' - δ‖`. -/
theorem norm_twistFun_sub_le {X δ δ' : Mat} (hX : ‖X‖ ≤ 1 / 128) (hδ : ‖δ‖ ≤ 3 / 128) (hδ' : ‖δ'‖ ≤ 3 / 128) :
    ‖twistFun X δ' - twistFun X δ‖ ≤ 3 * ‖δ' - δ‖ := by
  have hb : ∀ {d : Mat}, ‖d‖ ≤ 3 / 128 → ‖-X + d‖ ≤ 1 / 32 := fun {d} hd =>
    (norm_add_le _ _).trans (by rw [norm_neg]; linarith only [hX, hd])
  have h := psi_lipschitz (X := X) (Y := -X + δ) (X' := X) (Y' := -X + δ') (hX.trans (by norm_num)) (hb hδ) (hX.trans (by norm_num)) (hb hδ')
  have e : (-X + δ') - (-X + δ) = δ' - δ := by abel
  rw [sub_self, norm_zero, mul_zero, zero_add, sub_zero, e] at h
  have h2 := mul_le_mul_of_nonneg_right hX (norm_nonneg (δ' - δ))
  have h3 : ‖twistFun X δ' - twistFun X δ‖ ≤ ‖psi X (-X + δ') - psi X (-X + δ) - (δ' - δ)‖ + ‖δ' - δ‖ := by
    have := norm_add_le (psi X (-X + δ') - psi X (-X + δ) - (δ' - δ)) (δ' - δ)
    rwa [sub_add_cancel] at this
  linarith only [h, h2, h3]

/-- `‖Φ(X, δ)‖ ≤ 3‖δ‖`. -/
theorem norm_twistFun_le {X δ : Mat} (hX : ‖X‖ ≤ 1 / 128) (hδ : ‖δ‖ ≤ 3 / 128) : ‖twistFun X δ‖ ≤ 3 * ‖δ‖ := by
  have h := norm_twistFun_sub_le hX (δ := 0) (by rw [norm_zero]; norm_num) hδ
  rwa [twistFun_zero, sub_zero, sub_zero] at h

theorem differentiableAt_twistFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → Mat} {e : E}
    (hf : DifferentiableAt ℂ f e) (hg : DifferentiableAt ℂ g e) (h1 : ‖f e‖ ≤ 1 / 16) (h2 : ‖-f e + g e‖ ≤ 1 / 16) :
    DifferentiableAt ℂ (fun e => twistFun (f e) (g e)) e :=
  differentiableAt_psi hf (hf.neg.add hg) ((add_le_add h1 h2).trans (by norm_num))

/-- `‖Φ(X + w, δ) - Φ(X, δ)‖ ≤ 2^{10}‖w‖‖δ‖`: the difference is holomorphic and vanishes for `w = 0` and for `δ = 0`. -/
theorem norm_twistFun_add_sub_le {X w δ : Mat} (hX : ‖X‖ ≤ 1 / 128) (hw : ‖w‖ < 1 / 64) (hδ : ‖δ‖ < 5 / 128) :
    ‖twistFun (X + w) δ - twistFun X δ‖ ≤ 2 ^ 10 * ‖w‖ * ‖δ‖ := by
  have b : ∀ p : Mat × Mat, p.1 ∈ Metric.ball (0 : Mat) (1 / 64) → p.2 ∈ Metric.ball (0 : Mat) (5 / 128) →
      (‖X + p.1‖ ≤ 1 / 16 ∧ ‖-(X + p.1) + p.2‖ ≤ 1 / 16) ∧ ‖X‖ ≤ 1 / 16 ∧ ‖-X + p.2‖ ≤ 1 / 16 := fun p h1 h2 => by
    have p1 := (mem_ball_zero_iff.1 h1).le
    have p2 := (mem_ball_zero_iff.1 h2).le
    have q1 : ‖X + p.1‖ ≤ 3 / 128 := (norm_add_le _ _).trans (by linarith only [hX, p1])
    exact ⟨⟨q1.trans (by norm_num), (norm_add_le _ _).trans (by rw [norm_neg]; linarith only [q1, p2])⟩, hX.trans (by norm_num),
      (norm_add_le _ _).trans (by rw [norm_neg]; linarith only [hX, p2])⟩
  obtain ⟨h1, -, -⟩ := holomorphic_estimates (X := Mat) (Y := Mat) (Z := Mat) (f := fun p => twistFun (X + p.1) p.2 - twistFun X p.2)
    (r₁ := 1 / 64) (r₂ := 5 / 128) (M := 1 / 2) (by norm_num) (by norm_num)
    (fun p hp => by
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := b p hp.1 hp.2
      exact ((differentiableAt_twistFun ((differentiableAt_const X).add differentiableAt_fst) differentiableAt_snd a1 a2).sub
        (differentiableAt_twistFun (differentiableAt_const _) differentiableAt_snd a3 a4)).differentiableWithinAt)
    (fun x hx y hy => by
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := b (x, y) hx hy
      exact (norm_sub_le_of_le (norm_psi_le a1 a2) (norm_psi_le a3 a4)).trans (by norm_num))
  refine (h1 (fun x => by simp only [twistFun_zero, sub_self]) (fun y => by simp only [add_zero, sub_self]) w (mem_ball_zero_iff.2 hw) δ
    (mem_ball_zero_iff.2 hδ)).trans ?_
  have h2 := mul_nonneg (norm_nonneg w) (norm_nonneg δ)
  have h3 : 1 / 2 * ‖w‖ * ‖δ‖ / (1 / 64 * (5 / 128)) = 4096 / 5 * (‖w‖ * ‖δ‖) := by ring
  refine h3.le.trans ?_
  linarith only [h2]

/-! ### The field of a twist -/

section Field

variable {S : SeqDom} {G : GaugeGroup N}

local notation "Fine" => Site (SequenceAverages.N0 S)

/-- The gauge transformation `s = e^{iλ}`. -/
def twistGauge (l : Form0 N (SequenceAverages.N0 S)) : Fine → GLN := fun x => expU (Complex.I • l x)

/-- **The form `𝐀`** with `𝐔^s = e^{ia₀𝐀}𝐔`. -/
def twistForm (Ub : Config N (SequenceAverages.N0 S)) (l : Form0 N (SequenceAverages.N0 S)) : Form1 N (SequenceAverages.N0 S) :=
  fun μ x => (aC S)⁻¹ • psi (l x) (-Ad (Ub μ x) (l (x + unit _ μ)))

omit [NeZero N] in
lemma aC_smul_twistForm (Ub : Config N (SequenceAverages.N0 S)) (l : Form0 N (SequenceAverages.N0 S)) (μ : Fin 4) (x : Fine) :
    aC S • twistForm Ub l μ x = twistFun (l x) (l x - Ad (Ub μ x) (l (x + unit _ μ))) := by
  rw [twistForm, smul_inv_smul₀ (Complex.ofReal_ne_zero.2 (a0_pos S).ne'), twistFun]
  congr 1; abel

/-- **`𝐔^s = e^{ia₀𝐀}𝐔`** at a bond at whose ends `λ` is small. -/
theorem gauge_twist_eq (Ub : Config N (SequenceAverages.N0 S)) (l : Form0 N (SequenceAverages.N0 S)) {μ : Fin 4} {x : Fine}
    (h : ‖l x‖ + ‖Ad (Ub μ x) (l (x + unit _ μ))‖ ≤ 1 / 8) :
    Ub.gauge (twistGauge l) μ x = expU (Complex.I • (aC S • twistForm Ub l μ x)) * Ub μ x := by
  have h1 : expU (Complex.I • (aC S • twistForm Ub l μ x)) =
      expU (Complex.I • l x) * expU (Complex.I • -Ad (Ub μ x) (l (x + unit _ μ))) := by
    refine Units.ext ?_
    rw [twistForm, smul_inv_smul₀ (Complex.ofReal_ne_zero.2 (a0_pos S).ne'), Units.val_mul, expU_val, expU_val, expU_val]
    exact exp_I_psi (by rw [norm_neg]; exact h.trans_lt log_two_gt_eighth)
  have h2 : expU (Complex.I • -Ad (Ub μ x) (l (x + unit _ μ))) = Ub μ x * (expU (Complex.I • l (x + unit _ μ)))⁻¹ * (Ub μ x)⁻¹ := by
    rw [expU_inv, expU_conj, smul_neg]
    congr 1
    rw [Ad_neg, Ad_smul]
  rw [h1, h2]
  show twistGauge l x * Ub μ x * (twistGauge l (x + unit _ μ))⁻¹ = _
  simp only [twistGauge, mul_assoc, inv_mul_cancel, mul_one]

/-! ### The numbers of the form at a site -/

/-- **The adjoint difference of a twist at a bond**: `δ = λ(x) - Ad_{e^{iy}}Z` with `Z = λ(x) + a₀(D_Uλ)(b)` is at most `3qm`. -/
lemma norm_twist_delta_le {q m ρ : ℝ} (hρ : ρ ≤ 1 / 64) (hq0 : 0 ≤ q) (hq : q ≤ 1) (hm0 : 0 ≤ m)
    {X y d : Mat} (hX : ‖X‖ ≤ m) (hy : ‖y‖ ≤ 2 * (q * ρ)) (hd : ‖d‖ ≤ q * m) : ‖X - AdE y (X + d)‖ ≤ 3 * (q * m) := by
  have hqρ : q * ρ ≤ q * (1 / 64) := mul_le_mul_of_nonneg_left hρ hq0
  have hy' : ‖y‖ ≤ 1 / 32 := hy.trans (by linarith only [hqρ, hq])
  have e0 : AdE (0 : Mat) X = X := by rw [AdE_apply, smul_zero, neg_zero, NormedSpace.exp_zero, one_mul, mul_one]
  have e : X - AdE y (X + d) = -((AdE y - AdE 0 : Mat →L[ℂ] Mat) X) - AdE y d := by
    rw [sub_apply, e0, map_add]; abel
  have h1 := (AdE y - AdE (0 : Mat)).le_of_opNorm_le (norm_AdE_sub_le (y := 0) (by rw [norm_zero]; norm_num) hy') X
  rw [sub_zero] at h1
  have h2 := norm_AdE_apply_le (hy'.trans (by norm_num)) d
  have h3 : 8 * ‖y‖ * ‖X‖ ≤ 8 * (2 * (q * (1 / 64))) * m :=
    mul_le_mul (by linarith only [hy, hqρ]) hX (norm_nonneg _) (by positivity)
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  have h4 := mul_nonneg hq0 hm0
  linarith only [h1, h2, h3, hd, h4]

/-- **The difference of the adjoint differences at two neighbouring bonds**, transported to one of them: at most `3q²m`. -/
lemma norm_twist_delta_sub_le {q m ρ : ℝ} (hρ : ρ ≤ 1 / 64) (hq0 : 0 ≤ q) (hq : q ≤ 1) (hm0 : 0 ≤ m)
    {X y d X' y' d' : Mat} (hX : ‖X‖ ≤ m) (hy : ‖y‖ ≤ 2 * (q * ρ)) (hy' : ‖y'‖ ≤ 2 * (q * ρ)) (hd : ‖d‖ ≤ q * m)
    (hXX : ‖X' - X‖ ≤ q * m) (hyy : ‖y' - y‖ ≤ q ^ 2 * ρ) (hdd : ‖d' - d‖ ≤ q ^ 2 * m) :
    ‖(X' - AdE y' (X' + d')) - (X - AdE y (X + d))‖ ≤ 3 * (q ^ 2 * m) := by
  have hqρ : q * ρ ≤ q * (1 / 64) := mul_le_mul_of_nonneg_left hρ hq0
  have hs : ∀ {z : Mat}, ‖z‖ ≤ 2 * (q * ρ) → ‖z‖ ≤ 1 / 32 := fun h => h.trans (by linarith only [hqρ, hq])
  have e0 : AdE (0 : Mat) (X' - X) = X' - X := by rw [AdE_apply, smul_zero, neg_zero, NormedSpace.exp_zero, one_mul, mul_one]
  have e : (X' - AdE y' (X' + d')) - (X - AdE y (X + d)) =
      -((AdE y' - AdE 0 : Mat →L[ℂ] Mat) (X' - X)) - AdE y' (d' - d) - (AdE y' - AdE y : Mat →L[ℂ] Mat) (X + d) := by
    rw [sub_apply, sub_apply, e0]; simp only [map_add, map_sub]; abel
  have h1 := (AdE y' - AdE (0 : Mat)).le_of_opNorm_le (norm_AdE_sub_le (y := 0) (by rw [norm_zero]; norm_num) (hs hy')) (X' - X)
  rw [sub_zero] at h1
  have h2 := norm_AdE_apply_le ((hs hy').trans (by norm_num)) (d' - d)
  have h3 := (AdE y' - AdE y).le_of_opNorm_le (norm_AdE_sub_le (hs hy) (hs hy')) (X + d)
  have hq2 : 0 ≤ q ^ 2 := sq_nonneg q
  have hqm := mul_nonneg hq0 hm0
  have h4 : 8 * ‖y'‖ * ‖X' - X‖ ≤ 8 * (2 * (q * (1 / 64))) * (q * m) :=
    mul_le_mul (by linarith only [hy', hqρ]) hXX (norm_nonneg _) (by positivity)
  have h5 : ‖X + d‖ ≤ 2 * m := (norm_add_le _ _).trans (by linarith only [hX, hd, mul_le_mul_of_nonneg_right hq hm0])
  have h6 : 8 * ‖y' - y‖ * ‖X + d‖ ≤ 8 * (q ^ 2 * (1 / 64)) * (2 * m) :=
    mul_le_mul (by linarith only [hyy, mul_le_mul_of_nonneg_left hρ hq2]) h5 (norm_nonneg _) (by positivity)
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
  rw [norm_neg]
  have h7 := mul_nonneg hq2 hm0
  linarith only [h1, h2, h3, h4, h6, hdd, h7]

/-- **The numbers of `λ` at a site `x` and in the direction `μ`**, `eq:twist-size` in the unit `s`, for a gauge field `U`. -/
structure TwistSizeAt (U : Config N (SequenceAverages.N0 S)) (l : Form0 N (SequenceAverages.N0 S)) (s m : ℝ) (ν : Fin 4) (x : Fine) :
    Prop where
  sup : ‖l x‖ ≤ m
  der : s * ‖D0 (aC S) U l ν x‖ ≤ m

omit [NeZero N] in
/-- `Ad_{U(b)}λ(x') = λ(x) + a₀(D_Uλ)(b)`. -/
lemma Ad_next_eq (U : Config N (SequenceAverages.N0 S)) (l : Form0 N (SequenceAverages.N0 S)) (ν : Fin 4) (x : Fine) :
    Ad (U ν x) (l (x + unit _ ν)) = l x + aC S • D0 (aC S) U l ν x := by
  rw [D0, Dfw, smul_inv_smul₀ (Complex.ofReal_ne_zero.2 (a0_pos S).ne')]; abel

omit [NeZero N] in
/-- The argument `δ` of the function `Φ` at a bond at which `𝐔 = e^{ia₀A'}U`. -/
lemma twist_delta_eq {Ub U : Config N (SequenceAverages.N0 S)} {A' : Form1 N (SequenceAverages.N0 S)} (l : Form0 N (SequenceAverages.N0 S))
    {ν : Fin 4} {x : Fine} (h : Ub ν x = expU ((Complex.I * aC S) • A' ν x) * U ν x) :
    l x - Ad (Ub ν x) (l (x + unit _ ν)) = l x - AdE (aC S • A' ν x) (l x + aC S • D0 (aC S) U l ν x) := by
  rw [h, Ad_mul, Ad_next_eq, mul_smul]; rfl

/-- **`lem:membership-twist`(i) at a bond**: `s‖𝐀(b)‖ ≤ 9m`. -/
theorem norm_twistForm_le {Ub U : Config N (SequenceAverages.N0 S)} {A' : Form1 N (SequenceAverages.N0 S)} {l : Form0 N (SequenceAverages.N0 S)}
    {s m ρ : ℝ} (hs : a0 S ≤ s) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 64) (hm0 : 0 ≤ m) (hm : m ≤ 1 / 128) {ν : Fin 4} {x : Fine}
    (h : Ub ν x = expU ((Complex.I * aC S) • A' ν x) * U ν x) (hA : s * ‖A' ν x‖ ≤ ρ) (hl : TwistSizeAt U l s m ν x) :
    ‖aC S • twistForm Ub l ν x‖ ≤ 9 * (a0 S / s * m) := by
  have ha := a0_pos S
  have hs0 : 0 < s := ha.trans_le hs
  have hq0 : 0 ≤ a0 S / s := by positivity
  have hq : a0 S / s ≤ 1 := (div_le_one hs0).2 hs
  have hu : ∀ {M : Mat} {c : ℝ}, s * ‖M‖ ≤ c → ‖aC S • M‖ ≤ a0 S / s * c := fun {M c} h => by
    rw [norm_real_smul ha.le, div_mul_eq_mul_div, le_div_iff₀ hs0]
    linarith only [mul_le_mul_of_nonneg_left h ha.le]
  have h1 := norm_twist_delta_le hρ hq0 hq hm0 hl.sup ((hu hA).trans (by linarith only [mul_nonneg hq0 hρ0])) (hu hl.der)
  have h2 : a0 S / s * m ≤ 1 / 128 := (mul_le_of_le_one_left hm0 hq).trans hm
  rw [aC_smul_twistForm, twist_delta_eq l h]
  exact (norm_twistFun_le (hl.sup.trans hm) (h1.trans (by linarith only [h2]))).trans (by linarith only [h1])

omit [NeZero N] in
/-- The covariant difference of a `1`-form between two neighbouring bonds, in the unit of the bond. -/
lemma norm_Ad_smul_sub_le_of_gradU {U : Config N (SequenceAverages.N0 S)}
    {B : Form1 N (SequenceAverages.N0 S)} {s c : ℝ} (hs0 : 0 < s)
    {μ ν : Fin 4} {x : Fine} (h : s ^ 2 * ‖Transports.gradU (aC S) U B (μ, ν) x‖ ≤ c) :
    ‖Ad (U μ x) (aC S • B ν (x + unit _ μ)) - aC S • B ν x‖ ≤ (a0 S / s) ^ 2 * c := by
  have ha := a0_pos S
  have e : Ad (U μ x) (aC S • B ν (x + unit _ μ)) - aC S • B ν x = aC S • (aC S • Transports.gradU (aC S) U B (μ, ν) x) := by
    show _ = aC S • (aC S • Dfw (aC S) U μ (B ν) x)
    rw [Dfw, smul_inv_smul₀ (Complex.ofReal_ne_zero.2 ha.ne'), Ad_smul, smul_sub]
  rw [e, norm_real_smul ha.le, norm_real_smul ha.le, div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (a0 S))]

/-- **`lem:membership-twist`(i) for the first differences**: `s²‖(∇_U𝐀)_{μν}(x)‖ ≤ 33m`. -/
theorem norm_grad_twistForm_le {Ub U : Config N (SequenceAverages.N0 S)} (hU : LatticeKappa.IsGField G U)
    {A' : Form1 N (SequenceAverages.N0 S)} {l : Form0 N (SequenceAverages.N0 S)}
    {s m ρ : ℝ} (hs : a0 S ≤ s) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 64) (hm0 : 0 ≤ m) (hm : m ≤ 1 / 128) {μ ν : Fin 4} {x : Fine}
    (h : Ub ν x = expU ((Complex.I * aC S) • A' ν x) * U ν x)
    (h' : Ub ν (x + unit _ μ) = expU ((Complex.I * aC S) • A' ν (x + unit _ μ)) * U ν (x + unit _ μ))
    (hA : s * ‖A' ν x‖ ≤ ρ) (hgA : s ^ 2 * ‖Transports.gradU (aC S) U A' (μ, ν) x‖ ≤ ρ) (hl : TwistSizeAt U l s m ν x)
    (hlμ : s * ‖D0 (aC S) U l μ x‖ ≤ m) (hl' : TwistSizeAt U l s m ν (x + unit _ μ))
    (hgl : s ^ 2 * ‖Transports.gradU (aC S) U (D0 (aC S) U l) (μ, ν) x‖ ≤ m) :
    ‖Ad (U μ x) (aC S • twistForm Ub l ν (x + unit _ μ)) - aC S • twistForm Ub l ν x‖ ≤ 33 * ((a0 S / s) ^ 2 * m) := by
  have ha := a0_pos S
  have hs0 : 0 < s := ha.trans_le hs
  have hq0 : 0 ≤ a0 S / s := by positivity
  have hq : a0 S / s ≤ 1 := (div_le_one hs0).2 hs
  have hu : ∀ {M : Mat} {c : ℝ}, s * ‖M‖ ≤ c → ‖aC S • M‖ ≤ a0 S / s * c := fun {M c} h => by
    rw [norm_real_smul ha.le, div_mul_eq_mul_div, le_div_iff₀ hs0]
    linarith only [mul_le_mul_of_nonneg_left h ha.le]
  have hn : ∀ M : Mat, ‖Ad (U μ x) M‖ = ‖M‖ := fun M => SmallPlaquettes.norm_Ad_unitary G (hU μ x) M
  set q := a0 S / s with hqd
  have hqm := mul_nonneg hq0 hm0
  have hqm1 : q * m ≤ 1 / 128 := (mul_le_of_le_one_left hm0 hq).trans hm
  have hq2 : q ^ 2 * ρ ≤ q * ρ := mul_le_mul_of_nonneg_right (pow_le_of_le_one hq0 hq (by norm_num)) hρ0
  have a1 := hu hA
  have a2 := norm_Ad_smul_sub_le_of_gradU hs0 hgA
  have a3 : ‖Ad (U μ x) (aC S • A' ν (x + unit _ μ))‖ ≤ 2 * (q * ρ) := by
    have := norm_le_insert' (Ad (U μ x) (aC S • A' ν (x + unit _ μ))) (aC S • A' ν x)
    linarith only [this, a1, a2, hq2]
  have hy1 : ‖aC S • A' ν x‖ ≤ 2 * (q * ρ) := a1.trans (by linarith only [mul_nonneg hq0 hρ0])
  have b1 := hu hl.der
  have b2 := norm_Ad_smul_sub_le_of_gradU hs0 hgl
  have b3 : ‖Ad (U μ x) (aC S • D0 (aC S) U l ν (x + unit _ μ))‖ ≤ q * m := (hn _).trans_le (hu hl'.der)
  have hw : ‖Ad (U μ x) (l (x + unit _ μ)) - l x‖ ≤ q * m := by
    rw [Ad_next_eq, add_sub_cancel_left]; exact hu hlμ
  have hX' : ‖Ad (U μ x) (l (x + unit _ μ))‖ ≤ m := (hn _).trans_le hl'.sup
  -- the argument at the second bond, transported
  have e1 : Ad (U μ x) (l (x + unit _ μ) - Ad (Ub ν (x + unit _ μ)) (l (x + unit _ μ + unit _ ν))) =
      Ad (U μ x) (l (x + unit _ μ)) - AdE (Ad (U μ x) (aC S • A' ν (x + unit _ μ)))
        (Ad (U μ x) (l (x + unit _ μ)) + Ad (U μ x) (aC S • D0 (aC S) U l ν (x + unit _ μ))) := by
    rw [twist_delta_eq l h', Ad_sub, ← Ad_add]
    congr 1
    show Ad (U μ x) (Ad (expU (Complex.I • (aC S • A' ν (x + unit _ μ)))) _) = Ad (expU (Complex.I • Ad (U μ x) (aC S • A' ν (x + unit _ μ)))) _
    rw [← Ad_smul, ← expU_conj, ← Ad_mul, ← Ad_mul, inv_mul_cancel_right]
  have d1 := norm_twist_delta_le hρ hq0 hq hm0 hl.sup hy1 b1
  have d2 := norm_twist_delta_le hρ hq0 hq hm0 hX' a3 b3
  have d3 := norm_twist_delta_sub_le hρ hq0 hq hm0 hl.sup hy1 a3 b1 hw a2 b2
  rw [aC_smul_twistForm, aC_smul_twistForm, Ad_twistFun, e1, twist_delta_eq l h]
  set X := l x with hXd
  set X₂ := Ad (U μ x) (l (x + unit _ μ)) with hX₂
  set D := X - AdE (aC S • A' ν x) (X + aC S • D0 (aC S) U l ν x) with hD
  set D₂ := X₂ - AdE (Ad (U μ x) (aC S • A' ν (x + unit _ μ))) (X₂ + Ad (U μ x) (aC S • D0 (aC S) U l ν (x + unit _ μ))) with hD₂
  have c1 := norm_twistFun_sub_le (hX'.trans hm) (δ := D) (δ' := D₂) (d1.trans (by linarith only [hqm1])) (d2.trans (by linarith only [hqm1]))
  have c2 := norm_twistFun_add_sub_le (X := X) (w := X₂ - X) (δ := D) (hl.sup.trans hm) (hw.trans_lt (by linarith only [hqm1]))
    (d1.trans_lt (by linarith only [hqm1]))
  rw [add_sub_cancel] at c2
  have c3 : 2 ^ 10 * ‖X₂ - X‖ * ‖D‖ ≤ 2 ^ 10 * (q * m) * (3 * (q * m)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hw (by norm_num)) d1 (norm_nonneg _) (by positivity)
  have c4 : q ^ 2 * m * m ≤ q ^ 2 * m * (1 / 128) := mul_le_mul_of_nonneg_left hm (by positivity)
  have c5 := norm_add_le (twistFun X₂ D₂ - twistFun X₂ D) (twistFun X₂ D - twistFun X D)
  rw [sub_add_sub_cancel] at c5
  linarith only [c1, c2, c3, c4, c5, d3]

end Field

end CoreLean.WilsonLoop

end
