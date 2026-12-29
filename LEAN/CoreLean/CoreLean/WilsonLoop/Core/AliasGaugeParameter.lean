module

public import CoreLean.SFOneLayerTorus
public import CoreLean.WilsonLoop.Core.FibreMinimiserUnique
public import CoreLean.WilsonLoop.Core.KernelSymbol
public import CoreLean.WilsonLoop.Core.MinimalSymbolBound
public import CoreLean.WilsonLoop.Core.MomentumMinimalAPI
public import CoreLean.WilsonLoop.Core.MomentumSigma

/-!
# Fourier coefficients of the gauge parameter of the Landau minimiser

## Main definitions

* `fibrePotential` solves the scalar normal equation on a fine mode.
* `IsLandauFibreMinimiser` specifies the minimiser on one nonzero coarse fibre.
* `aliasGaugeMass` is the normalising sum `N₂` of the gauge parameter.

## Main statements

* `IsLandauFibreMinimiser.fibrePotential_eq` gives the Fourier formula, and
  `IsLandauFibreMinimiser.ip_eq_zero` treats the fibres on which the data vanish.
* `exists_norm_aliasSigma_le` bounds its numerator for transverse data.
* `exists_sum_norm_fibrePotential_le` bounds the weighted sum of the coefficients.

## Implementation notes

We work componentwise as in `aliasMinimiser`. On the fibre the Landau condition is
orthogonality to `Δ(ker Q')` (compare `landauProjection_eq_starProjection` and
`RetainedGauge.InLandauGauge.pairForm0_Ds1L_D0L_eq_zero`). The test amplitudes below
are conjugated, which preserves the kernel since `u` is real.

## References

Supplement `S-lem:gauge-parameter`, `S-eq:gauge-parameter-symbol`, `S-lem:alias-summability`.
-/

@[expose] public section

open Finset CoreLean.MomentumMinimal CoreLean.MomentumSymbols
open scoped Real

noncomputable section

namespace CoreLean.WilsonLoop

/-- The coefficient of `(D*D)⁻¹D*Y` for a gradient symbol `D` in the units of the coarse
lattice, as in the normal equations of `PairConcrete.Data.gaugeParameter_of_U_eq_one`
(Supplement `S-lem:gauge-parameter`).  It is the symbol of `(∂ᵀ∂)⁻¹∂ᵀ` at a general `D`, here the
symbol `aliasDsym` of the aliases; at `D = d1sym p` it is `gaugeParameterSymbol 1 p`
(`fibrePotential_d1sym`, `Core/BondDivergenceBridge.lean`). -/
def fibrePotential (D Y : Fin 4 → ℂ) : ℂ :=
  ip D Y / nsq D

/-- Fourier data of a scalar component of `H₀ z` in `S-lem:gauge-parameter`. The last
condition tests `R D* H₀ z = 0` against the image under `Δ` of the kernel of `Q'`. -/
structure IsLandauFibreMinimiser (r : ℕ) (p : Fin 4 → ℝ) (z : Fin 4 → ℂ)
    (A : box r → Fin 4 → ℂ) : Prop where
  admissible : Adm (aliasWeight r p) z A
  minimal : IsMinOn (Fq (aliasDsym r p)) {B | Adm (aliasWeight r p) z B} A
  landau : ∀ t : box r → ℂ, (∑ l, t l * uk (2 * r + 1) (shift p l)) = 0 →
    ∑ l, t l * ((nsq (aliasDsym r p l) : ℂ) * ip (aliasDsym r p l) (A l)) = 0

/-- The mass `N₂ = Σ u²/Δ²` in Supplement `S-eq:gauge-parameter-symbol`. -/
def aliasGaugeMass (r : ℕ) (p : Fin 4 → ℝ) : ℝ :=
  ∑ l : box r, uk (2 * r + 1) (shift p l) ^ 2 / nsq (aliasDsym r p l) ^ 2

variable {r : ℕ} {p : Fin 4 → ℝ} {z : Fin 4 → ℂ} {A : box r → Fin 4 → ℂ}

/-- The average of the potential of any minimiser is `σ` (`S-lem:gauge-parameter`).
The difference from `fibreMinimiser` is a gradient with zero coarse average, the fibre
counterpart of `Scales.exists_eq_add_bondGradient_of_isMinOn`. -/
theorem sum_mul_fibrePotential_of_isMinOn (hp : ∀ μ, |p μ| ≤ π) (hp0 : p ≠ 0)
    (ha : Adm (aliasWeight r p) z A)
    (hm : IsMinOn (Fq (aliasDsym r p)) {B | Adm (aliasWeight r p) z B} A) :
    ∑ l : box r, (uk (2 * r + 1) (shift p l) : ℂ) * fibrePotential (aliasDsym r p l) (A l) =
      aliasSigma r p z := by
  set D := aliasDsym r p
  set w := aliasWeight r p
  let u (l : box r) := uk (2 * r + 1) (shift p l)
  let o : box r := ⟨0, zero_mem_box r⟩
  let B := fibreMinimiser D w (d1sym p) z u o
  have hD := nsq_aliasDsym_pos r hp hp0
  have hφ := phiF_aliasDsym_aliasWeight_pos r hp hp0
  have hS := SF_aliasDsym_aliasWeight_pos r hp hp0
  have hu : (u o : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (uk_shift_zero_ne_zero r hp)
  have hB : Adm w z B := adm_fibreMinimiser o hD hφ aliasWeight_mul_aliasDsym
    (uk_shift_zero_ne_zero r hp)
  obtain ⟨t, ht⟩ := exists_eq_add_smul_of_isMinOn hD ha hB hm
    (Fq_fibreMinimiser_le o hD hφ hS aliasWeight_mul_aliasDsym A ha)
  obtain ⟨μ, hμ⟩ : ∃ μ, d1sym p μ ≠ 0 :=
    Function.ne_iff.1 (nsq_pos.1 (nsq_d1sym p ▸ Del0_pos hp hp0))
  have ht0 : ∑ l, (u l : ℂ) * t l = 0 := by
    apply mul_right_cancel₀ hμ
    rw [sum_mul, zero_mul, ← sub_self (z μ)]
    conv_rhs => lhs; rw [← ha μ]
    conv_rhs => rhs; rw [← hB μ]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun l _ ↦ ?_
    change (u l : ℂ) * t l * _ = w l μ * A l μ - w l μ * B l μ
    rw [ht, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, add_sub_cancel_left]
    have hw : w l μ * D l μ = (u l : ℂ) * d1sym p μ := aliasWeight_mul_aliasDsym l μ
    linear_combination -t l * hw
  have he (l : box r) : fibrePotential (D l) (A l) =
      (if l = o then aliasSigma r p z / u o else 0) + t l := by
    have hd : (nsq (D l) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hD l).ne'
    have hv : ip (D l) (fibreDual D w (d1sym p) z l) = 0 :=
      ip_fibreDual hφ hS aliasWeight_mul_aliasDsym l
    rw [fibrePotential, div_eq_iff hd, ht]
    dsimp only [B]
    rw [fibreMinimiser_eq, fibreTau_alias]
    set s := if l = o then aliasSigma r p z / (u o : ℂ) else 0
    rw [ip_add_right, ip_add_right, ip_smul_right, ip_smul_right, ip_smul_right, hv, ip_self]
    ring
  change ∑ l, (u l : ℂ) * fibrePotential (D l) (A l) = _
  simp only [he, mul_add, sum_add_distrib, ht0, add_zero, mul_ite, mul_zero,
    sum_ite_eq', mem_univ, ↓reduceIte]
  field_simp

/-- The Landau equation gives `Δ(P) d̂(P) = u(P) μ̂` (`S-lem:gauge-parameter`).
Test with a pair of aliases of zero weighted sum. -/
theorem IsLandauFibreMinimiser.exists_nsq_mul_ip_eq (h : IsLandauFibreMinimiser r p z A)
    (hp : ∀ μ, |p μ| ≤ π) :
    ∃ b : ℂ, ∀ l, (nsq (aliasDsym r p l) : ℂ) * ip (aliasDsym r p l) (A l) =
      uk (2 * r + 1) (shift p l) * b := by
  let o : box r := ⟨0, zero_mem_box r⟩
  let u (l : box r) : ℂ := uk (2 * r + 1) (shift p l)
  let f (l : box r) := (nsq (aliasDsym r p l) : ℂ) * ip (aliasDsym r p l) (A l)
  have hu : u o ≠ 0 := Complex.ofReal_ne_zero.2 (uk_shift_zero_ne_zero r hp)
  refine ⟨f o / u o, fun l ↦ ?_⟩
  let t (j : box r) := (if l = j then u o else 0) - (if o = j then u l else 0)
  have e (g : box r → ℂ) : ∑ j, t j * g j = u o * g l - u l * g o := by
    simp [t, sub_mul, sum_sub_distrib, ite_mul]
  have he := (e f).symm.trans (h.landau t ((e u).trans (sub_eq_zero.mpr (mul_comm _ _))))
  change f l = u l * (f o / u o)
  rw [← mul_div_assoc, eq_div_iff hu, mul_comm]
  exact sub_eq_zero.mp he

/-- The central alias gives `N₂ |p|⁴ ≥ (2/π)⁸` (`S-lem:gauge-parameter`). -/
theorem le_aliasGaugeMass_mul (r : ℕ) (hp : ∀ μ, |p μ| ≤ π) (hp0 : p ≠ 0) :
    (2 / π) ^ 8 ≤ aliasGaugeMass r p * (∑ μ, p μ ^ 2) ^ 2 := by
  let o : box r := ⟨0, zero_mem_box r⟩
  have hu : (2 / π) ^ 4 ≤ |uk (2 * r + 1) p| := by
    rw [uk, Finset.abs_prod]
    simpa only [prod_const, card_univ, Fintype.card_fin] using
      prod_le_prod₀ (s := univ) (fun _ : Fin 4 ↦ fun _ ↦
        show 0 ≤ 2 / π by positivity) (fun μ _ ↦ uf_lower (2 * r + 1) (by omega) (hp μ))
  have hd : nsq (aliasDsym r p o) ≤ ∑ μ, p μ ^ 2 := by
    rw [nsq_aliasDsym, show o.val = 0 from rfl, shift_zero]
    apply Del_le _ (by omega)
    intro μ
    simpa [shift_zero] using shift_range hp (zero_mem_box r) μ
  have hd0 := nsq_aliasDsym_pos r hp hp0 o
  have h := single_le_sum (f := fun l : box r ↦
    uk (2 * r + 1) (shift p l) ^ 2 / nsq (aliasDsym r p l) ^ 2)
    (fun _ _ ↦ by positivity) (mem_univ o)
  rw [show o.val = 0 from rfl, shift_zero] at h
  calc
    _ = ((2 / π) ^ 4) ^ 2 := by ring
    _ ≤ |uk (2 * r + 1) p| ^ 2 := by gcongr
    _ = uk (2 * r + 1) p ^ 2 / nsq (aliasDsym r p o) ^ 2 * nsq (aliasDsym r p o) ^ 2 := by
      rw [sq_abs, div_mul_cancel₀ _ (by positivity)]
    _ ≤ _ := mul_le_mul h (by gcongr) (sq_nonneg _) (le_trans (by positivity) h)

/-- The mass `N₂` is positive off the zero mode, so that `S-eq:gauge-parameter-symbol` divides by
it. -/
theorem aliasGaugeMass_pos (r : ℕ) (hp : ∀ μ, |p μ| ≤ π) (hp0 : p ≠ 0) :
    0 < aliasGaugeMass r p :=
  pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) (le_aliasGaugeMass_mul r hp hp0))
    (sq_nonneg _)

/-- **The gauge parameter of the trivial minimiser**, Supplement
`S-eq:gauge-parameter-symbol`. This holds also for longitudinal data. -/
theorem IsLandauFibreMinimiser.fibrePotential_eq (h : IsLandauFibreMinimiser r p z A)
    (hp : ∀ μ, |p μ| ≤ π) (hp0 : p ≠ 0) (l : box r) :
    fibrePotential (aliasDsym r p l) (A l) =
      aliasSigma r p z * uk (2 * r + 1) (shift p l) /
        ((aliasGaugeMass r p : ℂ) * nsq (aliasDsym r p l) ^ 2) := by
  obtain ⟨b, hb⟩ := h.exists_nsq_mul_ip_eq hp
  have he (i : box r) : fibrePotential (aliasDsym r p i) (A i) =
      uk (2 * r + 1) (shift p i) * b / (nsq (aliasDsym r p i) : ℂ) ^ 2 := by
    have : (nsq (aliasDsym r p i) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (nsq_aliasDsym_pos r hp hp0 i).ne'
    rw [fibrePotential, ← hb]
    field_simp
  have hs : aliasSigma r p z = (aliasGaugeMass r p : ℂ) * b := by
    rw [← sum_mul_fibrePotential_of_isMinOn hp hp0 h.admissible h.minimal, aliasGaugeMass]
    push_cast
    rw [sum_mul]
    exact sum_congr rfl fun i _ ↦ by rw [he]; ring
  have hN := aliasGaugeMass_pos r hp hp0
  rw [he, hs]
  have : (aliasGaugeMass r p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hN.ne'
  field_simp

/-- Zero data give a divergence-free fibre, also at `p = 0` (`S-lem:gauge-parameter`): the
gauge parameter of the minimiser of a plane wave has no modes off the aliases of its momentum. -/
theorem IsLandauFibreMinimiser.ip_eq_zero (h : IsLandauFibreMinimiser r p 0 A)
    (hp : ∀ μ, |p μ| ≤ π) (l : box r) : ip (aliasDsym r p l) (A l) = 0 := by
  rcases eq_or_ne p 0 with rfl | hp0
  · rcases eq_or_ne (aliasDsym r 0 l) 0 with hD | hD
    · simp [ip, hD]
    · have hl : l.val ≠ 0 := fun e ↦ hD <| funext fun μ ↦ by simp [aliasDsym, dsym, shift, e]
      have ht := h.landau (Pi.single l 1)
        (by simp [Pi.single_apply, MomentumTorus.uk_shift_zero r l.2 hl])
      simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ,
        ↓reduceIte] at ht
      exact (mul_eq_zero.1 ht).resolve_left (Complex.ofReal_ne_zero.2 (nsq_pos.2 hD).ne')
  · have h0 := h.fibrePotential_eq hp hp0 l
    rw [show aliasSigma r p 0 = 0 by simp [aliasSigma], zero_mul, zero_div, fibrePotential,
      div_eq_zero_iff] at h0
    exact h0.resolve_right (Complex.ofReal_ne_zero.2 (nsq_aliasDsym_pos r hp hp0 l).ne')

/-- Transverse cancellation in `σ` (Supplement `S-lem:gauge-parameter`). Using the dual
amplitude `λ̂`, one can subtract the common term directly from `Δ₀ φ`, since `d* λ̂ = 0`. -/
theorem aliasSigma_mul_Del0_sq (r : ℕ) (hp : ∀ μ, |p μ| ≤ π) (hp0 : p ≠ 0)
    (hz : ip (d1sym p) z = 0) :
    aliasSigma r p z * (Del0 p : ℂ) ^ 2 = ip (d1sym p)
      (fun μ ↦ ((1 - Del0 p * phi r μ p : ℝ) : ℂ) * aliasAmplitude r p z μ) := by
  have hφ := phiF_aliasDsym_aliasWeight_pos r hp hp0
  have hamp := ip_fibreAmp (b := z) hφ (SF_aliasDsym_aliasWeight_pos r hp hp0)
  rw [fibreAmp_alias] at hamp
  have hd : ip (d1sym p) (d1sym p) = Del0 p := by rw [ip_self, nsq_d1sym]
  rw [show aliasSigma r p z * (Del0 p : ℂ) ^ 2 = ip (d1sym p) (aliasAmplitude r p z) -
    Del0 p * ip (d1sym p) z + (Del0 p : ℂ) * aliasSigma r p z * ip (d1sym p) (d1sym p) by
      rw [hamp, hz, hd]; ring]
  simp only [ip, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun μ _ ↦ ?_
  have e := eq_phiF_mul_fibreAmp_add (d := d1sym p) (b := z) hφ μ
  rw [phiF_aliasDsym_aliasWeight, fibreAmp_alias, fibreTau_alias] at e
  push_cast
  rw [e]
  ring

/-- `|σ| ≤ C |p| |z|` with an absolute constant independent of the blocking factor
(Supplement `S-lem:gauge-parameter`). The gain of two powers over the longitudinal
estimate comes from `abs_Del0_mul_phi_sub_one_le`. -/
theorem exists_norm_aliasSigma_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℕ) {p : Fin 4 → ℝ}, (∀ μ, |p μ| ≤ π) → p ≠ 0 →
      ∀ {z : Fin 4 → ℂ}, ip (d1sym p) z = 0 →
        ‖aliasSigma r p z‖ ≤ C * √(∑ μ, p μ ^ 2) * √(nsq z) := by
  let K := 1 / 4 + (4 * (π ^ 2 / 3 - 1)) ^ 4 / 4
  let γ := ((2 / π) ^ 12)⁻¹
  let a := 4 / π ^ 2
  have hK : 0 ≤ K := by unfold K; positivity
  have hγ : 0 < γ := by unfold γ; positivity
  have ha : 0 < a := by unfold a; positivity
  refine ⟨K * γ / a ^ 2, by positivity, fun r p hp hp0 z hz ↦ ?_⟩
  set s := ∑ μ, p μ ^ 2
  have hs : 0 < s := Fintype.sum_sq_pos_iff.2 hp0
  let y := fun μ ↦ ((1 - Del0 p * phi r μ p : ℝ) : ℂ) * aliasAmplitude r p z μ
  have hy : nsq y ≤ (K * s) ^ 2 * ((γ * s) ^ 2 * nsq z) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (nsq_aliasAmplitude_le r z hp hp0)
      (sq_nonneg (K * s)))
    rw [nsq, nsq, mul_sum]
    refine sum_le_sum fun μ _ ↦ ?_
    dsimp only [y]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
      mul_pow]
    gcongr
    exact abs_Del0_mul_phi_sub_one_le r μ hp hp0
  have hd := Del0_bounds hp
  have hz0 := nsq_nonneg z
  apply le_of_mul_le_mul_right _ (show 0 < (a * s) ^ 2 by positivity)
  calc
    _ ≤ ‖aliasSigma r p z‖ * Del0 p ^ 2 := by gcongr; exact hd.1
    _ = ‖ip (d1sym p) y‖ := by
      rw [← aliasSigma_mul_Del0_sq r hp hp0 hz, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (Del0_nonneg _)]
    _ ≤ √(s * ((K * s) ^ 2 * ((γ * s) ^ 2 * nsq z))) := by
      apply Real.le_sqrt_of_sq_le
      exact (cs _ _).trans (mul_le_mul hd.2 hy (nsq_nonneg _) hs.le)
    _ = _ := by
      rw [Real.sqrt_mul hs.le, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      field_simp

/-- All fine Laplacian eigenvalues on a coarse fibre dominate its coarse eigenvalue
(Core `prop:momentum-space` (ii), Supplement `S-prop:top-level` (c)). -/
theorem Del0_le_nsq_aliasDsym (l : box r) : Del0 p ≤ nsq (aliasDsym r p l) := by
  rw [nsq_aliasDsym, ← Del0_shift p l]
  exact Del0_le_Del (by omega) _

/-- A summable majorant for both multipliers in `S-lem:gauge-parameter`.
Writing `P = ∏ (1 + |mμ|)`, we have `√P ≤ 1 + Δ`, so the bound on `u` gives
`P^(-3/2)` even after differentiation.  The exponent `-3/2` is written as `-1 - (1 - α)/4` at
`α = -1`, the form in which `sum_box_prod_le_aliasZeta_pow` sums it over the aliases. -/
private theorem alias_decay_le (hp : ∀ μ, |p μ| ≤ π) (hp0 : p ≠ 0) (l : box r) :
    (1 + √(nsq (aliasDsym r p l))) * |uk (2 * r + 1) (shift p l)| /
        (aliasGaugeMass r p * nsq (aliasDsym r p l) ^ 2) ≤
      (2 ^ 4 * (5 * π ^ 2) ^ 2 / (2 / π) ^ 8) *
        ∏ μ, (1 + |(l.val μ : ℝ)|) ^ (-1 - (1 - (-1 : ℝ)) / 4) := by
  set P := ∏ μ, (1 + |(l.val μ : ℝ)|)
  set d := nsq (aliasDsym r p l)
  set s := ∑ μ, p μ ^ 2
  have hP : 0 < P := prod_pos fun _ _ ↦ by positivity
  have hd : 0 < d := nsq_aliasDsym_pos r hp hp0 l
  have hs : 0 < s := Fintype.sum_sq_pos_iff.2 hp0
  have hN := le_aliasGaugeMass_mul r hp hp0
  have hN0 := aliasGaugeMass_pos r hp hp0
  have hu : |uk (2 * r + 1) (shift p l)| ≤ 2 ^ 4 / P := by
    have h := u_bound (2 * r + 1) (by omega) hp l fun μ ↦ by
      have := mem_box l.2 μ
      push_cast
      linarith
    rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin] at h
    exact h
  have hprod : √P ≤ 1 + d := by
    rcases eq_or_ne l.val 0 with e | e
    · simpa [P, e] using hd.le
    have hm : 4 * ∑ μ, (l.val μ : ℝ) ^ 2 ≤ d := by
      rw [show d = _ from nsq_aliasDsym l]
      exact four_mul_sum_sq_le_Del_shift r hp l.2
    refine le_trans ?_ (hm.trans (by linarith : d ≤ 1 + d))
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, (prod_one_add_abs_le e).trans_eq ?_⟩
    rw [show ∀ x : ℝ, x ^ 4 = (x ^ 2) ^ 2 from fun x ↦ by ring, mul_pow _ _ 2,
      Real.sq_sqrt (by positivity)]
    ring
  have ht : (2 + d) * s ≤ 5 * π ^ 2 * d := by
    have hs' : s ≤ 4 * π ^ 2 := by simpa using sum_sq_le_of_abs_le_pi hp
    have hs'' : 4 * s ≤ d * π ^ 2 := by
      have h := (Del0_bounds hp).1.trans (Del0_le_nsq_aliasDsym l)
      rwa [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h
    linarith [mul_le_mul_of_nonneg_right hs' hd.le, mul_pos hd (sq_pos_of_pos Real.pi_pos)]
  have hl : 1 + √d ≤ 2 + d := by nlinarith [Real.sq_sqrt hd.le, sq_nonneg (√d - 1)]
  rw [Real.finsetProd_rpow _ _ fun μ _ ↦ by positivity,
    show -1 - (1 - (-1 : ℝ)) / 4 = -1 + -(1 / 2) by norm_num,
    Real.rpow_add hP, Real.rpow_neg_one, Real.rpow_neg hP.le, ← Real.sqrt_eq_rpow]
  set b := (2 / π) ^ 8
  have hb : 0 < b := by unfold b; positivity
  have hn : b ≤ aliasGaugeMass r p * s ^ 2 := hN
  calc
    _ ≤ (2 + d) * (2 ^ 4 / P) / (aliasGaugeMass r p * d ^ 2) := by gcongr
    _ = 2 ^ 4 * ((2 + d) * s) * (√P * s) /
        ((aliasGaugeMass r p * s ^ 2) * d ^ 2 * P * √P) := by field_simp
    _ ≤ 2 ^ 4 * (5 * π ^ 2 * d) * (5 * π ^ 2 * d) / (b * d ^ 2 * P * √P) := by
      have hps : √P * s ≤ 5 * π ^ 2 * d :=
        (mul_le_mul_of_nonneg_right (hprod.trans (by linarith : 1 + d ≤ 2 + d)) hs.le).trans ht
      gcongr
    _ = _ := by field_simp

/-- The weighted absolute sum of the Fourier coefficients of the gauge parameter on one
fibre (Supplement `S-lem:gauge-parameter`). It bounds `‖φ‖_∞ + ‖∂φ‖_∞`. -/
theorem exists_sum_norm_fibrePotential_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℕ) {p : Fin 4 → ℝ}, (∀ μ, |p μ| ≤ π) → p ≠ 0 →
      ∀ {z : Fin 4 → ℂ} {A : box r → Fin 4 → ℂ}, ip (d1sym p) z = 0 →
        IsLandauFibreMinimiser r p z A →
        ∑ l, (1 + √(nsq (aliasDsym r p l))) * ‖fibrePotential (aliasDsym r p l) (A l)‖ ≤
          C * √(nsq z) := by
  obtain ⟨C, hC, hσ⟩ := exists_norm_aliasSigma_le
  let K := 2 ^ 4 * (5 * π ^ 2) ^ 2 / (2 / π) ^ 8
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨C * √(4 * π ^ 2) * K * aliasZeta (-1) ^ 4, by positivity,
    fun r p hp hp0 z A hz hA ↦ ?_⟩
  let w (l : Fin 4 → ℤ) := ∏ μ, (1 + |(l μ : ℝ)|) ^ (-1 - (1 - (-1 : ℝ)) / 4)
  have hw : ∑ l : box r, w l ≤ aliasZeta (-1) ^ 4 := by
    rw [sum_coe_sort]
    exact sum_box_prod_le_aliasZeta_pow r (by norm_num)
  have hN := aliasGaugeMass_pos r hp hp0
  have hs : ‖aliasSigma r p z‖ ≤ C * √(4 * π ^ 2) * √(nsq z) := by
    refine (hσ r hp hp0 hz).trans ?_
    gcongr
    simpa using sum_sq_le_of_abs_le_pi hp
  calc
    _ ≤ ∑ l : box r, C * √(4 * π ^ 2) * √(nsq z) * (K * w l) := by
      refine sum_le_sum fun l _ ↦ ?_
      rw [hA.fibrePotential_eq hp hp0, norm_div, norm_mul, norm_mul, norm_pow,
        Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg hN.le, Real.norm_of_nonneg (nsq_nonneg _)]
      refine le_trans (le_of_eq ?_) (mul_le_mul hs (alias_decay_le hp hp0 l) (by positivity)
        (by positivity))
      ring
    _ ≤ _ := by
      rw [← mul_sum, ← mul_sum]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw hK)
        (by positivity : 0 ≤ C * √(4 * π ^ 2) * √(nsq z))).trans_eq (by ring)

end CoreLean.WilsonLoop
