module

public import CoreLean.CubicBound
public import CoreLean.SS4e

/-!
# The derivative of the exponential chart, bond by bond — `lem:chart-source`

At a `1`-form `A` the chart `A ↦ e^{iaA}U` of the configurations near `U` has the derivative
`Y ↦ ia 𝒟Y` in the trivialisation by the right multiplication with `W = e^{iaA}U`, where `𝒟` acts
at each bond `b` by `𝒟_b = Σ_n (ad_{iaA(b)})^n / (n + 1)!`.  The proof of `lem:chart-source` of the
Supplement (`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`) moves a source `D^*_W K + q`
through `𝒟`: `𝒟ᵀ(D^*_W K + q) = D^*_U K + q₁`.  This file defines `𝒟` and bounds `q₁` at a bond.

## Main definitions

* `CoreLean.expDeriv a A`: the map `𝒟` on `1`-forms, with upstream's `Eop` at each bond.

## Main statements

* `CoreLean.hasDerivAt_exp_mul_exp_neg`, `CoreLean.hasDerivAt_expMul_mul_inv`: `𝒟` is the
  derivative of the chart along every differentiable curve of `1`-forms.
* `CoreLean.pair1_expDeriv`: the trace transpose of `expDeriv a A` is `expDeriv a (-A)`.
* `CoreLean.norm_expDeriv_sub_le`, `CoreLean.norm_expDeriv_le`: `‖𝒟_b - I‖ ≤ 4a‖A(b)‖` and
  `‖𝒟_b‖ ≤ 2`.
* `CoreLean.norm_expDeriv_Ds2_expMul_sub_le`: `‖𝒟ᵀD^*_W K - D^*_U K‖ ≤ 64γk` at a bond, for
  `‖A‖ ≤ γ` and `‖K‖ ≤ k` on the bonds and plaquettes which enter.

## Implementation notes

The source writes `D_W 𝒟Y = D_U Y + EY`, bounds `E` and then its transpose by the duality of the
trace.  Since `EᵀK = 𝒟ᵀD^*_W K - D^*_U K`, and `𝒟ᵀ` is again a map of the same kind, we bound `EᵀK`
directly.  This needs no duality and gives a constant without the factor `N`.

## References

* Supplement, `lem:chart-source`; Core, `eq:adjoint-lipschitz`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The derivative of the exponential chart** (Supplement, the proof of `lem:chart-source`): the
map `𝒟` of the `1`-forms which acts at each bond `b` by `𝒟_b = Σ_n (ad_{iaA(b)})^n / (n + 1)!`. -/
def expDeriv (a : ℂ) (A : Form1 N n) : Form1 N n →ₗ[ℂ] Form1 N n where
  toFun Y μ x := Eop ((Complex.I * a) • A μ x) (Y μ x)
  map_add' Y Z := by ext1 μ; ext1 x; exact map_add _ _ _
  map_smul' c Y := by ext1 μ; ext1 x; exact map_smul _ c _

/-- The value of `𝒟` at a bond. -/
theorem expDeriv_apply (a : ℂ) (A Y : Form1 N n) (μ : Fin 4) (x : Site n) :
    expDeriv a A Y μ x = Eop ((Complex.I * a) • A μ x) (Y μ x) := rfl

/-- **The trace transpose of `𝒟`** is the map `𝒟` of the form `-A`. -/
theorem pair1_expDeriv [NeZero n] (a b : ℂ) (A Y Q : Form1 N n) :
    pair1 b (expDeriv a A Y) Q = pair1 b Y (expDeriv a (-A) Q) := by
  unfold pair1 pair0
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [expDeriv_apply, expDeriv_apply, ntr_Eop_mul, Pi.neg_apply, Pi.neg_apply, smul_neg]

/-- **The derivative of the exponential in the right trivialisation**: along a curve `Z` in a Banach
algebra, `d/ds e^{Z(s)} e^{-Z(0)} = Σ_n (ad_{Z(0)})^n Z'(0) / (n + 1)!`. -/
theorem hasDerivAt_exp_mul_exp_neg {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] {Z : ℂ → 𝔸} {V : 𝔸} (hZ : HasDerivAt Z V 0) :
    HasDerivAt (fun s ↦ NormedSpace.exp (Z s) * NormedSpace.exp (-Z 0))
      (BakerCampbellHausdorff.expSubOneDiv ℂ (BakerCampbellHausdorff.ad ℂ (Z 0)) V) 0 := by
  refine (((BakerCampbellHausdorff.hasFDerivAt_exp (𝕂 := ℂ) (Z 0)).comp_hasDerivAt 0
    hZ).mul_const _).congr_deriv ?_
  rw [← exp_mul_expSubOneDiv_neg (BakerCampbellHausdorff.ad ℂ (Z 0)),
    mul_apply_eq_comp, mul_apply_eq_comp,
    BakerCampbellHausdorff.mulLeft_apply, BakerCampbellHausdorff.exp_ad_apply]

/-- **`𝒟` is the derivative of the chart** `A ↦ e^{iaA}U` in the trivialisation by the right
multiplication: `d/ds (e^{iaB(s)}U)(b) (e^{iaB(0)}U)(b)⁻¹ = ia (𝒟B'(0))(b)` for every curve `B` of
`1`-forms which is differentiable at `0`.  Upstream's `hasDerivAt_expMul_add` is the case of a line,
without the trivialisation. -/
theorem hasDerivAt_expMul_mul_inv [NeZero n] (a : ℂ) (U : Config N n) {B : ℂ → Form1 N n}
    {Y : Form1 N n} (hB : HasDerivAt B Y 0) (μ : Fin 4) (x : Site n) :
    HasDerivAt (fun s ↦ ((expMul a (B s) U μ x * (expMul a (B 0) U μ x)⁻¹ : Matˣ) : Mat))
      ((Complex.I * a) • expDeriv a (B 0) Y μ x) 0 := by
  have hb : HasDerivAt (fun s ↦ (Complex.I * a) • B s μ x) ((Complex.I * a) • Y μ x) 0 :=
    (hasDerivAt_pi.1 (hasDerivAt_pi.1 hB μ) x).fun_const_smul (Complex.I * a)
  have hval (s : ℂ) : ((expMul a (B s) U μ x * (expMul a (B 0) U μ x)⁻¹ : Matˣ) : Mat) =
      NormedSpace.exp ((Complex.I * a) • B s μ x) *
        NormedSpace.exp (-((Complex.I * a) • B 0 μ x)) := by
    rw [expMul, expMul, mul_inv_rev, mul_assoc, mul_inv_cancel_left, Units.val_mul, expU_val,
      expU_inv_val]
  have hd : (Complex.I * a) • expDeriv a (B 0) Y μ x =
      BakerCampbellHausdorff.expSubOneDiv ℂ
        (BakerCampbellHausdorff.ad ℂ ((Complex.I * a) • B 0 μ x)) ((Complex.I * a) • Y μ x) :=
    (map_smul (Eop ((Complex.I * a) • B 0 μ x)) _ _).symm
  simp only [hval, hd]
  exact hasDerivAt_exp_mul_exp_neg hb

/-- **`‖𝒟_b - I‖ ≤ 4a‖A(b)‖`** for `a‖A(b)‖ ≤ 1/2`. -/
theorem norm_expDeriv_sub_le {a : ℂ} {A : Form1 N n} {μ : Fin 4} {x : Site n}
    (hA : ‖a‖ * ‖A μ x‖ ≤ 1 / 2) (Y : Form1 N n) :
    ‖expDeriv a A Y μ x - Y μ x‖ ≤ 4 * (‖a‖ * ‖A μ x‖) * ‖Y μ x‖ := by
  have hn : ‖(Complex.I * a) • A μ x‖ = ‖a‖ * ‖A μ x‖ := by
    rw [norm_smul, norm_mul, Complex.norm_I, one_mul]
  have h := (Eop ((Complex.I * a) • A μ x) - 1).le_of_opNorm_le
    (norm_Eop_sub_one_le (hn.trans_le hA)) (Y μ x)
  rwa [hn] at h

/-- **`‖𝒟_b‖ ≤ 2`** for `a‖A(b)‖ ≤ 1/4`. -/
theorem norm_expDeriv_le {a : ℂ} {A : Form1 N n} {μ : Fin 4} {x : Site n}
    (hA : ‖a‖ * ‖A μ x‖ ≤ 1 / 4) (Y : Form1 N n) :
    ‖expDeriv a A Y μ x‖ ≤ 2 * ‖Y μ x‖ := by
  have h := norm_expDeriv_sub_le (hA.trans (by norm_num)) Y
  have h' := mul_le_mul_of_nonneg_right hA (norm_nonneg (Y μ x))
  linarith [norm_sub_norm_le (expDeriv a A Y μ x) (Y μ x)]

variable {G : GaugeGroup N} [NeZero n]

/-- **The divergence through `𝒟`** (Supplement, the proof of `lem:chart-source`, the bound of
`EᵀK`): at the bond `b = (x, x + ae_μ)`,
`‖(𝒟ᵀD^*_{e^{iaA}U}K)(b) - (D^*_U K)(b)‖ ≤ 64γk`, if `‖A‖ ≤ γ`, `aγ ≤ 1/32`, and `‖K‖ ≤ k` on the
bonds and the plaquettes which enter. -/
theorem norm_expDeriv_Ds2_expMul_sub_le [NeZero N] {a γ k : ℝ} (ha : 0 < a) {U : Config N n}
    (hU : LatticeKappa.IsGField G U) {A : Form1 N n} {K : Form2 N n} {μ : Fin 4} {x : Site n}
    (hγ : a * γ ≤ 1 / 32) (hA₀ : ‖A μ x‖ ≤ γ) (hA : ∀ ν, ν ≠ μ → ‖A ν (x - unit n ν)‖ ≤ γ)
    (hK₀ : ∀ ν, ν ≠ μ → ‖K ν μ x‖ ≤ k) (hK : ∀ ν, ν ≠ μ → ‖K ν μ (x - unit n ν)‖ ≤ k) :
    ‖expDeriv (a : ℂ) (-A) (Ds2 (a : ℂ) (expMul (a : ℂ) A U) K) μ x - Ds2 (a : ℂ) U K μ x‖ ≤
      64 * γ * k := by
  obtain ⟨ν₀, hν₀⟩ := exists_ne μ
  have hγ₀ : 0 ≤ γ := (norm_nonneg _).trans hA₀
  have hk₀ : 0 ≤ k := (norm_nonneg _).trans (hK₀ ν₀ hν₀)
  have hna : ‖(a : ℂ)‖ = a := Complex.norm_of_nonneg ha.le
  set W := expMul (a : ℂ) A U
  -- the two divergences differ by `24γk`
  have hdiff : ‖Ds2 (a : ℂ) W K μ x - Ds2 (a : ℂ) U K μ x‖ ≤ 24 * γ * k := by
    have e : Ds2 (a : ℂ) W K μ x - Ds2 (a : ℂ) U K μ x = ∑ ν, if ν ≠ μ then
        Dbw (a : ℂ) W ν (K ν μ) x - Dbw (a : ℂ) U ν (K ν μ) x else 0 := by
      simp only [Ds2, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ν _ ↦ by split_ifs <;> simp
    rw [e]
    refine (norm_sum_ne_le (B := 8 * γ * k) fun ν hν ↦ ?_).trans_eq (by ring)
    refine (RetainedSmallField.dbw_moved_le ha
      ((mul_le_mul_of_nonneg_left (hA ν hν) ha.le).trans hγ) (hU ν (x - unit n ν))
      (K ν μ (x - unit n ν)) (K ν μ x)).trans ?_
    gcongr
    exacts [hA ν hν, hK ν hν]
  -- the divergence at `U` is at most `9k/a`
  have hDU : a * ‖Ds2 (a : ℂ) U K μ x‖ ≤ 9 * k := by
    have h : ‖Ds2 (a : ℂ) U K μ x‖ ≤ 3 * (a⁻¹ * (2 * k + k)) := by
      refine norm_sum_ne_le fun ν hν ↦ (norm_dbw_le (a : ℂ) U ν x _ fun Z ↦ ?_).trans ?_
      · rw [GaugeGroup.opNorm_Ad (hU.val_mem _)]
        linarith [norm_nonneg Z]
      · rw [hna]
        gcongr
        exacts [hK ν hν, hK₀ ν hν]
    refine (mul_le_mul_of_nonneg_left h ha.le).trans_eq ?_
    field_simp
    ring
  have hDW : a * ‖Ds2 (a : ℂ) W K μ x‖ ≤ 10 * k := by
    have h := norm_sub_norm_le (Ds2 (a : ℂ) W K μ x) (Ds2 (a : ℂ) U K μ x)
    have h₁ := mul_le_mul_of_nonneg_left (h.trans hdiff) ha.le
    have h₂ := mul_le_mul_of_nonneg_right hγ hk₀
    linarith
  -- the map `𝒟ᵀ` moves the divergence at `W` by `40γk`
  have hAn : ‖(a : ℂ)‖ * ‖(-A) μ x‖ ≤ 1 / 2 := by
    rw [hna, Pi.neg_apply, Pi.neg_apply, norm_neg]
    linarith [mul_le_mul_of_nonneg_left hA₀ ha.le]
  have hE := norm_expDeriv_sub_le hAn (Ds2 (a : ℂ) W K)
  rw [hna, Pi.neg_apply, Pi.neg_apply, norm_neg] at hE
  calc _ ≤ ‖expDeriv (a : ℂ) (-A) (Ds2 (a : ℂ) W K) μ x - Ds2 (a : ℂ) W K μ x‖ +
        ‖Ds2 (a : ℂ) W K μ x - Ds2 (a : ℂ) U K μ x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 4 * ‖A μ x‖ * (a * ‖Ds2 (a : ℂ) W K μ x‖) + 24 * γ * k :=
        add_le_add (hE.trans_eq (by ring)) hdiff
    _ ≤ 4 * γ * (10 * k) + 24 * γ * k := by gcongr
    _ = _ := by ring

end CoreLean
