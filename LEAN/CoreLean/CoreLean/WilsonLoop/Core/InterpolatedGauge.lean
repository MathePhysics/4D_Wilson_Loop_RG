module

public import CoreLean.ChartLocal
public import CoreLean.ConjAlgebra
public import CoreLean.LAPermReal
public import CoreLean.Psi
public import CoreLean.RelativeAverageCov
public import CoreLean.WilsonLoop.Core.ExcessAtSite
public import CoreLean.ZoneOrbit

/-!
# Interpolation of gauge transformations which carry one family of data to another

Core, `prop:chain-membership`(iii), `def:evaluation-pairs`: the configurations of a chain over a family of pairs are compared with their arguments by a gauge transformation `g = e^{il}` of the centres.  For each member of the family the comparison gives some `g` for which the data `M₁` is `e^{iY}` times the
transform of the data `M₂` by `g`, with `Y` small.  Two such transformations are joined by `g e^{isλ}`, `e^{iλ} = g⁻¹g'`, `0 ≤ s ≤ 1`: since `λ` is covariantly constant up to a multiple of `Y`, every member has the property, with a bound which is a constant times that of `Y`.

## Main statements

* `IsBondGauge`: the relation on one bond.
* `IsBondGauge.change`: it is stable under small changes of the data and of the transformation.
* `IsBondGauge.interpolate`: the interpolation of two transformations.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open ConjAlgebra

variable {N : ℕ} {G : GaugeGroup N}

/-- **The data `M₁` on a bond is near the transform of the data `M₂`** by `g = e^{il}`, whose logarithms at the ends of the bond are `a` and `b`: `M₁ = e^{iY}e^{ia}M₂e^{-ib}` with `Y` in `𝔤^c`, `‖Y‖ ≤ κ`. -/
def IsBondGauge (G : GaugeGroup N) (κ : ℝ) (M₁ M₂ : (Matrix (Fin N) (Fin N) ℂ)ˣ) (a b : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∃ Y ∈ G.lieC, ‖Y‖ ≤ κ ∧ M₁ = expU (Complex.I • Y) * (expU (Complex.I • a) * M₂ * (expU (Complex.I • b))⁻¹)

/-- The logarithm of a product of two exponentials whose exponents nearly cancel. -/
theorem norm_psi_le_two_mul_add {X Y : Matrix (Fin N) (Fin N) ℂ} (hX : ‖X‖ ≤ 1 / 512) (hY : ‖Y‖ ≤ 1 / 512) : ‖psi X Y‖ ≤ 2 * ‖X + Y‖ := by
  have h₀ : psi X (-X) = 0 := by
    have e := congrArg (fun u : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ (u : Matrix (Fin N) (Fin N) ℂ)) (mul_inv_cancel (expU (Complex.I • X)))
    simp only [← RetainedSmallField.expU_neg, Units.val_mul, Units.val_one, expU_val] at e
    rw [psi_eq_Log, smul_neg, e, LogM_one, smul_zero]
  have h := psi_lipschitz (X := X) (Y := -X) (X' := X) (Y' := Y) (hX.trans (by norm_num)) (by rw [norm_neg]; exact hX.trans (by norm_num)) (hX.trans (by norm_num)) (hY.trans (by norm_num))
  rw [h₀, sub_self, sub_zero, sub_zero, norm_zero, mul_zero, zero_add, sub_neg_eq_add, add_comm Y X] at h
  have h₁ := norm_le_norm_add_norm_sub' (psi X Y) (X + Y)
  have h₂ : 256 * (‖X‖ * ‖X + Y‖) ≤ ‖X + Y‖ := by
    have := mul_le_mul_of_nonneg_right hX (norm_nonneg (X + Y))
    linarith only [this, norm_nonneg (X + Y)]
  linarith only [h, h₁, h₂]

theorem expU_I_smul_psi {X Y : Matrix (Fin N) (Fin N) ℂ} (hX : ‖X‖ ≤ 1 / 32) (hY : ‖Y‖ ≤ 1 / 32) : expU (Complex.I • psi X Y) = expU (Complex.I • X) * expU (Complex.I • Y) :=
  Units.ext (exp_I_psi (by linarith only [hX, hY, Real.log_two_gt_d9]))

theorem expU_I_smul_neg (X : Matrix (Fin N) (Fin N) ℂ) : expU (Complex.I • -X) = (expU (Complex.I • X))⁻¹ := by rw [smul_neg, RetainedSmallField.expU_neg]

/-- A small logarithm is determined by its exponential. -/
theorem eq_of_expU_I_smul_eq_of_small {X Y : Matrix (Fin N) (Fin N) ℂ} (hX : ‖X‖ < 1 / 4) (hY : ‖Y‖ < 1 / 4) (h : expU (Complex.I • X) = expU (Complex.I • Y)) : X = Y := by
  have h₁ : psi X 0 = psi Y 0 := by
    have e := congrArg (fun u : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ (u : Matrix (Fin N) (Fin N) ℂ)) h
    simp only [expU_val] at e
    rw [psi_eq_Log, psi_eq_Log, e]
  rwa [psi_zero_right hX, psi_zero_right hY] at h₁

/-- The adjoint of the logarithm of a product. -/
theorem conjTranspose_psi_of_small {X Y : Matrix (Fin N) (Fin N) ℂ} (hX : ‖X‖ ≤ 1 / 32) (hY : ‖Y‖ ≤ 1 / 32) : (psi X Y).conjTranspose = psi X.conjTranspose Y.conjTranspose := by
  have hX' : ‖X.conjTranspose‖ ≤ 1 / 32 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hY' : ‖Y.conjTranspose‖ ≤ 1 / 32 := by rwa [Matrix.l2_opNorm_conjTranspose]
  refine eq_of_expU_I_smul_eq_of_small ?_ ((norm_psi_le_mul (by linarith only [hX', hY'])).trans_lt (by linarith only [hX', hY'])) ?_
  · rw [Matrix.l2_opNorm_conjTranspose]
    exact (norm_psi_le_mul (by linarith only [hX, hY])).trans_lt (by linarith only [hX, hY])
  · rw [← conjU_expU, expU_I_smul_psi hX hY, conjU_mul, conjU_expU, conjU_expU, expU_I_smul_psi hX' hY']

/-- The adjoint action of `e^{iX}` for a small `X`. -/
theorem norm_Ad_expU_I_le {X : Matrix (Fin N) (Fin N) ℂ} (hX : ‖X‖ ≤ 1 / 32) (Z : Matrix (Fin N) (Fin N) ℂ) : ‖Ad (expU (Complex.I • X)) Z‖ ≤ 2 * ‖Z‖ :=
  (norm_Ad_le_two_of_near ((norm_expU_I_smul_sub_one_le_two_mul (hX.trans (by norm_num))).trans (by linarith only [hX])) Z).1

/-- **The interpolation on one bond.**  If `e^{ia}` and `e^{ia'}` at one end, and `e^{ib}` and `e^{ib'}` at the other end, both carry `M₂` near `M₁`, then so do `e^{ia}e^{isλ_a}` and `e^{ib}e^{isλ_b}` for `0 ≤ s ≤ 1`, where `e^{iλ_a} = e^{-ia}e^{ia'}` and `e^{iλ_b} = e^{-ib}e^{ib'}`. -/
theorem IsBondGauge.interpolate (hG : G.LieInput) {κ η : ℝ} {M₁ M₂ : (Matrix (Fin N) (Fin N) ℂ)ˣ} {a b a' b' : Matrix (Fin N) (Fin N) ℂ} (h : IsBondGauge G κ M₁ M₂ a b) (h' : IsBondGauge G κ M₁ M₂ a' b') (hM : ∀ X ∈ G.lieC, Ad M₂ X ∈ G.lieC)
    (hM' : ∀ X, ‖Ad M₂ X‖ ≤ 2 * ‖X‖) (hκ : κ ≤ 1 / 2 ^ 16) (hη : η ≤ 1 / 2 ^ 16) (ha : a ∈ G.lieC) (ha' : a' ∈ G.lieC) (hb : b ∈ G.lieC) (hb' : b' ∈ G.lieC) (na : ‖a‖ ≤ η) (na' : ‖a'‖ ≤ η) (nb : ‖b‖ ≤ η) (nb' : ‖b'‖ ≤ η)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : IsBondGauge G (74 * κ) M₁ M₂ (psi a ((s : ℂ) • psi (-a) a')) (psi b ((s : ℂ) • psi (-b) b')) := by
  obtain ⟨Y, hY, nY, e⟩ := h
  obtain ⟨Y', hY', nY', e'⟩ := h'
  have hneg {X : Matrix (Fin N) (Fin N) ℂ} (hX : X ∈ G.lieC) : -X ∈ G.lieC := (GaugeGroup.lieCSubmodule hG).neg_mem hX
  have hsm {X : Matrix (Fin N) (Fin N) ℂ} (hX : X ∈ G.lieC) : (s : ℂ) • X ∈ G.lieC := (GaugeGroup.lieCSubmodule hG).smul_mem _ hX
  have hsn (X : Matrix (Fin N) (Fin N) ℂ) : ‖(s : ℂ) • X‖ ≤ ‖X‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hs.2
  -- the logarithms of the quotients
  obtain ⟨la, hla⟩ : ∃ la, la = psi (-a) a' := ⟨_, rfl⟩
  obtain ⟨lb, hlb⟩ : ∃ lb, lb = psi (-b) b' := ⟨_, rfl⟩
  have hquot {x x' : Matrix (Fin N) (Fin N) ℂ} (hx : x ∈ G.lieC) (hx' : x' ∈ G.lieC) (nx : ‖x‖ ≤ η) (nx' : ‖x'‖ ≤ η) : psi (-x) x' ∈ G.lieC ∧ ‖psi (-x) x'‖ ≤ 4 * η ∧ expU (Complex.I • psi (-x) x') = (expU (Complex.I • x))⁻¹ * expU (Complex.I • x') := by
    have hn : ‖-x‖ ≤ η := by rwa [norm_neg]
    refine ⟨psi_mem hG (hneg hx) hx' (by linarith only [hn, nx', hη]), ?_, by rw [expU_I_smul_psi (by linarith only [hn, hη]) (by linarith only [nx', hη]), expU_I_smul_neg]⟩
    have h₁ := norm_psi_le_two_mul_add (X := -x) (Y := x') (by linarith only [hn, hη]) (by linarith only [nx', hη])
    linarith only [h₁, norm_add_le (-x) x', hn, nx']
  obtain ⟨la_mem, la_le, la_eq⟩ := hquot ha ha' na na'
  obtain ⟨lb_mem, lb_le, lb_eq⟩ := hquot hb hb' nb nb'
  rw [← hla] at la_mem la_le la_eq ⊢
  rw [← hlb] at lb_mem lb_le lb_eq ⊢
  -- `λ` is covariantly constant up to `q`
  have nY₀ : ‖-Y‖ ≤ κ := by rwa [norm_neg]
  obtain ⟨q₀, hq₀⟩ : ∃ q₀, q₀ = psi (-Y) Y' := ⟨_, rfl⟩
  have q₀_le : ‖q₀‖ ≤ 4 * κ := by
    have h₁ := norm_psi_le_two_mul_add (X := -Y) (Y := Y') (by linarith only [nY₀, hκ]) (by linarith only [nY', hκ])
    rw [hq₀]
    linarith only [h₁, norm_add_le (-Y) Y', nY₀, nY']
  have na₀ : ‖-a‖ ≤ η := by rwa [norm_neg]
  obtain ⟨q, hq⟩ : ∃ q, q = Ad (expU (Complex.I • -a)) q₀ := ⟨_, rfl⟩
  have q_le : ‖q‖ ≤ 8 * κ := by
    have h₁ := norm_Ad_expU_I_le (X := -a) (by linarith only [na₀, hη]) q₀
    rw [hq]
    linarith only [h₁, q₀_le]
  have hP : Ad M₂ lb = psi q la := by
    have nP : ‖Ad M₂ lb‖ ≤ 8 * η := (hM' lb).trans (by linarith only [lb_le])
    have h₁ : expU (Complex.I • Ad M₂ lb) = expU (Complex.I • psi q la) := by
      have e₁ : expU (Complex.I • Ad M₂ lb) = M₂ * expU (Complex.I • lb) * M₂⁻¹ := by rw [← Ad_smul, RelativeAverage.expU_Ad]
      have e₂ : expU (Complex.I • q) = (expU (Complex.I • a))⁻¹ * expU (Complex.I • q₀) * expU (Complex.I • a) := by rw [hq, ← Ad_smul, RelativeAverage.expU_Ad, expU_I_smul_neg, inv_inv]
      have e₃ : expU (Complex.I • q₀) = (expU (Complex.I • Y))⁻¹ * expU (Complex.I • Y') := by rw [hq₀, expU_I_smul_psi (by linarith only [nY₀, hκ]) (by linarith only [nY', hκ]), expU_I_smul_neg]
      rw [expU_I_smul_psi (by linarith only [q_le, hκ]) (by linarith only [la_le, hη]), e₁, e₂, e₃, la_eq, lb_eq]
      have h₂ := e.symm.trans e'
      have h₃ : expU (Complex.I • Y') = expU (Complex.I • Y) * (expU (Complex.I • a) * M₂ * (expU (Complex.I • b))⁻¹) * (expU (Complex.I • a') * M₂ * (expU (Complex.I • b'))⁻¹)⁻¹ := by rw [h₂]; group
      rw [h₃]
      group
    exact eq_of_expU_I_smul_eq_of_small (by linarith only [nP, hη]) ((norm_psi_le_mul (by linarith only [q_le, la_le, hκ, hη])).trans_lt (by linarith only [q_le, la_le, hκ, hη])) h₁
  have hPl : ‖Ad M₂ lb - la‖ ≤ 12 * κ := by
    have h₁ := norm_psi_sub_add_le (Y := q) (Z := la) (by linarith only [q_le, hκ]) (by linarith only [la_le, hη])
    have h₂ : 256 * ‖la‖ * ‖q‖ ≤ 1 / 2 * ‖q‖ := mul_le_mul_of_nonneg_right (by linarith only [la_le, hη]) (norm_nonneg q)
    have h₃ := norm_le_norm_add_norm_sub' (psi q la - la) q
    rw [show psi q la - la - q = psi q la - q - la by abel] at h₃
    rw [hP]
    linarith only [h₁, h₂, h₃, q_le]
  -- the new remainder
  have nP : ‖(s : ℂ) • Ad M₂ lb‖ ≤ 8 * η := (hsn _).trans ((hM' lb).trans (by linarith only [lb_le]))
  have nl : ‖-((s : ℂ) • la)‖ ≤ 4 * η := by
    rw [norm_neg]
    exact (hsn _).trans la_le
  obtain ⟨D, hD⟩ : ∃ D, D = psi ((s : ℂ) • Ad M₂ lb) (-((s : ℂ) • la)) := ⟨_, rfl⟩
  have D_mem : D ∈ G.lieC := by
    rw [hD]
    exact psi_mem hG (hsm (hM _ lb_mem)) (hneg (hsm la_mem)) (by linarith only [nP, nl, hη])
  have D_le : ‖D‖ ≤ 24 * κ := by
    have h₁ := norm_psi_le_two_mul_add (X := (s : ℂ) • Ad M₂ lb) (Y := -((s : ℂ) • la)) (by linarith only [nP, hη]) (by linarith only [nl, hη])
    rw [← sub_eq_add_neg, ← smul_sub] at h₁
    rw [hD]
    linarith only [h₁, hsn (Ad M₂ lb - la), hPl]
  have A_le : ‖Ad (expU (Complex.I • a)) D‖ ≤ 48 * κ := (norm_Ad_expU_I_le (by linarith only [na, hη]) D).trans (by linarith only [D_le])
  have A_mem : Ad (expU (Complex.I • a)) D ∈ G.lieC := GaugeGroup.Ad_expU_mem hG ha D_mem
  refine ⟨psi Y (Ad (expU (Complex.I • a)) D), psi_mem hG hY A_mem (by linarith only [nY, A_le, hκ]), (norm_psi_le_mul (by linarith only [nY, A_le, hκ])).trans (by linarith only [nY, A_le, (norm_nonneg Y).trans nY]), ?_⟩
  have e₁ : expU (Complex.I • (s : ℂ) • Ad M₂ lb) = M₂ * expU (Complex.I • (s : ℂ) • lb) * M₂⁻¹ := by rw [← Ad_smul, ← Ad_smul, RelativeAverage.expU_Ad]
  have e₂ : expU (Complex.I • D) = M₂ * expU (Complex.I • (s : ℂ) • lb) * M₂⁻¹ * (expU (Complex.I • (s : ℂ) • la))⁻¹ := by
    rw [hD, expU_I_smul_psi (by linarith only [nP, hη]) (by linarith only [nl, hη]), e₁, expU_I_smul_neg]
  have e₃ : expU (Complex.I • Ad (expU (Complex.I • a)) D) = expU (Complex.I • a) * expU (Complex.I • D) * (expU (Complex.I • a))⁻¹ := by rw [← Ad_smul, RelativeAverage.expU_Ad]
  rw [expU_I_smul_psi (by linarith only [nY, hκ]) (by linarith only [A_le, hκ]), e₃, e₂, expU_I_smul_psi (by linarith only [na, hη]) ((hsn _).trans (by linarith only [la_le, hη])),
    expU_I_smul_psi (by linarith only [nb, hη]) ((hsn _).trans (by linarith only [lb_le, hη])), e]
  group

/-- A larger bound. -/
theorem IsBondGauge.mono {κ κ' : ℝ} {M₁ M₂ : (Matrix (Fin N) (Fin N) ℂ)ˣ} {a b : Matrix (Fin N) (Fin N) ℂ} (h : IsBondGauge G κ M₁ M₂ a b) (hκ : κ ≤ κ') : IsBondGauge G κ' M₁ M₂ a b := by
  obtain ⟨Y, hY, nY, e⟩ := h
  exact ⟨Y, hY, nY.trans hκ, e⟩

/-- The relation for the adjoint data and the adjoint logarithms. -/
theorem IsBondGauge.conj {κ : ℝ} {M₁ M₂ : (Matrix (Fin N) (Fin N) ℂ)ˣ} {a b : Matrix (Fin N) (Fin N) ℂ} (h : IsBondGauge G κ M₁ M₂ a b) : IsBondGauge G κ (conjU M₁) (conjU M₂) a.conjTranspose b.conjTranspose := by
  obtain ⟨Y, hY, nY, e⟩ := h
  exact ⟨Y.conjTranspose, GaugeGroup.conjTranspose_mem_lieC hY, by rwa [Matrix.l2_opNorm_conjTranspose], by rw [e]; simp only [conjU_mul, conjU_inv, conjU_expU]⟩

/-- **The relation is stable** under small changes of the data and of the transformation. -/
theorem IsBondGauge.change (hG : G.LieInput) {κ δ : ℝ} {M₁ M₂ : (Matrix (Fin N) (Fin N) ℂ)ˣ} {a b a' b' T₁ T₂ : Matrix (Fin N) (Fin N) ℂ} (h : IsBondGauge G κ M₁ M₂ a b) (hM : ∀ X ∈ G.lieC, Ad M₂ X ∈ G.lieC) (hM' : ∀ X, ‖Ad M₂ X‖ ≤ 2 * ‖X‖)
    (hκ : κ ≤ 1 / 2 ^ 12) (hδ : δ ≤ 1 / 2 ^ 12) (ha : a ∈ G.lieC) (ha' : a' ∈ G.lieC) (hb : b ∈ G.lieC) (hb' : b' ∈ G.lieC) (hT₁ : T₁ ∈ G.lieC) (hT₂ : T₂ ∈ G.lieC) (na : ‖a‖ ≤ 1 / 2 ^ 12) (na' : ‖a'‖ ≤ 1 / 2 ^ 12) (nb : ‖b‖ ≤ 1 / 2 ^ 12) (nb' : ‖b'‖ ≤ 1 / 2 ^ 12)
    (nT₁ : ‖T₁‖ ≤ δ) (nT₂ : ‖T₂‖ ≤ δ) (da : ‖a' - a‖ ≤ δ) (db : ‖b' - b‖ ≤ δ) : IsBondGauge G (3 * κ + 40 * δ) (expU (Complex.I • T₁) * M₁) (expU (Complex.I • T₂) * M₂) a' b' := by
  obtain ⟨Y, hY, nY, e⟩ := h
  have hneg {X : Matrix (Fin N) (Fin N) ℂ} (hX : X ∈ G.lieC) : -X ∈ G.lieC := (GaugeGroup.lieCSubmodule hG).neg_mem hX
  have nT : ‖-T₂‖ ≤ δ := by rwa [norm_neg]
  have nn : ‖-a'‖ ≤ 1 / 2 ^ 12 := by rwa [norm_neg]
  have nm : ‖-b‖ ≤ 1 / 2 ^ 12 := by rwa [norm_neg]
  -- the quotient of the transformations at the second end
  obtain ⟨A, hA⟩ : ∃ A, A = Ad M₂ (psi (-b) b') := ⟨_, rfl⟩
  have A_mem : A ∈ G.lieC := by
    rw [hA]
    exact hM _ (psi_mem hG (hneg hb) hb' (by linarith only [nm, nb']))
  have A_le : ‖A‖ ≤ 4 * δ := by
    have h₁ := norm_psi_le_two_mul_add (X := -b) (Y := b') (by linarith only [nm]) (by linarith only [nb'])
    rw [neg_add_eq_sub] at h₁
    rw [hA]
    linarith only [hM' (psi (-b) b'), h₁, db]
  -- the two factors
  obtain ⟨X, hX⟩ : ∃ X, X = psi a A := ⟨_, rfl⟩
  obtain ⟨X', hX'⟩ : ∃ X', X' = psi (-T₂) (-a') := ⟨_, rfl⟩
  have X_mem : X ∈ G.lieC := by
    rw [hX]
    exact psi_mem hG ha A_mem (by linarith only [na, A_le, hδ])
  have X'_mem : X' ∈ G.lieC := by
    rw [hX']
    exact psi_mem hG (hneg hT₂) (hneg ha') (by linarith only [nT, nn, hδ])
  have X_le : ‖X‖ ≤ 1 / 512 := by
    rw [hX]
    exact (norm_psi_le_mul (by linarith only [na, A_le, hδ])).trans (by linarith only [na, A_le, hδ])
  have X'_le : ‖X'‖ ≤ 1 / 512 := by
    rw [hX']
    exact (norm_psi_le_mul (by linarith only [nT, nn, hδ])).trans (by linarith only [nT, nn, hδ])
  have hsum : ‖X + X'‖ ≤ 7 * δ := by
    have h₁ := norm_psi_sub_add_le (Y := a) (Z := A) (by linarith only [na]) (by linarith only [A_le, hδ])
    have h₂ := norm_psi_sub_add_le (Y := -T₂) (Z := -a') (by linarith only [nT, hδ]) (by linarith only [nn])
    rw [← hX] at h₁
    rw [← hX'] at h₂
    have h₃ : 256 * ‖A‖ * ‖a‖ ≤ 256 * ‖A‖ * (1 / 2 ^ 12) := mul_le_mul_of_nonneg_left na (by positivity)
    have h₄ : 256 * ‖-a'‖ * ‖-T₂‖ ≤ 256 * (1 / 2 ^ 12) * ‖-T₂‖ := mul_le_mul_of_nonneg_right (by linarith only [nn]) (norm_nonneg _)
    have h₅ : X + X' = (X - a - A) + (X' - -T₂ - -a') + A + -T₂ + -(a' - a) := by abel
    have h₆ : ‖-(a' - a)‖ ≤ δ := by rwa [norm_neg]
    rw [h₅]
    linarith only [norm_add_le ((X - a - A) + (X' - -T₂ - -a') + A + -T₂) (-(a' - a)), norm_add_le ((X - a - A) + (X' - -T₂ - -a') + A) (-T₂), norm_add_le ((X - a - A) + (X' - -T₂ - -a')) A, norm_add_le (X - a - A) (X' - -T₂ - -a'), h₁, h₂, h₃, h₄, h₆, A_le, nT, (norm_nonneg _).trans nT]
  obtain ⟨W, hW⟩ : ∃ W, W = psi X X' := ⟨_, rfl⟩
  have W_mem : W ∈ G.lieC := by
    rw [hW]
    exact psi_mem hG X_mem X'_mem (by linarith only [X_le, X'_le])
  have W_le : ‖W‖ ≤ 14 * δ := by
    have h₁ := norm_psi_le_two_mul_add X_le X'_le
    rw [hW]
    linarith only [h₁, hsum]
  have hYW : ‖psi Y W‖ ≤ 3 / 2 * (κ + 14 * δ) := (norm_psi_le_mul (by linarith only [nY, W_le, hκ, hδ])).trans (by linarith only [nY, W_le])
  refine ⟨psi T₁ (psi Y W), psi_mem hG hT₁ (psi_mem hG hY W_mem (by linarith only [nY, W_le, hκ, hδ])) (by linarith only [nT₁, hYW, hκ, hδ]), (norm_psi_le_mul (by linarith only [nT₁, hYW, hκ, hδ])).trans (by linarith only [nT₁, hYW, (norm_nonneg Y).trans nY, (norm_nonneg T₁).trans nT₁]), ?_⟩
  have e₁ : expU (Complex.I • A) = M₂ * ((expU (Complex.I • b))⁻¹ * expU (Complex.I • b')) * M₂⁻¹ := by
    rw [hA, ← Ad_smul, RelativeAverage.expU_Ad, expU_I_smul_psi (by linarith only [nm]) (by linarith only [nb']), expU_I_smul_neg]
  have e₂ : expU (Complex.I • W) = expU (Complex.I • a) * expU (Complex.I • A) * ((expU (Complex.I • T₂))⁻¹ * (expU (Complex.I • a'))⁻¹) := by
    rw [hW, expU_I_smul_psi (by linarith only [X_le]) (by linarith only [X'_le]), hX, hX', expU_I_smul_psi (by linarith only [na]) (by linarith only [A_le, hδ]), expU_I_smul_psi (by linarith only [nT, hδ]) (by linarith only [nn]), expU_I_smul_neg, expU_I_smul_neg]
  rw [expU_I_smul_psi (by linarith only [nT₁, hδ]) (by linarith only [hYW, hκ, hδ]), expU_I_smul_psi (by linarith only [nY, hκ]) (by linarith only [W_le, hδ]), e₂, e₁, e]
  group

/-- **The midpoint of a transformation and of an adjoint one is symmetric**: `S(a, b)` with `e^{iS} = e^{ia}e^{iλ/2}`, `e^{iλ} = e^{-ia}e^{ib^*}`, satisfies `S(b, a)^* = S(a, b)`. -/
theorem conjTranspose_midpoint {a b : Matrix (Fin N) (Fin N) ℂ} (ha : ‖a‖ ≤ 1 / 2 ^ 12) (hb : ‖b‖ ≤ 1 / 2 ^ 12) :
    (psi b (((1 / 2 : ℝ) : ℂ) • psi (-b) a.conjTranspose)).conjTranspose = psi a (((1 / 2 : ℝ) : ℂ) • psi (-a) b.conjTranspose) := by
  have ha' : ‖a.conjTranspose‖ ≤ 1 / 2 ^ 12 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hb' : ‖b.conjTranspose‖ ≤ 1 / 2 ^ 12 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hna : ‖-a‖ ≤ 1 / 2 ^ 12 := by rwa [norm_neg]
  have hnb : ‖-b‖ ≤ 1 / 2 ^ 12 := by rwa [norm_neg]
  have hnb' : ‖-b.conjTranspose‖ ≤ 1 / 2 ^ 12 := by rwa [norm_neg]
  have hhalf (X : Matrix (Fin N) (Fin N) ℂ) : ‖((1 / 2 : ℝ) : ℂ) • X‖ = 1 / 2 * ‖X‖ := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  obtain ⟨l, hl⟩ : ∃ l, l = psi (-a) b.conjTranspose := ⟨_, rfl⟩
  have l_le : ‖l‖ ≤ 1 / 2 ^ 10 := by
    rw [hl]
    exact (norm_psi_le_mul (by linarith only [hna, hb'])).trans (by linarith only [hna, hb'])
  have m_le : ‖psi (-b.conjTranspose) a‖ ≤ 1 / 2 ^ 10 := (norm_psi_le_mul (by linarith only [hnb', ha])).trans (by linarith only [hnb', ha])
  have k_le : ‖psi (-b) a.conjTranspose‖ ≤ 1 / 2 ^ 10 := (norm_psi_le_mul (by linarith only [hnb, ha'])).trans (by linarith only [hnb, ha'])
  have el : expU (Complex.I • l) = (expU (Complex.I • a))⁻¹ * expU (Complex.I • b.conjTranspose) := by rw [hl, expU_I_smul_psi (by linarith only [hna]) (by linarith only [hb']), expU_I_smul_neg]
  have hm : psi (-b.conjTranspose) a = -l := by
    refine eq_of_expU_I_smul_eq_of_small (by linarith only [m_le]) (by rw [norm_neg]; linarith only [l_le]) ?_
    rw [expU_I_smul_psi (by linarith only [hnb']) (by linarith only [ha]), expU_I_smul_neg, expU_I_smul_neg, el]
    group
  have hh : expU (Complex.I • l) = expU (Complex.I • ((1 / 2 : ℝ) : ℂ) • l) * expU (Complex.I • ((1 / 2 : ℝ) : ℂ) • l) := by
    rw [← expU_add_of_commute (Commute.refl _), ← smul_add, ← add_smul]
    norm_num
  rw [conjTranspose_psi_of_small (by linarith only [hb]) (by rw [hhalf]; linarith only [k_le]), Matrix.conjTranspose_smul, conjTranspose_psi_of_small (by linarith only [hnb]) (by linarith only [ha']), Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_ofReal, hm, ← hl, smul_neg]
  refine eq_of_expU_I_smul_eq_of_small ((norm_psi_le_mul ?_).trans_lt ?_) ((norm_psi_le_mul ?_).trans_lt ?_) ?_
  · rw [norm_neg, hhalf]; linarith only [hb', l_le]
  · rw [norm_neg, hhalf]; linarith only [hb', l_le]
  · rw [hhalf]; linarith only [ha, l_le]
  · rw [hhalf]; linarith only [ha, l_le]
  · rw [expU_I_smul_psi (by linarith only [hb']) (by rw [norm_neg, hhalf]; linarith only [l_le]), expU_I_smul_psi (by linarith only [ha]) (by rw [hhalf]; linarith only [l_le]), expU_I_smul_neg]
    have h₁ : expU (Complex.I • b.conjTranspose) = expU (Complex.I • a) * expU (Complex.I • l) := by rw [el]; group
    rw [h₁, hh]
    group

end CoreLean.WilsonLoop
