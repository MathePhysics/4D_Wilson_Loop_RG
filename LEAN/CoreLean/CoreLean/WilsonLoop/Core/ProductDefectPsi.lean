module

public import CoreLean.HolderTelescope
public import CoreLean.WilsonLoop.Core.ProductLipschitz
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.ProductDefectField
public import CoreLean.WilsonLoop.GaugeGroup.AdUnitary

/-!
# The field of a product of exponentials of matrices

The defect `Ψ(X, Y) - X - Y` of the function `Ψ(X, Y) = i⁻¹ log(e^{iX} e^{iY})` (`CoreLean.psi`) is
holomorphic on `‖X‖, ‖Y‖ < 1/4`, vanishes for `X = 0` and for `Y = 0`, and is bounded by
`log 3 + 1/2 < 8/5`. So the bounds of `Complex.IsProductDefect` apply to the field
`A = a⁻¹ Ψ(aA₁, aA₂)` with `e^{iaA} = e^{iaA₁} e^{iaA₂}`, with the constants of the Supplement.

## Main definitions

* `LatticePaths.IsU.adLinearIsometry`: `Ad_W` for a unitary `W`, as a linear isometry.
* `psiField a A₁ A₂`: the field `a⁻¹ Ψ(aA₁, aA₂)` on a set of bonds.

## Main statements

* `isProductDefect_psi`: the defect of `Ψ`, with the radius `1/4` and the bound `8/5`.
* `expU_psiField`, `psiField_mem_lieC`, `differentiableOn_psiField`: the first part of
  `lem:product-field`: `A` solves `e^{iaA} = e^{iaA₁} e^{iaA₂}`, has its values in `𝔤ᶜ`, and is
  holomorphic in `A₁` and `A₂`.
* `scale_mul_norm_psiField_sub_sub_le`, `scale_sq_mul_norm_bondDiff_psiField_sub_sub_le`,
  `scale_sq_mul_norm_bondDiff_psiField_sub_sub_sub_le`: the three bounds of `lem:product-field`,
  with transports by unitary matrices.
* `D0_eq_covDiff`, `Transports.bondDiff_eq_bondDiff`: the covariant differences on the lattice are
  those of `LinearIsometry.covDiff` and `LinearIsometry.bondDiff`.

## Implementation notes

The bonds form an arbitrary type `ι`, and the differences are indexed by an arbitrary type `δ`. The
trivial transports of the source are the case `W p = 1`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`), `lem:product-field`, `eq:product-field`.
* Core (`BALABAN_CORE.tex`), `lem:product`, `def:differences`.
-/

public section

open Metric Set

open scoped Matrix.Norms.L2Operator

namespace CoreLean

variable {N n : ℕ}

/-! ### The adjoint action of a unitary matrix as an isometry -/

/-- `Ad_W` for a unitary matrix `W`, as a linear isometry of the matrices with the operator norm. -/
@[expose] noncomputable def LatticePaths.IsU.adLinearIsometry {W : (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hW : LatticePaths.IsU W) : Matrix (Fin N) (Fin N) ℂ →ₗᵢ[ℂ] Matrix (Fin N) (Fin N) ℂ where
  toLinearMap := (AdCLE W).toLinearMap
  norm_map' X := by
    change ‖(W : Matrix (Fin N) (Fin N) ℂ) * X * ((W⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)‖ = ‖X‖
    rw [CStarRing.norm_mul_mem_unitary _ hW.inv, CStarRing.norm_mem_unitary_mul _ hW]

@[simp]
theorem LatticePaths.IsU.adLinearIsometry_apply {W : (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hW : LatticePaths.IsU W) (X : Matrix (Fin N) (Fin N) ℂ) : hW.adLinearIsometry X = Ad W X :=
  rfl

/-- The covariant difference `D_U ψ` of a function on the sites (Core, `def:differences`) is the
difference along a bond with the isometric transport `Ad_{U(b)}`. -/
theorem D0_eq_covDiff {U : Config N n} (hU : U.IsGaugeField) (a : ℂ) (ψ : Form0 N n) (μ : Fin 4)
    (x : Site n) :
    D0 a U ψ μ x =
      (LatticePaths.IsU.adLinearIsometry (hU μ x)).covDiff a (ψ x) (ψ (x + unit n μ)) :=
  rfl

/-- The difference along a bond of the lattice, `Ad_{U(b)} f(b₊) - f(b₋)`, is the case of the
spacing `1` of `LinearIsometry.bondDiff`. -/
theorem Transports.bondDiff_eq_bondDiff [NeZero n] {U : Config N n} (hU : U.IsGaugeField)
    (f : Site n → Matrix (Fin N) (Fin N) ℂ) (b : Bond n) :
    Transports.bondDiff U f b = LinearIsometry.bondDiff
      (fun b ↦ (LatticePaths.val_isU hU b).adLinearIsometry) (1 : ℂ) Bond.site Bond.plus f b := by
  simp [Transports.bondDiff, LinearIsometry.bondDiff_apply, LinearIsometry.covDiff]

namespace WilsonLoop

/-! ### The defect of `Ψ` -/

variable {X Y : Matrix (Fin N) (Fin N) ℂ}

/-- `‖Ψ(X, Y)‖ ≤ log 3` for `‖X‖, ‖Y‖ < 1/4` (Supplement, the proof of `lem:product-field`). -/
theorem norm_psi_le_log_three (hX : ‖X‖ < 1 / 4) (hY : ‖Y‖ < 1 / 4) :
    ‖psi X Y‖ ≤ Real.log 3 := by
  have hb := BakerCampbellHausdorff.norm_bch_le (𝕂 := ℂ) (X := Complex.I • X) (Y := Complex.I • Y)
    (by simpa only [CoreLean.norm_I_smul] using norm_add_norm_lt_log_two hX hY)
  rw [CoreLean.norm_I_smul, CoreLean.norm_I_smul] at hb
  rw [psi, norm_smul, norm_neg, Complex.norm_I, one_mul]
  have hexp : Real.exp (‖X‖ + ‖Y‖) ≤ 5 / 3 := by
    refine (Real.exp_le_exp.2 (by linarith : ‖X‖ + ‖Y‖ ≤ 1 / 2)).trans ?_
    have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    exact le_of_sq_le_sq (by linarith [Real.exp_one_lt_d9]) (by norm_num)
  calc _ ≤ -Real.log (2 - Real.exp (‖X‖ + ‖Y‖)) := hb
    _ ≤ -Real.log (1 / 3) := by gcongr; linarith
    _ = Real.log 3 := by rw [one_div, Real.log_inv, neg_neg]

/-- **The defect of the product of exponentials** (Supplement, the proof of `lem:product-field`):
`f(X, Y) = Ψ(X, Y) - X - Y` is holomorphic on `‖X‖, ‖Y‖ < 1/4`, vanishes for `X = 0` and for
`Y = 0`, and `‖f‖ ≤ log 3 + 1/2 < 8/5`. -/
theorem isProductDefect_psi : Complex.IsProductDefect
    (fun w : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ ↦ psi w.1 w.2 - w.1 - w.2)
      (1 / 4) (8 / 5) := by
  have h := Complex.IsProductDefect.of_product (differentiableOn_psi (N := N))
    (fun X hX Y hY ↦ norm_psi_le_log_three (mem_ball_zero_iff.1 hX) (mem_ball_zero_iff.1 hY))
    (fun X hX ↦ psi_zero_right (mem_ball_zero_iff.1 hX))
    (fun Y hY ↦ psi_zero_left (mem_ball_zero_iff.1 hY))
  exact { h with
    norm_le := fun X hX Y hY ↦ (h.norm_le X hX Y hY).trans (by linarith [Real.log_three_lt_d9]) }

/-- **The defect of `Ψ` commutes with `Ad_W`** for a unitary `W` (Supplement, the proof of
`lem:product-field`: `f(Ad_g X, Ad_g Y) = Ad_g f(X, Y)`). -/
theorem psi_sub_sub_adLinearIsometry {W : (Matrix (Fin N) (Fin N) ℂ)ˣ} (hW : LatticePaths.IsU W)
    (X Y : Matrix (Fin N) (Fin N) ℂ) :
    psi (hW.adLinearIsometry X) (hW.adLinearIsometry Y) - hW.adLinearIsometry X -
      hW.adLinearIsometry Y = hW.adLinearIsometry (psi X Y - X - Y) := by
  simp only [LatticePaths.IsU.adLinearIsometry_apply, Ad_sub, Ad_psi]

/-! ### The field of a product -/

variable {ι δ : Type*} {a c ϱ₁ ϱ₂ : ℝ} {A₁ A₂ : ι → Matrix (Fin N) (Fin N) ℂ}

/-- **The field of a product** (Supplement, `lem:product-field`): `A(b) = a⁻¹ Ψ(aA₁(b), aA₂(b))`. -/
@[expose] noncomputable def psiField (a : ℝ) (A₁ A₂ : ι → Matrix (Fin N) (Fin N) ℂ) (b : ι) :
    Matrix (Fin N) (Fin N) ℂ :=
  (a : ℂ)⁻¹ • psi ((a : ℂ) • A₁ b) ((a : ℂ) • A₂ b)

/-- `A - A₁ - A₂` is the field `a⁻¹ f(aA₁, aA₂)` of the defect `f` of `Ψ`. -/
theorem psiField_sub_sub (ha : a ≠ 0) (A₁ A₂ : ι → Matrix (Fin N) (Fin N) ℂ) :
    psiField a A₁ A₂ - A₁ - A₂ =
      Complex.productField (fun w ↦ psi w.1 w.2 - w.1 - w.2) a A₁ A₂ := by
  ext1 b
  have h := Complex.add_add_scaledDefect ha (fun w ↦ psi w.1 w.2) (A₁ b) (A₂ b)
  rw [Pi.sub_apply, Pi.sub_apply, psiField, ← h, Complex.productField_apply]
  abel

/-- **`e^{iaA} = e^{iaA₁} e^{iaA₂}`** (Supplement, `lem:product-field`). -/
theorem expU_psiField (ha : 0 < a) {b : ι} (h₁ : a * ‖A₁ b‖ < 1 / 4) (h₂ : a * ‖A₂ b‖ < 1 / 4) :
    expU ((Complex.I * (a : ℂ)) • psiField a A₁ A₂ b) =
      expU ((Complex.I * (a : ℂ)) • A₁ b) * expU ((Complex.I * (a : ℂ)) • A₂ b) :=
  expU_inv_smul_psi ha h₁ h₂

/-- **The field of a product has its values in `𝔤ᶜ`** (Supplement, `lem:product-field`). -/
theorem psiField_mem_lieC {G : GaugeGroup N} (hG : G.LieInput) (ha : 0 ≤ a) {b : ι}
    (hA₁ : A₁ b ∈ G.lieC) (hA₂ : A₂ b ∈ G.lieC) (h₁ : a * ‖A₁ b‖ < 1 / 4)
    (h₂ : a * ‖A₂ b‖ < 1 / 4) : psiField a A₁ A₂ b ∈ G.lieC :=
  (GaugeGroup.lieCSubmodule hG).smul_mem _ <| psi_mem_lieC hG
    ((GaugeGroup.lieCSubmodule hG).smul_mem _ hA₁) ((GaugeGroup.lieCSubmodule hG).smul_mem _ hA₂)
    (by rwa [Complex.norm_ofReal_smul_of_nonneg ha])
    (by rwa [Complex.norm_ofReal_smul_of_nonneg ha])

/-- **The field of a product is holomorphic in the two fields** (Supplement, `lem:product-field`),
at each bond, as a function of the two values there. For finitely many bonds this is the holomorphy
of `psiField a A₁ A₂` in the pair `(A₁, A₂)`, by composition with the evaluation at the bond. -/
theorem differentiableOn_psiField (ha : 0 ≤ a) :
    DifferentiableOn ℂ (fun w : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ ↦
      (a : ℂ)⁻¹ • psi ((a : ℂ) • w.1) ((a : ℂ) • w.2))
      {w | a * ‖w.1‖ < 1 / 4 ∧ a * ‖w.2‖ < 1 / 4} := by
  refine (differentiableOn_psi.comp (f := fun w : Matrix (Fin N) (Fin N) ℂ ×
    Matrix (Fin N) (Fin N) ℂ ↦ ((a : ℂ) • w.1, (a : ℂ) • w.2))
    ((differentiable_fst.const_smul (a : ℂ)).prodMk
      (differentiable_snd.const_smul (a : ℂ))).differentiableOn fun w hw ↦ ?_).const_smul (a : ℂ)⁻¹
  exact ⟨(Complex.ofReal_smul_mem_ball_zero_iff ha).2 hw.1,
    (Complex.ofReal_smul_mem_ball_zero_iff ha).2 hw.2⟩

/-- The nonnegativity of the bounds, from a bond. -/
private theorem mul_nonneg_of_bounds (hc : 0 ≤ c) (h₁ : ∀ b, c * ‖A₁ b‖ ≤ ϱ₁)
    (h₂ : ∀ b, c * ‖A₂ b‖ ≤ ϱ₂) (b : ι) : 0 ≤ ϱ₁ * ϱ₂ :=
  mul_nonneg ((mul_nonneg hc (norm_nonneg _)).trans (h₁ b))
    ((mul_nonneg hc (norm_nonneg _)).trans (h₂ b))

/-- **`eq:product-field`, the first bound** (Supplement, `lem:product-field`): if `c ‖A_k‖ ≤ ϱ_k`
with `ϱ_k ≤ 1/8` at a scale `c ≥ a`, then `c ‖A - A₁ - A₂‖ ≤ 26 (a / c) ϱ₁ ϱ₂`. -/
theorem scale_mul_norm_psiField_sub_sub_le (ha : 0 < a) (hac : a ≤ c) (hϱ₁ : ϱ₁ ≤ 1 / 8)
    (hϱ₂ : ϱ₂ ≤ 1 / 8) (h₁ : ∀ b, c * ‖A₁ b‖ ≤ ϱ₁) (h₂ : ∀ b, c * ‖A₂ b‖ ≤ ϱ₂) (b : ι) :
    c * ‖(psiField a A₁ A₂ - A₁ - A₂) b‖ ≤ 26 * (a / c) * (ϱ₁ * ϱ₂) := by
  have hc := ha.trans_le hac
  have hϱ := mul_nonneg_of_bounds hc.le h₁ h₂ b
  rw [psiField_sub_sub ha.ne']
  refine (isProductDefect_psi.scale_mul_norm_productField_le (by norm_num) ha hac
    (by linarith) (by linarith) h₁ h₂ b).trans ?_
  gcongr
  norm_num

section Differences

variable {src tgt : δ → ι} {W : δ → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  (hW : ∀ p, LatticePaths.IsU (W p))

/-- **`eq:product-field`, the second bound** (Supplement, `lem:product-field`), for the differences
with the transports `Ad_{W(p)}`, `W(p)` unitary: if also `c² ‖∇A_k‖ ≤ ϱ_k`, then
`c² ‖∇(A - A₁ - A₂)‖ ≤ 104 (a / c) ϱ₁ ϱ₂`. -/
theorem scale_sq_mul_norm_bondDiff_psiField_sub_sub_le (ha : 0 < a) (hac : a ≤ c)
    (hϱ₁ : ϱ₁ ≤ 1 / 8) (hϱ₂ : ϱ₂ ≤ 1 / 8) (h₁ : ∀ b, c * ‖A₁ b‖ ≤ ϱ₁)
    (h₂ : ∀ b, c * ‖A₂ b‖ ≤ ϱ₂)
    (hd₁ : ∀ p, c ^ 2 * ‖LinearIsometry.bondDiff (fun p ↦ (hW p).adLinearIsometry) (a : ℂ)
      src tgt A₁ p‖ ≤ ϱ₁)
    (hd₂ : ∀ p, c ^ 2 * ‖LinearIsometry.bondDiff (fun p ↦ (hW p).adLinearIsometry) (a : ℂ)
      src tgt A₂ p‖ ≤ ϱ₂) (p : δ) :
    c ^ 2 * ‖LinearIsometry.bondDiff (fun p ↦ (hW p).adLinearIsometry) (a : ℂ) src tgt
      (psiField a A₁ A₂ - A₁ - A₂) p‖ ≤ 104 * (a / c) * (ϱ₁ * ϱ₂) := by
  have hc := ha.trans_le hac
  have hϱ := mul_nonneg_of_bounds hc.le h₁ h₂ (src p)
  rw [psiField_sub_sub ha.ne']
  refine (isProductDefect_psi.scale_sq_mul_norm_bondDiff_productField_le (by norm_num) ha hac
    (by linarith) (by linarith) (fun p X _ Y _ ↦ psi_sub_sub_adLinearIsometry (hW p) X Y)
    h₁ h₂ hd₁ hd₂ p).trans ?_
  gcongr
  norm_num

/-- **The third bound of `lem:product-field`** (Supplement): the Hölder quotient of exponent `β` at
the scale `c` of `c² ∇(A - A₁ - A₂)` is at most `208 (a / c)^{1 - β} ϱ₁ ϱ₂`, for two differences at
a distance `d ≥ a`, compared through any isometry `S`. -/
theorem scale_sq_mul_norm_bondDiff_psiField_sub_sub_sub_le (ha : 0 < a) (hac : a ≤ c)
    (hϱ₁ : ϱ₁ ≤ 1 / 8) (hϱ₂ : ϱ₂ ≤ 1 / 8) (h₁ : ∀ b, c * ‖A₁ b‖ ≤ ϱ₁)
    (h₂ : ∀ b, c * ‖A₂ b‖ ≤ ϱ₂)
    (hd₁ : ∀ p, c ^ 2 * ‖LinearIsometry.bondDiff (fun p ↦ (hW p).adLinearIsometry) (a : ℂ)
      src tgt A₁ p‖ ≤ ϱ₁)
    (hd₂ : ∀ p, c ^ 2 * ‖LinearIsometry.bondDiff (fun p ↦ (hW p).adLinearIsometry) (a : ℂ)
      src tgt A₂ p‖ ≤ ϱ₂) {β d : ℝ} (hβ : 0 ≤ β) (hd : a ≤ d)
    (S : Matrix (Fin N) (Fin N) ℂ →ₗᵢ[ℂ] Matrix (Fin N) (Fin N) ℂ) (p q : δ) :
    c ^ 2 * ‖S (LinearIsometry.bondDiff (fun p ↦ (hW p).adLinearIsometry) (a : ℂ) src tgt
        (psiField a A₁ A₂ - A₁ - A₂) q) -
      LinearIsometry.bondDiff (fun p ↦ (hW p).adLinearIsometry) (a : ℂ) src tgt
        (psiField a A₁ A₂ - A₁ - A₂) p‖ ≤
      208 * (a / c) ^ (1 - β) * (ϱ₁ * ϱ₂) * (d / c) ^ β := by
  have hc := ha.trans_le hac
  have hϱ := mul_nonneg_of_bounds hc.le h₁ h₂ (src p)
  have hd' := ha.trans_le hd
  rw [psiField_sub_sub ha.ne']
  refine (isProductDefect_psi.scale_sq_mul_norm_bondDiff_productField_sub_le (by norm_num) ha hac
    (by linarith) (by linarith) (fun p X _ Y _ ↦ psi_sub_sub_adLinearIsometry (hW p) X Y)
    h₁ h₂ hd₁ hd₂ hβ hd S p q).trans ?_
  gcongr
  norm_num

end Differences

end WilsonLoop

end CoreLean
