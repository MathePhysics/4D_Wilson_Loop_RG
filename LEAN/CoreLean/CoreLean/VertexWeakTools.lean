/-
Tools for `eq:vertex-weak` of BALABAN_CORE.tex (`lem:vertex`, the terms with `λ₁`): "shifting the sites and transporting".
The pairing is `⟨f, g⟩ = Σ_x a⁴ ntr(f(x)g(x))` (`pair0`).

* `ntr_brk_mul`: `ntr([P, Q]R) = ntr(P[Q, R])`;
* `Dbw_eq_neg_Ad`: `(D^*_μv)(x) = -Ad_{U(x - e_μ, x)}^{-1}(D_μv)(x - e_μ)`;
* `pair0_Dbw_shift` (a backward difference of `λ₁` paired with `Z`): `⟨D^*_μλ, Z⟩ = ⟨D_μλ, -Ad_{U_μ}Z(· + e_μ)⟩`;
* `pair0_aDbw` (`a D^*_μf` is a difference of two values of `f`): `⟨aD^*_μf, Z⟩ = ⟨f, Ad_{U_μ}Z(· + e_μ) - Z⟩`;
* `pair0_aDfw` (`a D_νf`): `⟨aD_νf, Z⟩ = ⟨f, Ad_{U_ν(· - e_ν)}^{-1}Z(· - e_ν) - Z⟩`;
* `pair0_curv` (the antisymmetric second differences, `eq:curvature-commutator`): `⟨(DDλ)_{μν}, Z⟩ = ⟨λ, κ_{μν}(Z)⟩` with
  `κ_{μν}(Z)(x) = a^{-2}Ad_γ^{-1}(Ad_{U(∂p)}^{-1}Z - Z)` at `x - e_μ - e_ν`.
-/
module

public import CoreLean.VertexAlgebra

@[expose] public section

open Matrix Complex
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ} [NeZero n] (a : ℂ)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- `ntr([P, Q]R) = ntr(P[Q, R])`. -/
lemma ntr_brk_mul (P Q R : Mat) : ntr (brk P Q * R) = ntr (P * brk Q R) := by
  simp only [brk, Matrix.sub_mul, Matrix.mul_sub, ntr_sub, Matrix.mul_assoc]
  rw [ntr_mul_comm Q (P * R), Matrix.mul_assoc]

/-- `(D^*_μv)(x) = -Ad_{U(x - e_μ, x)}^{-1}(D_μv)(x - e_μ)`. -/
lemma Dbw_eq_neg_Ad (U : Config N n) (μ : Fin 4) (v : Form0 N n) (x : Site n) :
    Dbw a U μ v x = -Ad (U μ (x - unit n μ))⁻¹ (Dfw a U μ v (x - unit n μ)) := by
  have hv : U.val ⟨x, μ, false⟩ = (U μ (x - unit n μ))⁻¹ := rfl
  simp only [Dbw, Dfw, hv, sub_add_cancel, Ad_smul, Ad_sub, Ad_inv_Ad]
  module


lemma pair0_sub_right' (l l' l'' : Form0 N n) :
    pair0 a l (fun x => l' x - l'' x) = pair0 a l l' - pair0 a l l'' := by
  unfold pair0
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_sub, ntr_sub, mul_sub]

/-- `ntr(c(Ad_P(Ad_γL) - Ad_γL)Z) = ntr(L·cAd_γ^{-1}(Ad_P^{-1}Z - Z))`. -/
lemma ntr_curv (P γ : GLN) (L Z : Mat) (c : ℂ) :
    ntr ((c • (Ad P (Ad γ L) - Ad γ L)) * Z) = ntr (L * (c • Ad γ⁻¹ (Ad P⁻¹ Z - Z))) := by
  rw [Matrix.smul_mul, ntr_smul, Matrix.mul_smul, ntr_smul, Matrix.sub_mul, ntr_sub, ntr_Ad_mul, ← ntr_sub,
    ← Matrix.mul_sub, ntr_Ad_mul]

/-- **A backward difference paired**: `⟨D^*_μλ, Z⟩ = ⟨D_μλ, -Ad_{U_μ}Z(· + e_μ)⟩`. -/
lemma pair0_Dbw_shift (U : Config N n) (μ : Fin 4) (l Z : Form0 N n) :
    pair0 a (Dbw a U μ l) Z = pair0 a (Dfw a U μ l) (fun x => -Ad (U μ x) (Z (x + unit n μ))) := by
  unfold pair0
  refine Fintype.sum_equiv (Equiv.subRight (unit n μ)) _ _ fun x => ?_
  simp only [Equiv.subRight_apply, sub_add_cancel]
  rw [Dbw_eq_neg_Ad, Matrix.neg_mul, ntr_neg, ntr_Ad_mul, inv_inv, Matrix.mul_neg, ntr_neg]

/-- **`aD^*_μf` paired**: `⟨aD^*_μf, Z⟩ = ⟨f, Ad_{U_μ}Z(· + e_μ) - Z⟩`. -/
lemma pair0_aDbw (ha : a ≠ 0) (U : Config N n) (μ : Fin 4) (f Z : Form0 N n) :
    pair0 a (fun x => a • Dbw a U μ f x) Z = pair0 a f (fun x => Ad (U μ x) (Z (x + unit n μ)) - Z x) := by
  have e1 : (fun x => a • Dbw a U μ f x) = fun x => Ad (U μ (x - unit n μ))⁻¹ (f (x - unit n μ)) - f x :=
    funext fun x => by
      have hv : U.val ⟨x, μ, false⟩ = (U μ (x - unit n μ))⁻¹ := rfl
      simp only [Dbw, hv, smul_smul, mul_inv_cancel₀ ha, one_smul]
  have h : pair0 a (fun x => Ad (U μ (x - unit n μ))⁻¹ (f (x - unit n μ))) Z =
      pair0 a f (fun x => Ad (U μ x) (Z (x + unit n μ))) := by
    unfold pair0
    refine Fintype.sum_equiv (Equiv.subRight (unit n μ)) _ _ fun x => ?_
    simp only [Equiv.subRight_apply, sub_add_cancel]
    rw [ntr_Ad_mul, inv_inv]
  rw [e1, pair0_sub_left, pair0_sub_right', h]

/-- **`aD_νf` paired**: `⟨aD_νf, Z⟩ = ⟨f, Ad_{U_ν(· - e_ν)}^{-1}Z(· - e_ν) - Z⟩`. -/
lemma pair0_aDfw (ha : a ≠ 0) (U : Config N n) (ν : Fin 4) (f Z : Form0 N n) :
    pair0 a (fun x => a • Dfw a U ν f x) Z =
      pair0 a f (fun x => Ad (U ν (x - unit n ν))⁻¹ (Z (x - unit n ν)) - Z x) := by
  have e1 : (fun x => a • Dfw a U ν f x) = fun x => Ad (U ν x) (f (x + unit n ν)) - f x :=
    funext fun x => by simp only [Dfw, smul_smul, mul_inv_cancel₀ ha, one_smul]
  have h : pair0 a (fun x => Ad (U ν x) (f (x + unit n ν))) Z =
      pair0 a f (fun x => Ad (U ν (x - unit n ν))⁻¹ (Z (x - unit n ν))) := by
    unfold pair0
    refine Fintype.sum_equiv (Equiv.addRight (unit n ν)) _ _ fun x => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    rw [ntr_Ad_mul]
  rw [e1, pair0_sub_left, pair0_sub_right', h]

/-- The transposed curvature term `κ_{μν}(Z)`. -/
def kappaT (U : Config N n) (μ ν : Fin 4) (Z : Form0 N n) : Form0 N n := fun x =>
  (a ^ 2)⁻¹ • Ad (U ν (x - unit n μ - unit n ν) * U μ (x - unit n μ - unit n ν + unit n ν))⁻¹
    (Ad (plaq U μ ν (x - unit n μ - unit n ν))⁻¹ (Z (x - unit n μ - unit n ν)) - Z (x - unit n μ - unit n ν))

/-- **The antisymmetric second differences paired**: `⟨(D_UD_Uλ)_{μν}, Z⟩ = ⟨λ, κ_{μν}(Z)⟩`. -/
lemma pair0_curv (U : Config N n) (μ ν : Fin 4) (l Z : Form0 N n) :
    pair0 a (fun x => D1 a U (D0 a U l) μ ν x) Z = pair0 a l (kappaT a U μ ν Z) := by
  unfold pair0
  refine Fintype.sum_equiv (Equiv.addRight (unit n μ + unit n ν)) _ _ fun x => ?_
  rw [Equiv.coe_addRight]
  show a ^ 4 * ntr (D1 a U (D0 a U l) μ ν x * Z x) = _
  rw [D1_D0]
  have hx : x + (unit n μ + unit n ν) - unit n μ - unit n ν = x := by abel
  have hx3 : x + unit n μ + unit n ν = x + (unit n μ + unit n ν) := by abel
  unfold kappaT
  rw [hx, hx3, ntr_curv]

end CoreLean

end
