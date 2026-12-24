/-
`lem:vector-commutator`(ii) of BALABAN_CORE.tex, the divergence form of `K(h)` on `1`-forms, for the torus as the
Dirichlet domain (no boundary terms `β`): "We apply `eq:second-order-commutator` to the ten products … Each gives two
forms `g ≔ (∂h)Tu` on `T^{(0)}`, with `‖g(z)‖ ≤ 2m_h sup‖A‖`, and a difference `𝒟g`. … `s(A)_μ` is the sum … of the ten
terms `±(∂₂∂₁h)T₂T₁u`, … of the ten terms `∓(∂₁h)κ₁₂u`, … and of the curvature and the constraint terms." The value
`(κ₁₂u)(x)` is `a₀⁻¹(Ad_{𝐔(γ)} - Ad_{𝐔(γ')})u(x'')` for the two paths of two bonds from `x` to `x''`, bounded by the
holonomy `𝐔(γ')⁻¹𝐔(γ)` of the plaquette.

* `divPart`, `restPart`, `commDD_div`; `Kvec_div`: `K(h)A = Σ(the twenty differences 𝒟g) + s(A)`;
* `norm_gpart_le`: `‖(∂h)Tu‖ ≤ 2m‖u‖`; `norm_kappa_le`: `‖κ₁₂u(x)‖ ≤ 4c|a|⁻¹w‖u(x'')‖`;
* `norm_restPart_le`.
-/
module

public import CoreLean.WalkVecDecomp
public import CoreLean.CurrentExpansion

@[expose] public section

open Matrix Complex
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkCommutators

variable {N : ℕ} (a : ℂ)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {X : Type*}

/-- The two differences of `eq:second-order-commutator`: `-𝒟₂((∂₁h)T₁u) - 𝒟₁((∂₂h)T₂u)`. -/
def divPart (S₁ S₂ : Shift N X) (h : X → ℂ) (u : X → Mat) : X → Mat :=
  -S₂.D a (mulF (dF a S₁.σ h) (S₁.T u)) - S₁.D a (mulF (dF a S₂.σ h) (S₂.T u))

/-- The rest of `eq:second-order-commutator`: `(∂₂∂₁h)T₂T₁u - (∂₁h)κ₁₂u`. -/
def restPart (S₁ S₂ : Shift N X) (h : X → ℂ) (u : X → Mat) : X → Mat :=
  mulF (dF a S₂.σ (dF a S₁.σ h)) (S₂.T (S₁.T u)) - mulF (dF a S₁.σ h) (kappa a S₁ S₂ u)

lemma commDD_div (S₁ S₂ : Shift N X) (h : X → ℂ) (u : X → Mat) :
    commDD a S₁ S₂ h u = divPart a S₁ S₂ h u + restPart a S₁ S₂ h u := by
  unfold commDD divPart restPart
  rw [comm_DD_second]
  abel

variable {n : ℕ} [NeZero n] {G : GaugeGroup N}

/-- **`lem:vector-commutator`(ii), the identity**: `(K(h)A)_μ` is the sum of the twenty differences of the forms
`(∂h)Tu` and of `s(A)_μ`, the ten rests, the curvature and the constraint commutators. -/
theorem Kvec_div [NeZero N] (hG : G.LieInput) (U : Config N n) (O : Form1 N n →ₗ[ℂ] Form1 N n)
    (h : Site n → ℂ) (A : Form1 N n) (μ : Fin 4) (x : Site n) :
    h x • (hessOp a hG U A μ x + D0 a U (Ds1 a U A) μ x + O A μ x) -
        (hessOp a hG U (mulF1 h A) μ x + D0 a U (Ds1 a U (mulF1 h A)) μ x + O (mulF1 h A) μ x) =
      ((∑ ν, if ν ≠ μ then divPart a (sBw U ν) (sFw U ν) h (A μ) x - divPart a (sBw U ν) (sFw U μ) h (A ν) x
        else 0) + ∑ ν, divPart a (sFw U μ) (sBw U ν) h (A ν) x) +
      (((∑ ν, if ν ≠ μ then restPart a (sBw U ν) (sFw U ν) h (A μ) x - restPart a (sBw U ν) (sFw U μ) h (A ν) x
        else 0) + ∑ ν, restPart a (sFw U μ) (sBw U ν) h (A ν) x) +
      (h x • hessOp' a hG U A μ x - hessOp' a hG U (mulF1 h A) μ x) +
      (h x • O A μ x - O (mulF1 h A) μ x)) := by
  rw [Kvec_decomp]
  simp only [commDD_div, Pi.add_apply]
  have e1 : (∑ ν, if ν ≠ μ then divPart a (sBw U ν) (sFw U ν) h (A μ) x + restPart a (sBw U ν) (sFw U ν) h (A μ) x -
        (divPart a (sBw U ν) (sFw U μ) h (A ν) x + restPart a (sBw U ν) (sFw U μ) h (A ν) x) else 0) =
      (∑ ν, if ν ≠ μ then divPart a (sBw U ν) (sFw U ν) h (A μ) x - divPart a (sBw U ν) (sFw U μ) h (A ν) x
        else 0) +
      (∑ ν, if ν ≠ μ then restPart a (sBw U ν) (sFw U ν) h (A μ) x - restPart a (sBw U ν) (sFw U μ) h (A ν) x
        else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    split_ifs <;> abel
  rw [e1, Finset.sum_add_distrib]
  abel

/-- **The forms `g = (∂h)Tu`**: `‖g(z)‖ ≤ 2m‖u(σz)‖` when `|∂h(z)| ≤ m` and the transport at `z` at most doubles
the norms. -/
lemma norm_gpart_le (S : Shift N X) (h : X → ℂ) (u : X → Mat) (z : X) {m : ℝ}
    (hm : ‖dF a S.σ h z‖ ≤ m) (hW : ∀ Z : Mat, ‖Ad (S.W z) Z‖ ≤ 2 * ‖Z‖) :
    ‖mulF (dF a S.σ h) (S.T u) z‖ ≤ 2 * m * ‖u (S.σ z)‖ := by
  have e : mulF (dF a S.σ h) (S.T u) z = dF a S.σ h z • Ad (S.W z) (u (S.σ z)) := rfl
  rw [e, norm_smul]
  calc ‖dF a S.σ h z‖ * ‖Ad (S.W z) (u (S.σ z))‖ ≤ m * (2 * ‖u (S.σ z)‖) :=
        mul_le_mul hm (hW _) (norm_nonneg _) ((norm_nonneg _).trans hm)
    _ = 2 * m * ‖u (S.σ z)‖ := by ring

/-- **`κ₁₂` and the holonomy of the plaquette**: if the two shifts commute at `x`, the transport `P'` along the second
path changes the norms by a factor of at most `c`, and the holonomy `P'⁻¹P` has `‖P'⁻¹P - 1‖ ≤ w` and an inverse of
norm at most `2`, then `‖(κ₁₂u)(x)‖ ≤ 4c|a|⁻¹w‖u(x'')‖`. -/
lemma norm_kappa_le (S₁ S₂ : Shift N X) (u : X → Mat) (x : X) {c w : ℝ} (hc0 : 0 ≤ c)
    (hσ : S₁.σ (S₂.σ x) = S₂.σ (S₁.σ x))
    (hP' : ∀ Z : Mat, ‖Ad (S₂.W x * S₁.W (S₂.σ x)) Z‖ ≤ c * ‖Z‖)
    (hhol : ‖(((S₂.W x * S₁.W (S₂.σ x))⁻¹ * (S₁.W x * S₂.W (S₁.σ x)) : GLN) : Mat) - 1‖ ≤ w)
    (hinv : ‖((((S₂.W x * S₁.W (S₂.σ x))⁻¹ * (S₁.W x * S₂.W (S₁.σ x)))⁻¹ : GLN) : Mat)‖ ≤ 2) :
    ‖kappa a S₁ S₂ u x‖ ≤ ‖a‖⁻¹ * (4 * c * w * ‖u (S₂.σ (S₁.σ x))‖) := by
  set P : GLN := S₁.W x * S₂.W (S₁.σ x) with hPd
  set P' : GLN := S₂.W x * S₁.W (S₂.σ x) with hP'd
  set z := S₂.σ (S₁.σ x) with hz
  have e : kappa a S₁ S₂ u x = a⁻¹ • Ad P' (Ad (P'⁻¹ * P) (u z) - u z) := by
    show a⁻¹ • (Ad (S₁.W x) (Ad (S₂.W (S₁.σ x)) (u (S₂.σ (S₁.σ x)))) -
      Ad (S₂.W x) (Ad (S₁.W (S₂.σ x)) (u (S₁.σ (S₂.σ x))))) = _
    rw [hσ, ← Ad_mul, ← Ad_mul, Ad_sub, ← Ad_mul, mul_inv_cancel_left]
  have hw0 : 0 ≤ w := (norm_nonneg _).trans hhol
  rw [e, norm_smul, norm_inv]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (norm_nonneg _))
  refine (hP' _).trans ?_
  have h1 := norm_Ad_sub_le (P'⁻¹ * P) (u z)
  calc c * ‖Ad (P'⁻¹ * P) (u z) - u z‖
      ≤ c * (2 * ‖((P'⁻¹ * P : GLN) : Mat) - 1‖ * ‖u z‖ * ‖(((P'⁻¹ * P)⁻¹ : GLN) : Mat)‖) :=
        mul_le_mul_of_nonneg_left h1 hc0
    _ ≤ c * (2 * w * ‖u z‖ * 2) := by gcongr
    _ = 4 * c * w * ‖u z‖ := by ring

/-- **A rest of `eq:second-order-commutator`** at `x`: `‖(∂₂∂₁h)T₂T₁u - (∂₁h)κ₁₂u‖ ≤ 4m₂‖u‖ + mK`. -/
lemma norm_restPart_le (S₁ S₂ : Shift N X) (h : X → ℂ) (u : X → Mat) (x : X) {m m₂ M Kκ : ℝ}
    (hm₂ : ‖dF a S₂.σ (dF a S₁.σ h) x‖ ≤ m₂) (hm : ‖dF a S₁.σ h x‖ ≤ m)
    (hW₂ : ∀ Z : Mat, ‖Ad (S₂.W x) Z‖ ≤ 2 * ‖Z‖) (hW₁ : ∀ Z : Mat, ‖Ad (S₁.W (S₂.σ x)) Z‖ ≤ 2 * ‖Z‖)
    (hu : ‖u (S₁.σ (S₂.σ x))‖ ≤ M) (hκ : ‖kappa a S₁ S₂ u x‖ ≤ Kκ) :
    ‖restPart a S₁ S₂ h u x‖ ≤ 4 * m₂ * M + m * Kκ := by
  have e1 : mulF (dF a S₂.σ (dF a S₁.σ h)) (S₂.T (S₁.T u)) x =
      dF a S₂.σ (dF a S₁.σ h) x • Ad (S₂.W x) (Ad (S₁.W (S₂.σ x)) (u (S₁.σ (S₂.σ x)))) := rfl
  have e2 : mulF (dF a S₁.σ h) (kappa a S₁ S₂ u) x = dF a S₁.σ h x • kappa a S₁ S₂ u x := rfl
  have hm₂0 : 0 ≤ m₂ := (norm_nonneg _).trans hm₂
  have hm0 : 0 ≤ m := (norm_nonneg _).trans hm
  have hT : ‖Ad (S₂.W x) (Ad (S₁.W (S₂.σ x)) (u (S₁.σ (S₂.σ x))))‖ ≤ 4 * M :=
    (hW₂ _).trans (by have := hW₁ (u (S₁.σ (S₂.σ x))); nlinarith)
  show ‖(mulF (dF a S₂.σ (dF a S₁.σ h)) (S₂.T (S₁.T u)) - mulF (dF a S₁.σ h) (kappa a S₁ S₂ u)) x‖ ≤ _
  rw [Pi.sub_apply, e1, e2]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  calc ‖dF a S₂.σ (dF a S₁.σ h) x‖ * ‖Ad (S₂.W x) (Ad (S₁.W (S₂.σ x)) (u (S₁.σ (S₂.σ x))))‖ +
        ‖dF a S₁.σ h x‖ * ‖kappa a S₁ S₂ u x‖ ≤ m₂ * (4 * M) + m * Kκ := by
        gcongr
    _ = 4 * m₂ * M + m * Kκ := by ring

end WalkCommutators
end CoreLean

end
