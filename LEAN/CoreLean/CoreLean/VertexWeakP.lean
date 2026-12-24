/-
`eq:vertex-weak` of BALABAN_CORE.tex (`lem:vertex`, the terms with `λ₁`), first part: the form `Ξ` and the pairing with `p`.

With `X_μ ≔ 2iA_μ - iD_μλ₂` and `Y_μ ≔ iaA_μ + iλ₂`, the form `Ξ` of `eq:vertex-forms` is `Ξ_μ = [λ₁, X_μ] + [D_μλ₁, Y_μ]`
(`XiW_eq`); by `ntr([P, Q]R) = ntr(P[Q, R])` its pairing with any `1`-form `J` is
`⟨Ξ, J⟩ = ⟨λ₁, Σ_μ[X_μ, J_μ]⟩ + Σ_μ⟨D_μλ₁, [Y_μ, J_μ]⟩` (`pair_XiW`), which for `J = p` gives the terms of `p`.

* `Xv`, `Yv`, `XiW`; `XiW_eq`, `pair_XiW`.
-/
module

public import CoreLean.VertexWeakTools

@[expose] public section

open Matrix Complex
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ} [NeZero n] (a : ℂ)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `X_μ = 2iA_μ - iD_μλ₂`. -/
def Xv (U : Config N n) (A : Form1 N n) (l₂ : Form0 N n) : Form1 N n :=
  fun μ x => (2 * I) • A μ x - I • Dfw a U μ l₂ x

/-- `Y_μ = iaA_μ + iλ₂`. -/
def Yv (A : Form1 N n) (l₂ : Form0 N n) : Form1 N n := fun μ x => (I * a) • A μ x + I • l₂ x

/-- `Ξ_μ = [λ₁, X_μ] + [D_μλ₁, Y_μ]`. -/
def XiW (U : Config N n) (A : Form1 N n) (l₁ l₂ : Form0 N n) : Form1 N n :=
  fun μ x => brk (l₁ x) (Xv a U A l₂ μ x) + brk (Dfw a U μ l₁ x) (Yv a A l₂ μ x)

/-- **`Ξ` of `eq:vertex-forms`** in the form `[λ₁, X] + [Dλ₁, Y]`. -/
lemma XiW_eq (U : Config N n) (A : Form1 N n) (l₁ l₂ : Form0 N n) :
    XiW a U A l₁ l₂ = fun μ x => (2 * I) • brk (l₁ x) (A μ x) - (I * a) • brk (A μ x) (Dfw a U μ l₁ x) -
      I • brk (l₁ x) (Dfw a U μ l₂ x) - I • brk (l₂ x) (Dfw a U μ l₁ x) := by
  funext μ x
  simp only [XiW, Xv, Yv, brk]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_sub]
  module

/-- **The pairing of `Ξ`** with a `1`-form: `⟨Ξ, J⟩ = ⟨λ₁, Σ_μ[X_μ, J_μ]⟩ + Σ_μ⟨D_μλ₁, [Y_μ, J_μ]⟩`. -/
lemma pair_XiW (U : Config N n) (A J : Form1 N n) (l₁ l₂ : Form0 N n) :
    pair1 a (XiW a U A l₁ l₂) J =
      pair0 a l₁ (fun x => ∑ μ, brk (Xv a U A l₂ μ x) (J μ x)) +
        ∑ μ, pair0 a (Dfw a U μ l₁) (fun x => brk (Yv a A l₂ μ x) (J μ x)) := by
  unfold pair1 pair0
  have h1 : ∑ x, a ^ 4 * ntr (l₁ x * ∑ μ, brk (Xv a U A l₂ μ x) (J μ x)) =
      ∑ μ, ∑ x, a ^ 4 * ntr (l₁ x * brk (Xv a U A l₂ μ x) (J μ x)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_sum, ntr_sum, Finset.mul_sum]
  rw [h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [XiW, Matrix.add_mul, ntr_add', mul_add, ntr_brk_mul]

end CoreLean

end
