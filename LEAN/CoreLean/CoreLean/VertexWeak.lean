/-
**`eq:vertex-weak`** of BALABAN_CORE.tex (`lem:vertex`, "the terms with `λ₁`"): for a `2`-form `K` with `K_{νμ} = -K_{μν}`, a
`0`-form `ψ`, a `1`-form `p`, `𝐉 = D^*_𝐔K + D_𝐔ψ + p`, and every `0`-form `λ₁`,
`⟨Ξ, 𝐉⟩ = -i⟨Δ_𝐔λ₁, [ψ, λ₂]⟩ + ⟨λ₁, k₀⟩ + Σ_μ⟨D_μλ₁, k_μ⟩`
with `k₀ = k₀^K + k₀^ψ + Σ_μ[X_μ, p_μ]` and `k_μ = k_μ^{K,1} + k_μ^{K,2} + k_μ^ψ + [Y_μ, p_μ]`, explicit sums of commutators of
values of `p`, `K`, `ψ` with values of `A₂`, `λ₂`, their differences, and `a₀^{-2}(𝐔(∂p) - id)λ₂` (`kappaT`), at the site
or at neighbours, with transports along at most two bonds; this is the structure stated in the lemma.

* `k0V`, `kV`; `vertex_weak`.
-/
module

public import CoreLean.VertexWeakK2

@[expose] public section

open Matrix Complex
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ} [NeZero n] (a : ℂ)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `k₀` of `eq:vertex-weak`. -/
def k0V (U : Config N n) (A : Form1 N n) (l₂ : Form0 N n) (K : Form2 N n) (ψ : Form0 N n) (p : Form1 N n) :
    Form0 N n := fun x =>
  k0K a U A l₂ K x + k0psi a U A l₂ ψ x + ∑ μ, brk (Xv a U A l₂ μ x) (p μ x)

/-- `k_μ` of `eq:vertex-weak`. -/
def kV (U : Config N n) (A : Form1 N n) (l₂ : Form0 N n) (K : Form2 N n) (ψ : Form0 N n) (p : Form1 N n)
    (μ : Fin 4) : Form0 N n := fun x =>
  kK1 a U A l₂ K μ x + kK2 a U A l₂ K μ x + kpsi a U A l₂ ψ μ x + brk (Yv a A l₂ μ x) (p μ x)

/-- **`eq:vertex-weak`.** -/
theorem vertex_weak (ha : a ≠ 0) (U : Config N n) (A : Form1 N n) (l₁ l₂ : Form0 N n) (K : Form2 N n)
    (hK : ∀ μ ν x, K ν μ x = -K μ ν x) (ψ : Form0 N n) (p : Form1 N n) :
    pair1 a (XiW a U A l₁ l₂) (Ds2 a U K + D0 a U ψ + p) =
      -I * pair0 a (Lap a U l₁) (fun x => brk (ψ x) (l₂ x)) + pair0 a l₁ (k0V a U A l₂ K ψ p) +
        ∑ μ, pair0 a (Dfw a U μ l₁) (kV a U A l₂ K ψ p μ) := by
  rw [pair1_add_right, pair1_add_right, vertex_K a ha U A l₁ l₂ K hK, vertex_psi a ha, pair_XiW]
  have hI : pair0 a (Lap a U l₁) (fun x => brk (I • l₂ x) (ψ x)) = -I * pair0 a (Lap a U l₁) (fun x => brk (ψ x) (l₂ x)) := by
    rw [← pair0_smul_right']
    congr 1
    funext x
    simp only [brk, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    module
  have hk0 : pair0 a l₁ (k0V a U A l₂ K ψ p) = pair0 a l₁ (k0K a U A l₂ K) + pair0 a l₁ (k0psi a U A l₂ ψ) +
      pair0 a l₁ (fun x => ∑ μ, brk (Xv a U A l₂ μ x) (p μ x)) := by
    unfold k0V
    rw [pair0_add_right', pair0_add_right']
  have hk : ∀ μ, pair0 a (Dfw a U μ l₁) (kV a U A l₂ K ψ p μ) =
      pair0 a (Dfw a U μ l₁) (fun x => kK1 a U A l₂ K μ x + kK2 a U A l₂ K μ x) +
      pair0 a (Dfw a U μ l₁) (kpsi a U A l₂ ψ μ) + pair0 a (Dfw a U μ l₁) (fun x => brk (Yv a A l₂ μ x) (p μ x)) := by
    intro μ
    unfold kV
    rw [pair0_add_right', pair0_add_right']
  rw [hI, hk0]
  simp only [hk, Finset.sum_add_distrib]
  ring

end CoreLean

end
