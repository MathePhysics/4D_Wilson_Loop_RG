/-
`eq:vertex-weak` of BALABAN_CORE.tex, the pairing with `D^*K` ("In the pairing with `D^*K` we use `⟨Ξ, D^*K⟩ = ⟨DΞ, K⟩` and
compute `(DΞ)_{μν}` by `eq:leibniz`. The second differences `D_μD_νλ₁` and `D_μD_νλ₂` occur multiplied by `a`, … or in the
antisymmetric combination `eq:curvature-commutator`"), first step: `⟨Ξ, D^*K⟩ = Σ_{μ≠ν}⟨D_μΞ_ν, K_{μν}⟩`, and `D_μΞ_ν` as
eight commutators (`Dfw_XiW`), the second differences of `λ₂` and the `λ₂`-part of those of `λ₁` being the two terms
which are antisymmetrised.

* `pair1_Ds2'`, `Dfw_sub'`, `Dfw_smul''`, `Dfw_XiW`.
-/
import CoreLean.VertexWeakPsi

open Matrix Complex
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ} [NeZero n] (a : ℂ)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `⟨A, D^*K⟩ = Σ_{μ≠ν}⟨D_μA_ν, K_{μν}⟩`. -/
lemma pair1_Ds2' (U : Config N n) (A : Form1 N n) (K : Form2 N n) :
    pair1 a A (Ds2 a U K) = ∑ μ, ∑ ν, if μ ≠ ν then pair0 a (Dfw a U μ (A ν)) (K μ ν) else 0 := by
  unfold pair1 Ds2
  have e : ∀ ν, pair0 a (A ν) (fun x => ∑ μ, if μ ≠ ν then Dbw a U μ (K μ ν) x else 0) =
      ∑ μ, if μ ≠ ν then pair0 a (Dfw a U μ (A ν)) (K μ ν) else 0 := fun ν => by
    have e2 : (fun x => ∑ μ, if μ ≠ ν then Dbw a U μ (K μ ν) x else 0) =
        fun x => ∑ μ, (fun μ y => if μ ≠ ν then Dbw a U μ (K μ ν) y else 0) μ x := rfl
    rw [e2, pair0_sum_right]
    refine Finset.sum_congr rfl fun μ _ => ?_
    split_ifs with h
    · exact (pair0_Dfw a U μ (A ν) (K μ ν)).symm
    · unfold pair0; simp [ntr]
  simp only [e]
  exact Finset.sum_comm

lemma Dfw_sub' (U : Config N n) (μ : Fin 4) (f g : Form0 N n) (x : Site n) :
    Dfw a U μ (fun y => f y - g y) x = Dfw a U μ f x - Dfw a U μ g x := by
  simp only [Dfw, Ad_sub, smul_sub]; abel

lemma Dfw_add'' (U : Config N n) (μ : Fin 4) (f g : Form0 N n) (x : Site n) :
    Dfw a U μ (fun y => f y + g y) x = Dfw a U μ f x + Dfw a U μ g x := by
  simp only [Dfw, Ad_add, smul_sub, smul_add]; abel

lemma Dfw_smul'' (U : Config N n) (μ : Fin 4) (c : ℂ) (f : Form0 N n) (x : Site n) :
    Dfw a U μ (fun y => c • f y) x = c • Dfw a U μ f x := by
  simp only [Dfw, Ad_smul, smul_sub, smul_comm c a⁻¹]

/-- **`D_μΞ_ν` as eight commutators.** -/
lemma Dfw_XiW (ha : a ≠ 0) (U : Config N n) (A : Form1 N n) (l₁ l₂ : Form0 N n) (μ ν : Fin 4) (x : Site n) :
    Dfw a U μ (XiW a U A l₁ l₂ ν) x =
      brk (Dfw a U μ l₁ x) (Xv a U A l₂ ν x) + brk (l₁ x) ((2 * I) • Dfw a U μ (A ν) x) +
      brk (l₁ x) (-I • Dfw a U μ (Dfw a U ν l₂) x) +
      brk (Dfw a U μ l₁ x) (a • Dfw a U μ (Xv a U A l₂ ν) x) +
      brk (a • Dfw a U μ (Dfw a U ν l₁) x) (I • A ν x) + brk (Dfw a U μ (Dfw a U ν l₁) x) (I • l₂ x) +
      brk (Dfw a U ν l₁ x) (Dfw a U μ (Yv a A l₂ ν) x) +
      brk (a • Dfw a U μ (Dfw a U ν l₁) x) (Dfw a U μ (Yv a A l₂ ν) x) := by
  have e : XiW a U A l₁ l₂ ν = fun y => brk (l₁ y) (Xv a U A l₂ ν y) + brk (Dfw a U ν l₁ y) (Yv a A l₂ ν y) := rfl
  rw [e, Dfw_add'', leibniz_fw a ha, leibniz_fw a ha]
  have hX : Dfw a U μ (Xv a U A l₂ ν) x = (2 * I) • Dfw a U μ (A ν) x - I • Dfw a U μ (Dfw a U ν l₂) x := by
    have : Xv a U A l₂ ν = fun y => (2 * I) • A ν y - I • Dfw a U ν l₂ y := rfl
    rw [this, Dfw_sub', Dfw_smul'', Dfw_smul'']
  have hY : Yv a A l₂ ν x = (I * a) • A ν x + I • l₂ x := rfl
  rw [hY]
  conv_lhs => rw [show brk (l₁ x) (Dfw a U μ (Xv a U A l₂ ν) x) =
    brk (l₁ x) ((2 * I) • Dfw a U μ (A ν) x) + brk (l₁ x) (-I • Dfw a U μ (Dfw a U ν l₂) x) by
      rw [hX, ← brk_add_right]; congr 1; module]
  simp only [brk_add_right, brk_smul_right'', brk_smul_left'', smul_smul]
  module

end CoreLean

end
