/-
`eq:vertex-weak` of BALABAN_CORE.tex, the pairing with `Dψ` ("In the pairing with `Dψ` we use `⟨Ξ, Dψ⟩ = ⟨D^*Ξ, ψ⟩` and
compute `D^*Ξ = Σ_μD^*_μΞ_μ` by `eq:leibniz`"): with `Ξ_μ = [λ₁, X_μ] + [D_μλ₁, Y_μ]`,
`D^*_μΞ_μ` is the sum of seven commutators (`Dbw_XiW`); paired with `ψ` and moved onto `λ₁` and `D_μλ₁` by
`ntr([P, Q]R) = ntr(P[Q, R])`, the backward differences of `λ₁` written as transported forward differences at the neighbour
and the products `aD^*_μD_μλ₁` as differences of two values of `D_μλ₁`, they give
`⟨Ξ, Dψ⟩ = ⟨Δ_𝐔λ₁, [iλ₂, ψ]⟩ + ⟨λ₁, k₀^ψ⟩ + Σ_μ⟨D_μλ₁, k_μ^ψ⟩` (`vertex_psi`), the first term being `-i⟨Δ_𝐔λ₁, [ψ, λ₂]⟩`.

* `pair0_brk_left`, `pair0_add_left'`, `Dbw_add'`, `Dbw_XiW`; `k0psi`, `kpsi`; `vertex_psi`.
-/
import CoreLean.VertexWeakP

open Matrix Complex
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ} [NeZero n] (a : ℂ)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

lemma pair0_brk_left (F G H : Form0 N n) :
    pair0 a (fun x => brk (F x) (G x)) H = pair0 a F (fun x => brk (G x) (H x)) := by
  unfold pair0
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ntr_brk_mul]

lemma pair0_add_left' (F G H : Form0 N n) :
    pair0 a (fun x => F x + G x) H = pair0 a F H + pair0 a G H := by
  unfold pair0
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.add_mul, ntr_add', mul_add]

lemma pair1_comm' (A B : Form1 N n) : pair1 a A B = pair1 a B A := by
  unfold pair1 pair0
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun x _ => ?_
  rw [ntr_mul_comm]

lemma pair0_comm' (l l' : Form0 N n) : pair0 a l l' = pair0 a l' l := by
  unfold pair0
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ntr_mul_comm]

lemma Dbw_add' (U : Config N n) (μ : Fin 4) (f g : Form0 N n) (x : Site n) :
    Dbw a U μ (fun y => f y + g y) x = Dbw a U μ f x + Dbw a U μ g x := by
  simp only [Dbw, Ad_add, smul_sub, smul_add]; abel

lemma brk_smul_left'' (c : ℂ) (X Y : Mat) : brk (c • X) Y = c • brk X Y := by
  simp only [brk, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

lemma brk_smul_right'' (c : ℂ) (X Y : Mat) : brk X (c • Y) = c • brk X Y := by
  simp only [brk, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

/-- **`D^*_μΞ_μ` as seven commutators.** -/
lemma Dbw_XiW (ha : a ≠ 0) (U : Config N n) (A : Form1 N n) (l₁ l₂ : Form0 N n) (μ : Fin 4) (x : Site n) :
    Dbw a U μ (XiW a U A l₁ l₂ μ) x =
      brk (Dbw a U μ l₁ x) (Xv a U A l₂ μ x) + brk (l₁ x) (Dbw a U μ (Xv a U A l₂ μ) x) +
      brk (Dbw a U μ l₁ x) (a • Dbw a U μ (Xv a U A l₂ μ) x) +
      brk (a • Dbw a U μ (Dfw a U μ l₁) x) (I • A μ x) + brk (Dbw a U μ (Dfw a U μ l₁) x) (I • l₂ x) +
      brk (Dfw a U μ l₁ x) (Dbw a U μ (Yv a A l₂ μ) x) +
      brk (a • Dbw a U μ (Dfw a U μ l₁) x) (Dbw a U μ (Yv a A l₂ μ) x) := by
  have e : XiW a U A l₁ l₂ μ = fun y => brk (l₁ y) (Xv a U A l₂ μ y) + brk (Dfw a U μ l₁ y) (Yv a A l₂ μ y) := rfl
  rw [e, Dbw_add', leibniz_bw a ha, leibniz_bw a ha]
  have hY : Yv a A l₂ μ x = (I * a) • A μ x + I • l₂ x := rfl
  rw [hY]
  simp only [brk_add_right, brk_smul_right'', brk_smul_left'', smul_smul]
  module

/-- The contributions of `Dψ` to `k₀`. -/
def k0psi (U : Config N n) (A : Form1 N n) (l₂ ψ : Form0 N n) : Form0 N n := fun x =>
  ∑ μ, brk (Dbw a U μ (Xv a U A l₂ μ) x) (ψ x)

/-- The contributions of `Dψ` to `k_μ`. -/
def kpsi (U : Config N n) (A : Form1 N n) (l₂ ψ : Form0 N n) (μ : Fin 4) : Form0 N n := fun x =>
  -Ad (U μ x) (brk (Xv a U A l₂ μ (x + unit n μ)) (ψ (x + unit n μ))) +
    -Ad (U μ x) (brk (a • Dbw a U μ (Xv a U A l₂ μ) (x + unit n μ)) (ψ (x + unit n μ))) +
    (Ad (U μ x) (brk (I • A μ (x + unit n μ)) (ψ (x + unit n μ))) - brk (I • A μ x) (ψ x)) +
    brk (Dbw a U μ (Yv a A l₂ μ) x) (ψ x) +
    (Ad (U μ x) (brk (Dbw a U μ (Yv a A l₂ μ) (x + unit n μ)) (ψ (x + unit n μ))) -
      brk (Dbw a U μ (Yv a A l₂ μ) x) (ψ x))

lemma pair0_add_right' (F G H : Form0 N n) :
    pair0 a F (fun x => G x + H x) = pair0 a F G + pair0 a F H := by
  rw [pair0_comm', pair0_add_left', pair0_comm' a G, pair0_comm' a H]

lemma pair0_sum_left' {ι : Type*} (s : Finset ι) (f : ι → Form0 N n) (l : Form0 N n) :
    pair0 a (fun x => ∑ i ∈ s, f i x) l = ∑ i ∈ s, pair0 a (f i) l := by
  rw [pair0_comm', pair0_sum_right]
  exact Finset.sum_congr rfl fun i _ => pair0_comm' a _ _

lemma brk_sum_left' {ι : Type*} (s : Finset ι) (f : ι → Mat) (Y : Mat) :
    brk (∑ i ∈ s, f i) Y = ∑ i ∈ s, brk (f i) Y := by
  simp only [brk, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

/-- One direction of `⟨D^*Ξ, ψ⟩`. -/
lemma pair_DbwXiW (ha : a ≠ 0) (U : Config N n) (A : Form1 N n) (l₁ l₂ ψ : Form0 N n) (μ : Fin 4) :
    pair0 a (fun x => Dbw a U μ (XiW a U A l₁ l₂ μ) x) ψ =
      pair0 a (fun x => brk (Dbw a U μ (Dfw a U μ l₁) x) (I • l₂ x)) ψ +
        pair0 a l₁ (fun x => brk (Dbw a U μ (Xv a U A l₂ μ) x) (ψ x)) +
        pair0 a (Dfw a U μ l₁) (kpsi a U A l₂ ψ μ) := by
  rw [funext (Dbw_XiW a ha U A l₁ l₂ μ)]
  simp only [pair0_add_left']
  have p1 : pair0 a (fun x => brk (Dbw a U μ l₁ x) (Xv a U A l₂ μ x)) ψ =
      pair0 a (Dfw a U μ l₁) (fun x => -Ad (U μ x) (brk (Xv a U A l₂ μ (x + unit n μ)) (ψ (x + unit n μ)))) := by
    rw [pair0_brk_left a (Dbw a U μ l₁), pair0_Dbw_shift]
  have p3 : pair0 a (fun x => brk (Dbw a U μ l₁ x) (a • Dbw a U μ (Xv a U A l₂ μ) x)) ψ =
      pair0 a (Dfw a U μ l₁) (fun x => -Ad (U μ x)
        (brk (a • Dbw a U μ (Xv a U A l₂ μ) (x + unit n μ)) (ψ (x + unit n μ)))) := by
    rw [pair0_brk_left a (Dbw a U μ l₁), pair0_Dbw_shift]
  have p2 : pair0 a (fun x => brk (l₁ x) (Dbw a U μ (Xv a U A l₂ μ) x)) ψ =
      pair0 a l₁ (fun x => brk (Dbw a U μ (Xv a U A l₂ μ) x) (ψ x)) := pair0_brk_left a l₁ _ ψ
  have p4 : pair0 a (fun x => brk (a • Dbw a U μ (Dfw a U μ l₁) x) (I • A μ x)) ψ =
      pair0 a (Dfw a U μ l₁) (fun x => Ad (U μ x) (brk (I • A μ (x + unit n μ)) (ψ (x + unit n μ))) -
        brk (I • A μ x) (ψ x)) := by
    rw [pair0_brk_left a (fun x => a • Dbw a U μ (Dfw a U μ l₁) x), pair0_aDbw a ha]
  have p6 : pair0 a (fun x => brk (Dfw a U μ l₁ x) (Dbw a U μ (Yv a A l₂ μ) x)) ψ =
      pair0 a (Dfw a U μ l₁) (fun x => brk (Dbw a U μ (Yv a A l₂ μ) x) (ψ x)) := pair0_brk_left a _ _ ψ
  have p7 : pair0 a (fun x => brk (a • Dbw a U μ (Dfw a U μ l₁) x) (Dbw a U μ (Yv a A l₂ μ) x)) ψ =
      pair0 a (Dfw a U μ l₁) (fun x => Ad (U μ x) (brk (Dbw a U μ (Yv a A l₂ μ) (x + unit n μ))
        (ψ (x + unit n μ))) - brk (Dbw a U μ (Yv a A l₂ μ) x) (ψ x)) := by
    rw [pair0_brk_left a (fun x => a • Dbw a U μ (Dfw a U μ l₁) x), pair0_aDbw a ha]
  have hk : pair0 a (Dfw a U μ l₁) (kpsi a U A l₂ ψ μ) =
      pair0 a (Dfw a U μ l₁) (fun x => -Ad (U μ x) (brk (Xv a U A l₂ μ (x + unit n μ)) (ψ (x + unit n μ)))) +
      pair0 a (Dfw a U μ l₁) (fun x => -Ad (U μ x)
        (brk (a • Dbw a U μ (Xv a U A l₂ μ) (x + unit n μ)) (ψ (x + unit n μ)))) +
      pair0 a (Dfw a U μ l₁) (fun x => Ad (U μ x) (brk (I • A μ (x + unit n μ)) (ψ (x + unit n μ))) -
        brk (I • A μ x) (ψ x)) +
      pair0 a (Dfw a U μ l₁) (fun x => brk (Dbw a U μ (Yv a A l₂ μ) x) (ψ x)) +
      pair0 a (Dfw a U μ l₁) (fun x => Ad (U μ x) (brk (Dbw a U μ (Yv a A l₂ μ) (x + unit n μ))
        (ψ (x + unit n μ))) - brk (Dbw a U μ (Yv a A l₂ μ) x) (ψ x)) := by
    unfold kpsi
    simp only [pair0_add_right']
  rw [p1, p2, p3, p4, p6, p7, hk]
  ring

/-- **The pairing with `Dψ`**: `⟨Ξ, Dψ⟩ = ⟨Δ_𝐔λ₁, [iλ₂, ψ]⟩ + ⟨λ₁, k₀^ψ⟩ + Σ_μ⟨D_μλ₁, k_μ^ψ⟩`. -/
theorem vertex_psi (ha : a ≠ 0) (U : Config N n) (A : Form1 N n) (l₁ l₂ ψ : Form0 N n) :
    pair1 a (XiW a U A l₁ l₂) (D0 a U ψ) =
      pair0 a (Lap a U l₁) (fun x => brk (I • l₂ x) (ψ x)) + pair0 a l₁ (k0psi a U A l₂ ψ) +
        ∑ μ, pair0 a (Dfw a U μ l₁) (kpsi a U A l₂ ψ μ) := by
  rw [pair1_comm', pair1_D0, pair0_comm']
  have hDs : Ds1 a U (XiW a U A l₁ l₂) = fun x => ∑ μ, Dbw a U μ (XiW a U A l₁ l₂ μ) x := rfl
  rw [hDs, pair0_sum_left']
  simp only [pair_DbwXiW a ha]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hL : ∑ μ, pair0 a (fun x => brk (Dbw a U μ (Dfw a U μ l₁) x) (I • l₂ x)) ψ =
      pair0 a (Lap a U l₁) (fun x => brk (I • l₂ x) (ψ x)) := by
    rw [← pair0_sum_left', ← pair0_brk_left]
    congr 1
    funext x
    rw [← brk_sum_left']
    rfl
  have hk0 : ∑ μ, pair0 a l₁ (fun x => brk (Dbw a U μ (Xv a U A l₂ μ) x) (ψ x)) = pair0 a l₁ (k0psi a U A l₂ ψ) := by
    rw [← pair0_sum_right]
    rfl
  rw [hL, hk0]

end CoreLean

end
