import CoreLean.VW3d4

/-! # `lem:vertex-walks`, (W2) of the terms of one cube: locality of the vertex forms

BALABAN_CORE.tex, proof of `lem:vertex-walks`, terms of one cube (l. 10183): each term "reads its input there and
at the neighbouring sites, and is a polynomial in the values of `𝐔`, of its transports, and of `K`, `ψ`, `p` there".
The forms `k_μ`, `k₀` of `eq:vertex-weak` and `m̃` of `eq:vertex-algebra` at a site `x` depend only on the data at the
sites within `|· − x|_∞ ≤ 4`: if two sets of data agree there, the forms agree at `x` (`kV_congr`, `k0V_congr`,
`mTilde_congr`).
* `dinf_add_succ`, `dinf_sub_succ`, `dinf_self_le'`, the tactic `dinf_close`;
* `kV_congr`, `k0V_congr`, `mTilde_congr`. -/

open scoped Matrix.Norms.L2Operator
open Complex

noncomputable section

namespace CoreLean
namespace WalkFamilies

variable {N n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

lemma dinf_add_succ {x z : Site n} {μ : Fin 4} {k : ℕ} (h : Blocks.dinf z x ≤ k) :
    Blocks.dinf (z + unit n μ) x ≤ k + 1 := by
  have := Blocks.dinf_triangle (z + unit n μ) z x
  have := dinf_add_unit z μ
  omega

lemma dinf_sub_succ {x z : Site n} {μ : Fin 4} {k : ℕ} (h : Blocks.dinf z x ≤ k) :
    Blocks.dinf (z - unit n μ) x ≤ k + 1 := by
  have h1 := Blocks.dinf_triangle (z - unit n μ) z x
  have h2 := dinf_add_unit (z - unit n μ) μ
  rw [sub_add_cancel, Blocks.dinf_comm] at h2
  omega

lemma dinf_self_le' (x : Site n) (k : ℕ) : Blocks.dinf x x ≤ k := by
  rw [RetainedUnit.dinf_self_zero]; exact Nat.zero_le k

/-- Closes `dinf (x ± e ± … ) x ≤ k` for a site built from `x` by at most `k` unit steps. -/
macro "dinf_close" : tactic =>
  `(tactic| (repeat (first | apply dinf_add_succ | apply dinf_sub_succ)) <;> apply dinf_self_le')

variable (a : ℂ) {U U' : Config N n} {A A' : Form1 N n} {l l' : Form0 N n} {K K' : Form2 N n} {ψ ψ' : Form0 N n}
  {p p' : Form1 N n} {x : Site n}

/-- **Locality of `k_μ`**: the data within `|· − x|_∞ ≤ 4` of `x` determine `k_μ(x)`. -/
theorem kV_congr (hU : ∀ μ z, Blocks.dinf z x ≤ 4 → U μ z = U' μ z)
    (hA : ∀ μ z, Blocks.dinf z x ≤ 4 → A μ z = A' μ z) (hl : ∀ z, Blocks.dinf z x ≤ 4 → l z = l' z)
    (hK : ∀ μ ν z, Blocks.dinf z x ≤ 4 → K μ ν z = K' μ ν z) (hψ : ∀ z, Blocks.dinf z x ≤ 4 → ψ z = ψ' z)
    (hp : ∀ μ z, Blocks.dinf z x ≤ 4 → p μ z = p' μ z) (μ : Fin 4) :
    kV a U A l K ψ p μ x = kV a U' A' l' K' ψ' p' μ x := by
  simp only [kV, kK1, kK2, kpsi, Xv, Yv, Dfw, Dbw, Config.val]
  simp (disch := dinf_close) only [hU, hA, hl, hK, hψ, hp]

/-- **Locality of `k₀`**: the data within `|· − x|_∞ ≤ 4` of `x` determine `k₀(x)`. -/
theorem k0V_congr (hU : ∀ μ z, Blocks.dinf z x ≤ 4 → U μ z = U' μ z)
    (hA : ∀ μ z, Blocks.dinf z x ≤ 4 → A μ z = A' μ z) (hl : ∀ z, Blocks.dinf z x ≤ 4 → l z = l' z)
    (hK : ∀ μ ν z, Blocks.dinf z x ≤ 4 → K μ ν z = K' μ ν z) (hψ : ∀ z, Blocks.dinf z x ≤ 4 → ψ z = ψ' z)
    (hp : ∀ μ z, Blocks.dinf z x ≤ 4 → p μ z = p' μ z) :
    k0V a U A l K ψ p x = k0V a U' A' l' K' ψ' p' x := by
  simp only [k0V, k0K, k0psi, kappaT, D1, D0, plaq_eq, Xv, Dfw, Dbw, Config.val]
  simp (disch := dinf_close) only [hU, hA, hl, hK, hψ, hp]

/-- **Locality of `m̃`**: the data within `|· − x|_∞ ≤ 4` of `x` determine `m̃_μ(x)`. -/
theorem mTilde_congr {J J' : Form1 N n} (hU : ∀ μ z, Blocks.dinf z x ≤ 4 → U μ z = U' μ z)
    (hl : ∀ z, Blocks.dinf z x ≤ 4 → l z = l' z)
    (hK : ∀ μ ν z, Blocks.dinf z x ≤ 4 → K μ ν z = K' μ ν z) (hψ : ∀ z, Blocks.dinf z x ≤ 4 → ψ z = ψ' z)
    (hp : ∀ μ z, Blocks.dinf z x ≤ 4 → p μ z = p' μ z) (hJ : ∀ μ z, Blocks.dinf z x ≤ 4 → J μ z = J' μ z)
    (μ : Fin 4) :
    mTilde a U K ψ p J l μ x = mTilde a U' K' ψ' p' J' l' μ x := by
  simp only [mTilde, Dfw, Dbw, Config.val]
  simp (disch := dinf_close) only [hU, hl, hK, hψ, hp, hJ]

section Gauge

variable (u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ)

lemma Xv_gauge : Xv a (U.gauge u) (AdF1 u A) (AdF0 u l) = AdF1 u (Xv a U A l) := by
  funext μ x
  have h := congrFun (Dfw_gauge a U u μ l) x
  simp only [Xv, AdF1, AdF0] at h ⊢
  rw [h, Ad_sub, Ad_smul, Ad_smul]

lemma Yv_gauge : Yv a (AdF1 u A) (AdF0 u l) = AdF1 u (Yv a A l) := by
  funext μ x
  simp only [Yv, AdF1, AdF0, Ad_add, Ad_smul]

lemma Ad_brk' (W : (Matrix (Fin N) (Fin N) ℂ)ˣ) (X Y : Mat) : Ad W (brk X Y) = brk (Ad W X) (Ad W Y) := by
  simp only [brk, Ad_sub, Ad_mul_mul]

lemma AdF1_comp (X : Form1 N n) (μ : Fin 4) : AdF1 u X μ = AdF0 u (X μ) := rfl

lemma Ad_ite (W : (Matrix (Fin N) (Fin N) ℂ)ˣ) (c : Prop) [Decidable c] (X : Mat) :
    Ad W (if c then X else 0) = if c then Ad W X else 0 := by
  split_ifs <;> simp [Ad]

/-- **Covariance of `k_μ`**: `k_μ` of the gauge-transformed data is `Ad_u k_μ`. -/
theorem kV_gauge (μ : Fin 4) (x : Site n) :
    kV a (U.gauge u) (AdF1 u A) (AdF0 u l) (AdF2 u K) (AdF0 u ψ) (AdF1 u p) μ x =
      Ad (u x) (kV a U A l K ψ p μ x) := by
  simp only [kV, kK1, kK2, kpsi, Xv_gauge, Yv_gauge, AdF1_comp, Dfw_gauge, Dbw_gauge]
  simp only [AdF0, AdF1, AdF2, Config.gauge, sub_add_cancel, Ad_mul, mul_inv_rev, inv_inv, Ad_brk', Ad_add, Ad_sub,
    Ad_neg, Ad_smul, Ad_sum, Ad_ite, Ad_inv_Ad]

lemma Ad_Ad_inv (W : (Matrix (Fin N) (Fin N) ℂ)ˣ) (X : Mat) : Ad W (Ad W⁻¹ X) = X := by
  simpa using Ad_inv_Ad W⁻¹ X

lemma site_cancel2 (z b c : Site n) : z - b - c + b + c = z := by abel

lemma AdF2_comp (X : Form2 N n) (μ ν : Fin 4) : AdF2 u X μ ν = AdF0 u (X μ ν) := rfl

/-- **Covariance of `k₀`**. -/
theorem k0V_gauge (x : Site n) :
    k0V a (U.gauge u) (AdF1 u A) (AdF0 u l) (AdF2 u K) (AdF0 u ψ) (AdF1 u p) x =
      Ad (u x) (k0V a U A l K ψ p x) := by
  simp only [k0V, k0K, k0psi, Xv_gauge, AdF1_comp, Dfw_gauge, Dbw_gauge, D0_gauge, D1_gauge, kappaT, plaq_eq]
  simp only [AdF0, AdF1, AdF2, Config.gauge, sub_add_cancel, site_cancel2, Ad_mul, mul_inv_rev, inv_inv, Ad_brk',
    Ad_add, Ad_sub, Ad_neg, Ad_smul, Ad_sum, Ad_ite, Ad_inv_Ad, Ad_Ad_inv]

/-- **Covariance of `m̃`**. -/
theorem mTilde_gauge {J : Form1 N n} (μ : Fin 4) (x : Site n) :
    mTilde a (U.gauge u) (AdF2 u K) (AdF0 u ψ) (AdF1 u p) (AdF1 u J) (AdF0 u l) μ x =
      Ad (u x) (mTilde a U K ψ p J l μ x) := by
  simp only [mTilde, AdF2_comp, Dfw_gauge, Dbw_gauge]
  simp only [AdF0, AdF1, AdF2, Config.gauge, sub_add_cancel, Ad_mul, mul_inv_rev, inv_inv, Ad_brk', Ad_add, Ad_sub,
    Ad_neg, Ad_smul, Ad_sum, Ad_ite, Ad_inv_Ad]

end Gauge

end WalkFamilies
end CoreLean

end
