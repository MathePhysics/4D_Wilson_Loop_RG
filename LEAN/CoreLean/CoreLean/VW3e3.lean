import CoreLean.VW3e2

/-! # `lem:vertex-walks`, (W2) of the terms of one cube: linearity of the vertex forms

`k_μ` and `k₀` of `eq:vertex-weak` are linear in `(A₂, λ₂)` (`kV_add`, `kV_smul`, `k0V_add`, `k0V_smul`), as stated
in the last line of `lem:vertex` (BALABAN_CORE.tex, used in the proof of `lem:vertex-walks`, (e)).
* `kV_add`, `kV_smul`, `k0V_add`, `k0V_smul`. -/

open scoped Matrix.Norms.L2Operator
open Complex

noncomputable section

namespace CoreLean
namespace WalkFamilies

variable {N n : ℕ} [NeZero n] (a : ℂ)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

lemma brk_add_l (X X' Y : Mat) : brk (X + X') Y = brk X Y + brk X' Y := by simp only [brk]; noncomm_ring
lemma brk_smul_l (c : ℂ) (X Y : Mat) : brk (c • X) Y = c • brk X Y := by
  simp only [brk, smul_mul_assoc, mul_smul_comm, smul_sub]
lemma brk_sub_l (X X' Y : Mat) : brk (X - X') Y = brk X Y - brk X' Y := by simp only [brk]; noncomm_ring
lemma brk_neg_l (X Y : Mat) : brk (-X) Y = -brk X Y := by simp only [brk]; noncomm_ring
lemma brk_zero_l (Y : Mat) : brk 0 Y = 0 := by simp [brk]
lemma ite_add_zero' {c : Prop} [Decidable c] (X Y : Mat) :
    (if c then X + Y else 0) = (if c then X else 0) + (if c then Y else 0) := by split_ifs <;> simp
lemma ite_smul_zero' {c : Prop} [Decidable c] (r : ℂ) (X : Mat) :
    (if c then r • X else 0) = r • (if c then X else 0) := by split_ifs <;> simp

variable (U : Config N n) (K : Form2 N n) (ψ : Form0 N n) (p : Form1 N n)

omit [NeZero n] in
lemma Dfw_add' (μ : Fin 4) (f g : Form0 N n) (z : Site n) :
    Dfw a U μ (f + g) z = Dfw a U μ f z + Dfw a U μ g z := by
  simp only [Dfw, Pi.add_apply, Ad_add]; rw [← smul_add]; congr 1; abel

omit [NeZero n] in
lemma Dbw_add' (μ : Fin 4) (f g : Form0 N n) (z : Site n) :
    Dbw a U μ (f + g) z = Dbw a U μ f z + Dbw a U μ g z := by
  simp only [Dbw, Pi.add_apply, Ad_add]; rw [← smul_add]; congr 1; abel

omit [NeZero n] in
lemma Dfw_smul' (μ : Fin 4) (c : ℂ) (f : Form0 N n) (z : Site n) :
    Dfw a U μ (c • f) z = c • Dfw a U μ f z := by
  simp only [Dfw, Pi.smul_apply, Ad_smul, ← smul_sub]; rw [smul_comm]

omit [NeZero n] in
lemma Dbw_smul' (μ : Fin 4) (c : ℂ) (f : Form0 N n) (z : Site n) :
    Dbw a U μ (c • f) z = c • Dbw a U μ f z := by
  simp only [Dbw, Pi.smul_apply, Ad_smul, ← smul_sub]; rw [smul_comm]

lemma XvF_add (A A' : Form1 N n) (l l' : Form0 N n) (ν : Fin 4) :
    Xv a U (A + A') (l + l') ν = Xv a U A l ν + Xv a U A' l' ν := funext fun z => Xv_add a U A A' l l' ν z

lemma YvF_add (A A' : Form1 N n) (l l' : Form0 N n) (ν : Fin 4) :
    Yv a (A + A') (l + l') ν = Yv a A l ν + Yv a A' l' ν := funext fun z => Yv_add a A A' l l' ν z

lemma XvF_smul (c : ℂ) (A : Form1 N n) (l : Form0 N n) (ν : Fin 4) :
    Xv a U (c • A) (c • l) ν = c • Xv a U A l ν := funext fun z => Xv_smul a U c A l ν z

lemma YvF_smul (c : ℂ) (A : Form1 N n) (l : Form0 N n) (ν : Fin 4) :
    Yv a (c • A) (c • l) ν = c • Yv a A l ν := funext fun z => Yv_smul a c A l ν z

lemma kV_add (A A' : Form1 N n) (l l' : Form0 N n) (μ : Fin 4) (x : Site n) :
    kV a U (A + A') (l + l') K ψ p μ x = kV a U A l K ψ p μ x + kV a U A' l' K ψ p μ x := by
  have h1 : kK1 a U (A + A') (l + l') K μ x = kK1 a U A l K μ x + kK1 a U A' l' K μ x := by
    simp only [kK1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    split_ifs
    · rw [XvF_add, Dfw_add', Pi.add_apply]; simp only [brk_add_l, smul_add]; abel
    · simp
  have h2 : kK2 a U (A + A') (l + l') K μ x = kK2 a U A l K μ x + kK2 a U A' l' K μ x := by
    simp only [kK2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    split_ifs
    · rw [YvF_add, Dfw_add', Dfw_add', Pi.add_apply]
      simp only [Pi.add_apply, brk_add_l, smul_add, Ad_add]; abel
    · simp
  have h3 : kpsi a U (A + A') (l + l') ψ μ x = kpsi a U A l ψ μ x + kpsi a U A' l' ψ μ x := by
    simp only [kpsi, XvF_add, YvF_add, Dbw_add', Pi.add_apply, brk_add_l, smul_add, Ad_add, neg_add]; abel
  have h4 : brk (Yv a (A + A') (l + l') μ x) (p μ x) = brk (Yv a A l μ x) (p μ x) + brk (Yv a A' l' μ x) (p μ x) := by
    rw [YvF_add, Pi.add_apply, brk_add_l]
  simp only [kV, h1, h2, h3, h4]; abel

lemma kV_smul (c : ℂ) (A : Form1 N n) (l : Form0 N n) (μ : Fin 4) (x : Site n) :
    kV a U (c • A) (c • l) K ψ p μ x = c • kV a U A l K ψ p μ x := by
  have h1 : kK1 a U (c • A) (c • l) K μ x = c • kK1 a U A l K μ x := by
    simp only [kK1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    split_ifs
    · rw [XvF_smul, Dfw_smul', Pi.smul_apply]; simp only [brk_smul_l, smul_add, smul_comm a c]
    · simp
  have h2 : kK2 a U (c • A) (c • l) K μ x = c • kK2 a U A l K μ x := by
    simp only [kK2, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    split_ifs
    · rw [YvF_smul, Dfw_smul', Dfw_smul']
      simp only [Pi.smul_apply, brk_smul_l, smul_add, smul_sub, Ad_smul, smul_comm I c]
    · simp
  have h3 : kpsi a U (c • A) (c • l) ψ μ x = c • kpsi a U A l ψ μ x := by
    simp only [kpsi, XvF_smul, YvF_smul, Dbw_smul', Pi.smul_apply, brk_smul_l, smul_add, smul_sub, Ad_smul, smul_neg,
      smul_comm a c, smul_comm I c]
  have h4 : brk (Yv a (c • A) (c • l) μ x) (p μ x) = c • brk (Yv a A l μ x) (p μ x) := by
    rw [YvF_smul, Pi.smul_apply, brk_smul_l]
  simp only [kV, h1, h2, h3, h4, smul_add]

omit [NeZero n] in
lemma kappaT_add (μ ν : Fin 4) (Z Z' : Form0 N n) (x : Site n) :
    kappaT a U μ ν (Z + Z') x = kappaT a U μ ν Z x + kappaT a U μ ν Z' x := by
  simp only [kappaT, Pi.add_apply, Ad_add, Ad_sub, smul_add, smul_sub]; abel

omit [NeZero n] in
lemma kappaT_smul (μ ν : Fin 4) (c : ℂ) (Z : Form0 N n) (x : Site n) :
    kappaT a U μ ν (c • Z) x = c • kappaT a U μ ν Z x := by
  simp only [kappaT, Pi.smul_apply, Ad_smul, Ad_sub, smul_sub, smul_comm c]

lemma D1D0_add (l l' : Form0 N n) (μ ν : Fin 4) (x : Site n) :
    D1 a U (D0 a U (l + l')) μ ν x = D1 a U (D0 a U l) μ ν x + D1 a U (D0 a U l') μ ν x := by
  have h : D0 a U (l + l') = D0 a U l + D0 a U l' := by
    funext κ z; simp only [D0, Pi.add_apply, Dfw_add']
  rw [h]; simp only [D1, Pi.add_apply, Dfw_add']; abel

lemma D1D0_smul (c : ℂ) (l : Form0 N n) (μ ν : Fin 4) (x : Site n) :
    D1 a U (D0 a U (c • l)) μ ν x = c • D1 a U (D0 a U l) μ ν x := by
  have h : D0 a U (c • l) = c • D0 a U l := by
    funext κ z; simp only [D0, Pi.smul_apply, Dfw_smul']
  rw [h]; simp only [D1, Pi.smul_apply, Dfw_smul', smul_sub]

lemma k0V_add (A A' : Form1 N n) (l l' : Form0 N n) (x : Site n) :
    k0V a U (A + A') (l + l') K ψ p x = k0V a U A l K ψ p x + k0V a U A' l' K ψ p x := by
  have h1 : k0K a U (A + A') (l + l') K x = k0K a U A l K x + k0K a U A' l' K x := by
    simp only [k0K, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    split_ifs
    · have hk : (fun z => brk (I • (l + l') z) (K μ ν z)) =
          (fun z => brk (I • l z) (K μ ν z)) + (fun z => brk (I • l' z) (K μ ν z)) := by
        funext z; simp only [Pi.add_apply, smul_add, brk_add_l]
      rw [hk, kappaT_add, D1D0_add]
      have hA : (A + A') ν = A ν + A' ν := rfl
      rw [hA, Dfw_add']
      simp only [smul_add, brk_add_l, neg_smul, smul_neg]; abel
    · simp
  have h2 : k0psi a U (A + A') (l + l') ψ x = k0psi a U A l ψ x + k0psi a U A' l' ψ x := by
    simp only [k0psi, XvF_add, Dbw_add', brk_add_l, Finset.sum_add_distrib]
  have h3 : ∑ μ, brk (Xv a U (A + A') (l + l') μ x) (p μ x) =
      ∑ μ, brk (Xv a U A l μ x) (p μ x) + ∑ μ, brk (Xv a U A' l' μ x) (p μ x) := by
    simp only [XvF_add, Pi.add_apply, brk_add_l, Finset.sum_add_distrib]
  simp only [k0V, h1, h2, h3]; abel

lemma k0V_smul (c : ℂ) (A : Form1 N n) (l : Form0 N n) (x : Site n) :
    k0V a U (c • A) (c • l) K ψ p x = c • k0V a U A l K ψ p x := by
  have h1 : k0K a U (c • A) (c • l) K x = c • k0K a U A l K x := by
    simp only [k0K, Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    split_ifs
    · have hk : (fun z => brk (I • (c • l) z) (K μ ν z)) = c • (fun z => brk (I • l z) (K μ ν z)) := by
        funext z; simp only [Pi.smul_apply, smul_comm I c, brk_smul_l]
      rw [hk, kappaT_smul, D1D0_smul]
      have hA : (c • A) ν = c • A ν := rfl
      rw [hA, Dfw_smul']
      simp only [smul_add, brk_smul_l, smul_comm (2 * I) c, smul_comm (-I) c, smul_comm (1 / 2 : ℂ) c]
    · simp
  have h2 : k0psi a U (c • A) (c • l) ψ x = c • k0psi a U A l ψ x := by
    simp only [k0psi, XvF_smul, Dbw_smul', brk_smul_l, Finset.smul_sum]
  have h3 : ∑ μ, brk (Xv a U (c • A) (c • l) μ x) (p μ x) = c • ∑ μ, brk (Xv a U A l μ x) (p μ x) := by
    simp only [XvF_smul, Pi.smul_apply, brk_smul_l, Finset.smul_sum]
  simp only [k0V, h1, h2, h3, smul_add]

end WalkFamilies
end CoreLean

end
