module

public import CoreLean.PolarisationKernel
public import CoreLean.PolTorusComplex
public import CoreLean.VanishingMoments

@[expose] public section

/-! # The torus kernel of the near function

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`, "(c): the torus kernel": "`K_𝕋(x) ≔ Π_{μν}(x) −
β_jΠ^a_{μν}(x)` … `‖K_𝕋(x)‖ ⩽ CM^{10}K₀²E₀e^{−δ|n(x)|₁}` … the moments of the orders `0`, `1`, `2` of `K_𝕋` over the
representatives are `(β(𝐄) − β_j)` times numbers of modulus at most `2`, plus errors … For the third moments we use the
reflection `x ↦ −x`."

With the normalisation of FINDINGS F588, `K_𝕋 = N·Π_E − (Nβ)·Π^a`, `Π_E` the coefficients of the family in `Matrix.trace`
and `Π^a` those of the action in the normalised trace (`torusK`). The reflection symmetry
`K_𝕋(e_μ − e_ν − x) = K_𝕋(x)` follows from `polK_sym` with `ε = −1`, `π = id` (`torusK_refl`); the decay in `|·|_∞` of
`polK_decay` is one in `|·|₁` with a quarter of the rate (`decay_n1_of_coord`); the moments of the orders at most two are
bounded by those of the two parts (`torusK_moments`).
* `torusK`, `reflV`, `nc_reflV`, `torusK_refl`, `decay_n1_of_coord`, `torusK_moments`. -/

open Set Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational PairConcrete RetainedNear
  MultiscaleAverages Polarisation VanishingMoments

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

variable (S : SeqDom) {hG : G.LieInput} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k)

/-- **The torus kernel** `K_𝕋 = N·Π_E − (Nβ)·Π^a`. -/
def torusK (PE Pa : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ) (β : ℝ) (μ ν : Fin 4)
    (x : Site (nn (hS S) S.mT S.k j)) : ℂ :=
  (N : ℂ) * polK S Q hj PE μ ν x - ((N : ℂ) * β) * polK S Q hj Pa μ ν x

/-- The point `e_μ − e_ν` of the torus of the side `ℓ`. -/
def reflV (n : ℕ) (μ ν : Fin 4) : Fin 4 → ZMod n := fun i => ((shiftv (fun _ => -1) (Equiv.refl _) μ ν i : ℤ) : ZMod n)

lemma shiftv_abs_le (μ ν i : Fin 4) : |shiftv (fun _ => -1) (Equiv.refl _) μ ν i| ≤ 1 := by
  unfold shiftv
  simp only [show ((-1 : ℤ) = 1) = False by decide, ↓reduceIte, Equiv.refl_apply, Pi.sub_apply]
  by_cases h1 : i = μ <;> by_cases h2 : i = ν <;> by_cases h3 : μ = ν <;> simp_all

lemma nc_reflV {n : ℕ} [NeZero n] (hn : 4 ≤ n) (μ ν i : Fin 4) : |(nc (reflV n μ ν) i : ℝ)| ≤ 1 := by
  have h := shiftv_abs_le μ ν i
  have hv : nc (reflV n μ ν) i = shiftv (fun _ => -1) (Equiv.refl _) μ ν i := by
    unfold nc reflV
    apply Blocks.valMinAbs_intCast
    · have := neg_abs_le (shiftv (fun _ => -1) (Equiv.refl _) μ ν i); omega
    · have := le_abs_self (shiftv (fun _ => -1) (Equiv.refl _) μ ν i); omega
  rw [hv]
  exact_mod_cast h

lemma isSign_neg_one : IsSign (fun _ : Fin 4 => (-1 : ℤ)) := fun _ => Or.inr rfl

/-- **The reflection symmetry of the torus kernel.** -/
lemma torusK_refl (PE Pa : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ) (β : ℝ)
    (hcE : ∀ (P : SignedPerm) {t : Site (SequenceAverages.N0 (zoneT S Q univ j hj))}
      (ht : (zoneT S Q univ j hj).ef t ∈ (zoneT S Q univ j hj).TL j) (c c' : LBond (zoneT S Q univ j hj)),
      PE (P.lbImg (zoneT S Q univ j hj) (zone_isoData S Q hj P ht) c) (P.lbImg (zoneT S Q univ j hj)
        (zone_isoData S Q hj P ht) c') = lbSign P (zoneT S Q univ j hj) c * lbSign P (zoneT S Q univ j hj) c' * PE c c')
    (hca : ∀ (P : SignedPerm) {t : Site (SequenceAverages.N0 (zoneT S Q univ j hj))}
      (ht : (zoneT S Q univ j hj).ef t ∈ (zoneT S Q univ j hj).TL j) (c c' : LBond (zoneT S Q univ j hj)),
      Pa (P.lbImg (zoneT S Q univ j hj) (zone_isoData S Q hj P ht) c) (P.lbImg (zoneT S Q univ j hj)
        (zone_isoData S Q hj P ht) c') = lbSign P (zoneT S Q univ j hj) c * lbSign P (zoneT S Q univ j hj) c' * Pa c c')
    (μ ν : Fin 4) (x : Site (nn (hS S) S.mT S.k j)) :
    torusK S Q hj PE Pa β μ ν (reflV _ μ ν - x) = torusK S Q hj PE Pa β μ ν x := by
  have hr : rT (fun _ => (-1 : ℤ)) isSign_neg_one (Equiv.refl _) (shiftv (fun _ => -1) (Equiv.refl _) μ ν) x =
      reflV _ μ ν - x := by
    funext i
    simp only [rT, Equiv.coe_fn_mk, Equiv.refl_symm, Equiv.refl_apply, reflV, Pi.sub_apply, Int.cast_neg,
      Int.cast_one]
    ring
  have hE := polK_sym S Q hj PE hcE isSign_neg_one (Equiv.refl _) μ ν x
  have ha := polK_sym S Q hj Pa hca isSign_neg_one (Equiv.refl _) μ ν x
  rw [hr] at hE ha
  simp only [Equiv.refl_apply, Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_neg] at hE ha
  unfold torusK
  rw [← hE, ← ha]

/-- **A decay in every coordinate is a decay in `|·|₁` with a quarter of the rate.** -/
lemma decay_n1_of_coord {n : ℕ} [NeZero n] {z : ℂ} {y : Fin 4 → ZMod n} {C δ : ℝ} (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (h : ∀ i, ‖z‖ ≤ C * Real.exp (-δ * |(nc y i : ℝ)|)) : ‖z‖ ≤ C * Real.exp (-(δ / 4) * n1 (nc y)) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |(nc y i : ℝ)|) Finset.univ_nonempty
  refine (h i).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)
  have hn1 : n1 (nc y) ≤ 4 * |(nc y i : ℝ)| := by
    unfold n1
    calc ∑ k, |((nc y k : ℤ) : ℝ)| ≤ ∑ _k : Fin 4, |(nc y i : ℝ)| := Finset.sum_le_sum fun k _ => hi k (mem_univ _)
      _ = 4 * |(nc y i : ℝ)| := by simp
  nlinarith

/-- **The moments of the orders at most two of the torus kernel.** -/
lemma torusK_moments (PE Pa : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ) (β : ℝ) {eE ea er : ℝ}
    (hE0 : ∀ μ ν, ‖∑ x, polK S Q hj PE μ ν x‖ ≤ eE)
    (hE1 : ∀ μ ν κ, ‖∑ x, polK S Q hj PE μ ν x * (nc x κ : ℂ)‖ ≤ eE)
    (hE2 : ∀ μ ν κ l, ‖∑ x, polK S Q hj PE μ ν x * ((nc x κ : ℂ) * (nc x l : ℂ)) -
      (∑ x, polK S Q hj PE 1 2 x * ((nc x 1 : ℂ) * (nc x 2 : ℂ))) * (invTensor μ ν κ l : ℂ)‖ ≤ eE)
    (ha0 : ∀ μ ν, ∑ x, polK S Q hj Pa μ ν x = 0)
    (ha1 : ∀ μ ν κ, ‖∑ x, polK S Q hj Pa μ ν x * (nc x κ : ℂ)‖ ≤ ea)
    (ha2 : ∀ μ ν κ l, ‖∑ x, polK S Q hj Pa μ ν x * ((nc x κ : ℂ) * (nc x l : ℂ)) - invTensor μ ν κ l‖ ≤ ea)
    (hβ : ‖(β : ℂ) - ∑ x, polK S Q hj PE 1 2 x * ((nc x 1 : ℂ) * (nc x 2 : ℂ))‖ ≤ er) (μ ν : Fin 4) :
    ‖∑ x, torusK S Q hj PE Pa β μ ν x‖ ≤ N * (eE + |β| * ea + 2 * er) ∧
      (∀ κ, ‖∑ x, torusK S Q hj PE Pa β μ ν x * (nc x κ : ℂ)‖ ≤ N * (eE + |β| * ea + 2 * er)) ∧
      ∀ κ l, ‖∑ x, torusK S Q hj PE Pa β μ ν x * ((nc x κ : ℂ) * (nc x l : ℂ))‖ ≤ N * (eE + |β| * ea + 2 * er) := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hea : 0 ≤ ea := (norm_nonneg _).trans (ha1 0 0 0)
  have her : 0 ≤ er := (norm_nonneg _).trans hβ
  have heE : 0 ≤ eE := (norm_nonneg _).trans (hE0 0 0)
  have hNβ : ‖((N : ℂ) * β)‖ = N * |β| := by
    rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
  have hsum : ∀ w : Site (nn (hS S) S.mT S.k j) → ℂ, ∑ x, torusK S Q hj PE Pa β μ ν x * w x =
      (N : ℂ) * ∑ x, polK S Q hj PE μ ν x * w x - ((N : ℂ) * β) * ∑ x, polK S Q hj Pa μ ν x * w x := fun w => by
    unfold torusK
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  have hb : |β| * ea ≥ 0 := by positivity
  refine ⟨?_, fun κ => ?_, fun κ l => ?_⟩
  · have := hsum (fun _ => 1)
    simp only [mul_one] at this
    rw [this, ha0, mul_zero, sub_zero, norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left ((hE0 μ ν).trans (by linarith)) hN
  · rw [hsum (fun x => (nc x κ : ℂ))]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_natCast, hNβ]
    have h1 := mul_le_mul_of_nonneg_left (hE1 μ ν κ) hN
    have h2 := mul_le_mul_of_nonneg_left (ha1 μ ν κ) (mul_nonneg hN (abs_nonneg β))
    nlinarith
  · rw [hsum (fun x => (nc x κ : ℂ) * (nc x l : ℂ))]
    set A := ∑ x, polK S Q hj PE μ ν x * ((nc x κ : ℂ) * (nc x l : ℂ))
    set B := ∑ x, polK S Q hj Pa μ ν x * ((nc x κ : ℂ) * (nc x l : ℂ))
    set b := ∑ x, polK S Q hj PE 1 2 x * ((nc x 1 : ℂ) * (nc x 2 : ℂ))
    have e : (N : ℂ) * A - (N : ℂ) * β * B = (N : ℂ) * (A - b * (invTensor μ ν κ l : ℂ)) -
        (N : ℂ) * (((β : ℂ) - b) * (invTensor μ ν κ l : ℂ)) - ((N : ℂ) * β) * (B - invTensor μ ν κ l) := by ring
    rw [e]
    have hinv : ‖(invTensor μ ν κ l : ℂ)‖ ≤ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_invTensor_le μ ν κ l
    have t1 : ‖(N : ℂ) * (A - b * (invTensor μ ν κ l : ℂ))‖ ≤ N * eE := by
      rw [norm_mul, Complex.norm_natCast]; exact mul_le_mul_of_nonneg_left (hE2 μ ν κ l) hN
    have t2 : ‖(N : ℂ) * (((β : ℂ) - b) * (invTensor μ ν κ l : ℂ))‖ ≤ N * (2 * er) := by
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ?_ hN
      nlinarith [norm_nonneg ((β : ℂ) - b), norm_nonneg ((invTensor μ ν κ l : ℂ))]
    have t3 : ‖((N : ℂ) * β) * (B - invTensor μ ν κ l)‖ ≤ N * (|β| * ea) := by
      rw [norm_mul, hNβ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ha2 μ ν κ l) (abs_nonneg β)) hN
    have := norm_sub_le ((N : ℂ) * (A - b * (invTensor μ ν κ l : ℂ)) -
      (N : ℂ) * (((β : ℂ) - b) * (invTensor μ ν κ l : ℂ))) (((N : ℂ) * β) * (B - invTensor μ ν κ l))
    have := norm_sub_le ((N : ℂ) * (A - b * (invTensor μ ν κ l : ℂ)))
      ((N : ℂ) * (((β : ℂ) - b) * (invTensor μ ν κ l : ℂ)))
    nlinarith

end RetainedSmallField
end CoreLean

end
