module

public import CoreLean.NC5b

@[expose] public section

/-! # `lem:near-cancellation`, Step 6 (part 1): the moments with a remainder

Proof of `lem:near-cancellation`, Step 6: the terms `D²𝔚(0)[η1_b, F]` with `F` a polynomial in `n` plus a remainder
at the bonds of `Q`. At the bonds `b = ⟨x, x + e_μ⟩`, `x ∈ Q₂`, and `c` of `Q`, `eq:near-cancellation-kernel` gives
`D²𝔚(0)[η1_b, Y1_c] = (K_{μν}(n) + ε(b, c))tr(ηY)`, which depends on `F(c)` through `tr(ηF(c))` only; so a function
`F` which vanishes outside the bonds of `Q` and equals `Σ_{α∈T} n^α𝗊_{ν,α} + r(c)` at a bond `c = c_n`, with matrices
`𝗊_{ν,α}` and `r(c)` (not necessarily in `𝔤^c`), `‖r(c)‖ ≤ f(1 + |n|₁)^p`, has
`|D²𝔚(0)[η1_b, F]| ≤ A‖η‖((e^{−δR} + ϑ)Σ_{ν,α}m_δ(α)‖𝗊_{ν,α}‖ + 4(1 + ϑ)f·M_δ(p))` (`moments_rem`): the polynomial part
by the moments of Step 5, the remainder by `Σ_n(1 + |n|₁)^pe^{−δ|n|₁} ≤ M_δ(p) ≔ p!(2/δ)^pe^{δ/2}m_δ(0)` (`one_add_pow_exp_le`,
`rem_sum`).
* `momP`, `momP_nonneg`, `one_add_pow_exp_le`, `rem_sum`, `moments_rem`. -/

open Metric
open scoped Matrix.Norms.L2Operator Nat

noncomputable section

namespace CoreLean
namespace RetainedNear

open NearCancellationR VanishingMoments

/-- `M_δ(p) = p!(2/δ)^pe^{δ/2}m_δ(0)`. -/
def momP (δ : ℝ) (p : ℕ) : ℝ := p ! * (2 / δ) ^ p * Real.exp (δ / 2) * momC δ 0

lemma momP_nonneg {δ : ℝ} (hδ : 0 < δ) (p : ℕ) : 0 ≤ momP δ p := by
  have := momC_nonneg δ 0
  unfold momP; positivity

/-- `(1 + t)^pe^{−δt} ≤ p!(2/δ)^pe^{δ/2}e^{−δt/2}`. -/
lemma one_add_pow_exp_le {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) (p : ℕ) :
    (1 + t) ^ p * Real.exp (-δ * t) ≤ p ! * (2 / δ) ^ p * Real.exp (δ / 2) * Real.exp (-(δ / 2) * t) := by
  have hx : 0 ≤ δ * (1 + t) / 2 := by positivity
  have h := Real.pow_div_factorial_le_exp (δ * (1 + t) / 2) hx p
  have hf : (0 : ℝ) < p ! := by exact_mod_cast Nat.factorial_pos p
  rw [div_le_iff₀ hf] at h
  have e1 : (δ * (1 + t) / 2) ^ p = (δ / 2) ^ p * (1 + t) ^ p := by rw [← mul_pow]; ring_nf
  have hd : (0 : ℝ) < (δ / 2) ^ p := by positivity
  have h2 : (1 + t) ^ p ≤ (2 / δ) ^ p * (Real.exp (δ * (1 + t) / 2) * p !) := by
    rw [e1] at h
    have e2 : (2 / δ) ^ p * (δ / 2) ^ p = 1 := by
      rw [← mul_pow, div_mul_div_comm, mul_comm 2 δ, div_self (by positivity), one_pow]
    calc (1 + t) ^ p = (2 / δ) ^ p * ((δ / 2) ^ p * (1 + t) ^ p) := by rw [← mul_assoc, e2, one_mul]
      _ ≤ (2 / δ) ^ p * (Real.exp (δ * (1 + t) / 2) * p !) :=
        mul_le_mul_of_nonneg_left h (by positivity)
  have e3 : Real.exp (δ * (1 + t) / 2) * Real.exp (-δ * t) = Real.exp (δ / 2) * Real.exp (-(δ / 2) * t) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  calc (1 + t) ^ p * Real.exp (-δ * t) ≤ (2 / δ) ^ p * (Real.exp (δ * (1 + t) / 2) * p !) * Real.exp (-δ * t) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = p ! * (2 / δ) ^ p * (Real.exp (δ * (1 + t) / 2) * Real.exp (-δ * t)) := by ring
    _ = p ! * (2 / δ) ^ p * Real.exp (δ / 2) * Real.exp (-(δ / 2) * t) := by rw [e3]; ring

/-- `Σ_{n∈S}(1 + |n|₁)^pe^{−δ|n|₁} ≤ M_δ(p)`. -/
lemma rem_sum {δ : ℝ} (hδ : 0 < δ) (p : ℕ) (S : Finset Z4) :
    ∑ n ∈ S, (1 + n1 n) ^ p * Real.exp (-δ * n1 n) ≤ momP δ p := by
  have hb : ∀ n ∈ S, (1 + n1 n) ^ p * Real.exp (-δ * n1 n) ≤
      p ! * (2 / δ) ^ p * Real.exp (δ / 2) * (|mono 0 n| * Real.exp (-(δ / 2) * n1 n)) := fun n _ => by
    have h := one_add_pow_exp_le hδ (n1_nonneg n) p
    have hm : |mono 0 n| = 1 := by simp [mono]
    rw [hm, one_mul]; exact h
  refine (Finset.sum_le_sum hb).trans ?_
  rw [← Finset.mul_sum, momP]
  exact mul_le_mul_of_nonneg_left ((summable_mono_exp 0 (half_pos hδ)).sum_le_tsum S fun _ _ => by positivity)
    (by positivity)

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {q : P} {R : ℝ} {Ed : Type*} [Fintype Ed] [DecidableEq Ed]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (Γ : NCGraph q R Ed)

open Classical in
/-- **The moments with a remainder.** -/
theorem moments_rem (hR : 1 ≤ R) {δ A ϑ : ℝ} (hδ : 0 < δ) (hϑ : 0 ≤ ϑ) {ι : Type*} [Fintype ι]
    {Wf : ι → V hG Ed → ℂ} {K : Fin 4 → Fin 4 → Z4 → ℂ} (hKb : ∀ μ ν z, ‖K μ ν z‖ ≤ A * Real.exp (-δ * n1 z))
    (hKm : ∀ μ ν, VanMom (K μ ν) 4) {ε : BondQ q R → BondQ q R → ℂ} (b : BondQ q R) (hb : lpt b.1.1 ∈ cube q R)
    (hker : ∀ c : BondQ q R, (∀ X' Y' : gc hG,
      fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 (Pi.single (Γ.bond b) X') (Pi.single (Γ.bond c) Y') =
        (K b.1.2 c.1.2 (c.1.1 - b.1.1) + ε b c) * ntr ((X' : Mat) * (Y' : Mat))) ∧
      ‖ε b c‖ ≤ ϑ * A * Real.exp (-δ * n1 (c.1.1 - b.1.1)))
    (T : Finset (Fin 4 → ℕ)) (hT : ∀ α ∈ T, ∑ i, α i < 4) (qc : Fin 4 → (Fin 4 → ℕ) → Mat)
    {f : ℝ} (hf : 0 ≤ f) (p : ℕ) (rm : BondQ q R → Mat) (hrm : ∀ c, ‖rm c‖ ≤ f * (1 + n1 (c.1.1 - b.1.1)) ^ p)
    (F : V hG Ed) (hF0 : ∀ c, (∀ b', Γ.bond b' ≠ c) → F c = 0)
    (hF : ∀ c : BondQ q R, (F (Γ.bond c) : Mat) = ∑ α ∈ T, mono α (c.1.1 - b.1.1) • qc c.1.2 α + rm c)
    (η : gc hG) :
    ‖fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 (Pi.single (Γ.bond b) η) F‖ ≤
      A * ‖(η : Mat)‖ * ((Real.exp (-δ * R) + ϑ) * ∑ ν, ∑ α ∈ T, momC δ α * ‖qc ν α‖ +
        4 * (1 + ϑ) * f * momP δ p) := by
  have hA : 0 ≤ A := Decay.nonneg (f := K b.1.2 b.1.2) (δ := δ) (hKb _ _)
  -- the errors and the remainders at the bonds `c_n`
  let εd : Fin 4 → Z4 → ℂ := fun ν n =>
    if h : InCube q (4 * R) (b.1.1 + n, ν) then ε b ⟨(b.1.1 + n, ν), h⟩ else 0
  let rd : Fin 4 → Z4 → Mat := fun ν n =>
    if h : InCube q (4 * R) (b.1.1 + n, ν) then rm ⟨(b.1.1 + n, ν), h⟩ else 0
  have h1 : fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 (Pi.single (Γ.bond b) η) F =
      ∑ c, fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 (Pi.single (Γ.bond b) η) (Pi.single c (F c)) := by
    conv_lhs => rw [← Finset.univ_sum_single F]
    exact map_sum _ _ _
  have h2 := sum_bonds Γ hb (fun c => fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 (Pi.single (Γ.bond b) η) (Pi.single c (F c)))
    fun c hc => by simp only [hF0 c hc, Pi.single_zero, map_zero]
  -- the value at a bond `c_n`
  have h3 : ∀ ν n, ∀ h : InCube q (4 * R) (b.1.1 + n, ν),
      fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 (Pi.single (Γ.bond b) η)
        (Pi.single (Γ.bond ⟨(b.1.1 + n, ν), h⟩) (F (Γ.bond ⟨(b.1.1 + n, ν), h⟩))) =
      ∑ α ∈ T, ntr ((η : Mat) * qc ν α) * (mono α n • K b.1.2 ν n + mono α n • εd ν n) +
        (K b.1.2 ν n + εd ν n) * ntr ((η : Mat) * rd ν n) := by
    intro ν n h
    have e1 := (hker ⟨(b.1.1 + n, ν), h⟩).1 η (F (Γ.bond ⟨(b.1.1 + n, ν), h⟩))
    have e2 := hF ⟨(b.1.1 + n, ν), h⟩
    refine e1.trans ?_
    rw [e2]
    simp only [εd, rd, dite_eq_left_of_eq_true (eq_true h), add_sub_cancel_left]
    rw [Matrix.mul_add, ntr_add', ntr_poly, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← smul_add, Complex.real_smul]
    ring
  -- the moments and the remainder
  have h4 : fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 (Pi.single (Γ.bond b) η) F =
      ∑ ν, (∑ α ∈ T, ntr ((η : Mat) * qc ν α) *
        (∑ n ∈ (box R).filter (fun n => InCube q (4 * R) (b.1.1 + n, ν)), mono α n • K b.1.2 ν n +
          ∑ n ∈ (box R).filter (fun n => InCube q (4 * R) (b.1.1 + n, ν)), mono α n • εd ν n) +
        ∑ n ∈ (box R).filter (fun n => InCube q (4 * R) (b.1.1 + n, ν)),
          (K b.1.2 ν n + εd ν n) * ntr ((η : Mat) * rd ν n)) := by
    rw [h1, h2]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Finset.sum_congr rfl fun n hn => by rw [dite_eq_left_of_eq_true (eq_true (Finset.mem_filter.1 hn).2),
      h3 ν n (Finset.mem_filter.1 hn).2], Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
  rw [h4]
  have hS : ∀ ν, ∀ n ∉ (box R).filter (fun n => InCube q (4 * R) (b.1.1 + n, ν)), 2 * R ≤ n1 n :=
    fun ν n hn => not_bond_far hR hb fun h => hn (Finset.mem_filter.2 ⟨mem_box hb h, h⟩)
  have he : ∀ ν, ∀ n ∈ (box R).filter (fun n => InCube q (4 * R) (b.1.1 + n, ν)),
      ‖εd ν n‖ ≤ ϑ * A * Real.exp (-δ * n1 n) := fun ν n hn => by
    have h := (Finset.mem_filter.1 hn).2
    simp only [εd, dite_eq_left_of_eq_true (eq_true h)]
    have := (hker ⟨(b.1.1 + n, ν), h⟩).2
    simpa only [add_sub_cancel_left] using this
  have hr : ∀ ν, ∀ n ∈ (box R).filter (fun n => InCube q (4 * R) (b.1.1 + n, ν)),
      ‖rd ν n‖ ≤ f * (1 + n1 n) ^ p := fun ν n hn => by
    have h := (Finset.mem_filter.1 hn).2
    simp only [rd, dite_eq_left_of_eq_true (eq_true h)]
    have := hrm ⟨(b.1.1 + n, ν), h⟩
    simpa only [add_sub_cancel_left] using this
  have hterm : ∀ ν, ∀ α ∈ T, ‖ntr ((η : Mat) * qc ν α) *
      (∑ n ∈ (box R).filter (fun n => InCube q (4 * R) (b.1.1 + n, ν)), mono α n • K b.1.2 ν n +
        ∑ n ∈ (box R).filter (fun n => InCube q (4 * R) (b.1.1 + n, ν)), mono α n • εd ν n)‖ ≤
      A * ‖(η : Mat)‖ * (Real.exp (-δ * R) + ϑ) * (momC δ α * ‖qc ν α‖) := by
    intro ν α hα
    have t1 := moment_tail hδ (hKb b.1.2 ν) (hKm b.1.2 ν) (hT α hα) _ (hS ν)
    rw [show -(δ / 2) * (2 * R) = -δ * R by ring] at t1
    have t2 := eps_moment hδ (mul_nonneg hϑ hA) _ (he ν) α
    have t3 := norm_ntr_mul_op (η : Mat) (qc ν α)
    have hm := momC_nonneg δ α
    rw [norm_mul]
    calc _ ≤ (‖(η : Mat)‖ * ‖qc ν α‖) * (A * momC δ α * Real.exp (-δ * R) + ϑ * A * momC δ α) :=
          mul_le_mul t3 ((norm_add_le _ _).trans (add_le_add t1 t2)) (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = A * ‖(η : Mat)‖ * (Real.exp (-δ * R) + ϑ) * (momC δ α * ‖qc ν α‖) := by ring
  have hrem : ∀ ν, ‖∑ n ∈ (box R).filter (fun n => InCube q (4 * R) (b.1.1 + n, ν)),
      (K b.1.2 ν n + εd ν n) * ntr ((η : Mat) * rd ν n)‖ ≤ A * ‖(η : Mat)‖ * ((1 + ϑ) * f * momP δ p) := by
    intro ν
    have hc : 0 ≤ A * (1 + ϑ) * ‖(η : Mat)‖ * f := by
      have := norm_nonneg (η : Mat)
      have h1ϑ : 0 ≤ 1 + ϑ := by linarith only [hϑ]
      positivity
    have hb' : ∀ n ∈ (box R).filter (fun n => InCube q (4 * R) (b.1.1 + n, ν)),
        ‖(K b.1.2 ν n + εd ν n) * ntr ((η : Mat) * rd ν n)‖ ≤
          A * (1 + ϑ) * ‖(η : Mat)‖ * f * ((1 + n1 n) ^ p * Real.exp (-δ * n1 n)) := fun n hn => by
      rw [norm_mul]
      have k1 : ‖K b.1.2 ν n + εd ν n‖ ≤ A * (1 + ϑ) * Real.exp (-δ * n1 n) := by
        refine (norm_add_le _ _).trans ?_
        have := add_le_add (hKb b.1.2 ν n) (he ν n hn)
        linarith only [this]
      have k2 : ‖ntr ((η : Mat) * rd ν n)‖ ≤ ‖(η : Mat)‖ * (f * (1 + n1 n) ^ p) :=
        (norm_ntr_mul_op _ _).trans (mul_le_mul_of_nonneg_left (hr ν n hn) (norm_nonneg _))
      calc _ ≤ A * (1 + ϑ) * Real.exp (-δ * n1 n) * (‖(η : Mat)‖ * (f * (1 + n1 n) ^ p)) :=
            mul_le_mul k1 k2 (norm_nonneg _) ((norm_nonneg _).trans k1)
        _ = _ := by ring
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hb').trans ?_)
    rw [← Finset.mul_sum]
    calc _ ≤ A * (1 + ϑ) * ‖(η : Mat)‖ * f * momP δ p := mul_le_mul_of_nonneg_left (rem_sum hδ p _) hc
      _ = _ := by ring
  refine (norm_sum_le _ _).trans ?_
  calc ∑ ν, ‖_‖ ≤ ∑ ν : Fin 4, (A * ‖(η : Mat)‖ * (Real.exp (-δ * R) + ϑ) * ∑ α ∈ T, momC δ α * ‖qc ν α‖ +
        A * ‖(η : Mat)‖ * ((1 + ϑ) * f * momP δ p)) := by
        refine Finset.sum_le_sum fun ν _ => (norm_add_le _ _).trans (add_le_add ?_ (hrem ν))
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun α hα => hterm ν α hα
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        simp only [nsmul_eq_mul]
        ring

end RetainedNear
end CoreLean

end
