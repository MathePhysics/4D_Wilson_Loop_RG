module

public import CoreLean.NC5a

@[expose] public section

/-! # `lem:near-cancellation`, Step 5 (part 2): the moments at a bond

Proof of `lem:near-cancellation`, Step 5: "Let `F` be a function on the edges which vanishes outside the bonds of `Q`
and equals `𝗊(n_x(c), ν)` at a bond `c` of the direction `ν`, where `𝗊(·, ν)` is a polynomial of the degree at most
two with coefficients `𝗊_{ν,γ}`. By `eq:near-cancellation-kernel`,
`D²𝔚(0)[ξ1_b, F] = Σ_{ν,γ} tr(ξ𝗊_{ν,γ})(Σ_n K_{μν}(n)n^γ + Σ_n ε(b, c_n)n^γ)`, the sums over the `n` for which
`c_n ≔ ⟨x + n, x + n + e_ν⟩` is a bond of `Q`. [...] So
`|D²𝔚(0)[ξ1_b, F]| ≤ C(C_Φ/r)²Φ⁰‖ξ‖(ϑ + e^{−δR})max_{ν,γ}‖𝗊_{ν,γ}‖`."

Here the polynomial is `Σ_{α∈T} n^α𝗊_{ν,α}` for a finite set `T` of multi-indices of the order `< 4` (the proof uses the
orders `≤ 2`), the kernel `K` and the errors `ε` are those of (c) with `A = (C_Φ/r)²Φ⁰`, and the bound is
`A‖ξ‖(e^{−δR} + ϑ)Σ_{ν,α} m_δ(α)‖𝗊_{ν,α}‖` (`moments_bond`). The sum over the edges is rewritten as the sum over the pairs
`(ν, n)` with `c_n` a bond of `Q` (`sum_bonds`).
* `sum_bonds`, `ntr_poly`, `moments_bond`. -/

open Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedNear

open NearCancellationR VanishingMoments

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {q : P} {R : ℝ} {Ed : Type*} [Fintype Ed] [DecidableEq Ed]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (Γ : NCGraph q R Ed)

omit [DecidableEq Ed] in
open Classical in
/-- **The sum over the edges as a sum over the bonds `c_n = ⟨x + n, x + n + e_ν⟩` of `Q`**, for a function `f` of the
edges which vanishes at the other edges. -/
theorem sum_bonds {x : Z4} (hx : lpt x ∈ cube q R) (f : Ed → ℂ) (hf : ∀ c, (∀ b, Γ.bond b ≠ c) → f c = 0) :
    ∑ c, f c = ∑ ν, ∑ n ∈ (box R).filter (fun n => InCube q (4 * R) (x + n, ν)),
      (if h : InCube q (4 * R) (x + n, ν) then f (Γ.bond ⟨(x + n, ν), h⟩) else 0) := by
  classical
  have h1 : ∑ c, f c = ∑ c ∈ Finset.univ.filter (fun c => ∃ b, Γ.bond b = c), f c := by
    refine (Finset.sum_filter_of_ne fun c _ hc => ?_).symm
    by_contra hnb
    push Not at hnb
    exact hc (hf c hnb)
  have h2 : ∑ p ∈ (Finset.univ ×ˢ box R).filter (fun p : Fin 4 × Z4 => InCube q (4 * R) (x + p.2, p.1)),
      (if h : InCube q (4 * R) (x + p.2, p.1) then f (Γ.bond ⟨(x + p.2, p.1), h⟩) else 0) =
      ∑ c ∈ Finset.univ.filter (fun c => ∃ b, Γ.bond b = c), f c := by
    refine Finset.sum_bij (fun p hp => Γ.bond ⟨(x + p.2, p.1), (Finset.mem_filter.1 hp).2⟩)
      (fun p hp => Finset.mem_filter.2 ⟨Finset.mem_univ _, _, rfl⟩) (fun p₁ hp₁ p₂ hp₂ h => ?_) (fun c hc => ?_)
      (fun p hp => dite_eq_left_of_eq_true (eq_true (Finset.mem_filter.1 hp).2))
    · have h' := congrArg Subtype.val (Γ.bond_inj h)
      simp only [Prod.mk.injEq, add_right_inj] at h'
      exact Prod.ext h'.2 h'.1
    · obtain ⟨b', rfl⟩ := (Finset.mem_filter.1 hc).2
      have hb' : InCube q (4 * R) (x + (b'.1.1 - x), b'.1.2) := by
        rw [add_sub_cancel]; exact b'.2
      refine ⟨(b'.1.2, b'.1.1 - x), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _,
        mem_box hx hb'⟩, hb'⟩, ?_⟩
      exact congrArg Γ.bond (Subtype.ext (Prod.ext (add_sub_cancel _ _) rfl))
  rw [h1, ← h2, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Finset.sum_filter]

/-- `tr(ξΣ_α n^α𝗊_α) = Σ_α n^α tr(ξ𝗊_α)`. -/
lemma ntr_poly (ξ : Mat) {T : Finset (Fin 4 → ℕ)} (n : Z4) (qc : (Fin 4 → ℕ) → Mat) :
    ntr (ξ * ∑ α ∈ T, mono α n • qc α) = ∑ α ∈ T, (mono α n : ℂ) * ntr (ξ * qc α) := by
  simp only [ntr, Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul]
  ring

open Classical in
/-- **The moments at a bond** (Step 5). -/
theorem moments_bond (hR : 1 ≤ R) {δ A ϑ : ℝ} (hδ : 0 < δ) (hϑ : 0 ≤ ϑ) {ι : Type*} [Fintype ι]
    {Wf : ι → V hG Ed → ℂ} {K : Fin 4 → Fin 4 → Z4 → ℂ} (hKb : ∀ μ ν z, ‖K μ ν z‖ ≤ A * Real.exp (-δ * n1 z))
    (hKm : ∀ μ ν, VanMom (K μ ν) 4) {ε : BondQ q R → BondQ q R → ℂ} (b : BondQ q R) (hb : lpt b.1.1 ∈ cube q R)
    (hker : ∀ c : BondQ q R, (∀ X' Y' : gc hG,
      fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 (Pi.single (Γ.bond b) X') (Pi.single (Γ.bond c) Y') =
        (K b.1.2 c.1.2 (c.1.1 - b.1.1) + ε b c) * ntr ((X' : Mat) * (Y' : Mat))) ∧
      ‖ε b c‖ ≤ ϑ * A * Real.exp (-δ * n1 (c.1.1 - b.1.1)))
    (T : Finset (Fin 4 → ℕ)) (hT : ∀ α ∈ T, ∑ i, α i < 4) (qc : Fin 4 → (Fin 4 → ℕ) → Mat)
    (F : V hG Ed) (hF0 : ∀ c, (∀ b', Γ.bond b' ≠ c) → F c = 0)
    (hF : ∀ c : BondQ q R, (F (Γ.bond c) : Mat) = ∑ α ∈ T, mono α (c.1.1 - b.1.1) • qc c.1.2 α) (ξ : gc hG) :
    ‖fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 (Pi.single (Γ.bond b) ξ) F‖ ≤
      A * ‖(ξ : Mat)‖ * (Real.exp (-δ * R) + ϑ) * ∑ ν, ∑ α ∈ T, momC δ α * ‖qc ν α‖ := by
  classical
  have hA : 0 ≤ A := Decay.nonneg (f := K b.1.2 b.1.2) (δ := δ) (hKb _ _)
  -- the errors at the bonds `c_n`
  let εd : Fin 4 → Z4 → ℂ := fun ν n =>
    if h : InCube q (4 * R) (b.1.1 + n, ν) then ε b ⟨(b.1.1 + n, ν), h⟩ else 0
  -- the bilinear form, edge by edge
  have h1 : fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 (Pi.single (Γ.bond b) ξ) F =
      ∑ c, fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 (Pi.single (Γ.bond b) ξ) (Pi.single c (F c)) := by
    conv_lhs => rw [← Finset.univ_sum_single F]
    exact map_sum _ _ _
  have h2 := sum_bonds Γ hb (fun c => fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 (Pi.single (Γ.bond b) ξ) (Pi.single c (F c)))
    fun c hc => by simp only [hF0 c hc, Pi.single_zero, map_zero]
  -- the value at a bond `c_n`
  have h3 : ∀ ν n, ∀ h : InCube q (4 * R) (b.1.1 + n, ν),
      fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 (Pi.single (Γ.bond b) ξ)
        (Pi.single (Γ.bond ⟨(b.1.1 + n, ν), h⟩) (F (Γ.bond ⟨(b.1.1 + n, ν), h⟩))) =
      ∑ α ∈ T, ntr ((ξ : Mat) * qc ν α) * (mono α n • K b.1.2 ν n + mono α n • εd ν n) := by
    intro ν n h
    have e1 := (hker ⟨(b.1.1 + n, ν), h⟩).1 ξ (F (Γ.bond ⟨(b.1.1 + n, ν), h⟩))
    have e2 := hF ⟨(b.1.1 + n, ν), h⟩
    refine e1.trans ?_
    rw [e2]
    simp only [εd, dite_eq_left_of_eq_true (eq_true h), add_sub_cancel_left]
    rw [ntr_poly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← smul_add, Complex.real_smul]
    ring
  -- the moments
  have h4 : fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 (Pi.single (Γ.bond b) ξ) F =
      ∑ ν, ∑ α ∈ T, ntr ((ξ : Mat) * qc ν α) *
        (∑ n ∈ (box R).filter (fun n => InCube q (4 * R) (b.1.1 + n, ν)), mono α n • K b.1.2 ν n +
          ∑ n ∈ (box R).filter (fun n => InCube q (4 * R) (b.1.1 + n, ν)), mono α n • εd ν n) := by
    rw [h1, h2]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Finset.sum_congr rfl fun n hn => by rw [dite_eq_left_of_eq_true (eq_true (Finset.mem_filter.1 hn).2), h3 ν n (Finset.mem_filter.1 hn).2],
      Finset.sum_comm]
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
  have hterm : ∀ ν, ∀ α ∈ T, ‖ntr ((ξ : Mat) * qc ν α) *
      (∑ n ∈ (box R).filter (fun n => InCube q (4 * R) (b.1.1 + n, ν)), mono α n • K b.1.2 ν n +
        ∑ n ∈ (box R).filter (fun n => InCube q (4 * R) (b.1.1 + n, ν)), mono α n • εd ν n)‖ ≤
      A * ‖(ξ : Mat)‖ * (Real.exp (-δ * R) + ϑ) * (momC δ α * ‖qc ν α‖) := by
    intro ν α hα
    have t1 := moment_tail hδ (hKb b.1.2 ν) (hKm b.1.2 ν) (hT α hα) _ (hS ν)
    rw [show -(δ / 2) * (2 * R) = -δ * R by ring] at t1
    have t2 := eps_moment hδ (mul_nonneg hϑ hA) _ (he ν) α
    have t3 := norm_ntr_mul_op (ξ : Mat) (qc ν α)
    have hm := momC_nonneg δ α
    have hp : 0 ≤ A * momC δ α * Real.exp (-δ * R) + ϑ * A * momC δ α :=
      add_nonneg (mul_nonneg (mul_nonneg hA hm) (Real.exp_pos _).le) (mul_nonneg (mul_nonneg hϑ hA) hm)
    rw [norm_mul]
    calc _ ≤ (‖(ξ : Mat)‖ * ‖qc ν α‖) * (A * momC δ α * Real.exp (-δ * R) + ϑ * A * momC δ α) :=
          mul_le_mul t3 ((norm_add_le _ _).trans (add_le_add t1 t2)) (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = A * ‖(ξ : Mat)‖ * (Real.exp (-δ * R) + ϑ) * (momC δ α * ‖qc ν α‖) := by ring
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ν _ => (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun α hα => hterm ν α hα

end RetainedNear
end CoreLean

end
