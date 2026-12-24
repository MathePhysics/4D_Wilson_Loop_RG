module

public import CoreLean.JC1
public import CoreLean.NC7b

@[expose] public section

/-! # `lem:jet-cancellation` (part 2): the bound of the function of the factor

Proof of `lem:jet-cancellation`: "For `|ε| ≤ ε₁` we have `‖εB‖_∞ ≤ r`, and (b) with `m = 1` gives
`|D𝔚_X(εB)[δB]| ≤ Φ⁰_X(C_Φ/r)e^{−δ dist(X, supp δB)}hα'` for every `X ∈ 𝒳`. The function `δB` does not vanish at at most
`4(2R + 1)⁴ ≤ 2^{11}R⁴` bonds, whose first ends lie in `Q₂`; so `supp δB` consists of at most `2^{12}R⁴` points `e`, all
of them in `Q`, and `e^{−δ dist(X, supp δB)} ≤ Σ_e e^{−δ dist(e, X)/64}`. Summing over `X` with the first part of
`eq:near-cancellation-sum` at each of the points `e`, `|g(ε)| ≤ G ≔ 2^{12}(C_Φ/r)Φ⁰R⁴hα'`."

The first ends of the bonds which carry `δB` lie in `boxQR q R`, the points of `ℤ⁴` within the `ℓ^∞`-distance `R` of
the centre, at most `(2R + 1)⁴` of them (`card_boxQR`); the ends are indexed by `(μ, y, s)` with `s` choosing the end
(`endPt`), `8(2R + 1)⁴ ≤ 2^{12}R⁴` indices. With `D_X` the smallest distance of `X` from these ends, (b) applies with
`D = D_X`, and `e^{−δD_X} ≤ Σ_e e^{−δ dist(e, X)/64}` (`D1_bound`).
* `boxQR`, `mem_boxQR`, `card_boxQR`, `endPt`, `D1_bound`. -/

open Metric Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedNear

open NearCancellationR VanishingMoments

/-- The points of `ℤ⁴` within the `ℓ^∞`-distance `R` of `q`. -/
def boxQR (q : P) (R : ℝ) : Finset Z4 := Fintype.piFinset fun i => Finset.Icc ⌈q i - R⌉ ⌊q i + R⌋

lemma mem_boxQR {q : P} {R : ℝ} {y : Z4} : y ∈ boxQR q R ↔ lpt y ∈ cube q R := by
  rw [boxQR, Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, lpt_apply, abs_le]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

lemma card_boxQR (q : P) {R : ℝ} (hR : 0 ≤ R) : ((boxQR q R).card : ℝ) ≤ (2 * R + 1) ^ 4 := by
  rw [boxQR, Fintype.card_piFinset, Nat.cast_prod]
  have h : ∀ i, (((Finset.Icc ⌈q i - R⌉ ⌊q i + R⌋).card : ℕ) : ℝ) ≤ 2 * R + 1 := fun i => by
    rw [Int.card_Icc]
    have h2 : (⌈q i - R⌉ : ℝ) ≥ q i - R := Int.le_ceil _
    have h3 : (⌊q i + R⌋ : ℝ) ≤ q i + R := Int.floor_le _
    rcases le_or_gt 0 (⌊q i + R⌋ + 1 - ⌈q i - R⌉) with h4 | h4
    · rw [show ((Int.toNat (⌊q i + R⌋ + 1 - ⌈q i - R⌉) : ℕ) : ℝ) =
          ((⌊q i + R⌋ + 1 - ⌈q i - R⌉ : ℤ) : ℝ) by exact_mod_cast Int.toNat_of_nonneg h4]
      push_cast
      linarith
    · rw [Int.toNat_of_nonpos h4.le]; simp; linarith
  calc ∏ i, (((Finset.Icc ⌈q i - R⌉ ⌊q i + R⌋).card : ℕ) : ℝ) ≤ ∏ _i : Fin 4, (2 * R + 1) :=
        Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => h i
    _ = (2 * R + 1) ^ 4 := by simp

/-- The end of the bond `⟨y, y + e_μ⟩` chosen by `s`. -/
def endPt (i : Fin 4 × Z4 × Bool) : P := if i.2.2 then lpt (i.2.1 + ev i.1) else lpt i.2.1

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {q : P} {R : ℝ} {Ed : Type*} [Fintype Ed] [DecidableEq Ed]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (Γ : NCGraph q R Ed)

/-- **`|D𝔚(B'')[δB]| ≤ 2^{12}(C_Φ/r)Φ⁰R⁴hα'`** for `‖B''‖ ≤ r`. -/
theorem D1_bound {ι : Type*} [Fintype ι] {δ r CΦ Φ0 ϑ : ℝ} {Xs : ι → Set P} {Wf : ι → V hG Ed → ℂ}
    {Φx : ι → ℝ} (H : NCHyp hG Γ δ r CΦ Φ0 ϑ Xs Wf Φx) (hR : 2 ≤ R) (hr : 0 < r) (hδ : 0 < δ) (hCΦ : 0 ≤ CΦ)
    (hΦ0 : 0 ≤ Φ0) {h α' β : ℝ} {δB : V hG Ed} (hδB : DataBounds Γ h α' β δB) (hha' : 0 ≤ h * α')
    (hQ2 : ∀ b : BondQ q R, lpt b.1.1 ∉ cube q R → δB (Γ.bond b) = 0) {B'' : V hG Ed} (hB'' : ‖B''‖ ≤ r) :
    ‖fderiv ℂ (Wsum Wf) B'' δB‖ ≤ 2 ^ 12 * (CΦ / r) * Φ0 * R ^ 4 * (h * α') := by
  classical
  have hR0 : 0 ≤ R := by linarith only [hR]
  have hcr : 0 ≤ CΦ / r := div_nonneg hCΦ hr.le
  have hRHS : 0 ≤ 2 ^ 12 * (CΦ / r) * Φ0 * R ^ 4 * (h * α') := by positivity
  have hB2 : B'' ∈ ball (0 : V hG Ed) (2 * r) := by rw [mem_ball_zero_iff]; linarith only [hB'', hr]
  have hdiff : ∀ X, DifferentiableAt ℂ (Wf X) B'' := fun X => (H.anal X B'' hB2).differentiableAt
  -- the sum over the sets `X`
  have hsum : fderiv ℂ (Wsum Wf) B'' δB = ∑ X, fderiv ℂ (Wf X) B'' δB := by
    have e : Wsum Wf = fun B => ∑ X, Wf X B := rfl
    rw [e, fderiv_fun_sum fun X _ => hdiff X]
    simp only [FunLike.coe_sum, Finset.sum_apply]
  rw [hsum]
  -- `‖δB‖ ≤ hα'`
  have hδBn : ‖δB‖ ≤ h * α' := (pi_norm_le_iff_of_nonneg hha').2 fun c => by
    rw [← Submodule.norm_coe]; exact data_norm_le Γ hδB hha' c
  -- the ends of the bonds which carry `δB`
  set I := (Finset.univ : Finset (Fin 4)) ×ˢ (boxQR q R ×ˢ (Finset.univ : Finset Bool)) with hIdef
  by_cases hI : I.Nonempty
  swap
  · -- no such bond: `δB = 0`
    have h0 : δB = 0 := by
      funext c
      by_cases hc : ∃ b, Γ.bond b = c
      · obtain ⟨b, rfl⟩ := hc
        by_cases hb : lpt b.1.1 ∈ cube q R
        · exact absurd ⟨(b.1.2, b.1.1, false), by simp [hIdef, mem_boxQR.2 hb]⟩ hI
        · exact hQ2 b hb
      · push Not at hc; exact hδB.out c hc
    rw [h0]; simpa using hRHS
  have hterm : ∀ X, ‖fderiv ℂ (Wf X) B'' δB‖ ≤
      Φx X * (CΦ / r) * (h * α') * ∑ i ∈ I, Real.exp (-δ * infDist (endPt i) (Xs X) / 64) := by
    intro X
    obtain ⟨i₀, hi₀, hmin⟩ := I.exists_mem_eq_inf' hI fun i => infDist (endPt i) (Xs X)
    have hD : ∀ c, (![δB] : Fin 1 → V hG Ed) 0 c ≠ 0 →
        I.inf' hI (fun i => infDist (endPt i) (Xs X)) ≤ infDist (Γ.src c) (Xs X) ∧
          I.inf' hI (fun i => infDist (endPt i) (Xs X)) ≤ infDist (Γ.tgt c) (Xs X) := by
      intro c hc
      simp only [Matrix.cons_val_fin_one] at hc
      have hcb : ∃ b, Γ.bond b = c := by
        by_contra hn; push Not at hn; exact hc (hδB.out c hn)
      obtain ⟨b, rfl⟩ := hcb
      have hb : lpt b.1.1 ∈ cube q R := by by_contra hn; exact hc (hQ2 b hn)
      have hm : b.1.1 ∈ boxQR q R := mem_boxQR.2 hb
      constructor
      · have := I.inf'_le (fun i => infDist (endPt i) (Xs X)) (b := (b.1.2, b.1.1, false)) (by simp [hIdef, hm])
        exact this.trans_eq (by simp [endPt, Γ.src_bond])
      · have := I.inf'_le (fun i => infDist (endPt i) (Xs X)) (b := (b.1.2, b.1.1, true)) (by simp [hIdef, hm])
        exact this.trans_eq (by simp [endPt, Γ.tgt_bond])
    have hb := H.bnd X 1 le_rfl (by norm_num) B'' hB'' ![δB] 0 _ hD
    rw [iteratedFDeriv_one_apply] at hb
    simp only [Matrix.cons_val_fin_one, pow_one, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.prod_singleton] at hb
    refine hb.trans ?_
    rw [hmin]
    have hd0 := infDist_nonneg (x := endPt i₀) (s := Xs X)
    have he : Real.exp (-δ * infDist (endPt i₀) (Xs X)) ≤ Real.exp (-δ * infDist (endPt i₀) (Xs X) / 64) :=
      Real.exp_le_exp.mpr (by nlinarith only [hδ, hd0])
    have hs : Real.exp (-δ * infDist (endPt i₀) (Xs X) / 64) ≤
        ∑ i ∈ I, Real.exp (-δ * infDist (endPt i) (Xs X) / 64) :=
      Finset.single_le_sum (f := fun i => Real.exp (-δ * infDist (endPt i) (Xs X) / 64))
        (fun i _ => (Real.exp_pos _).le) hi₀
    have hΦX := H.Φx_nonneg X
    calc Φx X * (CΦ / r) * Real.exp (-δ * infDist (endPt i₀) (Xs X)) * ‖δB‖ ≤
          Φx X * (CΦ / r) * (∑ i ∈ I, Real.exp (-δ * infDist (endPt i) (Xs X) / 64)) * (h * α') := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (he.trans hs) (by positivity)) hδBn (norm_nonneg _)
            (by positivity)
      _ = _ := by ring
  -- the first part of `eq:near-cancellation-sum` at each end
  have hend : ∀ i ∈ I, ∑ X, Φx X * Real.exp (-δ * infDist (endPt i) (Xs X) / 64) ≤ Φ0 := by
    intro i hi
    have hm : i.2.1 ∈ boxQR q R := (Finset.mem_product.1 (Finset.mem_product.1 hi).2).1
    have hc := mem_boxQR.1 hm
    have hin : endPt i ∈ cube q (4 * R) := by
      intro k
      have h1 := hc k
      have hev : |((ev i.1) k : ℝ)| ≤ 1 := by rw [ev_apply]; split_ifs <;> simp
      simp only [endPt]
      split_ifs
      · simp only [lpt_apply, Pi.add_apply, Int.cast_add] at h1 ⊢
        rw [abs_le] at h1 hev ⊢; constructor <;> linarith
      · simp only [lpt_apply] at h1 ⊢
        rw [abs_le] at h1 ⊢; constructor <;> linarith
    refine le_trans (Finset.sum_le_sum fun X _ => ?_) (H.sum1 _ hin)
    have hΦX := H.Φx_nonneg X
    have h1 : 1 ≤ (2 + diam (Xs X)) ^ 16 := one_le_pow₀ (by linarith [diam_nonneg (s := Xs X)])
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hΦX (Real.exp_pos (-δ * infDist (endPt i) (Xs X) / 64)).le)
    nlinarith only [this]
  have hcard : (I.card : ℝ) ≤ 8 * (2 * R + 1) ^ 4 := by
    rw [hIdef, Finset.card_product, Finset.card_product]
    simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
    nlinarith only [card_boxQR q hR0]
  have hR4 : 8 * (2 * R + 1) ^ 4 ≤ 2 ^ 12 * R ^ 4 := by
    have : 2 * R + 1 ≤ 3 * R := by linarith only [hR]
    have := pow_le_pow_left₀ (by positivity) this 4
    nlinarith only [this, pow_nonneg hR0 4]
  calc ‖∑ X, fderiv ℂ (Wf X) B'' δB‖ ≤ ∑ X, Φx X * (CΦ / r) * (h * α') *
        ∑ i ∈ I, Real.exp (-δ * infDist (endPt i) (Xs X) / 64) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun X _ => hterm X)
    _ = ∑ X, ∑ i ∈ I, (CΦ / r) * (h * α') * (Φx X * Real.exp (-δ * infDist (endPt i) (Xs X) / 64)) :=
        Finset.sum_congr rfl fun X _ => by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
    _ = ∑ i ∈ I, ∑ X, (CΦ / r) * (h * α') * (Φx X * Real.exp (-δ * infDist (endPt i) (Xs X) / 64)) :=
        Finset.sum_comm
    _ = (CΦ / r) * (h * α') * ∑ i ∈ I, ∑ X, Φx X * Real.exp (-δ * infDist (endPt i) (Xs X) / 64) := by
        simp only [Finset.mul_sum]
    _ ≤ (CΦ / r) * (h * α') * ∑ _i ∈ I, Φ0 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hend) (by positivity)
    _ = (CΦ / r) * (h * α') * Φ0 * I.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (CΦ / r) * (h * α') * Φ0 * (2 ^ 12 * R ^ 4) :=
        mul_le_mul_of_nonneg_left (hcard.trans hR4) (by positivity)
    _ = _ := by ring

end RetainedNear
end CoreLean

end
