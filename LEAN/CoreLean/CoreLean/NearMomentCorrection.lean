module

public import CoreLean.VanishingMoments
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-! # The correction of the moments of a kernel on `ℤ⁴`

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`, "(c): the kernel on `ℤ⁴`": "let `φ_γ`, `|γ| ⩽ 3`, be
functions on `{0, 1, 2, 3}⁴` with `Σ_nn^{γ'}φ_γ(n) = δ_{γγ'}`; they exist because a polynomial of the degree at most three
which vanishes on `{0, 1, 2, 3}⁴` vanishes, … and their norms are bounded by an absolute number. Then
`K ≔ K̃ − Σ_γμ_γφ_γ` has vanishing moments of the orders at most three".

The functions are products `φ_γ(n) = Π_iψ_{γ_i}(n_i)` of the one-dimensional functions `ψ_a(m)`, the coefficients of
`x^a` in the Lagrange polynomials of the nodes `0, 1, 2, 3` (`psiT`), so that `Σ_mm^bψ_a(m) = δ_{ab}` (`psiT_dual`) and
`|ψ_a(m)| ⩽ 3`. The construction is made for all `γ ∈ {0, …, 3}⁴` and gives the duality for all `γ'` in this set, which
contains the `γ'` with `|γ'| ⩽ 3`.
* `psiT`, `psiT_dual`, `psiT_abs_le`, `emb4`, `phiZ`, `mom_phiZ`, `moment_correction`. -/

open Finset

noncomputable section

namespace CoreLean
namespace VanishingMoments

/-- `ψ_a(m)`, the coefficient of `x^a` in the Lagrange polynomial of the node `m` of `0, 1, 2, 3`. -/
def psiT : Fin 4 → Fin 4 → ℝ :=
  ![![1, 0, 0, 0], ![-11 / 6, 3, -3 / 2, 1 / 3], ![1, -5 / 2, 2, -1 / 2], ![-1 / 6, 1 / 2, -1 / 2, 1 / 6]]

/-- **`Σ_mm^bψ_a(m) = δ_{ab}`.** -/
lemma psiT_dual (a b : Fin 4) : ∑ m : Fin 4, ((m : ℕ) : ℝ) ^ (b : ℕ) * psiT a m = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [psiT, Fin.sum_univ_four] <;> norm_num

lemma psiT_abs_le (a m : Fin 4) : |psiT a m| ≤ 3 := by
  fin_cases a <;> fin_cases m <;> simp [psiT] <;> norm_num [abs_of_nonneg, abs_of_nonpos]

/-- The point `n ∈ {0, …, 3}⁴` of `ℤ⁴`. -/
def emb4 (n : Fin 4 → Fin 4) : Z4 := fun i => ((n i : ℕ) : ℤ)

lemma n1_emb4_le (n : Fin 4 → Fin 4) : n1 (emb4 n) ≤ 12 := by
  unfold n1 emb4
  have h : ∀ i, |(((n i : ℕ) : ℤ) : ℝ)| ≤ 3 := fun i => by
    rw [abs_of_nonneg (by positivity)]
    have := (n i).isLt
    have : ((n i : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ this
    exact_mod_cast this
  calc ∑ i, |(((n i : ℕ) : ℤ) : ℝ)| ≤ ∑ _i : Fin 4, (3 : ℝ) := Finset.sum_le_sum fun i _ => h i
    _ = 12 := by norm_num

/-- `φ_γ` as a function on `ℤ⁴`, supported in `{0, …, 3}⁴`. -/
def phiZ (γ : Fin 4 → Fin 4) (z : Z4) : ℂ :=
  ∑ n : Fin 4 → Fin 4, if emb4 n = z then ((∏ i, psiT (γ i) (n i) : ℝ) : ℂ) else 0

lemma phiZ_summable (γ : Fin 4 → Fin 4) (α : Fin 4 → ℕ) : Summable fun z => mono α z • phiZ γ z := by
  classical
  refine summable_of_ne_finset_zero (s := Finset.univ.image emb4) fun z hz => ?_
  have h : ∀ n, emb4 n ≠ z := fun n he => hz (Finset.mem_image.2 ⟨n, Finset.mem_univ _, he⟩)
  simp [phiZ, h]

/-- **The moments of `φ_γ`**: `Σ_zz^αφ_γ(z) = Π_iΣ_mm^{α_i}ψ_{γ_i}(m)`. -/
lemma mom_phiZ (γ : Fin 4 → Fin 4) (α : Fin 4 → ℕ) :
    Mom (phiZ γ) α = ((∏ i, ∑ m : Fin 4, ((m : ℕ) : ℝ) ^ α i * psiT (γ i) m : ℝ) : ℂ) := by
  classical
  unfold Mom phiZ
  have hs : ∀ n : Fin 4 → Fin 4, Summable fun z : Z4 =>
      mono α z • (if emb4 n = z then ((∏ i, psiT (γ i) (n i) : ℝ) : ℂ) else 0) := fun n => by
    refine summable_of_ne_finset_zero (s := {emb4 n}) fun z hz => ?_
    rw [Finset.mem_singleton] at hz
    simp [Ne.symm hz]
  simp_rw [Finset.smul_sum]
  rw [Summable.tsum_finsetSum fun n _ => hs n]
  have e : ∀ n : Fin 4 → Fin 4, (∑' z : Z4, mono α z • (if emb4 n = z then ((∏ i, psiT (γ i) (n i) : ℝ) : ℂ) else 0)) =
      ((∏ i, ((n i : ℕ) : ℝ) ^ α i * psiT (γ i) (n i) : ℝ) : ℂ) := fun n => by
    rw [tsum_eq_single (emb4 n) fun z hz => by simp [Ne.symm hz]]
    simp only [↓reduceIte]
    rw [Complex.real_smul, ← Complex.ofReal_mul, mono, ← Finset.prod_mul_distrib]
    simp [emb4]
  simp_rw [e]
  rw [← Complex.ofReal_sum, Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- The multi-index of `{0, …, 3}⁴` of a multi-index of the order at most three. -/
def toFin4 (α : Fin 4 → ℕ) (hα : ∑ i, α i < 4) : Fin 4 → Fin 4 := fun i =>
  ⟨α i, lt_of_le_of_lt (Finset.single_le_sum (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i)) hα⟩

/-- **The moment correction.** If the moments of the orders at most three of a decaying function `f` on `ℤ⁴` are at
most `η`, then `K = f − Σ_{|γ| ⩽ 3}μ_γφ_γ`, `μ_γ = Mom f γ`, has vanishing moments of these orders, and
`|K(z) − f(z)| ⩽ 2^{16}·81·ηe^{12δ}e^{−δ|z|₁}`. -/
theorem moment_correction {f : Z4 → ℂ} {δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hsum : ∀ α, Summable fun z => mono α z • f z) (hmom : ∀ α : Fin 4 → ℕ, ∑ i, α i < 4 → ‖Mom f α‖ ≤ η) :
    ∃ K : Z4 → ℂ, VanMom K 4 ∧
      ∀ z, ‖K z - f z‖ ≤ 2 ^ 16 * 81 * η * Real.exp (12 * δ) * Real.exp (-δ * n1 z) := by
  classical
  set Γ := Finset.univ.filter fun γ : Fin 4 → Fin 4 => ∑ i, (γ i : ℕ) < 4 with hΓ
  set μ : (Fin 4 → Fin 4) → ℂ := fun γ => Mom f (fun i => (γ i : ℕ)) with hμ
  refine ⟨fun z => f z - ∑ γ ∈ Γ, μ γ * phiZ γ z, ?_, ?_⟩
  · -- the moments
    intro α hα
    unfold Mom
    have hs2 : Summable fun z => mono α z • ∑ γ ∈ Γ, μ γ * phiZ γ z := by
      simp_rw [Finset.smul_sum]
      refine summable_sum fun γ _ => ?_
      have := (phiZ_summable γ α).mul_left (μ γ)
      refine this.congr fun z => ?_
      simp only [Complex.real_smul]; ring
    simp_rw [smul_sub]
    rw [(hsum α).tsum_sub hs2]
    have e2 : ∑' z, mono α z • ∑ γ ∈ Γ, μ γ * phiZ γ z = ∑ γ ∈ Γ, μ γ * Mom (phiZ γ) α := by
      simp_rw [Finset.smul_sum]
      rw [Summable.tsum_finsetSum fun γ _ => ?_]
      · refine Finset.sum_congr rfl fun γ _ => ?_
        unfold Mom
        rw [← tsum_mul_left]
        refine tsum_congr fun z => ?_
        simp only [Complex.real_smul]; ring
      · have := (phiZ_summable γ α).mul_left (μ γ)
        refine this.congr fun z => ?_
        simp only [Complex.real_smul]; ring
    rw [e2]
    have hdual : ∀ γ : Fin 4 → Fin 4, Mom (phiZ γ) α = if γ = toFin4 α hα then 1 else 0 := fun γ => by
      rw [mom_phiZ]
      have h : ∀ i, ∑ m : Fin 4, ((m : ℕ) : ℝ) ^ α i * psiT (γ i) m = if γ i = toFin4 α hα i then 1 else 0 :=
        fun i => by
          have := psiT_dual (γ i) (toFin4 α hα i)
          simpa [toFin4] using this
      simp_rw [h]
      by_cases hg : γ = toFin4 α hα
      · simp [hg]
      · obtain ⟨i, hi⟩ := Function.ne_iff.1 hg
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]
        simp [hg]
    simp_rw [hdual, mul_ite, mul_one, mul_zero]
    have hmem : toFin4 α hα ∈ Γ := by
      rw [hΓ, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by simpa [toFin4] using hα⟩
    rw [Finset.sum_ite_eq' Γ (toFin4 α hα) μ]
    simp only [hmem, ↓reduceIte]
    have : (fun i => ((toFin4 α hα i : Fin 4) : ℕ)) = α := by funext i; rfl
    simp only [hμ, Mom] at *
    rw [this, sub_self]
  · -- the bound
    intro z
    rw [sub_sub_cancel_left, norm_neg]
    by_cases hz : ∃ n, emb4 n = z
    · obtain ⟨n₀, rfl⟩ := hz
      have hn1 := n1_emb4_le n₀
      have hexp : 1 ≤ Real.exp (12 * δ) * Real.exp (-δ * n1 (emb4 n₀)) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
      have hphi : ∀ γ, ‖phiZ γ (emb4 n₀)‖ ≤ 2 ^ 8 * 81 := fun γ => by
        unfold phiZ
        refine (norm_sum_le _ _).trans ?_
        calc ∑ n : Fin 4 → Fin 4, ‖(if emb4 n = emb4 n₀ then ((∏ i, psiT (γ i) (n i) : ℝ) : ℂ) else 0)‖
            ≤ ∑ _n : Fin 4 → Fin 4, (81 : ℝ) := Finset.sum_le_sum fun n _ => by
              split_ifs
              · rw [Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
                calc ∏ i, |psiT (γ i) (n i)| ≤ ∏ _i : Fin 4, (3 : ℝ) :=
                      Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => psiT_abs_le _ _
                  _ = 81 := by norm_num
              · simp
          _ = 2 ^ 8 * 81 := by simp; norm_num
      calc ‖∑ γ ∈ Γ, μ γ * phiZ γ (emb4 n₀)‖ ≤ ∑ γ ∈ Γ, ‖μ γ * phiZ γ (emb4 n₀)‖ := norm_sum_le _ _
        _ ≤ ∑ _γ ∈ Γ, η * (2 ^ 8 * 81) := Finset.sum_le_sum fun γ hγ => by
            rw [norm_mul]
            refine mul_le_mul (hmom _ (by rw [hΓ, Finset.mem_filter] at hγ; exact hγ.2)) (hphi γ)
              (norm_nonneg _) hη
        _ ≤ ∑ _γ : Fin 4 → Fin 4, η * (2 ^ 8 * 81) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
        _ = 2 ^ 16 * 81 * η := by simp; ring
        _ ≤ 2 ^ 16 * 81 * η * (Real.exp (12 * δ) * Real.exp (-δ * n1 (emb4 n₀))) :=
            le_mul_of_one_le_right (by positivity) hexp
        _ = _ := by ring
    · simp only [not_exists] at hz
      have h0 : ∀ γ, phiZ γ z = 0 := fun γ => by simp [phiZ, hz]
      simp only [h0, mul_zero, Finset.sum_const_zero, norm_zero]
      positivity

end VanishingMoments
end CoreLean

end
