module

public import CoreLean.RetainedUnitLatticeFinal
public import CoreLean.RetainedUnitCovariance
public import CoreLean.MatrixInverseDecay

@[expose] public section

/-! # `thm:unit-lattice`(ii): the coercivity of the matrix of the form and the decay of the covariance

The matrix `Γ_R` of the form `B̃ ↦ re⟨CB̃, Δ^{(n)}CB̃⟩` on the functions on `𝖻^*(Λ)` (in the coordinates of an orthonormal
basis of `𝔤`, `RetainedUnitCovariance`) satisfies `x·Γ_Rx ≥ γ₀|x|²` by (i), the coordinates being orthonormal:
`Σ_b|B̃(x)(b)|² = Σ_ix_i²`. -/

open scoped Matrix.Norms.L2Operator Matrix

namespace CoreLean
namespace RetainedUnit

variable {N : ℕ}

open Lattices SequenceAverages MultiscaleAverages RetainedGauge

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

lemma hs2_eq_hsInner (X : Mat) : hs2 X = hsInner X X := by
  unfold hs2 ntr hsInner
  rw [div_eq_inv_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul]

lemma hsInner_sum_sum {ι : Type*} (s : Finset ι) (r : ι → ℝ) (M : ι → Mat) :
    hsInner (∑ a ∈ s, ((r a : ℝ) : ℂ) • M a) (∑ b ∈ s, ((r b : ℝ) : ℂ) • M b) =
      ∑ a ∈ s, ∑ b ∈ s, r a * r b * hsInner (M a) (M b) := by
  unfold hsInner
  rw [Matrix.conjTranspose_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  ring

/-- `|Σ_a x_ae_a|² = Σ_ax_a²` for an orthonormal family. -/
lemma hs2_sum_orthonormal {ι : Type*} [DecidableEq ι] (s : Finset ι) (r : ι → ℝ) (M : ι → Mat)
    (hM : ∀ a b, hsInner (M a) (M b) = if a = b then 1 else 0) :
    hs2 (∑ a ∈ s, ((r a : ℝ) : ℂ) • M a) = ∑ a ∈ s, r a ^ 2 := by
  rw [hs2_eq_hsInner, hsInner_sum_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_eq_single a (fun b _ hb => by rw [hM, if_neg (Ne.symm hb), mul_zero])
    (fun h => absurd ha h), hM, if_pos rfl]
  ring

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

open Classical in
/-- **The coordinates are orthonormal**: `Σ_{b ∈ 𝖻^*(𝒪)}|B̃(x)(b)|² = Σ_ix_i²` for the function `B̃(x)` on `𝖻^*(Λ)`. -/
lemma sum_hs2_Bfld (S : SeqDom) (n : ℕ) {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (Λ : Set (Tor (ellT S.L S.mT))) (x : Idx hG S n σ Λ → ℝ) :
    ∑ b ∈ Finset.univ.filter (· ∈ σ.bStar), hs2 (Bfld hG S n σ Λ x b.1 b.2) = ∑ i, x i ^ 2 := by
  -- the value at a bond
  have hval : ∀ b : Fin 4 × Site (nn (hS S) S.mT S.k n), Bfld hG S n σ Λ x b.1 b.2 =
      if hb : b ∈ bStarL S n σ Λ then
        ∑ a, ((x (⟨b, hb⟩, a) : ℝ) : ℂ) • ((hsBasis hG a : ↥(lieSub hG)) : Mat) else 0 := by
    intro b
    simp only [Bfld, fld, Finset.sum_apply, Pi.smul_apply, deltaB_apply]
    rw [Fintype.sum_prod_type]
    split_ifs with hb
    · rw [Finset.sum_eq_single ⟨b, hb⟩]
      · refine Finset.sum_congr rfl fun a _ => ?_
        simp
      · intro c _ hc
        refine Finset.sum_eq_zero fun a _ => ?_
        have : ¬ (b.1 = c.1.1 ∧ b.2 = c.1.2) := fun h => hc (Subtype.ext (Prod.ext h.1.symm h.2.symm))
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun a _ => ?_
      have : ¬ (b.1 = c.1.1 ∧ b.2 = c.1.2) := fun h => hb (by
        have e : b = c.1 := Prod.ext h.1 h.2
        rw [e]; exact c.2)
      simp [this]
  have hsub : bStarL S n σ Λ ⊆ Finset.univ.filter (· ∈ σ.bStar) := fun b hb => by
    simp only [bStarL, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact hb.1
  rw [← Finset.sum_subset hsub (fun b _ hb => by rw [hval, dif_neg hb]; simp [hs2, ntr])]
  rw [← Finset.sum_coe_sort (bStarL S n σ Λ)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hval, dif_pos b.2]
  exact hs2_sum_orthonormal Finset.univ _ _ (hsBasis_orthonormal hG)

/-- The function `B̃(x)` of real coordinates has values in `𝔤`. -/
lemma Bfld_mem_lie (S : SeqDom) (n : ℕ) {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (Λ : Set (Tor (ellT S.L S.mT))) (x : Idx hG S n σ Λ → ℝ) :
    ∀ μ z, Bfld hG S n σ Λ x μ z ∈ G.lie := by
  intro μ z
  simp only [Bfld, fld, Finset.sum_apply, Pi.smul_apply]
  refine (lieSub hG).sum_mem fun i _ => ?_
  show ((x i : ℝ) : ℂ) • (deltaB i.1.1 ((hsBasis hG i.2 : ↥(lieSub hG)) : Mat)) μ z ∈ G.lie
  rw [deltaB_apply]
  split_ifs
  · exact G.smul_mem_lie (hsBasis hG i.2).2 _
  · rw [smul_zero]; exact G.zero_mem_lie

/-- **The coercivity of the matrix of the form at the background** (from `thm:unit-lattice`(i)): with the constants
of `unit_lattice_i_final`, `x·Γ_Rx ≥ γ₀|x|²` on the functions on `𝖻^*(Λ)`. -/
theorem GamR_coercive_final (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    {rM : ℝ} (hrM : 0 < rM) :
    ∃ (M₁ R₁ : ℕ) (ϱ γ₀ a₉ : ℝ), 0 < γ₀ ∧ 0 < a₉ ∧
    ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → M₁ ≤ S.L ^ S.mM →
      6 * S.L * R₁ * M₁ ≤ S.R * S.L ^ S.mM → ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → S.Ω (n + 2) = ∅ →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)), (oldSeq S n).IsWide ΩD →
      (ΩD = Set.univ ∨ ∃ C : Set (Tor (ellT S.L S.mT)),
        C ⊆ Lattices.Lat (ellT S.L S.mT) (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k 0) ∧
        ΩD = ⋃ c ∈ C, Lattices.cell (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k 0) c) →
      (∀ z, (∃ Y₀ ∈ S.Ω (n + 1), dist z Y₀ ≤ 3 * sp S.L S.k (n + 1)) → z ∈ ΩD) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 < α₀ → RetainedGauge.RegularField S hG U α₀ →
      ((S.L ^ S.mM : ℕ) : ℝ) * α₀ ≤ a₉ →
    ∀ {r : ℝ}, 0 < r →
      (∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r →
        (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie) →
      rM ≤ r / (16 * Lr (hS S)) →
    ∀ (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n), σ.Vref = RetainedGauge.averaged S U n →
      (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) → (∀ b, b ∈ σ.bset ↔ b ∈ bO S n) → σ.IsReal →
    ∀ (Λ : Set (Tor (ellT S.L S.mT))) (x : Idx hG S n σ Λ → ℝ),
      γ₀ * ∑ i, x i ^ 2 ≤
        x ⬝ᵥ ((GamR hG S n ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U) σ Λ).mulVec x) := by
  obtain ⟨M₁, R₁, ϱ, γ₀, a₉, hγ₀, ha₉, hfin⟩ := unit_lattice_i_final hG hGc hconn hN R₀ hrM
  refine ⟨M₁, R₁, ϱ, γ₀, a₉, hγ₀, ha₉, ?_⟩
  intro S n hSL hn hMM hRM6 hϱ hΩ2 ΩD hW hcells hΩD U α₀ hα₀ hU hMα r hr hLog hrMG σ hσ hcs hbs hreal Λ x
  have h := hfin S n hSL hn hMM hRM6 hϱ hΩ2 ΩD hW hcells hΩD U α₀ hα₀ hU hMα hr hLog hrMG σ hσ hcs hbs hreal
    (Bfld hG S n σ Λ x) (Bfld_mem_lie hG S n σ Λ x)
  rw [sum_hs2_Bfld] at h
  exact le_of_le_of_eq h (GamR_quad hG S n ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U) σ Λ x).symm

end RetainedUnit
end CoreLean
