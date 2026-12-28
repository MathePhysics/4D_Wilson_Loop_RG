module

public import CoreLean.LAIII31
public import CoreLean.WilsonLoop.Core.OldTermsLink
public import CoreLean.WilsonLoop.Core.WeightedPotentials

@[expose] public section

/-!
# The weight of the action of a density in a step

The exponent of the inner integral contains the action with the weight `w = g_n(·)⁻² - g_n⁻²` (Core, `BALABAN_CORE.tex`, `eq:inner-exponent`). By the
closed form `eq:coupling-function`, `w(x) = Σ_{j ≤ n} (g_{j-1}⁻² - g_j⁻²)(1 - φ_j(x))`, and `1 - φ_j` vanishes on `Λ_j^{∼-1} ⊃ Ω_{j+1}`; so on the layer `i`
only the indices `j ≥ i` contribute, and `|w| ≤ (n - i + 1) β̄` there, with `β̄ = max_{j ≤ n} |g_{j-1}⁻² - g_j⁻²|` (the paragraph before
`lem:weighted-action`). This is the hypothesis on the weight in `prop:weighted-potentials`.

* `couplingWeight`: the weight on the lattice of the density.
* `Label.abs_couplingWeight_le`: the bound on the layers of the old sequence of a step.
* `Label.weight_le_of_mem_weightSites`: the hypothesis `WeightSetting.w_le`.
-/

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational WalkFamilies RetainedSmallField WalkLocal

/-- **The weight `g_n(·)⁻² - g_n⁻²`** of the exponent of the inner integral (Core, `eq:inner-exponent`). -/
def couplingWeight {m : ℕ} (g : ℕ → ℝ) (φ : ℕ → Site m → ℝ) (n : ℕ) : Site m → ℝ := invCouplingSq g φ n - fun _ ↦ (g n ^ 2)⁻¹

/-- If `φ_j(x) = 1` for the indices `1 ≤ j < i`, and the functions have their values in `[0, 1]`, then `|w(x)| ≤ (n - i + 1) β̄`. -/
theorem abs_couplingWeight_le_of {m : ℕ} {g : ℕ → ℝ} {φ : ℕ → Site m → ℝ} {n i : ℕ} (hi : i ≤ n) {x : Site m} {βw : ℝ}
    (hg : ∀ j < n, |(g j ^ 2)⁻¹ - (g (j + 1) ^ 2)⁻¹| ≤ βw) (h01 : ∀ j < n, φ (j + 1) x ∈ Set.Icc (0 : ℝ) 1)
    (hone : ∀ j < n, j + 1 < i → φ (j + 1) x = 1) (hβ : 0 ≤ βw) : |couplingWeight g φ n x| ≤ ((n - i : ℕ) + 1) * βw := by
  have h1 : couplingWeight g φ n x = ∑ j ∈ range n, ((g j ^ 2)⁻¹ - (g (j + 1) ^ 2)⁻¹) * (1 - φ (j + 1) x) := by
    show invCouplingSq g φ n x - (g n ^ 2)⁻¹ = _
    rw [invCouplingSq_eq, add_sub_cancel_left]
  have h2 : ∀ j ∈ range n, |((g j ^ 2)⁻¹ - (g (j + 1) ^ 2)⁻¹) * (1 - φ (j + 1) x)| ≤ if i ≤ j + 1 then βw else 0 := fun j hj => by
    have hjn := mem_range.1 hj
    split_ifs with h3
    · rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (h01 j hjn).2)]
      exact (mul_le_mul (hg j hjn) (sub_le_self _ (h01 j hjn).1) (sub_nonneg.2 (h01 j hjn).2) hβ).trans_eq (mul_one _)
    · rw [hone j hjn (not_le.1 h3), sub_self, mul_zero, abs_zero]
  have h3 : ((range n).filter fun j => i ≤ j + 1) ⊆ Finset.Ico (i - 1) n := fun j hj => by
    have h4 := mem_filter.1 hj
    exact Finset.mem_Ico.2 ⟨Nat.sub_le_iff_le_add.2 h4.2, mem_range.1 h4.1⟩
  have h5 : ((range n).filter fun j => i ≤ j + 1).card ≤ n - i + 1 := (card_le_card h3).trans (by rw [Nat.card_Ico]; omega)
  calc |couplingWeight g φ n x| ≤ ∑ j ∈ range n, if i ≤ j + 1 then βw else 0 := by
        rw [h1]
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum h2)
    _ = ((range n).filter fun j => i ≤ j + 1).card * βw := by rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ((n - i : ℕ) + 1) * βw := mul_le_mul_of_nonneg_right (by exact_mod_cast h5) hβ

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}

/-- **The bound of the weight on the layers** (Core, the paragraph before `lem:weighted-action`): at a site of the layer `i` of the old sequence of a
step, `|g_n(x)⁻² - g_n⁻²| ≤ (n - i + 1) β̄`. -/
theorem abs_couplingWeight_le (h : ℓ.IsNested) (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) {φ : ℕ → Site C.size → ℝ}
    (hφ : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → ℓ.IsCutoff j hj (φ j)) {g : ℕ → ℝ} {βw : ℝ}
    (hg : ∀ j < n, |(g j ^ 2)⁻¹ - (g (j + 1) ^ 2)⁻¹| ≤ βw) (hβ : 0 ≤ βw) {mw : ℕ}
    (hmw' : mw ≤ (oldSeq (ℓ.step σ hLR).toDomainSeq.toSeqDom n).mM) (hC : RetainedBaseCells (oldSeq (ℓ.step σ hLR).toDomainSeq.toSeqDom n) mw)
    (x : Site (SequenceAverages.N0 (ℓ.step σ hLR).toDomainSeq.toSeqDom)) :
    |couplingWeight g φ n (x.cast (ℓ.step σ hLR).toDomainSeq.size_eq_N0.symm)| ≤
      ((n - oldScale (ℓ.step σ hLR).toDomainSeq.toSeqDom n mw hmw' hC x : ℕ) + 1) * βw := by
  obtain ⟨h1, h2⟩ := mem_Omega_sc_walk (ℓ.step σ hLR).toDomainSeq.toSeqDom n mw hmw' hC x
  refine abs_couplingWeight_le_of h2 hg (fun j hj => ?_) (fun j hj hji => ?_) hβ
  · have h3 := hφ (j + 1) (Nat.succ_le_of_lt (hj.trans hk)) (Nat.succ_le_succ (Nat.zero_le j)) hj
    exact ⟨h3.nonneg _, h3.le_one _⟩
  · refine (hφ (j + 1) (Nat.succ_le_of_lt (hj.trans hk)) (Nat.succ_le_succ (Nat.zero_le j)) hj).eq_one _
      (step_Ω_succ_subset_innerΛ h σ hLR hj ((DomainSeq.ef_mem_toSeqDom_Ω _).1 ?_))
    exact (ℓ.step σ hLR).toDomainSeq.toSeqDom.Ω_anti hji h1

/-- **The hypothesis on the weight in `prop:weighted-potentials`**, on the sites of the scale `i` in a cube `Q`. -/
theorem weight_le_of_mem_weightSites (h : ℓ.IsNested) (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) {φ : ℕ → Site C.size → ℝ}
    (hφ : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → ℓ.IsCutoff j hj (φ j)) {g : ℕ → ℝ} {βw : ℝ}
    (hg : ∀ j < n, |(g j ^ 2)⁻¹ - (g (j + 1) ^ 2)⁻¹| ≤ βw) (hβ : 0 ≤ βw) {mw : ℕ}
    (hmw' : mw ≤ (oldSeq (ℓ.step σ hLR).toDomainSeq.toSeqDom n).mM) (hC : RetainedBaseCells (oldSeq (ℓ.step σ hLR).toDomainSeq.toSeqDom n) mw)
    {hn : n ≤ (ℓ.step σ hLR).toDomainSeq.toSeqDom.k} (i : FinerIdx hn) :
    ∀ x ∈ weightSites (ℓ.step σ hLR).toDomainSeq.toSeqDom n mw hmw' hC i,
      |couplingWeight g φ n (x.cast (ℓ.step σ hLR).toDomainSeq.size_eq_N0.symm)| ≤ ((n - i.1 : ℕ) + 1) * βw := fun x hx => by
  have h1 := abs_couplingWeight_le h σ hLR hφ hg hβ hmw' hC x
  rwa [(mem_filter.1 hx).2.1] at h1

end Label

end CoreLean.WilsonLoop

end
