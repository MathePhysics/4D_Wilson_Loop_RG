module

public import CoreLean.WilsonLoop.Core.ROperationParams
public import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.BigOperators.Ring.PosPart
public import CoreLean.WilsonLoop.Proof.SoftTestFunction

/-!
# Shells of the soft test functions of two runs

## Main results

* `abs_softChi_div_sub_le` bounds the change of a soft test by `δ / κ` using the
  comparison only where at least one cutoff is positive ([WL] `lem:soft-shells`).
* `softChi_shell_bounds` bounds the change of a passed or failed test ([WL] `lem:soft-shells`).
* `abs_softProduct_sub_le_sum` and `abs_softProduct_sub_le` give the cost of a product of
  passed tests with individual and uniform errors, respectively ([WL] `lem:soft-shells`).
* `abs_one_sub_softProduct_sub_le` and `one_sub_softProduct_pos_iff` give the cost and
  support of a failed product in Core `eq:cascade`.
* `posPart_sub_le_soft_shell` and `soft_shell_bound` give [WL] `eq:soft-shell-bound` before
  and after multiplication by the remaining density.
* `cascade_softChi_shell_bounds` and `cascade_soft_shell_bound` give the cost at the width
  of Core `def:cascade` for individual cube tests. `cascade_failure_shell` handles the
  failure of a whole stage.

## Implementation notes

The indices in `s` are the soft tests, with failures in `P`. We use `Finset.powersetWeight`
as in `softTerm_eq_powersetWeight`, allowing the thresholds and widths to vary with the index.
For a failed cascade stage, the factor is the complement of the whole product. We
flatten the product over scales and cubes using `Finset.prod_sigma`. Its cost and support
can be used alongside ordinary factors in `Finset.posPart_mul_prod_sub_mul_prod_le`.
The family and cascade estimates need comparison only below `(1 + κ) t` at each width `κ`,
since both cutoffs vanish beyond that threshold. The product `c` of the
common factors can be any nonnegative number. We factor it out before estimating the shell,
since it can be strictly between zero and one even on the support of the first product.

Upstream's `CoreLean.Threshold.cutoff_difference` estimates an absolute difference with
exponential weights. Here the two arguments may be infinite and the positive part retains
the strict sharp tests of just one run.

## References

* [WL] `sec:shells`, `eq:three-piece`, `lem:soft-shells`, `eq:soft-shell-bound`.
* Core `def:cascade`, `eq:cascade`.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace CoreLean.WilsonLoop

section Test

variable {κ : ℝ} {t f g : ℝ≥0∞} {δ : ℝ≥0}

/-- [WL] `lem:soft-shells` with the smaller comparison region where at least one cutoff
is positive. The difference `absDiff` uses the convention of `lem:soft-decomposition`(iii). -/
theorem abs_softChi_div_sub_le (hκ : 0 < κ) (ht0 : t ≠ 0) (htop : t ≠ ∞)
    (h : min f g < (1 + ENNReal.ofReal κ) * t → absDiff f g ≤ δ * t) :
    |softChi κ (f / t) - softChi κ (g / t)| ≤ δ / κ := by
  by_cases hlt : min f g < (1 + ENNReal.ofReal κ) * t
  · apply (ENNReal.ofReal_le_ofReal_iff (div_nonneg δ.coe_nonneg hκ.le)).mp
    rw [ENNReal.ofReal_div_of_pos hκ, ENNReal.ofReal_coe_nnreal]
    refine (ofReal_abs_softChi_sub_le hκ _ _).trans (ENNReal.div_le_div_right ?_ _)
    rw [ENNReal.absDiff_div ht0]
    exact ENNReal.div_le_of_le_mul (h hlt)
  · have vanish : ∀ {x : ℝ≥0∞}, (1 + ENNReal.ofReal κ) * t ≤ x → softChi κ (x / t) = 0 :=
      fun hx ↦ softChi_eq_zero hκ ((ENNReal.le_div_iff_mul_le (Or.inl ht0) (Or.inl htop)).2 hx)
    obtain ⟨hf, hg⟩ := le_min_iff.mp (not_lt.mp hlt)
    rw [vanish hf, vanish hg, sub_self, abs_zero]
    exact div_nonneg δ.coe_nonneg hκ.le

/-- [WL] `lem:soft-shells` for a passed and a failed test with the comparison region of
the source, including infinite arguments. -/
theorem softChi_shell_bounds (hκ : 0 < κ) (ht0 : t ≠ 0) (htop : t ≠ ∞)
    (h : min f g < (1 + 2 * ENNReal.ofReal κ) * t → absDiff f g ≤ δ * t) :
    |softChi κ (f / t) - softChi κ (g / t)| ≤ δ / κ ∧
      |(1 - softChi κ (f / t)) - (1 - softChi κ (g / t))| ≤ δ / κ := by
  rw [sub_sub_sub_cancel_left, abs_sub_comm (softChi κ (g / t)), and_self]
  refine abs_softChi_div_sub_le hκ ht0 htop fun hlt ↦ h (hlt.trans_le ?_)
  rw [two_mul]
  exact mul_le_mul_left (add_le_add_right le_self_add _) _

end Test

section Product

variable {ι : Type*} {s : Finset ι} {f g : ι → ℝ≥0∞} {δ : ι → ℝ≥0} {κ : ℝ} {t : ℝ≥0∞}

/-- [WL] `lem:soft-shells` for a product of passed tests with a separate error per cube. -/
theorem abs_softProduct_sub_le_sum (hκ : 0 < κ) (ht₀ : t ≠ 0) (ht : t ≠ ∞)
    (h : ∀ i ∈ s, min (f i) (g i) < (1 + ENNReal.ofReal κ) * t →
      absDiff (f i) (g i) ≤ δ i * t) :
    |softProduct κ t f s - softProduct κ t g s| ≤ ∑ i ∈ s, δ i / κ := by
  have hχ (x : ℝ≥0∞) : |softChi κ x| ≤ 1 := (abs_softChi κ x).trans_le (softChi_le_one κ x)
  refine (Finset.abs_prod_sub_prod_le s (fun i _ ↦ hχ (f i / t))
    (fun i _ ↦ hχ (g i / t))).trans ?_
  exact Finset.sum_le_sum fun i hi ↦ abs_softChi_div_sub_le hκ ht₀ ht (h i hi)

/-- [WL] `lem:soft-shells` for the all-passed product of `eq:test-function`. -/
theorem abs_softProduct_sub_le {s : Finset ι} {f g : ι → ℝ≥0∞} {t : ℝ≥0∞} {δ : ℝ≥0}
    (hκ : 0 < κ) (ht₀ : t ≠ 0) (ht : t ≠ ∞)
    (h : ∀ i ∈ s, min (f i) (g i) < (1 + ENNReal.ofReal κ) * t →
      absDiff (f i) (g i) ≤ δ * t) :
    |softProduct κ t f s - softProduct κ t g s| ≤ s.card * (δ / κ) := by
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    abs_softProduct_sub_le_sum (δ := fun _ ↦ δ) hκ ht₀ ht h

/-- A failure of the product in Core `eq:cascade` costs the same sum as a pass
([WL] `lem:soft-shells`). The complement is taken after multiplying the cube tests. -/
theorem abs_one_sub_softProduct_sub_le (hκ : 0 < κ) (ht₀ : t ≠ 0) (ht : t ≠ ∞)
    (h : ∀ i ∈ s, min (f i) (g i) < (1 + ENNReal.ofReal κ) * t →
      absDiff (f i) (g i) ≤ δ i * t) :
    |(1 - softProduct κ t f s) - (1 - softProduct κ t g s)| ≤ ∑ i ∈ s, δ i / κ := by
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  exact abs_softProduct_sub_le_sum hκ ht₀ ht h

/-- Sharp support of a failed product in [WL] `eq:soft-shell-bound` and Core `eq:cascade`.
At least one cube strictly exceeds its threshold, possibly with infinite test value. -/
theorem one_sub_softProduct_pos_iff (hκ : 0 < κ) (ht₀ : t ≠ 0) (ht : t ≠ ∞) :
    0 < 1 - softProduct κ t f s ↔ ∃ i ∈ s, t < f i := by
  let w (i : ι) : ℝ≥0 := ⟨softChi κ (f i / t), softChi_nonneg _ _⟩
  have hw (i : ι) (_ : i ∈ s) : w i ≤ 1 := NNReal.coe_le_coe.mp (softChi_le_one _ _)
  have hp : 0 < 1 - softProduct κ t f s ↔ (∏ i ∈ s, w i) < 1 := by
    rw [sub_pos, ← NNReal.coe_lt_coe, NNReal.coe_prod, NNReal.coe_one]
    rfl
  rw [hp, Finset.prod_lt_one_iff_of_le_one hw]
  refine exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
  rw [← NNReal.coe_lt_coe, NNReal.coe_one, ← sub_pos]
  exact one_sub_softChi_div_pos_iff hκ ht₀ ht

end Product

section Family

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} (P : Finset ι)
    {κ : ι → ℝ} {t f g : ι → ℝ≥0∞} {δ : ι → ℝ≥0} {c : ℝ}
    (hc : 0 ≤ c) (hκ : ∀ i ∈ s, 0 < κ i) (ht0 : ∀ i ∈ s, t i ≠ 0)
    (htop : ∀ i ∈ s, t i ≠ ∞)
    (h : ∀ i ∈ s, min (f i) (g i) < (1 + ENNReal.ofReal (κ i)) * t i →
      absDiff (f i) (g i) ≤ δ i * t i)

include hc hκ ht0 htop h in
/-- [WL] `eq:soft-shell-bound` for the products alone, with a common factor `c` and
index-dependent widths and thresholds. The sharp indicators on the right are strict for
both the failed tests in `P` and the passed tests outside `P`. -/
theorem posPart_sub_le_soft_shell :
    (c * s.powersetWeight (fun i ↦ softChi (κ i) (f i / t i)) P -
      c * s.powersetWeight (fun i ↦ softChi (κ i) (g i / t i)) P)⁺ ≤
    (∑ i ∈ s, δ i / κ i) * (c * ∏ i ∈ s,
      if i ∈ P then (if t i < f i then 1 else 0)
      else if f i < (1 + ENNReal.ofReal (κ i)) * t i then 1 else 0) := by
  let w (u : ι → ℝ≥0∞) (i : ι) :=
    if i ∈ P then 1 - softChi (κ i) (u i / t i) else softChi (κ i) (u i / t i)
  have hw (u : ι → ℝ≥0∞) (i : ι) : w u i ∈ Set.Icc (0 : ℝ) 1 := by
    unfold w
    split_ifs
    exacts [⟨one_sub_softChi_nonneg _ _, one_sub_softChi_le_one _ _⟩, softChi_mem_Icc _ _]
  have hdiff (i : ι) (hi : i ∈ s) : |w f i - w g i| ≤ δ i / κ i := by
    have hp := abs_softChi_div_sub_le (hκ i hi) (ht0 i hi) (htop i hi) (h i hi)
    unfold w
    split_ifs
    · rw [sub_sub_sub_cancel_left, abs_sub_comm]
      exact hp
    · exact hp
  refine (s.posPart_mul_prod_sub_mul_prod_le hc (fun i _ ↦ hw f i) (fun i _ ↦ hw g i)
    hdiff).trans_eq ?_
  congr 2
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  by_cases hiP : i ∈ P
  · simp [w, hiP, one_sub_softChi_div_pos_iff (hκ i hi) (ht0 i hi) (htop i hi)]
  · simp [w, hiP, softChi_div_pos_iff (hκ i hi) (ht0 i hi) (htop i hi)]

include hc hκ ht0 htop h in
/-- [WL] `eq:soft-shell-bound` with the remaining nonnegative density of run A. -/
theorem soft_shell_bound {ϱ : ℝ} (hϱ : 0 ≤ ϱ) :
    (c * s.powersetWeight (fun i ↦ softChi (κ i) (f i / t i)) P -
      c * s.powersetWeight (fun i ↦ softChi (κ i) (g i / t i)) P)⁺ * ϱ ≤
    (∑ i ∈ s, δ i / κ i) * (c * ∏ i ∈ s,
      if i ∈ P then (if t i < f i then 1 else 0)
      else if f i < (1 + ENNReal.ofReal (κ i)) * t i then 1 else 0) * ϱ :=
  mul_le_mul_of_nonneg_right (posPart_sub_le_soft_shell P hc hκ ht0 htop h) hϱ

end Family

section Cascade

variable (R : ROperationParams) {κ : ℝ}

/-- The shell cost at the width of Core `def:cascade` in units of the ordinary width
([WL] `lem:soft-shells`). -/
theorem ROperationParams.div_cascadeSoftness (δ κ : ℝ) :
    δ / R.cascadeSoftness κ = (R.depth + 1) * δ / κ := by
  rw [cascadeSoftness, div_div_eq_mul_div, mul_comm]

/-- [WL] `lem:soft-shells` for one passed or failed test of the cascade (Core `def:cascade`). -/
theorem cascade_softChi_shell_bounds {t f g : ℝ≥0∞} {δ : ℝ≥0} (hκ : 0 < κ)
    (ht0 : t ≠ 0) (htop : t ≠ ∞)
    (h : min f g < (1 + ENNReal.ofReal (R.cascadeSoftness κ)) * t →
      absDiff f g ≤ δ * t) :
    |softChi (R.cascadeSoftness κ) (f / t) - softChi (R.cascadeSoftness κ) (g / t)| ≤
        (R.depth + 1) * (δ : ℝ) / κ ∧
      |(1 - softChi (R.cascadeSoftness κ) (f / t)) -
        (1 - softChi (R.cascadeSoftness κ) (g / t))| ≤ (R.depth + 1) * (δ : ℝ) / κ := by
  rw [sub_sub_sub_cancel_left, abs_sub_comm (softChi _ (g / t)), and_self]
  simpa only [R.div_cascadeSoftness] using
    abs_softChi_div_sub_le (R.cascadeSoftness_pos hκ) ht0 htop h

/-- [WL] `eq:soft-shell-bound` for the products at the width of Core `def:cascade`. Each
test costs `(N + 1) δ / κ`, where `N` is the depth of the operation. -/
theorem cascade_soft_shell_bound {ι : Type*} [DecidableEq ι] {s : Finset ι} (P : Finset ι)
    {t f g : ι → ℝ≥0∞} {δ : ι → ℝ≥0} {c : ℝ} (hc : 0 ≤ c) (hκ : 0 < κ)
    (ht0 : ∀ i ∈ s, t i ≠ 0) (htop : ∀ i ∈ s, t i ≠ ∞)
    (h : ∀ i ∈ s, min (f i) (g i) < (1 + ENNReal.ofReal (R.cascadeSoftness κ)) * t i →
      absDiff (f i) (g i) ≤ δ i * t i) :
    (c * s.powersetWeight (fun i ↦ softChi (R.cascadeSoftness κ) (f i / t i)) P -
      c * s.powersetWeight (fun i ↦ softChi (R.cascadeSoftness κ) (g i / t i)) P)⁺ ≤
    (∑ i ∈ s, (R.depth + 1) * (δ i : ℝ) / κ) * (c * ∏ i ∈ s,
      if i ∈ P then (if t i < f i then 1 else 0)
      else if f i < (1 + ENNReal.ofReal (R.cascadeSoftness κ)) * t i then 1 else 0) := by
  simpa only [R.div_cascadeSoftness] using
    posPart_sub_le_soft_shell P hc (fun _ _ ↦ R.cascadeSoftness_pos hκ) ht0 htop h

/-- The failure of an entire stage in Core `eq:cascade`, in the nested product form of
`Label.IsSmallOld.cascadeFunction`. The factor for [WL] `eq:soft-shell-bound` costs
`(N + 1) δ / κ` per cube, and its sharp indicator asks for a witness at some scale. -/
theorem cascade_failure_shell {ι : Type*} {J : ι → Type*} {s : Finset ι}
    {u : ∀ i, Finset (J i)} {f g : ∀ i, J i → ℝ≥0∞} {δ : ∀ i, J i → ℝ≥0}
    {t : ℝ≥0∞} (hκ : 0 < κ) (ht₀ : t ≠ 0) (ht : t ≠ ∞)
    (h : ∀ i ∈ s, ∀ j ∈ u i,
      min (f i j) (g i j) < (1 + ENNReal.ofReal (R.cascadeSoftness κ)) * t →
        absDiff (f i j) (g i j) ≤ δ i j * t) :
    |(1 - ∏ i ∈ s, softProduct (R.cascadeSoftness κ) t (f i) (u i)) -
      (1 - ∏ i ∈ s, softProduct (R.cascadeSoftness κ) t (g i) (u i))| ≤
        ∑ i ∈ s, ∑ j ∈ u i, (R.depth + 1) * (δ i j : ℝ) / κ ∧
    (0 < 1 - ∏ i ∈ s, softProduct (R.cascadeSoftness κ) t (f i) (u i) ↔
      ∃ i ∈ s, ∃ j ∈ u i, t < f i j) := by
  have hc := R.cascadeSoftness_pos hκ
  constructor
  · have hfg := abs_one_sub_softProduct_sub_le (s := s.sigma u)
      (f := fun p ↦ f p.1 p.2) (g := fun p ↦ g p.1 p.2) (δ := fun p ↦ δ p.1 p.2)
      hc ht₀ ht fun p hp ↦ h _ (Finset.mem_sigma.mp hp).1 _ (Finset.mem_sigma.mp hp).2
    simpa only [softProduct, Finset.prod_sigma, Finset.sum_sigma, R.div_cascadeSoftness] using hfg
  · have hf := one_sub_softProduct_pos_iff (s := s.sigma u) (f := fun p ↦ f p.1 p.2) hc ht₀ ht
    simpa only [softProduct, Finset.prod_sigma, Sigma.exists, Finset.mem_sigma, and_assoc,
      exists_and_left] using hf

end Cascade

end CoreLean.WilsonLoop
