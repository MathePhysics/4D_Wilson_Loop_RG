module

public import CoreLean.WilsonLoop.Core.InterpolatedGauge
public import Mathlib.Analysis.SpecialFunctions.Bernstein

/-!
# A holomorphic family of gauge transformations from pointwise ones

Core, `prop:chain-membership`(iii), `def:evaluation-pairs`: a family of pairs is holomorphic along the segment from `-i` to `i` and real at the real parameters.  For two families of data on finitely many bonds, suppose that at each point `iy`, `-1 ≤ y ≤ 1`, some transformation `e^{il}` with a small `l`
carries the second family near the first.  Then there is one function `l(z)`, a polynomial in `z`, with this property at all points of the segment, with values in `𝔤` at real `z`, and with bounds larger by a constant factor.

## Main statements

* `exists_continuous_bondGauge`: a continuous choice on the segment.
* `exists_holomorphic_bondGauge`: the holomorphic choice.
-/

@[expose] public section

open Set

open scoped Matrix.Norms.L2Operator unitInterval

noncomputable section

namespace CoreLean.WilsonLoop

open ConjAlgebra

variable {N : ℕ} {G : GaugeGroup N} {V ι : Type*} [Fintype V] [Fintype ι]

/-- The adjoint action of data near `G`. -/
theorem Ad_expU_I_smul_mul (hG : G.LieInput) {B : Matrix (Fin N) (Fin N) ℂ} {U : (Matrix (Fin N) (Fin N) ℂ)ˣ} (hB : B ∈ G.lieC) (hB' : ‖B‖ ≤ 1 / 32) (hU : U ∈ G.carrier) :
    (∀ X ∈ G.lieC, Ad (expU (Complex.I • B) * U) X ∈ G.lieC) ∧ ∀ X, ‖Ad (expU (Complex.I • B) * U) X‖ ≤ 2 * ‖X‖ := by
  refine ⟨fun X hX ↦ ?_, fun X ↦ ?_⟩
  · rw [Ad_mul]
    exact GaugeGroup.Ad_expU_mem hG hB (GaugeGroup.Ad_mem_lieC_of_mem hU hX)
  · rw [Ad_mul]
    exact (norm_Ad_expU_I_le hB' _).trans_eq (by rw [SmallPlaquettes.norm_Ad_unitary G hU])

omit [Fintype V] in
/-- **A continuous choice on the segment.** -/
theorem exists_continuous_bondGauge (hG : G.LieInput) {s t : ι → V} {B₁ B₂ : ℝ → ι → Matrix (Fin N) (Fin N) ℂ} {U₁ U₂ : ι → (Matrix (Fin N) (Fin N) ℂ)ˣ} {κ : ι → ℝ} {η : V → ℝ} {δ : ℝ} (hU₂ : ∀ e, U₂ e ∈ G.carrier)
    (hB₁ : ContinuousOn B₁ (Icc (-1) 1)) (hB₂ : ContinuousOn B₂ (Icc (-1) 1)) (mB₁ : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ e, B₁ y e ∈ G.lieC ∧ ‖B₁ y e‖ ≤ 1 / 2 ^ 12) (mB₂ : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ e, B₂ y e ∈ G.lieC ∧ ‖B₂ y e‖ ≤ 1 / 2 ^ 12)
    (hκ : ∀ e, κ e ≤ 1 / 2 ^ 30) (hη : ∀ v, η v ≤ 1 / 2 ^ 20) (hδ₀ : 0 < δ) (hδ : δ ≤ 1 / 2 ^ 30)
    (hex : ∀ y ∈ Icc (-1 : ℝ) 1, ∃ l : V → Matrix (Fin N) (Fin N) ℂ, (∀ v, l v ∈ G.lieC ∧ ‖l v‖ ≤ η v) ∧ ∀ e, IsBondGauge G (κ e) (expU (Complex.I • B₁ y e) * U₁ e) (expU (Complex.I • B₂ y e) * U₂ e) (l (s e)) (l (t e))) :
    ∃ l : ℝ → V → Matrix (Fin N) (Fin N) ℂ, (∀ v, Continuous fun y ↦ l y v) ∧ (∀ y v, l y v ∈ G.lieC ∧ ‖l y v‖ ≤ 8 * η v) ∧
      ∀ y ∈ Icc (-1 : ℝ) 1, ∀ e, IsBondGauge G (74 * (3 * κ e + 40 * δ)) (expU (Complex.I • B₁ y e) * U₁ e) (expU (Complex.I • B₂ y e) * U₂ e) (l y (s e)) (l y (t e)) := by
  -- the modulus of continuity of the data, and a grid
  obtain ⟨r₁, hr₁, H₁⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hB₁) (δ / 2) (by positivity)
  obtain ⟨r₂, hr₂, H₂⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hB₂) (δ / 2) (by positivity)
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (2 / min r₁ r₂)
  have hr : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  have hn : (0 : ℝ) < n₀ := (by positivity : (0 : ℝ) < 2 / min r₁ r₂).trans hn₀
  have hstep : 2 / (n₀ : ℝ) < min r₁ r₂ := by
    rw [div_lt_iff₀ hn, mul_comm]
    exact (div_lt_iff₀ hr).1 hn₀
  have hh : (0 : ℝ) < 2 / n₀ := by positivity
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, ∀ j, g j = -1 + j * (2 / n₀) := ⟨_, fun _ ↦ rfl⟩
  have hgI {j : ℕ} (hj : j ≤ n₀) : g j ∈ Icc (-1 : ℝ) 1 := by
    have h₁ : (j : ℝ) * (2 / n₀) ≤ n₀ * (2 / n₀) := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hh.le
    have h₂ : (n₀ : ℝ) * (2 / n₀) = 2 := by field_simp
    have h₃ : 0 ≤ (j : ℝ) * (2 / n₀) := by positivity
    rw [hg]
    constructor <;> linarith only [h₁, h₂, h₃]
  have hgs (j : ℕ) : g (j + 1) = g j + 2 / n₀ := by rw [hg, hg]; push_cast; ring
  choose! L hL hL' using hex
  have hη₀ (j : ℕ) (v : V) (hj : j ≤ n₀) : 0 ≤ η v := (norm_nonneg _).trans (hL _ (hgI hj) v).2
  -- a transformation which is good at a point of the grid is good next to it
  have hmove {B : ℝ → ι → Matrix (Fin N) (Fin N) ℂ} {U : ι → (Matrix (Fin N) (Fin N) ℂ)ˣ} (mB : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ e, B y e ∈ G.lieC ∧ ‖B y e‖ ≤ 1 / 2 ^ 12) {y y' : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (hy' : y' ∈ Icc (-1 : ℝ) 1)
      (hd : dist (B y) (B y') < δ / 2) (e : ι) : ∃ T ∈ G.lieC, ‖T‖ ≤ δ ∧ expU (Complex.I • B y e) * U e = expU (Complex.I • T) * (expU (Complex.I • B y' e) * U e) := by
    obtain ⟨m, k⟩ := mB y hy e
    obtain ⟨m', k'⟩ := mB y' hy' e
    have k₀ : ‖-B y' e‖ ≤ 1 / 2 ^ 12 := by rwa [norm_neg]
    refine ⟨psi (B y e) (-B y' e), psi_mem hG m ((GaugeGroup.lieCSubmodule hG).neg_mem m') (by linarith only [k, k₀]), ?_, ?_⟩
    · have h₁ := norm_psi_le_two_mul_add (X := B y e) (Y := -B y' e) (by linarith only [k]) (by linarith only [k₀])
      have h₂ := (dist_le_pi_dist (B y) (B y') e).trans_lt hd
      rw [dist_eq_norm] at h₂
      rw [← sub_eq_add_neg] at h₁
      linarith only [h₁, h₂]
    · rw [expU_I_smul_psi (by linarith only [k]) (by linarith only [k₀]), expU_I_smul_neg]
      group
  have hnear {j : ℕ} (hj : j ≤ n₀) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (hyj : dist y (g j) < min r₁ r₂) (e : ι) :
      IsBondGauge G (3 * κ e + 40 * δ) (expU (Complex.I • B₁ y e) * U₁ e) (expU (Complex.I • B₂ y e) * U₂ e) (L (g j) (s e)) (L (g j) (t e)) := by
    have hj' := hgI hj
    obtain ⟨T₁, hT₁, nT₁, e₁⟩ := hmove (U := U₁) mB₁ hy hj' (H₁ y hy _ hj' (hyj.trans_le (min_le_left _ _))) e
    obtain ⟨T₂, hT₂, nT₂, e₂⟩ := hmove (U := U₂) mB₂ hy hj' (H₂ y hy _ hj' (hyj.trans_le (min_le_right _ _))) e
    have ad := Ad_expU_I_smul_mul hG (mB₂ _ hj' e).1 ((mB₂ _ hj' e).2.trans (by norm_num)) (hU₂ e)
    have hs := hL _ hj' (s e)
    have ht := hL _ hj' (t e)
    have h0 (X : Matrix (Fin N) (Fin N) ℂ) : ‖X - X‖ ≤ δ := by rw [sub_self, norm_zero]; exact hδ₀.le
    rw [e₁, e₂]
    exact (hL' _ hj' e).change hG ad.1 ad.2 ((hκ e).trans (by norm_num)) (hδ.trans (by norm_num)) hs.1 hs.1 ht.1 ht.1 hT₁ hT₂ (hs.2.trans ((hη _).trans (by norm_num))) (hs.2.trans ((hη _).trans (by norm_num))) (ht.2.trans ((hη _).trans (by norm_num)))
      (ht.2.trans ((hη _).trans (by norm_num))) nT₁ nT₂ (h0 _) (h0 _)
  -- the bounds of the interpolation of two transformations
  have hint {η : ℝ} (hη : η ≤ 1 / 2 ^ 20) {a a' : Matrix (Fin N) (Fin N) ℂ} (ha : a ∈ G.lieC ∧ ‖a‖ ≤ η) (ha' : a' ∈ G.lieC ∧ ‖a'‖ ≤ η) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : psi a ((c : ℂ) • psi (-a) a') ∈ G.lieC ∧ ‖psi a ((c : ℂ) • psi (-a) a')‖ ≤ 8 * η := by
    have n₀ : ‖-a‖ ≤ η := by rw [norm_neg]; exact ha.2
    have h₁ : ‖psi (-a) a'‖ ≤ 4 * η := by
      have h₂ := norm_psi_le_two_mul_add (X := -a) (Y := a') (by linarith only [n₀, hη]) (by linarith only [ha'.2, hη])
      linarith only [h₂, norm_add_le (-a) a', n₀, ha'.2]
    have h₃ : ‖(c : ℂ) • psi (-a) a'‖ ≤ 4 * η := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hc.2).trans h₁
    have h₀ := (norm_nonneg a).trans ha.2
    exact ⟨psi_mem hG ha.1 ((GaugeGroup.lieCSubmodule hG).smul_mem _ (psi_mem hG ((GaugeGroup.lieCSubmodule hG).neg_mem ha.1) ha'.1 (by linarith only [n₀, ha'.2, hη]))) (by linarith only [ha.2, h₃, hη]),
      (norm_psi_le_mul (by linarith only [ha.2, h₃, hη])).trans (by linarith only [ha.2, h₃, h₀])⟩
  -- the path up to a point of the grid
  have key : ∀ j ≤ n₀, ∃ l : ℝ → V → Matrix (Fin N) (Fin N) ℂ, (∀ v, Continuous fun y ↦ l y v) ∧ (∀ y v, l y v ∈ G.lieC ∧ ‖l y v‖ ≤ 8 * η v) ∧ (∀ y, g j ≤ y → l y = L (g j)) ∧
      ∀ y ∈ Icc (-1 : ℝ) 1, y ≤ g j → ∀ e, IsBondGauge G (74 * (3 * κ e + 40 * δ)) (expU (Complex.I • B₁ y e) * U₁ e) (expU (Complex.I • B₂ y e) * U₂ e) (l y (s e)) (l y (t e)) := by
    intro j
    induction j with
    | zero =>
      intro hj
      refine ⟨fun _ ↦ L (g 0), fun v ↦ continuous_const, fun y v ↦ ⟨(hL _ (hgI hj) v).1, (hL _ (hgI hj) v).2.trans (by linarith only [hη₀ 0 v hj])⟩, fun _ _ ↦ rfl, fun y hy hy₀ e ↦ ?_⟩
      have e₀ : g 0 = -1 := by rw [hg]; simp
      have hy' : y = g 0 := le_antisymm hy₀ (e₀.trans_le hy.1)
      have h₁ := hnear hj hy (by rw [hy', dist_self]; exact hr) e
      refine h₁.mono ?_
      obtain ⟨Y, -, nY, -⟩ := h₁
      linarith only [(norm_nonneg Y).trans nY]
    | succ j ih =>
      intro hj
      have hj' : j ≤ n₀ := (Nat.le_succ j).trans hj
      obtain ⟨l, lc, lb, lr, lg⟩ := ih hj'
      obtain ⟨χ, hχ⟩ : ∃ χ : ℝ → ℝ, ∀ y, χ y = max 0 (min 1 ((y - g j) * (n₀ / 2))) := ⟨_, fun _ ↦ rfl⟩
      have χc : Continuous χ := by
        rw [funext hχ]
        fun_prop
      have χI (y : ℝ) : χ y ∈ Icc (0 : ℝ) 1 := by
        rw [hχ]
        exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      have χ0 {y : ℝ} (hy : y ≤ g j) : χ y = 0 := by
        rw [hχ]
        exact max_eq_left ((min_le_right _ _).trans (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hy]) (by positivity)))
      have χ1 {y : ℝ} (hy : g (j + 1) ≤ y) : χ y = 1 := by
        have h₁ : (1 : ℝ) ≤ (y - g j) * (n₀ / 2) := by
          have h₂ : (2 / n₀ : ℝ) * (n₀ / 2) = 1 := by field_simp
          rw [← h₂]
          exact mul_le_mul_of_nonneg_right (by rw [hgs] at hy; linarith only [hy]) (by positivity)
        rw [hχ, min_eq_left h₁, max_eq_right zero_le_one]
      have Lj := hL _ (hgI hj')
      have Lj' := hL _ (hgI hj)
      have new {y : ℝ} (hy : g j ≤ y) (v : V) := hint (hη v) (Lj v) (Lj' v) (χI y)
      refine ⟨fun y v ↦ psi (l y v) ((χ y : ℂ) • psi (-L (g j) v) (L (g (j + 1)) v)), fun v ↦ ?_, fun y v ↦ ?_, fun y hy ↦ funext fun v ↦ ?_, fun y hy hyj e ↦ ?_⟩
      · refine continuous_iff_continuousAt.2 fun y ↦ ?_
        have hn₀ : ‖-L (g j) v‖ ≤ η v := by rw [norm_neg]; exact (Lj v).2
        have h₁ : ‖(χ y : ℂ) • psi (-L (g j) v) (L (g (j + 1)) v)‖ ≤ 3 * η v := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (χI y).1]
          exact (mul_le_of_le_one_left (norm_nonneg _) (χI y).2).trans ((norm_psi_le_mul (by linarith only [hn₀, (Lj' v).2, hη v])).trans (by linarith only [hn₀, (Lj' v).2]))
        have h₂ : (l y v, (χ y : ℂ) • psi (-L (g j) v) (L (g (j + 1)) v)) ∈ {w : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ | ‖w.1‖ + ‖w.2‖ < Real.log 2} := by
          simp only [Set.mem_ofPred_eq]
          linarith only [(lb y v).2, h₁, hη v, Real.log_two_gt_d9]
        exact ContinuousAt.comp (f := fun y ↦ (l y v, (χ y : ℂ) • psi (-L (g j) v) (L (g (j + 1)) v))) (analyticOnNhd_psi _ h₂).continuousAt ((lc v).continuousAt.prodMk ((Complex.continuous_ofReal.comp χc).continuousAt.smul continuousAt_const))
      · rcases le_total y (g j) with hy | hy
        · simp only [χ0 hy, Complex.ofReal_zero, zero_smul]
          rw [psi_zero_right (by linarith only [(lb y v).2, hη v])]
          exact lb y v
        · simp only [lr y hy]
          exact new hy v
      · have hy' : g j ≤ y := by rw [hgs] at hy; linarith only [hy, hh]
        have hn₀ : ‖-L (g j) v‖ ≤ η v := by rw [norm_neg]; exact (Lj v).2
        have h₁ : ‖psi (-L (g j) v) (L (g (j + 1)) v)‖ ≤ 3 * η v := (norm_psi_le_mul (by linarith only [hn₀, (Lj' v).2, hη v])).trans (by linarith only [hn₀, (Lj' v).2])
        have h₂ := (new hy' v).2
        simp only [lr y hy', χ1 hy, Complex.ofReal_one, one_smul] at h₂ ⊢
        refine eq_of_expU_I_smul_eq_of_small (by linarith only [h₂, hη v]) (by linarith only [(Lj' v).2, hη v]) ?_
        rw [expU_I_smul_psi (by linarith only [(Lj v).2, hη v]) (by linarith only [h₁, hη v]), expU_I_smul_psi (by linarith only [hn₀, hη v]) (by linarith only [(Lj' v).2, hη v]), expU_I_smul_neg]
        group
      · rcases le_total y (g j) with hy₀ | hy₀
        · simp only [χ0 hy₀, Complex.ofReal_zero, zero_smul]
          rw [psi_zero_right (by linarith only [(lb y (s e)).2, hη (s e)]), psi_zero_right (by linarith only [(lb y (t e)).2, hη (t e)])]
          exact lg y hy hy₀ e
        · simp only [lr y hy₀]
          rw [hgs] at hyj
          have d₁ : dist y (g j) < min r₁ r₂ := by
            rw [Real.dist_eq, abs_of_nonneg (by linarith only [hy₀])]
            linarith only [hyj, hstep]
          have d₂ : dist y (g (j + 1)) < min r₁ r₂ := by
            rw [Real.dist_eq, hgs, abs_of_nonpos (by linarith only [hyj])]
            linarith only [hy₀, hstep]
          have ad := Ad_expU_I_smul_mul hG (mB₂ _ hy e).1 ((mB₂ _ hy e).2.trans (by norm_num)) (hU₂ e)
          exact (hnear hj' hy d₁ e).interpolate hG (hnear hj hy d₂ e) ad.1 ad.2 (by linarith only [hκ e, hδ]) (η := 1 / 2 ^ 20) (by norm_num) (Lj _).1 (Lj' _).1 (Lj _).1 (Lj' _).1 ((Lj _).2.trans (hη _)) ((Lj' _).2.trans (hη _)) ((Lj _).2.trans (hη _)) ((Lj' _).2.trans (hη _)) (χI y)
  obtain ⟨l, lc, lb, -, lg⟩ := key n₀ le_rfl
  refine ⟨l, lc, lb, fun y hy ↦ lg y hy ?_⟩
  have h₂ : (n₀ : ℝ) * (2 / n₀) = 2 := by field_simp
  rw [hg, h₂]
  linarith only [hy.2]

/-- The polynomial with the coefficients of Bernstein through the values `c k` at `k/n`. -/
def bernsteinSum (n : ℕ) (c : Fin (n + 1) → Matrix (Fin N) (Fin N) ℂ) (w : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ k : Fin (n + 1), ((n.choose k : ℂ) * w ^ (k : ℕ) * (1 - w) ^ (n - k)) • c k

theorem differentiable_bernsteinSum (n : ℕ) (c : Fin (n + 1) → Matrix (Fin N) (Fin N) ℂ) : Differentiable ℂ (bernsteinSum n c) := by
  unfold bernsteinSum
  fun_prop

theorem bernsteinSum_mem_lieC (hG : G.LieInput) {n : ℕ} {c : Fin (n + 1) → Matrix (Fin N) (Fin N) ℂ} (hc : ∀ k, c k ∈ G.lieC) (w : ℂ) : bernsteinSum n c w ∈ G.lieC :=
  (GaugeGroup.lieCSubmodule hG).sum_mem fun k _ ↦ (GaugeGroup.lieCSubmodule hG).smul_mem _ (hc k)

theorem conjTranspose_bernsteinSum (n : ℕ) (c : Fin (n + 1) → Matrix (Fin N) (Fin N) ℂ) (w : ℂ) : (bernsteinSum n c w).conjTranspose = bernsteinSum n (fun k ↦ (c k).conjTranspose) (starRingEnd ℂ w) := by
  simp only [bernsteinSum, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Complex.star_def, map_mul, map_pow, map_sub, map_one, map_natCast]

/-- **The holomorphic choice** (Core, `prop:chain-membership`(iii)).  Let `M₁(y) = e^{iB₁(y)}U₁` and `M₂(y) = e^{iB₂(y)}U₂`, `-1 ≤ y ≤ 1`, be continuous families of data with real `U₁`, `U₂`, which are symmetric, `B(-y) = B(y)^*`, as the values at `iy` of holomorphic functions which are real at real
parameters.  If for every `y` some `e^{il}`, `‖l(v)‖ ≤ η(v)`, carries `M₂(y)` to `M₁(y)` up to `κ`, then there is one function `l(z)`, holomorphic on the plane, with values in `𝔤^c` and with values in `𝔤` at real `z`, for which `e^{il(iy)}` does so up to `49284κ + ε`. -/
theorem exists_holomorphic_bondGauge (hG : G.LieInput) {s t : ι → V} {B₁ B₂ : ℝ → ι → Matrix (Fin N) (Fin N) ℂ} {U₁ U₂ : ι → (Matrix (Fin N) (Fin N) ℂ)ˣ} {κ : ι → ℝ} {η : V → ℝ} {ε : ℝ} (hU₁ : ∀ e, U₁ e ∈ G.carrier) (hU₂ : ∀ e, U₂ e ∈ G.carrier)
    (hB₁ : ContinuousOn B₁ (Icc (-1) 1)) (hB₂ : ContinuousOn B₂ (Icc (-1) 1)) (mB₁ : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ e, B₁ y e ∈ G.lieC ∧ ‖B₁ y e‖ ≤ 1 / 2 ^ 12) (mB₂ : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ e, B₂ y e ∈ G.lieC ∧ ‖B₂ y e‖ ≤ 1 / 2 ^ 12)
    (sB₁ : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ e, B₁ (-y) e = (B₁ y e).conjTranspose) (sB₂ : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ e, B₂ (-y) e = (B₂ y e).conjTranspose) (hκ : ∀ e, κ e ≤ 1 / 2 ^ 30) (hη₀ : ∀ v, 0 < η v) (hη : ∀ v, η v ≤ 1 / 2 ^ 20) (hε : 0 < ε)
    (hex : ∀ y ∈ Icc (-1 : ℝ) 1, ∃ l : V → Matrix (Fin N) (Fin N) ℂ, (∀ v, l v ∈ G.lieC ∧ ‖l v‖ ≤ η v) ∧ ∀ e, IsBondGauge G (κ e) (expU (Complex.I • B₁ y e) * U₁ e) (expU (Complex.I • B₂ y e) * U₂ e) (l (s e)) (l (t e))) :
    ∃ l : ℂ → V → Matrix (Fin N) (Fin N) ℂ, (∀ v, Differentiable ℂ fun z ↦ l z v) ∧ (∀ z v, l z v ∈ G.lieC) ∧ (∀ (r : ℝ) v, l r v ∈ G.lie) ∧
      ∀ y ∈ Icc (-1 : ℝ) 1, (∀ v, ‖l (y * Complex.I) v‖ ≤ 64 * η v) ∧ ∀ e, IsBondGauge G (49284 * κ e + ε) (expU (Complex.I • B₁ y e) * U₁ e) (expU (Complex.I • B₂ y e) * U₂ e) (l (y * Complex.I) (s e)) (l (y * Complex.I) (t e)) := by
  obtain ⟨ηm, hηm₀, hηm⟩ : ∃ ηm : ℝ, 0 < ηm ∧ ∀ v, ηm ≤ η v := by
    rcases isEmpty_or_nonempty V with hV | hV
    · exact ⟨1, one_pos, fun v ↦ isEmptyElim v⟩
    · obtain ⟨v₀, hv₀⟩ := Finite.exists_min η
      exact ⟨η v₀, hη₀ v₀, hv₀⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (min (1 / 2 ^ 30) ηm) (ε / 2 ^ 20) := ⟨_, rfl⟩
  have hδ₀ : 0 < δ := by rw [hδ]; positivity
  have hδ₁ : δ ≤ 1 / 2 ^ 30 := hδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hδ₂ (v : V) : δ ≤ η v := (hδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))).trans (hηm v)
  have hδ₃ : δ ≤ ε / 2 ^ 20 := hδ.trans_le (min_le_right _ _)
  obtain ⟨l₀, lc, lb, lg⟩ := exists_continuous_bondGauge hG (s := s) (t := t) (U₁ := U₁) (κ := κ) hU₂ hB₁ hB₂ mB₁ mB₂ hκ hη hδ₀ hδ₁ hex
  have hneg {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) : -y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith only [hy.2], by linarith only [hy.1]⟩
  -- the symmetric path
  obtain ⟨S, hS⟩ : ∃ S : ℝ → V → Matrix (Fin N) (Fin N) ℂ, ∀ y v, S y v = psi (l₀ y v) (((1 / 2 : ℝ) : ℂ) • psi (-l₀ y v) (l₀ (-y) v).conjTranspose) := ⟨_, fun _ _ ↦ rfl⟩
  have lb' (y : ℝ) (v : V) : (l₀ (-y) v).conjTranspose ∈ G.lieC ∧ ‖(l₀ (-y) v).conjTranspose‖ ≤ 8 * η v := ⟨GaugeGroup.conjTranspose_mem_lieC (lb _ v).1, by rw [Matrix.l2_opNorm_conjTranspose]; exact (lb _ v).2⟩
  have ln (y : ℝ) (v : V) : ‖-l₀ y v‖ ≤ 8 * η v := by rw [norm_neg]; exact (lb y v).2
  have hq (y : ℝ) (v : V) : ‖psi (-l₀ y v) (l₀ (-y) v).conjTranspose‖ ≤ 24 * η v := (norm_psi_le_mul (by linarith only [ln y v, (lb' y v).2, hη v])).trans (by linarith only [ln y v, (lb' y v).2])
  have hq' (y : ℝ) (v : V) : ‖((1 / 2 : ℝ) : ℂ) • psi (-l₀ y v) (l₀ (-y) v).conjTranspose‖ ≤ 12 * η v := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    linarith only [hq y v]
  have hSb (y : ℝ) (v : V) : S y v ∈ G.lieC ∧ ‖S y v‖ ≤ 30 * η v := by
    rw [hS]
    exact ⟨psi_mem hG (lb y v).1 ((GaugeGroup.lieCSubmodule hG).smul_mem _ (psi_mem hG ((GaugeGroup.lieCSubmodule hG).neg_mem (lb y v).1) (lb' y v).1 (by linarith only [ln y v, (lb' y v).2, hη v]))) (by linarith only [(lb y v).2, hq' y v, hη v]),
      (norm_psi_le_mul (by linarith only [(lb y v).2, hq' y v, hη v])).trans (by linarith only [(lb y v).2, hq' y v])⟩
  have hSs (y : ℝ) (v : V) : (S (-y) v).conjTranspose = S y v := by
    rw [hS, hS, neg_neg]
    exact conjTranspose_midpoint ((lb y v).2.trans (by linarith only [hη v])) ((lb (-y) v).2.trans (by linarith only [hη v]))
  have hψ {f h : ℝ → Matrix (Fin N) (Fin N) ℂ} (hf : Continuous f) (hh : Continuous h) (hb : ∀ y, ‖f y‖ + ‖h y‖ < 1 / 2) : Continuous fun y ↦ psi (f y) (h y) := by
    refine continuous_iff_continuousAt.2 fun y ↦ ?_
    have h₂ : (f y, h y) ∈ {w : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ | ‖w.1‖ + ‖w.2‖ < Real.log 2} := by
      simp only [Set.mem_ofPred_eq]
      linarith only [hb y, Real.log_two_gt_d9]
    exact ContinuousAt.comp (f := fun y ↦ (f y, h y)) (analyticOnNhd_psi _ h₂).continuousAt (hf.continuousAt.prodMk hh.continuousAt)
  have hSc (v : V) : Continuous fun y ↦ S y v := by
    simp only [hS]
    have h₁ : Continuous fun y ↦ -l₀ y v := (lc v).neg
    have h₂ : Continuous fun y ↦ (l₀ (-y) v).conjTranspose := ((lc v).comp continuous_neg).matrix_conjTranspose
    have h₃ : Continuous fun y ↦ ((1 / 2 : ℝ) : ℂ) • psi (-l₀ y v) (l₀ (-y) v).conjTranspose := (hψ h₁ h₂ fun y ↦ by linarith only [ln y v, (lb' y v).2, hη v]).const_smul ((1 / 2 : ℝ) : ℂ)
    exact hψ (lc v) h₃ fun y ↦ by linarith only [(lb y v).2, hq' y v, hη v]
  have hSg {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (e : ι) : IsBondGauge G (74 * (74 * (3 * κ e + 40 * δ))) (expU (Complex.I • B₁ y e) * U₁ e) (expU (Complex.I • B₂ y e) * U₂ e) (S y (s e)) (S y (t e)) := by
    have h₁ := (lg (-y) (hneg hy) e).conj
    rw [conjU_mul, conjU_mul, conjU_expU, conjU_expU, conjU_of_unitary (G.unitary _ (hU₁ e)), conjU_of_unitary (G.unitary _ (hU₂ e)), ← sB₁ _ (hneg hy), ← sB₂ _ (hneg hy), neg_neg] at h₁
    have ad := Ad_expU_I_smul_mul hG (mB₂ _ hy e).1 ((mB₂ _ hy e).2.trans (by norm_num)) (hU₂ e)
    rw [hS, hS]
    exact (lg y hy e).interpolate hG h₁ ad.1 ad.2 (by linarith only [hκ e, hδ₁]) (η := 8 * (1 / 2 ^ 20)) (by norm_num) (lb _ _).1 (lb' _ _).1 (lb _ _).1 (lb' _ _).1 ((lb _ _).2.trans (mul_le_mul_of_nonneg_left (hη _) (by norm_num))) ((lb' _ _).2.trans (mul_le_mul_of_nonneg_left (hη _) (by norm_num)))
      ((lb _ _).2.trans (mul_le_mul_of_nonneg_left (hη _) (by norm_num))) ((lb' _ _).2.trans (mul_le_mul_of_nonneg_left (hη _) (by norm_num))) ⟨by norm_num, by norm_num⟩
  -- the approximation by polynomials
  obtain ⟨F, hF⟩ : ∃ F : C(I, V → Matrix (Fin N) (Fin N) ℂ), ∀ x v, F x v = S (2 * (x : ℝ) - 1) v :=
    ⟨⟨fun x v ↦ S (2 * (x : ℝ) - 1) v, continuous_pi fun v ↦ (hSc v).comp (by fun_prop)⟩, fun _ _ ↦ rfl⟩
  obtain ⟨n, hn⟩ := ((Metric.tendsto_atTop.1 (bernsteinApproximation_uniform F)) δ hδ₀).imp fun n h ↦ h n le_rfl
  obtain ⟨c, hc⟩ : ∃ c : V → Fin (n + 1) → Matrix (Fin N) (Fin N) ℂ, ∀ v k, c v k = F (bernstein.z k) v := ⟨_, fun _ _ ↦ rfl⟩
  have c_mem (v : V) (k : Fin (n + 1)) : c v k ∈ G.lieC := by rw [hc, hF]; exact (hSb _ v).1
  have hP {x : ℝ} (hx : x ∈ I) (v : V) : ‖bernsteinSum n (c v) x - S (2 * x - 1) v‖ ≤ δ := by
    have h₁ := (ContinuousMap.dist_apply_le_dist (f := bernsteinApproximation n F) (g := F) ⟨x, hx⟩).trans hn.le
    have h₂ := (dist_le_pi_dist _ _ v).trans h₁
    rw [dist_eq_norm, hF] at h₂
    convert h₂ using 3
    rw [bernsteinApproximation.apply, Finset.sum_apply, bernsteinSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Pi.smul_apply, bernstein_apply, hc, ← Complex.coe_smul]
    push_cast
    rfl
  obtain ⟨l, hl⟩ : ∃ l : ℂ → V → Matrix (Fin N) (Fin N) ℂ, ∀ z v, l z v = (1 / 2 : ℂ) • (bernsteinSum n (c v) ((1 - Complex.I * z) / 2) + bernsteinSum n (fun k ↦ (c v k).conjTranspose) ((1 + Complex.I * z) / 2)) := ⟨_, fun _ _ ↦ rfl⟩
  have hlS {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (v : V) : ‖l (y * Complex.I) v - S y v‖ ≤ δ := by
    have x₁ : (1 + y) / 2 ∈ I := ⟨by linarith only [hy.1], by linarith only [hy.2]⟩
    have x₂ : (1 - y) / 2 ∈ I := ⟨by linarith only [hy.2], by linarith only [hy.1]⟩
    have e₁ : (1 - Complex.I * (y * Complex.I)) / 2 = (((1 + y) / 2 : ℝ) : ℂ) := by
      push_cast
      linear_combination (-(y : ℂ) / 2) * Complex.I_mul_I
    have e₂ : (1 + Complex.I * (y * Complex.I)) / 2 = (((1 - y) / 2 : ℝ) : ℂ) := by
      push_cast
      linear_combination ((y : ℂ) / 2) * Complex.I_mul_I
    have h₁ := hP x₁ v
    have h₂ := hP x₂ v
    rw [show 2 * ((1 + y) / 2) - 1 = y by ring] at h₁
    rw [show 2 * ((1 - y) / 2) - 1 = -y by ring, ← Matrix.l2_opNorm_conjTranspose, Matrix.conjTranspose_sub, conjTranspose_bernsteinSum, Complex.conj_ofReal, hSs] at h₂
    rw [hl, e₁, e₂]
    have e₃ (X Y Z : Matrix (Fin N) (Fin N) ℂ) : (1 / 2 : ℂ) • (X + Y) - Z = (1 / 2 : ℂ) • ((X - Z) + (Y - Z)) := by module
    rw [e₃, norm_smul]
    have h₃ : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h₃]
    linarith only [norm_add_le (bernsteinSum n (c v) (((1 + y) / 2 : ℝ) : ℂ) - S y v) (bernsteinSum n (fun k ↦ (c v k).conjTranspose) (((1 - y) / 2 : ℝ) : ℂ) - S y v), h₁, h₂]
  have l_mem (z : ℂ) (v : V) : l z v ∈ G.lieC := by
    rw [hl]
    exact (GaugeGroup.lieCSubmodule hG).smul_mem _ ((GaugeGroup.lieCSubmodule hG).add_mem (bernsteinSum_mem_lieC hG (c_mem v) _) (bernsteinSum_mem_lieC hG (fun k ↦ GaugeGroup.conjTranspose_mem_lieC (c_mem v k)) _))
  refine ⟨l, fun v ↦ ?_, l_mem, fun r v ↦ ?_, fun y hy ↦ ⟨fun v ↦ ?_, fun e ↦ ?_⟩⟩
  · simp only [hl]
    have h₁ : Differentiable ℂ fun z : ℂ ↦ (1 - Complex.I * z) / 2 := by fun_prop
    have h₂ : Differentiable ℂ fun z : ℂ ↦ (1 + Complex.I * z) / 2 := by fun_prop
    exact (((differentiable_bernsteinSum n (c v)).comp h₁).add ((differentiable_bernsteinSum n fun k ↦ (c v k).conjTranspose).comp h₂)).const_smul (1 / 2 : ℂ)
  · have h₁ : bernsteinSum n (fun k ↦ (c v k).conjTranspose) ((1 + Complex.I * r) / 2) = (bernsteinSum n (c v) ((1 - Complex.I * r) / 2)).conjTranspose := by
      rw [conjTranspose_bernsteinSum]
      congr 1
      simp only [map_div₀, map_sub, map_mul, map_one, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
      ring
    rw [hl, h₁]
    exact (GaugeGroup.lieC_parts hG (bernsteinSum_mem_lieC hG (c_mem v) _)).1
  · linarith only [norm_le_norm_add_norm_sub' (l (y * Complex.I) v) (S y v), hlS hy v, (hSb y v).2, hδ₂ v, hη₀ v]
  · have ad := Ad_expU_I_smul_mul hG (mB₂ _ hy e).1 ((mB₂ _ hy e).2.trans (by norm_num)) (hU₂ e)
    have h0 : ‖(0 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ δ := by rw [norm_zero]; exact hδ₀.le
    have nl (v : V) : ‖l (y * Complex.I) v‖ ≤ 1 / 2 ^ 12 := by linarith only [norm_le_norm_add_norm_sub' (l (y * Complex.I) v) (S y v), hlS hy v, (hSb y v).2, hδ₂ v, hη v, hη₀ v]
    have nS (v : V) : ‖S y v‖ ≤ 1 / 2 ^ 12 := (hSb y v).2.trans (by linarith only [hη v])
    have h₁ := (hSg hy e).change hG ad.1 ad.2 (T₁ := 0) (T₂ := 0) (by linarith only [hκ e, hδ₁]) (hδ₁.trans (by norm_num)) (hSb _ _).1 (l_mem _ (s e)) (hSb _ _).1 (l_mem _ (t e)) (GaugeGroup.lieCSubmodule hG).zero_mem (GaugeGroup.lieCSubmodule hG).zero_mem (nS _) (nl _) (nS _) (nl _) h0 h0 (hlS hy _) (hlS hy _)
    rw [smul_zero, expU_zero, one_mul, one_mul] at h₁
    exact h₁.mono (by linarith only [hδ₃, hε])

end CoreLean.WilsonLoop
