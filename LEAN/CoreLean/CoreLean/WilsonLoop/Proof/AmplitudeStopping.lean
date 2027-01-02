module

public import CoreLean.WilsonLoop.Proof.RootedTotalsStopping
import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Order.Mul
import CoreLean.WilsonLoop.Proof.RootedProductionNumbers

/-!
# The amplitude below the stopping coupling

## Main statements

* `exists_stoppingCouplingBound_amplitude` gives `2592 M C_{S'} 𝔞_j ≤ ν`, the smallness used in
  [WL] `eq:kp-condition`, below one bound on the stopping coupling.
* `exists_stoppingCouplingBound_rootBound` adds the bounds `(3/2) C_{S'} ρ_{k+1}`, `C_{S'} 𝔞_{k+1}`
  and `ν / 32` for the right side of `eq:size-bound`, and the occurrence condition of
  `prop:rooted-sums`(iii).
* `ParameterConstants.TubeSetting.occurrence_condition_runBounds` states the occurrence condition
  for the production bound of the run.

## Implementation notes

The amplitude `𝔞_j = max(τ_{j-1}², 2 ρ_j)` reads the couplings of two steps, so both are assumed
below the stopping bound. The side `M` of the cubes is a parameter fixed before the coupling.

## References

[WL] `def:amplitude`, `eq:amplitude`, `eq:amplitude-bound`, `lem:root-bound`, `eq:root-bound`,
`eq:kp-condition`, `cor:production-bound`, `eq:size-bound`, `eq:rooted-totals`, `eq:rho-ratio`,
`prop:rooted-sums`(iii).
-/

public section

open Filter Topology

namespace CoreLean.WilsonLoop

/-- The step from `cor:production-bound` to the first bound of `eq:root-bound` in [WL]
`lem:root-bound`: a total `P ≤ (3/2) C_{S'} ρ_{k+1}` is at most `C_{S'} 𝔞_{k+1}` when
`2 ρ_{k+1} ≤ 𝔞_{k+1}`, as in `eq:amplitude`. Here `S`, `ρ'` and `a` stand for `C_{S'}`, `ρ_{k+1}`
and `𝔞_{k+1}`. -/
theorem le_mul_amplitude_of_le_three_halves_mul {S ρ' a P : ℝ} (hS : 0 ≤ S) (hρ' : 0 ≤ ρ')
    (hP : P ≤ 3 / 2 * S * ρ') (ha : 2 * ρ' ≤ a) : P ≤ S * a := by
  nlinarith [mul_le_mul_of_nonneg_left ha hS, mul_nonneg hS hρ']

/-- The second inequality of [WL] `eq:kp-condition`: a total `P ≤ C_{S'} 𝔞_{k+1}` is at most
`ν / 32` when `2592 M C_{S'} 𝔞_{k+1} ≤ ν` and `M ≥ 1`. Here `S` and `a` stand for `C_{S'}` and
`𝔞_{k+1}`. -/
theorem le_div_of_mul_amplitude_le {ν M S a P : ℝ} (hM : 1 ≤ M) (hSa : 0 ≤ S * a)
    (hP : P ≤ S * a) (h : 2592 * M * S * a ≤ ν) : P ≤ ν / 32 := by
  have h' : 2592 * (S * a) ≤ ν := by nlinarith [mul_le_mul_of_nonneg_right hM hSa]
  linarith

namespace ClassParameterConstants

variable {A₁ p₀ : ℝ}

/-- The first term `τ²` of the amplitude in [WL] `eq:amplitude` is small throughout one interval
of couplings. -/
theorem eventually_forall_tau_sq_le (P : ClassParameterConstants A₁ p₀) (hA₁ : 0 < A₁)
    (hp₀ : 0 < p₀) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ g, 0 < g → g ≤ γ → P.tau g ^ 2 ≤ δ := by
  have h : Tendsto (fun g ↦ P.tau g ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (P.tendsto_tau hA₁ hp₀).pow 2
  exact eventually_nhdsGT_forall_le.2 (h.eventually_le_const hδ)

end ClassParameterConstants

namespace DressedRunConstants

variable {Λ A₁ p₀ : ℝ}

/-- For all classes below `C`, the product `C_{S'} 𝔞_j` is small when the couplings of the steps
`j - 1` and `j` are in one interval. This is the smallness which [WL] `lem:root-bound` takes from
`eq:amplitude-bound`; the rate of that estimate is not stated. At `j = 0` both couplings are
`g 0`. -/
theorem eventually_forall_mul_amplitude_le (C : DressedRunConstants Λ A₁ p₀) (hA₁ : 0 < A₁)
    (hp₀ : 0 < p₀) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ c ≤ C, ∀ (g : ℕ → ℝ) (j : ℕ), 0 < g (j - 1) → g (j - 1) ≤ t →
      0 < g j → g j ≤ t → c.CS' * c.params.amplitude g j ≤ δ := by
  obtain ⟨ε, hε, hε'⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
    (eventually_const_mul_le_nhdsGT_zero C.CS' hδ)).exists
  filter_upwards [C.params.eventually_forall_tau_sq_le hA₁ hp₀ hε,
    C.params.eventually_forall_rho_le (half_pos hε), Ioc_mem_nhdsGT zero_lt_one]
    with t hτ hρ ht1 c hc g j h1 h2 h3 h4
  have h := le_def.1 hc
  -- Compare the two terms of the amplitude of `c` with those of `C`.
  have hr : 0 ≤ 1 + cutoffRadius A₁ p₀ (g (j - 1)) := by
    have := cutoffRadius_nonneg p₀ hA₁.le (abs_le.2 ⟨by linarith, h2.trans ht1.2⟩)
    linarith
  have hc' : c.params.amplitude g j ≤ ε := max_le
    ((pow_le_pow_left₀ (c.params.tau_nonneg h1.le hr)
      (ClassParameterConstants.tau_le_tau h.params_le h1.le hr) 2).trans (hτ _ h1 h2))
    (by linarith [ClassParameterConstants.rho_le_rho h.params_le (g j), hρ _ h3 h4])
  exact (mul_le_mul h.CS'_le hc' (c.params.amplitude_nonneg g j) C.CS'_nonneg).trans hε'

end DressedRunConstants

/-- **The smallness in [WL] `eq:kp-condition` below the stopping coupling**:
`2592 M C_{S'} 𝔞_j ≤ ν` for a monotone family of classes, with one positive antitone bound on the
couplings of the steps `j - 1` and `j`. The bound is chosen after `ν` and the cube side `M` and
before the couplings. -/
theorem exists_stoppingCouplingBound_amplitude {Λ A₁ p₀ : ℝ}
    (c : ℝ → DressedRunConstants Λ A₁ p₀) (ν M : ℝ) (hc : MonotoneOn c (Set.Ici 0))
    (hA₁ : 0 < A₁) (hp₀ : 0 < p₀) (hν : 0 < ν) (hM : 0 ≤ M) :
    ∃ s : StoppingCouplingBound, ∀ z : ℝ, 0 ≤ z → ∀ (g : ℕ → ℝ) (j : ℕ),
      0 < g (j - 1) → g (j - 1) ≤ s z → 0 < g j → g j ≤ s z →
      2592 * M * (c z).CS' * (c z).params.amplitude g j ≤ ν := by
  obtain ⟨s, hs⟩ := StoppingCouplingBound.exists_forall_of_eventually_nhdsGT
    (p := fun z t ↦ ∀ c' ≤ c z, ∀ (g : ℕ → ℝ) (j : ℕ), 0 < g (j - 1) → g (j - 1) ≤ t →
      0 < g j → g j ≤ t → 2592 * M * c'.CS' * c'.params.amplitude g j ≤ ν)
    (fun z z' hz hzz' _ _ h c' hc' ↦ h c' (hc'.trans (hc hz (hz.trans hzz') hzz')))
    (fun z _ ↦ by
      filter_upwards [(c z).eventually_forall_mul_amplitude_le hA₁ hp₀
        (δ := ν / (2592 * M + 1)) (by positivity)] with t ht c' hc' g j h1 h2 h3 h4
      have h := ht c' hc' g j h1 h2 h3 h4
      have h0 : 0 ≤ c'.CS' * c'.params.amplitude g j :=
        mul_nonneg c'.CS'_nonneg (c'.params.amplitude_nonneg g j)
      rw [le_div_iff₀ (by positivity)] at h
      nlinarith)
  exact ⟨s, fun z hz ↦ hs z hz (s z) (s.pos hz) le_rfl (c z) le_rfl⟩

/-- **The smallness in [WL] `lem:root-bound` below the stopping coupling.** For a monotone family
of classes with positive production constant at zero, one stopping bound gives
* the condition `2592 M C_{S'} 𝔞_{k+1} ≤ ν` of `eq:kp-condition`;
* the bound `(3/2) C_{S'} ρ_{k+1}` of `cor:production-bound` for the right side of `eq:size-bound`;
* the bound `C_{S'} 𝔞_{k+1}` of `eq:root-bound` for the same quantity;
* the bound `ν / 32` for the same quantity;
* the occurrence condition of `prop:rooted-sums`(iii).

The right side of `eq:size-bound` is taken at the totals `E_α = A ρ_k`, `E_β = C_β ϖ E` and
`E_o = oldRootedTotal K C_{S'} E ρ_k` of `eq:rooted-totals`. The bounds on `ϖ` and on the old sum
`E` are assumed here (the second is expected from `lem:cross-wrapping`(iii)), as is the comparison
`ρ_k ≤ (1 + β₀)^6 ρ_{k+1}` (expected from `eq:rho-ratio`; in the run it is `rho_le_mul_succ`). -/
theorem exists_stoppingCouplingBound_rootBound {Λ A₁ p₀ : ℝ}
    (c : ℝ → DressedRunConstants Λ A₁ p₀) (ν β₀ Cβ K u B d M : ℝ)
    (hc : MonotoneOn c (Set.Ici 0)) (hS₀ : 0 < (c 0).CS')
    (hν : 0 < ν) (hβ₀ : 0 ≤ β₀) (hβ : 0 ≤ Cβ) (hK : 0 ≤ K) (hu : 0 ≤ u) (hd : 0 < d)
    (hA₁ : 0 < A₁) (hp₀ : 0 < p₀) (hM : 1 ≤ M) :
    ∃ s : StoppingCouplingBound, ∀ z : ℝ, 0 ≤ z →
    ∀ (A ĝ ϖ E : ℝ) (g : ℕ → ℝ) (k : ℕ), 0 ≤ A → productionConstant ν β₀ A ≤ (c z).CS' →
      0 < g k → g k ≤ s z → 0 < g (k + 1) → g (k + 1) ≤ s z → 0 < ĝ → ĝ ≤ s z →
      0 ≤ ϖ → ϖ ≤ B / cutoffRadius 1 d ĝ → 0 ≤ E →
      E ≤ ((c z).Cc + 8 * (c z).CS') * (c z).params.rho (g k) →
      (c z).params.rho (g k) ≤ (1 + β₀) ^ 6 * (c z).params.rho (g (k + 1)) →
      2592 * M * (c z).CS' * (c z).params.amplitude g (k + 1) ≤ ν ∧
      6 * Real.exp (2 * ν) / ν * sizeBoundTotal ν (A * (c z).params.rho (g k)) (Cβ * ϖ * E)
          (oldRootedTotal K (c z).CS' E ((c z).params.rho (g k))) ≤
        3 / 2 * (c z).CS' * (c z).params.rho (g (k + 1)) ∧
      6 * Real.exp (2 * ν) / ν * sizeBoundTotal ν (A * (c z).params.rho (g k)) (Cβ * ϖ * E)
          (oldRootedTotal K (c z).CS' E ((c z).params.rho (g k))) ≤
        (c z).CS' * (c z).params.amplitude g (k + 1) ∧
      6 * Real.exp (2 * ν) / ν * sizeBoundTotal ν (A * (c z).params.rho (g k)) (Cβ * ϖ * E)
          (oldRootedTotal K (c z).CS' E ((c z).params.rho (g k))) ≤ ν / 32 ∧
      10368 * u * Real.exp (1 / 60) * (c z).CS' * (c z).params.rho (g k) ≤ ν := by
  obtain ⟨s₁, hs₁⟩ := exists_stoppingCouplingBound_rootedTotals c ν β₀ Cβ K u B d hc hS₀ hν hβ₀
    hβ hK hu hd
  obtain ⟨s₂, hs₂⟩ := exists_stoppingCouplingBound_amplitude c ν M hc hA₁ hp₀ hν (by linarith)
  refine ⟨s₁ ⊓ s₂, fun z hz A ĝ ϖ E g k hA hAS hg hgs hg' hgs' hĝ hĝs hϖ hϖ' hE hE' hratio ↦ ?_⟩
  simp only [StoppingCouplingBound.inf_apply, le_inf_iff] at hgs hgs' hĝs
  obtain ⟨hocc, -, -, hprod⟩ := hs₁ z hz A (g k) ĝ ϖ E _ hA hAS hg hgs.1 hĝ hĝs.1 rfl hϖ hϖ' hE hE'
  have ha := hs₂ z hz g (k + 1) (by simpa using hg) (by simpa using hgs.2) hg' hgs'.2
  have h2 : 2 * (c z).params.rho (g (k + 1)) ≤ (c z).params.amplitude g (k + 1) :=
    le_max_right _ _
  have hP := hprod _ hratio
  have hle := le_mul_amplitude_of_le_three_halves_mul (c z).CS'_nonneg
    ((c z).params.rho_nonneg _) hP h2
  exact ⟨ha, hP, hle, le_div_of_mul_amplitude_le hM
    (mul_nonneg (c z).CS'_nonneg ((c z).params.amplitude_nonneg _ _)) hle ha, hocc⟩

end CoreLean.WilsonLoop

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

variable {N : ℕ} {G : GaugeGroup N} {L : ℕ}
  {PC : ParameterConstants L} (S : PC.TubeSetting)

/-- **The occurrence condition at the bounds of the run** ([WL] `prop:rooted-sums`(iii)). The
condition `10368 u_⋆ e^{1/60} C_{S'} ρ_n ≤ ν` gives the condition on the production bound of
`runBounds`, which is `2 C_{S'} ρ_n`. The former is assumed here; it is the last conclusion of
`exists_stoppingCouplingBound_rootBound` at `u = u_⋆` and `ν = c.ν`, for couplings below the
stopping bound. -/
theorem occurrence_condition_runBounds {Λ : ℝ} (c : DressedRunConstants Λ PC.A₁ PC.p₀)
    (x : ℕ → ℝ) {j₀ : ℕ} (E : Ensemble (S.cubeSystem.cellNum j₀) G) (n : ℕ)
    (h : 10368 * unitConstant Λ * Real.exp (1 / 60) * c.CS' *
      c.params.rho ((S.parameterSystem x).coupling n) ≤ c.ν) (hΛ : 0 < Λ) :
    5184 * unitConstant Λ * Real.exp (1 / 60) * (S.runBounds c x E n).productionBound ≤ c.ν :=
  occurrence_condition_of_le (unitConstant_pos hΛ).le (S.runBounds_productionBound c x E n).le h

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
