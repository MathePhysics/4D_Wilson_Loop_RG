module

public import CoreLean.WilsonLoop.Proof.FluctKernelDecay
public import CoreLean.WilsonLoop.Proof.FlowCoefficientDifference

/-!
# The coefficients of the flow at small coupling and the margin of two runs

The coefficient `β_{k+1}(h) + β^c_{k+1}(h)` of every history tends to the coefficient `b_{k+1}` at
zero coupling as `γ → 0`, uniformly in the tube, the step and the history. So the inverse squared
couplings of the runs with the targets `(K, g)` and `(K + 1, g)` at the same physical scale have
quotients as close to one as we want, for small `γ`.

## Main statements

* `Tube.IsHistory.gamma_zpow_add_bLow_mul_le`: the inverse squares of a history grow linearly.
* `ZeroCouplingSetting.eventually_abs_flowCoeff_sub_zeroCouplingCoeff_le` is the explicit error of
  [WL] `prop:coefficients`(i), with a constant chosen before `γ`.
* `ZeroCouplingSetting.WLConstruction.abs_invSq_succ_sub_le_of_abs_flowCoeff_sub_le` bounds the
  difference of the inverse squares of two adjacent runs when the coefficients of both are near one
  bounded sequence.
* `ZeroCouplingSetting.WLConstruction.eventually_abs_invSq_div_sub_one_le` is the margin: the
  relative difference is at most any prescribed `D₀ > 0`, for small `γ`.

## Implementation notes

The constants `T` of the terms are fixed before `γ`, as in [WL] `app:constants` (stages 4 and 6).
The second part of the error is `C₉ C_δ E^c_0 γ^{κ₀ - 4}`, which is small only for a `γ` depending
on `T`.

`lem:shared-parameters`(iii) bounds the difference by the width of the window of the tube. That
width grows like `(b' - b) (K - n)`, where `b' - b` is fixed before `γ`, so it gives a quotient
bounded away from zero and infinity, and not one near one.

## References

* [WL] `eq:beta-definition`, `eq:beta-split`, `prop:coefficients`(i), `def:tube`,
  `eq:coupling-differences`, `lem:shared-parameters`.
* Supplement `prop:two-run-step`.
-/

public section

noncomputable section

open Filter Finset
open scoped Topology

namespace CoreLean.WilsonLoop

/-- On a history of a tube the inverse squares grow at least linearly with the distance from the
unit scale, with numbers of the tube class only: `γ⁻² + b_* (K - j) ≤ x_j` ([WL] `def:tube`,
`eq:tube-couplings`, `eq:tube-class`). -/
theorem Tube.IsHistory.gamma_zpow_add_bLow_mul_le {𝔠 : TubeClass} {T : Tube 𝔠} {K k : ℕ}
    {x : ℕ → ℝ} (h : T.IsHistory K k x) {j : ℕ} (hj : j ≤ k) :
    𝔠.γ ^ (-2 : ℤ) + 𝔠.bLow * ((K : ℝ) - j) ≤ x j := by
  refine le_trans ?_ (h.lower_le j hj)
  have hjK : j ≤ K := hj.trans h.le_cutoff
  have hb := mul_le_mul_of_nonneg_right T.bLow_le (Nat.cast_nonneg (α := ℝ) (K - j))
  rw [Tube.lower, ← Nat.cast_sub hjK]
  linarith [T.gamma_le_t_sub]

namespace ZeroCouplingSetting

open ConstructionConstants

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ} [NeZero L]

/-- **[WL] `prop:coefficients`(i)**: on every history of every tube, the coefficient
`β_{k+1}(h) + β^c_{k+1}(h)` differs from the coefficient `b_{k+1}` at zero coupling by at most
`δ'(γ) = B A₀ γ (log γ⁻²)^{p₀} + C₉ C_δ E^c_0 γ^{κ₀ - 4}`. The constant `B` is chosen before `γ`,
and depends neither on the constants `T` of the terms nor on the coefficient `β^c`. For fixed `T`
the error tends to `0` with `γ` (`TermConstants.tendsto_couplingThreshold_add_Ec`). The properties
of `β^c` are assumed in `IsCollectedCoeff`. -/
theorem eventually_abs_flowCoeff_sub_zeroCouplingCoeff_le [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in wlRegime G L, ∀ C : PreCouplingConstants L, 1 / 2 < C.p₀ →
      ∃ B : ℝ, ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ) (PC : ParameterConstants L),
        PC = C.toParameterConstants γ hγ →
        ∀ (T : TermConstants) (βc : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ), PC.IsCollectedCoeff T βc →
        ∀ (K : ℕ) (g : ℝ) (hg : 0 < g) (hle : g ≤ PC.γ₀) (k : ℕ), k < K →
          ∀ x ∈ (tube hg hle).histories K k,
            |PC.flowCoeff P βc (tube hg hle) K k x - zeroCouplingCoeff P k| ≤
              B * couplingThreshold C.A₀ C.p₀ γ + T.C₉ * T.Cδ * T.Ec γ := by
  filter_upwards [eventually_hasHistoryFluctBound_of_isSimple hsimple,
    (eventually_abs_flowCoeff_sub_le_of_fluctMoment_bound hsimple).filter_mono
      (wlRegime_le_regime G L)] with P hfluct hcoeff
  intro C hp₀
  obtain ⟨B, hB⟩ := hfluct C hp₀
  refine ⟨B, ?_⟩
  filter_upwards [hB, hcoeff C hp₀] with γ hb hc
  intro hγ PC hPC T βc hβc K g hg hle k hk x hx
  subst PC
  exact hc hγ _ rfl T βc hβc K g hg hle k hk x hx B (hb hγ K g hg hle k hk x hx)

namespace WLConstruction

/-- [WL] `eq:coupling-differences` with both families of coefficients near one sequence `b`: the
parts `b` of the sum over the steps telescope. If `|b_i| ≤ C_b` and the coefficients of the runs
with the targets `(K, g)` and `(K + 1, g)` are within `η` of `b`, each on its own history, then the
inverse squares at the same physical scale differ by at most `2 C_b + 2 η (K - n)`. -/
theorem abs_invSq_succ_sub_le_of_abs_flowCoeff_sub_le {P : ZeroCouplingSetting G L}
    {T : TermConstants} (w : P.WLConstruction T) {g : ℝ} (hg : 0 < g)
    (hle : g ≤ w.rg.constants.γ₀) {b : ℕ → ℝ} {Cb η : ℝ} (hb : ∀ i, |b i| ≤ Cb) {n K : ℕ}
    (hn : n ≤ K)
    (hA : ∀ i < K, |w.flowCoeff hg hle K i (w.rg.invSq K g) - b i| ≤ η)
    (hB : ∀ i < K + 1, |w.flowCoeff hg hle (K + 1) i (w.rg.invSq (K + 1) g) - b i| ≤ η) :
    |w.rg.invSq (K + 1) g (n + 1) - w.rg.invSq K g n| ≤ 2 * Cb + 2 * η * ((K : ℝ) - n) := by
  have htel : ∑ i ∈ Ioc n K, (b i - b (i - 1)) = b K - b n := by
    rw [← Ico_add_one_add_one_eq_Ioc, ← sum_Ico_add' (fun i ↦ b i - b (i - 1))]
    simpa using sum_Ico_sub b hn
  have herr : |∑ i ∈ Ioc n K, ((w.flowCoeff hg hle (K + 1) i (w.rg.invSq (K + 1) g) - b i) -
      (w.flowCoeff hg hle K (i - 1) (w.rg.invSq K g) - b (i - 1)))| ≤
      2 * η * ((K : ℝ) - n) := by
    calc
      _ ≤ ∑ _i ∈ Ioc n K, 2 * η := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi ↦ ?_)
        have hi' := mem_Ioc.mp hi
        refine (abs_sub _ _).trans ?_
        rw [two_mul]
        exact add_le_add (hB i (by omega)) (hA (i - 1) (by omega))
      _ = _ := by
        rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub hn, mul_comm]
  have hsplit : w.rg.invSq (K + 1) g (n + 1) - w.rg.invSq K g n = (b K - b n) +
      ∑ i ∈ Ioc n K, ((w.flowCoeff hg hle (K + 1) i (w.rg.invSq (K + 1) g) - b i) -
        (w.flowCoeff hg hle K (i - 1) (w.rg.invSq K g) - b (i - 1))) := by
    rw [w.invSq_succ_sub_eq_sum_flowCoeff_sub hg hle hn, ← htel, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ herr)
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (hb K) (hb n))

/-- **The relative coupling differences of adjacent cutoffs are small** (a consequence of [WL]
`prop:coefficients`(i); the margin in the proof of Supplement `prop:two-run-step`). For every margin
`D₀ > 0` and every small `γ`, the inverse squares `x^A = x(K, g)` and `x^B = x(K + 1, g)` of every
construction with the constants `C` and `T` satisfy `|x^B_{n+1} / x^A_n - 1| ≤ D₀` at every shared
scale `n < K`. The bound on `γ` depends on `T`, `C` and `D₀`, and not on the construction, the
target or the scale.

The difference `x^B_{n+1} - x^A_n` is at most `2 C_b + 2 δ'(γ) (K - n)`, with the bound `C_b` of the
coefficients at zero coupling (`exists_abs_zeroCouplingCoeff_le`), and
`x^A_n ≥ γ⁻² + b (K - n)` on the tube (`def:tube`). -/
theorem eventually_abs_invSq_div_sub_one_le [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in wlRegime G L, ∀ (T : TermConstants) (C : PreCouplingConstants L), 1 / 2 < C.p₀ →
      ∀ D₀ > (0 : ℝ), ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (w : P.WLConstruction T)
        {eMc : ℕ} {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants},
        w.HasConstants C eMc O Hc γ →
        ∀ {g : ℝ} (_ : 0 < g) (_ : g ≤ w.rg.constants.γ₀) (K n : ℕ), n < K →
          |w.rg.invSq (K + 1) g (n + 1) / w.rg.invSq K g n - 1| ≤ D₀ := by
  filter_upwards [eventually_abs_flowCoeff_sub_zeroCouplingCoeff_le hsimple,
    (exists_abs_zeroCouplingCoeff_le hsimple).filter_mono (wlRegime_le_regime G L)]
    with P hcoeff ⟨Cb, _, hCb⟩
  intro T C hp₀ D₀ hD₀
  obtain ⟨B, hB⟩ := hcoeff C hp₀
  -- The error of the coefficients against the slope of the tube, and `2 C_b` against `γ⁻²`.
  have herror := (T.tendsto_couplingThreshold_add_Ec B C.A₀ C.p₀).eventually_le_const
    (half_pos (mul_pos hD₀ C.bLow_pos))
  have hlarge : ∀ᶠ γ in 𝓝[>] (0 : ℝ), 2 * Cb / D₀ ≤ γ ^ (-2 : ℤ) :=
    (((tendsto_zpow_atTop_atTop (α := ℝ) two_pos).comp tendsto_inv_nhdsGT_zero).congr fun γ ↦ by
      simp only [Function.comp_apply, inv_zpow']).eventually_ge_atTop _
  filter_upwards [hB, herror, hlarge] with γ hβ hη hγD
  intro w eMc O Hc hw g hg hle K n hn
  obtain ⟨hγ, hPC⟩ := hw.exists_PC_eq
  have hcoeff' (M i : ℕ) (hi : i < M) :=
    hβ hγ w.PC hPC T w.βc w.isWLConstruction.isCollectedCoeff M g hg (w.le_γ₀ hle) i hi
      (w.rg.invSq M g) ((w.isWLConstruction.isHistory g hg (w.le_γ₀ hle) M).mono hi.le)
  have hdiff := w.abs_invSq_succ_sub_le_of_abs_flowCoeff_sub_le hg hle hCb hn.le
    (hcoeff' K) (hcoeff' (K + 1))
  have hist := w.isWLConstruction.isHistory g hg (w.le_γ₀ hle) K
  have hx : 0 < w.rg.invSq K g n := hist.pos hn.le
  have hlow : γ ^ (-2 : ℤ) + C.bLow * ((K : ℝ) - n) ≤ w.rg.invSq K g n := by
    have h := hist.gamma_zpow_add_bLow_mul_le hn.le
    rw [hPC] at h
    exact h
  have hKn : (0 : ℝ) ≤ (K : ℝ) - n := sub_nonneg.mpr (Nat.cast_le.mpr hn.le)
  rw [div_sub_one hx.ne', abs_div, abs_of_pos hx, div_le_iff₀ hx]
  rw [div_le_iff₀' hD₀] at hγD
  calc
    _ ≤ _ := hdiff
    _ ≤ D₀ * γ ^ (-2 : ℤ) + D₀ * C.bLow * ((K : ℝ) - n) :=
      add_le_add hγD (mul_le_mul_of_nonneg_right (by linarith) hKn)
    _ = D₀ * (γ ^ (-2 : ℤ) + C.bLow * ((K : ℝ) - n)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow hD₀.le

end WLConstruction

end ZeroCouplingSetting

end CoreLean.WilsonLoop

end
