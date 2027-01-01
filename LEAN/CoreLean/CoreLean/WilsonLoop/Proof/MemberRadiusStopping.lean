module

public import CoreLean.WilsonLoop.Proof.MemberRadiusRate
public import CoreLean.WilsonLoop.Proof.Parameters

/-!
# The member radius below the stopping bound — [WL] `eq:epsilon-h`, `eq:member-radius`

The radius `ε_H` of `eq:epsilon-h` depends on the representations of the ensemble through
`c'_π = 2 √N c_π`, and has no positive lower bound as `c_π` grows. The test
`b_n ≤ ½ min(ε_H, r_α)` of `prop:marked-size` is therefore a condition on the coupling `γ_q` of the
stopping scale, not on `γ`: with `ε_H = ε(z)` a nonincreasing function of the representation
constant `z`, it holds at every step whose reference coupling is at most a bound `γ_♯(z)`
(`StoppingCouplingBound`). The constant of the rate of `b_n / min(ε_H, r_α)` does not depend on `z`.

## Main statements

* `exists_antitoneOn_pos_mul_le`: a choice of `ε(z)` which meets two conditions of the form of
  `eq:epsilon-h`.
* `exists_forall_stoppingCouplingBound_div_min_stepRadius_le`: a threshold against
  `min(ε(z), 𝖺)` below a bound `γ_♯(z)`, with a constant independent of `z` and of the function `ε`.
* `PreCouplingConstants.exists_forall_stoppingCouplingBound_memberRadius`: the same for `b_n` and
  `min(ε(z), r_α)`, at the steps of the chain runs.
* `PreCouplingConstants.exists_stoppingCouplingBound_memberRadius`: the choice of `ε_H` by
  `eq:epsilon-h` together with these bounds.

## Implementation notes

The bound and the rate are proved once, for `min(1, 𝖺)`, which fixes the constant; for small
couplings `𝖺 ≤ 1`, and the only further condition at `z` is `𝖺 ≤ ε(z)`, which weakens as `z`
decreases. The conclusions hold below every smaller bound `γ_♯`, so they may be combined with other
requirements by `⊓`.

[WL] `sec:assembly` lists the test among the conditions which involve no representation, with `ε_H`
a constant. This holds for a bounded set of representations; in general the test is of the third
kind of that section, an upper bound on `γ_q` (`app:constants`, stage 6).

## References

[WL] `eq:epsilon-h`, `eq:member-radius`, `lem:tensor-members`, `prop:marked-size`,
`eq:vertex-constants`, `sec:assembly`, `app:constants`.
-/

public section

open Filter Set

open scoped Topology

namespace CoreLean.WilsonLoop

/-- **A choice of the radius `ε_H`** ([WL] `eq:epsilon-h`): for `K, c > 0` and `a ≥ 0` there is a
nonincreasing `ε > 0` on `[0, ∞)` with `K ε(z) ≤ c` and `a z ε(z) ≤ 1`. -/
theorem exists_antitoneOn_pos_mul_le {K c a : ℝ} (hK : 0 < K) (hc : 0 < c) (ha : 0 ≤ a) :
    ∃ ε : ℝ → ℝ, AntitoneOn ε (Ici 0) ∧
      ∀ z, 0 ≤ z → 0 < ε z ∧ K * ε z ≤ c ∧ a * z * ε z ≤ 1 := by
  refine ⟨fun z ↦ min (c / K) (1 / (1 + a * z)), fun z hz z' _ hzz' ↦ ?_, fun z hz ↦ ?_⟩
  · have : 0 ≤ a * z := mul_nonneg ha hz
    dsimp only
    gcongr
  · have haz : 0 ≤ a * z := mul_nonneg ha hz
    have hε : 0 < min (c / K) (1 / (1 + a * z)) := by positivity
    refine ⟨hε, (le_div_iff₀' hK).1 (min_le_left _ _), ?_⟩
    calc a * z * min (c / K) (1 / (1 + a * z))
        ≤ (1 + a * z) * min (c / K) (1 / (1 + a * z)) := by gcongr; linarith
      _ ≤ 1 := (le_div_iff₀' (by positivity)).1 (min_le_right _ _)

/-- The radius `½ c_𝖿 min(c₀ g (log g⁻²)^{q₀}, c₁ g (log g⁻²)^{q₁})` of [WL] `eq:step-radius` tends
to zero with the coupling. -/
theorem tendsto_stepRadius_couplingThreshold (cf c₀ c₁ q₀ q₁ : ℝ) :
    Tendsto (fun g ↦ stepRadius cf (couplingThreshold c₀ q₀ g) (couplingThreshold c₁ q₁ g))
      (𝓝[>] 0) (𝓝 0) := by
  simpa [stepRadius] using
    ((tendsto_couplingThreshold c₀ q₀).min (tendsto_couplingThreshold c₁ q₁)).const_mul (cf / 2)

/-- **A threshold against the radius `min(ε(z), 𝖺)` below a bound `γ_♯(z)`** ([WL]
`prop:marked-size`, `app:constants`, stage 6): `eventually_div_min_stepRadius_le` for a radius
`ε(z) > 0` which is nonincreasing in `z ≥ 0`. The constant `B` is chosen before the function `ε`. -/
theorem exists_forall_stoppingCouplingBound_div_min_stepRadius_le {p q₀ q₁ d cf c₀ c₁ b : ℝ}
    (hd : 0 < d) (h₀ : d ≤ q₀ - p) (h₁ : d ≤ q₁ - p) (hcf : 0 < cf) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hb : 0 ≤ b) :
    ∃ B : ℝ, 0 < B ∧ ∀ ε : ℝ → ℝ, AntitoneOn ε (Ici 0) → (∀ z, 0 ≤ z → 0 < ε z) →
      ∃ s : StoppingCouplingBound, ∀ z, 0 ≤ z → ∀ g, 0 < g → g ≤ s z →
        ∀ R : ℝ, R = min (ε z)
            (stepRadius cf (couplingThreshold c₀ q₀ g) (couplingThreshold c₁ q₁ g)) →
          0 < R ∧ couplingThreshold b p g ≤ R / 2 ∧
            couplingThreshold b p g / R ≤ B / cutoffRadius 1 d g := by
  obtain ⟨B, hB, h⟩ := eventually_div_min_stepRadius_le hd h₀ h₁ hcf hc₀ hc₁ hb one_pos
  refine ⟨B, hB, fun ε hε hpos ↦ ?_⟩
  set a : ℝ → ℝ := fun g ↦
    stepRadius cf (couplingThreshold c₀ q₀ g) (couplingThreshold c₁ q₁ g) with ha
  have ha0 : Tendsto a (𝓝[>] 0) (𝓝 0) := tendsto_stepRadius_couplingThreshold cf c₀ c₁ q₀ q₁
  -- the test and the rate for the radius `𝖺` itself, which do not depend on `z`
  have hcommon : ∀ᶠ g in 𝓝[>] (0 : ℝ), 0 < a g ∧ couplingThreshold b p g ≤ a g / 2 ∧
      couplingThreshold b p g / a g ≤ B / cutoffRadius 1 d g := by
    filter_upwards [eventually_nhdsGT_forall_le.1 h, ha0.eventually_le_const one_pos] with g hg hg1
    exact hg _ (min_eq_right hg1).symm
  obtain ⟨s, hs⟩ := StoppingCouplingBound.exists_forall_of_eventually_nhdsGT
    (p := fun z g ↦ a g ≤ ε z ∧ 0 < a g ∧ couplingThreshold b p g ≤ a g / 2 ∧
      couplingThreshold b p g / a g ≤ B / cutoffRadius 1 d g)
    (fun z z' hz hzz' g _ hg ↦ ⟨hg.1.trans (hε hz (hz.trans hzz') hzz'), hg.2⟩)
    (fun z hz ↦ (ha0.eventually_le_const (hpos z hz)).and hcommon)
  refine ⟨s, fun z hz g hg hgs R hR ↦ ?_⟩
  obtain ⟨hle, hbounds⟩ := hs z hz g hg hgs
  rw [hR, min_eq_right hle]
  exact hbounds

namespace PreCouplingConstants

variable {N L : ℕ} [NeZero N] [NeZero L] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **[WL] `b_n ≤ ½ min(ε_H, r_α)` and the rate of `b_n / min(ε_H, r_α)` below a bound `γ_♯`**
(`prop:marked-size`, `cor:production-bound`), for a radius `ε_H = ε(z) > 0` which is nonincreasing
in the representation constant `z ≥ 0`: they hold at every step `n` with `ĝ_n ≤ γ_♯(z)` of every
chain run, for every small `γ`. The constant `B` of the rate is chosen before the function `ε`. -/
theorem exists_forall_stoppingCouplingBound_memberRadius (C : PreCouplingConstants L)
    (hC : C.toConstructionExponents.IsStageZero) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) {Λ : ℝ} (c : DressedLoopConstants Λ)
    {C₂₂ CH r d : ℝ} (hC₂₂ : 0 < C₂₂) (hCH : 0 < CH) (hr : 0 < r) (hd : 0 < d)
    (hdq : d ≤ C.q₀ - C.p₀) :
    ∃ B : ℝ, 0 < B ∧ ∀ ε : ℝ → ℝ, AntitoneOn ε (Ici 0) → (∀ z, 0 ≤ z → 0 < ε z) →
      ∃ s : StoppingCouplingBound, ∀ z, 0 ≤ z → ∀ {γ : ℝ} {hγ : C.IsSmallCoupling γ}
        (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc) (n : ℕ),
        Z.setting.ref n ≤ s z →
          0 < min (ε z) (Z.memberRadius c C₂₂ CH n) ∧
          Z.moveFieldBound r n ≤ min (ε z) (Z.memberRadius c C₂₂ CH n) / 2 ∧
          Z.moveFieldBound r n / min (ε z) (Z.memberRadius c C₂₂ CH n) ≤
            B / cutoffRadius 1 d (Z.setting.ref n) := by
  obtain ⟨B, hB, h⟩ := exists_forall_stoppingCouplingBound_div_min_stepRadius_le hd hdq
    (hdq.trans (sub_le_sub_right hC.q₀_le_q₁ _)) (c.memberRadius_coeff_pos N hC₂₂ hCH)
    C.Cα₀_pos C.Cα₁_pos (O.moveFieldBound_coeff_nonneg L hr C.A₀_pos.le)
  refine ⟨B, hB, fun ε hε hpos ↦ ?_⟩
  obtain ⟨s, hs⟩ := h ε hε hpos
  refine ⟨s, fun z hz γ hγ Z n hn ↦ ?_⟩
  rw [Z.moveFieldBound_eq_couplingThreshold, Z.memberRadius_eq_stepRadius]
  exact hs z hz _ (Z.setting.ref_pos n) hn _ rfl

/-- **The radius `ε_H` and the bound `γ_♯` for all representation constants** ([WL] `eq:epsilon-h`,
`eq:member-radius`, `prop:marked-size`; `app:constants`, stage 6). With the constants of stage 0
there are a nonincreasing radius `ε_H = ε(z)` of the representation constant `z = c_π ≥ 0`, which
meets both conditions of `eq:epsilon-h` with `c'_π = 2 √N z` and `M = L^m`, a constant `B`
independent of `z`, and a bound `γ_♯`, such that `b_n ≤ ½ min(ε_H, r_α)` and
`b_n / min(ε_H, r_α) ≤ B / (log ĝ_n⁻²)^d` at every step `n` with `ĝ_n ≤ γ_♯(z)` of every chain run,
for every small `γ`. For an ensemble `E` take `z = E.repConst`, the largest `c_π`. -/
theorem exists_stoppingCouplingBound_memberRadius (C : PreCouplingConstants L)
    (hC : C.toConstructionExponents.IsStageZero) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) {Λ : ℝ} (c : DressedLoopConstants Λ)
    {C₂₂ CH c₁₂ d : ℝ} (κ₁ : ℝ) (hΛ : 0 < Λ) (hC₂₂ : 0 < C₂₂) (hCH : 0 < CH) (hc₁₂ : 0 < c₁₂)
    (hd : 0 < d) (hdq : d ≤ C.q₀ - C.p₀) :
    ∃ (ε : ℝ → ℝ) (B : ℝ) (s : StoppingCouplingBound),
      0 < B ∧ AntitoneOn ε (Ici 0) ∧ ∀ z : ℝ, 0 ≤ z →
        0 < ε z ∧ Real.exp (112 * κ₁) * ε z ≤ c₁₂ ∧
        4 * Λ * (2 * √(N : ℝ) * z) * (L ^ C.m : ℕ) * max CH (Real.exp κ₁) * ε z ≤ 1 ∧
        ∀ {γ : ℝ} {hγ : C.IsSmallCoupling γ}
          (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc) (n : ℕ),
          Z.setting.ref n ≤ s z →
            0 < min (ε z) (Z.memberRadius c C₂₂ CH n) ∧
            Z.moveFieldBound P.r n ≤ min (ε z) (Z.memberRadius c C₂₂ CH n) / 2 ∧
            Z.moveFieldBound P.r n / min (ε z) (Z.memberRadius c C₂₂ CH n) ≤
              B / cutoffRadius 1 d (Z.setting.ref n) := by
  obtain ⟨ε, hanti, hε⟩ := exists_antitoneOn_pos_mul_le (Real.exp_pos (112 * κ₁)) hc₁₂
    (a := 4 * Λ * (2 * √(N : ℝ)) * (L ^ C.m : ℕ) * max CH (Real.exp κ₁)) (by positivity)
  obtain ⟨B, hB, h⟩ := C.exists_forall_stoppingCouplingBound_memberRadius hC P eMc O Hc c hC₂₂ hCH
    P.isLogRadius.pos hd hdq
  obtain ⟨s, hs⟩ := h ε hanti fun z hz ↦ (hε z hz).1
  refine ⟨ε, B, s, hB, hanti, fun z hz ↦ ⟨(hε z hz).1, (hε z hz).2.1, ?_, hs z hz⟩⟩
  exact (by ring : _ = _).trans_le (hε z hz).2.2

end PreCouplingConstants

end CoreLean.WilsonLoop
