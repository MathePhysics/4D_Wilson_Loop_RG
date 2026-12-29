module

public import CoreLean.WilsonLoop.Core.OldTests

/-!
# The numbers of the old tests for a small constant `c₈`
-/


@[expose] public section

open Filter (atBot eventually_le_atBot)

open scoped Topology

open Finset

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

variable {N : ℕ}


namespace CubeTestParams

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (P : CubeTestParams C G)

/-- **The plaquette test at the scale `0` is at most `t`** exactly when every plaquette of the fine
lattice with its corners in `□^∼` is, read on `T^{(0)}` (`plaquetteTest_zero`). -/
theorem plaquetteTest_zero_le_iff {hj : 0 ≤ C.k} (c : (C.s 0 hj).Idx)
    (V : GField G (C.cellNum 0)) {t : ℝ≥0∞} :
    P.plaquetteTest 0 hj c V ≤ t ↔ ∀ (x : Site C.size) (μ ν : Fin 4), μ < ν →
      plaqCorners x μ ν ⊆ cubeSupport C 0 hj c 1 →
        (plaqDev V (x.cast C.cellNum_zero.symm, μ, ν) : ℝ≥0∞) ≤ t := by
  rw [plaquetteTest_zero, plaqTest, ENNReal.coe_finset_sup, Finset.sup_le_iff]
  refine ⟨fun h x μ ν hμν hx ↦ ?_, fun h ⟨x, μ, ν⟩ hp ↦ ?_⟩
  · have := h (x, μ, ν) (mem_plaquettesIn.2 ⟨hμν, hx⟩)
    rw [plaqDev_cast] at this
    rwa [Site.cast_eq_natCast_val]
  · obtain ⟨hμν, hx⟩ := mem_plaquettesIn.1 hp
    rw [plaqDev_cast]
    dsimp only
    rw [← Site.cast_eq_natCast_val C.cellNum_zero.symm]
    exact h x μ ν hμν hx

end CubeTestParams


namespace OldTestsConstants

variable (O : OldTestsConstants)

/-- **The order of the numbers of `lem:old-tests`**: `O' ≤ O` if `O'` has a smaller `c₈`, a smaller
rate `δ₂` and a larger `C₁₂`.  The hypotheses of the lemma are then stronger at `O'` and its
conclusion weaker (`HistoryTests.OldTestsNumbers.mono`, `OldTestsConstants.Holds.mono`), so that
numbers of the lemma stay numbers of the lemma when they decrease
(`MinimiserConstants.IsOldTestsConstants.mono`). -/
instance : PartialOrder OldTestsConstants where
  le O' O := O'.c₈ ≤ O.c₈ ∧ O'.δ₂ ≤ O.δ₂ ∧ O.C₁₂ ≤ O'.C₁₂
  le_refl O := ⟨le_rfl, le_rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h'.2.2.trans h.2.2⟩
  le_antisymm a b h h' := by
    obtain ⟨c, d, e, _, _, _⟩ := a
    obtain ⟨c', d', e', _, _, _⟩ := b
    obtain rfl : c = c' := le_antisymm h.1 h'.1
    obtain rfl : d = d' := le_antisymm h'.2.2 h.2.2
    obtain rfl : e = e' := le_antisymm h.2.1 h'.2.1
    rfl

variable {O}

/-- There are numbers `c₈ > 0`, `C₁₂ ≥ 0` and `δ₂ > 0`. -/
instance : Inhabited OldTestsConstants :=
  ⟨{ c₈ := 1, C₁₂ := 0, δ₂ := 1, c₈_pos := one_pos, C₁₂_nonneg := le_rfl, δ₂_pos := one_pos }⟩

/-! ### The choice of small numbers -/

/-- **Small numbers at any rate** (Core, the proof of `lem:old-tests`: "`c₈` is taken so small and
`C₁₂` so large that the inequalities which are used hold"): the filter of the numbers with a small
`c₈ > 0` and a large `C₁₂`, whatever their rate `δ₂`.  The rate is not chosen in the proof of the
lemma: it is that of `thm:background-field`, and a bound on it is the filter `atSmallLE`. -/
def atSmall : Filter OldTestsConstants :=
  Filter.comap c₈ (𝓝[>] 0) ⊓ Filter.comap C₁₂ Filter.atTop

/-- At small numbers `c₈` tends to `0` from above. -/
theorem tendsto_c₈_atSmall : Filter.Tendsto c₈ atSmall (𝓝[>] 0) :=
  Filter.tendsto_comap.mono_left inf_le_left

/-- At small numbers `C₁₂` tends to infinity. -/
theorem tendsto_C₁₂_atSmall : Filter.Tendsto C₁₂ atSmall Filter.atTop :=
  Filter.tendsto_comap.mono_left inf_le_right

/-- **"`c₈` is taken so small that `a c₈ ≤ b`"**, for `b > 0`: this holds at all small numbers.
With `eventually_le_C₁₂` it is how the numbers of the lemma are chosen: each of the finitely many
inequalities which are used holds at all small numbers, and they are combined by
`filter_upwards`. -/
theorem eventually_mul_c₈_le (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ O : OldTestsConstants in atSmall, a * O.c₈ ≤ b := by
  have ha : 0 < |a| + 1 := by positivity
  filter_upwards [tendsto_c₈_atSmall.eventually (eventually_nhdsWithin_of_eventually_nhds
    (eventually_le_nhds (div_pos hb ha)))] with O hO
  have := (le_div_iff₀' ha).1 hO
  nlinarith [le_abs_self a, O.c₈_pos]

/-- **"`C₁₂` is taken so large that `c ≤ C₁₂`"**: this holds at all small numbers. -/
theorem eventually_le_C₁₂ (c : ℝ) : ∀ᶠ O : OldTestsConstants in atSmall, c ≤ O.C₁₂ :=
  tendsto_C₁₂_atSmall.eventually (Filter.eventually_ge_atTop c)

instance : atSmall.NeBot := by
  let f : ℕ → OldTestsConstants := fun k ↦
    { c₈ := 1 / ((k : ℝ) + 1), C₁₂ := k, δ₂ := 1, c₈_pos := by positivity,
      C₁₂_nonneg := Nat.cast_nonneg k, δ₂_pos := one_pos }
  have h : Filter.Tendsto f Filter.atTop atSmall :=
    Filter.tendsto_inf.2 ⟨Filter.tendsto_comap_iff.2 (tendsto_nhdsWithin_iff.2
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun k ↦ (f k).c₈_pos⟩),
      Filter.tendsto_comap_iff.2 tendsto_natCast_atTop_atTop⟩
  exact h.neBot

/-! ### Small numbers at a bounded rate -/

/-- **Small numbers with a rate at most `δ`** (Core, the proof of `lem:old-tests`, whose rate is
that of `thm:background-field`): the numbers with a small `c₈ > 0`, a large `C₁₂` and a rate
`δ₂ ≤ δ`.  The parts of the lemma which read the rate hold at all such numbers, for the rate `δ` of
numbers of `prop:comparison`; a statement at them is a statement at all small numbers with the
hypothesis `δ₂ ≤ δ` (`eventually_atSmallLE_iff`). -/
def atSmallLE (δ : ℝ) : Filter OldTestsConstants :=
  atSmall ⊓ Filter.principal {O | O.δ₂ ≤ δ}

/-- A statement holds at all small numbers with a rate at most `δ` if and only if it holds at all
small numbers whose rate is at most `δ`. -/
theorem eventually_atSmallLE_iff {δ : ℝ} {p : OldTestsConstants → Prop} :
    (∀ᶠ O in atSmallLE δ, p O) ↔ ∀ᶠ O in atSmall, O.δ₂ ≤ δ → p O :=
  Filter.eventually_inf_principal

/-! ### The factor of the tails at smaller numbers -/

/-- **The factor `C₁₂ e^{-¼ δ₂ M₂ R_j}` is larger at smaller numbers.** -/
theorem tailBound_le_of_le {O' : OldTestsConstants} (h : O' ≤ O) (C : CubeSystem) (j : ℕ) :
    O.tailBound C j ≤ O'.tailBound C j := by
  refine mul_le_mul h.2.2 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le O'.C₁₂_nonneg
  have hMR : (0 : ℝ) ≤ C.M₂ * C.R j := by positivity
  rw [mul_assoc, mul_assoc]
  exact div_le_div_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_right h.2.1 hMR))
    zero_le_four

/-- The bound `C₁₂ e^{-¼ δ₂ M₂ R_j} ε̂` of `lem:old-tests` is larger at smaller numbers (for
`ε̂ < 0` both sides are `0`). -/
theorem ofReal_tailBound_mul_le_of_le {O' : OldTestsConstants} (h : O' ≤ O) (C : CubeSystem)
    (j : ℕ) (ε : ℝ) :
    ENNReal.ofReal (O.tailBound C j * ε) ≤ ENNReal.ofReal (O'.tailBound C j * ε) := by
  rcases le_total 0 ε with hε | hε
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (tailBound_le_of_le h C j) hε)
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (O.tailBound_nonneg C j) hε)]
    exact zero_le

end OldTestsConstants


namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (H : HistoryTests C G)
  (O : OldTestsConstants)

variable {H O}

omit [CompactSpace G.carrier] in
/-- Under the hypotheses on the numbers, `ε_{n+1}` does not vanish: `0 < ε_n ≤ 2 ε_{n+1}`. -/
theorem OldTestsNumbers.ε_succ_ne_zero {n : ℕ} (h : H.OldTestsNumbers O n) :
    H.ε (n + 1) ≠ 0 := by
  intro h0
  have := h.ε_le_two_mul_succ
  rw [h0, mul_zero, nonpos_iff_eq_zero] at this
  exact h.ε_pos.ne' this

omit [CompactSpace G.carrier] in
/-- `2 ε_n ≤ c₈`, in `ℝ`. -/
theorem OldTestsNumbers.two_mul_toReal_ε_le {n : ℕ} (h : H.OldTestsNumbers O n) :
    2 * (H.ε n).toReal ≤ O.c₈ := by
  have h := ENNReal.toReal_le_of_le_ofReal O.c₈_pos.le h.two_mul_ε_le
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h

omit [CompactSpace G.carrier] in
/-- `ε_{n+1} ≤ 2 ε_n`, in `ℝ`. -/
theorem OldTestsNumbers.toReal_ε_succ_le {n : ℕ} (h : H.OldTestsNumbers O n) :
    (H.ε (n + 1)).toReal ≤ 2 * (H.ε n).toReal := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top h.ε_ne_top) h.ε_succ_le
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h

omit [CompactSpace G.carrier] in
/-- **The hypotheses on the numbers are weaker at larger numbers**: they hold at `O` if they hold
at numbers `O' ≤ O`, with a smaller `c₈`, a smaller rate `δ₂` and a larger `C₁₂`. -/
theorem OldTestsNumbers.mono {O' : OldTestsConstants} {n : ℕ} (h : H.OldTestsNumbers O' n)
    (hle : O' ≤ O) : H.OldTestsNumbers O n :=
  { h with
    ϑ_le := h.ϑ_le.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hle.1) _)
    two_mul_ε_le := h.two_mul_ε_le.trans (ENNReal.ofReal_le_ofReal hle.1)
    tailBound_mul_le := (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (OldTestsConstants.tailBound_le_of_le hle C (n + 1))) _).trans h.tailBound_mul_le }

section Mono

variable {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
  {hLR : 27 < 8 * C.L * C.R (n + 1)} {Vn : GField G (C.cellNum n)} {V : Data G C.toScales}
  {eM₁ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k} {R₂ : ℕ}
  {W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂} {ε : ℝ} {O' : OldTestsConstants}

omit [CompactSpace G.carrier] in
/-- **The hypotheses on the parameters are weaker at larger numbers** (`OldTestsNumbers.mono`). -/
theorem OldTestsParams.mono (h : H.OldTestsParams O' ℓ σ hLR W ε) (hle : O' ≤ O) :
    H.OldTestsParams O ℓ σ hLR W ε :=
  { h with
    le_c₈ := h.le_c₈.trans hle.1
    tailBound_mul_le :=
      (OldTestsConstants.ofReal_tailBound_mul_le_of_le hle C (n + 1) ε).trans h.tailBound_mul_le }

/-- The hypothesis on the data is weaker at larger numbers (`OldTestsParams.mono`). -/
theorem OldTestsRegular.mono (h : H.OldTestsRegular O' ℓ σ hLR Vn V W ε) (hle : O' ≤ O) :
    H.OldTestsRegular O ℓ σ hLR Vn V W ε :=
  ⟨h.toOldTestsParams.mono hle, h.isRegularData⟩

/-- The regularity of the new data is weaker at larger numbers (`OldTestsParams.mono`). -/
theorem OldTestsNewRegular.mono (h : H.OldTestsNewRegular O' ℓ σ hLR Vn V W ε) (hle : O' ≤ O) :
    H.OldTestsNewRegular O ℓ σ hLR Vn V W ε :=
  ⟨h.toOldTestsParams.mono hle, h.isRegularData⟩

end Mono

variable (H)

variable (O)

variable {H O}

section OldTestsParams

variable {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
  {hLR : 27 < 8 * C.L * C.R (n + 1)} {Vn : GField G (C.cellNum n)} {V : Data G C.toScales}
  {eM₁ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k} {R₂ : ℕ}
  {W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂} {ε : ℝ}

end OldTestsParams

variable (H)

/-! ### The objects of the conclusion -/

variable (O)

variable {H O}

section LocalisedBackgroundHyp

variable {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
  {hLR : 27 < 8 * C.L * C.R (n + 1)} {Vn : GField G (C.cellNum n)} {V : Data G C.toScales} {eM₁ : ℕ}
  {heM₁ : eM₁ ≤ C.mT + C.k} {R₂ : ℕ} {W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂} {ε : ℝ}

end LocalisedBackgroundHyp

end HistoryTests

end WilsonLoop

end CoreLean
