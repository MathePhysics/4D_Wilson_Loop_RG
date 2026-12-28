module

public import CoreLean.WilsonLoop.Proof.BackgroundStopping
public import CoreLean.WilsonLoop.Proof.InsertionTotalRate
public import CoreLean.WilsonLoop.Proof.SmallLoopHolonomy

/-!
# The leading words at the stopping step

[WL], the proof of `prop:nonvanishing`: on the support of the term `ℓ₀` of the stopping step
`K' = K - j_q` the plaquettes of the background are nearly flat, so that for loops of small diameter
`lem:flat-holonomy` gives `|∏ᵢ f^{(i)}_{K'} - 1| ≤ ∑ᵢ y(Cᵢ)`, with
`y(C) = 3.18 c_π c_h (1 + 2κ_s) B₃ P_{K'}(C)² ε_{K'}` (`eq:flat-loop-constant`).  Here

`|∏ᵢ f^{(i)}_{K'} - 1| ≤ ∑ᵢ c_{πᵢ} B ḡ (1 + log ḡ⁻²)^m P_q(Cᵢ)²`

with a number `B` which depends on the constants of the construction and the exponent
`m = 2r + p₀ + r_F + 1` (`PreCouplingConstants.leadingWordExponent`), which does not depend on `γ`.
This is the bound of the leading words of `StoppingTerms.LeadingWordBound`, with the rate `h_y(ḡ)`
of `eq:nonvanishing-quantities`.

## Main statements

* `ParameterConstants.ChainRunSetting.TermField.norm_leadingWord_sub_one_le`: the bound
  `∑ᵢ y(Cᵢ)` at every step `n`, with `y(C) = 1.06 c_π (3/2) c_h K_b ε̄_n P_n(C)²`.
* `ParameterConstants.ChainRunSetting.exists_norm_leadingWord_sub_one_stoppingIndex_le`: the bound
  at the stopping step against `ḡ`.

## Implementation notes

* **The bound of the plaquettes of the background.**  On a chain run the plaquettes are at most
  `K_b ε̄_n (a₀/a_n)²` in the Hilbert–Schmidt norm (Core `prop:history-regular`(ii),
  `TermField.plaq_backgroundConfig_le`), with the threshold `ε̄_n = (log ĝ_n⁻²) δ̄_n` of the
  cascade, where [WL] has `2 (1 + 2κ_s) B₃ ε_n` from Core `lem:old-tests`(ii).  The number `ε̄_n` is
  larger than `ε_n` by the power `r_F + 1` of `log ĝ_n⁻²`.  In both cases `y(C)` is `ḡ` times a
  power of the logarithm.
* **The other bound of the leading words.**  [WL] `lem:stopping-sizes`(ii) has the smaller bound
  `(3/5) h̄(C)²`, a constant times `ḡ² P_{K'}(C)⁴ T_ng`, but on the event `𝒱` of small action only.
  The bound here is that of `prop:nonvanishing`, which holds on the whole support of `ℓ₀`.

## References

* [WL] `prop:nonvanishing`, `eq:flat-loop-constant`, `eq:nonvanishing-quantities`,
  `lem:flat-holonomy`, `cor:background-stopping`, `lem:tube-cubes`.
* Core, `prop:history-regular`(ii), `lem:old-tests`(ii), `lem:norms`(i).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting) {j₀ : ℕ}
  (hj : j₀ ≤ S.mT + S.k) (E : Ensemble (S.cubeSystem.cellNum j₀) G)

/-- **The leading words of the loops of an ensemble at a field of the fine lattice** are the
observable of the ensemble at the field ([WL] `eq:ensemble-observable`). -/
theorem leadingWord_loopPath_eq_observable (U : GField G S.cubeSystem.size) :
    U.leadingWord (fun c ↦ E.loops[c].2.toUnitaryRep) (S.loopPath hj E) =
      E.observable (L ^ j₀) (U.cast (S.pow_mul_cellNum_eq_size hj).symm) := by
  rw [← Ensemble.leadingWord_refinePath, ← GField.leadingWord_cast _ (S.pow_mul_cellNum_eq_size hj),
    GField.cast_cast, GField.cast_rfl]
  rfl

/-- **The leading words of loops of small diameter in a nearly flat field** ([WL], the proof of
`prop:nonvanishing`), in the units of the step `n ≤ j₀`: if the plaquettes of the field `U` of the
fine lattice are at most `e L^{-2n}` in the Hilbert–Schmidt norm, then
`|∏ᵢ f^{(i)} - 1| ≤ ∑ᵢ 1.06 c_{πᵢ} (3/2) c_h e P_n(Cᵢ)²`, `P_n(C) = L^{j₀ - n} P(C)`, `c_h = √N`,
for loops of small diameter with `(3/2) c_h e P_n(Cᵢ)² ≤ min (1/10, r_G)`. -/
theorem norm_leadingWord_loopPath_sub_one_le {rG : ℝ} (hG : G.IsLogRadius rG)
    (hE : E.SmallDiameter) {U : GField G S.cubeSystem.size} {e : ℝ} {n : ℕ} (hn : n ≤ j₀)
    (hU : ∀ p : Site S.cubeSystem.size × Fin 4 × Fin 4, p.2.1 ≠ p.2.2 →
      (plaqDev U p : ℝ) ≤ e / ((L : ℝ) ^ n) ^ 2)
    (hs : ∀ p ∈ E.loops, 3 / 2 * (√N * e) * ((L : ℝ) ^ (j₀ - n) * p.1.perimeter) ^ 2 ≤
      min (1 / 10) rG) :
    ‖U.leadingWord (fun c ↦ E.loops[c].2.toUnitaryRep) (S.loopPath hj E) - 1‖ ≤
      (E.loops.map fun p ↦ 1.06 * p.2.repConst *
        (3 / 2 * (√N * e) * ((L : ℝ) ^ (j₀ - n) * p.1.perimeter) ^ 2)).sum := by
  have hL : 0 < L := S.cubeSystem.L_pos
  have hLR : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hsize := S.pow_mul_cellNum_eq_size hj
  have : NeZero (L ^ j₀ * S.cubeSystem.cellNum j₀) := ⟨hsize ▸ NeZero.ne _⟩
  -- the square of the number of the bonds on the fine lattice against the units of the step
  have hP (P : ℕ) : 3 / 2 * (((L ^ j₀ : ℕ) : ℝ) * P) ^ 2 * (√N * (e / ((L : ℝ) ^ n) ^ 2)) =
      3 / 2 * (√N * e) * ((L : ℝ) ^ (j₀ - n) * P) ^ 2 := by
    rw [Nat.cast_pow, ← pow_sub_mul_pow (L : ℝ) hn]
    field_simp
  rw [S.leadingWord_loopPath_eq_observable hj E U]
  refine (E.norm_observable_sub_one_le_of_smallDiameter (pow_pos hL j₀) hG hE
    (plaqBound_of_plaqDev_le fun p hp ↦ ?_) fun p hp ↦ (hP _).trans_le (hs p hp)).trans_eq ?_
  · rw [plaqDev_cast]
    exact hU _ hp
  · simp only [hP]

end ParameterConstants.TubeSetting

namespace PreCouplingConstants

variable {L : ℕ} (C : PreCouplingConstants L)

/-- **The exponent `2r + (p₀ + r_F + 1)`** of the logarithm in the bound of the leading words at the
stopping step: `2r` from the square of the scale `a_{K'}`, `p₀ + r_F + 1` from the thresholds of the
backgrounds. -/
def leadingWordExponent : ℝ := 2 * C.r + C.backgroundExponent

end PreCouplingConstants

/-- **The square of the scale of the stopping step against the thresholds of the backgrounds**
([WL], the proof of `prop:nonvanishing`: `ε_{K'} P_{K'}(C)²` is `ĝ_{K'}` times a power of
`log ĝ_{K'}⁻²`, and `ĝ_{K'} ≤ ḡ`): for the constants of the construction with the conditions of
stage 0 there is `B ≥ 0` with `ε̄_{K'} (a_{K'})² ≤ B ḡ (1 + log ḡ⁻²)^m`, `a_{K'} = L^{j_q - q}`,
on every tube setting and at every level `q` with `j_q < K` and `K' = K - j_q ≤ k`. -/
theorem ParameterConstants.TubeSetting.exists_cascadeBackgroundThreshold_mul_sq_le {L : ℕ}
    {PC : ParameterConstants L} (hPC : PC.toConstructionExponents.IsStageZero) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (S : PC.TubeSetting) {q K' : ℕ},
      (PC.stoppingDataOf S.tube).stoppingIndex S.tube.gbar q < S.K →
      K' = S.K - (PC.stoppingDataOf S.tube).stoppingIndex S.tube.gbar q → K' ≤ S.k →
      PC.admissibleConstants.cascadeBackgroundThreshold L S.ref K' *
          ((L : ℝ) ^ ((PC.stoppingDataOf S.tube).stoppingIndex S.tube.gbar q - q)) ^ 2 ≤
        B * (S.tube.gbar * (1 + Real.log (S.tube.gbar ^ (-2 : ℤ))) ^ PC.leadingWordExponent) := by
  have hL : 1 ≤ L := le_trans (by norm_num) PC.three_le_L
  have hp := backgroundExponent_nonneg hPC
  have hC : 0 ≤ PC.admissibleConstants.cascadeCoeff L * PC.A₀ :=
    mul_nonneg (zero_le_one.trans (PC.admissibleConstants.one_le_cascadeCoeff hL)) PC.A₀_pos.le
  obtain ⟨A, hA0, hA⟩ := Real.exists_mul_one_add_log_rpow_le (p := PC.leadingWordExponent)
    (by unfold PreCouplingConstants.leadingWordExponent; positivity) 1
  set D : ℝ := 2 ^ PC.r * L ^ 4 * L ^ PC.m
  refine ⟨PC.admissibleConstants.cascadeCoeff L * PC.A₀ * D ^ 2 * A, by positivity,
    fun S q K' hq hK' hk ↦ ?_⟩
  subst hK'
  have ha := S.pow_stoppingIndex_sub_le hq hk
  set K' := S.K - (PC.stoppingDataOf S.tube).stoppingIndex S.tube.gbar q
  have hu := S.ref_pos K'
  have hl := S.two_le_log_ref K'
  have hA := hA _ _ hu (S.ref_lt_one K').le S.tube.gbar_pos S.gbar_lt_one.le
    (by rw [one_mul]; exact S.tube.ref_le_gbar _)
  have hε : PC.admissibleConstants.cascadeBackgroundThreshold L S.ref K' =
      PC.admissibleConstants.cascadeCoeff L * PC.A₀ * S.ref K' *
        Real.log (S.ref K' ^ (-2 : ℤ)) ^ PC.backgroundExponent :=
    AdmissibleConstants.cascadeBackgroundThreshold_eq_couplingThreshold hu (S.ref_lt_one K')
  rw [hε]
  set l := Real.log (S.ref K' ^ (-2 : ℤ))
  have hpow : l ^ PC.backgroundExponent * (l ^ PC.r) ^ 2 ≤ (1 + l) ^ PC.leadingWordExponent := by
    have e : l ^ PC.leadingWordExponent = l ^ PC.backgroundExponent * (l ^ PC.r) ^ 2 := by
      rw [PreCouplingConstants.leadingWordExponent, Real.rpow_add (by linarith), mul_comm 2,
        Real.rpow_mul (by linarith), Real.rpow_natCast, Real.rpow_two, mul_comm]
    rw [← e]
    exact Real.rpow_le_rpow (by linarith) (by linarith)
      (by unfold PreCouplingConstants.leadingWordExponent; positivity)
  calc _ ≤ PC.admissibleConstants.cascadeCoeff L * PC.A₀ * S.ref K' *
        l ^ PC.backgroundExponent * (D * l ^ PC.r) ^ 2 := by gcongr
    _ = PC.admissibleConstants.cascadeCoeff L * PC.A₀ * D ^ 2 *
        (S.ref K' * (l ^ PC.backgroundExponent * (l ^ PC.r) ^ 2)) := by ring
    _ ≤ PC.admissibleConstants.cascadeCoeff L * PC.A₀ * D ^ 2 *
        (A * (S.tube.gbar * (1 + Real.log (S.tube.gbar ^ (-2 : ℤ))) ^
          PC.leadingWordExponent)) := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ hA) (by positivity)
        exact mul_le_mul_of_nonneg_left hpow hu.le
    _ = _ := by ring

namespace ParameterConstants.ChainRunSetting

variable [CompactSpace G.carrier] [NeZero N] {L : ℕ} {PC : ParameterConstants L}
  {P : ZeroCouplingSetting G L} {eMc : ℕ} {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants}

/-- **The leading words on a term without large-field regions** ([WL], the proof of
`prop:nonvanishing`, `eq:flat-loop-constant`), on a chain run: at a field of the support of a term
of the step `n ≤ j₀` without large-field regions, for an ensemble `𝒞` of loops of small diameter on
the lattice of the order `j₀`,

`|∏ᵢ f^{(i)}_n - 1| ≤ ∑ᵢ 1.06 c_{πᵢ} (3/2) c_h K_b ε̄_n P_n(Cᵢ)²`, `P_n(C) = L^{j₀ - n} P(C)`,

if `(3/2) c_h K_b ε̄_n P_n(Cᵢ)² ≤ min (1/10, r_G)` for every loop, with `c_h = √N`.  [WL] has
`2 (1 + 2κ_s) B₃ ε_n` in the place of `K_b ε̄_n`:
`y(C) = 1.06 · 3 c_π c_h (1 + 2κ_s) B₃ ε_n P_n(C)²`. -/
theorem TermField.norm_leadingWord_sub_one_le {Z : PC.ChainRunSetting G P eMc O Hc}
    (z : Z.TermField) (hZ : z.term.label.NoLargeFields) {j₀ : ℕ} (hn : z.n ≤ j₀)
    (hj : j₀ ≤ Z.setting.mT + Z.setting.k) {E : Ensemble (Z.setting.cubeSystem.cellNum j₀) G}
    (hE : E.SmallDiameter)
    (hs : ∀ p ∈ E.loops, 3 / 2 * (√N * (Hc.Kb P.K.B₃ *
        PC.admissibleConstants.cascadeBackgroundThreshold L Z.setting.ref z.n)) *
      ((L : ℝ) ^ (j₀ - z.n) * p.1.perimeter) ^ 2 ≤ min (1 / 10) P.r) :
    ‖z.term.leadingWord (fun c ↦ E.loops[c].2.toUnitaryRep) (Z.setting.loopPath hj E) z.y - 1‖ ≤
      (E.loops.map fun p ↦ 1.06 * p.2.repConst * (3 / 2 * (√N * (Hc.Kb P.K.B₃ *
        PC.admissibleConstants.cascadeBackgroundThreshold L Z.setting.ref z.n)) *
          ((L : ℝ) ^ (j₀ - z.n) * p.1.perimeter) ^ 2)).sum := by
  refine Z.setting.norm_leadingWord_loopPath_sub_one_le hj E P.isLogRadius hE hn
    (fun p hp ↦ ?_) hs
  have hB₃ : Z.runData.c.minimiser.B₃ = P.K.B₃ := Z.hasPreCouplingNumbers.B₃_eq
  rw [← hB₃]
  exact (le_div_iff₀' (pow_pos (pow_pos (Nat.cast_pos.2 Z.setting.cubeSystem.L_pos) _) _)).2
    (z.layerPlaquettesLE.plaqDev_le_of_noLargeFields hZ p.1 hp)

/-- **The leading words on `ℓ₀` at the stopping step, against `ḡ`** ([WL], the proof of
`prop:nonvanishing`, with the rate `h_y` of `eq:nonvanishing-quantities`).  For the constants of the
construction with the conditions of stage 0 and the numbers `P`, `O`, `Hc` of the runs there is
`B ≥ 0` such that on every chain run, at a field of the support of a term of the stopping step
`K' = K - j_q` without large-field regions, for every ensemble `𝒞` on `𝕋_q` of loops of small
diameter with `B ḡ (1 + log ḡ⁻²)^m P_q(Cᵢ)² ≤ min (1/10, r_G)`,

`|∏ᵢ f^{(i)}_{K'} - 1| ≤ ∑ᵢ c_{πᵢ} B ḡ (1 + log ḡ⁻²)^m P_q(Cᵢ)²`.

The number `B` depends on the constants at `γ`, the exponent `m`
(`PreCouplingConstants.leadingWordExponent`) does not.  No condition on `γ_q` is needed. -/
theorem exists_norm_leadingWord_sub_one_stoppingIndex_le
    (hPC : PC.toConstructionExponents.IsStageZero) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (Z : PC.ChainRunSetting G P eMc O Hc) {q : ℕ},
      (PC.stoppingDataOf Z.setting.tube).stoppingIndex Z.setting.tube.gbar q < Z.setting.K →
      ∀ z : Z.TermField, z.n = Z.setting.K -
        (PC.stoppingDataOf Z.setting.tube).stoppingIndex Z.setting.tube.gbar q →
      z.term.label.NoLargeFields →
      ∀ (hj : Z.setting.K - q ≤ Z.setting.mT + Z.setting.k)
        {E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G}, E.SmallDiameter →
      (∀ p ∈ E.loops, B * (Z.setting.tube.gbar * (1 + Real.log (Z.setting.tube.gbar ^ (-2 : ℤ))) ^
        PC.leadingWordExponent) * (p.1.perimeter : ℝ) ^ 2 ≤ min (1 / 10) P.r) →
      ‖z.term.leadingWord (fun c ↦ E.loops[c].2.toUnitaryRep) (Z.setting.loopPath hj E) z.y - 1‖ ≤
        (E.loops.map fun p ↦ p.2.repConst * (B * (Z.setting.tube.gbar *
          (1 + Real.log (Z.setting.tube.gbar ^ (-2 : ℤ))) ^ PC.leadingWordExponent)) *
            (p.1.perimeter : ℝ) ^ 2).sum := by
  obtain ⟨B, hB0, hB⟩ := TubeSetting.exists_cascadeBackgroundThreshold_mul_sq_le hPC
  set H : ℝ := 3 / 2 * (√N * |Hc.Kb P.K.B₃|)
  refine ⟨1.06 * (H * B), by positivity, fun Z q hq z hz hZ hj E hE hs ↦ ?_⟩
  have hjq : q ≤ (PC.stoppingDataOf Z.setting.tube).stoppingIndex Z.setting.tube.gbar q :=
    StoppingData.level_le_stoppingIndex Z.setting.tube.gbar_pos Z.setting.gbar_lt_one.le q
  have hB := hB Z.setting hq hz z.n_le
  rw [show (PC.stoppingDataOf Z.setting.tube).stoppingIndex Z.setting.tube.gbar q - q =
    Z.setting.K - q - z.n by omega] at hB
  have hε := PC.admissibleConstants.cascadeBackgroundThreshold_pos
    (le_trans (by norm_num) PC.three_le_L) (Z.setting.ref_pos z.n) (Z.setting.ref_lt_one z.n)
  have hu : 0 ≤ Z.setting.tube.gbar * (1 + Real.log (Z.setting.tube.gbar ^ (-2 : ℤ))) ^
      PC.leadingWordExponent := by
    have := Z.setting.tube.gbar_pos
    have := Real.log_zpow_neg_two_nonneg this Z.setting.gbar_lt_one.le
    positivity
  set u := Z.setting.tube.gbar * (1 + Real.log (Z.setting.tube.gbar ^ (-2 : ℤ))) ^
    PC.leadingWordExponent
  set ε := PC.admissibleConstants.cascadeBackgroundThreshold L Z.setting.ref z.n
  have key (p : ℕ) : 3 / 2 * (√N * (Hc.Kb P.K.B₃ * ε)) *
      ((L : ℝ) ^ (Z.setting.K - q - z.n) * p) ^ 2 ≤ H * B * u * (p : ℝ) ^ 2 := by
    calc _ ≤ 3 / 2 * (√N * (|Hc.Kb P.K.B₃| * ε)) *
          ((L : ℝ) ^ (Z.setting.K - q - z.n) * p) ^ 2 := by
          gcongr
          exact le_abs_self _
      _ = H * (ε * ((L : ℝ) ^ (Z.setting.K - q - z.n)) ^ 2) * (p : ℝ) ^ 2 := by ring
      _ ≤ H * (B * u) * (p : ℝ) ^ 2 := by gcongr
      _ = _ := by ring
  have hH : 0 ≤ H * B := by positivity
  refine (z.norm_leadingWord_sub_one_le hZ (by omega) hj hE fun p hp ↦
    (key _).trans (le_trans ?_ (hs p hp))).trans (List.sum_le_sum fun p _ ↦ ?_)
  · exact (le_mul_of_one_le_left (a := 1.06) (by positivity) (by norm_num)).trans_eq (by ring)
  · have := p.2.repConst_nonneg
    exact (mul_le_mul_of_nonneg_left (key _) (by positivity)).trans_eq (by ring)

end ParameterConstants.ChainRunSetting

end CoreLean.WilsonLoop
