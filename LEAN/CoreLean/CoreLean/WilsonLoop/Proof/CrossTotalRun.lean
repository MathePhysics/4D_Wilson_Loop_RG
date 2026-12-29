module

public import CoreLean.WilsonLoop.Proof.CrossTotal
public import CoreLean.WilsonLoop.Proof.DressedLoopRun

/-!
# The total of the cross species along the run — [WL] `eq:cross-total`, `lem:cross-total`

[WL] `eq:cross-total` puts, for an ensemble `𝒞` and the stopping step `K'`,
`A^×(𝒞) = P_{K'}(𝒞) [10 C_cr 𝔞̄ e^{-ν_× d_×/M} + 10 C^𝐑_cr S^𝐑(ḡ) e^{-ν d_×/(2 u_⋆ M)}]`, with the
least distance `d_× = d_{K'}` of two loops of `𝒞` in units of the scale `K'`, and `A^×(𝒞) = 0`
for a single loop.  `lem:cross-total` bounds by it the groups of the cross species present at
every step `k ≤ K'` of the run, on every labelled term.

This file defines `A^×(𝒞)` for the run of a tube setting and proves `lem:cross-total` for a
dressed loop with the bounds of the run (`ParameterConstants.TubeSetting.runBounds`), from the
lemma for bounds of the form of `eq:cross-bound`
(`DressedLoopForm.IsDressed.tsum_cross_le_of_crossBound_le`).

## Main definitions

* `ParameterConstants.TubeSetting.crossTotal`: the total `A^×(𝒞)` of the cross species.

## Main statements

* `ParameterConstants.TubeSetting.crossBound_runBounds_eq`: the bound `A^×_j` of the run in units
  of the scale `K' ≥ j`: `P_j(𝒞) = L^{K'-j} P_{K'}(𝒞)`, `d_j = L^{K'-j} d_×`.
* `ParameterConstants.TubeSetting.sum_mul_crossBound_runBounds_le_crossTotal`: the sum over the
  steps, `Σ_{j ≤ k} 2^{K'-j+1} A^×_j ≤ A^×(𝒞)`.
* `DressedLoopForm.IsDressed.tsum_cross_le_crossTotal_runBounds`: **[WL] `lem:cross-total`** for
  the bounds of the run, `Σ_W e^{θ(W)} ‖Y_W‖ ≤ A^×(𝒞)`; and
  `DressedLoopForm.IsDressed.tsum_cross_le_crossTotal_runBounds_of_one_le_scale`, under the
  conditions `ν_× a_{K'}/M ≥ 1`, `ν a_{K'}/(2 u_⋆ M) ≥ 1` of the source, which do not depend on
  the ensemble.
* `ParameterConstants.TubeSetting.exists_one_le_mul_pow_stoppingIndex_sub`: these conditions hold
  at the stopping step for `γ_q` small.
* `ParameterConstants.TubeSetting.exists_one_le_div_M_mul_pow_stoppingIndex_sub`: the same for one
  rate, with a bound of `γ_q` which depends on the rate alone.
* `ParameterConstants.TubeSetting.crossTotal_le_of_one_le`: `A^×(𝒞)` is at most its value with the
  least distance `a_{K'}` in the place of `d_×`.

## Implementation notes

* The suprema `𝔞̄ ≥ 𝔞_j` and `S^𝐑(ḡ) ≥ 𝔢̄(g_j)` of the amplitudes of the steps are numbers of the
  statement, with these inequalities at the steps `1 ≤ j ≤ k` as hypotheses.
* [WL] derives the conditions `ν_× d_×/M ≥ 1` and `ν d_×/(2 u_⋆ M) ≥ 1` from
  `d_× ≥ a_{K'} ≥ L³ M R_{K'}` for `γ_q` small.  The lemma is stated with the conditions on `d_×`
  as hypotheses, asked only for an ensemble with two loops or more (`Ensemble.loopDist ≠ ⊤`), and
  with the conditions on `a_{K'}`; the latter are proved for `γ_q` small at the stopping step,
  where `a_{K'} = L^{j_q - q} = L³ M R_{K'-1}` (`eq:stopping-identity-index`).

## References

* [WL] `Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `eq:cross-bound`,
  `eq:cross-total`, `lem:cross-total`.
-/

@[expose] public section

open Finset PiTensorProduct

open scoped Matrix.Norms.L2Operator TensorProduct

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting) {Λ : ℝ}
  (c : DressedRunConstants Λ PC.A₁ PC.p₀) (x : ℕ → ℝ) {j₀ : ℕ}
  (E : Ensemble (S.cubeSystem.cellNum j₀) G)

/-- **The total of the cross species** ([WL] `eq:cross-total`), for the ensemble `𝒞` on the
lattice `𝕋_q` of the order `j₀ = K - q`, the stopping step `K' ≤ j₀` and the suprema `𝔞̄`,
`S^𝐑(ḡ)` of the amplitudes of the steps:
`A^×(𝒞) = P_{K'}(𝒞) [10 C_cr 𝔞̄ e^{-ν_× d_×/M} + 10 C^𝐑_cr S^𝐑(ḡ) e^{-ν d_×/(2 u_⋆ M)}]`, with
the perimeter `P_{K'}(𝒞) = a_{K'} P_q(𝒞)` and the least distance `d_× = a_{K'} d(𝒞)` of two loops
in units of the scale `K'`, `a_{K'} = L^{j₀ - K'}`.  For a single loop the distance is `⊤`
(`Ensemble.loopDist`) and `A^×(𝒞) = 0`. -/
def crossTotal (K' : ℕ) (abar SR : ℝ) : ℝ :=
  E.perimeterSum * (L : ℝ) ^ (j₀ - K') *
    (10 * c.remainder.Ccr * abar *
        expDecay (c.remainder.νx * (L : ℝ) ^ (j₀ - K') / S.cubeSystem.M) E.loopDist +
      10 * c.CRcr * SR *
        expDecay (c.ν * (L : ℝ) ^ (j₀ - K') / (2 * unitConstant Λ * S.cubeSystem.M)) E.loopDist)

variable {S c E} in
/-- `A^×(𝒞) ≥ 0`. -/
theorem crossTotal_nonneg (K' : ℕ) {abar SR : ℝ} (habar : 0 ≤ abar) (hSR : 0 ≤ SR) :
    0 ≤ S.crossTotal c E K' abar SR := by
  have := c.remainder.Ccr_nonneg
  have := c.CRcr_nonneg
  have := expDecay_nonneg (c.remainder.νx * (L : ℝ) ^ (j₀ - K') / S.cubeSystem.M) E.loopDist
  have := expDecay_nonneg (c.ν * (L : ℝ) ^ (j₀ - K') / (2 * unitConstant Λ * S.cubeSystem.M))
    E.loopDist
  unfold crossTotal
  positivity

variable {S c E} in
/-- **For a single loop `A^×(𝒞) = 0`** ([WL], after `eq:cross-total`). -/
theorem crossTotal_of_loopDist_eq_top (h : E.loopDist = ⊤) (K' : ℕ) (abar SR : ℝ) :
    S.crossTotal c E K' abar SR = 0 := by
  simp [crossTotal, h]

variable {S c E} in
/-- **For a single loop the bounds `A^×_j` of the run vanish** ([WL] `eq:cross-bound`: there is
no cross species). -/
theorem crossBound_runBounds_of_loopDist_eq_top (h : E.loopDist = ⊤) (n j : ℕ) :
    (S.runBounds c x E n).crossBound j = 0 := by
  simp [runBounds, DressedRunConstants.crossStepBound, h]

variable {S c E} in
/-- **The bound `A^×_j` of the run in units of the scale `K'`** ([WL], the proof of
`lem:cross-total`: "in units of the scale `j` the lengths of the stopping step are multiplied by
`L^m`, `m = K' - j`, so that `P_j(𝒞) = L^m P_{K'}(𝒞)` and `d_j = L^m d_×`"): for `j ≤ K' ≤ j₀`
and an ensemble whose loops have the least distance `d`,
`A^×_j = P L^m [C_cr 𝔞_j e^{-(ν_×/M) d_× L^m} + 𝟏_𝐑(j) C^𝐑_cr 𝔢̄(g_j) e^{-(ν/(2 u_⋆ M)) d_× L^m}]`
with `P = P_{K'}(𝒞) = P_q(𝒞) L^{j₀-K'}` and `d_× = L^{j₀-K'} d`. -/
theorem crossBound_runBounds_eq {d : ℕ} (hd : E.loopDist = d) {j K' : ℕ} (hj : j ≤ K')
    (hK : K' ≤ j₀) (n : ℕ) :
    (S.runBounds c x E n).crossBound j =
      E.perimeterSum * (L : ℝ) ^ (j₀ - K') * (L : ℝ) ^ (K' - j) *
          (c.remainder.Ccr * c.params.amplitude (S.parameterSystem x).coupling j *
            Real.exp (-(c.remainder.νx / S.cubeSystem.M *
              ((L : ℝ) ^ (j₀ - K') * d * (L : ℝ) ^ (K' - j))))) +
        E.perimeterSum * (L : ℝ) ^ (j₀ - K') * (L : ℝ) ^ (K' - j) *
          ((if PC.IsRStep S.tube.gbar S.K j then 1 else 0) * c.CRcr *
              rAmplitude c.remainder.cstar (2 * PC.p₁ - 14 * PC.r)
                ((S.parameterSystem x).coupling j) *
            Real.exp (-(c.ν / (2 * unitConstant Λ * S.cubeSystem.M) *
              ((L : ℝ) ^ (j₀ - K') * d * (L : ℝ) ^ (K' - j))))) := by
  have hpow : (L : ℝ) ^ (j₀ - j) = (L : ℝ) ^ (j₀ - K') * (L : ℝ) ^ (K' - j) := by
    rw [← pow_add]
    congr 1
    omega
  have e₁ : c.remainder.νx * ((L : ℝ) ^ (j₀ - K') * (L : ℝ) ^ (K' - j)) / S.cubeSystem.M * d =
      c.remainder.νx / S.cubeSystem.M * ((L : ℝ) ^ (j₀ - K') * d * (L : ℝ) ^ (K' - j)) := by
    ring
  have e₂ : c.ν * ((L : ℝ) ^ (j₀ - K') * (L : ℝ) ^ (K' - j)) /
        (2 * unitConstant Λ * S.cubeSystem.M) * d =
      c.ν / (2 * unitConstant Λ * S.cubeSystem.M) *
        ((L : ℝ) ^ (j₀ - K') * d * (L : ℝ) ^ (K' - j)) := by
    ring
  simp only [runBounds, DressedRunConstants.crossStepBound, stepRemainderData, expDecay, hd,
    ENat.natCast_ne_top, ite_false, ENat.toNat_natCast, hpow, e₁, e₂]
  ring

variable {S c E} in
/-- **`A^×(𝒞)` with the least distance `a_{K'}` in the place of `d_×`** ([WL], after
`eq:cross-total`: "`d_× = d_{K'} ≥ a_{K'}`"): two loops of an ensemble are at distance at least
one bond of their lattice, so that
`A^×(𝒞) ≤ P_{K'}(𝒞) [10 C_cr 𝔞̄ e^{-ν_× a_{K'}/M} + 10 C^𝐑_cr S^𝐑(ḡ) e^{-ν a_{K'}/(2 u_⋆ M)}]`.
The right side depends on the ensemble only through its perimeter. -/
theorem crossTotal_le_of_one_le (hΛ : 0 ≤ Λ) (K' : ℕ) {abar SR : ℝ} (habar : 0 ≤ abar)
    (hSR : 0 ≤ SR) :
    S.crossTotal c E K' abar SR ≤ E.perimeterSum * (L : ℝ) ^ (j₀ - K') *
      (10 * c.remainder.Ccr * abar *
          Real.exp (-(c.remainder.νx * (L : ℝ) ^ (j₀ - K') / S.cubeSystem.M)) +
        10 * c.CRcr * SR *
          Real.exp (-(c.ν * (L : ℝ) ^ (j₀ - K') / (2 * unitConstant Λ * S.cubeSystem.M)))) := by
  have hCcr := c.remainder.Ccr_nonneg
  have hCR := c.CRcr_nonneg
  have hνx := c.remainder.νx_pos.le
  have hν := c.ν_pos.le
  have hu : 0 ≤ unitConstant Λ := by unfold unitConstant; positivity
  have hP : 0 ≤ E.perimeterSum * (L : ℝ) ^ (j₀ - K') :=
    mul_nonneg (Nat.cast_nonneg _) (by positivity)
  have h1 := expDecay_anti (r := c.remainder.νx * (L : ℝ) ^ (j₀ - K') / S.cubeSystem.M)
    (by positivity) E.one_le_loopDist
  have h2 := expDecay_anti
    (r := c.ν * (L : ℝ) ^ (j₀ - K') / (2 * unitConstant Λ * S.cubeSystem.M)) (by positivity)
    E.one_le_loopDist
  rw [show ((1 : ℕ∞)) = ((1 : ℕ) : ℕ∞) from rfl, expDecay_natCast, Nat.cast_one, mul_one] at h1 h2
  unfold crossTotal
  gcongr

variable {S c E} in
/-- **The sum of the bounds `A^×_j` of the run over the steps** ([WL], the proof of
`lem:cross-total`: "the left side is at most `Σ_{j ≤ K'} 2^{K'-j+1} A^×_j`", `eq:doubling-sum`):
for `k ≤ K' ≤ j₀`, `L ≥ 3`, amplitudes `𝔞_j ≤ 𝔞̄` and `𝔢̄(g_j) ≤ S^𝐑(ḡ)` at the steps
`1 ≤ j ≤ k`, factors `0 ≤ G_j ≤ 2^{K'-j+1}` and, if `𝒞` has two loops or more, `ν_× d_×/M ≥ 1`
and `ν d_×/(2 u_⋆ M) ≥ 1` for their least distance `d_× = L^{j₀-K'} d(𝒞)` in units of the scale
`K'`, `Σ_{1 ≤ j ≤ k} G_j A^×_j ≤ A^×(𝒞)`. -/
theorem sum_mul_crossBound_runBounds_le_crossTotal (n : ℕ) {k K' : ℕ} (hk : k ≤ K')
    (hK : K' ≤ j₀) (hL : 3 ≤ L) {abar SR : ℝ} (habar : 0 ≤ abar) (hSR : 0 ≤ SR)
    (hα : ∀ j ∈ Icc 1 k, c.params.amplitude (S.parameterSystem x).coupling j ≤ abar)
    (hα' : ∀ j ∈ Icc 1 k, rAmplitude c.remainder.cstar (2 * PC.p₁ - 14 * PC.r)
      ((S.parameterSystem x).coupling j) ≤ SR)
    {g : ℕ → ℝ} (hg0 : ∀ j ∈ Icc 1 k, 0 ≤ g j) (hg : ∀ j ∈ Icc 1 k, g j ≤ 2 ^ (K' - j + 1))
    (h₁ : ∀ m : ℕ, E.loopDist = m →
      1 ≤ c.remainder.νx / S.cubeSystem.M * ((L : ℝ) ^ (j₀ - K') * m))
    (h₂ : ∀ m : ℕ, E.loopDist = m →
      1 ≤ c.ν / (2 * unitConstant Λ * S.cubeSystem.M) * ((L : ℝ) ^ (j₀ - K') * m)) :
    ∑ j ∈ Icc 1 k, g j * (S.runBounds c x E n).crossBound j ≤ S.crossTotal c E K' abar SR := by
  rcases eq_or_ne E.loopDist ⊤ with hd | hd
  · rw [crossTotal_of_loopDist_eq_top hd]
    exact (sum_eq_zero fun j _ ↦ by
      rw [crossBound_runBounds_of_loopDist_eq_top x hd, mul_zero]).le
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hd
  have hm' : E.loopDist = m := hm.symm
  have hCcr := c.remainder.Ccr_nonneg
  have hCR := c.CRcr_nonneg
  have hx : (0 : ℝ) < (L : ℝ) ^ (j₀ - K') * m := by
    refine lt_of_le_of_ne (by positivity) fun h0 ↦ ?_
    have := h₁ m hm'
    rw [← h0, mul_zero] at this
    linarith
  have hind : ∀ j, (0 : ℝ) ≤ (if PC.IsRStep S.tube.gbar S.K j then 1 else 0) ∧
      ((if PC.IsRStep S.tube.gbar S.K j then 1 else 0) : ℝ) ≤ 1 := fun j ↦ by
    split_ifs <;> norm_num
  have key := (S.runBounds c x E n).sum_crossGrowth_mul_crossBound_le hk (L := (L : ℝ))
    (x := (L : ℝ) ^ (j₀ - K') * m) (c₁ := c.remainder.νx / S.cubeSystem.M)
    (c₂ := c.ν / (2 * unitConstant Λ * S.cubeSystem.M))
    (P := E.perimeterSum * (L : ℝ) ^ (j₀ - K')) (abar := c.remainder.Ccr * abar)
    (abar' := c.CRcr * SR) hx (by exact_mod_cast hL) (h₁ m hm') (h₂ m hm')
    (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (mul_nonneg hCcr habar)
    (mul_nonneg hCR hSR)
    (α := fun j ↦ c.remainder.Ccr * c.params.amplitude (S.parameterSystem x).coupling j)
    (α' := fun j ↦ (if PC.IsRStep S.tube.gbar S.K j then 1 else 0) * c.CRcr *
      rAmplitude c.remainder.cstar (2 * PC.p₁ - 14 * PC.r) ((S.parameterSystem x).coupling j))
    (fun j _ ↦ mul_nonneg hCcr (c.params.amplitude_nonneg _ j))
    (fun j hj ↦ mul_le_mul_of_nonneg_left (hα j hj) hCcr)
    (fun j _ ↦ mul_nonneg (mul_nonneg (hind j).1 hCR) (rAmplitude_nonneg _ _ _))
    (fun j hj ↦ by
      rw [mul_assoc]
      exact (mul_le_of_le_one_left (mul_nonneg hCR (rAmplitude_nonneg _ _ _)) (hind j).2).trans
        (mul_le_mul_of_nonneg_left (hα' j hj) hCR))
    hg0 hg
    (fun j hj ↦ (crossBound_runBounds_eq x hm' ((mem_Icc.1 hj).2.trans hk) hK n).le)
  refine key.trans (le_of_eq ?_)
  have e₁ : c.remainder.νx / S.cubeSystem.M * ((L : ℝ) ^ (j₀ - K') * m) =
      c.remainder.νx * (L : ℝ) ^ (j₀ - K') / S.cubeSystem.M * m := by ring
  have e₂ : c.ν / (2 * unitConstant Λ * S.cubeSystem.M) * ((L : ℝ) ^ (j₀ - K') * m) =
      c.ν * (L : ℝ) ^ (j₀ - K') / (2 * unitConstant Λ * S.cubeSystem.M) * m := by ring
  simp only [crossTotal, hm', expDecay_natCast, e₁, e₂]
  ring

variable {S c E} in
/-- **The conditions of [WL] `lem:cross-total` on the distance from those on the scale**: two
loops of an ensemble are at distance at least one bond of their lattice (`d_× ≥ a_{K'}`), so that
`r a_{K'} ≥ 1` gives `r d_× ≥ 1`. -/
theorem one_le_mul_pow_mul_loopDist {r : ℝ} {K' : ℕ} (h : 1 ≤ r * (L : ℝ) ^ (j₀ - K')) {m : ℕ}
    (hm : E.loopDist = m) : 1 ≤ r * ((L : ℝ) ^ (j₀ - K') * m) := by
  have h1 : (1 : ℝ) ≤ m := by
    have := E.one_le_loopDist
    rw [hm] at this
    exact_mod_cast this
  have h0 : 0 ≤ r * (L : ℝ) ^ (j₀ - K') := zero_le_one.trans h
  calc (1 : ℝ) ≤ r * (L : ℝ) ^ (j₀ - K') := h
    _ ≤ r * (L : ℝ) ^ (j₀ - K') * m := le_mul_of_one_le_right h0 h1
    _ = r * ((L : ℝ) ^ (j₀ - K') * m) := mul_assoc _ _ _

/-- **`r a_{K'}/M ≥ 1` at the stopping step for `γ_q` small** ([WL], the proofs of
`cor:remainder-sum` and of `lem:cross-total`: "`γ_q` small, because `d_× ≥ a_{K'} ≥ L³ M R_{K'}` and
`R_{K'} ≥ (log γ_q⁻²)²`").  For every rate `r > 0` there is `γ₀ > 0` such that, for all constants of
the construction, every tube setting and every level `q` whose stopping index `j_q` is below the
cutoff and whose stopping coupling satisfies `γ_q ≤ γ₀` (`Tube.stoppingCouplingInvSq`), the scale
`a_{K'} = L^{j_q - q}` of the stopping step `K' = K - j_q` on the lattice of the order `K - q`
satisfies `r a_{K'}/M ≥ 1`.

The number `γ₀ = e^{-1/(2r)}` depends on `r` alone: it can be chosen before the bound `γ` of the
couplings and enter the bound `γ_♯` of the stopping couplings.

The proof uses `a_{K'} = L³ M R_{K'-1}` (`eq:stopping-identity-index`) and
`R_{K'-1} ≥ (log ĝ_{K'-1}⁻²)^r ≥ log γ_q⁻²`, as `ĝ_{K'-1}⁻² ≥ γ_q⁻²` and `r ≥ 1`. -/
theorem exists_one_le_div_M_mul_pow_stoppingIndex_sub {r : ℝ} (hr : 0 < r) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting) (q : ℕ),
      (PC.stoppingDataOf S.tube).stoppingIndex S.tube.gbar q < S.K →
      γ₀ ^ (-2 : ℤ) ≤ S.tube.stoppingCouplingInvSq
        ((PC.stoppingDataOf S.tube).stoppingIndex S.tube.gbar q) →
      1 ≤ r / S.cubeSystem.M *
        (L : ℝ) ^ ((PC.stoppingDataOf S.tube).stoppingIndex S.tube.gbar q - q) := by
  refine ⟨Real.exp (-(1 / r / 2)), Real.exp_pos _, fun {L PC} S q hq hγ ↦ ?_⟩
  set jq := (PC.stoppingDataOf S.tube).stoppingIndex S.tube.gbar q with hjq
  -- the cube size `R_{K'-1}` is at least `1 / r`
  have hR : 1 / r ≤ (S.cubeSystem.R (S.K - jq - 1) : ℝ) := by
    refine le_trans ?_ (S.log_ref_le_R _)
    rw [S.ref_zpow, show S.K - (S.K - jq - 1) = jq + 1 by omega]
    have e : Real.exp (-(1 / r / 2)) ^ (-2 : ℤ) = Real.exp (1 / r) := by
      rw [zpow_neg, zpow_ofNat, ← Real.exp_nat_mul, ← Real.exp_neg]
      congr 1
      push_cast
      ring
    rw [e] at hγ
    exact (Real.le_log_iff_exp_le (S.tube.upper_pos _)).2
      (hγ.trans ((S.tube.lower_le_upper jq).trans (S.tube.upper_mono (Nat.le_succ jq))))
  have hM : (0 : ℝ) < S.cubeSystem.M := by
    exact_mod_cast pow_pos S.cubeSystem.L_pos _
  have hL1 : (1 : ℝ) ≤ (L : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast PC.stoppingData.one_lt_L.le)
  have hpow : (L : ℝ) ^ (jq - q) = (L : ℝ) ^ 3 * S.cubeSystem.M *
      S.cubeSystem.R (S.K - jq - 1) := by
    exact_mod_cast S.pow_stoppingIndex_sub_eq q hq
  have e : r / S.cubeSystem.M * (L : ℝ) ^ (jq - q) =
      (L : ℝ) ^ 3 * (S.cubeSystem.R (S.K - jq - 1) * r) := by
    rw [hpow]
    field_simp
  rw [e]
  exact one_le_mul_of_one_le_of_one_le hL1 ((div_le_iff₀ hr).1 hR)

/-- **`ν_× a_{K'}/M ≥ 1` and `ν a_{K'}/(2 u_⋆ M) ≥ 1` for `γ_q` small** ([WL], the proofs of
`cor:remainder-sum` and of `lem:cross-total`: "`cx ≥ ν_× a_{K'}/M ≥ 1`" and
"`cx ≥ ν a_{K'}/(2 u_⋆ M) ≥ ν L³ R_{K'}/(2 u_⋆) ≥ 1` for `γ_q` small, because
`d_× ≥ a_{K'} ≥ L³ M R_{K'}` and `R_{K'} ≥ (log γ_q⁻²)²`").  For the constants of the dressed
loops there is `γ₀ > 0` such that, for every tube setting and every level `q` whose stopping
index `j_q` is below the cutoff and whose stopping coupling satisfies `γ_q ≤ γ₀`
(`Tube.stoppingCouplingInvSq`), both conditions hold for the scale `a_{K'} = L^{j_q - q}` of the
stopping step `K' = K - j_q` on the lattice of the order `K - q`.  The conditions do not involve
the ensemble.

The two conditions are `exists_one_le_div_M_mul_pow_stoppingIndex_sub` at the rates `ν_×` and
`ν/(2 u_⋆)`. -/
theorem exists_one_le_mul_pow_stoppingIndex_sub (PC : ParameterConstants L) {Λ : ℝ}
    (hΛ : 0 < Λ) (c : DressedRunConstants Λ PC.A₁ PC.p₀) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ (S : PC.TubeSetting) (q : ℕ),
      (PC.stoppingDataOf S.tube).stoppingIndex S.tube.gbar q < S.K →
      γ₀ ^ (-2 : ℤ) ≤ S.tube.stoppingCouplingInvSq
        ((PC.stoppingDataOf S.tube).stoppingIndex S.tube.gbar q) →
      1 ≤ c.remainder.νx / S.cubeSystem.M *
          (L : ℝ) ^ ((PC.stoppingDataOf S.tube).stoppingIndex S.tube.gbar q - q) ∧
        1 ≤ c.ν / (2 * unitConstant Λ * S.cubeSystem.M) *
          (L : ℝ) ^ ((PC.stoppingDataOf S.tube).stoppingIndex S.tube.gbar q - q) := by
  have hν := c.ν_pos
  have hu := unitConstant_pos hΛ
  obtain ⟨γ₁, h₁, hγ₁⟩ := exists_one_le_div_M_mul_pow_stoppingIndex_sub c.remainder.νx_pos
  obtain ⟨γ₂, h₂, hγ₂⟩ := exists_one_le_div_M_mul_pow_stoppingIndex_sub
    (r := c.ν / (2 * unitConstant Λ)) (by positivity)
  have h0 := lt_min h₁ h₂
  have anti : ∀ {a : ℝ}, min γ₁ γ₂ ≤ a → a ^ (-2 : ℤ) ≤ min γ₁ γ₂ ^ (-2 : ℤ) := fun {a} ha ↦ by
    rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
    gcongr
  refine ⟨min γ₁ γ₂, h0, fun S q hq hγ ↦
    ⟨hγ₁ S q hq ((anti (min_le_left _ _)).trans hγ), ?_⟩⟩
  have h := hγ₂ S q hq ((anti (min_le_right _ _)).trans hγ)
  rwa [div_div] at h

end ParameterConstants.TubeSetting

namespace DressedLoopForm.IsDressed

variable {L : ℕ} {PC : ParameterConstants L} {S : PC.TubeSetting} {Λ Λ' : ℝ}
  {c : DressedRunConstants Λ PC.A₁ PC.p₀} {x : ℕ → ℝ} {j₀ : ℕ}
  {E : Ensemble (S.cubeSystem.cellNum j₀) G}
  {C : CubeSystem} {k : ℕ} {t : CoreTerm C G k} {κ : Type*} [DecidableEq κ] [Fintype κ]
  {d : κ → ℕ} {π : ∀ c, UnitaryRep G (d c)} {γ : κ → List (Bond C.size)}
  {F : DressedLoopForm t γ (d := d)} {c' : DressedLoopConstants Λ'} {a : ℂ} {hG : G.LieInput}

/-- **[WL] `lem:cross-total`** (The Total of the Cross Species) for the bounds of the run.  Let
`F` be a dressed loop of the class on a term of the step `k` with the bounds of the run for the
ensemble `𝒞` on the lattice of the order `j₀` at a step `n ≤ K'` (the step `k` of the term, in
the run), let `k ≤ K' ≤ j₀`, `L ≥ 3`, let the amplitudes of
the steps `1 ≤ j ≤ k` satisfy `𝔞_j ≤ 𝔞̄` and `𝔢̄(g_j) ≤ S^𝐑(ḡ)`, and, if `𝒞` has two loops or
more, let `ν_× d_×/M ≥ 1` and `ν d_×/(2 u_⋆ M) ≥ 1` for their least distance
`d_× = L^{j₀-K'} d(𝒞)` in units of the scale `K'`.  Then at every field of the support of the
term the groups of the cross species satisfy `Σ_W e^{θ(W)} ‖Y_W‖ ≤ A^×(𝒞)`
(`ParameterConstants.TubeSetting.crossTotal`). -/
theorem tsum_cross_le_crossTotal_runBounds {n : ℕ}
    (h : F.IsDressed π c' (S.runBounds c x E n) a hG) {y : t.Field} (hy : t.integrand y ≠ 0)
    {K' : ℕ} (hk : k ≤ K') (hn : n ≤ K') (hK : K' ≤ j₀) (hL : 3 ≤ L) {abar SR : ℝ}
    (habar : 0 ≤ abar) (hSR : 0 ≤ SR)
    (hα : ∀ j ∈ Icc 1 k, c.params.amplitude (S.parameterSystem x).coupling j ≤ abar)
    (hα' : ∀ j ∈ Icc 1 k, rAmplitude c.remainder.cstar (2 * PC.p₁ - 14 * PC.r)
      ((S.parameterSystem x).coupling j) ≤ SR)
    (h₁ : ∀ m : ℕ, E.loopDist = m →
      1 ≤ c.remainder.νx / S.cubeSystem.M * ((L : ℝ) ^ (j₀ - K') * m))
    (h₂ : ∀ m : ℕ, E.loopDist = m →
      1 ≤ c.ν / (2 * unitConstant Λ * S.cubeSystem.M) * ((L : ℝ) ^ (j₀ - K') * m)) :
    ∑' W, {W | F.IsCrossSpecies W}.indicator
      (fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG y W‖) W ≤
        S.crossTotal c E K' abar SR :=
  (h.summable_and_tsum_cross_le hy).2.trans
    (ParameterConstants.TubeSetting.sum_mul_crossBound_runBounds_le_crossTotal x n hk hK hL
      habar hSR hα hα' (fun j _ ↦ by simp [ParameterConstants.TubeSetting.runBounds])
      (fun j _ ↦ by
        simp only [ParameterConstants.TubeSetting.runBounds]
        exact pow_le_pow_right₀ (by norm_num) (by omega)) h₁ h₂)

/-- **[WL] `lem:cross-total`** for the bounds of the run, under the conditions of the source on
the scale of the stopping step: `ν_× a_{K'}/M ≥ 1` and `ν a_{K'}/(2 u_⋆ M) ≥ 1`, with
`a_{K'} = L^{j₀-K'}`, which do not depend on the ensemble and hold for `γ_q` small
(`ParameterConstants.TubeSetting.exists_one_le_mul_pow_stoppingIndex_sub`). -/
theorem tsum_cross_le_crossTotal_runBounds_of_one_le_scale {n : ℕ}
    (h : F.IsDressed π c' (S.runBounds c x E n) a hG) {y : t.Field} (hy : t.integrand y ≠ 0)
    {K' : ℕ} (hk : k ≤ K') (hn : n ≤ K') (hK : K' ≤ j₀) (hL : 3 ≤ L) {abar SR : ℝ}
    (habar : 0 ≤ abar) (hSR : 0 ≤ SR)
    (hα : ∀ j ∈ Icc 1 k, c.params.amplitude (S.parameterSystem x).coupling j ≤ abar)
    (hα' : ∀ j ∈ Icc 1 k, rAmplitude c.remainder.cstar (2 * PC.p₁ - 14 * PC.r)
      ((S.parameterSystem x).coupling j) ≤ SR)
    (h₁ : 1 ≤ c.remainder.νx / S.cubeSystem.M * (L : ℝ) ^ (j₀ - K'))
    (h₂ : 1 ≤ c.ν / (2 * unitConstant Λ * S.cubeSystem.M) * (L : ℝ) ^ (j₀ - K')) :
    ∑' W, {W | F.IsCrossSpecies W}.indicator
      (fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG y W‖) W ≤
        S.crossTotal c E K' abar SR :=
  h.tsum_cross_le_crossTotal_runBounds hy hk hn hK hL habar hSR hα hα'
    (fun _ hm ↦ ParameterConstants.TubeSetting.one_le_mul_pow_mul_loopDist h₁ hm)
    (fun _ hm ↦ ParameterConstants.TubeSetting.one_le_mul_pow_mul_loopDist h₂ hm)

end DressedLoopForm.IsDressed

end CoreLean.WilsonLoop
