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
* `DressedLoopForm.IsDressed.tsum_cross_le_crossTotal_runBounds`: **[WL] `lem:cross-total`** for
  the bounds of the run, `Σ_W e^{θ(W)} ‖Y_W‖ ≤ A^×(𝒞)`.

## Implementation notes

* The suprema `𝔞̄ ≥ 𝔞_j` and `S^𝐑(ḡ) ≥ 𝔢̄(g_j)` of the amplitudes of the steps are numbers of the
  statement, with these inequalities at the steps `1 ≤ j ≤ k` as hypotheses.
* [WL] derives the conditions `ν_× d_×/M ≥ 1` and `ν d_×/(2 u_⋆ M) ≥ 1` from
  `d_× ≥ a_{K'} ≥ L³ M R_{K'}` for `γ_q` small; here they are hypotheses, asked only for an
  ensemble with two loops or more (`Ensemble.loopDist ≠ ⊤`).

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
        S.crossTotal c E K' abar SR := by
  rcases eq_or_ne E.loopDist ⊤ with hd | hd
  · rw [ParameterConstants.TubeSetting.crossTotal_of_loopDist_eq_top hd]
    refine (h.summable_and_tsum_cross_le hy).2.trans (le_of_eq ?_)
    exact sum_eq_zero fun j _ ↦ by
      rw [ParameterConstants.TubeSetting.crossBound_runBounds_of_loopDist_eq_top x hd, mul_zero]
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
  have key := h.tsum_cross_le_of_crossBound_le hy hk (L := (L : ℝ)) (x := (L : ℝ) ^ (j₀ - K') * m)
    (c₁ := c.remainder.νx / S.cubeSystem.M)
    (c₂ := c.ν / (2 * unitConstant Λ * S.cubeSystem.M))
    (P := E.perimeterSum * (L : ℝ) ^ (j₀ - K')) (abar := c.remainder.Ccr * abar)
    (abar' := c.CRcr * SR) hx (by exact_mod_cast hL) (h₁ m hm') (h₂ m hm') (by positivity)
    (mul_nonneg hCcr habar) (mul_nonneg hCR hSR)
    (α := fun j ↦ c.remainder.Ccr *
      min (c.params.amplitude (S.parameterSystem x).coupling j) abar)
    (α' := fun j ↦ (if PC.IsRStep S.tube.gbar S.K j then 1 else 0) * c.CRcr *
      min (rAmplitude c.remainder.cstar (2 * PC.p₁ - 14 * PC.r)
        ((S.parameterSystem x).coupling j)) SR)
    (fun j _ ↦ mul_nonneg hCcr (le_min (c.params.amplitude_nonneg _ j) habar))
    (fun j _ ↦ mul_le_mul_of_nonneg_left (min_le_right _ _) hCcr)
    (fun j _ ↦ mul_nonneg (mul_nonneg (hind j).1 hCR) (le_min (rAmplitude_nonneg _ _ _) hSR))
    (fun j _ ↦ by
      have h1 : (0 : ℝ) ≤ c.CRcr * min (rAmplitude c.remainder.cstar (2 * PC.p₁ - 14 * PC.r)
          ((S.parameterSystem x).coupling j)) SR :=
        mul_nonneg hCR (le_min (rAmplitude_nonneg _ _ _) hSR)
      calc (if PC.IsRStep S.tube.gbar S.K j then 1 else 0) * c.CRcr *
            min (rAmplitude c.remainder.cstar (2 * PC.p₁ - 14 * PC.r)
              ((S.parameterSystem x).coupling j)) SR
          = (if PC.IsRStep S.tube.gbar S.K j then 1 else 0) *
              (c.CRcr * min (rAmplitude c.remainder.cstar (2 * PC.p₁ - 14 * PC.r)
                ((S.parameterSystem x).coupling j)) SR) := by ring
        _ ≤ 1 * (c.CRcr * min (rAmplitude c.remainder.cstar (2 * PC.p₁ - 14 * PC.r)
              ((S.parameterSystem x).coupling j)) SR) :=
            mul_le_mul_of_nonneg_right (hind j).2 h1
        _ ≤ c.CRcr * SR := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_left (min_le_right _ _) hCR)
    (fun j _ ↦ by simp [ParameterConstants.TubeSetting.runBounds])
    (fun j _ ↦ by
      simp only [ParameterConstants.TubeSetting.runBounds]
      exact pow_le_pow_right₀ (by norm_num) (by omega))
    (fun j hj ↦ by
      rw [ParameterConstants.TubeSetting.crossBound_runBounds_eq x hm'
        ((mem_Icc.1 hj).2.trans hk) hK, min_eq_left (hα j hj), min_eq_left (hα' j hj)])
  refine key.trans (le_of_eq ?_)
  have e₁ : c.remainder.νx / S.cubeSystem.M * ((L : ℝ) ^ (j₀ - K') * m) =
      c.remainder.νx * (L : ℝ) ^ (j₀ - K') / S.cubeSystem.M * m := by ring
  have e₂ : c.ν / (2 * unitConstant Λ * S.cubeSystem.M) * ((L : ℝ) ^ (j₀ - K') * m) =
      c.ν * (L : ℝ) ^ (j₀ - K') / (2 * unitConstant Λ * S.cubeSystem.M) * m := by ring
  simp only [ParameterConstants.TubeSetting.crossTotal, expDecay, hm', ENat.natCast_ne_top,
    ite_false, ENat.toNat_natCast, e₁, e₂]
  ring

end DressedLoopForm.IsDressed

end CoreLean.WilsonLoop
