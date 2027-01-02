module

public import CoreLean.WilsonLoop.Proof.RunDensities
public import CoreLean.WilsonLoop.Proof.HistoryCoeffContinuity

/-!
# The collected coefficient of a run on covering tori — [WL] `prop:coefficients`

## Main definition and result

* `RunFamily.HasMomentCovers` asks for Core runs with prescribed coefficients on a chain
  of tori for each target and step. The families of the same run on each cover supply
  the two moments in the continuity hypothesis and the second moment in the bound.
* `RunFamily.HasMomentCovers.isCollectedCoeff` recovers the properties needed for
  [WL] `def:construction` for the coefficient `βc` of the runs, given causality and
  continuity of the first coefficient.

## Implementation notes

The two reference inequalities at half the side control the errors uniformly over the
longer histories. Thus continuity of the sums passes to the flow coefficient. For the
bound one can first extend a single history and then take the limit along the covers.
The cover index from which the bound holds may depend on that extension.

The moments are those of the families at scale `k + 1` of the density of order `k + 1` of
the run, with the constants of its frame. Existence of the runs (`IsHistoryCoreRun`) and the two
conditions on the moments remain part of the joint induction. In particular the run may depend on
the history in an arbitrary way, so the continuity is a condition on the choice of the runs, and
agreement on small domains between tori is not asserted. The conclusion concerns only the
coefficient of the selected runs.

One can always choose the geometry of a chain. For a tube `T` at cutoff `J`, take the
torus exponent `m + log_L R^{[J]} + 4` in `TubeSetting.ofTube`. Monotonicity of the
cube exponent gives admission by `TubeSetting.admits_iff` at order `k + 1 ≤ J`. The upper
endpoints give a history and `Tube.IsHistory.extendHistory` extends every history of order `k`.

## References

* [WL] `thm:densities`, `eq:beta-definition`, `lem:infinite-volume`, `prop:coefficients`.
* Core `def:reference-coefficient`, `prop:coupling-continuity`, `prop:polarisation`.
-/

@[expose] public section

open Filter

namespace CoreLean.WilsonLoop.ParameterConstants

open ConstructionConstants

section

variable {N L : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- For each target and step, select Core runs on the covers of one admitting torus,
simultaneously for all longer histories. They have the constants `K`, the numbers `F` and the
prescribed coefficients, with reference length half the side (`TubeSetting.IsHistoryCoreRun`).
Their existence is assumed here (expected from [WL] `thm:densities`(ii) and
`lem:infinite-volume`).

For the families of these same runs assume eventual continuity of the sums of moments on the
longer histories (expected from Core `prop:coupling-continuity`) and an eventual bound on the
second moment for each such history (expected from Core `prop:polarisation`(i) and
`thm:collected-step`(i), as in the proof of [WL] `prop:coefficients`(i)). The property
does not compare the coefficients of different cutoffs. -/
def RunFamily.HasMomentCovers {PC : ParameterConstants L} (𝔇 : PC.RunFamily G)
    (P : ZeroCouplingSetting G L) (K : DensityConstructionConstants) (F : CoreRunNumbers G L)
    (βc : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ) : Prop :=
  ∀ (J : ℕ) (g : ℝ) (hg : 0 < g) (hle : g ≤ PC.γ₀) (k : ℕ), k < J →
    ∃ S : PC.TubeSetting, S.tube = tube hg hle ∧ S.K = J ∧ ∃ hk : S.k = k + 1, S.Admits ∧
      ∃ R : ∀ n, (ℕ → ℝ) → (S.cover n).HistoryRun G,
        (∀ n, ∀ y ∈ S.tube.histories J (k + 1),
          (S.cover n).IsHistoryCoreRun (𝔇.runData (S.cover n)) K F
            (P.historyStepBeta (PC.tubeThreshold S.tube J)) (βc J g) y (R n y)) ∧
        (∀ᶠ n in atTop, ContinuousOn (fun y ↦
          (R n y).Φ.c.familyCoeff hk.ge
            (((R n y).density (k + 1) hk.ge).density.couplings.E (k + 1) hk.ge) +
          (R n y).Φ.c.familyCoeff hk.ge
            (((R n y).density (k + 1) hk.ge).density.couplings.Ec (k + 1) hk.ge))
          (S.tube.histories J (k + 1))) ∧
        ∀ y ∈ S.tube.histories J (k + 1), ∀ᶠ n in atTop,
          ‖(R n y).Φ.c.familyCoeff hk.ge
            (((R n y).density (k + 1) hk.ge).density.couplings.Ec (k + 1) hk.ge)‖ ≤
            K.terms.C₉ * K.terms.Cδ * K.terms.Ec (S.tube.ref (J - (k + 1)))

namespace TubeSetting

variable {PC : ParameterConstants L} {K : DensityConstructionConstants} {F : CoreRunNumbers G L}

variable (S : PC.TubeSetting) {𝔇 : PC.RunFamily G} {k : ℕ}
  {R : ∀ n, (ℕ → ℝ) → (S.cover n).HistoryRun G}

/-- Continuity of the flow coefficient on `H_k` from the sums of moments on `H_{k+1}`
([WL] `prop:coefficients`(ii)). Given causality, use the reference coefficients of the selected
Core runs on each cover. Continuity of the finite sums is assumed here (expected from Core
`prop:coupling-continuity`). -/
theorem continuousOn_flowCoeff_of_isHistoryCoreRun_cover {P : ZeroCouplingSetting G L}
    {βc : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ} (hk : S.k = k + 1)
    (hc : ∀ J g, IsCausalCoeff (βc J g))
    (hR : ∀ n, ∀ y ∈ S.tube.histories S.K (k + 1),
      (S.cover n).IsHistoryCoreRun (𝔇.runData (S.cover n)) K F
        (P.historyStepBeta (PC.tubeThreshold S.tube S.K)) (βc S.K S.tube.gbar) y (R n y))
    (hcont : ∀ᶠ n in atTop, ContinuousOn (fun y ↦
      (R n y).Φ.c.familyCoeff hk.ge
        (((R n y).density (k + 1) hk.ge).density.couplings.E (k + 1) hk.ge) +
      (R n y).Φ.c.familyCoeff hk.ge
        (((R n y).density (k + 1) hk.ge).density.couplings.Ec (k + 1) hk.ge))
      (S.tube.histories S.K (k + 1))) :
    ContinuousOn (PC.flowCoeff P βc S.tube S.K k) (S.tube.histories S.K k) :=
  S.continuousOn_histories_of_norm_sub_le_refBound_cover_of_lt (Nat.lt_of_succ_le hk.ge)
    (K₉ := K.refCoeff) (E := K.terms.E₀)
    (K₉' := K.refCoeff) (E' := K.terms.Ec (S.ref (k + 1)))
    (isCausalCoeff_flowCoeff (P := P) hc S.tube S.K) hcont
    (Eventually.of_forall fun n y hy ↦ (hR n y hy).isRefCoeff_β hk.ge)
    (Eventually.of_forall fun n y hy ↦ (hR n y hy).isRefCoeff_βc hk.ge)

/-- Pass a bound for the second moments of the selected Core runs to the prescribed causal
coefficient on `H_k` ([WL] `eq:beta-definition`, proof of `prop:coefficients`(i)). The bound is
assumed here only eventually along the covers, separately for each history in `H_{k+1}`.
The first coefficient can be arbitrary. -/
theorem abs_le_of_isHistoryCoreRun_cover {β₁ βc : ℕ → (ℕ → ℝ) → ℝ} {B : ℝ}
    (hk : S.k = k + 1) (hc : IsCausalCoeff βc)
    (hR : ∀ n, ∀ y ∈ S.tube.histories S.K (k + 1),
      (S.cover n).IsHistoryCoreRun (𝔇.runData (S.cover n)) K F β₁ βc y (R n y))
    (hbound : ∀ y ∈ S.tube.histories S.K (k + 1), ∀ᶠ n in atTop,
      ‖(R n y).Φ.c.familyCoeff hk.ge
        (((R n y).density (k + 1) hk.ge).density.couplings.Ec (k + 1) hk.ge)‖ ≤ B) :
    ∀ x ∈ S.tube.histories S.K k, |βc k x| ≤ B := by
  intro x hx
  have hkj : k < S.K := hk.symm.trans_le S.le_cutoff
  have hy := Tube.IsHistory.extendHistory hx hkj
  have hlim := S.tendsto_familyCoeff_cover hk.ge _ _
    (Ebound := K.terms.Ec (S.ref (k + 1))) fun n ↦ (hR n _ hy).isRefCoeff_βc hk.ge
  rw [← hc.apply_extendHistory S.tube S.K k x, ← Real.norm_eq_abs, ← Complex.norm_real]
  exact le_of_tendsto hlim.norm (hbound _ hy)

end TubeSetting

end

/-- The prescribed second coefficient of the Core runs satisfies the conditions for
[WL] `def:construction` (proof of `prop:coefficients`(i), (ii)). Besides the selected
runs on the covers, assume causality (expected from `lem:infinite-volume`(iv)) and continuity
of the first coefficient on histories
(`ZeroCouplingSetting.eventually_continuousOn_historyStepBeta` in its regime). -/
theorem RunFamily.HasMomentCovers.isCollectedCoeff {N L : ℕ} [NeZero N]
    {G : GaugeGroup N} [CompactSpace G.carrier] {PC : ParameterConstants L}
    {𝔇 : PC.RunFamily G} {P : ZeroCouplingSetting G L} {K : DensityConstructionConstants}
    {F : CoreRunNumbers G L} {βc : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ} (h : 𝔇.HasMomentCovers P K F βc)
    (hc : ∀ J g, IsCausalCoeff (βc J g))
    (h₁ : ∀ (T : Tube PC.toTubeClass) (J k : ℕ), k < J →
      ContinuousOn (P.historyStepBeta (PC.tubeThreshold T J) k) (T.histories J k)) :
    PC.IsCollectedCoeff K.terms βc := by
  refine ⟨hc, ?_, ?_⟩
  · intro J g hg hle k hkj
    obtain ⟨S, hS, rfl, hk, -, R, hR, hcont, -⟩ := h J g hg hle k hkj
    have hgb : S.tube.gbar = g := congrArg Tube.gbar hS
    rw [← hgb] at hR
    have hflow := S.continuousOn_flowCoeff_of_isHistoryCoreRun_cover hk hc hR hcont
    have hsecond := continuousOn_secondCoeff_of_flowCoeff hflow (h₁ S.tube S.K k hkj)
    rw [hS] at hsecond
    exact hsecond
  · intro J g hg hle k hkj
    obtain ⟨S, hS, rfl, hk, -, R, hR, -, hbound⟩ := h J g hg hle k hkj
    rw [← hS]
    exact S.abs_le_of_isHistoryCoreRun_cover hk (hc S.K g) hR hbound

end CoreLean.WilsonLoop.ParameterConstants
