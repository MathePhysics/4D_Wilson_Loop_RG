module

public import CoreLean.WilsonLoop.Core.StepMomentDilation
public import CoreLean.WilsonLoop.Core.TorusFunctionalReparam

/-!
# The step functional of a torus in other units — [WL] `lem:infinite-volume`

[WL] (the proof of `lem:infinite-volume`) reads the step `n + 1` on a torus which admits it in the
units of that step, in which it is a torus of the chain `𝔗_∞`; the torus of a tube setting and the
torus `𝕋_m` of the chain for the step `n + 1` are the same lattices in two readings
(`Scales.IsDilation`).  `Core/StepFunctionalDilation.lean` proves that the step functional and the
old action are the same in two readings; this file draws the consequence for the step functional of
a level (`torusLevelFunctional`) and its coefficient `β` (`eq:polarisation-coefficient`), and
identifies the coefficient on any torus which reads a torus of the chain with the moment
`stepMoment` of the chain.

## Main statements

* `Scales.IsDilation.torusLevelFunctional_cast`,
  `Scales.IsDilation.polarisationBeta_torusLevelFunctional_cast`: the step functional of a level
  and its coefficient in two readings.
* `ZeroCouplingSetting.polarisationBeta_torusLevelFunctional_eq_stepMoment`: **the coefficient of
  the step functional of a torus which reads the torus `𝕋_m` of the chain is the moment
  `β(𝐄^{(n+1)}_m)`**, whatever the block size and the separation of its torus sequences.
* `polarisationBeta_torusLevelFunctional_eq`: the coefficient of the step functional of the torus
  does not depend on the block size and the separation of the torus sequence.

## References

* [WL] `eq:beta-definition`, `eq:polarisation-coefficient`, the proof of `lem:infinite-volume`.
* Core `def:polarisation`, `def:old-terms`, `eq:step-torus-identity`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

section Params

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The coefficient of the step functional of the torus does not depend on the block size and the
separation of the torus sequence** (Core `def:polarisation`: the sequence of domains is
`Ω_1 = ⋯ = Ω_{n+1} = 𝕋`, which has neither).  For two block sizes `L^e`, `L^{e'}` and separations
`R`, `R'`, the coefficients of the step functionals of the scale `n + 1` agree; the step functionals
themselves agree (`torusLevelFunctional_congr_params`).

The tube side of the construction uses the block size `M_c` and the separation `R₂` of the minimal
sequences (`DensityConstants.stepFunctional`), the chain of [WL] those of the setting
(`ZeroCouplingSetting.stepFunctional`). -/
theorem polarisationBeta_torusLevelFunctional_eq {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) (S : Scales) {e e' R R' : ℕ} [NeZero R] [NeZero R'] (he : e ≤ S.mT)
    (he' : e' ≤ S.mT) (a₀v a₁v : ℝ) (n : ℕ) (hn : n + 1 ≤ S.k) (g β : ℕ → ℝ)
    (χ : ℕ → ℝ → ℝ) :
    polarisationBeta (d := 2)
        (fun B : Fin 4 × Site (S.cellNum (n + 1)) → LieSpace hG ↦
          torusLevelFunctional hr hG S e he R a₀v a₁v n hn g β χ (GField.expChart B)) =
      polarisationBeta (d := 2)
        (fun B : Fin 4 × Site (S.cellNum (n + 1)) → LieSpace hG ↦
          torusLevelFunctional hr hG S e' he' R' a₀v a₁v n hn g β χ (GField.expChart B)) := by
  rw [torusLevelFunctional_congr_params hr hG S he he' (R' := R')]

end Params

namespace Scales.IsDilation

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {S S' : Scales}
  (h : S.IsDilation S') {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {e : ℕ}
  (he : e ≤ S.mT) (he' : e ≤ S'.mT) (R : ℕ) [NeZero R] {a₀v a₁v B₃ : ℝ} {n : ℕ}
  (hn : n + 1 ≤ S.k) (hn' : n + 1 ≤ S'.k) (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ)

/-- **The step functional of a level is the same in the two readings** (Core
`eq:step-torus-identity`; [WL], the proof of `lem:infinite-volume`: the change of units): the old
action is (`torusOldAction_cast`), and so is the step functional (`torusStepFunctional_cast`). -/
theorem torusLevelFunctional_cast (H : S'.TorusMinimiserHyp hr hG he' R a₀v a₁v B₃ (n + 1))
    (W : GField G (S.cellNum (n + 1))) :
    torusLevelFunctional hr hG S' e he' R a₀v a₁v n hn' g β χ (W.cast (h.cellNum_eq (n + 1))) =
      torusLevelFunctional hr hG S e he R a₀v a₁v n hn g β χ W :=
  h.torusStepFunctional_cast hr hG he he' R hn hn' (g n) (χ n)
    (h.torusOldAction_cast hr hG he he' R g β χ (by omega) (by omega) (H.mono n.le_succ)) H W

include h in
/-- **The coefficient of the step functional of a level is the same in the two readings**
(`torusLevelFunctional_cast`, `polarisationBeta_comp_bondCastEquiv`): the unit fields of
`T^{(n+1)}` are the same in the two readings. -/
theorem polarisationBeta_torusLevelFunctional_cast
    (H : S'.TorusMinimiserHyp hr hG he' R a₀v a₁v B₃ (n + 1)) :
    polarisationBeta (d := 2) (fun B : Fin 4 × Site (S'.cellNum (n + 1)) → LieSpace hG ↦
        torusLevelFunctional hr hG S' e he' R a₀v a₁v n hn' g β χ (GField.expChart B)) =
      polarisationBeta (d := 2) (fun B : Fin 4 × Site (S.cellNum (n + 1)) → LieSpace hG ↦
        torusLevelFunctional hr hG S e he R a₀v a₁v n hn g β χ (GField.expChart B)) := by
  rw [← polarisationBeta_comp_bondCastEquiv (h.cellNum_eq (n + 1))]
  congr 1
  funext B
  rw [← GField.cast_expChart_comp_bondCastEquiv (h.cellNum_eq (n + 1)) B,
    h.torusLevelFunctional_cast hr hG he he' R hn hn' g β χ H]

end Scales.IsDilation

namespace ZeroCouplingSetting

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- **The coefficient of the step functional of a torus which reads the torus `𝕋_m` of the chain
is the moment `β(𝐄^{(n+1)}_m)`** ([WL] `eq:polarisation-coefficient`, `eq:beta-definition`; the
proof of `lem:infinite-volume`(i): the construction on a torus which admits the step is that of the
chain): for scales `S` which read the scales of `𝕋_m` for the step `n + 1` (`Scales.IsDilation`),
any block size `M = L^e ≤ L^{m_𝕋}` and separation `R` of the torus sequences, the numbers of
`thm:minimiser` of `P`, whose block size fits the torus of `S` (`hPe : P.e ≤ S.mT`), the couplings
`g`, the coefficients `β` and the cut-offs of the construction at the thresholds `ϑ`, the
coefficient of the step functional of the level `n + 1` of `S` is `stepMoment ϑ g β n m`.  The
block size and the separation do not enter (`polarisationBeta_torusLevelFunctional_eq`), and the
two readings have the same coefficient
(`Scales.IsDilation.polarisationBeta_torusLevelFunctional_cast`, under the hypotheses of
`thm:minimiser` on the tori of the chain, `torusMinimiserHyp`). -/
theorem polarisationBeta_torusLevelFunctional_eq_stepMoment {S : Scales} {n m : ℕ}
    (hS : S.IsDilation (P.chainScales n m)) {e : ℕ} (he : e ≤ S.mT) (hPe : P.e ≤ S.mT) (R : ℕ)
    [NeZero R] (hn : n + 1 ≤ S.k) (ϑ g β : ℕ → ℝ) :
    polarisationBeta (d := 2)
        (fun B : Fin 4 × Site (S.cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace ↦
          torusLevelFunctional P.isLogRadius G.lieInput_of_compactSpace S e he R P.K.a₀v P.K.a₁v n
            hn g β (stepCutoff ϑ) (GField.expChart B)) =
      P.stepMoment ϑ g β n m := by
  rw [polarisationBeta_torusLevelFunctional_eq P.isLogRadius G.lieInput_of_compactSpace S he hPe
      (R' := P.R),
    ← hS.polarisationBeta_torusLevelFunctional_cast P.isLogRadius G.lieInput_of_compactSpace hPe
      Scales.le_mT_torusChain P.R hn (P.succ_le_k_chainScales n m) g β (stepCutoff ϑ)
      (P.torusMinimiserHyp n m (n + 1))]
  rfl

end ZeroCouplingSetting

end CoreLean.WilsonLoop
