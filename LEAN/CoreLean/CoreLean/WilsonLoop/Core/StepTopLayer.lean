module

public import CoreLean.WilsonLoop.Core.DensityStep
public import CoreLean.WilsonLoop.Core.HistoryRegularStep
public import CoreLean.WilsonLoop.Core.HistoryStepLayers
public import CoreLean.WilsonLoop.Core.MinimiserSetting
public import CoreLean.WilsonLoop.Core.StepLabelBackground

/-!
# The top layer of the background after a step — `prop:history-regular`(ii)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) bounds, in the proof of
`prop:history-regular`(ii), the plaquettes of the background `U` of a label formed by a step from
an order `n` in its top layer `n + 1` by `lem:old-tests`(ii): `A_{n+1}(U) ≤ 2 B₃ ε_{n+1}`.  The
background agrees on `W⁺` with the minimal configuration `U_{n+1}` of the new sequence on the
support `W(Ω_{n+1}) ⊇ W⁺` of the step (`Label.stepSupport`), and `lem:old-tests`(ii) bounds the
plaquettes of `U_{n+1}` in `Ω_{n+1}`, the hypotheses of the lemma holding with `ε̂ = δ̄_n` by the
part (i) of the proposition.  This file draws the bound in the setting of `thm:minimiser`.

## Main statements

* `HistoryTests.MinimiserSetting.R₂_mul_pow_eM₁_mul_L_le`: `R₂ M₁ a₁ ≤ M a₁` in the setting.
* `HistoryTests.MinimiserSetting.exists_support_toDomainSeq_eq_supportPlus`: `W⁺` is a support of
  the sequence of a label at the numbers of `thm:minimiser`; `minimiserHyp_supportPlus`: the
  hypotheses of `thm:minimiser` hold on it.
* `HistoryTests.MinimiserSetting.plaqDev_backgroundField_step_le`: `lem:old-tests`(ii) on the
  background of the label of a step, in the setting, for numbers `O` of the lemma and every support
  `W ⊇ W⁺` of the new sequence at which the hypotheses of the lemma hold.
* `DensityConstants.OldTestsAlongSteps`: the hypotheses of `lem:old-tests` at every step with
  `ε̂ = δ_n`, for data with a history regular in the layers with numbers `δ_j`
  (`HistoryNumbers.HistoryRegular`, `prop:history-regular`(i)); and
  `DensityConstants.OldTestsAlongSteps.exists_oldTestsRegular`: at a step, a gauge field `V_n`
  with which the data of the old label are regular on the support `W(Ω_{n+1})` of the step.
* `DensityConstants.stepTopLayer`: the top layer of the backgrounds after the steps
  (`HistoryNumbers.StepTopLayer`) with `b_{n+1} = 2 B₃ ε_{n+1}`, for the constants of densities
  in the setting, under `OldTestsAlongSteps`.

## References

* Core, `prop:history-regular` and its proof ("the top layer"), `lem:old-tests`(i), (ii) and the
  remarks after it, `def:support`, `def:density`(i).
-/

@[expose] public section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

namespace HistoryTests.MinimiserSetting

variable {H : HistoryTests C G} {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} (hS : H.MinimiserSetting K hr hG eMc)
include hS

/-- `R₂ M₁ a₁ ≤ M a₁`, in units of `a₀`, in the setting of `thm:minimiser`: the width of the
collar of a support (`def:support`) is at most the side of a cube of `π₁`, as
`R₂ M₁ ≤ M_c ≤ M`. -/
theorem R₂_mul_pow_eM₁_mul_L_le : K.R₂ * C.L ^ K.eM₁ * C.L ≤ C.L ^ (C.eM + 1) := by
  have hM : K.R₂ * C.L ^ K.eM₁ ≤ C.L ^ eMc := by
    simpa only [MinimiserConstants.M₁_def, hS.L_eq] using hS.R₂_mul_M₁_le
  rw [pow_succ]
  exact Nat.mul_le_mul_right _ (hM.trans (Nat.pow_le_pow_right C.L_pos hS.eMc_le_eM))

/-- **`W⁺` is a support of the sequence of a label** (Core, `def:density`(i)) at the numbers of
`thm:minimiser` (`Label.exists_support_toDomainSeq_eq_supportPlus_of_le`). -/
theorem exists_support_toDomainSeq_eq_supportPlus {n : ℕ} (ℓ : Label C n) :
    ∃ W : ℓ.toDomainSeq.Support K.eM₁ hS.eM₁_le K.R₂, W.sites = ℓ.supportPlus :=
  ℓ.exists_support_toDomainSeq_eq_supportPlus_of_le _
    ((K.eM₁_le_of_mul_le (hS.L_eq ▸ hS.R₂_mul_M₁_le)).trans (hS.eMc_le_eM.trans (Nat.le_succ _)))
    hS.R₂_mul_pow_eM₁_mul_L_le

/-- **The hypotheses of `thm:minimiser` hold on `W⁺` for the sequence of every label** (Core,
`def:density`(i), `thm:minimiser`, `thm:support`): `W⁺` is a support of the sequence
(`exists_support_toDomainSeq_eq_supportPlus`), on which `minimiserHyp` applies. -/
theorem minimiserHyp_supportPlus {n : ℕ} (ℓ : Label C n) :
    ℓ.toDomainSeq.MinimiserHyp H.cubeTest.hr ℓ.supportPlus H.cubeTest.hG H.cubeTest.a₀v
      H.cubeTest.a₁v K.B₃ := by
  obtain ⟨W, hW⟩ := hS.exists_support_toDomainSeq_eq_supportPlus ℓ
  exact hW ▸ hS.minimiserHyp hS.eMc_le_eM _ W

/-- **`lem:old-tests`(ii) on the background of the label of a step, in the setting of
`thm:minimiser`** (Core, the second assertion of (ii) with the last remark after the lemma; the
proof of `prop:history-regular`(ii), "the top layer"): for numbers `O` of `lem:old-tests`
(`MinimiserConstants.IsOldTestsConstants`), tests which use the mean transports, a support `W` of
the new sequence which contains `W⁺`, and the hypotheses of the lemma (`OldTestsNumbers`,
`OldTestsRegular`, the tests of the step pass), the background `U` of the new label for data `V`
which agree with the data after the step on the layers of the new sequence has
`|U(∂p) - 1| ≤ 2 B₃ ε_{n+1} (a₀/a_{n+1})²` at the plaquettes `p` of `W⁺` whose corners lie in
`Ω_{n+1}`.  The hypotheses of `thm:minimiser` on `W` and `W⁺` and the regularity of the data after
the step with `a^v_1 ≥ ε'` come from the setting
(`OldTestsConstants.NewBackgroundHolds.plaqDev_backgroundField_step_le`). -/
theorem plaqDev_backgroundField_step_le {O : OldTestsConstants}
    (hO : K.IsOldTestsConstants hr hG eMc O) (h𝔱 : H.UsesMeanTransports) {n : ℕ}
    {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)}
    {V : Data G C.toScales} {Vn : GField G (C.cellNum n)}
    (W : (ℓ.step σ hLR).toDomainSeq.Support K.eM₁ hS.eM₁_le K.R₂) {ε : ℝ}
    (hnum : H.OldTestsNumbers O n) (hT : H.StepTestsPass ℓ σ Vn)
    (hreg : H.OldTestsRegular O ℓ σ hLR Vn V W ε)
    (hV : (Data.afterStep H.cubeTest.hr n hk V Vn).EqOnLayers (ℓ.step σ hLR).toDomainSeq
      (ℓ.step σ hLR).supportPlus V)
    (hWW : (ℓ.step σ hLR).supportPlus ⊆ W.sites)
    {x : Site C.size} {μ ν : Fin 4} (hx : plaqCorners x μ ν ⊆ (ℓ.step σ hLR).supportPlus)
    (hxΩ : plaqCorners x μ ν ⊆ (ℓ.step σ hLR).toDomainSeq.Ω (n + 1)) :
    (plaqDev ((ℓ.step σ hLR).backgroundField H.cubeTest H.𝔱 V) (x, μ, ν) : ℝ) ≤
      2 * K.B₃ * (H.ε (n + 1)).toReal *
        (C.toScales.spacing 0 / C.toScales.spacing (n + 1)) ^ 2 := by
  have hH := hS.holds hO h𝔱.usesAxialOrMeanTransports
  have HWp := (hS.minimiserHyp_supportPlus (ℓ.step σ hLR)).toMinimiserUniquenessHyp
  have hnew := hH.oldTestsNewRegular hnum hT.plaquetteTestProduct_ne_zero hreg
  exact hH.toNewBackgroundHolds.plaqDev_backgroundField_step_le W hnum hT hreg hV
    (hS.L_eq ▸ K.two_le_R₂_mul_M₁) hWW (hS.minimiserHyp hS.eMc_le_eM _ W).toMinimiserUniquenessHyp
    HWp (hnew.isRegularData.mono ((hO.isC₈Choice.newDataConstant_le_a₁v hS.L_eq hnum
      hreg.toOldTestsParams).trans_eq hS.a₁v_eq.symm)) hx hxΩ

end HistoryTests.MinimiserSetting

namespace DensityConstants

variable (c : DensityConstants C G)

/-- **The hypotheses of `lem:old-tests` at every step, with `ε̂ = δ_n`** (Core, the proof of
`prop:history-regular`(ii)), for constants `c` of densities, numbers `O` of the lemma and numbers
`δ_j` of the part (i) of the proposition: `thm:minimiser` holds at the numbers `K` of `c`, `O` are
numbers of `lem:old-tests` for `K` and `M_c` (`MinimiserConstants.IsOldTestsConstants`), the tests
use the mean transports and satisfy the hypotheses of the lemma on the numbers at every order
`n < k`, data with a history are regular in the layers with the numbers `δ_j`
(`HistoryNumbers.HistoryRegular`, `prop:history-regular`(i)), increasing up to every order below
`k`, and `ε̂ = δ_n` satisfies the hypotheses of the lemma on `ε̂`: `ε_n ≤ δ_n ≤ c₈` and
`C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} δ_n ≤ ϑ_n`. -/
structure OldTestsAlongSteps (O : OldTestsConstants) (δ : ℕ → ℝ) : Prop where
  /-- `thm:minimiser` holds at the numbers of the constants. -/
  isMinimalOrbit : c.minimiser.IsMinimalOrbit c.hr c.hG
  /-- `O` are numbers of `lem:old-tests` for the numbers `K` and `M_c` of the constants. -/
  isOldTestsConstants : c.minimiser.IsOldTestsConstants c.hr c.hG c.eMc O
  /-- The tests use the mean transports. -/
  usesMeanTransports : c.historyTests.UsesMeanTransports
  /-- The hypotheses of `lem:old-tests` on the numbers, at every order `n < k`. -/
  oldTestsNumbers : ∀ n < C.k, c.historyTests.OldTestsNumbers O n
  /-- Data with a history are regular in the layers with the numbers `δ_j`. -/
  historyRegular : c.historyNumbers.HistoryRegular δ
  /-- `δ_j ≤ δ_n` for `j ≤ n < k`. -/
  δ_mono : ∀ n < C.k, ∀ j ≤ n, δ j ≤ δ n
  /-- `ε_n ≤ δ_n`. -/
  ε_le : ∀ n < C.k, c.ε n ≤ ENNReal.ofReal (δ n)
  /-- `δ_n ≤ c₈`. -/
  le_c₈ : ∀ n < C.k, δ n ≤ O.c₈
  /-- `C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} δ_n ≤ ϑ_n`. -/
  tailBound_le : ∀ n < C.k, ENNReal.ofReal (O.tailBound C (n + 1) * δ n) ≤ c.ϑ n

namespace OldTestsAlongSteps

variable {c} {O : OldTestsConstants} {δ : ℕ → ℝ} (h : c.OldTestsAlongSteps O δ)
include h

/-- The setting of `thm:minimiser` (`HistoryTests.MinimiserSetting`), from the hypotheses of
`lem:old-tests` at an order `n < k`, which ask `M_c ≤ M₂`. -/
theorem minimiserSetting {n : ℕ} (hk : n < C.k) :
    c.historyTests.MinimiserSetting c.minimiser c.hr c.hG c.eMc :=
  c.minimiserSetting h.isMinimalOrbit (h.oldTestsNumbers n hk).eMc_le_eM₂

/-- **`lem:old-tests` holds** for the tests of the constants, with the numbers `M₁`, `R₂`, `B₃`
of `thm:minimiser` (`HistoryTests.MinimiserSetting.holds`). -/
theorem holds {n : ℕ} (hk : n < C.k) :
    O.Holds c.historyTests c.minimiser.eM₁ c.minimiser.R₂ c.minimiser.B₃ :=
  (h.minimiserSetting hk).holds h.isOldTestsConstants h.usesMeanTransports.usesAxialOrMeanTransports

/-- `δ_n ≥ 0`, from `0 < ε_n ≤ δ_n`. -/
theorem δ_nonneg {n : ℕ} (hk : n < C.k) : 0 ≤ δ n :=
  (ENNReal.ofReal_pos.1 ((h.oldTestsNumbers n hk).ε_pos.trans_le (h.ε_le n hk))).le

/-- **The hypotheses of `lem:old-tests` at a step of a history** (Core, the proof of
`prop:history-regular`(ii), "a step from an order `n`"): for data `V` with a history along a
formation by a step from a label `ℓ` of the order `n`, there is a gauge field `V_n` of `T^{(n)}` of
`def:history`(ii) (the data after the step with `V_n` agree with `V` on the layers of the new
sequence, the data of `ℓ` with `V_n` on the layer `n` have a history, at which `χ_n(Ω_n)` does
not vanish, and the tests of the step pass at `V_n`), and a support `W` of the new sequence with
the sites `W(Ω_{n+1})` of the step (`Label.stepSupport`) on which the hypotheses of
`lem:old-tests` on the data hold with `ε̂ = δ_n` (`HistoryTests.OldTestsRegular`).

The data of the old label with `V_n` are regular on `W(Ω_{n+1})` with `δ_n ≤ ε'`: for `n ≥ 1`,
where it is the support `W⁺` of the old label, by `prop:history-regular`(i)
(`HistoryNumbers.HistoryRegular.isRegularData`), and for `n = 0`, where it is `Ω^∼_1`, by
`lem:old-tests`(i) (`PlaquetteTestsHold.isRegularData_zero_of_le`). -/
theorem exists_oldTestsRegular {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) (hk : n < C.k)
    (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) {V : Data G C.toScales}
    (hV : (f.step hk σ hLR).HasHistory c.historyNumbers V) :
    ∃ Vn : GField G (C.cellNum n),
      (∀ j (hj : j ≤ C.k), ∀ b ∈ (ℓ.step σ hLR).toDomainSeq.layerBonds j hj,
        Data.afterStep c.historyTests.cubeTest.hr n hk V Vn j b.1 b.2 = V j b.1 b.2) ∧
      f.HasHistory c.historyNumbers (Function.update V n Vn) ∧
      c.historyNumbers.labelTest ℓ Vn ≠ 0 ∧ c.historyTests.StepTestsPass ℓ σ Vn ∧
      ∃ W : (ℓ.step σ hLR).toDomainSeq.Support c.minimiser.eM₁ c.eM₁_le c.minimiser.R₂,
        W.sites = ℓ.stepSupport σ.region ∧
          c.historyTests.OldTestsRegular O ℓ σ hLR Vn V W (δ n) := by
  obtain ⟨Vn, hVa, hold, hχ, hT⟩ :=
    (f.hasHistory_step_iff_afterStep (H := c.historyNumbers) hk σ hLR V).1 hV
  have hn := h.oldTestsNumbers n hk
  obtain ⟨W₀, hW₀⟩ := ℓ.exists_support_stepSeq_eq_stepSupport c hLR σ.region
  set W := W₀.congr (Label.toDomainSeq_step σ).symm
  have hW : W.sites = ℓ.stepSupport σ.region := (W₀.congr_sites _).trans hW₀
  have hδε := c.historyTests.self_le_newDataConstant hn.κs_pos.le (h.δ_nonneg hk)
  have hregW : IsRegularData c.historyTests.cubeTest.hr ℓ.toDomainSeq W.sites
      (Function.update V n Vn) (c.historyTests.newDataConstant (δ n)) := by
    rw [hW]
    rcases Nat.eq_zero_or_pos n with rfl | hn₁
    · rw [ℓ.stepSupport_zero]
      exact (h.holds hk).toPlaquetteTestsHold.isRegularData_zero_of_le hn
        (by rwa [Function.update_self]) ((h.ε_le 0 hk).trans (ENNReal.ofReal_le_ofReal hδε))
    · rw [ℓ.stepSupport_of_one_le hn₁]
      exact (h.historyRegular.isRegularData hn₁ (h.δ_mono n hk) f hold
        (by rwa [Function.update_self])).mono hδε
  exact ⟨Vn, hVa, hold, hχ, hT, W, hW,
    ⟨⟨hW ▸ ℓ.unionSites_enlarge_subset_stepSupport σ.region, h.ε_le n hk, h.le_c₈ n hk,
      h.tailBound_le n hk, h.usesMeanTransports⟩, hregW⟩⟩

end OldTestsAlongSteps

/-- **The top layer of the backgrounds after the steps** (Core, the proof of
`prop:history-regular`(ii), "the top layer", from `lem:old-tests`(ii)): under the hypotheses of
`lem:old-tests` at every step with `ε̂ = δ_n` (`OldTestsAlongSteps`), the background after a step
from `n` has `A_{n+1}(U) ≤ 2 B₃ ε_{n+1}` at the plaquettes of `W⁺` in its layer `n + 1`
(`HistoryNumbers.StepTopLayer`).

The support of `lem:old-tests` is that of the step, `W(Ω_{n+1}) ⊇ W⁺` (`Label.stepSupport`), on
which the hypotheses of the lemma hold (`OldTestsAlongSteps.exists_oldTestsRegular`). -/
theorem stepTopLayer {O : OldTestsConstants} {δ : ℕ → ℝ} (h : c.OldTestsAlongSteps O δ) :
    c.historyNumbers.StepTopLayer fun m ↦ 2 * c.minimiser.B₃ * (c.ε m).toReal := by
  intro n ℓ f hk σ hLR V hV _ x μ ν _ hx hsc
  obtain ⟨Vn, hVa, -, -, hT, W, hW, hOR⟩ := h.exists_oldTestsRegular f hk σ hLR hV
  have hn := h.oldTestsNumbers n hk
  have hxΩ : plaqCorners x μ ν ⊆ (ℓ.step σ hLR).toDomainSeq.Ω (n + 1) := fun z hz ↦
    (DomainSeq.mem_toDomSeq_Ω _).1 ((Blocks.DomSeq.mem_iff _ z (n + 1)).2 (hsc z hz))
  have hb := (h.minimiserSetting hk).plaqDev_backgroundField_step_le h.isOldTestsConstants
    h.usesMeanTransports W hn hT hOR ⟨fun j hj b hb _ _ ↦ hVa j hj b hb⟩
    (hW ▸ ℓ.supportPlus_step_subset_stepSupport (hn.fifty_le_R.trans' (by norm_num)) σ) hx hxΩ
  exact (C.toScales.le_mul_spacing_zero_div_sq_iff' (n + 1)).1 hb

end DensityConstants

end CoreLean.WilsonLoop
