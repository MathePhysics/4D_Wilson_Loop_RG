module

public import CoreLean.WilsonLoop.Proof.HistoryMassBound
public import CoreLean.WilsonLoop.Proof.HistoryRunMassBound
public import CoreLean.WilsonLoop.Proof.RunDescent
public import CoreLean.WilsonLoop.Proof.StoppingRuns

/-!
# The bounds of the large-field masses at the stopping step — [WL] `sec:large-field-weight`

The bounds of `DensityExpansion.HasHistoryMassBound`, with the history volumes of
`eq:history-quantities`, and of `DensityExpansion.HasLargeFieldMassBound`, with the smaller volumes
read from the labels, with the numbers of the Core and of [WL],
for the densities of a run and for the runs of a construction at the stopping step.

## Main definitions

* `LargeFieldMassConstants`: the constants `c_⋆`, `c_𝔅` and `C_f` of these bounds.
* `ParameterConstants.TubeSetting.HasLargeFieldMassBound`: the bounds for the density of one run.
* `ParameterConstants.TubeSetting.HasHistoryMassBound`: the same with the volumes of given
  histories of the terms.
* `ZeroCouplingSetting.WLConstruction.HasHistoryMassBound`,
  `ZeroCouplingSetting.WLConstruction.HasLargeFieldMassBound`: the bounds for the runs of a
  construction at the stopping step, with the volumes by descent and with those of the labels.

## Main statements

* `ZeroCouplingSetting.WLConstruction.HasHistoryMassBound.hasLargeFieldMassBound`: the bounds with
  the volumes by descent give those with the volumes of the labels.

## References

* [WL] `prop:large-field-weight`, `eq:history-payment`, `eq:trivial-term-lower`; Core
  `prop:large-field-factors`.
-/

@[expose] public section

noncomputable section

open scoped NNReal

namespace CoreLean.WilsonLoop

variable {N : ℕ}

/-- **The constants of the bounds of the masses at the stopping step** ([WL], the proof of
`prop:large-field-weight`), which do not depend on the level, the coupling or the ensemble. -/
structure LargeFieldMassConstants where
  /-- The constant `c_⋆` of the reserve `ι_n = ¼ c_⋆ ℓ_n^{p_⋆}` of a component (Core
  `prop:large-field-factors`). -/
  cstar : ℝ
  /-- `c_⋆ > 0`. -/
  cstar_pos : 0 < cstar
  /-- The constant `c_𝔅` of the radius `r_𝔅 = c_𝔅 g_n` of the ball of configurations ([WL]
  `eq:trivial-term-lower`, `c_𝔅 = 1 / (10 c_h B₃)`). -/
  cB : ℝ
  /-- `c_𝔅 > 0`. -/
  cB_pos : 0 < cB
  /-- The constant `C_f` of the exponent `C_f N_q⁴` of the two comparisons. -/
  Cf : ℝ
  /-- `C_f ≥ 0`. -/
  Cf_nonneg : 0 ≤ Cf

namespace ParameterConstants.TubeSetting

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {L : ℕ}
  {PC : ParameterConstants L} (S : PC.TubeSetting)

/-- **The bounds of the masses of the terms of the density `ϱ^h_n` of a run, with the numbers of
the Core and of [WL]**: for some normalisation `s`, `HasLargeFieldMassBound` with the credits
`ι_n = ¼ c_⋆ ℓ_n^{p_⋆}` and `μ = 2 · 52⁴ ℓ_n^𝖾` for `ℓ_n = log ĝ_n⁻²`, `p_⋆ = 2 p₁ - 14 r`,
`𝖾 = 4 r + 1` (Core `prop:large-field-factors`), the exponent `C_f N_q⁴` with the number `N_q` of
sites per side of the lattice of the order `n`, and the radius `r_𝔅 = c_𝔅 g_n`. -/
def HasLargeFieldMassBound (𝔇 : RunData S.cubeSystem G) (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)
    (n : ℕ) (hn : n ≤ S.k) (Bh : ℝ) (c : LargeFieldMassConstants) : Prop :=
  ∃ s : ℝ≥0, (S.historyDensity 𝔇 β x n hn).toDensityExpansion.HasLargeFieldMassBound hn Bh
    (c.Cf * (S.cubeSystem.cellNum n : ℝ) ^ 4)
    (c.cstar / 4 * Real.log (S.ref n ^ (-2 : ℤ)) ^ (2 * PC.p₁ - 14 * PC.r))
    (2 * 52 ^ 4 * Real.log (S.ref n ^ (-2 : ℤ)) ^ (4 * PC.r + 1))
    (c.cB * (S.parameterSystem x).coupling n) s

/-- **The bounds of the masses of the terms of the density `ϱ^h_n` of a run, with the volumes of
histories `R` of its terms** ([WL] `prop:large-field-weight`): for some normalisation `s`,
`DensityExpansion.HasHistoryMassBound` with the numbers of `HasLargeFieldMassBound`.  In [WL] the
histories are those by descent (`TubeSetting.descentRegions`). -/
def HasHistoryMassBound (𝔇 : RunData S.cubeSystem G) (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)
    (n : ℕ) (hn : n ≤ S.k)
    (R : (S.historyDensity 𝔇 β x n hn).Index → RegionHistory S.cubeSystem n) (Bh : ℝ)
    (c : LargeFieldMassConstants) : Prop :=
  ∃ s : ℝ≥0, (S.historyDensity 𝔇 β x n hn).toDensityExpansion.HasHistoryMassBound hn R Bh
    (c.Cf * (S.cubeSystem.cellNum n : ℝ) ^ 4)
    (c.cstar / 4 * Real.log (S.ref n ^ (-2 : ℤ)) ^ (2 * PC.p₁ - 14 * PC.r))
    (2 * 52 ^ 4 * Real.log (S.ref n ^ (-2 : ℤ)) ^ (4 * PC.r + 1))
    (c.cB * (S.parameterSystem x).coupling n) s

variable {S} {𝔇 : RunData S.cubeSystem G} {β : ℕ → (ℕ → ℝ) → ℝ} {x : ℕ → ℝ} {n : ℕ} {hn : n ≤ S.k}
  {Bh : ℝ} {c : LargeFieldMassConstants}

/-- The bounds with the volumes read from the labels are those for the histories read from the
labels ([WL] `prop:large-field-weight`). -/
theorem hasHistoryMassBound_label_iff :
    S.HasHistoryMassBound 𝔇 β x n hn
        (fun i ↦ ((S.historyDensity 𝔇 β x n hn).term i).label.toRegionHistory) Bh c ↔
      S.HasLargeFieldMassBound 𝔇 β x n hn Bh c :=
  exists_congr fun _ ↦ DensityExpansion.hasHistoryMassBound_label_iff
    (ϱ := (S.historyDensity 𝔇 β x n hn).toDensityExpansion)

/-- The volumes by descent ([WL] `eq:history-quantities`) are at least those of the labels, so for
`B_h ≥ 0` the bounds with the former give the bounds with the latter. -/
theorem HasHistoryMassBound.hasLargeFieldMassBound
    (h : S.HasHistoryMassBound 𝔇 β x n hn (S.descentRegions 𝔇 β x n hn) Bh c) (hBh : 0 ≤ Bh) :
    S.HasLargeFieldMassBound 𝔇 β x n hn Bh c :=
  h.imp fun _ hs ↦ hs.hasLargeFieldMassBound hBh (S.dominates_descentRegions 𝔇 β x n hn)

end ParameterConstants.TubeSetting

namespace ZeroCouplingSetting.WLConstruction

variable {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {L : ℕ} [NeZero L]
  {P : ZeroCouplingSetting G L} {T : TermConstants} (w : P.WLConstruction T)

/-- **The bounds of the masses of the terms at the stopping step** ([WL], the proof of
`prop:large-field-weight`): at every torus size and level with `m_T + q ≥ 1`, every
`ḡ ≤ γ₀` for which the level is at least `q_♯(c_𝒞, ḡ)` for some ensemble `𝒞`, and every `K > j_q`,
the density `ϱ_{K'}` of the run of the target has the bounds
`ParameterConstants.TubeSetting.HasLargeFieldMassBound` (`ForallStoppingRuns`).  The ensemble
enters only through the level, which makes the coupling `γ_q` of the stopping scale small. -/
def HasLargeFieldMassBound (Bh : ℝ) (c : LargeFieldMassConstants) : Prop :=
  w.ForallStoppingRuns fun S 𝔇 β x n hn ↦ S.HasLargeFieldMassBound 𝔇 β x n hn Bh c

/-- **The bounds of the masses of the terms at the stopping step with the history volumes by
descent** ([WL] `prop:large-field-weight`, `eq:history-quantities`):
`ParameterConstants.TubeSetting.HasHistoryMassBound` for the density `ϱ_{K'}` of the run of the
target (`ForallStoppingRuns`) and the histories which continue through the relics of the second
class. -/
def HasHistoryMassBound (Bh : ℝ) (c : LargeFieldMassConstants) : Prop :=
  w.ForallStoppingRuns fun S 𝔇 β x n hn ↦
    S.HasHistoryMassBound 𝔇 β x n hn (S.descentRegions 𝔇 β x n hn) Bh c

variable {w} in
/-- The bounds with the volumes by descent give those with the volumes of the labels, for
`B_h ≥ 0` ([WL] `prop:large-field-weight`). -/
theorem HasHistoryMassBound.hasLargeFieldMassBound {Bh : ℝ} {c : LargeFieldMassConstants}
    (h : w.HasHistoryMassBound Bh c) (hBh : 0 ≤ Bh) : w.HasLargeFieldMassBound Bh c :=
  h.mono fun _ _ _ _ _ _ h ↦ h.hasLargeFieldMassBound hBh

end ZeroCouplingSetting.WLConstruction

end CoreLean.WilsonLoop
