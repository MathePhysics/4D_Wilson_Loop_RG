module

public import CoreLean.WilsonLoop.Core.StageLocality
public import CoreLean.WilsonLoop.Core.StepTermDensity

/-!
# The background reads the data where a sequence of domains has them — `thm:minimiser`

A sequence of domains has its data at the bonds of `T^{(j)}` with no end in `Ω_{j+1}` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:minimal-sequence`, `def:regular-data`): the layer
`Γ_j` has no bond with an end in `Ω_{j+1}`, and the averages which complete the plaquettes of the
layer read the blocks outside `Ω_j`.  So the regularity of the data and the background field `U`
read the data at these bonds only (`DomainSeq.dataBonds`).

It is used for the gauge covariance of the terms of a run, whose data transform at these bonds only
(`DensityTerm.ComponentForm.GaugeAction.StateCovariant`).

## Main definitions

* `DomainSeq.dataBonds`: the bonds of the scales `j ≤ n` with no end in `Ω_{j+1}`.

## Main statements

* `DomainSeq.isRegularData_congr_of_eqOn_dataBonds`,
  `DomainSeq.stepBackgroundField_congr_of_eqOn_dataBonds`: the regularity and the background read
  the data on `dataBonds` only.

## References

* Core, `def:minimal-sequence`, `def:regular-data`, `thm:minimiser`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup

variable {N : ℕ}

namespace DomainSeq

variable {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}

/-- **The bonds where a sequence of domains has its data**, up to the scale `n`: the bonds of
`T^{(j)}`, `j ≤ n`, with no end in `Ω_{j+1}`.  For the sequence of a label of the order `n` it is
`Label.termDataBonds`, by definition. -/
def dataBonds (D : DomainSeq S e he R) (n : ℕ) : Set S.Bond :=
  {b | b.1 ≤ n ∧ ∀ hi : b.1 ≤ S.k, b.2 ∉ S.bondsMeeting b.1 hi (D.Ω (b.1 + 1))}

variable {D : DomainSeq S e he R} {n : ℕ} {V V' : Data G S}

/-- Data which agree on `dataBonds` agree at the bonds of a scale `j ≤ n` with no end in
`Ω_{j+1}`. -/
theorem apply_eq_of_eqOn_dataBonds (h : Set.EqOn V.toBond V'.toBond (D.dataBonds n)) {j : ℕ}
    {hj : j ≤ S.k} (hjn : j ≤ n) {b : Fin 4 × Site (S.cellNum j)}
    (hb : b ∉ S.bondsMeeting j hj (D.Ω (j + 1))) : V j b.1 b.2 = V' j b.1 b.2 :=
  h (x := ⟨j, b⟩) ⟨hjn, fun _ ↦ hb⟩

variable [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {W : Finset (Site S.size)}
  (hΩ : D.Ω (n + 1) = ∅) (h : Set.EqOn V.toBond V'.toBond (D.dataBonds n))
include hΩ h

/-- **The regularity reads the data on `dataBonds` only** (Core, `def:regular-data`), on any set
`W`, if `Ω_{n+1} = ∅`: the plaquettes of the layer `Γ_j` have no corner in `Ω_{j+1}`, and at the
bonds with no end in `Ω_j` the average `M(V_{j-1})` reads the blocks outside `Ω_j`. -/
theorem isRegularData_congr_of_eqOn_dataBonds {ε₁ : ℝ} :
    IsRegularData hr D W V ε₁ ↔ IsRegularData hr D W V' ε₁ := by
  refine isRegularData_congr fun j hj p hp b hb ↦ ?_
  obtain ⟨-, ⟨_, _, hx⟩, hp'⟩ := D.mem_layerPlaquettes.1 hp
  have hjn : j ≤ n := le_of_mem_Ω hΩ hx
  rw [mem_bondsIn] at hb
  have hbj : V j b.1 b.2 = V' j b.1 b.2 := apply_eq_of_eqOn_dataBonds h (hj := hj) hjn
    (Scales.mem_bondsMeeting.not.2 (not_or.2 ⟨hp' _ (centre_mem_plaqCornerSites_of_mem hj hb.1),
      hp' _ (centre_mem_plaqCornerSites_of_mem hj hb.2)⟩))
  cases j with
  | zero => exact hbj
  | succ i =>
    by_cases hb' : (S.cells (i + 1) hj).centre b.2 ∈ D.Ω (i + 1) ∨
        (S.cells (i + 1) hj).centre (b.2 + unit _ b.1) ∈ D.Ω (i + 1)
    · rw [dataPlaqField_apply_of_mem hr D V hj hb', dataPlaqField_apply_of_mem hr D V' hj hb']
      exact hbj
    · obtain ⟨h1, h2⟩ := not_or.1 hb'
      refine dataPlaqField_succ_apply_congr_of_notMem hr D hj (D.isUnion_cells hj).compl hb'
        (mem_compl.2 h1) (mem_compl.2 h2) (eqOnBondsIn_toConfig_iff.2 fun d hd ↦
          apply_eq_of_eqOn_dataBonds h (hj := by omega) (by omega) ?_)
      rw [mem_bondsIn, CubeGrid.mem_pointsIn, CubeGrid.mem_pointsIn, mem_compl, mem_compl] at hd
      exact Scales.mem_bondsMeeting.not.2 (not_or.2 hd)

omit [CompactSpace G.carrier] in
/-- **Data which agree on `dataBonds` agree where the variational problem on `W` reads them**
(`Data.EqOnProblem`), if `W` contains the bonds with an end in `Ω₁`. -/
theorem eqOnProblem_of_eqOn_dataBonds (hW : D.ContainsΩOneBonds W) : V.EqOnProblem D W V' where
  layer j hj b hb _ _ := by
    have hjn : j ≤ n := not_lt.1 fun hnj ↦ D.notMem_layerBonds_of_lt hΩ hj hnj b hb
    rw [layerBonds_eq_sdiff, mem_sdiff] at hb
    exact apply_eq_of_eqOn_dataBonds h hjn hb.2
  background b hb := by
    rw [Data.background_apply, Data.background_apply]
    exact apply_eq_of_eqOn_dataBonds h (b := (b.1, b.2.cast S.cellNum_zero.symm))
      (hj := S.k.zero_le) n.zero_le fun hb' ↦
        hb (hW b (Scales.mem_bondsMeeting_zero_cast_iff.1 hb'))

/-- **The background reads the data on `dataBonds` only** (Core, `thm:minimiser`): the minimiser on
`W`, continued off `W` by the datum `V₀`. -/
theorem stepBackgroundField_congr_of_eqOn_dataBonds {hG : G.LieInput} {𝔱 : TransportRule G S}
    {a₀v a₁v : ℝ} (hW : D.ContainsΩOneBonds W) :
    stepBackgroundField hr D W hG 𝔱 a₀v a₁v V = stepBackgroundField hr D W hG 𝔱 a₀v a₁v V' := by
  have hP := eqOnProblem_of_eqOn_dataBonds hΩ h hW
  rw [stepBackgroundField, stepBackgroundField,
    axialMinimiser_congr (isRegularData_congr_of_eqOn_dataBonds hΩ h) hP,
    SupportField.extend_congr_background hP.background]

end DomainSeq

end WilsonLoop

end CoreLean
