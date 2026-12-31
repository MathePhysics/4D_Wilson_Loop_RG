module

public import CoreLean.WilsonLoop.Core.ActionOffSupport
public import CoreLean.WilsonLoop.Core.BackgroundLayerConditions
public import CoreLean.WilsonLoop.Proof.DressedLoopRun
public import CoreLean.WilsonLoop.Proof.InsertionTotal

/-!
# The deviation term on a label with large fields

## Main statements

* `Label.LayerPlaquettesLE.deviationQuantity_le` bounds the deviation in `Ωₙ`
  for any field with the layer estimates of the tested history.
* `ParameterConstants.TubeSetting.runBounds_devCoeff_mul_le` converts a deviation bound in
  step units into the first term per traversal of [WL] `eq:insertion-total`.

## Implementation notes

The plaquettes in `deviationQuantity` need only meet `Ωₙ`. The collar puts all four corners in
`W⁺` for `n ≥ 1`. We majorise the layer bounds by a single number before using the corner
estimate, which costs at most one scale in the area. No data of the run enter this argument.

## References

* [WL] `eq:deviation-scaling`, `eq:insertion-total`, `lem:term-bound`.
* Core `def:support`, `prop:membership-background`(E1), `prop:history-regular`(ii).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

/-- **The deviation on the small-field region of any label** ([WL] `eq:deviation-scaling`,
`lem:term-bound`). We use the consequence of the soft tests for the background of a history
(Core `eq:layer-plaquettes-all`). If all layer bounds are at most `b > 0`, a plaquette meeting
`Ωₙ` costs at most `L² b` in step units, including one crossing to the preceding layer.
On a run one can use `K_b ε̄ₙ` for `b`, with a positive upper bound for `K_b`. -/
theorem Label.LayerPlaquettesLE.deviationQuantity_le
    {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {U : GField G C.size} {β : ℕ → ℝ}
    (h : ℓ.LayerPlaquettesLE U β) (hn : 1 ≤ n) {b : ℝ} (hb : 0 < b)
    (hβ : ∀ j ≤ n, β j ≤ b) {η : ℝ} (hη : 0 < η) (T : Finset (Site C.size)) (R₀ : ℕ) :
    deviationQuantity η (ℓ.Ω n) T (C.L ^ n) R₀ U ≤ tailSum η 1 * ((C.L : ℝ) ^ 2 * b) := by
  have h' : ℓ.LayerPlaquettesLE U (fun _ ↦ b) := h.mono hβ
  have hg : b ≤ (C.L : ℝ) ^ 2 * b :=
    le_mul_of_one_le_left hb.le (one_le_pow₀ (by exact_mod_cast C.L_pos))
  have hp : ∀ p ∈ plaquettesMeeting (ℓ.Ω n), (plaqDev U p : ℝ) ≤
      (C.L : ℝ) ^ 2 * b * (C.spacing 0 / C.spacing n) ^ 2 := by
    intro p hmem
    obtain ⟨hlt, hmeet⟩ := mem_plaquettesMeeting.1 hmem
    obtain ⟨z, hz, hzΩ⟩ := not_disjoint_iff.1 hmeet
    have hW : plaqCorners p.1 p.2.1 p.2.2 ⊆ ℓ.supportPlus := fun y hy ↦
      by_contra fun hout ↦ ℓ.hasCollar_supportPlus.notMem_Ω_one_of_mem_plaqCorners
        hlt.ne hy hout hz (ℓ.toDomainSeq.Ω_anti hn hzΩ)
    exact h'.plaqDev_le_of_corner (fun _ _ ↦ hg) (fun _ _ ↦ hb) monotoneOn_const
      hlt.ne hW hz hzΩ
  refine (deviationQuantity_le_of_plaqDev_le hη _ _ _ _ (by positivity) hp).trans_eq ?_
  rw [Nat.cast_pow, pow_right_comm, mul_comm, mul_assoc,
    C.toScales.mul_spacing_zero_div_sq_mul_pow]

/-- **The deviation part per traversal** ([WL] `eq:insertion-total`). A bound `S_w e` for the
deviation in step units and `ρₙ ≤ ρ̄` suffice, independently of the label. -/
theorem ParameterConstants.TubeSetting.runBounds_devCoeff_mul_le
    {L : ℕ} {PC : ParameterConstants L} {S : PC.TubeSetting} {Λ : ℝ}
    {c : DressedRunConstants Λ PC.A₁ PC.p₀} {x : ℕ → ℝ} {j₀ n : ℕ}
    {E : Ensemble (S.cubeSystem.cellNum j₀) G} (hn : n ≤ S.k) {D e rhobar : ℝ}
    (he : 0 ≤ e) (hD : D ≤ tailSum c.tailRate 1 * e)
    (hρ : c.params.rho ((S.parameterSystem x).coupling n) ≤ rhobar) :
    (S.runBounds c x E n).devCoeff * D ≤
      c.Cχ * tailSum c.tailRate 1 * rhobar * e /
        min ((S.parameterSystem x).α₀ n) ((S.parameterSystem x).α₁ n) := by
  have hmin := lt_min ((S.parameterSystem x).α₀_pos n hn) ((S.parameterSystem x).α₁_pos n hn)
  have hSw := tailSum_nonneg c.tailRate 1
  have hχ := c.Cχ_nonneg
  refine (mul_le_mul_of_nonneg_left hD (S.runBounds_nonneg c x E hn).devCoeff).trans ?_
  rw [runBounds_devCoeff, div_mul_eq_mul_div, mul_mul_mul_comm]
  exact div_le_div_of_nonneg_right
    (by rw [← mul_assoc]; gcongr) hmin.le

end CoreLean.WilsonLoop
