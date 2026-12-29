module

public import CoreLean.WilsonLoop.Core.MinimiserLatticeSymm
public import CoreLean.WilsonLoop.Core.ZeroCouplingStep

/-!
# The data and the regularity of the moved minimisers of the levels

On a torus of the chain, the moved minimiser `U_{j+1}(e^{iB})` of the level `j + 1 ≤ n + 1`
(`ZeroCouplingSetting.levelMinimiserField`) is the background of a step at the data `e^{iB}`, for
`B` near `0` (`ZeroCouplingSetting.eventually_isStepSetting_levelStepPoint`).
This file reads off the two properties of the backgrounds which make it a regular critical
configuration of its level (Core `def:minimal`, `thm:minimiser`(i)): it has the data `e^{iB}`, and
it lies in `𝔘(α)` for every `α > 0`, for `B` near `0`.

## Main statements

* `DomainSeq.IsStepSetting.fieldAverage_stepBackgroundField`: the background of a step has the
  data `V` on the bonds of the layers.
* `ZeroCouplingSetting.eventually_fieldAverage_levelMinimiserField`: `M^{j+1}(U_{j+1}(e^{iB}))`
  is `e^{iB}` for `B` near `0`.
* `ZeroCouplingSetting.eventually_mem_regularFields_levelMinimiserField`: `U_{j+1}(e^{iB})` lies in
  `𝔘(α)` of the torus sequence of its level, for every `α > 0` and `B` near `0`.

## References

* Core `def:minimal`, `def:polarisation`, `def:step-setting`, `thm:minimiser`(i).
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

/-! ### The data of the background of a step -/

namespace DomainSeq

variable {G : GaugeGroup N} [CompactSpace G.carrier] {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {r : ℝ} {hr : G.IsLogRadius r}
  {hG : G.LieInput}
  {a₀v a₁v B₃ : ℝ} {Mc n : ℕ} {V : Data G S} {ε₁ : ℝ}

/-- **The background of a step has the data `V`** (Core, `def:step-setting`(iii), `def:minimal`:
`U_{n+1} ∈ 𝔙(V)`): in the setting of a step with `L ≤ M_c` and `ε₁ ≤ a^v_1`, for every transport
rule, the average `M^j(U_{n+1})` of the background is `V` at the bonds of the layer `Γ_j`
(`IsStepSetting.isMinimal_stepBackgroundField`).  The form with upstream's averages is
`IsStepSetting.layerData_stepBackground`. -/
theorem IsStepSetting.fieldAverage_stepBackgroundField
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hε₁ : ε₁ ≤ a₁v)
    (𝔱 : TransportRule G S) {j : ℕ} (hj : j ≤ S.k) {b : Fin 4 × Site (S.cellNum j)}
    (hb : b ∈ D.layerBonds j hj) :
    fieldAverage S hr j hj (stepBackgroundField hr D univ hG 𝔱 a₀v a₁v V) b.1 b.2 =
      V j b.1 b.2 := by
  have h := (hset.isMinimal_stepBackgroundField hLMc hε₁ 𝔱).1.2 j hj b hb (mem_univ _) (mem_univ _)
  rwa [SupportField.extend_restrict_univ] at h

end DomainSeq

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-- The block size `M = L^e` of the setting is at least `L`. -/
theorem le_pow_e : L ≤ L ^ P.e :=
  Nat.le_self_pow (by have := P.eM₁_le; have := P.K.two_le_eM₁; omega) L

/-- **The data `e^{iB}` near `0` are in the setting of a step with `M_c = L^e` and some
`ε ≤ a^v_1`**, at every level `j + 1 ≤ n + 1` of a torus of the chain
(`exists_eventually_isStepSetting_levelStepPoint_mul_le`). -/
theorem exists_eventually_isStepSetting_levelStepPoint {n m j : ℕ} (hj : j ≤ n) :
    ∃ ε ≤ P.K.a₁v, ∀ᶠ B in 𝓝 0, (P.levelStepPoint n m j hj B ε).IsStepSetting P.isLogRadius
      G.lieInput_of_compactSpace (L ^ P.e) :=
  let ⟨ε, hεa, hε⟩ := P.exists_eventually_isStepSetting_levelStepPoint_mul_le hj le_rfl one_pos
  ⟨ε, hεa, hε.mono fun _ hB ↦ hB.1⟩

/-- **The moved minimiser has the data `e^{iB}`** (Core, `def:polarisation`, `def:minimal`:
`U_{j+1}(e^{iB}) ∈ 𝔙(e^{iB})`): on a torus of the chain, at every
level `j + 1 ≤ n + 1`, for `B` near `0`, the average of the order `j + 1` of `U_{j+1}(e^{iB})`
(`levelMinimiserField`) is `e^{iB}`.  For `B` near `0` the point of the step at the data `e^{iB}`
is in the setting of a step (`exists_eventually_isStepSetting_levelStepPoint`), where the
background has its data (`DomainSeq.IsStepSetting.fieldAverage_stepBackgroundField`), and the
layer `j + 1` of the torus sequence has all the bonds of `T^{(j+1)}`
(`DomainSeq.mem_torus_layerBonds`). -/
theorem eventually_fieldAverage_levelMinimiserField {n m j : ℕ} (hj : j ≤ n) :
    ∀ᶠ B in 𝓝 0, ∀ μ x, fieldAverage (P.chainScales n m) P.isLogRadius (j + 1)
      (Nat.succ_le_succ hj) (P.levelMinimiserField n m j hj B) μ x =
        LieSpace.expChart (B (μ, x)) := by
  obtain ⟨ε, hεa, hset⟩ := P.exists_eventually_isStepSetting_levelStepPoint hj
  filter_upwards [hset] with B hB μ x
  have h := DomainSeq.IsStepSetting.fieldAverage_stepBackgroundField hB P.le_pow_e hεa
    (TransportRule.mean (P.chainScales n m) P.isLogRadius G.lieInput_of_compactSpace)
    (Nat.succ_le_succ hj) (b := (μ, x))
    ((DomainSeq.mem_torus_layerBonds (hp := Nat.succ_le_succ hj)).2 rfl)
  refine h.trans ?_
  simp [Data.expLayer_eq_ofLayer, Data.ofLayer_same]

/-- **The moved minimiser is regular** (Core, `thm:minimiser`(i), `def:regular-data`): on a torus
of the chain, at every level `j + 1 ≤ n + 1`, for every `α > 0` and
`B` near `0`, `U_{j+1}(e^{iB})` lies in `𝔘(α)` of the torus sequence of its level.  For a constant
`ε > 0` with `4 B₃ ε ≤ a^v_1` and `B₃ ε ≤ α`, the point of the step at the data `e^{iB}` is in the
setting of a step for `B` near `0` (`eventually_isStepSetting_levelStepPoint`), whose background
lies in `𝔘(B₃ ε)` (`DomainSeq.IsStepSetting.mem_regularFields_stepBackgroundField`). -/
theorem eventually_mem_regularFields_levelMinimiserField {n j : ℕ} (m : ℕ)
    (hj : j ≤ n) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ B in 𝓝 0, SupportField.restrict univ (P.levelMinimiserField n m j hj B) ∈
      regularFields (P.levelTorus n m j hj) univ G.lieInput_of_compactSpace α := by
  have hB₃ : 0 < P.K.B₃ := P.K.B₃_pos
  set ε := min (P.K.a₁v / (4 * P.K.B₃)) (α / P.K.B₃)
  have hε : 0 < ε := lt_min (div_pos P.K.a₁v_pos (by positivity)) (div_pos hα hB₃)
  have h₄ : 4 * P.K.B₃ * ε ≤ P.K.a₁v := by
    have := min_le_left (P.K.a₁v / (4 * P.K.B₃)) (α / P.K.B₃)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hBε : P.K.B₃ * ε ≤ α := by
    have := min_le_right (P.K.a₁v / (4 * P.K.B₃)) (α / P.K.B₃)
    rw [le_div_iff₀ hB₃] at this
    linarith
  have hεa : ε ≤ P.K.a₁v := by nlinarith [P.K.one_le_B₃]
  filter_upwards [P.eventually_isStepSetting_levelStepPoint m hj le_rfl hε h₄] with B hB
  exact regularFields_mono hBε (hB.mem_regularFields_stepBackgroundField P.le_pow_e hεa _)

end ZeroCouplingSetting

end CoreLean.WilsonLoop
