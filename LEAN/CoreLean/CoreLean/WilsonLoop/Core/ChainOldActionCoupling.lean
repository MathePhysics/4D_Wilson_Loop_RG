module

public import CoreLean.WilsonLoop.Core.ChainOldActionAnalytic
public import CoreLean.WilsonLoop.Core.ExpFieldChart
public import CoreLean.WilsonLoop.Core.TorusOldActionCoupling

/-!
# The fluctuation functional along the regular chains with varying couplings

## Main statements

* `GField.analyticFamilyAt_expChart` gives the analytic family of data `e^{iB}`.
* `ZeroCouplingSetting.eventually_analyticAt_levelFluctFunctional_coupling` gives joint
  analyticity in the field and the parameters of the couplings and earlier coefficients,
  at every level of each torus of the chain.

## Implementation notes

The bound on the cut-off thresholds in
`ZeroCouplingSetting.eventually_isOldActionAnalyticChain_chainRegularData` is uniform in
the positive coupling sequence. Use it at one and two with the same regular sets. These
two chains give the analyticity of the old action, and hence of the fluctuation part of
the next step, through the data at the trivial field. We require bounds only through
the level in question and extend the thresholds by their last value.

## References

* Core `def:polarisation`, `eq:step-torus-identity`, `thm:small-field-step`(iii), (v),
  `prop:coupling-continuity`.
* [WL] `eq:beta-split`, `prop:coefficients`(ii).
-/

@[expose] public section

universe u

open Filter
open scoped Topology Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N}

/-- The data `e^{iB}` of Core `def:polarisation` form an analytic family at every field:
on each bond, apply the exponential chart to the coordinate projection. -/
theorem GField.analyticFamilyAt_expChart {hG : G.LieInput} {n : ℕ} [NeZero n]
    (B : Fin 4 × Site n → LieSpace hG) :
    GField.AnalyticFamilyAt GField.expChart B := by
  have he : GField.expChart = expField hG (1 : GField G n) := by
    funext A μ x
    simp only [GField.expChart_apply, expField_apply, Pi.one_apply, mul_one]
  rw [he]
  exact analyticFamilyAt_expField hG 1 B

namespace ZeroCouplingSetting

variable [NeZero N] [CompactSpace G.carrier] {L : ℕ}

/-- **Joint analyticity at each level of the regular chain** (Core
`eq:step-torus-identity`, [WL] `eq:beta-split`). For sufficiently small fixed cut-offs,
vary the couplings through `j` and the coefficients of the first `j` steps analytically
in a parameter. At the trivial field and any parameter where those couplings are
positive, the fluctuation functional of level `j + 1` is jointly analytic in the
parameter and the field. The bound is independent of the level and the torus.

This gives an analytic tool for Core `prop:coupling-continuity`: one can take field
derivatives before composing with the continuous parameters of a history. -/
theorem eventually_analyticAt_levelFluctFunctional_coupling [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ ε > (0 : ℝ),
      ∀ (n m : ℕ) (j : Fin (n + 1)) (χ : ℕ → ℝ → ℝ) (t : ℕ → ℝ),
      (∀ i ≤ j.val, IsStepCutoff (χ i) (t i) ∧ t i ≤ ε) →
      ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (g β : E → ℕ → ℝ) (p₀ : E),
      (∀ i ≤ j.val, AnalyticAt ℝ (fun p ↦ g p i) p₀) → (∀ i ≤ j.val, 0 < g p₀ i) →
      (∀ i < j.val, AnalyticAt ℝ (fun p ↦ β p (i + 1)) p₀) →
        AnalyticAt ℝ (fun q : E × (Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) →
            LieSpace G.lieInput_of_compactSpace) ↦
          P.levelFluctFunctional (g q.1) (β q.1) χ n m j q.2) (p₀, 0) := by
  filter_upwards [eventually_isOldActionAnalyticChain_chainRegularData.{u}]
    with P ⟨α, hα, hch⟩
  obtain ⟨ε, hε, hch⟩ := hch α hα le_rfl
  refine ⟨ε, hε, fun n m j χ t ht E _ _ g β p₀ hg hg₀ hβ ↦ ?_⟩
  have ht' (i : ℕ) : t (min i j.val) ≤ ε := (ht _ (min_le_right i j.val)).2
  have hχ (i : ℕ) (hi : i ≤ j.val) : IsStepCutoff (χ i) (t (min i j.val)) := by
    rw [min_eq_left hi]
    exact (ht i hi).1
  have h₁ := hch (fun _ ↦ 1) (fun i ↦ t (min i j.val)) (fun _ ↦ zero_lt_one) ht' n m
  have h₂ := hch (fun _ ↦ 2) (fun i ↦ t (min i j.val)) (fun _ ↦ two_pos) ht' n m
  obtain ⟨hreg, hav⟩ := (P.eventually_mem_chainRegularLevel_expChart m j.is_le hα).self_of_nhds
  have hW₀ : GField.expChart 0 ∈ P.chainRegularData n m α (j + 1) := ⟨_, _, hreg, hav⟩
  have hj : j.val + 1 ≤ (P.chainScales n m).k := Nat.succ_le_succ j.is_le
  let V := Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) → LieSpace G.lieInput_of_compactSpace
  have hW : GField.AnalyticFamilyAt (fun q : E × V ↦ GField.expChart q.2) (p₀, 0) :=
    (GField.analyticFamilyAt_expChart _).comp (f := Prod.snd) analyticAt_snd
  have hF := h₁.analyticAt_torusFluctFunctional_coupling h₂ hj
    (E := E × V) (p₀ := (p₀, 0))
    (h₁.analyticAt_torusOldAction_coupling h₂ (Nat.le_of_succ_le hj)
      (fun i hi ↦ hχ i hi.le))
    (g := fun q ↦ g q.1) (β := fun q ↦ β q.1) (W := fun q ↦ GField.expChart q.2)
    (fun i hi ↦ (hg i hi.le).comp_of_eq analyticAt_fst rfl) (fun i hi ↦ hg₀ i hi.le)
    (fun i hi ↦ (hβ i hi).comp_of_eq analyticAt_fst rfl) hW hW₀
    ((hg j le_rfl).comp_of_eq analyticAt_fst rfl) (hg₀ j le_rfl) (hχ j le_rfl)
  exact hF

end ZeroCouplingSetting

end CoreLean.WilsonLoop
