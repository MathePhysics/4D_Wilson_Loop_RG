module

public import CoreLean.WilsonLoop.Proof.ConstructionEstimates
public import CoreLean.WilsonLoop.Proof.HistoryCoreRun
public import CoreLean.WilsonLoop.Proof.StoppingRuns
public import CoreLean.WilsonLoop.Proof.TrivialPairFrameData

/-!
# The bounds at the trivial pair on a Core run

[WL] `eq:constant-difference` evaluates the two regular families and the 𝐑-terms at the trivial
pair, with the bounds of the frame recorded by `StepFrame.HasTrivialPairData`. Here they are proved
for the Core runs of positive order, with constants fixed before `γ`.

## Main definitions

* `PreCouplingConstants.depthBound`: the constant `C_D` of Core `lem:collection-depth` at the
  numbers fixed before `γ`.

## Main statements

* `HistoryRun.exists_stepWorld`: every step of a run has a world of its frame.
* `IsHistoryCoreRun.pow_depth_le`: `L^{D_j} ≤ C_D / ĝ_j` on a Core run (Core
  `lem:collection-depth`).
* `IsHistoryCoreRun.hasTrivialPairData`: the bounds at the trivial pair for one Core run.
* `exists_eventually_hasTrivialPairData_of_isHistoryCoreRun`: the same bounds for all Core runs of
  the stopping runs, with constants chosen before `γ_♯` and `γ`.

## Implementation notes

The class conditions of the frame come from the world of a step, so the order of the run has to be
positive. They do not depend on the reference sequence of the step, and the bounds are carried back
to the frame of the run by `StepFrame.HasTrivialPairData.of_atStep`.

The depths are bounded at every scale, the last one included, by the clauses
`IsHistoryCoreRun.collectionRadii_eq` and `IsHistoryCoreRun.hasOperationRadii` on the radii.

## References

* [WL] `prop:large-field-weight`, `eq:constant-difference`, `app:constants`.
* Core `def:admissible`, `lem:collection-depth`.
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- The bounds at the trivial pair ([WL] `eq:constant-difference`) do not read the reference
sequence of the frame: those of the frame over the sequence of a step are those of the frame. -/
theorem StepFrame.HasTrivialPairData.of_atStep {C : CubeSystem} {Φ : StepFrame C G} {m n : ℕ}
    {hm : m < C.k} {hn : n ≤ C.k} {E B : ℝ} (h : (Φ.atStep hm).HasTrivialPairData n hn E B) :
    Φ.HasTrivialPairData n hn E B :=
  { h with }

/-- **The constant `C_D` of Core `lem:collection-depth`** for the frames of the Core runs, at the
constants `C`, `K` and the numbers `F` of the radii. All of them are fixed before `γ`. It is
`CollectionRadii.depthConstant` of these frames (`IsHistoryCoreRun.depthConstant_eq`). -/
def PreCouplingConstants.depthBound {L : ℕ} (C : PreCouplingConstants L)
    (K : DensityConstructionConstants) (F : FrameNumbers) : ℝ :=
  L * max 1 (max (L * (L ^ C.m : ℕ) * (2 * C.r / Real.exp 1) ^ (C.r : ℝ))
    (max (K.ρbar.1 * F.f / (K.θ * C.Cα₀))
      (max (K.ρbar.2.1 * F.f / (K.θ * C.Cα₁)) (K.ρbar.2.2 * F.f / (F.c * C.Cα₀)))))

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} {S : PC.TubeSetting}

/-- Every step of a run has a world of its frame (Core `thm:step-density`): the fresh density of
the step has a term, and the data of the step that makes this term contain the world. -/
theorem HistoryRun.exists_stepWorld (R : S.HistoryRun G) {j : ℕ} (hj : j < S.k) :
    Nonempty (StepWorld (R.Φ.atStep hj)) := by
  obtain ⟨i, -⟩ := (R.run.fresh_isConstructed j hj).isSymmetric.exists_trivial
  obtain ⟨_, hstep, -⟩ := (R.run.isStepOf j hj).exists_index
  obtain ⟨d, -⟩ := hstep i
  exact ⟨d.𝒲⟩

namespace IsHistoryCoreRun

variable {𝔇 : RunData S.cubeSystem G} {K : DensityConstructionConstants}
  {F : CoreRunNumbers G L} {β₁ βc : ℕ → (ℕ → ℝ) → ℝ} {x : ℕ → ℝ} {R : S.HistoryRun G}

/-- The constant `C_D` of Core `lem:collection-depth` for the frame of a Core run is that of the
numbers fixed before `γ`. -/
theorem depthConstant_eq (h : S.IsHistoryCoreRun 𝔇 K F β₁ βc x R) :
    R.Φ.c.collection.depthConstant PC.admissibleConstants.thresholdData S.cubeSystem
      F.radii.f F.radii.c = PC.depthBound K F.radii := by
  have hρ := h.isConstructionConstants.ρbar_eq
  have h₀ : R.Φ.c.collection.ρbar₀ = K.ρbar.1 := congrArg Prod.fst hρ
  have h₁ : R.Φ.c.collection.ρbar₁ = K.ρbar.2.1 := congrArg (·.2.1) hρ
  have h₂ : R.Φ.c.collection.ρbar₂ = K.ρbar.2.2 := congrArg (·.2.2) hρ
  rw [CollectionRadii.depthConstant, PreCouplingConstants.depthBound, h₀, h₁, h₂,
    h.isConstructionConstants.θ_eq]
  rfl

/-- **The depths of the collection on a Core run**, `L^{D_j} ≤ C_D / ĝ_j` at every scale `j ≤ k`
(Core `lem:collection-depth`), with `C_D` fixed before `γ`. -/
theorem pow_depth_le (h : S.IsHistoryCoreRun 𝔇 K F β₁ βc x R) (hx : S.tube.IsHistory S.K S.k x)
    (hγ : PC.γ ≤ Real.exp (-(1 / 2))) (hq₀ : 0 ≤ PC.q₀) (hq₁ : 0 ≤ PC.q₁) {j : ℕ}
    (hj : j ≤ S.k) :
    (S.cubeSystem.L : ℝ) ^ R.Φ.c.collection.depth S.cubeSystem j ≤
      PC.depthBound K F.radii / R.Φ.s.ĝ j := by
  have hs := h.isWL.isAdmissible hx PC.isSmallCoupling.γ_pos fun _ _ ↦ S.tube.ref_le_gamma _
  rw [← h.depthConstant_eq]
  obtain ⟨h₀, h₁⟩ := h.collectionRadii_eq j hj
  exact R.Φ.c.collection.pow_depth_le hs hγ hq₀ hq₁ (one_pos.trans_le F.radii.one_le_f)
    F.radii.c_pos hj h₀ h₁ (h.collection_ρ₂_eq hj)

/-- **The bounds at the trivial pair on a Core run of positive order** ([WL]
`eq:constant-difference`), for the families of the scales `1 ≤ j ≤ n`. The bounds `|E₀| + |E^c₀|`
and `C_D⁴ ∑_m (1 + c_g m)^{-(κ₀-4)/2}` are fixed before `γ`, and do not depend on the torus, the
history or the order. -/
theorem hasTrivialPairData (h : S.IsHistoryCoreRun 𝔇 K F β₁ βc x R)
    (hx : S.tube.IsHistory S.K S.k x) (hk : 0 < S.k) (hγ : PC.γ ≤ Real.exp (-(1 / 2)))
    (hq₀ : 0 ≤ PC.q₀) (hq₁ : 0 ≤ PC.q₁) {n : ℕ} (hn : n ≤ S.k) :
    R.Φ.HasTrivialPairData n hn (|K.terms.E₀| + |K.terms.Ec₀|)
      (PC.depthBound K F.radii ^ 4 * scaleSum PC.bLow (K.terms.κ₀ - 4)) := by
  obtain ⟨𝒲⟩ := R.exists_stepWorld hk
  have hs := h.isWL.isAdmissible hx PC.isSmallCoupling.γ_pos fun _ _ ↦ S.tube.ref_le_gamma _
  have hΦ : (R.Φ.atStep hk).IsFor R.Φ.s K.κ K.terms.κ₀ K.terms.Ec₀ K.cθ K.ch := by
    have hf := h.isWL.isFor
    rw [← hf.s_eq] at hf
    exact { hf with derivedOver_eq := 𝒲.classes.derivedOver_eq }
  rw [← h.isConstructionConstants.E₀_eq]
  exact (hΦ.hasTrivialPairData hn 𝒲.classes hs (hγ.trans (Real.exp_le_one_iff.2 (by norm_num)))
    (by linarith only [K.terms.eight_lt_κ₀])
    fun j _ hj ↦ h.pow_depth_le hx hγ hq₀ hq₁ (hj.trans hn)).of_atStep

end IsHistoryCoreRun

end ParameterConstants.TubeSetting

variable {L : ℕ} [NeZero L]

/-- **The bounds at the trivial pair on the Core runs of a construction** with the constants `C` at
a small `γ` ([WL] `eq:constant-difference`, `app:constants`): every Core run of a stopping run has
them, with the constants of `IsHistoryCoreRun.hasTrivialPairData` at `C`, `K` and `F`. The order
`K' = K - j_q` of a stopping run is positive. -/
theorem ZeroCouplingSetting.WLConstruction.HasConstants.forallStoppingRuns_hasTrivialPairData
    {P : ZeroCouplingSetting G L} {T : TermConstants} {w : P.WLConstruction T}
    {C : PreCouplingConstants L} {eMc : ℕ} {O : OldTestsConstants}
    {Hc : HistoryPlaquetteConstants} {γ : ℝ} (hw : w.HasConstants C eMc O Hc γ)
    (hC : C.toConstructionExponents.IsStageZero) (hγ : γ ≤ Real.exp (-(1 / 2)))
    (K : DensityConstructionConstants) (F : CoreRunNumbers G L) :
    w.ForallStoppingRuns fun S _ _ x _ _ ↦ ∀ R : S.HistoryRun G, w.IsCoreRun K F S x R →
      R.Φ.HasTrivialPairData S.k le_rfl (|K.terms.E₀| + |K.terms.Ec₀|)
        (C.depthBound K F.radii ^ 4 * scaleSum C.bLow (K.terms.κ₀ - 4)) := by
  obtain ⟨hsmall, hPC⟩ := hw.exists_PC_eq
  have hγ' : w.PC.γ ≤ Real.exp (-(1 / 2)) := by rwa [hPC]
  have hq₀ : 0 ≤ C.q₀ := hC.q₀_pos.le
  have hq₁ : 0 ≤ C.q₁ := hq₀.trans hC.q₀_le_q₁
  obtain rfl := hw.toPreCouplingConstants_eq
  intro mT q _ g hg hle _ _ K' hK' R hR
  exact hR.hasTrivialPairData (isHistory_levelTubeSetting (by omega)) (Nat.sub_pos_of_lt hK') hγ'
    hq₀ hq₁ le_rfl

/-- **The bounds at the trivial pair for all constructions** ([WL] `eq:constant-difference`,
`prop:large-field-weight`), in the order of the constants of [WL] `app:constants`: for all constants
beyond a threshold and all fixed numbers `p` there are `E` and `B`, chosen before `γ_♯` and `γ`,
such that for small `γ` every Core run with the numbers `p.core` of every stopping run has
`StepFrame.HasTrivialPairData` with `E` and `B`. The property `Q` of the constructions is
arbitrary. -/
theorem exists_eventually_hasTrivialPairData_of_isHistoryCoreRun (G : GaugeGroup N)
    [CompactSpace G.carrier] (L : ℕ) [NeZero L] :
    ForallFixedNumbersBeyond G L fun P T C eMc O Hc K p ↦
      ∃ E B : ℝ, ∀ Q : P.WLConstruction T → Prop, P.ForallWLConstructionsBelow T C eMc O Hc Q
        fun w ↦ w.ForallStoppingRuns fun S _ _ x _ _ ↦
          ∀ R : S.HistoryRun G, w.IsCoreRun K p.core S x R →
            R.Φ.HasTrivialPairData S.k le_rfl E B := by
  refine ⟨0, fun _ _ ↦ ⟨default, .of_forall fun P T C hC eMc O Hc K _ _ p _ ↦ ?_⟩⟩
  refine ⟨|K.terms.E₀| + |K.terms.Ec₀|,
    C.depthBound K p.core.radii ^ 4 * scaleSum C.bLow (K.terms.κ₀ - 4),
    fun Q ↦ ⟨.const 1 one_pos, ?_⟩⟩
  filter_upwards [nhdsWithin_le_nhds (Iic_mem_nhds (Real.exp_pos (-(1 / 2))))] with γ hγ w hw _ _
  exact hw.forallStoppingRuns_hasTrivialPairData hC hγ K p.core

end CoreLean.WilsonLoop
