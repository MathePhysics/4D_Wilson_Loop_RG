module

public import CoreLean.ReblockOps
public import CoreLean.RemP

@[expose] public section

/-! # The chart of the critical configurations does not depend on the block size

`prop:action-fluctuation` gives a chart `d` of `thm:critical` for the old sequence with one block size `M₁`, and the walks
of `prop:parameter-field` are formed with the block size `M_w`. The two sequences have the same domains, and the
fields of `RetainedCriticalSolutionData` read the operators, the norms, and the averages only, which do not depend on
the block size (`ReblockOps`). So `d` is a chart for every block size (`chartReblock`), with the same critical solution
(`criticalSolution_chartReblock`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open BlockFormDirichlet Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational WalkLocal PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) (n m₁ : ℕ) (hm : m₁ ≤ S.mM)
  (U : Config N (SequenceAverages.N0 (oldSeq S n)))

theorem linHpi_reblock (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) :
    retainedLinearisingHpi (S := oldSeq (reblockOf S m₁ hm) n) hG Set.univ U J =
      retainedLinearisingHpi (S := oldSeq S n) hG Set.univ U J :=
  congrArg (fun H => H ∘ₗ retainedLayerExtendL (S := oldSeq S n) Set.univ) (hpi_reblock hG S n m₁ hm U J)

theorem liftZero_reblock :
    retainedCriticalLiftZero (S := oldSeq (reblockOf S m₁ hm) n) hG U =
      retainedCriticalLiftZero (S := oldSeq S n) hG U := by
  have e : dirichletH0 (S := oldSeq (reblockOf S m₁ hm) n) hG Set.univ U =
      dirichletH0 (S := oldSeq S n) hG Set.univ U := rfl
  exact congrArg (fun H => H ∘ₗ retainedLayerExtendL (S := oldSeq S n) Set.univ) e

theorem secondGreen_reblock (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) :
    retainedSecondProjectedGreen (S := oldSeq (reblockOf S m₁ hm) n) hG Set.univ U J =
      retainedSecondProjectedGreen (S := oldSeq S n) hG Set.univ U J := by
  have e : dirichletGc (S := oldSeq (reblockOf S m₁ hm) n) hG Set.univ U J =
      dirichletGc (S := oldSeq S n) hG Set.univ U J := by
    unfold dirichletGc dirichletGcOperator
    rw [delta2_reblock hG S n m₁ hm U J]
    rfl
  unfold retainedSecondProjectedGreen
  dsimp only
  rw [e]
  rfl

theorem fluctCov_reblock (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) :
    retainedFluctuationCovariance (S := oldSeq (reblockOf S m₁ hm) n) hG Set.univ U J =
      retainedFluctuationCovariance (S := oldSeq S n) hG Set.univ U J := by
  unfold retainedFluctuationCovariance
  dsimp only
  rw [g1_reblock hG S n m₁ hm U J, h1_reblock hG S n m₁ hm U J]
  rfl

section Maps

variable (J : Form1 N (SequenceAverages.N0 (oldSeq S n)))
  (D : Form1 N (SequenceAverages.N0 (oldSeq S n)) → retainedLayerBonds (oldSeq S n) Set.univ → Matrix (Fin N) (Fin N) ℂ)

theorem potential_reblock (A : Form1 N (SequenceAverages.N0 (oldSeq S n))) :
    retainedPotential (S := oldSeq (reblockOf S m₁ hm) n) hG Set.univ U J D A =
      retainedPotential (S := oldSeq S n) hG Set.univ U J D A :=
  congrArg (fun H => Vpot (aC (oldSeq S n)) hG U J H D
    (fun W => D W - retainedConstraintQuadratic (S := oldSeq S n) Set.univ U W W) (hessOp (aC (oldSeq S n)) hG U) A)
    (linHpi_reblock hG S n m₁ hm U J)

theorem potentialPi_reblock (A : Form1 N (SequenceAverages.N0 (oldSeq S n))) :
    retainedPotentialPi (S := oldSeq (reblockOf S m₁ hm) n) hG Set.univ U J D A =
      retainedPotentialPi (S := oldSeq S n) hG Set.univ U J D A :=
  congrArg (fun H => Vpot (aC (oldSeq S n)) hG U J H D
    (fun W => D W - retainedConstraintQuadratic (S := oldSeq S n) Set.univ U W W)
    (hessLin (aC (oldSeq S n)) hG (aC_ne (oldSeq S n)) U -
      dirichletDeltaPi (oldSeq S n) hG (retainedFunctionalData Set.univ U J)) A)
    (linHpi_reblock hG S n m₁ hm U J)

theorem mapZero_reblock (B A : lieForms (n := SequenceAverages.N0 (oldSeq S n)) hG) :
    retainedDivergenceFixedMapZero (S := oldSeq (reblockOf S m₁ hm) n) hG Set.univ U J D B A =
      retainedDivergenceFixedMapZero (S := oldSeq S n) hG Set.univ U J D B A := by
  unfold retainedDivergenceFixedMapZero
  have e : (fun X : lieForms (n := SequenceAverages.N0 (oldSeq S n)) hG =>
      retainedPotential (S := oldSeq (reblockOf S m₁ hm) n) hG Set.univ U J D X.val) =
      fun X => retainedPotential (S := oldSeq S n) hG Set.univ U J D X.val :=
    funext fun X => potential_reblock hG S n m₁ hm U J D X.val
  let Φ : Module.End ℂ (Form1 N (SequenceAverages.N0 (oldSeq S n))) →
      Module.End ℂ (Form1 N (SequenceAverages.N0 (oldSeq S n))) →
      (lieForms (n := SequenceAverages.N0 (oldSeq S n)) hG → ℂ) → Form1 N (SequenceAverages.N0 (oldSeq S n)) :=
    fun F Δ f => (-F J) + F (Δ B.val) - F (retainedPotentialGradient (S := oldSeq S n) hG f (A + B))
  exact congr (congr (congrArg Φ (secondGreen_reblock hG S n m₁ hm U J)) (delta2_reblock hG S n m₁ hm U J)) e

theorem mapOne_reblock (B A : lieForms (n := SequenceAverages.N0 (oldSeq S n)) hG) :
    retainedDivergenceFixedMapOne (S := oldSeq (reblockOf S m₁ hm) n) hG Set.univ U J D B A =
      retainedDivergenceFixedMapOne (S := oldSeq S n) hG Set.univ U J D B A := by
  unfold retainedDivergenceFixedMapOne
  have e : (fun X : lieForms (n := SequenceAverages.N0 (oldSeq S n)) hG =>
      retainedPotentialPi (S := oldSeq (reblockOf S m₁ hm) n) hG Set.univ U J D X.val) =
      fun X => retainedPotentialPi (S := oldSeq S n) hG Set.univ U J D X.val :=
    funext fun X => potentialPi_reblock hG S n m₁ hm U J D X.val
  let Φ : Module.End ℂ (Form1 N (SequenceAverages.N0 (oldSeq S n))) →
      (lieForms (n := SequenceAverages.N0 (oldSeq S n)) hG → ℂ) → Form1 N (SequenceAverages.N0 (oldSeq S n)) :=
    fun F f => (-F J) - F (retainedPotentialGradient (S := oldSeq S n) hG f (A + B))
  exact congr (congrArg Φ (fluctCov_reblock hG S n m₁ hm U J)) e

theorem linearisingAt_reblock (X : Form1 N (SequenceAverages.N0 (oldSeq S n))) (a₃ δ₂ C₅ : ℝ) :
    RetainedLinearisingAt (S := oldSeq (reblockOf S m₁ hm) n) hG Set.univ U X J a₃ δ₂ C₅ D =
      RetainedLinearisingAt (S := oldSeq S n) hG Set.univ U X J a₃ δ₂ C₅ D := by
  unfold RetainedLinearisingAt
  have e : dirichletHpi (S := oldSeq (reblockOf S m₁ hm) n) hG Set.univ
      (AverageHolo.moveC U (SFBounds.truncD (oldSeq (reblockOf S m₁ hm) n)
        ((oldSeq (reblockOf S m₁ hm) n).ef ⁻¹' Set.univ) X)) J =
      dirichletHpi (S := oldSeq S n) hG Set.univ (AverageHolo.moveC U (SFBounds.truncD (oldSeq S n)
        ((oldSeq S n).ef ⁻¹' Set.univ) X)) J := hpi_reblock hG S n m₁ hm _ J
  dsimp only
  rw [e]
  rfl

omit [NeZero N] in
theorem linearisingPair_reblock (H : (retainedLayerBonds (oldSeq S n) Set.univ → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ]
      Form1 N (SequenceAverages.N0 (oldSeq S n))) (B θ c₄ κ κ' : ℝ) :
    RetainedLinearisingPairAt (S := oldSeq (reblockOf S m₁ hm) n) Set.univ U H B θ c₄ κ κ' D ↔
      RetainedLinearisingPairAt (S := oldSeq S n) Set.univ U H B θ c₄ κ κ' D :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11⟩,
    fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11⟩⟩

end Maps

local notation "RowsO" => (retainedLayerBonds (oldSeq S n) Set.univ → Matrix (Fin N) (Fin N) ℂ)
local notation "FormsO" => Form1 N (SequenceAverages.N0 (oldSeq S n))

variable {m₁ hm U} {α₀ a₄ B_H C₆ : ℝ}

/-- **The chart regarded with the block size `L^{m₂}`.** -/
def chartReblock (d : RetainedCriticalSolutionData (S := oldSeq (reblockOf S m₁ hm) n) hG U α₀ a₄ B_H C₆) (m₂ : ℕ)
    (hm₂ : m₂ ≤ S.mM) : RetainedCriticalSolutionData (S := oldSeq (reblockOf S m₂ hm₂) n) hG U α₀ a₄ B_H C₆ where
  B := d.B
  θ := d.θ
  c₄ := d.c₄
  κ := d.κ
  κ' := d.κ'
  D := d.D
  F₀ := d.F₀
  F₁ := d.F₁
  source_small := d.source_small
  argument_small := d.argument_small
  linearising := by
    have h := (linearisingPair_reblock S n m₁ hm U d.D _ d.B d.θ d.c₄ d.κ d.κ').1 d.linearising
    have e := (linHpi_reblock hG S n m₁ hm U (current (aC (oldSeq S n)) hG U)).trans
      (linHpi_reblock hG S n m₂ hm₂ U (current (aC (oldSeq S n)) hG U)).symm
    exact (linearisingPair_reblock S n m₂ hm₂ U d.D _ d.B d.θ d.c₄ d.κ d.κ').2
      ((congrArg (fun H => RetainedLinearisingPairAt (S := oldSeq S n) Set.univ U H d.B d.θ d.c₄ d.κ d.κ' d.D) e).mp h)
  base_linearising :=
    ((linearisingAt_reblock hG S n m₁ hm U (current (aC (oldSeq S n)) hG U) d.D 0
        (retainedLinearisingRadius (oldSeq S n).L d.c₄ d.κ d.κ' d.B) d.θ
        ((1 + d.κ') * (1 + d.B) * (2 * d.κ + 18 * d.κ' + 72 * (oldSeq S n).L / d.c₄))).trans
      (linearisingAt_reblock hG S n m₂ hm₂ U (current (aC (oldSeq S n)) hG U) d.D 0
        (retainedLinearisingRadius (oldSeq S n).L d.c₄ d.κ d.κ' d.B) d.θ
        ((1 + d.κ') * (1 + d.B) * (2 * d.κ + 18 * d.κ' + 72 * (oldSeq S n).L / d.c₄))).symm).mp d.base_linearising
  lift_bound := fun b hb => by
    have h := d.lift_bound b hb
    have e0 := (liftZero_reblock hG S n m₁ hm U).trans (liftZero_reblock hG S n m₂ hm₂ U).symm
    have e1 := (liftOne_reblock hG S n m₁ hm U).trans (liftOne_reblock hG S n m₂ hm₂ U).symm
    let nb := B_H * retainedLinearisingLayerNorm (S := oldSeq S n) Set.univ (fun _ => 1) b
    exact ⟨(congrArg (fun H : RowsO →ₗ[ℂ] FormsO => landauFieldNorm (S := oldSeq S n) U (fun _ => 1) (H b) ≤ nb) e0).mp h.1,
      (congrArg (fun H : RowsO →ₗ[ℂ] FormsO => landauFieldNorm (S := oldSeq S n) U (fun _ => 1) (H b) ≤ nb) e1).mp h.2⟩
  fixed := fun A hA => by
    have h := d.fixed A hA
    have e0 := funext fun X => (mapZero_reblock hG S n m₁ hm U (current (aC (oldSeq S n)) hG U) d.D A X).trans
      (mapZero_reblock hG S n m₂ hm₂ U (current (aC (oldSeq S n)) hG U) d.D A X).symm
    have e1 := funext fun X => (mapOne_reblock hG S n m₁ hm U (current (aC (oldSeq S n)) hG U) d.D A X).trans
      (mapOne_reblock hG S n m₂ hm₂ U (current (aC (oldSeq S n)) hG U) d.D A X).symm
    exact ⟨(congrArg (fun Φ => RetainedDivergenceFixedOnBall (S := oldSeq S n) hG U a₄ Φ (d.F₀ A)) e0).mp h.1,
      (congrArg (fun Φ => RetainedDivergenceFixedOnBall (S := oldSeq S n) hG U a₄ Φ (d.F₁ A)) e1).mp h.2⟩

/-- **The critical solution of the chart does not depend on the block size.** -/
theorem criticalSolution_chartReblock (d : RetainedCriticalSolutionData (S := oldSeq (reblockOf S m₁ hm) n) hG U α₀ a₄ B_H C₆)
    (m₂ : ℕ) (hm₂ : m₂ ≤ S.mM) :
    retainedCriticalSolution (chartReblock hG S n d m₂ hm₂) = retainedCriticalSolution d := by
  have e0 := (liftZero_reblock hG S n m₂ hm₂ U).trans (liftZero_reblock hG S n m₁ hm U).symm
  have e := (linHpi_reblock hG S n m₂ hm₂ U (current (aC (oldSeq S n)) hG U)).trans
    (linHpi_reblock hG S n m₁ hm U (current (aC (oldSeq S n)) hG U)).symm
  funext b
  let F₀ : lieForms (n := SequenceAverages.N0 (oldSeq S n)) hG → FormsO := d.F₀
  let D : FormsO → RowsO := d.D
  let Φ : (RowsO →ₗ[ℂ] FormsO) → (RowsO →ₗ[ℂ] FormsO) → FormsO := fun H₀ H =>
    (F₀ (retainedLieProjection hG (H₀ b)) + H₀ b) - H (D (F₀ (retainedLieProjection hG (H₀ b)) + H₀ b))
  have h : Φ _ _ = Φ _ _ := congr (congrArg Φ e0) e
  exact h

end RetainedUnit
end CoreLean
