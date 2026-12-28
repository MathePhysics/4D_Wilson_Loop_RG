module

public import CoreLean.RAF16b
public import CoreLean.Potentials

@[expose] public section

/-! # `prop:action-fluctuation`, RAF17: the symmetry of `Γ` and `eq:action-fluctuation` at the chart

* `Gamma_symm`: `Γ = Δ(U) − Δ'_π − Δ^{(2)}_π` is symmetric on the forms with values in `𝔤^c`, given the symmetry of
  `Δ^{(2)}`: `Δ(U)` by `lem:hessian` (`pair1_hessOp_symm`), `Δ'_π` by construction (`deltaPiFor_symm`), and
  `Δ^{(2)}_π = 𝒫^TΔ^{(2)}𝒫` by the transposition of `𝒫` (`dirichletPcalT_transpose`).
* `lift_lieC`: `𝔄 = H₁b` takes values in `𝔤^c` (it lies in the range of `P`).
* `lift_pair_Gamma_fixed`, `combine_expansion`, `action_fluctuation_chart`: the proof of `prop:action-fluctuation`, *the functional*, completed:
  `A(e^{ia₀𝓗₁(𝔟)}U) = A(U) + ⟨𝔄, J⟩ + ½⟨𝔄, Γ𝔄⟩ + 𝖶(𝔟)`, `𝖶(𝔟) = ½⟨𝒜₁, Γ𝒜₁⟩ + 𝖵_π(𝒜₁ + 𝔄)`, from RAF14 with
  `⟨𝒜₁, J⟩ = 0` (RAF15), `⟨𝒜₁, Γ𝔄⟩ = 0` (RAF16b) and the symmetry of `Γ`. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
  BlockFormDirichlet RetainedGauge RetainedVariational SFBounds ConcretePairing CompressedInverse
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
variable {Ω : Set (Tor (ellT S.L S.mT))}
local notation "Rows" => (retainedLayerBonds S Ω → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "logM" => (fun W : Matˣ => LogM (W : Mat))

/-- **`Γ` is symmetric** on the `𝔤^c`-valued forms. -/
theorem Gamma_symm (hG : G.LieInput) {U : Cfg} {J : Forms} (hInv : RetainedPropagatorInvertible hG Ω U)
    (hΔ₂ : ∀ A C : Forms, pairForm1 (aC S) (dirichletDelta2 hG Ω U J A) C =
      pairForm1 (aC S) A (dirichletDelta2 hG Ω U J C))
    {X Y : Forms} (hX : ∀ μ x, X μ x ∈ G.lieC) (hY : ∀ μ x, Y μ x ∈ G.lieC) :
    pairForm1 (aC S) X ((hessLin (aC S) hG (aC_ne S) U - dirichletDeltaPi S hG (retainedFunctionalData Ω U J) -
      dirichletDelta2pi hG Ω U J) Y) =
    pairForm1 (aC S) Y ((hessLin (aC S) hG (aC_ne S) U - dirichletDeltaPi S hG (retainedFunctionalData Ω U J) -
      dirichletDelta2pi hG Ω U J) X) := by
  set d := retainedFunctionalData Ω U J with hd
  simp only [LinearMap.sub_apply, map_sub]
  have h1 : pairForm1 (aC S) X (hessLin (aC S) hG (aC_ne S) U Y) =
      pairForm1 (aC S) Y (hessLin (aC S) hG (aC_ne S) U X) := by
    rw [pairForm1_apply, pairForm1_apply]
    exact pair1_hessOp_symm (aC S) hG (aC_ne S) U hX hY
  have h2 : pairForm1 (aC S) X (dirichletDeltaPi S hG d Y) = pairForm1 (aC S) Y (dirichletDeltaPi S hG d X) := by
    rw [pairForm1_symm (aC S) X]
    exact deltaPiFor_symm S d (dirichletGaugeFunction S hG d) Y X
  have h3 : pairForm1 (aC S) X (dirichletDelta2pi hG Ω U J Y) = pairForm1 (aC S) Y (dirichletDelta2pi hG Ω U J X) := by
    change pairForm1 (aC S) X (dirichletPcalT hG d (dirichletDelta2 hG Ω U J (dirichletPcal hG d Y))) =
      pairForm1 (aC S) Y (dirichletPcalT hG d (dirichletDelta2 hG Ω U J (dirichletPcal hG d X)))
    rw [pairForm1_symm (aC S) X, dirichletPcalT_transpose hG d hInv.1 hInv.2.1, hΔ₂, pairForm1_symm (aC S) Y,
      dirichletPcalT_transpose hG d hInv.1 hInv.2.1, pairForm1_symm (aC S) (dirichletPcal hG d Y)]
  rw [h1, h2, h3]

/-- **`𝔄 = H₁b` takes values in `𝔤^c`.** -/
theorem lift_lieC (hG : G.LieInput) (U : Cfg) (b : Rows) :
    ∀ μ x, retainedCriticalLiftOne hG U b μ x ∈ G.lieC := by
  intro μ x
  have hP : piF1 hG (S.ef ⁻¹' Ω) (retainedCriticalLiftOne hG U b) = retainedCriticalLiftOne hG U b :=
    P_cinv (piF1_idem hG (S.ef ⁻¹' Ω)) _
  rw [← hP]
  unfold piF1
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hx : x ∈ bondsOf (S.ef ⁻¹' Ω) μ
  · rw [Set.indicator_of_mem hx]; exact proj_mem hG _
  · rw [Set.indicator_of_notMem hx]; exact (G.lieCSubmodule hG).zero_mem

/-- `⟨𝔄, Γ𝒜₁⟩ = 0`, by the symmetry of `Γ` and `⟨𝒜₁, Γ𝔄⟩ = 0`. -/
theorem lift_pair_Gamma_fixed (hG : G.LieInput) {U : Cfg} {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆ Ω)
    (hUnits : RetainedPropagatorInvertible hG Ω U)
    (hFine : IsUnit (ckern (piF1 hG (S.ef ⁻¹' Ω)) (dirichletG1Operator hG Ω U (current (aC S) hG U))))
    (hCurrent : RetainedLandauCurrentClauses hG Ω U (current (aC S) hG U))
    (hWide : WideDom S (S.ef ⁻¹' Ω)) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hCQ : retainedFluctuationQ hG Ω U ∘ₗ retainedFluctuationCovariance hG Ω U (current (aC S) hG U) = 0)
    (hQc : ∀ A : Forms, piF1 hG (S.ef ⁻¹' Ω) A = A → ∀ c : retainedLayerBonds S Ω,
      Qseq S (fun _ => True) logM U A c.val ∈ G.lieC)
    (hΔ₂ : ∀ A C : Forms, pairForm1 (aC S) (dirichletDelta2 hG Ω U (current (aC S) hG U) A) C =
      pairForm1 (aC S) A (dirichletDelta2 hG Ω U (current (aC S) hG U) C))
    (b : Rows) (hA : landauFieldNorm U (fun _ => 1) (retainedLieProjection hG (retainedCriticalLiftOne hG U b)).val ≤ a₄) :
    pairForm1 (aC S) (retainedCriticalLiftOne hG U b)
      ((hessLin (aC S) hG (aC_ne S) U - dirichletDeltaPi S hG (retainedFunctionalData Ω U (current (aC S) hG U)) -
        dirichletDelta2pi hG Ω U (current (aC S) hG U)) (d.F₁ (retainedLieProjection hG (retainedCriticalLiftOne hG U b)))) = 0 := by
  have hW : ∀ μ x, d.F₁ (retainedLieProjection hG (retainedCriticalLiftOne hG U b)) μ x ∈ G.lieC :=
    (mem_lieForms hG).1 ((d.fixed _ hA).2).2.2.1
  rw [Gamma_symm hG hUnits hΔ₂ (lift_lieC hG U b) hW]
  exact fixedOne_pair_Gamma_lift hG d hUnits hFine hCurrent hWide hRM hCQ hQc _ hA b

/-- The algebra of the cancellations: with `⟨𝒜₁, J⟩ = ⟨𝒜₁, Γ𝔄⟩ = ⟨𝔄, Γ𝒜₁⟩ = 0`, the expansion in `B_* = 𝒜₁ + 𝔄` is
that in `𝔄` plus `½⟨𝒜₁, Γ𝒜₁⟩`. -/
theorem combine_expansion (Γ : Module.End ℂ Forms) (A₁ A J : Forms) {X U₀ V : ℂ}
    (h : X = U₀ + pairForm1 (aC S) (A₁ + A) J + (1 / 2 : ℂ) * pairForm1 (aC S) (A₁ + A) (Γ (A₁ + A)) + V)
    (h1 : pairForm1 (aC S) A₁ J = 0) (h2 : pairForm1 (aC S) A₁ (Γ A) = 0) (h3 : pairForm1 (aC S) A (Γ A₁) = 0) :
    X = U₀ + pairForm1 (aC S) A J + (1 / 2 : ℂ) * pairForm1 (aC S) A (Γ A) +
      ((1 / 2 : ℂ) * pairForm1 (aC S) A₁ (Γ A₁) + V) := by
  rw [h]
  simp only [map_add, LinearMap.add_apply]
  rw [h1, h2, h3]
  ring

/-- **`eq:action-fluctuation` at the chart**: `A(e^{ia₀𝓗₁(𝔟)}U) = A(U) + ⟨𝔄, J⟩ + ½⟨𝔄, Γ𝔄⟩ + 𝖶(𝔟)`,
`𝖶(𝔟) = ½⟨𝒜₁, Γ𝒜₁⟩ + 𝖵_π(𝒜₁ + 𝔄)`, `𝔄 = H₁𝔟`, `𝒜₁ = 𝒜₁(𝔄)`. -/
theorem action_fluctuation_chart (hG : G.LieInput) {U : Cfg} {α₀ a₄ B_H C₆ r : ℝ}
    (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆ Ω)
    (hFunc : RetainedFunctionalAtBackground hG Ω U (current (aC S) hG U) r d.D)
    (hCurrent : RetainedLandauCurrentClauses hG Ω U (current (aC S) hG U))
    (hUnits : RetainedPropagatorInvertible hG Ω U)
    (hFine : IsUnit (ckern (piF1 hG (S.ef ⁻¹' Ω)) (dirichletG1Operator hG Ω U (current (aC S) hG U))))
    (hLayer : IsUnit (kerLin (ι := retainedLayerBonds S Ω) (V := lieCE hG)
      (retainedLayerGreenKernel hG U (dirichletG1 hG Ω U (current (aC S) hG U)) (ΩD := Ω))))
    (hWide : WideDom S (S.ef ⁻¹' Ω)) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hCQ : retainedFluctuationQ hG Ω U ∘ₗ retainedFluctuationCovariance hG Ω U (current (aC S) hG U) = 0)
    (hQc : ∀ A : Forms, piF1 hG (S.ef ⁻¹' Ω) A = A → ∀ c : retainedLayerBonds S Ω,
      Qseq S (fun _ => True) logM U A c.val ∈ G.lieC)
    (hΔ₂ : ∀ A C : Forms, pairForm1 (aC S) (dirichletDelta2 hG Ω U (current (aC S) hG U) A) C =
      pairForm1 (aC S) A (dirichletDelta2 hG Ω U (current (aC S) hG U) C))
    (hGJ : retainedFluctuationCovariance hG Ω U (current (aC S) hG U) (current (aC S) hG U) = 0)
    (b : Rows) (hK : retainedFunctionalGauge hG Ω U (retainedCriticalSolutionOne d b) = 0)
    (hA : landauFieldNorm U (fun _ => 1) (retainedLieProjection hG (retainedCriticalLiftOne hG U b)).val ≤ a₄)
    (hl : ∀ i x, (d.F₁ (retainedLieProjection hG (retainedCriticalLiftOne hG U b)) +
      retainedCriticalLiftOne hG U b) i x ∈ G.lieC)
    (hs : landauValueNorm (fun _ => 1) (-1) (d.F₁ (retainedLieProjection hG (retainedCriticalLiftOne hG U b)) +
      retainedCriticalLiftOne hG U b) ≤ r) :
    action (AverageHolo.moveC U (aC S • retainedCriticalSolutionOne d b)) =
      action U + pairForm1 (aC S) (retainedCriticalLiftOne hG U b) (current (aC S) hG U) +
        (1 / 2 : ℂ) * pairForm1 (aC S) (retainedCriticalLiftOne hG U b)
          ((hessLin (aC S) hG (aC_ne S) U - dirichletDeltaPi S hG (retainedFunctionalData Ω U (current (aC S) hG U)) -
            dirichletDelta2pi hG Ω U (current (aC S) hG U)) (retainedCriticalLiftOne hG U b)) +
        ((1 / 2 : ℂ) * pairForm1 (aC S) (d.F₁ (retainedLieProjection hG (retainedCriticalLiftOne hG U b)))
            ((hessLin (aC S) hG (aC_ne S) U - dirichletDeltaPi S hG (retainedFunctionalData Ω U (current (aC S) hG U)) -
              dirichletDelta2pi hG Ω U (current (aC S) hG U))
              (d.F₁ (retainedLieProjection hG (retainedCriticalLiftOne hG U b)))) +
          retainedPotentialPi hG Ω U (current (aC S) hG U) d.D
            (d.F₁ (retainedLieProjection hG (retainedCriticalLiftOne hG U b)) + retainedCriticalLiftOne hG U b)) := by
  exact combine_expansion
    (hessLin (aC S) hG (aC_ne S) U - dirichletDeltaPi S hG (retainedFunctionalData Ω U (current (aC S) hG U)) -
      dirichletDelta2pi hG Ω U (current (aC S) hG U))
    (d.F₁ (retainedLieProjection hG (retainedCriticalLiftOne hG U b))) (retainedCriticalLiftOne hG U b)
    (current (aC S) hG U)
    (action_expansion_chart hG d hFunc hCurrent b hK hl hs)
    (fixedOne_pair_current hG d hUnits hFine hLayer hGJ _ hA)
    (fixedOne_pair_Gamma_lift hG d hUnits hFine hCurrent hWide hRM hCQ hQc _ hA b)
    (lift_pair_Gamma_fixed hG d hUnits hFine hCurrent hWide hRM hCQ hQc hΔ₂ b hA)

end

end CoreLean.WalkLocal
