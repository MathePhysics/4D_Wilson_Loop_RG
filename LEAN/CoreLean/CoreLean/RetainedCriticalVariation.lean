module

public import CoreLean.RetainedCriticalConverse
public import CoreLean.RetainedVariationalStationarity
public import CoreLean.RetainedLinearisingPairNorms

@[expose] public section

/-! Differentiating the exact fixed-data curve at a regular critical configuration. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators ConcretePairing
  PairConcrete RetainedVariational RetainedGauge BlockFormDirichlet SFBounds Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "Ω" => (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "logM" => (fun W : Matˣ => LogM (W : Mat))
local notation "Q[" U "]" => Qseq S (fun _ => True) logM U
local notation "𝑣[" A "]" => landauValueNorm (fun _ => 1) (-1) A
local notation "⟪" A ", " B "⟫" => pairForm1 (aC S) A B

/-- First variation of the physical linearised action on the actual
Dirichlet domain. -/
theorem retained_critical_moved_action_first_variation (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg)
    {a₃ : ℝ} (D : Forms → retainedLayerBonds S ΩD → Mat)
    (A δ : Lie[hG]) (hA : 𝑣[A.val] < a₃)
    (hFunc : RetainedFunctionalAtBackground hG ΩD U (current (aC S) hG U) a₃ D)
    (hN : AnalyticAt ℂ (fun X : Lie[hG] => retainedPotential hG ΩD U (current (aC S) hG U) D X.val) A) :
    let J := current (aC S) hG U
    let Δ := hessLin (aC S) hG (aC_ne S) U - dirichletDelta2 hG ΩD U J
    let N₀ := retainedPotentialGradient hG (fun X : Lie[hG] => retainedPotential hG ΩD U J D X.val) A
    let T (B : Forms) := B - retainedLinearisingHpi hG ΩD U J (D B)
    ⟪A.val, Δ δ.val⟫ = ⟪δ.val, Δ A.val⟫ →
    HasDerivAt (fun t : ℝ => action (expMul (aC S) (T (A.val + (t : ℂ) • δ.val)) U))
      ⟪δ.val, J + Δ A.val + N₀⟫ 0 := by
  intro J Δ N₀ T hSymm
  let B : Forms →L[ℂ] Forms →L[ℂ] ℂ := (pairForm1 (aC S)).toContinuousBilinearMap
  let C := (Δ : Forms →ₗ[ℂ] Forms).toContinuousLinearMap
  let L (t : ℂ) := A.val + t • δ.val
  let Lₗ (t : ℂ) : Lie[hG] := A + t • δ
  let Φ (X : Lie[hG]) := retainedPotential hG ΩD U J D X.val
  have hL : HasDerivAt L δ.val 0 := by
    simpa only [L, id_eq, one_smul] using ((hasDerivAt_id (0 : ℂ)).smul_const δ.val).const_add A.val
  have hL₀ : L 0 = A.val := by simp [L]
  have hΔ : HasDerivAt (fun t => C (L t)) (Δ δ.val) 0 := C.hasFDerivAt.comp_hasDerivAt 0 hL
  have hLinear : HasDerivAt (fun t => B (L t) J) (B δ.val J) 0 := by
    have h := B.hasDerivAt_of_bilinear (fun _ => hL) (fun _ => hasDerivAt_const 0 J)
    simpa only [map_zero, zero_add] using h
  have hQuadratic : HasDerivAt (fun t => (1 / 2 : ℂ) * B (L t) (C (L t))) (⟪δ.val, Δ A.val⟫) 0 := by
    have h := (B.hasDerivAt_of_bilinear (fun _ => hL) (fun _ => hΔ)).const_mul (1 / 2 : ℂ)
    rw [hL₀] at h
    change HasDerivAt _ ((1 / 2 : ℂ) * (⟪A.val, Δ δ.val⟫ + ⟪δ.val, Δ A.val⟫)) 0 at h
    rw [hSymm] at h
    convert h using 1 <;> ring
  have hPotential : HasDerivAt (fun t : ℂ => Φ (Lₗ t)) ⟪δ.val, N₀⟫ 0 :=
    retainedPotentialGradient_direction hG hN δ
  have hAll := (((hLinear.const_add (action U)).add hQuadratic).add hPotential)
  have hd : HasDerivAt (fun t : ℂ => action (expMul (aC S) (T (L t)) U))
      ⟪δ.val, J + Δ A.val + N₀⟫ 0 := by
    rw [map_add, map_add]
    refine hAll.congr_of_eventuallyEq ?_
    have hNbh : ∀ᶠ t : ℂ in 𝓝 0, 𝑣[L t] < a₃ := by
      have hCont : ContinuousAt (fun t => ‖retainedLinearisingFineScale S (L t)‖) 0 :=
        ((retainedLinearisingFineScale S).continuous.continuousAt.comp hL.continuousAt).norm
      have hA₀ : ‖retainedLinearisingFineScale S (L 0)‖ < a₃ := by
        rw [hL₀, retainedLinearisingFineScale_norm]
        exact hA
      exact (hCont.eventually_lt continuousAt_const hA₀).mono fun t ht =>
        (retainedLinearisingFineScale_norm (L t)) ▸ ht
    filter_upwards [hNbh] with t ht
    have hLie (i : Fin 4) (x : Site (SequenceAverages.N0 S)) : L t i x ∈ G.lieC :=
      (Lₗ t).property i x
    have hFormula := (hFunc.1 (L t) hLie ht.le).1
    rw [sub_self,map_zero,add_zero] at hFormula
    exact hFormula
  exact hd.comp_ofReal

private theorem retained_critical_action_first_variation (hG : G.LieInput) (U : Cfg)
    {α₀ a₄ B_H C₆ a₃ : ℝ} (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆)
    (A δ : Lie[hG]) (hA : 𝑣[A.val] < a₃)
    (hFunc : RetainedFunctionalAtBackground hG Ω U (current (aC S) hG U) a₃ d.D)
    (hN : AnalyticAt ℂ (fun X : Lie[hG] => retainedPotential hG Ω U (current (aC S) hG U) d.D X.val) A) :
    let J := current (aC S) hG U
    let Δ := hessLin (aC S) hG (aC_ne S) U - dirichletDelta2 hG Ω U J
    let N₀ := retainedPotentialGradient hG (fun X : Lie[hG] => retainedPotential hG Ω U J d.D X.val) A
    ⟪A.val, Δ δ.val⟫ = ⟪δ.val, Δ A.val⟫ →
    HasDerivAt (fun t : ℝ => action (constraintChartMove S U
      (retainedCriticalTransform d (A.val + (t : ℂ) • δ.val))))
      ⟪δ.val, J + Δ A.val + N₀⟫ 0 := by
  intro J Δ N₀ hSymm
  let L (t : ℂ) := A.val + t • δ.val
  have hRayReal := retained_critical_moved_action_first_variation hG Ω U d.D A δ hA hFunc hN hSymm
  have hEq (t : ℝ) : action (constraintChartMove S U (retainedCriticalTransform d (L t))) =
      action (expMul (aC S) (retainedCriticalTransform d (L t)) U) := by
    rw [constraintChartMove_action]
    congr 1
    funext i x
    simp only [AverageHolo.moveC, expMul, Pi.smul_apply, smul_smul]
  exact hRayReal.congr_of_eventuallyEq (Eventually.of_forall hEq)

/-- The actual analytic line with fixed linear average produces a real
curve in the physical data fibre, whose critical derivative vanishes. -/
theorem retained_critical_kernel_variation_of_chart (hG : G.LieInput) (U : Cfg)
    {α₀ a₄ B_H C₆ a₃ ρ : ℝ} (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆)
    (A δ : Lie[hG]) (hA : ∀ i x, A.val i x ∈ G.lie) (hδ : ∀ i x, δ.val i x ∈ G.lie)
    (hQδ : Q[U] δ.val = 0) (hV : 𝑣[A.val] < ρ)
    (hρ : ρ ≤ min a₃ (retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B))
    (hT : ∀ X : Forms, (∀ i x, X i x ∈ G.lie) → 𝑣[X] < ρ →
      (∀ i x, retainedCriticalTransform d X i x ∈ G.lie) ∧
      relativeAverage S U (retainedCriticalTransform d X) = Q[U] X)
    (hChart : ∀ X : Forms, (∀ i x, X i x ∈ G.lie) → 𝑣[X] < ρ →
      let Γ := constraintChartMove S U
      LatticeKappa.IsGField G (Γ (retainedCriticalTransform d X)) ∧
      (∀ i x, AnalyticAt ℂ (fun B => (Γ B i x : Mat)) (retainedCriticalTransform d X)) ∧
      ∀ Y : Forms, (∀ i x, Y i x ∈ G.lie) → 𝑣[Y] < ρ →
        relativeAverage S U (retainedCriticalTransform d X) =
          relativeAverage S U (retainedCriticalTransform d Y) →
        layerData S (Γ (retainedCriticalTransform d X)) = layerData S (Γ (retainedCriticalTransform d Y)))
    (hCrit : StationaryInDataFibre S G (constraintChartMove S U (retainedCriticalTransform d A.val)))
    (hFunc : RetainedFunctionalAtBackground hG Ω U (current (aC S) hG U) a₃ d.D)
    (hN : AnalyticAt ℂ (fun X : Lie[hG] => retainedPotential hG Ω U (current (aC S) hG U) d.D X.val) A) :
    let J := current (aC S) hG U
    let Δ := hessLin (aC S) hG (aC_ne S) U - dirichletDelta2 hG Ω U J
    let N₀ := retainedPotentialGradient hG (fun X : Lie[hG] => retainedPotential hG Ω U J d.D X.val) A
    ⟪A.val, Δ δ.val⟫ = ⟪δ.val, Δ A.val⟫ →
    ⟪δ.val, J + Δ A.val + N₀⟫ = 0 := by
  intro J Δ N₀ hSymm
  let L (t : ℂ) := A.val + t • δ.val
  let T := retainedCriticalTransform d
  let ψ := constraintChartMove S U
  let Γ (t : ℝ) := ψ (T (L t))
  have hL₀ : L 0 = A.val := by simp [L]
  have hL : AnalyticAt ℂ L 0 := (analyticAt_const (v := A.val)).add (analyticAt_id.smul analyticAt_const)
  have hCT : AnalyticAt ℂ T A.val := by
    have hAna := d.linearising.analytic A.val (hV.le.trans (hρ.trans (min_le_right _ _)))
    have hH := (retainedLinearisingHpi hG Ω U J).toContinuousLinearMap.analyticAt (d.D A.val)
    exact analyticAt_id.sub (hH.comp hAna)
  have hChartAt := hChart A.val hA hV
  have hΓ₀ : Γ 0 = ψ (T A.val) := by simp [Γ, L]
  have hΓ (i : Fin 4) (x : Site (SequenceAverages.N0 S)) :
      ContDiffAt ℝ 1 (fun t => (Γ t i x : Mat)) 0 := by
    have hc : AnalyticAt ℂ (fun t : ℂ => (ψ (T (L t)) i x : Mat)) 0 := by
      have hcomp := hCT.comp_of_eq hL hL₀
      exact (hChartAt.2.1 i x).comp_of_eq hcomp (congrArg T hL₀)
    have hcd : ContDiffAt ℂ 1 (fun t : ℂ => (ψ (T (L t)) i x : Mat)) 0 := hc.contDiffAt
    have hReal : ContDiffAt ℝ 1 (fun t : ℂ => (ψ (T (L t)) i x : Mat)) (Complex.ofRealCLM (0 : ℝ)) := hcd.restrict_scalars ℝ
    exact hReal.comp 0 (Complex.ofRealCLM.contDiff.contDiffAt)
  have hNear : ∀ᶠ t : ℝ in 𝓝 0, 𝑣[L t] < ρ := by
    have hScale : ContinuousAt (fun t : ℂ => retainedLinearisingFineScale S (L t))
        (Complex.ofRealCLM (0 : ℝ)) :=
      (retainedLinearisingFineScale S).continuous.continuousAt.comp hL.continuousAt
    have hCont : ContinuousAt (fun t : ℝ => ‖retainedLinearisingFineScale S (L t)‖) 0 :=
      (hScale.comp Complex.ofRealCLM.continuous.continuousAt).norm
    have hAt : ‖retainedLinearisingFineScale S (L (0 : ℝ))‖ < ρ := by
      rw [Complex.ofReal_zero, hL₀, retainedLinearisingFineScale_norm]
      exact hV
    exact (hCont.eventually_lt continuousAt_const hAt).mono fun t ht =>
      (retainedLinearisingFineScale_norm (L t)) ▸ ht
  have hFibre : ∀ᶠ t : ℝ in 𝓝 0, Γ t ∈ DataFibre S G (layerData S (ψ (T A.val))) := by
    filter_upwards [hNear] with t ht
    have hReal (i : Fin 4) (x : Site (SequenceAverages.N0 S)) : L t i x ∈ G.lie :=
      hG.add_mem _ (hA i x) _ (G.smul_mem_lie (hδ i x) t)
    have hEq : relativeAverage S U (T (L t)) = relativeAverage S U (T A.val) := by
      rw [(hT _ hReal ht).2, (hT _ hA hV).2]
      change Q[U] (A.val + (t : ℂ) • δ.val) = Q[U] A.val
      rw [map_add, map_smul, hQδ, smul_zero, add_zero]
    have hh := hChart (L t) hReal ht
    exact ⟨hh.1, hh.2.2 A.val hA hV hEq⟩
  have hd := retained_critical_action_first_variation hG U d A δ
    (hV.trans_le (hρ.trans (min_le_left _ _))) hFunc hN hSymm
  exact hd.deriv.symm.trans (hCrit Γ hΓ₀ hΓ hFibre)

end

end CoreLean.WalkLocal
