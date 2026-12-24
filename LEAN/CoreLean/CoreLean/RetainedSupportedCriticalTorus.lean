module

public import CoreLean.RetainedCriticalSupportedConfigurations
public import CoreLean.RetainedCriticalSecondEquation
public import CoreLean.CubicCauchy
public import CoreLean.WalkVFacDecomp

@[expose] public section

/-! The supported critical reconstruction on the full torus. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge WalkLocal
  BlockFormDirichlet PairConcrete SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Ω" => (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "W" => (S.ef ⁻¹' Ω)

/-- On the full torus, every bond and layer row is retained. -/
theorem retained_plaquette_landau_torus_of_supported (hG : G.LieInput) (U₀ U : Cfg)
    {ε B₂ : ℝ} (h : RetainedPlaquetteLandauSupportedAt hG Ω U₀ U ε B₂) :
    RetainedLandauGaugeAt S hG Ω U₀ U ε B₂ := by
  obtain ⟨u,A,hu,_,hAdm,hA,_,hMove,hGauge,hNorm,hRows⟩ := h
  have hBond (i : Fin 4) (x : Fine) : SupportCont.BondOf W i x := ⟨Set.mem_univ _,Set.mem_univ _⟩
  refine ⟨u,A,hu,hAdm,hA,?_,hGauge,fun j hj i x hx => hNorm j hj i x hx (hBond i x),?_⟩
  · exact funext fun i => funext fun x => hMove i x (hBond i x)
  · exact funext fun c => hRows ⟨c,Set.mem_univ _,Set.mem_univ _⟩

private theorem critical_torus_lap_mem (hG : G.LieInput) (U : Cfg)
    (hU : ∀ i x, U i x ∈ G.complexified) (A : Forms) (hA : ∀ i x, A i x ∈ G.lieC)
    (i : Fin 4) (x : Fine) : Lap (aC S) U (A i) x ∈ G.lieC := by
  have hFw (j : Fin 4) (y : Fine) : Dfw (aC S) U j (A i) y ∈ G.lieC := by
    unfold Dfw
    exact (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sub_mem
      (GaugeGroup.Ad_mem_lieC hG (hU j y) (hA i _)) (hA i y))
  simp only [Lap, Dbw]
  refine (G.lieCSubmodule hG).sum_mem fun j _ => ?_
  exact (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sub_mem
    (GaugeGroup.Ad_mem_lieC hG (G.complexified.inv_mem (hU j _)) (hFw j _)) (hFw j x))

/-- On the whole torus, the supported operators use the original
divergence and second differences. The same two fixed maps give the
torus critical-configuration theorem at the same constants. -/
theorem retained_critical_torus_of_supported (hG : G.LieInput) (U : Cfg)
    (hU : ∀ i x, U i x ∈ G.complexified) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    {α a₄ B_H C₆ a₅ B₅ : ℝ} (d : RetainedCriticalSolutionData hG U α a₄ B_H C₆)
    (h : RetainedPlaquetteCriticalSupportedConclusion hG Ω U d.D d.F₀ d.F₁ α a₅ B₅) :
    RetainedCriticalConfigurationsAt hG U α a₄ B_H C₆ a₅ B₅ := by
  let P := piF1 hG W
  let R := RsD S hG (fun _ => True) (fun z : Matˣ => LogM (z : Mat)) U 1 W
  have hGauge (A : Forms) (hP : P A = A) :
      (R ∘ₗ retainedFluctuationDs hG Ω U) A = (R ∘ₗ Ds1L (aC S) U) A := by
    have hp : piF1 hG Set.univ A = A := by simpa only [P,Set.preimage_univ] using hP
    have hDs : retainedFluctuationDs hG Ω U A = Ds1L (aC S) U A := by
      simp only [retainedFluctuationDs,Set.preimage_univ,LinearMap.comp_apply,
        Ds1L_scale_pi S hG U hU,hp]
    simp only [LinearMap.comp_apply,hDs]
  have hCrit (V : Cfg) : SupportedCriticalField S hG W (restrictSupport S W V) ↔ CriticalField S hG V :=
    (retained_support_critical_iff S hG W (fun _ _ _ _ => Set.mem_univ _) hRM V).symm
  obtain ⟨hForward,hConverse,hZero⟩ := h
  refine ⟨d,?_,?_,?_⟩
  · intro b hb hnb A
    obtain ⟨hEq,hPA,hReal,hRD,hQ,hCritical,hBounds⟩ := hForward b hb hnb
    have hLie (i : Fin 4) (x : Fine) := G.lie_subset_lieC (hReal i x)
    have hDs : P (Ds2 (aC S) U (D1 (aC S) U A)) = Ds2 (aC S) U (D1 (aC S) U A) :=
      retained_critical_torus_piF1 hG _ (Ds2_mem (aC S) hG hU (D1_mem (aC S) hG hU hLie))
    have hLap : P (fun i => Lap (aC S) U (A i)) = (fun i => Lap (aC S) U (A i)) :=
      retained_critical_torus_piF1 hG _ (critical_torus_lap_mem hG U hU A hLie)
    change landauFieldNorm U (fun _ => 1) A +
        landauValueNorm (fun _ => 1) (-3) (P (Ds2 (aC S) U (D1 (aC S) U A))) +
        landauValueNorm (fun _ => 1) (-3) (P (fun i => Lap (aC S) U (A i))) ≤ _ at hBounds
    rw [hDs,hLap] at hBounds
    exact ⟨hEq,hReal,(hGauge A hPA).symm.trans hRD,hQ,(hCrit _).mp hCritical,hBounds⟩
  · intro A hReal hRD hN hCritical
    have hPA : P A = A := retained_critical_torus_piF1 hG A (fun i x => G.lie_subset_lieC (hReal i x))
    exact hConverse A hPA hReal ((hGauge A hPA).trans hRD) hN ((hCrit _).mpr hCritical)
  · intro hc
    exact hZero ((hCrit U).mpr hc)

end

end CoreLean.RetainedVariational
