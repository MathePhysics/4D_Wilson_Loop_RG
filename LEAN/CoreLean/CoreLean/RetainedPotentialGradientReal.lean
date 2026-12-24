module

public import CoreLean.RetainedPotentialGradient
public import CoreLean.RetainedLandauOperatorsReal
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

/-! Reality of the physical gradient of a real scalar potential. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages PairConcrete ConcretePairing SFBounds
  SupportCont Filter Topology
open scoped Classical Matrix.Norms.L2Operator Topology

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG

/-- The gradient is real if the holomorphic potential is real locally
along every real direction. The trace test only uses a single real bond. -/
theorem retainedPotentialGradient_real_of_lines (hG : G.LieInput)
    {f : Lie[hG] → ℂ} {A : Lie[hG]} (hf : AnalyticAt ℂ f A)
    (hReal : ∀ B : Lie[hG], (∀ i x, B.val i x ∈ G.lie) →
      ∀ᶠ t : ℝ in 𝓝 0, (f (A + (t : ℂ) • B)).im = 0) :
    ∀ i x, retainedPotentialGradient hG f A i x ∈ G.lie := by
  let Y := retainedPotentialGradient hG f A
  have hYL (i : Fin 4) (x : Fine) : Y i x ∈ G.lieC := by
    let Λ := (fderiv ℂ f A).comp (retainedLieProjection hG)
    let l := ((Λ : Forms →ₗ[ℂ] ℂ).comp
      ((LinearMap.single ℂ (fun _ : Fin 4 => Fine → Mat) i).comp
        ((LinearMap.single ℂ (fun _ : Fine => Mat) x).comp (GaugeGroup.lieCSubmodule hG).subtype)))
    change (aC S ^ 4)⁻¹ • (((trEquiv hG).symm l : GaugeGroup.lieCSubmodule hG) : Mat) ∈ G.lieC
    exact (GaugeGroup.lieCSubmodule hG).smul_mem _ ((trEquiv hG).symm l).property
  have hPair (B : Lie[hG]) (hB : ∀ i x, B.val i x ∈ G.lie) :
      (pairForm1 (aC S) B.val Y).im = 0 := by
    have hC := retainedPotentialGradient_direction hG hf B
    have hD : HasDerivAt (fun t : ℝ => f (A + (t : ℂ) • B)) (pairForm1 (aC S) B.val Y) 0 :=
      hC.comp_ofReal
    have hIm := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hD
    have hZero : HasDerivAt (fun t : ℝ => (f (A + (t : ℂ) • B)).im) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (hReal B hB)
    exact hIm.unique hZero
  apply lie_of_pair_real S hG hYL
  intro B hB
  let b : Lie[hG] := ⟨B,fun i x => GaugeGroup.lie_subset_lieC (hB i x)⟩
  rw [pairForm1_symm]
  exact hPair b hB
end

end CoreLean.WalkLocal
