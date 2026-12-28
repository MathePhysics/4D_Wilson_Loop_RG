module

public import CoreLean.WilsonLoop.Core.FamilyContinuity
public import CoreLean.WilsonLoop.Lattice.CurrentAnalytic

@[expose] public section

/-!
# The terms along a holomorphic family of configurations

Core (`BALABAN_CORE.tex`), proof of `lem:collected-terms`(iii): the pairs `(U|_X, J(U)|_X)` of a holomorphic family of configurations with values in `G^c`
form a holomorphic family of pairs, since the current is a rational function of the values of the configuration; so a term which is holomorphic along the
families of its domain is a continuous function of the parameters (`PairOn.HolomorphicAlong.continuousOn_ofCurrent`).
-/

open Metric Set Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N n : ℕ} [NeZero n] {G : GaugeGroup N} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {O : Set V} {W : V → Config N n}

/-- **The pairs of a holomorphic family of configurations are a holomorphic family of pairs.** -/
theorem PairOn.differentiableOn_ofCurrent (a : ℂ) (hG : G.LieInput) (X : Finset (Site n))
    (hW : ∀ v ∈ O, ∀ μ x, AnalyticAt ℂ (fun v => (W v μ x : Matrix (Fin N) (Fin N) ℂ)) v) :
    DifferentiableOn ℂ (PairOn.toAmbient ∘ fun v => PairOn.ofCurrent a hG X (W v)) O := by
  intro v hv
  have h1 := analyticAt_pi_iff.1 (analyticAt_current a hG (hW v hv))
  refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.prodMk (differentiableAt_pi.2 fun b => ?_) (differentiableAt_pi.2 fun b => ?_))
  · exact (hW v hv b.1.1 b.1.2).differentiableAt
  · exact (analyticAt_pi_iff.1 (h1 b.1.1) b.1.2).differentiableAt

/-- **A term is continuous along a holomorphic family of configurations** with values in `G^c` whose pairs lie in its domain. -/
theorem PairOn.HolomorphicAlong.continuousOn_ofCurrent [FiniteDimensional ℂ V] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (a : ℂ)
    (hG : G.LieInput) {X : Finset (Site n)} {𝒜 : Set (PolydiscFamily (PairOn N X))} {D : Set (PairOn N X)} {f : PairOn N X → F}
    (hf : PairOn.HolomorphicAlong G 𝒜 D f) (hO : IsOpen O)
    (hW : ∀ v ∈ O, ∀ μ x, AnalyticAt ℂ (fun v => (W v μ x : Matrix (Fin N) (Fin N) ℂ)) v) (hWG : ∀ v ∈ O, ∀ μ x, W v μ x ∈ G.complexified)
    (hD : ∀ v ∈ O, PairOn.ofCurrent a hG X (W v) ∈ D) (h𝒜 : linearFamilies (fun v => PairOn.ofCurrent a hG X (W v)) O ⊆ 𝒜) :
    ContinuousOn (fun v => f (PairOn.ofCurrent a hG X (W v))) O :=
  hf.continuousOn_comp hO (PairOn.differentiableOn_ofCurrent a hG X hW) hD
    (fun v hv b => ⟨hWG v hv b.1.1 b.1.2, current_mem_lieC a hG (hWG v hv) b.1.1 b.1.2⟩) h𝒜

end CoreLean.WilsonLoop
