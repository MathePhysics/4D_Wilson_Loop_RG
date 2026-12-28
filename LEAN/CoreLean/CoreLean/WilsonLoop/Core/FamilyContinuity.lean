module

public import CoreLean.WilsonLoop.Core.PairFamilies
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-!
# Continuity along holomorphic families

Core (`BALABAN_CORE.tex`), proof of `lem:collected-terms`(iii): "the right side is continuous by holomorphy along these families". A function of the pairs
which is holomorphic along the families of a class `𝒜` in a set `D` is continuous along every holomorphic map `ψ` of a ball of a complex space of
finite dimension into `D`, if the compositions of `ψ` with the affine coordinates belong to `𝒜` (`PairOn.HolomorphicAlong.continuousOn_comp`).
-/

open Metric Set Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N n : ℕ} [NeZero n] {X : Finset (Site n)} {G : GaugeGroup N} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- The families which a map `ψ` gives by complex linear coordinates in a set `O`. -/
def linearFamilies (ψ : V → PairOn N X) (O : Set V) : Set (PolydiscFamily (PairOn N X)) :=
  {φ | ∃ L : (Fin φ.dim → ℂ) →L[ℂ] V, φ.toFun = ψ ∘ L ∧ MapsTo L φ.domain O}

/-- **A function holomorphic along the families of a class is continuous along a holomorphic map** whose linear families belong to the class. -/
theorem PairOn.HolomorphicAlong.continuousOn_comp {𝒜 : Set (PolydiscFamily (PairOn N X))} {D : Set (PairOn N X)} {f : PairOn N X → F}
    (hf : PairOn.HolomorphicAlong G 𝒜 D f) {ψ : V → PairOn N X} {O : Set V} (hO : IsOpen O)
    (hψ : DifferentiableOn ℂ (PairOn.toAmbient ∘ ψ) O) (hD : ∀ v ∈ O, ψ v ∈ D) (hG : ∀ v ∈ O, (ψ v).MemComplexified G)
    (h𝒜 : linearFamilies ψ O ⊆ 𝒜) : ContinuousOn (f ∘ ψ) O := by
  intro v₀ hv₀
  let L : V ≃L[ℂ] (Fin (Module.finrank ℂ V) → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_fin_fun])
  have h1 : IsOpen (L.symm ⁻¹' O) := hO.preimage L.symm.continuous
  have h2 : L v₀ ∈ L.symm ⁻¹' O := by rw [mem_preimage, L.symm_apply_apply]; exact hv₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 h1 _ h2
  let φ : PolydiscFamily (PairOn N X) := ⟨Module.finrank ℂ V, L v₀, fun _ => r, ψ ∘ L.symm⟩
  have hdom : φ.domain ⊆ L.symm ⁻¹' O := fun z hz => hball (mem_ball_iff_norm.2 ((pi_norm_lt_iff hr).2 fun i => mem_ball_iff_norm.1 (mem_polydisc.1 hz i)))
  have hφ : φ.IsHolomorphic PairOn.toAmbient := hψ.comp L.symm.differentiable.differentiableOn hdom
  have h3 : DifferentiableOn ℂ (f ∘ φ.toFun) φ.domain :=
    hf φ (h𝒜 ⟨(L.symm : (Fin (Module.finrank ℂ V) → ℂ) →L[ℂ] V), rfl, hdom⟩) hφ fun z hz => ⟨hD _ (hdom hz), hG _ (hdom hz)⟩
  have h4 : L v₀ ∈ φ.domain := mem_polydisc.2 fun i => mem_ball_self hr
  have h5 : ContinuousAt (f ∘ φ.toFun) (L v₀) := (h3.differentiableAt (φ.isOpen_domain.mem_nhds h4)).continuousAt
  have h6 : ContinuousAt ((f ∘ φ.toFun) ∘ L) v₀ := ContinuousAt.comp h5 L.continuous.continuousAt
  refine (h6.congr (Filter.Eventually.of_forall fun v => ?_)).continuousWithinAt
  show f (ψ (L.symm (L v))) = f (ψ v)
  rw [L.symm_apply_apply]

end CoreLean.WilsonLoop
