module

public import CoreLean.RAF12
public import CoreLean.RAF10
public import CoreLean.RAF22
public import CoreLean.RetainedBondProjection

@[expose] public section

/-! # `prop:action-fluctuation`, RAF23: the pairing as a continuous bilinear map

* `pairCLM`, `pairCLM_apply`: `⟨·, ·⟩` at `a₀`.
* `liftProj_apply`: the projected lift of the layer data. -/

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational
open MultiscaleAverages LatticePaths RetainedInteriorStraddling WalkLocal
open PairConcrete BlockFormDirichlet CompressedInverse SequenceOperators ConcretePairing SFBounds
open Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Ω" => (Set.univ : Set Torus)
local notation "Rows" => (retainedLayerBonds S Ω → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "logM" => (fun W : Matˣ => LogM (W : Mat))

/-- The pairing `⟨·, ·⟩` at `a₀` as a continuous bilinear map. -/
def pairCLM (S : SeqDom) : Forms →L[ℂ] Forms →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (Forms →ₗ[ℂ] ℂ) ≃ₗ[ℂ] (Forms →L[ℂ] ℂ)).toLinearMap ∘ₗ pairForm1 (aC S))

omit [NeZero N] in
theorem pairCLM_apply (X Y : Forms) : pairCLM S X Y = pairForm1 (aC S) X Y := rfl

theorem liftProj_apply (hG : G.LieInput) {ΩD : Set Torus} (U : Cfg) (b : retainedLayerBonds S ΩD → Mat) :
    liftProj hG U b = retainedLieProjection hG (retainedCriticalLiftOne hG U b) := rfl

end

end RetainedUnit
end CoreLean
