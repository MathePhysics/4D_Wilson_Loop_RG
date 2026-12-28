module

public import CoreLean.GridTransport
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Algebra.Lie.TraceForm
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

@[expose] public section

/-! # `lem:second-entry`, SE1: the identity grid map

The identity map of a set `X` of fine sites of a sequence is a grid map of `X` (`GridMap.idMap`, the case `isId` of
`def:grid-maps`). Its transport of a function on a set `Y` is the function on `Y ∩ X` and the default value elsewhere
(`GridMap.idMap_transport`); a quadruple and its transport agree on `Y ∩ X` (`GridMap.idMap_transportQuad_eqOn`). With
it the transports of the families of `lem:walk-locality` become statements in one setting: the terms read the
quadruple and the argument on their region only.
-/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages

variable {N : ℕ}

/-- **The identity grid map of a set `X`.** -/
def GridMap.idMap (S : SeqDom) (n : ℕ) (X : Set (Site (SequenceAverages.N0 S))) : GridMap S S n X where
  map := id
  σ := 1
  isId := true
  id_spec := fun _ => ⟨rfl, fun _ _ _ => rfl⟩
  lift := fun x μ => ((x μ).val : ℤ)
  v := 0
  corner := 0
  side := 0
  lift_spec := fun h => absurd h (by decide)
  lift_box := fun h => absurd h (by decide)
  side_lt := fun h => absurd h (by decide)
  v_dvd := fun h => absurd h (by decide)
  map_spec := fun h => absurd h (by decide)

@[simp] lemma GridMap.idMap_map (S : SeqDom) (n : ℕ) (X : Set (Site (SequenceAverages.N0 S)))
    (x : Site (SequenceAverages.N0 S)) : (GridMap.idMap S n X).map x = x := rfl

/-- **The transport of the identity map**: the function on `Y ∩ X`, the default value elsewhere. -/
lemma GridMap.idMap_transport (S : SeqDom) (n : ℕ) (X Y : Set (Site (SequenceAverages.N0 S))) {α : Type*} (d : α)
    (f : Site (SequenceAverages.N0 S) → α) (y : Site (SequenceAverages.N0 S)) :
    (GridMap.idMap S n X).transport Y d f y = if y ∈ Y ∩ X then f y else d := by
  unfold GridMap.transport
  split_ifs with h hy hy
  · have hs := h.choose_spec
    simp only [GridMap.idMap_map] at hs
    exact congrArg f hs.2
  · exact absurd (by obtain ⟨x, hx, rfl⟩ := h; exact hx) hy
  · exact absurd ⟨y, hy, rfl⟩ h
  · rfl

/-- **A quadruple and its transport by the identity map agree on `Y ∩ X`.** -/
lemma GridMap.idMap_transportQuad_eqOn (S : SeqDom) (n : ℕ) (X Y : Set (Site (SequenceAverages.N0 S)))
    (Φ : Quad S N) : ((GridMap.idMap S n X).transportQuad Y Φ).EqOn Φ (Y ∩ X) := by
  refine ⟨fun x hx => ?_, fun μ x hx _ => ⟨?_, ?_⟩, fun μ ν x hx _ _ _ => ?_⟩ <;>
    simp only [GridMap.transportQuad, GridMap.idMap_transport, hx, ↓reduceIte] <;> rfl

end GridMaps
end CoreLean
