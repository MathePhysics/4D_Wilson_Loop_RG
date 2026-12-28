module

public import CoreLean.WilsonLoop.Core.OldTermFunctions

@[expose] public section

/-!
# Old terms which do not depend on the pending variables

Core, `def:other-terms`(iii) and the proof of `thm:step-density`(iii): a new term depends on the pending variables of the relic regions only through the old terms which it reads.
So the sets and the functions of an old term which is free of the pending variables are the same at all their values.

* `OldTerm.fn_pending`: the function of the term.
* `OldTerm.isRead_pending`: the set of the arguments at which a step reads the term.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField SequenceOperators RetainedAdmissiblePair

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {j : ℕ} {hG : G.LieInput} {S : SeqDom} {P : Type*} {n : ℕ} {o : OldTerm N S n P} {hj : o.j ≤ j} {c α : ℝ}
  {Xd Zs : Set (Tor (ellT S.L S.mT))} {β ts E : ℝ}

/-- **The function of an old term which is free of the pending variables** is the same at all their values. -/
theorem OldTerm.fn_pending (h : o.B.PendingFree o.X) (fl : ScaleForms N (SequenceAverages.N0 S)) (p p' : P) (x : RepArgs N (SequenceAverages.N0 S) j) :
    o.fn hG hj fl p Xd x = o.fn hG hj fl p' Xd x := by
  have e : ∀ H, (x.moveBase hG hj).fn hG o.B o.geo o.Sd o.X fl p (bondsSet S Xd) H = (x.moveBase hG hj).fn hG o.B o.geo o.Sd o.X fl p' (bondsSet S Xd) H :=
    fun _ => (h fl p p').2 _ _ _
  funext H
  unfold OldTerm.fn
  rw [e H, e 0]

/-- **The arguments at which a step reads such a term** are the same at all values of the pending variables. -/
theorem OldTerm.isRead_pending (h : o.B.PendingFree o.X) (fl : ScaleForms N (SequenceAverages.N0 S)) (p p' : P) :
    {x | o.IsRead hG hj c α fl p Xd Zs β ts E x} = {x | o.IsRead hG hj c α fl p' Xd Zs β ts E x} := by
  have k : ∀ p p' x, o.IsRead hG hj c α fl p Xd Zs β ts E x → o.IsRead hG hj c α fl p' Xd Zs β ts E x := fun p p' x hx =>
    ⟨hx.support, hx.D_mem, hx.r_mem, hx.field, hx.bonds, fun H hH t ht h1 h2 =>
      have k1 := hx.dom H hH t ht h1 h2
      ⟨k1.1, (h fl p p').1 ▸ k1.2.1, k1.2.2⟩⟩
  exact Set.ext fun x => ⟨k p p' x, k p' p x⟩

end CoreLean.WilsonLoop

end
