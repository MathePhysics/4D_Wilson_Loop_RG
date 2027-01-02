module

public import CoreLean.WilsonLoop.Core.LoopWordContinuity
public import CoreLean.WilsonLoop.Proof.DressedLoop

/-!
# Continuity of a dressed family word with varying transports

## Main statements

* `DressedLoopForm.IsFamily.continuousAt_word` gives continuity of the word of a fixed
  family at a parameter where the background field and the insertions of its members
  are continuous.
* `DressedLoopForm.continuousAt_familyTerm_of_mem` includes the interaction and the
  extension by zero in [WL] `eq:dressed-loop`. Only insertions indexed by the given
  finite set need to be continuous.
* `DressedLoopForm.continuousAt_familyTerm` applies to every finite set when the
  insertions of all groups of the form are continuous.

## Implementation notes

The family fixes the splitting of each loop. The two arguments of `familyLoopsWord`
vary together. On each complementary arc the product of the bond matrices represents
the holonomy of the varying background. On the intervals, a fixed linear isometry
places each insertion into the splitting. This also works for a group with intervals
on several loops.

These statements hold at any point of any parameter space, without a topology on
`CoreTerm.Field`. They are intended for use at the reference data in `lem:flat-values`.
Passing from individual summands to the sum requires a separate argument.

## References

* [WL] `sec:dressed-loops` (b)–(d), `eq:dressed-loop`, `lem:flat-values`.
-/

public section

open CoreLean Finset
open scoped Matrix.Norms.L2Operator TensorProduct

namespace CoreLean.WilsonLoop

/-- The word in [WL] `sec:dressed-loops` (c) is continuous at any parameter where both
the transports and the insertions are continuous. -/
theorem _root_.ContinuousAt.familyLoopsWord_apply
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {n : κ → ℕ} {𝒜 : κ → Type*} [∀ c, NormedRing (𝒜 c)] [∀ c, NormedAlgebra 𝕜 (𝒜 c)]
    {α : Type*} {X : Type*} [TopologicalSpace X] {p : X}
    {T : X → ∀ c, Fin (n c + 1) → 𝒜 c} (hT : ContinuousAt T p) (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜)
    {b : α → Finset (Σ c, Fin (n c))} {s : Finset α}
    {Y : X → ∀ W : s, ⨂[𝕜] i : b W, 𝒜 i.1.1} (hY : ContinuousAt Y p) :
    ContinuousAt (fun y ↦ familyLoopsWord τ (T y) b s (Y y)) p :=
  (continuous_familyLoopsWord_uncurry τ b s).continuousAt.comp₂ hT hY

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {k : ℕ} {t : CoreTerm C G k} {κ : Type*}

/-- The ordered product of the background transports along any fixed path in
[WL] `sec:dressed-loops` (c) is continuous wherever the background is continuous. -/
theorem CoreTerm.continuousAt_prod_map_loopTransport
    {d : κ → ℕ} {X : Type*} [TopologicalSpace X] {x : X → t.Field} {p : X}
    (π : ∀ i, UnitaryRep G (d i))
    (hU : ContinuousAt (fun y ↦ t.backgroundField (x y)) p)
    (i : κ) (l : List (Bond C.size)) :
    ContinuousAt (fun y ↦ (l.map (t.loopTransport π (x y) i)).prod) p := by
  simpa only [UnitaryRep.coe_apply_hol] using!
    (π i).continuous_toMatrix.continuousAt.comp' ((GField.continuous_hol l).continuousAt.comp' hU)

variable [DecidableEq κ] [Fintype κ] {d : κ → ℕ} {γ : κ → List (Bond C.size)}
  {a : ℂ} {hG : G.LieInput} {F : DressedLoopForm t γ (d := d)}
  {X : Type*} [TopologicalSpace X] {x : X → t.Field} {p : X}

/-- The word of a family in [WL] `sec:dressed-loops` (b)–(c) is continuous at a parameter
where the background and the insertions of the members of that family are continuous.
The hypothesis on insertions includes every species present in the family. -/
theorem DressedLoopForm.IsFamily.continuousAt_word
    {s : Finset (TermGroup C γ t.label.ord_le)} (hs : F.IsFamily s)
    (π : ∀ i, UnitaryRep G (d i))
    (hU : ContinuousAt (fun y ↦ t.backgroundField (x y)) p)
    (hY : ∀ W ∈ s, ContinuousAt (fun y ↦ F.insertionAt a hG (x y) W) p) :
    ContinuousAt (fun y ↦ F.word π a hG (x y) hs) p := by
  simp only [DressedLoopForm.word, IsArcFamily.word_apply]
  refine ContinuousAt.familyLoopsWord_apply ?_ _ ?_
  · refine continuousAt_pi.2 fun i ↦ continuousAt_pi.2 fun j ↦ ?_
    exact CoreTerm.continuousAt_prod_map_loopTransport π hU i
      ((hs.isArcFamily.isDisjointArcs.arcSplitting i).arc j)
  · refine continuousAt_pi.2 fun W ↦ ?_
    exact (hs.isArcFamily.intervalInsertion ℂ _ W.2).continuous.continuousAt.comp' (hY W W.2)

/-- The summand indexed by `s` in [WL] `eq:dressed-loop` is continuous at any parameter
where the background and the insertions of the members of `s` are continuous. The
interaction in `sec:dressed-loops` (d) is fixed. A set that fails the family condition
contributes zero. -/
theorem DressedLoopForm.continuousAt_familyTerm_of_mem
    (F : DressedLoopForm t γ (d := d)) (π : ∀ i, UnitaryRep G (d i))
    (hU : ContinuousAt (fun y ↦ t.backgroundField (x y)) p)
    {s : Finset (TermGroup C γ t.label.ord_le)}
    (hY : ∀ W ∈ s, ContinuousAt (fun y ↦ F.insertionAt a hG (x y) W) p) :
    ContinuousAt (fun y ↦ F.familyTerm π a hG (x y) s) p := by
  by_cases hs : F.IsFamily s
  · simp only [DressedLoopForm.familyTerm, dite_eq_left hs]
    exact continuousAt_const.mul (hs.continuousAt_word π hU hY)
  · simp only [DressedLoopForm.familyTerm, dite_eq_right hs, continuousAt_const]

/-- Every summand of [WL] `eq:dressed-loop` is continuous at any parameter where the
background and the insertions of all groups of the form are continuous. -/
theorem DressedLoopForm.continuousAt_familyTerm
    (F : DressedLoopForm t γ (d := d)) (π : ∀ i, UnitaryRep G (d i))
    (hU : ContinuousAt (fun y ↦ t.backgroundField (x y)) p)
    (hY : ∀ W ∈ F.groups, ContinuousAt (fun y ↦ F.insertionAt a hG (x y) W) p)
    (s : Finset (TermGroup C γ t.label.ord_le)) :
    ContinuousAt (fun y ↦ F.familyTerm π a hG (x y) s) p := by
  by_cases hs : F.IsFamily s
  · exact F.continuousAt_familyTerm_of_mem π hU fun W hW ↦ hY W (hs.1 hW)
  · simp only [DressedLoopForm.familyTerm, dite_eq_right hs, continuousAt_const]

end CoreLean.WilsonLoop
