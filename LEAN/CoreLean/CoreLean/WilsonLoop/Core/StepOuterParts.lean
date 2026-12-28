module

public import CoreLean.WilsonLoop.Core.StepPartsOuter
public import CoreLean.WilsonLoop.Core.StepPolymerSum

@[expose] public section

/-!
# The outer potentials and the numbers `P(X)` as parts of a boundary term

Core, `eq:new-boundary-term` and the proof of `prop:boundary-potentials-pairs`: the potentials of the domains `Y` of the scale `n` are collected at the domains `X = Y'` of the
next scale, so a term of `X` is a finite sum of potentials.

* `HasPart.remainderTerm`: the collected potentials.
* `HasPart.outerPotential`: the outer potential of a domain `Y`, from the combined potential of the step and the potential of the tail.
* `HasPart.stepPolymer`: the numbers `P(X)`, from their seven terms.
-/

open Finset
open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  RetainedVariational RetainedSmallField GaugeGroup GaugeGroup.LieSpace WalkFamilies Cubes CubeGrid DomainSeq
open WalkFamilies.ActStep

namespace HasPart

variable {N m j : ℕ} [NeZero N] [NeZero m] {G : GaugeGroup N} {P : Type*} {Z W : Finset (Site m)} {Rb : Fin j → Set (Fin 4 × Site m)} {An : Finset (Site m)}
  {𝒜 : ScaleForms N m → P → Set (BdArgs N m j Z)} {Ω : Type*} {Fl : Ω → ScaleForms N m} {p : Ω → P} {t : Ω → BdArgs N m j Z} {free : Prop}

section Outer

variable {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD)

/-- **The collected potentials**: if the potentials of the domains `Y` with `Y' = X` have parts, then so has their sum. -/
theorem remainderTerm {H : CubeGrid (SequenceAverages.N0 (walkSeq S n mw hmw hC))} {v : Ω → Finset A.cubes.Idx → ℂ} {b : Finset A.cubes.Idx → ℝ} {X : Finset H.Idx}
    (h : ∀ Y ∈ domains A.cubes.num, CubeGrid.activityCentre A.cubes H Y = X → HasPart G W Rb An 𝒜 Fl p t free (fun ω => v ω Y) (b Y)) :
    HasPart G W Rb An 𝒜 Fl p t free (fun ω => A.remainderTerm H (v ω) X) (∑ Y ∈ (domains A.cubes.num).filter (fun Y => CubeGrid.activityCentre A.cubes H Y = X), b Y) :=
  HasPart.sum _ fun Y hY => h Y (mem_filter.1 hY).1 (mem_filter.1 hY).2

/-- **The outer potential of a domain `Y`**: `v` is the potential of the step at the outer field, needed for the domains which do not meet `Λ'` only, and `T` that of
the tail. -/
theorem outerPotential {Λ₀ Λ' : Finset (scaleGrid S (n + 1)).Idx} {bv V T : Ω → Finset (scaleGrid S n).Idx → ℂ} {Y : Finset (scaleGrid S n).Idx} {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁)
    (h₁ : IsConn Y → Disjoint (gset S n Y) (gset S (n + 1) Λ') →
      HasPart G W Rb An 𝒜 Fl p t free (fun ω => (if Meets Λ₀ Y then bv ω Y else 0) + V ω Y) b₁)
    (h₂ : HasPart G W Rb An 𝒜 Fl p t free (fun ω => T ω Y) b₂) :
    HasPart G W Rb An 𝒜 Fl p t free (fun ω => A.outerPotential Λ₀ Λ' (bv ω) (V ω) (T ω) Y) (b₁ + b₂) := by
  refine ((HasPart.ite (c := IsConn Y ∧ Disjoint (gset S n Y) (gset S (n + 1) Λ')) hb₁ fun hc => h₁ hc.1 hc.2).add h₂).congr (fun ω => ?_) le_rfl
  unfold ActStep.outerPotential
  refine congrArg (· + T ω Y) ?_
  by_cases hc : IsConn Y ∧ Disjoint (gset S n Y) (gset S (n + 1) Λ')
  · rw [ite_eq_left hc, ite_eq_left hc]
    refine congrArg (· + V ω Y) ?_
    by_cases hm : Meets Λ₀ Y
    · rw [ite_eq_left hm, ite_eq_left ⟨hm, hc.2⟩]
    · rw [ite_eq_right hm, ite_eq_right fun h => hm h.1]
  · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right fun h => hc ⟨h.1.1, h.2⟩, add_zero]

end Outer

section Polymer

variable [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ}
  {ℓ : Label C n} {σ : ℓ.StepChoice hk} (S : Ω → H.BoundaryChangeStep eM₁ R₂ σ) (Λ : Finset (C.r (n + 1) hk).Idx)
  {rM : ℝ} {F : ActNums} {hj : ∀ ω, n + 1 ≤ (S ω).seqDom.k} {mw : ℕ} {hmw : ∀ ω, mw ≤ (oldSeq (S ω).seqDom n).mM}
  {hC : ∀ ω, RetainedBaseCells (oldSeq (S ω).seqDom n) mw} {γ CD : ℝ} {ΩD : ∀ ω, Set (Tor (ellT (S ω).seqDom.L (S ω).seqDom.mT))} [∀ ω, Fact ((S ω).seqDom.IsWide (ΩD ω))]
  (A : ∀ ω, ActStep (S ω).P.hG rM F (hj ω) (hmw ω) (hC ω) (ΩD ω) γ CD)

/-- **The numbers `P(X)`** (Core, `eq:new-boundary-term`): if the seven terms have parts, then so has `P(X)`. -/
theorem stepPolymer {Ea Ed : Ω → Finset (C.pi (n + 1) hk).Idx → ℂ} {Λ₀ Λ' : ∀ ω, Finset (scaleGrid (S ω).seqDom (n + 1)).Idx}
    {bv V T : ∀ ω, Finset (scaleGrid (S ω).seqDom n).Idx → ℂ} {vR vW : ∀ ω, Finset (A ω).cubes.Idx → ℂ} {Aout : ∀ ω, σ.outerBonds Λ → LieSpace (S ω).P.hG}
    {X : Finset (C.pi (n + 1) hk).Idx} {b₁ b₂ b₃ b₄ b₅ b₆ b₇ : ℝ} (h₁ : HasPart G W Rb An 𝒜 Fl p t free (fun ω => Ea ω X) b₁)
    (h₂ : HasPart G W Rb An 𝒜 Fl p t free (fun ω => Ed ω X) b₂) (h₃ : HasPart G W Rb An 𝒜 Fl p t free (fun ω => ((S ω).jacobianFactorPolymer X : ℂ)) b₃)
    (h₄ : HasPart G W Rb An 𝒜 Fl p t free
      (fun ω => (A ω).remainderTerm (stepGrid (S ω).seqDom (hj ω)) ((A ω).outerPotential (Λ₀ ω) (Λ' ω) (bv ω) (V ω) (T ω)) X) b₄)
    (h₅ : HasPart G W Rb An 𝒜 Fl p t free (fun ω => (A ω).remainderTerm (stepGrid (S ω).seqDom (hj ω)) (vR ω) X) b₅)
    (h₆ : HasPart G W Rb An 𝒜 Fl p t free (fun ω => (A ω).remainderTerm (stepGrid (S ω).seqDom (hj ω)) (vW ω) X) b₆)
    (h₇ : HasPart G W Rb An 𝒜 Fl p t free (fun ω => ((S ω).jacobianPolymer Λ (Aout ω) X : ℂ)) b₇) :
    HasPart G W Rb An 𝒜 Fl p t free (fun ω => (S ω).stepPolymer Λ (A ω) (Ea ω) (Ed ω) (Λ₀ ω) (Λ' ω) (bv ω) (V ω) (T ω) (vR ω) (vW ω) (Aout ω) X)
      (b₁ + b₂ + b₃ + b₄ + b₅ + b₆ + b₇) :=
  ((((((h₁.add h₂).add h₃).add h₄).add h₅).add h₆).add h₇).congr (fun _ => rfl) le_rfl

end Polymer

end HasPart

end CoreLean.WilsonLoop

end
