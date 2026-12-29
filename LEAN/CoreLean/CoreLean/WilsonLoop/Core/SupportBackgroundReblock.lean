module

public import CoreLean.WilsonLoop.Core.ExpansionFamily
public import CoreLean.WilsonLoop.Core.SupportBackgroundBase

/-!
# The background field on a support does not depend on the block size

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) describes a sequence of domains with a block
size `M`, which its walk expansions use.  The operators, the variational problem and the gauge
transformations read the sequence through its domains only.  So the background field on a support is
the same for a sequence and for the sequence reblocked to a smaller block size (upstream's
`retainedBaseReblock`, our `DomainSeq.reblock`).  In this way a theorem at a fixed block size gives
one at every larger block size.

## Main statements

* `CoreLean.RetainedVariational.admissibleTransformationWith_retainedBaseReblock`: the admissible
  transformations.
* `CoreLean.RetainedVariational.isLandauFamilyOn_retainedBaseReblock_iff`: the Landau families.
* `CoreLean.WilsonLoop.DomainSeq.IsSupportBackgroundBase.of_reblock`: the bases of the background
  field.

## References

* Core, `def:sequence`, `def:support`, `thm:background-field`, `lem:admissible-explicit`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.RetainedVariational

open Lattices SequenceIndex PairConcrete RetainedGauge WalkLocal

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {m : ℕ} (hm : m ≤ S.mM)
  (hC : RetainedBaseCells S m) {W : Set (Tor (ellT S.L S.mT))}
  {V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ} {U₀ : Config N (SequenceAverages.N0 S)}
  {B : LBond S → Matrix (Fin N) (Fin N) ℂ} {A : Form1 N (SequenceAverages.N0 S)} {ρ B₆ : ℝ}
  {φ : (LBond S → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 S)}

local notation "T" => retainedBaseReblock S m hm hC

/-- The factors of the averages do not depend on the block size (Core, `def:sequence`,
`lem:admissible-explicit`). -/
theorem admissibleFactorDataWith_retainedBaseReblock (t : TransportRule)
    (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ)
    (U V : Config N (SequenceAverages.N0 S)) (j : ℕ) :
    admissibleFactorDataWith (T) t log U V j = admissibleFactorDataWith S t log U V j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [admissibleFactorDataWith]; rw [ih]; rfl

/-- The admissible transformation of two configurations does not depend on the block size (Core,
`def:sequence`, `lem:admissible-explicit`). -/
theorem admissibleTransformationWith_retainedBaseReblock (t : TransportRule)
    (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ)
    (U V : Config N (SequenceAverages.N0 S)) :
    admissibleTransformationWith (T) t log U V = admissibleTransformationWith S t log U V := by
  funext x
  change admissibleBlockRepresentativeWith (T) t log U V (determiningBlockOfFine S x) 0 x = _
  unfold admissibleTransformationWith admissibleBlockRepresentativeWith
  rw [admissibleFactorDataWith_retainedBaseReblock hm hC]
  rfl

/-- The chart of the moves does not depend on the block size (Core, `def:sequence`). -/
theorem constraintChartMove_retainedBaseReblock (U : Config N (SequenceAverages.N0 S))
    (A : Form1 N (SequenceAverages.N0 S)) :
    constraintChartMove (T) U A = constraintChartMove S U A :=
  congrArg (AverageHolo.moveC U (aC S • A)).gauge
    (admissibleTransformationWith_retainedBaseReblock hm hC .mean _ U
      (AverageHolo.moveC U (aC S • A)))

/-- The bounds of the background field do not depend on the block size (Core, `def:sequence`). -/
theorem landauBoundOn_retainedBaseReblock_iff [NeZero N] :
    LandauBoundOn (T) hG W U₀ B₆ B A ↔ LandauBoundOn S hG W U₀ B₆ B A :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun h ↦ ⟨h.1, h.2, h.3⟩⟩

/-- The Landau families do not depend on the block size (Core, `def:sequence`). -/
theorem isLandauFamilyOn_retainedBaseReblock_iff [NeZero N] :
    IsLandauFamilyOn (T) hG W V₀ U₀ ρ B₆ φ ↔ IsLandauFamilyOn S hG W V₀ U₀ ρ B₆ φ :=
  ⟨fun h ↦ ⟨h.1, fun B hB ↦ (landauBoundOn_retainedBaseReblock_iff hm hC).1 (h.2 B hB),
    fun B hB ↦ (landauCriticalFieldOn_retainedBaseReblock_iff hm hC).1 (h.3 B hB)⟩,
  fun h ↦ ⟨h.1, fun B hB ↦ (landauBoundOn_retainedBaseReblock_iff hm hC).2 (h.2 B hB),
    fun B hB ↦ (landauCriticalFieldOn_retainedBaseReblock_iff hm hC).2 (h.3 B hB)⟩⟩

end CoreLean.RetainedVariational

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex PairConcrete RetainedGauge WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}

/-- **The background field on a support does not depend on the block size** (Core,
`def:sequence`): the operators and the variational problem read a sequence through its domains
only. -/
theorem IsSupportBackgroundBase.of_reblock {e' : ℕ} {he' : e' ≤ e} {hG : G.LieInput}
    {W : Finset (Site S.size)} {a₀v : ℝ} {V₀ : Data G S} {U₀ : GField G S.size} {ρ B₆ : ℝ}
    (h : (D.reblock e' he').IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆) :
    D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆ := by
  have hC : RetainedBaseCells D.toSeqDom e' := retained_base_cells he'
  exact
    { exists_isLandauFamilyOn := h.exists_isLandauFamilyOn.imp fun _ ↦
        (isLandauFamilyOn_retainedBaseReblock_iff he' hC).1
      isLandauUniqueOn := fun B hB _ hA _ hA' ↦ h.isLandauUniqueOn B hB
        ⟨(landauBoundOn_retainedBaseReblock_iff he' hC).2 hA.1,
          (landauCriticalFieldOn_retainedBaseReblock_iff he' hC).2 hA.2⟩
        ⟨(landauBoundOn_retainedBaseReblock_iff he' hC).2 hA'.1,
          (landauCriticalFieldOn_retainedBaseReblock_iff he' hC).2 hA'.2⟩
      supportedMinimalField := fun φ hφ B hB ↦ by
        rw [← constraintChartMove_retainedBaseReblock he' hC]
        exact h.supportedMinimalField φ
          ((isLandauFamilyOn_retainedBaseReblock_iff he' hC).2 hφ) B hB
      principalAdmissibleTransformation_mem := fun φ hφ B hB x ↦ by
        rw [principalAdmissibleTransformation,
          ← admissibleTransformationWith_retainedBaseReblock he' hC]
        exact h.principalAdmissibleTransformation_mem φ
          ((isLandauFamilyOn_retainedBaseReblock_iff he' hC).2 hφ) B hB x }

end DomainSeq

end CoreLean.WilsonLoop
