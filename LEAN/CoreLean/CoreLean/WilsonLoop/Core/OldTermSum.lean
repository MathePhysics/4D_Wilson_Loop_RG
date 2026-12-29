module

public import CoreLean.LACubeSplit
public import CoreLean.WilsonLoop.Core.OldActionTotals
public import CoreLean.WilsonLoop.Core.OldTermData
public import CoreLean.WilsonLoop.Core.StepAction
public import CoreLean.WilsonLoop.Core.StepExponentLink
public import CoreLean.WilsonLoop.Core.StepTorusFamilies

@[expose] public section

/-!
# The old terms of two families together

Core, the proof of `prop:inner-exponent`. The terms `𝐄_τ(U)` are linear in the family of regular terms and in the coefficients. The exponent of a step contains the old terms of the two families; they
are the old terms of the family `𝐄 + 𝐄_c` with the coefficients `β + β_c`, for which the couplings of a step are formed.

* `RetainedSmallField.OldTerm.value_add`: the terms of a sum of two families.
* `RetainedSmallField.OldTerm.value_congr_order`: the value of an old term depends on the family and on the coefficient of its order only.
* `HistoryTests.BoundaryChangeStep.innerExponent_eq_sum`: the exponent of the inner integral with the old terms of both families together; `innerExponent_eq_sum_of`: the same for given
  data of the old terms and a family which agrees with that of the density at the orders of the label.
-/

open Set

open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace RetainedSmallField

open Lattices SeqDom SequenceAverages

/-- **The value of an old term is linear in the family and the coefficients.** -/
theorem OldTerm.value_add {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} (hG : G.LieInput) {n : ℕ} (OD : OldTermData S n) (E E' : ℕ → TermFamily (N := N) S) (β β' : ℕ → ℝ) (τ : OldTerm S)
    (U : Config N (SequenceAverages.N0 S)) :
    τ.value hG OD (fun j X q z => E j X q z + E' j X q z) (fun j => β j + β' j) U = τ.value hG OD E β U + τ.value hG OD E' β' U := by
  rcases τ with ⟨j, X, z⟩ | ⟨j, z⟩
  · rfl
  · show -((β j + β' j : ℝ) : ℂ) * _ = -(β j : ℂ) * _ + -(β' j : ℂ) * _
    rw [Complex.ofReal_add]
    ring

/-- The sums of the differences of the old terms at two configurations, for two families. -/
theorem OldTerm.sum_sub_add {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} (hG : G.LieInput) {n : ℕ} (hn : n ≤ S.k) (OD : OldTermData S n) (E E' : ℕ → TermFamily (N := N) S) (β β' : ℕ → ℝ)
    (U V : Config N (SequenceAverages.N0 S)) :
    ∑ᶠ (τ : OldTerm S) (_ : τ.Mem OD), (τ.value hG OD E β U - τ.value hG OD E β V) + ∑ᶠ (τ : OldTerm S) (_ : τ.Mem OD), (τ.value hG OD E' β' U - τ.value hG OD E' β' V) =
      ∑ᶠ (τ : OldTerm S) (_ : τ.Mem OD), (τ.value hG OD (fun j X q z => E j X q z + E' j X q z) (fun j => β j + β' j) U -
        τ.value hG OD (fun j X q z => E j X q z + E' j X q z) (fun j => β j + β' j) V) := by
  refine (finsum_mem_add_distrib (s := {τ : OldTerm S | τ.Mem OD}) (oldTerms_finite hn OD)).symm.trans (finsum_congr fun τ => finsum_congr fun _ => ?_)
  rw [OldTerm.value_add, OldTerm.value_add]
  ring

/-- The value of an old term depends on the family and on the coefficient of its order only. -/
theorem OldTerm.value_congr_order {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {n : ℕ} {OD : OldTermData S n} {E E' : ℕ → TermFamily (N := N) S} {β β' : ℕ → ℝ}
    (hE : ∀ j, 1 ≤ j → j ≤ n → E j = E' j) (hβ : ∀ j, 1 ≤ j → j ≤ n → β j = β' j) {τ : OldTerm S} (hτ : τ.Mem OD) (U : Config N (SequenceAverages.N0 S)) :
    τ.value hG OD E β U = τ.value hG OD E' β' U := by
  cases τ with
  | triple j X z => exact congrFun (congrFun (congrFun (hE j hτ.1 hτ.2.1) X) _) z
  | pair j z => exact congrArg (fun b : ℝ => -(b : ℂ) * actionW (fun x => OD.φ j x * hBase S.L j z x) U) (hβ j hτ.1 hτ.2.1)

end RetainedSmallField

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace Blocks LatticePaths
open Lattices SeqDom SequenceIndex SequenceAverages MultiscaleAverages RetainedUnit RetainedGauge RetainedVariational RelativeAverage WalkFamilies
open RetainedSmallField WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k}
  {eM₁ R₂ : ℕ} {t : CoreTerm C G n} {σ : t.label.StepChoice hk}

/-- **The exponent of the inner integral with the old terms of both families together** (Core, the proof of `prop:inner-exponent`): the remainder with the old terms of the family `𝐄 + 𝐄_c` with the
coefficients `β + β_c`; the weight; the terms of the operation; the boundary terms and the relic terms. -/
theorem HistoryTests.BoundaryChangeStep.innerExponent_eq_sum (S : H.BoundaryChangeStep eM₁ R₂ σ) (c : DensityConstants C G) (Dc : DensityCouplings N C) (h : t.label.IsNested)
    (hφ : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → t.label.IsCutoff j hj (t.action.cutoff j)) (Nt : ℕ)
    (hW : SupportCollar S.seqDom (Site.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 '' (S.W.sites : Set (Site C.size))))
    (x : t.Field) {A : S.unitBonds → LieSpace S.P.hG}
    (hA : ∀ (μ : Fin 4) (x : Site C.size), x ∉ (t.label.step σ S.hLR).toDomainSeq.Ω 1 → x + unit _ μ ∉ (t.label.step σ S.hLR).toDomainSeq.Ω 1 →
      S.oldBackground A μ x = S.background μ x) :
    S.innerExponent t c Dc x A =
      (S.fluctRemainder A + ∑ᶠ (τ : RetainedSmallField.OldTerm S.seqDom) (_ : τ.Mem (t.label.oldTermData h σ S.hLR hφ Nt)),
        (τ.value S.P.hG (t.label.oldTermData h σ S.hLR hφ Nt) (regularTermFamily
            (t.label.step σ S.hLR).toDomainSeq fun j hj =>
            (Dc.E j hj + Dc.Ec j hj)) (fun j => Dc.β j + Dc.βc j)
            ((S.oldBackground A).toConfig.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0) -
          τ.value S.P.hG (t.label.oldTermData h σ S.hLR hφ Nt) (regularTermFamily
              (t.label.step σ S.hLR).toDomainSeq fun j hj =>
              (Dc.E j hj + Dc.Ec j hj)) (fun j => Dc.β j + Dc.βc j)
            (S.supportBackground.toConfig.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0))) +
      ((-weightedAction (nearWeight ((t.label.step σ S.hLR).toDomainSeq.Ω 1) (couplingWeight Dc.coupling t.action.cutoff n)) (S.oldBackground A).toConfig +
          weightedAction (nearWeight ((t.label.step σ S.hLR).toDomainSeq.Ω 1) (couplingWeight Dc.coupling t.action.cutoff n)) S.background.toConfig) +
        (t.action.rPart t.label (C.spacing 0) c.hG (S.oldBackground A).toConfig - t.action.rPart t.label (C.spacing 0) c.hG S.background.toConfig) +
        ((t.action.boundaryPart t.label (C.spacing 0) c.hG (S.oldBackground A).toConfig (t.fluct x) (t.pending x)
              (t.formation.boundaryFields c.boundaryParams (S.oldBackground A)) +
            t.action.relicPart t.label (C.spacing 0) c.hG (S.oldBackground A).toConfig (t.fluct x) (t.pending x)
              (t.formation.boundaryFields c.boundaryParams (S.oldBackground A))) -
          (t.action.boundaryPart t.label (C.spacing 0) c.hG S.background.toConfig (t.fluct x) (t.pending x)
              (t.formation.boundaryFields c.boundaryParams S.background) +
            t.action.relicPart t.label (C.spacing 0) c.hG S.background.toConfig (t.fluct x) (t.pending x)
              (t.formation.boundaryFields c.boundaryParams S.background)))) := by
  have hreg : regularTermFamily (t.label.step σ S.hLR).toDomainSeq (fun j hj =>
      (Dc.E j hj + Dc.Ec j hj)) =
      fun j X q z => regularTermFamily (t.label.step σ S.hLR).toDomainSeq Dc.E j X q z + regularTermFamily (t.label.step σ S.hLR).toDomainSeq Dc.Ec j X q z :=
    funext fun j => regularTermFamily_add _ _ _ j
  rw [S.innerExponent_eq c Dc h hφ Nt hW x hA, hreg, ← RetainedSmallField.OldTerm.sum_sub_add S.P.hG (hk.le : n ≤ S.seqDom.k)]
  ring

/-- **The exponent of the inner integral with given old terms**: `OD` the data of the old terms of the label, and a family and coefficients which agree with those of the density at the orders `1, …, n`. -/
theorem HistoryTests.BoundaryChangeStep.innerExponent_eq_sum_of (S : H.BoundaryChangeStep eM₁ R₂ σ)
    (c : DensityConstants C G) (Dc : DensityCouplings N C) (h : t.label.IsNested) (hφ : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → t.label.IsCutoff j hj (t.action.cutoff j)) {Nt : ℕ}
    (hW : SupportCollar S.seqDom (Site.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 '' (S.W.sites : Set (Site C.size))))
    (x : t.Field) {A : S.unitBonds → LieSpace S.P.hG}
    (hA : ∀ (μ : Fin 4) (x : Site C.size), x ∉ (t.label.step σ S.hLR).toDomainSeq.Ω 1 → x + unit _ μ ∉ (t.label.step σ S.hLR).toDomainSeq.Ω 1 → S.oldBackground A μ x = S.background μ x)
    {OD : OldTermData S.seqDom n} (hOD : OD = t.label.oldTermData h σ S.hLR hφ Nt) {E : ℕ → TermFamily (N := N) S.seqDom} {β : ℕ → ℝ}
    (hE : ∀ j, 1 ≤ j → j ≤ n → E j = regularTermFamily (t.label.step σ S.hLR).toDomainSeq
        (fun j hj => (Dc.E j hj + Dc.Ec j hj)) j) (hβ : ∀ j,
        1 ≤ j → j ≤ n → β j = Dc.β j + Dc.βc j) :
    S.innerExponent t c Dc x A =
      (S.fluctRemainder A + ∑ᶠ (τ : RetainedSmallField.OldTerm S.seqDom) (_ : τ.Mem OD),
        (τ.value S.P.hG OD E β ((S.oldBackground A).toConfig.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0) - τ.value S.P.hG OD E β (S.supportBackground.toConfig.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0))) +
      ((-weightedAction (nearWeight ((t.label.step σ S.hLR).toDomainSeq.Ω 1) (couplingWeight Dc.coupling t.action.cutoff n)) (S.oldBackground A).toConfig +
          weightedAction (nearWeight ((t.label.step σ S.hLR).toDomainSeq.Ω 1) (couplingWeight Dc.coupling t.action.cutoff n)) S.background.toConfig) +
        (t.action.rPart t.label (C.spacing 0) c.hG (S.oldBackground A).toConfig - t.action.rPart t.label (C.spacing 0) c.hG S.background.toConfig) +
        ((t.action.boundaryPart t.label (C.spacing 0) c.hG (S.oldBackground A).toConfig (t.fluct x) (t.pending x)
              (t.formation.boundaryFields c.boundaryParams (S.oldBackground A)) +
            t.action.relicPart t.label (C.spacing 0) c.hG (S.oldBackground A).toConfig (t.fluct x) (t.pending x)
              (t.formation.boundaryFields c.boundaryParams (S.oldBackground A))) -
          (t.action.boundaryPart t.label (C.spacing 0) c.hG S.background.toConfig (t.fluct x) (t.pending x)
              (t.formation.boundaryFields c.boundaryParams S.background) +
            t.action.relicPart t.label (C.spacing 0) c.hG S.background.toConfig (t.fluct x) (t.pending x)
              (t.formation.boundaryFields c.boundaryParams S.background)))) := by
  subst hOD
  rw [S.innerExponent_eq_sum c Dc h hφ Nt hW x hA]
  refine congrArg (fun z : ℂ => S.fluctRemainder A + z + _) (finsum_congr fun τ => finsum_congr fun hτ => ?_)
  rw [RetainedSmallField.OldTerm.value_congr_order hE hβ hτ, RetainedSmallField.OldTerm.value_congr_order hE hβ hτ]

end WilsonLoop

end CoreLean

end
