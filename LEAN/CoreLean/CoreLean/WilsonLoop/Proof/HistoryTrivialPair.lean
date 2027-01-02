module

public import CoreLean.WilsonLoop.Proof.HistoryLabelWeight
public import CoreLean.WilsonLoop.Proof.HistoryCoarsening
public import CoreLean.WilsonLoop.Proof.PairPresentation

/-!
# The all-small-field pair grouped by history or by label

## Main statements

* `StoppingTerms.Coarsening.termNumerator_trivialTerm_eq` identifies the numerators when
  the fibre over the trivial term is a singleton.
* `StoppingTerms.trivialPairEstimate_iff_of_coarsening` transports the estimate of the
  trivial pair across two such coarsenings.
* `ZeroCouplingSetting.WLConstruction.trivialPairEstimate_historyTerms_iff` applies this
  equivalence to the two runs with independent rescalings.

## Implementation notes

The trivial label can collect many terms of the density. It has no surviving component,
so there is just one history key above it. The same measure, tests, densities and words
then present the pair in either grouping. The bound on the excess uses the sum of the
total masses, which the two coarsenings preserve.

## References

[WL] `eq:term-integral`, `eq:term-expectation`, `thm:stopping-identity`, `eq:history-quantities`,
`prop:stopping-shells`, `sec:cauchy-proof` and Supplement `def:matched-terms`(iii).
-/

public section

open scoped NNReal

namespace CoreLean.WilsonLoop

namespace StoppingTerms

variable {W W' : ℂ} {L k r : ℕ} {A : StoppingTerms W L k} {B : StoppingTerms W' L r}

/-- On a singleton trivial fibre the numerators of [WL] `eq:term-expectation` agree
before division by the mass of `eq:term-integral`, including when that mass is zero. -/
theorem Coarsening.termNumerator_trivialTerm_eq {V : ℂ} {L' n : ℕ}
    {U : StoppingTerms V L' n} (π : U.Coarsening A)
    (hπ : π.toFun ⁻¹' {A.trivialTerm} = {U.trivialTerm}) :
    A.termNumerator A.trivialTerm = U.termNumerator U.trivialTerm := by
  rw [← π.tsum_termNumerator, hπ]
  exact tsum_singleton _ U.termNumerator

/-- Reuse the presentation of [WL] `sec:cauchy-proof` when the four integrals and
the sum of the total masses agree. -/
private theorem TrivialPairEstimate.of_eq {V V' : ℂ} {L' m n : ℕ}
    {U : StoppingTerms V L' m} {U' : StoppingTerms V' L' n} {θ : ℝ}
    (h : A.TrivialPairEstimate B θ)
    (hmA : A.mass A.trivialTerm = U.mass U.trivialTerm)
    (hmB : B.mass B.trivialTerm = U'.mass U'.trivialTerm)
    (hnA : A.termNumerator A.trivialTerm = U.termNumerator U.trivialTerm)
    (hnB : B.termNumerator B.trivialTerm = U'.termNumerator U'.trivialTerm)
    (hZ : A.totalMass + B.totalMass = U.totalMass + U'.totalMass) :
    U.TrivialPairEstimate U' θ := by
  obtain ⟨p, D, β, d, σ, hp, hD, hd, hσ⟩ := h
  rw [hZ] at hσ
  exact ⟨p.congr hmA hmB hnA hnB, D, β, d, σ, hp.congr hmA hmB hnA hnB, hD, hd, hσ⟩

/-- For coarsenings with singleton trivial fibres, the all-small-field estimate in
[WL] `sec:cauchy-proof` holds at the same rate in either grouping. -/
theorem trivialPairEstimate_iff_of_coarsening {V V' : ℂ} {L' m n : ℕ}
    {U : StoppingTerms V L' m} {U' : StoppingTerms V' L' n}
    (π : U.Coarsening A) (π' : U'.Coarsening B)
    (ha : π.toFun ⁻¹' {A.trivialTerm} = {U.trivialTerm})
    (hb : π'.toFun ⁻¹' {B.trivialTerm} = {U'.trivialTerm}) (θ : ℝ) :
    A.TrivialPairEstimate B θ ↔ U.TrivialPairEstimate U' θ := by
  have hmA := π.mass_trivialTerm_eq ha
  have hmB := π'.mass_trivialTerm_eq hb
  have hnA := π.termNumerator_trivialTerm_eq ha
  have hnB := π'.termNumerator_trivialTerm_eq hb
  have hZ := congrArg₂ (· + ·) π.totalMass_eq π'.totalMass_eq
  exact ⟨fun h ↦ h.of_eq hmA hmB hnA hnB hZ,
    fun h ↦ h.of_eq hmA.symm hmB.symm hnA.symm hnB.symm hZ.symm⟩

end StoppingTerms

namespace ZeroCouplingSetting.WLConstruction

variable {N L : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] [NeZero L]
  {P : ZeroCouplingSetting G L} {T : TermConstants} {w : P.WLConstruction T}

/-- In [WL] `sec:cauchy-proof`, the trivial pair estimate for the rescaled labels
is equivalent to that for the rescaled history keys of `eq:history-quantities`.
Each run keeps its own scale factor. This transports the estimate, including its
`prop:stopping-shells` bound, without proving the physical shell bound. -/
theorem trivialPairEstimate_historyTerms_iff {g : ℝ} (hg : 0 < g)
    (hle : g ≤ w.rg.constants.γ₀) {mT q K : ℕ} (hmq : 1 ≤ mT + q)
    (hK : w.rg.stoppingIndex g q ≤ K) (E : Ensemble (2 * L ^ (mT + q)) G)
    (DA : w.StoppingTermsData hg hle hK E)
    (DB : w.StoppingTermsData hg hle (hK.trans K.le_succ) E)
    {a b : ℝ≥0} (ha : a ≠ 0) (hb : b ≠ 0) (θ : ℝ) :
    ((w.historyTerms hg hle hmq hK E DA).smulMeasure a ha).TrivialPairEstimate
      ((w.historyTermsSucc hg hle hmq hK E DB).smulMeasure b hb) θ ↔
    ((w.stoppingTerms hg hle hmq hK E DA).smulMeasure a ha).TrivialPairEstimate
      ((w.stoppingTermsSucc hg hle hmq hK E DB).smulMeasure b hb) θ := by
  refine (StoppingTerms.trivialPairEstimate_iff_of_coarsening
    ((w.historyCoarsening hg hle hmq hK E DA).smulMeasure a ha)
    ((w.historyCoarseningSucc hg hle hmq hK E DB).smulMeasure b hb) ?_ ?_ θ).symm
  · rw [StoppingTerms.Coarsening.smulMeasure_toFun]
    exact historyCoarsening_preimage_trivialTerm hg hle hmq hK E DA
  · rw [StoppingTerms.Coarsening.smulMeasure_toFun]
    exact (w.historyCoarsening hg hle hmq (hK.trans K.le_succ) E DB).castStep_preimage_trivialTerm
      (Nat.sub_add_comm (m := 1) hK)
      (historyCoarsening_preimage_trivialTerm hg hle hmq (hK.trans K.le_succ) E DB)

end ZeroCouplingSetting.WLConstruction

end CoreLean.WilsonLoop
