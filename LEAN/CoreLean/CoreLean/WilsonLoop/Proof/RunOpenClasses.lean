module

public import CoreLean.WilsonLoop.Proof.HistoryRunAgreement

/-!
# The pairs of the constructions in the open classes of a history run

## Main statements

* `RegularFamily.Agrees.mono_pairs` restricts the two sets of pairs of Core
  `eq:small-domain-agreement` independently.
* `HistoryRun.StepWitness.derivedOver_subset_openOver`: on the step frame the pairs of Core
  `def:derived-terms`, with their gauge fields, lie in the open class for the R families of the
  step.
* `HistoryRun.density_rTerms_of_le`: the R families of a run do not change after their order.
* `HistoryRun.StepWitness.openOver_density_eq`: the open class at scale `j + 1` of the frame of the
  run, for the R families of every later density, is that of the frame of the step.
* `HistoryRun.StepWitness.derivedOver_subset_density_openOver`: the same pairs lie in the open class
  of the frame of the run, for the R families of every later density.

## Implementation notes

The open class at scale `j + 1` reads the R families only through scale `j`. These entries survive
the step and all later steps and operations unchanged, so the inclusion on the step frame passes to
the frame of the run.

The gauge fields are kept in the inclusions. The cell identity asks for pairs over the gauge field
`1`, which an inclusion of the pairs alone does not give.

The pairs of Core `def:derived-terms` are those of `derivedOver`, which asks for a join to a real
pair: the join is part of the formation of the pairs of the constructions (Core `lem:real-point`;
MathePhysics/4D_Wilson_Loop_RG#114). The proofs use only `HasClass.derivedOver_subset`.

## References

Core `def:derived-terms`, `thm:step-density`(ii)–(iii), `thm:r-operation`(ii),
`lem:polarisation-covering`, `eq:small-domain-agreement`. Supplement `lem:cell-identity`,
`lem:free-field-pairs`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

/-- Core `eq:small-domain-agreement` persists when the sets of pairs on the two tori
are restricted independently on each domain. -/
theorem RegularFamily.Agrees.mono_pairs {n n' : ℕ} [NeZero n] [NeZero n']
    {π c : CubeGrid n} {π' c' : CubeGrid n'} {E : RegularFamily N π c}
    {E' : RegularFamily N π' c'} {P Q : PairSets N π} {P' Q' : PairSets N π'} {r : ℕ}
    (ha : E.Agrees E' P P' r) (h : ∀ X ∈ Cubes.domains π.num, Q X ⊆ P X)
    (h' : ∀ X ∈ Cubes.domains π'.num, Q' X ⊆ P' X) :
    E.Agrees E' Q Q' r := by
  intro X hX X' hX' τ hτ q hq q' hq'
  exact ha X hX X' hX' τ hτ q (h X hX hq) q' (h' X' hX' hq')

namespace ParameterConstants.TubeSetting.HistoryRun

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {L : ℕ} {PC : ParameterConstants L} {S : PC.TubeSetting} {j : ℕ} {hj : j < S.k}

/-- On the step frame the pairs of Core `def:derived-terms`, with their gauge fields, lie in the
open class for the R families of the step. Only the old entries of Core `thm:step-density`(ii) are
needed. The step witness `w` is assumed here (expected from Core `thm:step-density`). -/
theorem StepWitness.derivedOver_subset_openOver {R : S.HistoryRun G} (w : R.StepWitness hj)
    (X : Finset (S.cubeSystem.pi (j + 1) hj).Idx) :
    (R.Φ.atStep hj).Sp.derivedOver (j + 1) hj X ⊆
      torusOver (R.Φ.atStep hj).D₀ hj ((R.Φ.atStep hj).openOver w.rTerms (j + 1)) X := by
  have hr : ∀ i (hi : i ≤ S.k), 1 ≤ i → i < j + 1 →
      (R.Φ.atStep hj).IsRFamily hi (w.rTerms i hi) := by
    intro i hi h₁ h₂
    rw [w.rTerms_of_ne hi h₂.ne]
    exact (R.isConstructed j hj.le).isStepDensity.isRFamily_atStep hj i hi h₁
      (Nat.le_of_lt_succ h₂)
  exact w.world.classes.derivedOver_subset (Rf := w.rTerms) (m := j + 1) hj hr X

/-- The R families of a run at the scales up to `m` are the same in the densities of order `m` and
of every later order (Core `thm:step-density`(ii), `thm:r-operation`(ii)). -/
theorem density_rTerms_of_le (R : S.HistoryRun G) {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ S.k)
    {i : ℕ} (hi : i ≤ S.k) (him : i ≤ m) :
    (R.density n hn).rTerms i hi = (R.density m (hmn.trans hn)).rTerms i hi := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hk' : k < S.k := by omega
    exact ((R.run.isOperationOf k hk').rTerms_eq i hi (by omega)).trans
      (((R.run.isStepOf k hk').rTerms_eq i hi (by omega)).trans (ih hk'.le))

/-- The open class at the scale `j + 1` of the frame of the run, for the R families of any density
of order `n ≥ j`, is that of the frame of the step, for any families `T` which are those of the
density of order `j` at the scales up to `j` (Core `thm:step-density`(ii)). Two instances of `T` are
the families of that density and `w.rTerms`. The step witness `w` is assumed here (expected from
Core `thm:step-density`). -/
theorem StepWitness.openOver_density_eq {R : S.HistoryRun G} (w : R.StepWitness hj) {n : ℕ}
    (hn : n ≤ S.k) (hjn : j ≤ n) {T : ∀ i (hi : i ≤ S.k), RTermFamily N (S.cubeSystem.pi i hi)}
    (hT : ∀ i hi, i ≤ j → T i hi = (R.density j hj.le).rTerms i hi) :
    R.Φ.openOver (R.density n hn).rTerms (j + 1) = (R.Φ.atStep hj).openOver T (j + 1) :=
  (StepFrame.openOver_withSeq w.seqAgree hj).symm.trans
    (w.world.classes.openOver_congr hj
      (fun i hi hij ↦ (R.density_rTerms_of_le hjn hn hi hij).trans (hT i hi hij).symm) le_rfl)

/-- The pairs of Core `def:derived-terms` on the step frame, with their gauge fields, lie in the
open class on the frame of the run, for the R families of any density of order `n ≥ j + 1`. The step
witness `w`, with its agreement `seqAgree` of the classes of the two frames, is assumed here
(expected from Core `thm:step-density`). -/
theorem StepWitness.derivedOver_subset_density_openOver {R : S.HistoryRun G}
    (w : R.StepWitness hj) {n : ℕ} (hn : n ≤ S.k) (hjn : j + 1 ≤ n)
    (X : Finset (S.cubeSystem.pi (j + 1) hj).Idx) :
    (R.Φ.atStep hj).Sp.derivedOver (j + 1) hj X ⊆
      torusOver R.Φ.D₀ hj (R.Φ.openOver (R.density n hn).rTerms (j + 1)) X := by
  rw [w.openOver_density_eq hn (Nat.le_of_succ_le hjn) fun i hi hij ↦
    w.rTerms_of_ne hi (Nat.lt_succ_of_le hij).ne]
  exact w.derivedOver_subset_openOver X

end ParameterConstants.TubeSetting.HistoryRun

end CoreLean.WilsonLoop

end
