module

public import CoreLean.WilsonLoop.Core.LargeFieldInduction
public import CoreLean.WilsonLoop.Proof.CoreRun

/-!
# Extending a history run by one order — [WL] `thm:densities`, `def:construction`

## Main definitions

* `Run.snocAfter` and `Run.snocFresh` extend the two sequences by their final entries.
* `StepFrame.Run.snocOf` adds a fresh density and the result of its operation using the
  operation relation and the construction proof for the result.
* `StepFrame.Run.snoc` takes these two proofs from the full conclusion of `thm:r-operation`.
* `StepFrame.Run.IsWLPrefix` prescribes coefficients and operations up to the current order.
* `HistoryRun.ofRun` packages a run at the full horizon with its two coefficient sequences.

## Main statements

* `Run.ext` identifies runs by their two sequences.
* `Run.snoc_after` and `Run.snoc_fresh` preserve the old entries. `Run.snoc_after_last`,
  `Run.last_snoc` and `Run.snoc_fresh_last` give the new endpoints.
* `Run.truncate_snocOf` and `Run.truncate_snoc` recover the original run after extension.
* `Run.snoc_truncate` reconstructs every run of positive length from its own final step.
* `Run.isWLPrefix_zero` starts the prescription at order zero.
* `Run.IsWLPrefix.snoc` extends it with the two new coefficient equations.
* `Run.IsWLPrefix.truncate` restricts it to any shorter run.
* `HistoryRun.isWL_ofRun` combines a full prefix with the frame and operation numbers.
* `HistoryRun.IsWL.isWLPrefix` recovers the full prefix from a run of the construction.

## Implementation notes

The entry at index `j` in each coefficient sequence belongs to step `j + 1`. The prescription
does not constrain later entries. The step and operation are witnesses at the given densities.
Their existence for prescribed coefficients is a separate problem.

## References

[WL] `thm:densities`, `def:construction`, `eq:beta-split`, `eq:history-factor`.
Core `thm:inductive`, `thm:r-operation`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

namespace StepFrame.Run

variable {C : CubeSystem} {Φ : StepFrame C G} {op : ℕ → ROperationParams}
  {hL : 28 ≤ C.L} {s₀ : LumpedNumbers} {K : StepConsts G} {n : ℕ} {hn : n ≤ C.k}

/-- The two sequences determine the run of Core `thm:inductive`. -/
@[ext] theorem ext {R R' : Φ.Run op hL s₀ K n hn}
    (ha : ∀ j hj, R.after j hj = R'.after j hj)
    (hf : ∀ j hj, R.fresh j hj = R'.fresh j hj) : R = R' := by
  have ha' : R.after = R'.after := funext fun j ↦ funext (ha j)
  have hf' : R.fresh = R'.fresh := funext fun j ↦ funext (hf j)
  cases R
  cases R'
  congr

section Snoc

variable (R : Φ.Run op hL s₀ K n hn) (hk : n < C.k)
  (F A : IndexedDensity C G (n + 1) hk)

/-- Resulting densities through the new order in Core `thm:inductive`, ending at `A`. -/
def snocAfter (j : ℕ) (hj : j ≤ n + 1) : IndexedDensity C G j (hj.trans hk) :=
  if h : j ≤ n then R.after j h
  else by
    have : j = n + 1 := (Nat.le_succ_iff.mp hj).resolve_left h
    subst j
    exact A

/-- The earlier resulting densities of Core `thm:inductive` are unchanged. -/
theorem snocAfter_of_le {j : ℕ} (hj : j ≤ n) :
    R.snocAfter hk A j hj.step = R.after j hj := by
  simp only [snocAfter, dite_eq_left hj]

@[simp] theorem snocAfter_last : R.snocAfter hk A (n + 1) le_rfl = A := by
  simp only [snocAfter, dite_eq_right (Nat.not_succ_le_self n)]

/-- Fresh densities through the new order in Core `thm:inductive`, ending at `F`. -/
def snocFresh (j : ℕ) (hj : j < n + 1) :
    IndexedDensity C G (j + 1) (hj.trans_le hk) :=
  if h : j < n then R.fresh j h
  else by
    have : j = n := (Nat.lt_succ_iff_lt_or_eq.mp hj).resolve_left h
    subst j
    exact F

/-- The earlier fresh densities of Core `thm:inductive` are unchanged. -/
theorem snocFresh_of_lt {j : ℕ} (hj : j < n) :
    R.snocFresh hk F j (hj.trans_le (Nat.le_succ n)) = R.fresh j hj := by
  simp only [snocFresh, dite_eq_left hj]

@[simp] theorem snocFresh_last : R.snocFresh hk F n (Nat.lt_succ_self n) = F := by
  simp only [snocFresh, dite_eq_right (lt_irrefl n)]

variable {F A} {cstar pstar : ℝ}
  (hF : R.IsNext hk F)
  (hop : Φ.IsOperationOf hL K op s₀ F A)
  (hc : Φ.IsConstructed (operationWidth op (n + 1)) A)

/-- One order of the induction in Core `thm:inductive` for [WL] `thm:densities`.
The step starts at `R.last`. The operation supplies the two facts stored in a run. -/
def snocOf : Φ.Run op hL s₀ K (n + 1) hk where
  after := R.snocAfter hk A
  fresh := R.snocFresh hk F
  zero := by
    rw [R.snocAfter_of_le hk A n.zero_le]
    exact R.zero
  index_zero := by
    rw [R.snocAfter_of_le hk A n.zero_le]
    exact R.index_zero
  isStepOf j hj := by
    rw [R.snocAfter_of_le hk A (Nat.le_of_lt_succ hj)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
    · rw [R.snocFresh_of_lt hk F h]
      exact R.isStepOf j h
    · rw [R.snocFresh_last]
      exact hF.isStepOf
  isOperationOf j hj := by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
    · rw [R.snocFresh_of_lt hk F h, R.snocAfter_of_le hk A (Nat.succ_le_of_lt h)]
      exact R.isOperationOf j h
    · rw [R.snocFresh_last, R.snocAfter_last]
      exact hop
  after_isConstructed j hj := by
    rcases Nat.le_succ_iff.mp hj with h | rfl
    · rw [R.snocAfter_of_le hk A h]
      exact R.after_isConstructed j h
    · rw [R.snocAfter_last]
      exact hc
  fresh_isConstructed j hj := by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
    · rw [R.snocFresh_of_lt hk F h]
      exact R.fresh_isConstructed j h
    · rw [R.snocFresh_last]
      exact hF.isConstructed
  fresh_isFresh j hj := by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
    · rw [R.snocFresh_of_lt hk F h]
      exact R.fresh_isFresh j h
    · rw [R.snocFresh_last]
      exact hF.isFresh

/-- Restricting the extension built from the fields of Core `thm:inductive` recovers the run. -/
@[simp] theorem truncate_snocOf :
    (R.snocOf hk hF hop hc).truncate (Nat.le_succ n) = R := by
  apply Run.ext
  · exact fun _ hj ↦ R.snocAfter_of_le hk A hj
  · exact fun _ hj ↦ R.snocFresh_of_lt hk F hj

variable (hA : Φ.HasOperation op hL s₀ K cstar pstar F A)

/-- Extend by one step and the operation of Core `thm:r-operation`.
The resulting width is `operationWidth op (n + 1)` by definition. -/
def snoc : Φ.Run op hL s₀ K (n + 1) hk :=
  R.snocOf hk hF hA.isOperationOf hA.isConstructed

/-- Appending leaves every earlier density in [WL] `thm:densities` unchanged. -/
theorem snoc_after {j : ℕ} (hj : j ≤ n) :
    (R.snoc hk hF hA).after j hj.step = R.after j hj :=
  R.snocAfter_of_le hk A hj

/-- Appending leaves the earlier fresh densities in [WL] `thm:densities` unchanged. -/
theorem snoc_fresh {j : ℕ} (hj : j < n) :
    (R.snoc hk hF hA).fresh j (hj.trans_le (Nat.le_succ n)) = R.fresh j hj :=
  R.snocFresh_of_lt hk F hj

/-- The new fresh entry is the supplied step output ([WL] `thm:densities`). -/
@[simp] theorem snoc_fresh_last :
    (R.snoc hk hF hA).fresh n (Nat.lt_succ_self n) = F :=
  R.snocFresh_last hk F

/-- The entry at the new order is the operation output (Core `thm:r-operation`). -/
@[simp] theorem snoc_after_last :
    (R.snoc hk hF hA).after (n + 1) le_rfl = A :=
  R.snocAfter_last hk A

/-- The next step starts at the operation output (Core `thm:inductive`). -/
theorem last_snoc : (R.snoc hk hF hA).last = A :=
  R.snoc_after_last hk hF hA

/-- Restricting to the old orders undoes the extension (Core `thm:inductive`). -/
@[simp] theorem truncate_snoc :
    (R.snoc hk hF hA).truncate (Nat.le_succ n) = R :=
  R.truncate_snocOf hk hF hA.isOperationOf hA.isConstructed

end Snoc

/-- Recover any run of positive length from its preceding orders and its final entries
(Core `thm:inductive`). The run itself supplies the operation and construction proofs. -/
@[simp] theorem snoc_truncate {hk : n < C.k} (R : Φ.Run op hL s₀ K (n + 1) hk) :
    (R.truncate (Nat.le_succ n)).snocOf hk (R.isNext_truncate (Nat.lt_succ_self n))
      (R.isOperationOf n (Nat.lt_succ_self n)) (R.after_isConstructed (n + 1) le_rfl) = R := by
  apply Run.ext
  · intro j hj
    rcases Nat.le_succ_iff.mp hj with h | rfl
    · exact snocAfter_of_le _ _ _ h
    · exact snocAfter_last _ _ _
  · intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
    · exact snocFresh_of_lt _ _ _ h
    · exact snocFresh_last _ _ _

end StepFrame.Run

variable {L : ℕ} {PC : ParameterConstants L} {S : PC.TubeSetting}
  {Φ : StepFrame S.cubeSystem G} {op : ℕ → ROperationParams} {hL : 28 ≤ S.cubeSystem.L}
  {s₀ : LumpedNumbers} {K : StepConsts G} {n : ℕ} {hn : n ≤ S.k}

namespace StepFrame.Run

/-- The part of [WL] `def:construction` accumulated through order `n`. Each fresh density
has the two prescribed coefficients of `eq:history-factor`, and its operation satisfies
Core `thm:r-operation` with the common constant and the exponent of the tube. -/
def IsWLPrefix (R : Φ.Run op hL s₀ K n hn) (β βc : ℕ → ℝ) (O : ROperationConstants) : Prop :=
  ∀ j (hj : j < n),
    (R.fresh j hj).density.couplings.β (j + 1) = β j ∧
    (R.fresh j hj).density.couplings.βc (j + 1) = βc j ∧
    Φ.HasOperation op hL s₀ K O.cstar (2 * PC.p₁ - 14 * PC.r)
      (R.fresh j hj) (R.after (j + 1) hj)

/-- At order zero [WL] `thm:densities` has no steps or operations to prescribe. -/
theorem isWLPrefix_zero (R : Φ.Run op hL s₀ K 0 S.k.zero_le) (β βc : ℕ → ℝ)
    (O : ROperationConstants) : R.IsWLPrefix β βc O := by
  intro j hj
  exact (Nat.not_lt_zero j hj).elim

variable {R : Φ.Run op hL s₀ K n hn} {β βc : ℕ → ℝ} {O : ROperationConstants}

/-- Extend [WL] `eq:history-factor` by one step. The two coefficient equations at the new
order suffice once the step and operation of Core `thm:inductive` have been supplied. -/
theorem IsWLPrefix.snoc (h : R.IsWLPrefix β βc O) {hk : n < S.k}
    {F A : IndexedDensity S.cubeSystem G (n + 1) hk}
    (hF : R.IsNext hk F)
    (hA : Φ.HasOperation op hL s₀ K O.cstar (2 * PC.p₁ - 14 * PC.r) F A)
    (hβ : F.density.couplings.β (n + 1) = β n)
    (hβc : F.density.couplings.βc (n + 1) = βc n) :
    (R.snoc hk hF hA).IsWLPrefix β βc O := by
  intro j hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
  · rw [R.snoc_fresh hk hF hA hlt, R.snoc_after hk hF hA (Nat.succ_le_of_lt hlt)]
    exact h j hlt
  · rw [R.snoc_fresh_last hk hF hA, R.snoc_after_last hk hF hA]
    exact ⟨hβ, hβc, hA⟩

/-- The prescription in [WL] `eq:history-factor` restricts to all shorter prefixes. -/
theorem IsWLPrefix.truncate (h : R.IsWLPrefix β βc O) {m : ℕ} (hm : m ≤ n) :
    (R.truncate hm).IsWLPrefix β βc O :=
  fun j hj ↦ h j (hj.trans_le hm)

end StepFrame.Run

namespace ParameterConstants.TubeSetting.HistoryRun

/-- Package the full run and the two coefficient sequences of [WL] `def:construction`.
All three are retained definitionally. -/
@[simps run β βc]
def ofRun (R : Φ.Run op hL s₀ K S.k le_rfl) (β βc : ℕ → ℝ) : S.HistoryRun G where
  Φ := Φ
  op := op
  hL := hL
  s₀ := s₀
  K := K
  run := R
  β := β
  βc := βc

variable {x β βc : ℕ → ℝ} {D : DensityConstructionConstants} {O : ROperationConstants}

/-- A full prefix gives [WL] `def:construction` with the specified frame, operation numbers
and reference length. The step constants `K` are those of the given run. -/
theorem isWL_ofRun {R : Φ.Run op hL s₀ K S.k le_rfl} (h : R.IsWLPrefix β βc O)
    (hΦ : Φ.IsFor ((S.parameterSystem x).stepNumbers S.ref) D.κ D.terms.κ₀ D.terms.Ec₀ D.cθ D.ch)
    (hnum : Φ.IsOperationNumbers op PC.admissibleConstants.thresholdData O.β O.M₀ O.aStar)
    (hop : Φ.c.op = op) (hbox : Φ.c.boxSmallness = s₀.smallness) (hs : s₀ = O.s₀)
    (href : Φ.ℓr = ellT L S.mT / 2) :
    (ofRun R β βc).IsWL x D O where
  isFor := hΦ
  isOperationNumbers := hnum
  op_eq := hop
  boxSmallness_eq := hbox
  s₀_eq := hs
  refLength_eq := href
  β_eq := fun j hj ↦ (h j hj).1
  βc_eq := fun j hj ↦ (h j hj).2.1
  hasOperation := fun j hj ↦ (h j hj).2.2

/-- Conversely, a run of [WL] `def:construction` satisfies the full prefix prescription,
including when the horizon is zero. -/
theorem IsWL.isWLPrefix {R : S.HistoryRun G} (h : R.IsWL x D O) :
    R.run.IsWLPrefix R.β R.βc O :=
  fun j hj ↦ ⟨h.β_eq j hj, h.βc_eq j hj, h.hasOperation j hj⟩

end ParameterConstants.TubeSetting.HistoryRun

end CoreLean.WilsonLoop
