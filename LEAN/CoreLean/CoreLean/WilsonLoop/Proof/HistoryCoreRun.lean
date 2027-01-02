module

public import CoreLean.WilsonLoop.Core.RegularValues
public import CoreLean.WilsonLoop.Core.StepFrameOperation
public import CoreLean.WilsonLoop.Proof.HistoryConstantDifference
public import CoreLean.WilsonLoop.Proof.HistoryRunExtension
public import CoreLean.WilsonLoop.Proof.HistoryRunMajorants
public import CoreLean.WilsonLoop.Proof.MatchedRun
public import CoreLean.WilsonLoop.Proof.PendingLaw
public import CoreLean.WilsonLoop.Proof.WLConstruction

/-!
# Densities of a history on a run of the Core

## Main definitions

* `FrameNumbers` collects the numbers of the radii of a frame, fixed before the choice of `γ`.
* `CoreRunNumbers` collects the numbers fixed before the choice of `γ`, those of the radii included.
* `TubeSetting.IsHistoryCoreRun` specifies a witness for one history in [WL] `thm:densities`.
  `WLConstruction.IsCoreRun` supplies the two coefficient functions of [WL] `def:construction`.

## Main statements

* `IsHistoryCoreRun.isDensity` and `IsHistoryCoreRun.hasHistory` give Core `def:density`
  with the frame's constants and histories for the tests of the run data.
* `IsHistoryCoreRun.density_couplings_eqUpTo` compares the shared data of the densities of two
  orders of the run, up to the lower order.
* `IsHistoryCoreRun.isRefCoeff_β` and `IsHistoryCoreRun.isRefCoeff_βc` say that the prescribed
  coefficients are coefficients of the families of the run, with reference length half the side.
* `IsHistoryCoreRun.hasRetainedLaws` and `IsHistoryCoreRun.hasJointLaws` forget the pending family
  in the comparison of the run with the concrete history.
* `IsHistoryCoreRun.collection_ρ₂_eq` is the third radius of Core `lem:collection-depth`.
* `HistoryRun.hasNumbersForm_zero` is Core `lem:numbers-form` for the bare density.
* `HistoryRun.IsWL.sameJointLaw_zero` starts the comparison at the bare density.
* `isHistoryCoreRun_ofRun` packages a completed run with the prescribed coefficients.

## Implementation notes

The terms of Core `thm:inductive` belong to the selected run. The concrete history keeps
separate summands of Core `eq:r-exponentiation`. We compare their sums at each label and
set of marks. Agreement at positive orders is a condition on the choice of run.
The rotation and boundary radii in Core `def:density`(v) depend on the history's couplings,
so only the common numbers are identified with the run data.

Six clauses of `IsHistoryCoreRun` state conclusions of the Core which the maintainers'
`StepFrame.Run` does not record, and which are not proved here: `couplings_eqUpTo` (Core
`thm:step-density`(ii)), `hasNumbersForm` (Core `lem:numbers-form`), `hasPendingLaws` (Core
`thm:r-operation`(i), (v), `eq:r-exponentiation`), `seqAgree` (Core `thm:step-density`: the
spaces of pairs of the frame agree with those over each step's reference sequence; proved for the
frames of the construction, `IsHistoryFrames.seqAgree`), `collectionRadii_eq` (Core
`lem:collection-depth`) and `hasOperationRadii` (Core `def:evaluation-pairs`, `thm:step-density`;
proved for the frames of a step, `exists_stepWorld_tori_radii`).
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The numbers of the radii of a frame** (Core `lem:collection-depth`, `def:evaluation-pairs`),
fixed before `γ`: those which `StepFrame.HasOperationRadii` reads. The factor `f` and the ratio `c`
also give the three collection radii `α₀ / f`, `α₁ / f` and `c α₀ / f`.

They are the numbers of the frames of the Core runs. The run data have their own `f` and `c_ρ`
(`FixedNumbers`), which are not compared with these. -/
structure FrameNumbers where
  /-- The divisor of the thresholds `α₀`, `α₁` in the radii. -/
  f : ℝ
  one_le_f : 1 ≤ f
  /-- The ratio of the third radius to the first. -/
  c : ℝ
  c_pos : 0 < c
  c_le_one : c ≤ 1
  /-- The factor of the radii of the regularity. -/
  ϖ : ℝ
  /-- The divisor `C_J` of the bounds of the currents. -/
  CJ : ℝ
  one_le_CJ : 1 ≤ CJ
  /-- The constant `C_α` in the comparison of the first two radii. -/
  Cα : ℝ
  /-- The constant of the regularity of the currents. -/
  Kreg : ℝ

/-- Numbers fixed before `γ` for the pair spaces, lumped terms and component estimates
(Core `thm:inductive`, `eq:theorem-two`, `def:left-behind`, `prop:summed-factors`), and for the
radii of the frames (Core `lem:collection-depth`, `def:evaluation-pairs`).
The box smallness in `ν` is replaced by that of the run data. -/
structure CoreRunNumbers (G : GaugeGroup N) [CompactSpace G.carrier] (L : ℕ) where
  /-- Constants for derived configurations in the spaces of pairs. -/
  P₀ : DerivedConstants G.lieInput_of_compactSpace L
  good : P₀.Good
  /-- Exponent for regular pairs. -/
  βd : ℝ
  βd_le : βd ≤ P₀.βb
  /-- The number `B_r` of the pair spaces. -/
  Br : ℝ
  /-- Numbers for the lumped terms of the operation. -/
  ν : LumpedNumbers
  /-- Bound used for the regular sums in the component estimates. -/
  E₁ : ℝ
  /-- Exponent used for these regular sums. -/
  β' : ℝ
  /-- Constant of the gain of a treated component. -/
  cstar : ℝ
  cstar_pos : 0 < cstar
  /-- Constant of the cost of a step. -/
  CS : ℝ
  one_le_CS : 1 ≤ CS
  /-- Numbers of the radii of the frames. -/
  radii : FrameNumbers

/-- Constants for Core `thm:r-operation` with the cascade parameter of [WL] `app:constants`,
the cutoff and regularity constant read at order zero, and the box smallness of `𝔇`. -/
def RunData.rOperationConstants {C : CubeSystem} {L : ℕ} (𝔇 : RunData C G)
    (F : CoreRunNumbers G L) : ROperationConstants where
  β := wlCascadeBeta
  M₀ := (𝔇.c.op 0).M₀
  aStar := (𝔇.c.op 0).aStar
  s₀ := { F.ν with smallness := 𝔇.c.boxSmallness }
  cstar := F.cstar
  cstar_pos := F.cstar_pos

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} {S : PC.TubeSetting}

/-- Forget the recorded fluctuations in a matching of the runs of [WL] `thm:densities`. -/
theorem IsMatchedRun.hasJointLaws {𝔇 : RunData S.cubeSystem G} {β : ℕ → (ℕ → ℝ) → ℝ}
    {x : ℕ → ℝ} {R : S.HistoryRun G} (h : S.IsMatchedRun 𝔇 β x R) :
    S.HasJointLaws 𝔇 β x R :=
  fun n hn ↦ (h n hn).sameJointLaw

/-- The bare density of a run has the numbers form (Core `lem:numbers-form`, at order zero). -/
theorem HistoryRun.hasNumbersForm_zero (R : S.HistoryRun G) :
    (R.density 0 (Nat.zero_le _)).density.HasNumbersForm R.Φ.c R.Φ.s.g R.op R.K.𝔫.F.γr := by
  rw [R.density_zero]
  exact Density.hasNumbersForm_initial _ _ _ _ _

namespace HistoryRun.IsWL

variable {R : S.HistoryRun G} {x : ℕ → ℝ} {K : DensityConstructionConstants}
  {O : ROperationConstants}

/-- Both runs start with the bare density of [WL] `thm:densities`. -/
theorem sameJointLaw_zero (h : R.IsWL x K O) (𝔇 : RunData S.cubeSystem G)
    (β : ℕ → (ℕ → ℝ) → ℝ) :
    (S.markedHistory 𝔇 β x 0 (Nat.zero_le _)).SameJointLaw (fun _ _ ↦ 1)
      (R.density 0 (Nat.zero_le _)).toMarkedDensity fun _ _ ↦ 1 :=
  (h.sameRecordedLaw_zero 𝔇 β).sameJointLaw

/-- At horizon zero the initial law supplies the full comparison in [WL] `thm:densities`. -/
theorem hasJointLaws_of_k_eq_zero (h : R.IsWL x K O) (hk : S.k = 0)
    (𝔇 : RunData S.cubeSystem G) (β : ℕ → (ℕ → ℝ) → ℝ) :
    S.HasJointLaws 𝔇 β x R := by
  intro n hn
  obtain rfl := Nat.eq_zero_of_le_zero (hn.trans_eq hk)
  exact h.sameJointLaw_zero 𝔇 β

/-- The operations of a run have the parameters of the history, at every order (Core
`def:history`(iii)).  This is the general form; `IsHistoryCoreRun.op_eq` is the case of a run with
all the clauses of that structure. -/
theorem op_eq_of_hasNumbersOf {𝔇 : RunData S.cubeSystem G} (h : R.IsWL x K O)
    (hN : R.HasNumbersOf 𝔇) : R.op = 𝔇.c.op :=
  h.op_eq.symm.trans (congrArg HistoryNumbers.op hN.historyNumbers_eq)

end HistoryRun.IsWL

variable (S) in
/-- A run carrying the densities of one history in [WL] `thm:densities` (Core
`thm:inductive`). The shared numbers, the estimates for the components and the reference
coefficients are required here, as in [WL] `prop:construction-admissible`,
`prop:large-field-weight` and `lem:infinite-volume`(i). So is the form of the constants of the
terms (Core `lem:numbers-form`), and the independence of the spaces of pairs of the frame from the
reference sequence (Core `def:pair-space`), and the radii of the frame at the numbers `F.radii`
(Core `lem:collection-depth`, `def:evaluation-pairs`). The laws with the pending family impose a
further comparison with the concrete measures. -/
structure IsHistoryCoreRun (𝔇 : RunData S.cubeSystem G) (K : DensityConstructionConstants)
    (F : CoreRunNumbers G L) (β₁ βc : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) (R : S.HistoryRun G) :
    Prop where
  /-- The frame, operations and fresh coefficients belong to the history. -/
  isWL : R.IsWL x K (𝔇.rOperationConstants F)
  /-- Assume shared tests, minimiser and threshold (Core `def:history`, `def:step-regions`,
  `thm:minimiser`). -/
  hasNumbersOf : R.HasNumbersOf 𝔇
  /-- Assume the frame has the construction constants of Core `thm:inductive`. -/
  isConstructionConstants : R.Φ.c.IsConstructionConstants K S.ref
  /-- Assume the relic counts of Core `def:other-terms`(iii) (used in `def:density`) for the
  reference couplings. -/
  relicNumber_eq : ∀ r, R.Φ.Sp.relicNumber r = relicCount S.cubeSystem S.ref r.1
  /-- Assume the layer parameter is `3/80` as in [WL] `app:constants`. -/
  cascade_eq : R.Φ.Pd.β = wlCascadeBeta
  /-- Assume the numbers of Core `def:pair-space` with the same `M_c` as the tests. -/
  hasNumbers : R.Φ.Pd.HasNumbers F.P₀ F.βd F.Br 𝔇.c.eMc
  /-- **The spaces of pairs do not depend on the reference sequence** (Core `def:pair-space`): those
  of the frame agree with those over the reference sequence of each step. The source uses this
  tacitly, and it holds for small radii. It is assumed here as a clause: the frames of Core
  `thm:step-density` have it (`IsHistoryFrames.seqAgree`), but `StepFrame.Run` does not record it.
  At horizon zero it is empty. -/
  seqAgree : ∀ j (hj : j < S.k), R.Φ.SeqAgree (R.Φ.atStep hj).D₀
  /-- **The first two collection radii** are `ρ_{0,i} = α_{0,i} / f` and `ρ_{1,i} = α_{1,i} / f` at
  every scale `i ≤ k` (Core `lem:collection-depth`), at the number `f` fixed before `γ`. Assumed
  here as a clause: the frames of the Core have these radii by their construction, but the
  statements about them give it only at the scales `i ≤ n` of a step `n < k`, with a number `f`
  which may depend on the step (`RegionNums.IsGood.coll₀`, `RegionNums.IsGood.coll₁`; issue #112).
  The run does not fix the radii of the last scale `k`, whose depth enters no term of the run. The
  third radius is `collection_ρ₂_eq`. -/
  collectionRadii_eq : ∀ i ≤ S.k,
    R.Φ.c.collection.ρ₀ i = R.Φ.s.α₀ i / F.radii.f ∧
      R.Φ.c.collection.ρ₁ i = R.Φ.s.α₁ i / F.radii.f
  /-- **The radii of the pairs of the constructions** (Core `def:evaluation-pairs`,
  `thm:step-density`) at the numbers fixed before `γ`. Assumed here as a clause: for the frames of a
  step `exists_stepWorld_tori_radii` gives it, with these numbers chosen before `γ`, but
  `StepFrame.Run` does not record it. -/
  hasOperationRadii : R.Φ.HasOperationRadii F.radii.f F.radii.c F.radii.ϖ F.radii.CJ F.radii.Cα
    F.radii.Kreg
  /-- Conditions for summing component factors (Core `prop:summed-factors`). -/
  exists_isSummedSystem : ∃ heM₁ : R.Φ.c.minimiser.eM₁ ≤ S.cubeSystem.mT + S.cubeSystem.k,
    R.Φ.IsSummedSystem R.op R.hL R.s₀ R.K heM₁ F.E₁ F.β' (PC.wlCreditData F.cstar F.CS)
  /-- The first coefficient is prescribed by the history ([WL] `eq:beta-definition`). -/
  β_eq : ∀ j < S.k, R.β j = β₁ j x
  /-- The collected coefficient is prescribed by the history ([WL] `eq:beta-definition`). -/
  βc_eq : ∀ j < S.k, R.βc j = βc j x
  /-- Assume that the density of order `n + 1` keeps the couplings, and the regular families and
  coefficients at the scales `j ≤ n`, of the density of order `n` (Core `thm:step-density`(ii);
  the operation keeps them all, `thm:r-operation`(ii)). `StepFrame.IsStepOf` records this only for
  the families of `𝐑`-terms, so it is carried here until the step of the Core states it. -/
  couplings_eqUpTo : ∀ n (hn : n < S.k), (R.density (n + 1) hn).density.couplings.EqUpTo
    (R.density n hn.le).density.couplings n
  /-- **The numbers form** (Core `lem:numbers-form`): in the density of every order the real part of
  the number `Ẽ` of a term is the sum of the numbers `e(i, □)` of its label, up to one constant
  common to all its terms. The Core proves this for the run which it constructs. It is assumed here
  as a clause: `StepFrame.Run` does not fix the constant `E` of a term against its boundary terms,
  so a number can pass from one to the other without a change of the density, and `Ẽ` contains only
  the first. At order zero it holds (`HistoryRun.hasNumbersForm_zero`). -/
  hasNumbersForm : ∀ n (hn : n ≤ S.k),
    (R.density n hn).density.HasNumbersForm R.Φ.c R.Φ.s.g R.op R.K.𝔫.F.γr
  /-- Reference length equal to half the side in fine lattice units. -/
  hasReferenceCoefficients : ∀ n (hn : n ≤ S.k),
    (R.density n hn).density.couplings.HasReferenceCoefficients R.Φ.c K.refCoeff
      (S.cubeSystem.size / 2) n
  /-- **Assume the laws of the history with the pending family** at every order (Core
  `thm:step-density`, `thm:r-operation`(i), (v), `eq:r-exponentiation`; Supplement
  `prop:ensemble-operation`(ii)): the run has readings of the pending family with which its retained
  states have the law of those of the history, by label and marks. The source has one sequence of
  densities, so there is nothing to compare there. At order zero it is proved
  (`HistoryRun.IsWL.samePendingLaw_zero`). At positive orders only the weaker retained laws are
  proved (`HistoryRun.IsWL.hasRetainedLaws`, `Proof/HistoryCoreRunLaw.lean`), if the run has the
  step and operation identities for functions of the retained state
  (`HistoryRun.HasRetainedIdentities`; Core `thm:r-operation`(iii), (iv)) and the operation drops no
  term of the history (`RunData.HasROperationData`). The same induction is expected to give this
  clause from identities which also read the pending family. -/
  hasPendingLaws : S.HasPendingLaws 𝔇 (β₁ + βc) x R

namespace IsHistoryCoreRun

variable {𝔇 : RunData S.cubeSystem G} {K : DensityConstructionConstants}
  {F : CoreRunNumbers G L} {β₁ βc : ℕ → (ℕ → ℝ) → ℝ} {x : ℕ → ℝ} {R : S.HistoryRun G}

/-- The run and the history have the same laws of the retained states (Core `thm:inductive`,
`eq:r-exponentiation`). -/
theorem hasRetainedLaws (h : S.IsHistoryCoreRun 𝔇 K F β₁ βc x R) :
    S.HasRetainedLaws 𝔇 (β₁ + βc) x R :=
  h.hasPendingLaws.hasRetainedLaws

/-- The run and the history have the same joint laws of the block field and the background
([WL] `thm:densities`; Core `thm:step-density`, `thm:r-operation`(i), `eq:r-exponentiation`). -/
theorem hasJointLaws (h : S.IsHistoryCoreRun 𝔇 K F β₁ βc x R) :
    S.HasJointLaws 𝔇 (β₁ + βc) x R :=
  h.hasPendingLaws.hasJointLaws h.hasNumbersOf

/-- A selected run of [WL] `thm:densities` uses the background rule of the concrete
history (Core `def:density`(i)). -/
theorem background_eq {n : ℕ} (h : S.IsHistoryCoreRun 𝔇 K F β₁ βc x R) (hn : n ≤ S.k)
    (i : (R.density n hn).density.Index) (y : ((R.density n hn).density.term i).Field) :
    ((R.density n hn).density.term i).background y =
      ((R.density n hn).density.term i).label.background 𝔇.c.cubeTest 𝔇.c.𝔱
        (((R.density n hn).density.term i).data y) :=
  R.background_eq_of_historyNumbers_eq h.hasNumbersOf.historyNumbers_eq hn i y

/-- The pair spaces and relic counts of Core `def:density` with the frame's derived
pairs and relic families. -/
theorem spaces_eq (h : S.IsHistoryCoreRun 𝔇 K F β₁ βc x R) :
    R.Φ.Sp = DensitySpaces.core R.Φ.Pd S.ref R.Φ.Sp.derivedOver R.Φ.Sp.relicFamilies := by
  have hp := h.isWL.isFor.pairs_eq
  have hl := h.isWL.isFor.layerPairs_eq
  have hr := h.relicNumber_eq
  generalize R.Φ.Sp = T at hp hl hr ⊢
  cases T
  simp only [DensitySpaces.core, DensitySpaces.mk.injEq, true_and]
  exact ⟨by funext j Y a b; exact hp .., by funext j Ω Y a b; exact hl .., funext hr⟩

/-- The third collection radius is `ρ_{2,i} = c ρ_{0,i}` at every scale `i ≤ k` (Core
`lem:collection-depth`), at the number `c` fixed before `γ`. -/
theorem collection_ρ₂_eq (h : S.IsHistoryCoreRun 𝔇 K F β₁ βc x R) {i : ℕ} (hi : i ≤ S.k) :
    R.Φ.c.collection.ρ₂ i = F.radii.c * R.Φ.c.collection.ρ₀ i := by
  rw [h.hasOperationRadii.anchor i hi, (h.collectionRadii_eq i hi).1]

/-- At every order the selected density satisfies Core `def:density` with its own
couplings and the constants of its frame ([WL] `thm:densities`(ii)). -/
theorem isDensity (h : S.IsHistoryCoreRun 𝔇 K F β₁ βc x R) (n : ℕ) (hn : n ≤ S.k) :
    (R.density n hn).density.IsDensity R.Φ.c
      (DensitySpaces.core R.Φ.Pd S.ref R.Φ.Sp.derivedOver R.Φ.Sp.relicFamilies) :=
  h.spaces_eq ▸ (R.isConstructed n hn).isStepDensity.isDensity

/-- The step exponent of [WL] `eq:history-factor` uses the sum of the prescribed coefficients. -/
theorem coeff_eq (h : S.IsHistoryCoreRun 𝔇 K F β₁ βc x R) {j : ℕ} (hj : j < S.k) :
    R.coeff x j = historyCoeff (β₁ + βc) x j := by
  simp only [HistoryRun.coeff, historyCoeff, Pi.add_apply, h.β_eq j hj, h.βc_eq j hj]

/-- The operation parameters agree at every order (Core `def:history`(iii)), a case of
`HistoryRun.IsWL.op_eq_of_hasNumbersOf`. -/
theorem op_eq (h : S.IsHistoryCoreRun 𝔇 K F β₁ βc x R) : R.op = 𝔇.c.op :=
  h.isWL.op_eq_of_hasNumbersOf h.hasNumbersOf

/-- Each field in the history set of a term has a history for the numbers of the run data
(Core `def:density`(iv)). -/
theorem hasHistory (h : S.IsHistoryCoreRun 𝔇 K F β₁ βc x R) {n : ℕ} (hn : n ≤ S.k)
    (i : (R.density n hn).density.Index) :
    ∀ y ∈ ((R.density n hn).density.term i).history,
      ((R.density n hn).density.term i).formation.HasHistory 𝔇.c.historyNumbers
        (((R.density n hn).density.term i).data y) := by
  rw [← h.hasNumbersOf.historyNumbers_eq]
  exact ((h.isDensity n hn).term i).hasHistories

/-- The operation preserves both coefficients of the fresh density at the new scale
(Core `thm:r-operation`(ii), [WL] `eq:beta-split`). -/
theorem density_β_succ (h : S.IsHistoryCoreRun 𝔇 K F β₁ βc x R) {j : ℕ} (hj : j < S.k) :
    (R.density (j + 1) hj).density.couplings.β (j + 1) = β₁ j x ∧
      (R.density (j + 1) hj).density.couplings.βc (j + 1) = βc j x := by
  rw [HistoryRun.density, (R.run.isOperationOf j hj).couplings_eq, h.isWL.β_eq j hj,
    h.isWL.βc_eq j hj]
  exact ⟨h.β_eq j hj, h.βc_eq j hj⟩

/-- `β₁_j(h)` is a coefficient of the first family of scale `j + 1` of the density of order
`j + 1`, with reference length half the side (Core `def:reference-coefficient`,
[WL] `lem:infinite-volume`(i)). -/
theorem isRefCoeff_β (h : S.IsHistoryCoreRun 𝔇 K F β₁ βc x R) {j : ℕ} (hj : j < S.k) :
    R.Φ.c.IsRefCoeff K.refCoeff (S.cubeSystem.size / 2) hj
      ((R.density (j + 1) hj).density.couplings.E (j + 1) hj) K.terms.E₀ (β₁ j x) := by
  have href := (h.hasReferenceCoefficients (j + 1) hj).β_le j hj le_rfl
  rwa [(h.density_β_succ hj).1, h.isConstructionConstants.E₀_eq] at href

/-- `β^c_j(h)` is a coefficient of the second family of scale `j + 1` of the density of order
`j + 1`, with reference length half the side (Core `eq:collected-coefficient`,
[WL] `lem:infinite-volume`(i)). -/
theorem isRefCoeff_βc (h : S.IsHistoryCoreRun 𝔇 K F β₁ βc x R) {j : ℕ} (hj : j < S.k) :
    R.Φ.c.IsRefCoeff K.refCoeff (S.cubeSystem.size / 2) hj
      ((R.density (j + 1) hj).density.couplings.Ec (j + 1) hj) (K.terms.Ec (S.ref (j + 1)))
      (βc j x) := by
  have href := (h.hasReferenceCoefficients (j + 1) hj).βc_le j hj le_rfl
  rwa [(h.density_β_succ hj).2, h.isConstructionConstants.Ec_eq (j + 1) hj] at href

/-- The density of order `n` has the couplings of every density of lower order `m`, and its regular
families and coefficients at the scales `j ≤ m` (Core `thm:step-density`(ii), iterated). -/
theorem density_couplings_eqUpTo (h : S.IsHistoryCoreRun 𝔇 K F β₁ βc x R) {m n : ℕ} (hmn : m ≤ n)
    (hn : n ≤ S.k) :
    (R.density n hn).density.couplings.EqUpTo (R.density m (hmn.trans hn)).density.couplings m := by
  induction n, hmn using Nat.le_induction with
  | base => exact .refl _
  | succ n hmn ih => exact ((h.couplings_eqUpTo n hn).mono hmn).trans (ih (Nat.le_of_succ_le hn))

end IsHistoryCoreRun

/-- Package a completed run with the history's coefficients ([WL] `def:construction`,
`thm:densities`). The frame conditions (among them the agreement of the spaces of pairs, which
`IsHistoryFrames.seqAgree` supplies, and the radii of the frame), estimates, agreement of the
couplings at lower scales, numbers form, reference coefficients and laws with the pending family are
assumed here. The two coefficient identifications hold by construction. -/
theorem isHistoryCoreRun_ofRun
    {Φ : StepFrame S.cubeSystem G} {op : ℕ → ROperationParams}
    {hL : 28 ≤ S.cubeSystem.L} {s₀ : LumpedNumbers} {K' : StepConsts G}
    {R : Φ.Run op hL s₀ K' S.k le_rfl} {𝔇 : RunData S.cubeSystem G}
    {K : DensityConstructionConstants} {F : CoreRunNumbers G L}
    {β₁ βc : ℕ → (ℕ → ℝ) → ℝ} {x : ℕ → ℝ}
    (hW : (HistoryRun.ofRun R (fun j ↦ β₁ j x) fun j ↦ βc j x).IsWL x K (𝔇.rOperationConstants F))
    (hn : (HistoryRun.ofRun R (fun j ↦ β₁ j x) fun j ↦ βc j x).HasNumbersOf 𝔇)
    (hc : Φ.c.IsConstructionConstants K S.ref)
    (hr : ∀ r, Φ.Sp.relicNumber r = relicCount S.cubeSystem S.ref r.1)
    (hβ : Φ.Pd.β = wlCascadeBeta) (hp : Φ.Pd.HasNumbers F.P₀ F.βd F.Br 𝔇.c.eMc)
    (hseq : ∀ j (hj : j < S.k), Φ.SeqAgree (Φ.atStep hj).D₀)
    (hcol : ∀ i ≤ S.k, Φ.c.collection.ρ₀ i = Φ.s.α₀ i / F.radii.f ∧
      Φ.c.collection.ρ₁ i = Φ.s.α₁ i / F.radii.f)
    (hrad : Φ.HasOperationRadii F.radii.f F.radii.c F.radii.ϖ F.radii.CJ F.radii.Cα F.radii.Kreg)
    (hs : ∃ heM₁ : Φ.c.minimiser.eM₁ ≤ S.cubeSystem.mT + S.cubeSystem.k,
      Φ.IsSummedSystem op hL s₀ K' heM₁ F.E₁ F.β' (PC.wlCreditData F.cstar F.CS))
    (hD : ∀ n (hn : n < S.k), (R.after (n + 1) hn).density.couplings.EqUpTo
      (R.after n hn.le).density.couplings n)
    (hN : ∀ n (hn : n ≤ S.k),
      (R.after n hn).density.HasNumbersForm Φ.c Φ.s.g op K'.𝔫.F.γr)
    (href : ∀ n (hn : n ≤ S.k), (R.after n hn).density.couplings.HasReferenceCoefficients Φ.c
      K.refCoeff (S.cubeSystem.size / 2) n)
    (hm : S.HasPendingLaws 𝔇 (β₁ + βc) x (HistoryRun.ofRun R (fun j ↦ β₁ j x) fun j ↦ βc j x)) :
    S.IsHistoryCoreRun 𝔇 K F β₁ βc x (HistoryRun.ofRun R (fun j ↦ β₁ j x) fun j ↦ βc j x) :=
  { isWL := hW
    hasNumbersOf := hn
    isConstructionConstants := hc
    relicNumber_eq := hr
    cascade_eq := hβ
    hasNumbers := hp
    seqAgree := hseq
    collectionRadii_eq := hcol
    hasOperationRadii := hrad
    exists_isSummedSystem := hs
    β_eq := fun _ _ ↦ rfl
    βc_eq := fun _ _ ↦ rfl
    couplings_eqUpTo := hD
    hasNumbersForm := hN
    hasReferenceCoefficients := href
    hasPendingLaws := hm }

end ParameterConstants.TubeSetting

namespace ZeroCouplingSetting.WLConstruction

open ConstructionConstants

variable {L : ℕ} [NeZero L] {P : ZeroCouplingSetting G L} {T : TermConstants}

/-- The run of [WL] `thm:densities` at a given history, with the run data and both
coefficient functions of [WL] `def:construction`, `eq:beta-definition`. -/
def IsCoreRun (w : P.WLConstruction T) (K : DensityConstructionConstants) (F : CoreRunNumbers G L)
    (S : w.PC.TubeSetting) (x : ℕ → ℝ) (R : S.HistoryRun G) : Prop :=
  S.IsHistoryCoreRun (w.runFamily.runData S) K F
    (P.historyStepBeta (w.PC.tubeThreshold S.tube S.K)) (w.βc S.K S.tube.gbar) x R

end ZeroCouplingSetting.WLConstruction

end CoreLean.WilsonLoop
