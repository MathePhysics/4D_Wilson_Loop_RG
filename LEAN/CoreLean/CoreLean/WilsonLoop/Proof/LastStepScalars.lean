module

public import CoreLean.WilsonLoop.Proof.InductiveStepAssembly

/-!
# The scalars of the last step of a form — [WL] `eq:scalar-bounds`, `eq:step-identity`

A step of the induction of [WL] `thm:inductive-step` changes the scalar part of a dressed loop in
one place: the exponent receives a new constant and the local terms of the step.  The clauses of
the class which read these scalars are collected in one predicate, and the other clauses are those
of the form with any other scalars of its last step.  For a regrouped form, the scalar bounds
and the logarithms of the reference partition function and the recovered step factor suffice
to complete the form.

## Main definitions

* `FullDressedLoopForm.IsLastScalarBound`: the clauses of `DressedLoopForm.IsDressed` on a
  constant and on the local terms of the last step.

## Main statements

* `FullDressedLoopForm.IsFullyDressed.withScalars` preserves the strong class under a change to
  scalars with these bounds. `IsFullyDressedAtEndpoint.withScalars` preserves the endpoint choice.
* `FullDressedLoopForm.mul_exp_exponent_withScalars` proves the exponential identity used in
  `InductiveStepData.hasFlatPart_of_isFullyDressed` and in the completion of a regrouped form.
* `IsRegroupedForm.hasFlatPart_of_lastScalarBound` gives the flat part of a regrouped form.
  `IsRegroupedForm.isNewForm_withScalars` completes the form with the specified scalars.

## References

* [WL] `def:dressed-loop`(iv), `eq:scalar-bounds`, `lem:term-bound`, `sec:assembly`,
  `thm:flat-part`, `eq:step-identity`, `eq:recover-step`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

namespace FullDressedLoopForm

variable {Λ : ℝ} {C : CubeSystem} {k : ℕ} {t : CoreTerm C G (k + 1)} {κ : Type*} [DecidableEq κ]
  {d : κ → ℕ} {γ : κ → List (Bond C.size)}

/-- **The bounds of the scalars of the last step** ([WL] `def:dressed-loop`(iv),
`eq:scalar-bounds`): the clauses of `DressedLoopForm.IsDressed` at the order `k + 1` on a constant
`a` and on the local terms `e` of the step `k + 1`, for the bounds `b` of that order. -/
structure IsLastScalarBound (t : CoreTerm C G (k + 1)) (γ : κ → List (Bond C.size))
    (c : DressedLoopConstants Λ) (b : DressedLoopBounds) (a : ℂ)
    (e : Multiset (TaggedGroup (C.groupGrid t.label.ord_le (Fin.last k)) γ ℕ) → ℂ) : Prop where
  /-- The constant is at most `Σ_{j ≤ k + 1} ε_j`, the second bound of `eq:scalar-bounds`. -/
  norm_constant_le : ‖a‖ ≤ b.constBound
  /-- The local terms converge absolutely. -/
  summable_localTerm : Summable fun X ↦ ‖e X‖
  /-- There are no local terms on a term without large-field regions. -/
  localTerm_eq_zero : t.label.NoLargeFields → ∀ X, e X = 0
  /-- The first bound of `eq:scalar-bounds`, at every traversal `𝔫` of the step. -/
  tsum_localTerm_le : ∀ 𝔫 : κ × ℕ,
    ∑' X, {X : Multiset (TaggedGroup (C.groupGrid t.label.ord_le (Fin.last k)) γ ℕ) |
      ∃ W ∈ X, 𝔫 ∈ W.traversals C.M}.indicator (fun X ↦ ‖e X‖) X ≤ b.localBound (k + 1)
  /-- The cost of the local terms per cube of side `M R_{k+1}` of `Z_{k+1}` (the proof of
  `lem:term-bound`; `DressedLoopForm.IsDressed.tsum_localTerm_le_rCubeCount`). -/
  tsum_localTerm_le_rCubeCount : ∑' X, ‖e X‖ ≤
    c.Cblock * (C.M * C.R (k + 1)) * b.localBound (k + 1) *
      C.rCubeCount (k + 1) (t.label.Z (k + 1))

/-- The zero scalars satisfy the bounds of the last step, for nonnegative bounds. -/
theorem IsLastScalarBound.zero (t : CoreTerm C G (k + 1)) (γ : κ → List (Bond C.size))
    (c : DressedLoopConstants Λ) {b : DressedLoopBounds} (hb : b.Nonneg) :
    IsLastScalarBound t γ c b 0 0 where
  norm_constant_le := by simpa using hb.constBound
  summable_localTerm := by simp
  localTerm_eq_zero _ _ := rfl
  tsum_localTerm_le _ := by simpa using hb.localBound (k + 1)
  tsum_localTerm_le_rCubeCount := by
    simpa using mul_nonneg (mul_nonneg (mul_nonneg c.Cblock_nonneg (by positivity))
      (hb.localBound (k + 1))) (Nat.cast_nonneg _)

/-- The exponential identity of [WL] `eq:step-identity` for any form whose last local terms
vanish, as assumed here (expected from `eq:regrouped`). The logarithms of the reference
partition function and the factor `ρ` are assumed here (expected from `eq:exact-factorisation`,
`thm:flat-part`, `prop:r-flat-part` and `eq:recover-step`). -/
theorem mul_exp_exponent_withScalars {F : FullDressedLoopForm t γ (d := d)}
    (hlast : ∀ X, F.localTerm (Fin.last k) X = 0) {ℓ r ρ : ℂ}
    {e : Multiset (TaggedGroup (C.groupGrid t.label.ord_le (Fin.last k)) γ ℕ) → ℂ}
    (hΞ : Complex.exp (ℓ + ∑' X, e X) = F.referenceGas.partitionFunction)
    (hr : Complex.exp r = ρ) :
    ρ * Complex.exp (F.withScalars (F.constant + ℓ - r) e).exponent =
      F.referenceGas.partitionFunction * Complex.exp F.exponent := by
  rw [← hr, ← hΞ, ← Complex.exp_add, ← Complex.exp_add, exponent_withScalars,
    DressedLoopForm.exponent, Fin.sum_univ_castSucc]
  simp only [hlast, tsum_zero]
  congr 1
  ring

variable [Fintype κ] {F : FullDressedLoopForm t γ (d := d)} {π : ∀ c, UnitaryRep G (d c)}
  {c : DressedLoopConstants Λ} {s : ℂ} {hG : G.LieInput} {a₀ a : ℂ}
  {e₀ e : Multiset (TaggedGroup (C.groupGrid t.label.ord_le (Fin.last k)) γ ℕ) → ℂ}

/-- **The class of dressed loops under a change of the scalars of the last step** ([WL]
`def:dressed-loop`): the clauses on the groups and on the earlier local terms do not read these
scalars. -/
theorem isDressed_withScalars {b : DressedLoopBounds}
    (h : (F.withScalars a₀ e₀).toDressedLoopForm.IsDressed π c b s hG)
    (he : IsLastScalarBound t γ c b a e) :
    (F.withScalars a e).toDressedLoopForm.IsDressed π c b s hG :=
  { h with
    norm_constant_le := he.norm_constant_le
    summable_localTerm := Fin.lastCases
      (by simpa only [localTerm_withScalars_last] using he.summable_localTerm)
      fun j ↦ by
        simpa only [localTerm_withScalars_castSucc] using h.summable_localTerm j.castSucc
    localTerm_eq_zero := fun hZ ↦ Fin.lastCases
      (by simpa only [localTerm_withScalars_last] using he.localTerm_eq_zero hZ)
      fun j ↦ by
        simpa only [localTerm_withScalars_castSucc] using h.localTerm_eq_zero hZ j.castSucc
    tsum_localTerm_le := Fin.lastCases
      (by simpa only [localTerm_withScalars_last, Fin.val_last] using he.tsum_localTerm_le)
      fun j ↦ by
        simpa only [localTerm_withScalars_castSucc] using h.tsum_localTerm_le j.castSucc
    tsum_localTerm_le_rCubeCount := Fin.lastCases
      (by simpa only [localTerm_withScalars_last, Fin.val_last]
        using he.tsum_localTerm_le_rCubeCount)
      fun j ↦ by
        simpa only [localTerm_withScalars_castSucc]
          using h.tsum_localTerm_le_rCubeCount j.castSucc }

variable {bs : ℕ → DressedLoopBounds}

/-- **The strong class under a change of the scalars of the last step** (`isDressed_withScalars`):
the clauses which it adds read only the groups. -/
theorem IsFullyDressed.withScalars (h : (F.withScalars a₀ e₀).IsFullyDressed π c bs s hG)
    (he : IsLastScalarBound t γ c (bs (k + 1)) a e) :
    (F.withScalars a e).IsFullyDressed π c bs s hG :=
  { h with toIsDressed := isDressed_withScalars h.toIsDressed he }

/-- **The strong class with the production exponent of [WL] `sec:assembly` under a change of the
scalars of the last step**. The production exponent depends only on the groups, so the endpoint
choice is preserved for all scalars satisfying `IsLastScalarBound`. -/
theorem IsFullyDressedAtEndpoint.withScalars
    (h : (F.withScalars a₀ e₀).IsFullyDressedAtEndpoint π c bs s hG)
    (he : IsLastScalarBound t γ c (bs (k + 1)) a e) :
    (F.withScalars a e).IsFullyDressedAtEndpoint π c bs s hG where
  toIsFullyDressed := h.toIsFullyDressed.withScalars he
  hasProductionTheta := h.hasProductionTheta

end FullDressedLoopForm

namespace ParameterConstants.ChainRunSetting.InductiveStepData

variable [CompactSpace G.carrier] [NeZero N] {L : ℕ} [NeZero L] {PC : ParameterConstants L}
  {P : ZeroCouplingSetting G L} {eMc : ℕ} {O : OldTestsConstants}
  {Hc : HistoryPlaquetteConstants} {Z : PC.ChainRunSetting G P eMc O Hc}
  {Λstar : ℝ} {γs : StoppingCouplingBound} {c : DressedRunConstants Λstar PC.A₁ PC.p₀} {q : ℕ}
  {E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G} {n : ℕ} {h : n + 1 ≤ Z.k}
  {D : Z.InductiveStepData Λstar γs c q E n h}

/-- **A flat part from logarithms** ([WL] `eq:step-identity`). Suppose the last local terms of
`F` vanish and replacing them by `e` and the constant by `F.constant + ℓ - r` gives a form in
the strong class. These conditions are assumed here (expected from `eq:regrouped` and
`eq:scalar-bounds`). The new scalars give a flat part if `ℓ + Σ_X e X` and `r` are logarithms
of the reference partition function and the product of recovered step factors, respectively,
as assumed here (expected from `thm:flat-part`, `prop:r-flat-part` and `eq:recover-step`). -/
theorem hasFlatPart_of_isFullyDressed {F : D.NewForm} (hlast : ∀ X, F.localTerm (Fin.last n) X = 0)
    {ℓ r : ℂ}
    {e : Multiset (TaggedGroup (Z.setting.cubeSystem.groupGrid D.newTerm.label.ord_le (Fin.last n))
      (Z.setting.loopPath D.isLevel.le E) ℕ) → ℂ}
    (hd : (F.withScalars (F.constant + ℓ - r) e).IsFullyDressed
      (fun c ↦ E.loops[c].2.toUnitaryRep) c.toDressedLoopConstants
      (Z.setting.runBounds c Z.run.x E) (Z.setting.cubeSystem.toScales.spacing 0 : ℂ) D.lieInput)
    (hΞ : Complex.exp (ℓ + ∑' X, e X) = F.referenceGas.partitionFunction)
    (hr : Complex.exp r = D.recoveredStepFactor) : D.HasFlatPart F :=
  ⟨_, e, hd, FullDressedLoopForm.mul_exp_exponent_withScalars hlast hΞ hr⟩

variable (D) in
/-- [WL] `eq:step-identity` with the endpoint choice of `sec:assembly`. As in
`hasFlatPart_of_isFullyDressed` the logarithms and membership with the new scalars are assumed
here, with the additional production exponent required at the endpoint. -/
theorem hasFlatPart_of_exp_eq {F : D.NewForm} (hlast : ∀ X, F.localTerm (Fin.last n) X = 0)
    {ℓ r : ℂ}
    {e : Multiset (TaggedGroup (Z.setting.cubeSystem.groupGrid D.newTerm.label.ord_le (Fin.last n))
      (Z.setting.loopPath D.isLevel.le E) ℕ) → ℂ}
    (hd : (F.withScalars (F.constant + ℓ - r) e).IsFullyDressedAtEndpoint
      (fun c ↦ E.loops[c].2.toUnitaryRep) c.toDressedLoopConstants
      (Z.setting.runBounds c Z.run.x E) (Z.setting.cubeSystem.toScales.spacing 0 : ℂ) D.lieInput)
    (hΞ : Complex.exp (ℓ + ∑' X, e X) = F.referenceGas.partitionFunction)
    (hr : Complex.exp r = D.recoveredStepFactor) : D.HasFlatPart F :=
  hasFlatPart_of_isFullyDressed hlast hd.toIsFullyDressed hΞ hr

/-- **The flat part of a regrouped form** ([WL] `eq:step-identity`). Regrouping is assumed
here (expected from `eq:regrouped`), as are the last scalar bounds of `eq:scalar-bounds`
(expected from `eq:step-remainder` and `lem:term-bound`) and the two logarithm identities
(expected from `thm:flat-part`, `prop:r-flat-part` and `eq:recover-step`). -/
theorem IsRegroupedForm.hasFlatPart_of_lastScalarBound {F : D.NewForm}
    (hF : D.IsRegroupedForm F)
    {ℓ r : ℂ}
    {e : Multiset (TaggedGroup (Z.setting.cubeSystem.groupGrid D.newTerm.label.ord_le (Fin.last n))
      (Z.setting.loopPath D.isLevel.le E) ℕ) → ℂ}
    (he : FullDressedLoopForm.IsLastScalarBound D.newTerm
      (Z.setting.loopPath D.isLevel.le E) c.toDressedLoopConstants
      (Z.setting.runBounds c Z.run.x E (n + 1)) (F.constant + ℓ - r) e)
    (hΞ : Complex.exp (ℓ + ∑' X, e X) = F.referenceGas.partitionFunction)
    (hr : Complex.exp r = D.recoveredStepFactor) :
    D.HasFlatPart F :=
  hasFlatPart_of_isFullyDressed hF.localTerm_last (hF.isFullyDressed.withScalars he) hΞ hr

/-- **Completing a regrouped form with prescribed scalars** ([WL] `eq:step-identity`).
Regrouping and the scalar bounds are assumed here (expected from `eq:regrouped`,
`eq:exact-factorisation` and `eq:scalar-bounds`), as are the logarithm identities
(expected from `thm:flat-part`, `prop:r-flat-part` and `eq:recover-step`).

On a term without large-field regions, `he.localTerm_eq_zero` makes every `e X` zero, so the
exponent changes only by the increment `ℓ - r` of the constant. For an ordinary single-loop
step with `ℓ` the sum of the densities and `r` the corresponding `logStepFactor`, this is the
remainder bounded by `StepReferenceGases.norm_sum_density_sub_logStepFactor_le`. Identifying
`F.constant` with the parent constant is a separate property of the construction. -/
theorem IsRegroupedForm.isNewForm_withScalars {F : D.NewForm} (hF : D.IsRegroupedForm F)
    {ℓ r : ℂ}
    {e : Multiset (TaggedGroup (Z.setting.cubeSystem.groupGrid D.newTerm.label.ord_le (Fin.last n))
      (Z.setting.loopPath D.isLevel.le E) ℕ) → ℂ}
    (he : FullDressedLoopForm.IsLastScalarBound D.newTerm
      (Z.setting.loopPath D.isLevel.le E) c.toDressedLoopConstants
      (Z.setting.runBounds c Z.run.x E (n + 1)) (F.constant + ℓ - r) e)
    (hΞ : Complex.exp (ℓ + ∑' X, e X) = F.referenceGas.partitionFunction)
    (hr : Complex.exp r = D.recoveredStepFactor) :
    D.IsNewForm (F.withScalars (F.constant + ℓ - r) e) := by
  have heq := FullDressedLoopForm.mul_exp_exponent_withScalars (F := F) hF.localTerm_last hΞ hr
  refine ⟨hF.isFullyDressed.withScalars he, fun x hx ↦ ?_⟩
  rw [hF.value_eq x hx, newNormalisation_eq,
    FullDressedLoopForm.value_withScalars_eq_of_recovery heq]

/-- **Completing a regrouped form** ([WL] `eq:step-identity`). The regrouped form is assumed
here (expected from `eq:regrouped`), as are the scalar bounds of `eq:scalar-bounds` and the
two logarithm identities in `IsRegroupedForm.hasFlatPart_of_lastScalarBound`. -/
theorem IsRegroupedForm.exists_isNewForm_of_lastScalarBound {F : D.NewForm}
    (hF : D.IsRegroupedForm F)
    {ℓ r : ℂ}
    {e : Multiset (TaggedGroup (Z.setting.cubeSystem.groupGrid D.newTerm.label.ord_le (Fin.last n))
      (Z.setting.loopPath D.isLevel.le E) ℕ) → ℂ}
    (he : FullDressedLoopForm.IsLastScalarBound D.newTerm
      (Z.setting.loopPath D.isLevel.le E) c.toDressedLoopConstants
      (Z.setting.runBounds c Z.run.x E (n + 1)) (F.constant + ℓ - r) e)
    (hΞ : Complex.exp (ℓ + ∑' X, e X) = F.referenceGas.partitionFunction)
    (hr : Complex.exp r = D.recoveredStepFactor) :
    ∃ a e, D.IsNewForm (F.withScalars a e) :=
  ⟨F.constant + ℓ - r, e, hF.isNewForm_withScalars he hΞ hr⟩

end ParameterConstants.ChainRunSetting.InductiveStepData

end CoreLean.WilsonLoop
