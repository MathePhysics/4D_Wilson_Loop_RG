module

public import CoreLean.WilsonLoop.Proof.FullyDressed
public import CoreLean.WilsonLoop.Proof.DressedLoopRun

/-!
# The strong class of dressed loops at a step of the run — [WL] `cor:dressed-every-step`

The proof of [WL] `thm:inductive-step` reads, at the step `n`, more than the clauses of
`def:dressed-loop` at that step: the production clauses of every earlier step and the holomorphy on
the domains of the production.  The induction of `cor:dressed-every-step` is therefore made in the
strong class of dressed loops (`FullDressedLoopForm.IsFullyDressed`).  This file states its
predicate: forms of the terms of `ϱ^h_n` in the strong class whose values are the loop carried to
the terms (`IsFullyDressedAt`, and `IsEnsembleFullyDressedAt` for an ensemble), with its base at the
step `0` (the forms without groups) and the class of [WL] by forgetting.

## Main definitions

* `ParameterConstants.TubeSetting.IsFullyDressedAt`: forms of the terms of `ϱ^h_n` in the strong
  class whose values are the loop carried to the terms.
* `ParameterConstants.TubeSetting.IsEnsembleFullyDressedAt`: the same for the observable of an
  ensemble, with the constants, the bounds and the normalisation of `IsEnsembleDressedAt`.
* `ParameterConstants.TubeSetting.HasFlatRegularPart`,
  `ParameterConstants.TubeSetting.HasEnsembleFlatRegularParts`: [WL] `prop:old-regions`(ii), the
  regular groups of the form of a term are groups of a fully dressed form on a term without
  large-field regions, with the same data.

## Main statements

* `IsFullyDressedAt.isDressedAt`, `IsEnsembleFullyDressedAt.isEnsembleDressedAt`: forgetting the
  forms and the strong clauses, the ensemble is dressed at the step.
* `isFullyDressedAt_leading`, `isEnsembleFullyDressedAt_leading`: the base of the induction, the
  forms without groups at the step `0`.
* `hasFlatRegularPart_leading`, `hasEnsembleFlatRegularParts_leading`: the base of the flat
  clause.
* `isDressedAt_zero`, `isEnsembleDressedAt_zero`: **the ensemble is dressed at the step `0`** ([WL],
  the remark after `def:dressed-loop`), by forgetting.

## Implementation notes

* **The forms of the terms are related through flat witnesses only.**  The predicate asks a form
  in the strong class on every term of `ϱ^h_n`, each on its own.  [WL] reads relations of two
  kinds: the regular groups of a term with large-field regions are groups of the term `ℓ₀` without
  them, with the same insertions (`prop:old-regions`(ii), proved by induction on the step), and
  `lem:label-locality` compares *the* dressed loops which the construction makes on two terms (the
  groups of the step, `def:groups-of-step`, and of the operation, Supplement
  `S-prop:operation-groups`).  The first is `HasFlatRegularPart`, with a flat witness of its own on
  each term rather than the form of the family on `ℓ₀`: what the step reads of it are the clauses
  of the regular groups with the constants of `ℓ₀`, and a witness of its own is what the step can
  carry from one step to the next (the new form of its witness at the flat child).  The second
  needs the rule of the construction and is not stated.

## References

* [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `def:dressed-loop`,
  `sec:inductive-class`, `thm:inductive-step`, `cor:dressed-every-step`, `prop:old-regions`,
  `lem:label-locality`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting)

/-! ### Fully dressed at a step -/

section Family

variable (𝔇 : RunData S.cubeSystem G) (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)
  (W : GField G (S.cubeSystem.cellNum 0) → ℂ) (hW : Measurable W) {κ : Type*} [Fintype κ]
  [DecidableEq κ] {d : κ → ℕ} (π : ∀ c, UnitaryRep G (d c)) (γ : κ → List (Bond S.cubeSystem.size))

/-- **The forms of the terms of `ϱ^h_n` are fully dressed loops of the carried loop** (the
induction statement of [WL] `cor:dressed-every-step`, in the strong class): every form is in the
strong class and its value with the normalisation `κ₀` is the loop carried to the term
(`carriedLoop`) at every field of the support (`FullDressedLoopForm.IsFullyDressedFormOf`, for the
constants `c`, the bounds `bs j` of the steps `j ≤ n` and the spacing `a` of the current). -/
def IsFullyDressedAt {Λ : ℝ} (c : DressedLoopConstants Λ) (bs : ℕ → DressedLoopBounds)
    (a : ℂ) (hG : G.LieInput) (κ₀ : ℂ) (n : ℕ) (hn : n ≤ S.k)
    (F : ∀ i, FullDressedLoopForm ((S.historyDensity 𝔇 β x n hn).term i) γ (d := d)) : Prop :=
  ∀ i, (F i).IsFullyDressedFormOf π c bs a hG κ₀ (S.carriedLoop 𝔇 β x W hW n hn i)

variable {S 𝔇 β x W hW π γ} {Λ : ℝ} {c : DressedLoopConstants Λ} {bs : ℕ → DressedLoopBounds}
  {a : ℂ} {hG : G.LieInput} {κ₀ : ℂ}

/-- **Fully dressed forms carry fully dressed loops**: the loop carried to every term is a dressed
loop in the strong class (`IsFullyDressedLoop`), with the form of the term. -/
theorem IsFullyDressedAt.isFullyDressedLoop {n : ℕ} {hn : n ≤ S.k}
    {F : ∀ i, FullDressedLoopForm ((S.historyDensity 𝔇 β x n hn).term i) γ (d := d)}
    (h : S.IsFullyDressedAt 𝔇 β x W hW π γ c bs a hG κ₀ n hn F) (i) :
    IsFullyDressedLoop ((S.historyDensity 𝔇 β x n hn).term i) π γ c bs a hG κ₀
      (S.carriedLoop 𝔇 β x W hW n hn i) :=
  ⟨F i, h i⟩

/-- **Forgetting the strong clauses** ([WL] `def:dressed-loop`): if the forms of the terms of
`ϱ^h_n` are fully dressed, the loop carried to every term is a dressed loop of the step `n`, with
the bounds `bs n`. -/
theorem IsFullyDressedAt.isDressedAt {n : ℕ} {hn : n ≤ S.k}
    {F : ∀ i, FullDressedLoopForm ((S.historyDensity 𝔇 β x n hn).term i) γ (d := d)}
    (h : S.IsFullyDressedAt 𝔇 β x W hW π γ c bs a hG κ₀ n hn F) :
    S.IsDressedAt 𝔇 β x W hW π γ c (bs n) a hG κ₀ n hn := fun i ↦
  (h.isFullyDressedLoop i).isDressedLoop

variable (c a hG) in
/-- **The base of the induction** ([WL], the remark after `def:dressed-loop`): at the step `0` the
forms without groups (`FullDressedLoopForm.leading`) are fully dressed with the normalisation `1`,
for an observable which is the product of the leading words of the loops and bounds of the step `0`
which are nonnegative (at the step `0` there is no large-field region, so that the insertion bound
has only its deviation and wrapping terms). -/
theorem isFullyDressedAt_leading
    (hWγ : ∀ V, W V = (V.cast S.cubeSystem.cellNum_zero).leadingWord π γ) (hb : (bs 0).Nonneg)
    (h : 0 ≤ S.k) :
    S.IsFullyDressedAt 𝔇 β x W hW π γ c bs a hG 1 0 h fun _ ↦ .leading _ γ := fun _ ↦ by
  refine ⟨FullDressedLoopForm.isFullyDressed_leading π hb fun _ _ ↦
    insertionBound_nonneg_of_Z_eq_empty c hb (Label.Z_zero _) _ _, fun y _ ↦ ?_⟩
  rw [FullDressedLoopForm.leading_toDressedLoopForm, DressedLoopForm.value_leading, one_mul]
  exact (hWγ _).trans
    (congrArg (GField.leadingWord π γ) (Density.backgroundField_initialTerm _ y).symm)

variable (S 𝔇 β x W hW π γ c bs a hG κ₀) in
/-- **The regular groups of a term are those of a fully dressed form on a term without
large-field regions** ([WL] `prop:old-regions`(ii), the clause which [WL] proves by induction on
the step: "the regular groups of the term at the step `k + 1` are among the groups of `ℓ₀` with
the same insertions, and they satisfy … with the constants of `ℓ₀`"): for the form `F` of the term
`i` of `ϱ^h_n`, there are a term `i₀` of `ϱ^h_n` without large-field regions and a form on it in
the strong class whose value is the loop carried to `i₀`, in which the regular groups of `F` are
regular groups with the same data (`FullDressedLoopForm.RegularPartIn`).  On a term without
large-field regions the form itself is a witness (`HasFlatRegularPart.of_noLargeFields`).

[WL]'s term `ℓ₀` is the one term of the step without large-field regions; several terms of the run
may carry its label (the `𝐑`-operation forms some by treating all the components of a term with
large fields), and the clause asks for one of them, with a form of its own, not the form which the
forms `F` of the step give it. -/
def HasFlatRegularPart (n : ℕ) (hn : n ≤ S.k) (i : (S.historyDensity 𝔇 β x n hn).Index)
    (F : FullDressedLoopForm ((S.historyDensity 𝔇 β x n hn).term i) γ (d := d)) : Prop :=
  ∃ (i₀ : (S.historyDensity 𝔇 β x n hn).Index)
    (F₀ : FullDressedLoopForm ((S.historyDensity 𝔇 β x n hn).term i₀) γ (d := d)),
    ((S.historyDensity 𝔇 β x n hn).term i₀).label.NoLargeFields ∧
      F₀.IsFullyDressedFormOf π c bs a hG κ₀ (S.carriedLoop 𝔇 β x W hW n hn i₀) ∧
      F.RegularPartIn F₀

/-- **On a term without large-field regions a fully dressed form is its own flat witness**
(`HasFlatRegularPart`). -/
theorem HasFlatRegularPart.of_noLargeFields {n : ℕ} {hn : n ≤ S.k}
    {i : (S.historyDensity 𝔇 β x n hn).Index}
    {F : FullDressedLoopForm ((S.historyDensity 𝔇 β x n hn).term i) γ (d := d)}
    (hi : ((S.historyDensity 𝔇 β x n hn).term i).label.NoLargeFields)
    (hF : F.IsFullyDressedFormOf π c bs a hG κ₀ (S.carriedLoop 𝔇 β x W hW n hn i)) :
    S.HasFlatRegularPart 𝔇 β x W hW π γ c bs a hG κ₀ n hn i F :=
  ⟨i, F, hi, hF, .refl F⟩

variable (c a hG) in
/-- **The base of the flat clause** ([WL] `prop:old-regions`(ii) at the step `0`): every term of
`ϱ^h_0` is without large-field regions, so the forms without groups are their own flat witnesses
(`isFullyDressedAt_leading`). -/
theorem hasFlatRegularPart_leading
    (hWγ : ∀ V, W V = (V.cast S.cubeSystem.cellNum_zero).leadingWord π γ) (hb : (bs 0).Nonneg)
    (h : 0 ≤ S.k) (i : (S.historyDensity 𝔇 β x 0 h).Index) :
    S.HasFlatRegularPart 𝔇 β x W hW π γ c bs a hG 1 0 h i (.leading _ γ) :=
  .of_noLargeFields (Label.noLargeFields_iff_Z_eq_empty.2 (Label.Z_zero _))
    (isFullyDressedAt_leading c a hG hWγ hb h i)

variable (S 𝔇 β x hW) in
/-- **Dressed at the step `0`** ([WL], the remark after `def:dressed-loop`: "A dressed loop of the
step `0` is therefore the product `Π_i f^{(i)}_0` of the leading words at the background of order
zero, which is the field `V₀` itself, and this product is the observable `W_𝒞`"), with every
constant, the normalisation `1` and bounds of which those read at the step `0` are nonnegative,
for an observable which is the product of the leading words of the loops: the forms without groups
(`isFullyDressedAt_leading`), forgetting the strong clauses. -/
theorem isDressedAt_zero (hWγ : ∀ V, W V = (V.cast S.cubeSystem.cellNum_zero).leadingWord π γ)
    {Λ : ℝ} (c : DressedLoopConstants Λ) {b : DressedLoopBounds} (hb : b.Nonneg) (a : ℂ)
    (hG : G.LieInput) (h : 0 ≤ S.k) :
    S.IsDressedAt 𝔇 β x W hW π γ c b a hG 1 0 h :=
  (isFullyDressedAt_leading (bs := fun _ ↦ b) c a hG hWγ hb h).isDressedAt

end Family

/-! ### The ensemble along a chain run -/

variable {tube : Tube PC.toTubeClass} {K : ℕ}

/-- **The forms of the terms of `ϱ^h_n` are fully dressed loops of an ensemble** (the induction
statement of [WL] `cor:dressed-every-step` for an ensemble, in the strong class): on the run of the
chain run `R`, the forms `F` of the terms of `ϱ^h_n` are fully dressed (`IsFullyDressedAt`) for the
observable of the ensemble `𝒞` on `𝕋_q` read on the fine lattice, with the constants, the bounds
of the run at every step, the spacing of the current and the normalisation
`Π_i Π_{j ≤ n} κ_j(C_i, χ_i)` of `IsEnsembleDressedAt`. -/
def IsEnsembleFullyDressedAt (rg : RGConstruction G L) (R : PC.ChainRun G tube K)
    (hS : S.tube = tube ∧ S.K = K) {Λ : ℝ} (c : DressedRunConstants Λ PC.A₁ PC.p₀) (q : ℕ)
    (hq : S.K - q ≤ S.mT + S.k) (E : Ensemble (S.cubeSystem.cellNum (S.K - q)) G)
    (hG : G.LieInput) (n : ℕ) (hn : n ≤ S.k)
    (F : ∀ i, FullDressedLoopForm ((S.historyDensity (R.runData ⟨S, hS⟩) R.β R.x n hn).term i)
      (S.loopPath hq E) (d := fun c ↦ E.loops[c].2.dim)) : Prop :=
  S.IsFullyDressedAt (R.runData ⟨S, hS⟩) R.β R.x (S.ensembleObservable hq E)
    (S.measurable_ensembleObservable hq E) (fun c ↦ E.loops[c].2.toUnitaryRep) (S.loopPath hq E)
    c.toDressedLoopConstants (S.runBounds c R.x E) (S.cubeSystem.toScales.spacing 0 : ℂ) hG
    (rg.ensembleStepFactor S.K q S.tube.gbar E n) n hn F

/-- **Forgetting the strong clauses, the ensemble is dressed at the step** (`IsEnsembleDressedAt`,
[WL] `def:dressed-loop`). -/
theorem IsEnsembleFullyDressedAt.isEnsembleDressedAt {rg : RGConstruction G L}
    {R : PC.ChainRun G tube K} {hS : S.tube = tube ∧ S.K = K} {Λ : ℝ}
    {c : DressedRunConstants Λ PC.A₁ PC.p₀} {q : ℕ} {hq : S.K - q ≤ S.mT + S.k}
    {E : Ensemble (S.cubeSystem.cellNum (S.K - q)) G} {hG : G.LieInput} {n : ℕ} {hn : n ≤ S.k}
    {F : ∀ i, FullDressedLoopForm ((S.historyDensity (R.runData ⟨S, hS⟩) R.β R.x n hn).term i)
      (S.loopPath hq E) (d := fun c ↦ E.loops[c].2.dim)}
    (h : S.IsEnsembleFullyDressedAt rg R hS c q hq E hG n hn F) :
    S.IsEnsembleDressedAt rg R hS c q hq E hG n hn :=
  IsFullyDressedAt.isDressedAt h

/-- **The base of the induction for an ensemble** ([WL], the remark after `def:dressed-loop`): at
the step `0` the forms without groups are fully dressed loops of the ensemble, with every
constant. -/
theorem isEnsembleFullyDressedAt_leading (rg : RGConstruction G L) (R : PC.ChainRun G tube K)
    (hS : S.tube = tube ∧ S.K = K) {Λ : ℝ} (c : DressedRunConstants Λ PC.A₁ PC.p₀) (q : ℕ)
    (hq : S.K - q ≤ S.mT + S.k) (E : Ensemble (S.cubeSystem.cellNum (S.K - q)) G)
    (hG : G.LieInput) (h : 0 ≤ S.k) :
    S.IsEnsembleFullyDressedAt rg R hS c q hq E hG 0 h fun _ ↦ .leading _ _ := by
  unfold IsEnsembleFullyDressedAt
  rw [RGConstruction.ensembleStepFactor_zero]
  exact isFullyDressedAt_leading _ _ _ (S.ensembleObservable_eq_leadingWord hq E)
    (S.runBounds_nonneg c R.x E h) h

/-- **The flat clause for an ensemble** ([WL] `prop:old-regions`(ii)): the forms `F` of the terms
of `ϱ^h_n` have flat witnesses (`HasFlatRegularPart`), with the constants, the bounds, the spacing
and the normalisation of `IsEnsembleFullyDressedAt`. -/
def HasEnsembleFlatRegularParts (rg : RGConstruction G L) (R : PC.ChainRun G tube K)
    (hS : S.tube = tube ∧ S.K = K) {Λ : ℝ} (c : DressedRunConstants Λ PC.A₁ PC.p₀) (q : ℕ)
    (hq : S.K - q ≤ S.mT + S.k) (E : Ensemble (S.cubeSystem.cellNum (S.K - q)) G)
    (hG : G.LieInput) (n : ℕ) (hn : n ≤ S.k)
    (F : ∀ i, FullDressedLoopForm ((S.historyDensity (R.runData ⟨S, hS⟩) R.β R.x n hn).term i)
      (S.loopPath hq E) (d := fun c ↦ E.loops[c].2.dim)) : Prop :=
  ∀ i, S.HasFlatRegularPart (R.runData ⟨S, hS⟩) R.β R.x (S.ensembleObservable hq E)
    (S.measurable_ensembleObservable hq E) (fun c ↦ E.loops[c].2.toUnitaryRep) (S.loopPath hq E)
    c.toDressedLoopConstants (S.runBounds c R.x E) (S.cubeSystem.toScales.spacing 0 : ℂ) hG
    (rg.ensembleStepFactor S.K q S.tube.gbar E n) n hn i (F i)

/-- **The base of the flat clause for an ensemble**: at the step `0` the forms without groups are
their own flat witnesses. -/
theorem hasEnsembleFlatRegularParts_leading (rg : RGConstruction G L) (R : PC.ChainRun G tube K)
    (hS : S.tube = tube ∧ S.K = K) {Λ : ℝ} (c : DressedRunConstants Λ PC.A₁ PC.p₀) (q : ℕ)
    (hq : S.K - q ≤ S.mT + S.k) (E : Ensemble (S.cubeSystem.cellNum (S.K - q)) G)
    (hG : G.LieInput) (h : 0 ≤ S.k) :
    S.HasEnsembleFlatRegularParts rg R hS c q hq E hG 0 h fun _ ↦ .leading _ _ := by
  unfold HasEnsembleFlatRegularParts
  rw [RGConstruction.ensembleStepFactor_zero]
  exact hasFlatRegularPart_leading _ _ _ (S.ensembleObservable_eq_leadingWord hq E)
    (S.runBounds_nonneg c R.x E h) h

/-- **The ensemble is dressed at the step `0`** ([WL], the remark after `def:dressed-loop`), with
every constant: the forms without groups (`isEnsembleFullyDressedAt_leading`), forgetting the
strong clauses. -/
theorem isEnsembleDressedAt_zero (rg : RGConstruction G L) (R : PC.ChainRun G tube K)
    (hS : S.tube = tube ∧ S.K = K) {Λ : ℝ} (c : DressedRunConstants Λ PC.A₁ PC.p₀) (q : ℕ)
    (hq : S.K - q ≤ S.mT + S.k) (E : Ensemble (S.cubeSystem.cellNum (S.K - q)) G)
    (hG : G.LieInput) (h : 0 ≤ S.k) : S.IsEnsembleDressedAt rg R hS c q hq E hG 0 h :=
  (S.isEnsembleFullyDressedAt_leading rg R hS c q hq E hG h).isEnsembleDressedAt

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
