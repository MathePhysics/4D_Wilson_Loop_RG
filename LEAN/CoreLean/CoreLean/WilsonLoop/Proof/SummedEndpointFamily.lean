module

public import CoreLean.WilsonLoop.Proof.EndpointInduction
public import CoreLean.WilsonLoop.Proof.FlatSum
public import CoreLean.WilsonLoop.Proof.HistoryJointLaw
public import CoreLean.WilsonLoop.Proof.NumeratorIntegral
public import CoreLean.WilsonLoop.Proof.RetainedMarks
public import CoreLean.WilsonLoop.Proof.SummedLoop

/-!
# The dressed form of the summed loop along a run — [WL] `thm:inductive-step`

After an operation the source writes the numerator of a term with a given label as the term of the
density times the quotient `Ξ^𝒞 / Ξ` (Supplement `S-prop:ensemble-operation`(ii)): both sums run
over the histories of the components which the operation has integrated out, and the quotient, not
the loop of a single history, is the dressed loop of the next step. The density `ϱ^h_n` of a run
keeps one term for every history (`ParameterConstants.ChainRunSetting.density`). This file states
the class of [WL] `def:dressed-loop` for such a family of terms. The terms, their measures and their
weights stay as they are; the carried loop `W` is replaced by a loop `W'` which has the sums of `W`
over the terms with the same label and the same retained marks (`TermExpansion.IsSummedLoop`), and
the dressed forms represent `W'`.

## Main definitions

* `ChainRunSetting.retainedKey`: the label and the retained marks of a term of the run.
* `ChainRunSetting.blockBackground`: the block field and the background of a term, on which the
  sums are tested.
* `ChainRunSetting.ensembleLoop`: the loop of the ensemble carried to a term.
* `ChainRunSetting.IsSummedEndpointFamily`: dressed forms of a loop with the sums of the carried
  loop, with one value on all flat terms.
* `TubeSetting.SummedLoopFor`: such families exist at every step of the runs at small coupling.

## Main statements

* `ChainRunSetting.IsSummedEndpointFamily.of_isEndpointForm`: endpoint forms of the carried loop
  itself are such a family if the loop has one value on the flat terms.
* `ChainRunSetting.isSummedEndpointFamily_zero`: the family at the step `0`.
* `ChainRunSetting.IsSummedEndpointFamily.sameKeyLaw`: the joint law of the loop of a family with
  the key, the block field and the background is that of the carried loop.
* `ChainRunSetting.IsSummedEndpointFamily.isSummedLoop_label`: the sums over each label.
* `TubeSetting.exists_summedLoopFor`: [WL] `thm:inductive-step` and `cor:dressed-every-step` for
  the summed loops, at every step of the run. Its proof is open.

## Implementation notes

* No term is left out of the sums: they run over all fresh terms, all choices of components of the
  first class and all orientations which have one key, each with its own weight. The key keeps the
  orientations of the components of the second class.
* The common value on the flat terms (`IsSummedEndpointFamily.eq_on_flat`) is a clause of its own.
  The sums over a key determine only an average of the loops of the flat terms, and the value
  identity of a form holds only on the support of its term.
* The existence is stated along the run and not as a step from `n` to `n + 1`: the sums tested on
  the block field and the background at the step `n` are not claimed to determine those at the step
  `n + 1`, since the next kernels may read more of a term.

## References

* [WL] `def:dressed-loop`, `thm:inductive-step`, `cor:dressed-every-step`, `sec:assembly`,
  `prop:old-regions`(ii), `eq:flat-value-ratio`.
* Supplement `S-prop:ensemble-operation`, `S-eq:ensemble-gas`.
-/

@[expose] public section

open Filter

open scoped NNReal Topology

noncomputable section

namespace CoreLean.WilsonLoop.ParameterConstants

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {L : ℕ}

namespace ChainRunSetting

variable {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants} {Λ : ℝ}

section Family

variable (Z : PC.ChainRunSetting G P eMc O Hc) (c : DressedRunConstants Λ PC.A₁ PC.p₀)
  {q : ℕ} (hq : Z.setting.K - q ≤ Z.setting.mT + Z.k)
  (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G) (hG : G.LieInput)
  (κ₀ : ℂ) (n : ℕ) (hn : n ≤ Z.k)

/-! ### The key, the observables and the loop of a term -/

/-- **The key of a term of `ϱ^h_n`**: its label and its retained marks (`RunData.retainedKey`). The
terms with one key are those which Supplement `S-prop:ensemble-operation`(ii) is expected to sum:
they may differ in the histories of the components of the first class. -/
def retainedKey (i : (Z.density n hn).Index) :
    Label Z.setting.cubeSystem n ×
      (Z.setting.cubeSystem.HistorySlot n hn → Density.HistoryMark) :=
  Z.runData.retainedKey (Density.initialForm (Z.setting.parameterSystem Z.run.x).coupling)
    (TubeSetting.historyCoeff Z.run.β Z.run.x) n hn i

/-- The first component of the key is the label. -/
@[simp]
theorem retainedKey_fst (i : (Z.density n hn).Index) :
    (Z.retainedKey n hn i).1 = ((Z.density n hn).term i).label :=
  rfl

/-- **The block field and the background of a term**, on which the sums over the terms with one key
are tested (Supplement `S-prop:ensemble-operation`(ii): `Ξ^𝒞` and `Ξ` are "read at the new
background and at the fields of the new term"). The pending variables are not among them: their type
depends on the term. -/
def blockBackground (i : (Z.density n hn).Index) (y : ((Z.density n hn).term i).Field) :
    GField G (Z.setting.cubeSystem.cellNum n) × GField G Z.setting.cubeSystem.size :=
  ((Z.density n hn).term i).blockBackground y

/-- The pair of a term of the run is that of the term itself (`CoreTerm.blockBackground`). -/
theorem blockBackground_eq (i : (Z.density n hn).Index) :
    Z.blockBackground n hn i = ((Z.density n hn).term i).blockBackground :=
  rfl

/-- **The loop of the ensemble carried to a term of `ϱ^h_n`** (`TubeSetting.carriedLoop` at the
observable of the ensemble; [WL] `sec:two-integrals`). -/
abbrev ensembleLoop (i : (Z.density n hn).Index) : ((Z.density n hn).term i).Field → ℂ :=
  Z.setting.carriedLoop Z.runData Z.run.β Z.run.x (Z.setting.ensembleObservable hq E)
    (Z.setting.measurable_ensembleObservable hq E) n hn i

/-- The densities of the run have finitely many terms. -/
instance finite_index_density : Finite (Z.density n hn).Index :=
  Z.setting.instFiniteIndexHistoryDensity _ _ _ n hn

/-- The carried loop of the ensemble is bounded by one on every term of the run
(`TubeSetting.norm_carriedLoop_le`). -/
theorem norm_ensembleLoop_le_one (i : (Z.density n hn).Index)
    (y : ((Z.density n hn).term i).Field) : ‖Z.ensembleLoop hq E n hn i y‖ ≤ 1 :=
  Z.setting.norm_carriedLoop_le _ _ _ _ _ Z.isRunData Z.isOperationNumbers Z.isHistory hn
    (fun j hj ↦ Z.isStepNumbers j (hj.trans_le hn)) (fun _ ↦ E.norm_observable_le_one _ _) i y

/-! ### The class -/

/-- **Dressed forms of the summed loop** ([WL] `def:dressed-loop` with the choice of `sec:assembly`,
for the dressed ensemble `Ξ^𝒞 / Ξ` of Supplement `S-prop:ensemble-operation`(ii)): the loop `W'` has
the sums of the carried loop over the terms with one key, and `F i` is an endpoint form of `W' i`
with the normalisation `κ₀`. Nothing is asked of the carried loop of a single term. -/
structure IsSummedEndpointFamily
    (F : ∀ i, FullDressedLoopForm ((Z.density n hn).term i) (Z.setting.loopPath hq E)
      (d := fun j ↦ E.loops[j].2.dim))
    (W' : ∀ i, ((Z.density n hn).term i).Field → ℂ) : Prop where
  /-- The loop `W'` has the sums of the carried loop over the terms with one key, tested on the
  block field and the background. -/
  isSummedLoop : (Z.density n hn).toDensityExpansion.toTermExpansion.IsSummedLoop
    (Z.retainedKey n hn) (Z.blockBackground n hn) (Z.ensembleLoop hq E n hn) W'
  /-- The form of each term is in the strong class at the endpoint, and its value is `W'` on the
  support of the term. -/
  isEndpointFormOf : ∀ i, (F i).IsEndpointFormOf (fun j ↦ E.loops[j].2.toUnitaryRep)
    c.toDressedLoopConstants (Z.setting.runBounds c Z.run.x E) (Z.scales.spacing 0) hG κ₀ (W' i)
  /-- [WL] `prop:old-regions`(ii): the regular groups of each form are groups of the form of a term
  without large-field regions, with the same data. -/
  exists_regularPartIn : ∀ i, ∃ p, ((Z.density n hn).term p).label.NoLargeFields ∧
    (F i).RegularPartIn (F p)
  /-- On all flat terms `W'` is one function of the block field. It is intended as the quotient of
  [WL] `eq:flat-value-ratio` before the evaluation at `1`. -/
  eq_on_flat : ∀ i j : (Z.density n hn).FlatIndex hn, ∀ V,
    W' i ((Z.density n hn).flatField hn (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) i V)
      = W' j ((Z.density n hn).flatField hn
        (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) j V)

end Family

variable {Z : PC.ChainRunSetting G P eMc O Hc} {c : DressedRunConstants Λ PC.A₁ PC.p₀}
  {q : ℕ} {hq : Z.setting.K - q ≤ Z.setting.mT + Z.k}
  {E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G} {hG : G.LieInput}
  {κ₀ : ℂ} {n : ℕ} {hn : n ≤ Z.k}
  {F : ∀ i, FullDressedLoopForm ((Z.density n hn).term i) (Z.setting.loopPath hq E)
    (d := fun j ↦ E.loops[j].2.dim)}

/-- **The loop `W'` of a summed family has the law of the carried loop**, jointly with the key, the
block field and the background (Supplement `S-prop:ensemble-operation`(ii)): the integrals agree for
every predicate of the key and every test (`TermExpansion.isSummedLoop_iff_sameKeyLaw`). -/
theorem IsSummedEndpointFamily.sameKeyLaw {W' : ∀ i, ((Z.density n hn).term i).Field → ℂ}
    (h : Z.IsSummedEndpointFamily c hq E hG κ₀ n hn F W') :
    (Z.density n hn).toDensityExpansion.toTermExpansion.SameKeyLaw
      (Z.retainedKey n hn) (fun i ↦ ((Z.density n hn).term i).blockBackground) W'
      (Z.density n hn).toDensityExpansion.toTermExpansion
      (Z.retainedKey n hn) (fun i ↦ ((Z.density n hn).term i).blockBackground)
      (Z.ensembleLoop hq E n hn) :=
  (TermExpansion.isSummedLoop_iff_sameKeyLaw.1 h.isSummedLoop).2.2

/-- **Endpoint forms of the carried loop itself** are a summed family, if the carried loop has one
value on the flat terms and each form has its regular groups in the form of a term without
large-field regions: then no sum is needed. -/
theorem IsSummedEndpointFamily.of_isEndpointForm
    (hF : ∀ i, Z.IsEndpointForm c hq E hG κ₀ n hn i (F i))
    (hr : ∀ i, ∃ p, ((Z.density n hn).term p).label.NoLargeFields ∧ (F i).RegularPartIn (F p))
    (hflat : ∀ i j : (Z.density n hn).FlatIndex hn, ∀ V,
      Z.ensembleLoop hq E n hn i ((Z.density n hn).flatField hn
          (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) i V) =
        Z.ensembleLoop hq E n hn j ((Z.density n hn).flatField hn
          (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) j V)) :
    Z.IsSummedEndpointFamily c hq E hG κ₀ n hn F (Z.ensembleLoop hq E n hn) where
  isSummedLoop := .refl (Z.setting.measurable_carriedLoop _ _ _ _ _ n hn)
    ⟨1, Z.norm_ensembleLoop_le_one hq E n hn⟩
  isEndpointFormOf := hF
  exists_regularPartIn := hr
  eq_on_flat := hflat

/-- **The summed loop has the sums of the carried loop over each label** (the terms of [WL]
`eq:term-integral`). -/
theorem IsSummedEndpointFamily.isSummedLoop_label
    {W' : ∀ i, ((Z.density n hn).term i).Field → ℂ}
    (h : Z.IsSummedEndpointFamily c hq E hG κ₀ n hn F W') :
    (Z.density n hn).toDensityExpansion.toTermExpansion.IsSummedLoop
      (DensityExpansion.labelOf _) (fun _ _ ↦ ()) (Z.ensembleLoop hq E n hn) W' :=
  h.isSummedLoop.coarsen (o := fun _ ↦ ()) (fun _ _ hk ↦ Subtype.ext (congrArg Prod.fst hk))
    measurable_const

variable (Z c hq E hG) in
/-- **The summed family at the step `0`** ([WL], the remark after `def:dressed-loop`): `ϱ₀` has one
term, so the summed loop is the observable of the ensemble, and its form is the form without
groups. -/
theorem isSummedEndpointFamily_zero [NeZero L] (rg : RGConstruction G L) (h : 0 ≤ Z.k) :
    Z.IsSummedEndpointFamily c hq E hG (rg.ensembleStepFactor Z.setting.K q Z.gbar E 0) 0 h
      (fun _ ↦ .leading _ _) (Z.ensembleLoop hq E 0 h) := by
  have : Subsingleton (Z.density 0 h).Index := inferInstanceAs (Subsingleton PUnit)
  refine .of_isEndpointForm (fun i ↦ ?_)
    (fun i ↦ ⟨i, Label.noLargeFields_iff_Z_eq_empty.2 (Label.Z_zero _), .refl _⟩) fun i j V ↦ ?_
  · exact ⟨Z.setting.isEnsembleFullyDressedAt_leading rg Z.run Z.setting_eq c q hq E hG h i,
      fun _ hW ↦ (Set.notMem_empty _ hW).elim⟩
  · rw [Subsingleton.elim i j]

end ChainRunSetting

/-! ### The class at every step of the run -/

namespace TubeSetting

variable [NeZero L]

/-- **The summed loops are dressed at every step** ([WL] `thm:inductive-step`,
`cor:dressed-every-step`, for the summed loops): there are constants of the class, nondecreasing in
`c_𝒞`, and a bound on the coupling of the stopping scale, such that for all small `γ`, for every
chain run whose densities have the constants `J` and whose numbers `K_m`, `a_⋆` are those of `I`
(`RunData.HasFixedNumbers`), every level, every ensemble and every RG
construction in the setting of the inductive step with the step factors recovered from the run,
there is at every step `n ≤ k` a summed family (`ChainRunSetting.IsSummedEndpointFamily`) with the
normalisation of the construction. The constants and the bound are chosen before `γ`; the forms and
the loop `W'` depend on the run, the ensemble and the step. Compare `NewLoopFor`, which asks for a
form of the carried loop of each single term. -/
def SummedLoopFor (C : PreCouplingConstants L) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (Λ : ℝ)
    (J : DensityConstructionConstants → Prop) (I : FixedNumbers → Prop) : Prop :=
  ∃ c : ℝ → DressedRunConstants Λ C.A₁ C.p₀, MonotoneOn c (Set.Ici 0) ∧
    ∃ γs : StoppingCouplingBound, ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
      (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc),
      (∀ K, J K → Z.HasStepDensities K) → (∀ p, I p → Z.runData.HasFixedNumbers p) →
      ∀ (q : ℕ)
      (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G) (rg : RGConstruction G L)
      (hZ : Z.IsInductiveStepSetting Λ γs rg q E),
      (∀ p ∈ E.loops, rg.HasRunRecoveredStepFactorsAt Z.run q p.1 p.2) →
      ∀ (hG : G.LieInput) (n : ℕ) (hn : n ≤ Z.k), ∃ F W', Z.IsSummedEndpointFamily (c E.repConst)
        hZ.isLevel.le E hG (rg.ensembleStepFactor Z.setting.K q Z.gbar E n) n hn F W'

/-- **The summed loops of the construction are dressed at every step** ([WL] `thm:inductive-step`,
`cor:dressed-every-step`, Supplement `S-prop:ensemble-operation`), for all constants of the
construction beyond a threshold and the runs with its densities and with given numbers `K_m`, large,
and `a_⋆ > 0` (Core `def:step-regions`(vi), `eq:a-star`). The threshold may depend on `K_m`, and the
constants of the class on both (`ForallFixedNumbersBeyond`, which compares the order with that of
the sources). At the step `0` it is
`ChainRunSetting.isSummedEndpointFamily_zero`.

The proof is open. It is the induction of [WL] `sec:assembly` for the loops `Ξ^𝒞 / Ξ`, and it needs
an invariant which is stronger than the class: the kernels of the step `n + 1` may read more of a
term of `ϱ^h_n` than its key, its block field and its background, so equal sums at the step `n`
against these alone are not claimed to give equal sums at the step `n + 1`. -/
theorem exists_summedLoopFor [ConnectedSpace G.carrier]
    (Λ : ℝ) (hΛ : 2 ≤ Λ) (hL : blockingThreshold Λ ≤ L) :
    ForallFixedNumbersBeyond G L fun P _ C e O H K p ↦
      C.toConstructionExponents.IsStageZero ∧ SummedLoopFor C P e O H Λ (· = K) (· = p) := by
  sorry

end TubeSetting

end CoreLean.WilsonLoop.ParameterConstants
