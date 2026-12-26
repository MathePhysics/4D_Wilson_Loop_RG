module

public import CoreLean.WilsonLoop.Core.RIntegratedTop
public import CoreLean.WilsonLoop.Core.TrivialStepTerm
public import CoreLean.WilsonLoop.Proof.NumeratorIntegral

/-!
# The terms of `ϱ^h_n` with the label of `ℓ₀` at the trivial field — [WL] `eq:flat-value-ratio`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, the proof of
`lem:flat-values`) divides by `N_j[1](1; ℓ₀) = exp A_j(1) > 0`, the value at `V_j = 1` of the part
of the density with the label `ℓ₀` of the trivial term (`sec:reference-gas`: "its reference data,
the trivial field, lie in the support of all its test functions").  In the Lean densities this part
is carried by several terms (`Density.labelPart`): the new term of the trivial term with
`Ω = Λ = 𝕋`, and the terms which the `𝐑`-operation forms from a term with large fields all of whose
components it treats in the first class (`Label.rLabel`).  The block field of each of them is a
measure-preserving coordinate of its fields (`DensityTerm.blockEquiv`), so that the
value of the part is the sum of the values at the trivial field of representatives of their
integrands continuous there (`Density.hasLabelValue_top`).  This file states what the value needs
of these terms in the densities of a history: that their integrands have such representatives, and
that one of them, the term of the trivial term, is itself continuous and positive there.

## Main definitions

* `ParameterConstants.TubeSetting.historyBlockEquiv`: the block coordinate of a term of `ϱ^h_n` with
  the label of `ℓ₀` (`DensityTerm.blockEquiv`).
* `ParameterConstants.TubeSetting.topReach`: the region which the fluctuations of the steps of the
  terms with the label of `ℓ₀` reach, by recursion on the order
  (`HistoryTests.StepIdentitySetting.fibreReach`).

## Main statements

* `TubeSetting.exists_continuousAt_ae_eq_integrand_historyDensity_top`: the integrands of the
  terms of `ϱ^h_n` with the label of `ℓ₀` are almost everywhere equal to functions continuous at the
  trivial field (`sorry`).
* `RunData.hasContinuousPositiveTopTerm_next`: the operation keeps a term with the label of `ℓ₀`
  continuous on a region and positive at a block field.
* `TubeSetting.one_mem_topReach`: the trivial field lies in the region (`sorry`).
* `TubeSetting.hasContinuousPositiveTopTerm_historyFresh`: the step carries the continuity on the
  region and the positivity at the trivial field.
* `TubeSetting.hasContinuousPositiveTopTerm_historyDensity`: the integrand of one term with the
  label of `ℓ₀`, the term of the trivial term, is continuous on the region and positive at the
  trivial field, by induction on the order.

## Implementation notes

* **Several terms with the label of `ℓ₀`.**  The `𝐑`-operation of the order `n` may treat every
  component of the region of large fields of a term in the first class (Core, `def:r-operation`);
  the new label is then that of `ℓ₀` (`Label.rLabel`: `Λ_j ∪ 𝒵 = 𝕋`).  So at the orders at which the
  operation is active (`OperationParams.IsActive`) the term of the trivial term is not the only term
  with the label of `ℓ₀`, and the value is the sum over these terms.  [WL] and the Core index the
  terms by their labels and speak of the term `ℓ₀`, the sum.
* **A representative continuous at the trivial field is asked of every term.**  The source asserts
  the value of the whole part, `exp A_j(1)` (Supplement `S-prop:flat-values`: the density of the
  part at `V_j = 1`); that each of its terms has a density continuous at the trivial field is
  stronger, and is the form in which the Lean value is computed (`Density.hasLabelValue_top`).  It
  is asked of a representative, not of the integrand itself: the integrands of the terms formed by
  the `𝐑`-operation with components in the first class read data which
  `ROperationData.IsConstruction` determines only almost everywhere, and their values at the single
  trivial field depend on the choice of these data.
* **Pointwise for the term of the trivial term.**  Its integrand reads no such data: the minimiser
  of the step is the unique minimiser of `thm:minimiser` on regular data, and the setting of the
  fibre (`StepIdentitySetting.componentFibre`) replaces the data and the fixed field of the chosen
  setting by those of the fibre.  Its continuity at the trivial field is that of the function `Φ`
  which the step at the next order reads
  (`HistoryTests.StepIdentitySetting.stepTermIntegrand_univ_one_pos_of_complex`); it agrees there
  with its representative (`ContinuousAt.eq_of_ae_eq`).
* **The region.**  The continuity at the trivial field alone is not carried by a step: the new
  integrand at `W` integrates the old term over the fluctuations `A` with
  `g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n`, at the fields `V_n(A; W)` of the fibre of `W`, which leave every
  small neighbourhood of `V_n = 1`, and the fibres of distinct `W` are disjoint (a bounded `Φ` equal
  to `1` near `V_n = 1` and raised on the fibres of a dense null set of `W` makes the new integrand
  discontinuous at `W = 1`).  The continuity is therefore carried on the region `topReach`: the
  block fields off the frontier of the set `𝒲` of each step whose fibres, where they lie in `𝒲`,
  land in the region of the order before for almost every fluctuation.  Its complement is the set
  off which the term is continuous; the terms vanish off `𝒲`
  (`StepIdentitySetting.stepTermIntegrand_of_notMem_regularSet`), so that the trivial field lies in
  the region once the fibres meet the frontiers of the sets `𝒲` in null sets (`one_mem_topReach`).
  The continuity carried by one step is
  `CoreTerm.continuousAt_integrand_mulFactor_newStepTerm_univ`, which rests on the continuity of
  the new term and of the factor `F` in the interior of `𝒲`
  (`CoreTerm.continuousAt_integrand_newStepTerm_univ_of_mem_interior`,
  `CoreTerm.continuousAt_historyFactor_newStepTerm_univ_of_mem_interior`, `sorry`).

## References

* [WL] `sec:reference-gas`, `lem:flat-values`, `eq:flat-value-ratio`; Supplement
  `S-prop:flat-values`; Core `def:r-operation`, `lem:step-term`, `thm:inductive`(i).
-/

@[expose] public section

open MeasureTheory

open scoped ComplexOrder

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-- **One step of the construction keeps a term without large fields continuous on a region and
positive at a block field once the fresh density has one** (Core, `def:r-operation`; [WL]
`sec:reference-gas`): the operation `𝐑` of the order `n + 1` acts on the small and old components of
the terms of `F T ϱ` (`RunData.oldComponents`), of which a term with the label of `ℓ₀` has none
(`Label.smallOldComponents_eq_empty_of_Z_eq_empty`), so that it has integrals of the construction
(`HasROperationData.of_eq_empty`) and is not dropped, and the new term formed from it is the old
one in the block coordinate (`Density.HasContinuousPositiveTopTerm.rCoreMeanOn`). -/
theorem RunData.hasContinuousPositiveTopTerm_next {C : CubeSystem} (𝔇 : RunData C G) {n : ℕ}
    {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm} {hk : n < C.k}
    {𝔥 : ϱ.TermMarks hk.le} {a : ℝ} {U : Set (GField G (C.cellNum (n + 1)))}
    {V : GField G (C.cellNum (n + 1))} (h : (𝔇.fresh f hk a).HasContinuousPositiveTopTerm hk U V) :
    (𝔇.next f hk 𝔥 a).HasContinuousPositiveTopTerm hk U V := by
  have hS : ∀ i, 𝔇.oldComponents f hk 𝔥 a i ⊆
      ((𝔇.fresh f hk a).term i).label.smallOldComponents (𝔇.op (n + 1)).toOperationParams :=
    Density.markedOldComponents_subset
  refine h.rCoreMeanOn _ _ _ _ _ _ _ (fun i hi ↦ ?_) hS fun p ↦ ⟨𝔇.nextForm f hk 𝔥 a p⟩
  have : Nonempty ((𝔇.fresh f hk a).term i).Field :=
    ⟨(((𝔇.fresh f hk a).term i).blockEquiv (Label.Z_eq_empty_of_eq_top hi)
      ⟨𝔇.freshForm f hk a i⟩).symm V⟩
  exact DensityTerm.ComponentForm.HasROperationData.of_eq_empty _ <| Finset.subset_empty.1 <|
    Label.smallOldComponents_eq_empty_of_Z_eq_empty (Label.Z_eq_empty_of_eq_top hi) ▸ hS i

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
  (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)

/-- **The block coordinate of a term of `ϱ^h_n` with the label of `ℓ₀`** ([WL], the proof of
`lem:flat-values`: "on the trivial term the operation `𝐓_j` holds no integrations"): the block
coordinate of the term (`DensityTerm.blockEquiv`, built from its component form `historyForm`),
which is the map to `V_n` and carries the measure of the term to the Haar measure. -/
abbrev historyBlockEquiv {n : ℕ} (hn : n ≤ S.k) (i : (S.historyDensity 𝔇 β x n hn).Index)
    (h : ((S.historyDensity 𝔇 β x n hn).term i).label = Label.top S.cubeSystem n hn) :
    ((S.historyDensity 𝔇 β x n hn).term i).Field ≃ᵐ GField G (S.cubeSystem.cellNum n) :=
  ((S.historyDensity 𝔇 β x n hn).term i).blockEquiv (Label.Z_eq_empty_of_eq_top h)
    ⟨S.historyForm 𝔇 β x n hn i⟩

/-- **The region which the fluctuations of the terms with the label of `ℓ₀` reach** ([WL]
`sec:reference-gas`: the trivial field lies "in the support of all its test functions, so that the
identities of Section `sec:inductive-class` hold there"; Core `thm:step-identity`,
`lem:step-term`): all block fields at the order `0`, and at the order `n + 1` the block fields
which, for the step of every term of `ϱ^h_n` with the label of `ℓ₀`, lie off the frontier of its
set `𝒲` and, where they lie in `𝒲`, have fluctuations landing in the region of the order `n` for
almost every fluctuation (`StepIdentitySetting.fibreReach` at the region `Ω_{n+1} = 𝕋`), with the
step data of the run (`RunData.stepData`) and the setting of the fibre of the fields of the
components (`StepIdentitySetting.componentFibre`, which fixes the data and the fixed field of the
setting to those of the fibre).

It is the region on which the continuity of the term of the trivial term is carried from one order
to the next (`hasContinuousPositiveTopTerm_historyFresh`).  That it contains the trivial field is
`one_mem_topReach`. -/
def topReach : (n : ℕ) → n ≤ S.k → Set (GField G (S.cubeSystem.cellNum n))
  | 0, _ => Set.univ
  | n + 1, hn => {V | ∀ σ ∈ 𝔇.stepData (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn,
      ∀ (i : (S.historyDensity 𝔇 β x n (Nat.le_of_succ_le hn)).Index)
        (h : ((S.historyDensity 𝔇 β x n (Nat.le_of_succ_le hn)).term i).label =
          Label.top S.cubeSystem n (Nat.le_of_succ_le hn)) (φ : (σ.componentForm i).Fields),
        V ∈ ((σ.setting i).componentFibre (σ.hasReferenceFamilies i) (σ.componentForm i)
          φ).fibreReach (Label.univRegion (Label.noLargeFields_iff_eq_top.2 h))
            (topReach n (Nat.le_of_succ_le hn))}

@[simp]
theorem topReach_zero (h0 : 0 ≤ S.k) : S.topReach 𝔇 β x 0 h0 = Set.univ :=
  rfl

/-- The region of the order `n + 1` is read off the steps of the terms of `ϱ^h_n` with the label of
`ℓ₀` (`topReach`). -/
theorem mem_topReach_succ {n : ℕ} (hn : n + 1 ≤ S.k) {V : GField G (S.cubeSystem.cellNum (n + 1))} :
    V ∈ S.topReach 𝔇 β x (n + 1) hn ↔
      ∀ σ ∈ 𝔇.stepData (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn,
      ∀ (i : (S.historyDensity 𝔇 β x n (Nat.le_of_succ_le hn)).Index)
        (h : ((S.historyDensity 𝔇 β x n (Nat.le_of_succ_le hn)).term i).label =
          Label.top S.cubeSystem n (Nat.le_of_succ_le hn)) (φ : (σ.componentForm i).Fields),
        V ∈ ((σ.setting i).componentFibre (σ.hasReferenceFamilies i) (σ.componentForm i)
          φ).fibreReach (Label.univRegion (Label.noLargeFields_iff_eq_top.2 h))
            (S.topReach 𝔇 β x n (Nat.le_of_succ_le hn)) :=
  Iff.rfl

/-- **The trivial field lies in the region which the fluctuations of the trivial term reach** ([WL]
`sec:reference-gas`: "its reference data, the trivial field, lie in the support of all its test
functions, so that the identities of Section `sec:inductive-class` hold there"; Core
`thm:step-identity`, `lem:old-tests`, `thm:minimiser`): at every order `n ≤ k`, `V_n = 1` lies in
`topReach n`.

`sorry`.  The source states the membership of the trivial field in the supports of the tests and
does not discuss the fluctuations.  The trivial field lies in the interior of the set `𝒲` of each
step (`StepIdentitySetting.one_mem_regularSet`, with a margin), and by recursion the condition asks
that the fibre of `W = 1`, where it lies in `𝒲`, meet the complement of `topReach n` in a null set:
off the frontiers of the sets `𝒲` of the earlier steps.  At `Ω = 𝕋` these sets are cut out by
plaquette bounds only, so their frontiers lie in level sets `|V(∂p) - 1| = ε'` of finitely many
plaquettes, with `ε' > 0`.  Such a level set is that of the squared deviation
`|V(∂p) - 1|² = 2N - 2 Re tr V(∂p)`, a real polynomial in the entries of the field; the deviation
itself is not analytic where `V(∂p) = 1`.  The expected route: the squared deviation is jointly
real analytic in the fluctuations of all the earlier steps, and it is `0 ≠ ε'²` at zero
fluctuations (`fibreField_one`), so each of its level sets is a null set; the domains of the
fluctuations are convex, and Fubini gives null sections, once the membership sets are shown
measurable.  Analyticity along one fibre alone does not suffice: at the deeper levels the inner
fibre starts at a background `V^{(n-1)}`, not at `1`, and the deviation along it need not be
nonconstant.  The joint analyticity needs the background to be analytic in the block field, from
`thm:minimiser` and an implicit-function argument, which are not in Lean.  A possibly simpler
route: if the fibres over `W = 1` keep every plaquette below `ε'` (for instance by
`g ‖A‖ ≤ (π/2) C₁₂ ε_n`), no frontier is reached at all. -/
theorem one_mem_topReach (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) (hreg : S.HasRegularHistories 𝔇) {n : ℕ} (hn : n ≤ S.k)
    (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j) :
    1 ∈ S.topReach 𝔇 β x n hn := by
  have _ := @HistoryTests.StepIdentitySetting.one_mem_regularSet
  have _ := @HistoryTests.StepIdentitySetting.fibreField_one
  sorry

/-- **The terms of `ϱ^h_n` with the label of `ℓ₀` have densities continuous at the trivial field**
(Supplement `S-prop:flat-values`: `N_j[1](1; ℓ₀)` is "the density, with respect to the Haar measure
of `V_j`, of the part of it which carries the label `ℓ₀`, at `V_j = 1`"; [WL] `sec:reference-gas`,
the proof of `lem:flat-values`; Core `thm:inductive`(i)): the integrand of every term with the label
of `ℓ₀`, read in its block coordinate (`historyBlockEquiv`), is almost everywhere equal to a
function continuous at `V_n = 1`.

`sorry`.  This is stronger than the source, which asserts the density of the whole part at
`V_n = 1`: it asks it of each of the Lean terms which carry the part (see the module docstring).
It is stated through a representative, not as the continuity of the integrand itself, because the
integrand of a term which the `𝐑`-operation forms by treating all the components of a term in the
first class (`ROperationData.rCoreTerm`) reads the densities of the integrals of the operation
(`HasROperationData.data`), which `ROperationData.IsConstruction` determines only almost
everywhere.  The source's argument is plausible for each term: the stage coordinates of the Core
have smooth Jacobians and its tests are soft, and the indicators of the treated components are
integrated over the old fields. -/
theorem exists_continuousAt_ae_eq_integrand_historyDensity_top (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hx : S.tube.IsHistory S.K S.k x)
    (hreg : S.HasRegularHistories 𝔇) {n : ℕ} (hn : n ≤ S.k)
    (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (i : (S.historyDensity 𝔇 β x n hn).Index)
    (h : ((S.historyDensity 𝔇 β x n hn).term i).label = Label.top S.cubeSystem n hn) :
    ∃ g : GField G (S.cubeSystem.cellNum n) → ℂ,
      (fun V ↦ ((S.historyDensity 𝔇 β x n hn).term i).integrand
        ((S.historyBlockEquiv 𝔇 β x hn i h).symm V)) =ᵐ[haarField G _] g ∧ ContinuousAt g 1 := by
  sorry

/-- **The step keeps a term with the label of `ℓ₀` continuous on the region of the fluctuations and
positive at the trivial field** (Core, `lem:step-term`, `def:step-operation`, `thm:step-density`;
[WL] `sec:reference-gas`): if a term of `ϱ^h_n` with the label of `ℓ₀` is continuous on
`topReach n` and positive at `V_n = 1` in its block coordinate, and `1 ∈ topReach n`, a term of the
fresh density `F_{n+1} T ϱ^h_n` with the label of `ℓ₀` is continuous on `topReach (n + 1)` and
positive at `V_{n+1} = 1` in its block coordinate.

The term is the new term of `(Ω_{n+1}, 𝖱, Λ_{n+1}) = (𝕋, ∅, 𝕋)` of the old one
(`Label.univStepTermIndex`, `Density.label_term_mulFactor_step_univ`), times the factor `F`
(`Density.mulFactor`), for the step data of the construction, which exist
(`exists_isConstruction_historyDensity`).  Its continuity on `topReach (n + 1)` is that carried by
one step (`Density.continuousAt_integrand_term_mulFactor_step_univ`, which rests on the open leaves
`CoreTerm.continuousAt_integrand_newStepTerm_univ_of_mem_interior` and
`CoreTerm.continuousAt_historyFactor_newStepTerm_univ_of_mem_interior`): `topReach (n + 1)` is the
region `fibreReach` of `topReach n` for the steps of the run (`mem_topReach_succ`).  Its positivity
at the trivial field follows from that of the old term and its continuity at `V_n = 1`
(`Density.integrand_term_mulFactor_step_univ_pos`, with the bounded factor of the step,
`stepData_factorHyp_historyDensity`). -/
theorem hasContinuousPositiveTopTerm_historyFresh (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n + 1 ≤ S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (h : (S.historyDensity 𝔇 β x n (Nat.le_of_succ_le hn)).HasContinuousPositiveTopTerm
      (Nat.le_of_succ_le hn) (S.topReach 𝔇 β x n (Nat.le_of_succ_le hn)) 1)
    (h1 : 1 ∈ S.topReach 𝔇 β x n (Nat.le_of_succ_le hn)) :
    (𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
        (historyCoeff β x n)).HasContinuousPositiveTopTerm hn (S.topReach 𝔇 β x (n + 1) hn) 1 := by
  obtain ⟨i, hi, _, hc, hpos⟩ := h
  obtain ⟨σ, -, hσ⟩ := 𝔇.exists_stepData_eq_some
    (S.exists_isConstruction_historyDensity 𝔇 β x hR hn (hnum n le_rfl))
  have hmem : σ ∈ 𝔇.stepData (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn := hσ
  have hF := S.stepData_factorHyp_historyDensity 𝔇 β x hR hop hx hn hnum σ hmem
  have hΛ := Label.noLargeFields_iff_eq_top.2 hi
  have φ₀ : (σ.componentForm i).Fields := fun X ↦
    (Label.isEmpty_largeComponents_of_Z_eq_empty (Label.Z_eq_empty_of_eq_top hi)).elim X
  dsimp only [RunData.fresh]
  rw [hσ]
  exact ⟨⟨i, Label.univStepTermIndex hΛ⟩, Density.label_term_mulFactor_step_univ σ _ hΛ,
    ⟨Density.stepOptComponentForm _ (some σ) _⟩, fun W hW ↦
      Density.continuousAt_integrand_term_mulFactor_step_univ σ _ hΛ (hF i) hc φ₀
        ((S.mem_topReach_succ 𝔇 β x hn).1 hW σ hmem i hi φ₀) _,
    Density.integrand_term_mulFactor_step_univ_pos σ _ hΛ (hF i)
      (S.isPositive_historyDensity 𝔇 β x n _ i) (hc 1 h1) hpos
      (DensityTerm.toBlock_blockEquiv_symm _ _ _)⟩

/-- **The term of the trivial term is continuous on the region of the fluctuations and positive at
the trivial field** ([WL] `sec:reference-gas`: "its reference data, the trivial field, lie in the
support of all its test functions"; `eq:flat-value-ratio`: `N_j[1](1; ℓ₀) = exp A_j(1) > 0`): some
term of `ϱ^h_n` with the label of `ℓ₀` has, read in its block coordinate (`historyBlockEquiv`), an
integrand continuous at every block field of `topReach n` and positive at `V_n = 1`
(`Density.HasContinuousPositiveTopTerm`).

The source's value is that of the whole part with the label `ℓ₀`; here one term is asked to be
positive, the others being nonnegative, which is the form in which the positivity of the value is
computed (`Density.exists_hasLabelValue_top_pos`).  The term is that of the trivial term
(`Density.HistoryIndexing.HasSmallFieldTerm`, `Core/LabelNumbers.lean`), which passes through no
treated component, so that its integrand reads no data determined only almost everywhere and its
continuity can be asked pointwise.  The proof is an induction on the order: at the order `0` it is
the term of `ϱ₀`, continuous everywhere (`Density.hasContinuousPositiveTopTerm_initial`); the step
gives a term of the fresh density (`hasContinuousPositiveTopTerm_historyFresh`, with the continuity
`sorry`, at the trivial field of the region, `one_mem_topReach`, `sorry`), and the operation, which
treats no component of a term without large fields, keeps it (its weight `384^0 = 1`,
`RunData.hasContinuousPositiveTopTerm_next`). -/
theorem hasContinuousPositiveTopTerm_historyDensity (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hx : S.tube.IsHistory S.K S.k x)
    (hreg : S.HasRegularHistories 𝔇) {n : ℕ} (hn : n ≤ S.k)
    (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j) :
    (S.historyDensity 𝔇 β x n hn).HasContinuousPositiveTopTerm hn (S.topReach 𝔇 β x n hn) 1 := by
  induction n with
  | zero => exact Density.hasContinuousPositiveTopTerm_initial _ hn _
  | succ n ih =>
    exact 𝔇.hasContinuousPositiveTopTerm_next
      (S.hasContinuousPositiveTopTerm_historyFresh 𝔇 β x hR hop hx hn
        (fun j hj ↦ hnum j (Nat.lt_succ_of_le hj))
        (ih (Nat.le_of_succ_le hn) fun j hj ↦ hnum j (Nat.lt_succ_of_lt hj))
        (S.one_mem_topReach 𝔇 β x hR hop hx hreg (Nat.le_of_succ_le hn)
          fun j hj ↦ hnum j (Nat.lt_succ_of_lt hj)))

end ParameterConstants.TubeSetting

end WilsonLoop

end CoreLean
