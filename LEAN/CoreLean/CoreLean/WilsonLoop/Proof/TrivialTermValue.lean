module

public import CoreLean.WilsonLoop.Core.RIntegratedTop
public import CoreLean.WilsonLoop.Core.TrivialStepReach
public import CoreLean.WilsonLoop.Core.TrivialStepTermContinuity
public import CoreLean.WilsonLoop.Proof.NumeratorIntegral
public import CoreLean.WilsonLoop.Proof.RunFlatTerm

/-!
# The terms of `ϱ^h_n` with the label of `ℓ₀` at the trivial field — [WL] `eq:flat-value-ratio`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, the proof of
`lem:flat-values`) divides by `N_j[1](1; ℓ₀) = exp A_j(1) > 0`, the value at `V_j = 1` of the part
of the density with the label `ℓ₀` of the trivial term (`sec:reference-gas`: "its reference data,
the trivial field, lie in the support of all its test functions").  In the Lean densities this part
is carried by several terms (`Density.labelPart`): the new term of the trivial term with
`Ω = Λ = 𝕋`, and the terms which the `𝐑`-operation forms from a term with large fields all of whose
components it treats in the first class (`Label.rLabel`).  The block field of each of them is a
measure-preserving coordinate of its fields (`DensityTerm.blockEquiv`), so that the value of the
part is the value at the trivial field of one representative of their sum continuous there
(`Density.hasLabelValue_flatSum`), and it is positive if one of the terms is continuous and positive
there (`Density.flatSum_representative_pos`).  This file proves that one of these terms in the
densities of a history, the term of the trivial term, is continuous and positive there.  That each
of them has a representative continuous there, from which that of the sum is produced
(`Density.exists_continuousAt_ae_eq_flatSum`), is `Proof/TrivialTermRepresentatives.lean`.

## Main definitions

* `ParameterConstants.TubeSetting.historyBlockEquiv`: the block coordinate of a term of `ϱ^h_n` with
  the label of `ℓ₀` (`DensityTerm.blockEquiv`).
* `ParameterConstants.TubeSetting.topReach`: the region which the fluctuations of the steps of the
  terms with the label of `ℓ₀` reach, by recursion on the order
  (`HistoryTests.StepIdentitySetting.fibreReach`).

## Main statements

* `RunData.hasContinuousPositiveTopTerm_next`: the operation keeps a term with the label of `ℓ₀`
  continuous on a region and positive at a block field.
* `TubeSetting.ae_stepField_mem_topReach`: the fibres of a step at `Ω_{n+1} = 𝕋` land in the
  region almost surely, once the fibres meet the level sets of the plaquettes in null sets
  (`HistoryTests.StepIdentitySetting.ae_plaqDev_stepField_ne`).
* `TubeSetting.mem_topReach_succ_of_plaqDev_ne`, `one_mem_topReach`: a block field with no plaquette
  at the levels `ε'` of the steps lies in the region, as the trivial field does.
* `TubeSetting.hasContinuousPositiveTopTerm_historyFresh_of_blockField`: the step carries the
  continuity on the region, and the positivity at the field `V^{(n)}` of a block field to that block
  field; `TubeSetting.hasContinuousPositiveTopTerm_historyFresh` is the case of the trivial field.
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
* **Pointwise for the term of the trivial term.**  Its integrand reads no such data: the minimiser
  of the step is the unique minimiser of `thm:minimiser` on regular data, and the setting of the
  fibre (`StepIdentitySetting.componentFibre`) replaces the data and the fixed field of the chosen
  setting by those of the fibre.  Its continuity at the trivial field is that of the function `Φ`
  which the step at the next order reads
  (`HistoryTests.StepIdentitySetting.stepTermIntegrand_univ_pos_of_complex`); it agrees there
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
  At `Ω = 𝕋` these frontiers lie in level sets of plaquettes (`Core/TrivialStepReach.lean`), and
  the fibres are asked to meet them in null sets
  (`StepIdentitySetting.ae_plaqDev_stepField_ne`): a requirement of this form of the
  value, which the source asserts without proof.
  The continuity carried by one step is
  `CoreTerm.continuousAt_integrand_mulFactor_newStepTerm_univ`, which rests on the continuity of
  the new term in the interior of `𝒲`
  (`CoreTerm.continuousAt_integrand_newStepTerm_univ_of_mem_interior`) and of the factor
  `F` on `𝒲` (`CoreTerm.continuousAt_historyFactor_newStepTerm_univ_of_mem_regularSet`).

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
(`HasROperationData.of_noLargeFields`). The operation keeps the term, which is unchanged in
the block coordinate (`Density.HasContinuousPositiveTopTerm.rCoreMeanOn`). -/
theorem RunData.hasContinuousPositiveTopTerm_next {C : CubeSystem} (𝔇 : RunData C G) {n : ℕ}
    {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm} {hk : n < C.k}
    {𝔥 : ϱ.TermMarks hk.le} {a : ℝ} {U : Set (GField G (C.cellNum (n + 1)))}
    {V : GField G (C.cellNum (n + 1))} (h : (𝔇.fresh f hk a).HasContinuousPositiveTopTerm hk U V) :
    (𝔇.next f hk 𝔥 a).HasContinuousPositiveTopTerm hk U V := by
  refine h.rCoreMeanOn _ _ _ _ _ _ _ (fun i hi ↦ ?_) Density.markedOldComponents_subset
    fun p ↦ ⟨𝔇.nextForm f hk 𝔥 a p⟩
  exact DensityTerm.ComponentForm.HasROperationData.of_noLargeFields _
    (Label.noLargeFields_iff_eq_top.2 hi) (Density.markedOldComponents_subset i)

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

/-- **The fibres of a step at `Ω_{n+1} = 𝕋` land in the region almost surely** (Core,
`thm:step-identity`, `lem:step-term`; [WL] `sec:reference-gas`): for every setting of a step of the
order `n` at `Ω_{n+1} = 𝕋`, every field `V^{out}_n` and every field `W` of its set `𝒲`, the field
`V_n(A; W)` lies in `topReach n` for almost every fluctuation `A` of the domain
`g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n`.

By induction on the order.  At the order `0` the region is every field.  At the order `n + 1`, the
field `V_{n+1}(A; W)` lies in the region `fibreReach` of each step of the run
(`StepIdentitySetting.mem_fibreReach_of_plaqDev_ne`) as soon as none of its positive plaquettes is
at the level `ε'` of the step, since the fibres of the fields of the sets `𝒲` of these steps land in
`topReach n` almost surely, by induction.  The steps of the run are those of the countably many
terms with the label of `ℓ₀` of one step datum, and the field has finitely many plaquettes; for each
the level set is null (`StepIdentitySetting.ae_plaqDev_stepField_ne`, with `ε' > 0`). -/
theorem ae_stepField_mem_topReach [ConnectedSpace G.carrier] {n : ℕ} (hk : n < S.cubeSystem.k)
    {H : HistoryTests S.cubeSystem G} {r : ℝ} {L' : ℕ} {O : OldTestsConstants}
    {K : MinimiserConstants G r L'} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
    {ℓ : Label S.cubeSystem n} (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)
    {Ω : ℓ.newRegions hk} (hΩ : (Ω : Finset (S.cubeSystem.r (n + 1) hk).Idx) = Finset.univ)
    (Vout : ℓ.stepOutBonds Ω → G.carrier) {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier}
    (hw : w ∈ T.regularSet Ω Vout) :
    ∀ᵐ A ∂(volume.restrict (fluctDomain H.cubeTest.hG T.g (H.stepRadius O n))),
      H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout) ∈
        S.topReach 𝔇 β x n hk.le := by
  induction n generalizing H r L' O K hr hG eMc with
  | zero => exact ae_of_all _ fun _ ↦ Set.mem_univ _
  | succ n ih =>
    have hn : n + 1 ≤ S.k := hk.le
    let ϱ := S.historyDensity 𝔇 β x n (Nat.le_of_succ_le hn)
    have hlev : ∀ σ ∈ 𝔇.stepData (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn,
        ∀ᵐ A ∂(volume.restrict (fluctDomain H.cubeTest.hG T.g (H.stepRadius O (n + 1)))),
          ∀ i : ϱ.Index, (ϱ.term i).label = Label.top S.cubeSystem n (Nat.le_of_succ_le hn) →
            ∀ p : Site (S.cubeSystem.cellNum (n + 1)) × Fin 4 × Fin 4, p.2.1 < p.2.2 →
              (plaqDev (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) p :
                ℝ) ≠ 𝔇.c.historyTests.newDataConstant (σ.setting i).ε := by
      intro σ _
      refine ae_all_iff.2 fun i ↦ ?_
      by_cases h : (ϱ.term i).label = Label.top S.cubeSystem n (Nat.le_of_succ_le hn)
      · refine (ae_all_iff.2 fun p ↦ ?_).mono fun _ hA _ ↦ hA
        by_cases hp : p.2.1 < p.2.2
        · exact (T.ae_plaqDev_stepField_ne hΩ Vout hw hp ((σ.setting i).newDataConstant_pos
            (Label.univRegion (Label.noLargeFields_iff_eq_top.2 h)))).mono fun _ hA _ ↦ hA
        · exact ae_of_all _ fun _ hp' ↦ absurd hp' hp
      · exact ae_of_all _ fun _ h' ↦ absurd h' h
    rcases hs : 𝔇.stepData (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn with _ | σ
    · exact ae_of_all _ fun _ ↦ (S.mem_topReach_succ 𝔇 β x hn).2 fun σ hσ ↦ by
        rw [hs] at hσ; exact absurd hσ (by simp)
    · filter_upwards [hlev σ (hs ▸ rfl)] with A hA
      refine (S.mem_topReach_succ 𝔇 β x hn).2 fun σ' hσ' i h φ ↦ ?_
      obtain rfl : σ' = σ := Option.some_inj.1 (hσ'.symm.trans hs)
      have hΛ := Label.noLargeFields_iff_eq_top.2 h
      exact ((σ'.setting i).componentFibre (σ'.hasReferenceFamilies i) (σ'.componentForm i)
        φ).mem_fibreReach_of_plaqDev_ne (Label.coe_univRegion hΛ) (fun p hp ↦ hA i h p hp)
        fun Vout' w' hw' ↦ ih hn _ (Label.coe_univRegion hΛ) Vout' hw'

/-- **A block field with no plaquette at the levels `ε'` of the steps lies in the region which the
fluctuations reach** (Core, `thm:step-identity`, `lem:step-term`; [WL] `sec:reference-gas`,
`lem:background-averages`): it lies in the region `fibreReach` of each step
(`StepIdentitySetting.mem_fibreReach_of_plaqDev_ne`), since the fibres of the fields of the sets `𝒲`
land in `topReach n` almost surely (`ae_stepField_mem_topReach`). -/
theorem mem_topReach_succ_of_plaqDev_ne [ConnectedSpace G.carrier] {n : ℕ} (hn : n + 1 ≤ S.k)
    {V : GField G (S.cubeSystem.cellNum (n + 1))}
    (hV : ∀ σ ∈ 𝔇.stepData (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn, ∀ i,
      ((S.historyDensity 𝔇 β x n (Nat.le_of_succ_le hn)).term i).label.NoLargeFields →
      ∀ p : Site (S.cubeSystem.cellNum (n + 1)) × Fin 4 × Fin 4, p.2.1 < p.2.2 →
        (plaqDev V p : ℝ) ≠ 𝔇.c.historyTests.newDataConstant (σ.setting i).ε) :
    V ∈ S.topReach 𝔇 β x (n + 1) hn := by
  refine (S.mem_topReach_succ 𝔇 β x hn).2 fun σ hσ i h φ ↦ ?_
  have hΛ := Label.noLargeFields_iff_eq_top.2 h
  exact ((σ.setting i).componentFibre (σ.hasReferenceFamilies i) (σ.componentForm i)
    φ).mem_fibreReach_of_plaqDev_ne (Label.coe_univRegion hΛ) (hV σ hσ i hΛ)
    fun Vout w hw ↦ S.ae_stepField_mem_topReach 𝔇 β x hn _ (Label.coe_univRegion hΛ) Vout hw

/-- **The trivial field lies in the region which the fluctuations of the trivial term reach** ([WL]
`sec:reference-gas`: "its reference data, the trivial field, lie in the support of all its test
functions, so that the identities of Section `sec:inductive-class` hold there"; Core
`thm:step-identity`, `lem:old-tests`, `thm:minimiser`): at every order `n ≤ k`, `V_n = 1` lies in
`topReach n`.

The source states the membership of the trivial field in the supports of the tests and does not
discuss the fluctuations.  The plaquettes of the trivial field are at the level `0 < ε'`
(`mem_topReach_succ_of_plaqDev_ne`).  No hypothesis on the run or the history is needed: the null
level sets hold in every setting of a step.  The group is connected, as in the source ([WL]: `G`
compact, connected and simple), which they need. -/
theorem one_mem_topReach [ConnectedSpace G.carrier] {n : ℕ} (hn : n ≤ S.k) :
    1 ∈ S.topReach 𝔇 β x n hn := by
  cases n with
  | zero => exact Set.mem_univ _
  | succ n =>
    refine S.mem_topReach_succ_of_plaqDev_ne 𝔇 β x hn fun σ _ i hΛ p _ ↦ ?_
    rw [plaqDev_one, NNReal.coe_zero]
    exact ((σ.setting i).newDataConstant_pos (Label.univRegion hΛ)).ne

/-- **The step keeps a term with the label of `ℓ₀` continuous on the region of the fluctuations and
positive over a block field** (Core, `lem:step-term`, `def:step-operation`, `thm:step-density`;
[WL] `lem:background-averages`, `sec:reference-gas`): let `V` be a block field of the order `n + 1`
at which `χ_{n+1}(𝕋)` does not vanish, and let its field `V^{(n)}` (`HistoryTests.torusReference`)
lie in `topReach n`, where `χ_n(𝕋)` is continuous and does not vanish at it.  If a term of `ϱ^h_n`
with the label of `ℓ₀` is continuous on `topReach n` and positive at `V^{(n)}` in its block
coordinate, a term of the fresh density `F_{n+1} T ϱ^h_n` with the label of `ℓ₀` is continuous on
`topReach (n + 1)` and positive at `V` in its block coordinate.

The term is the new term of `(Ω_{n+1}, 𝖱, Λ_{n+1}) = (𝕋, ∅, 𝕋)` of the old one
(`Label.univStepTermIndex`, `Density.label_term_mulFactor_step_univ`), times the factor `F`
(`Density.mulFactor`), for the step data of the construction, which exist
(`exists_isConstruction_historyDensity`).  Its continuity on `topReach (n + 1)` is that carried by
one step (`Density.continuousAt_integrand_term_mulFactor_step_univ`, which rests on
`CoreTerm.continuousAt_integrand_newStepTerm_univ_of_mem_interior`): `topReach (n + 1)` is the
region `fibreReach` of `topReach n` for the steps of the run (`mem_topReach_succ`).  Its positivity
is that of `Density.integrand_term_mulFactor_step_univ_pos_of_blockField`, with the bounded
factor of the step (`stepData_factorHyp_historyDensity`). -/
theorem hasContinuousPositiveTopTerm_historyFresh_of_blockField (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n + 1 ≤ S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    {V : GField G (S.cubeSystem.cellNum (n + 1))}
    (hχV : 𝔇.c.historyTests.regionTest (n + 1) hn Finset.univ V ≠ 0)
    (hχc : ContinuousAt (𝔇.c.historyTests.labelTest
      (Label.top S.cubeSystem n (Nat.le_of_succ_le hn))) (𝔇.c.historyTests.torusReference hn V))
    (hχ : 𝔇.c.historyTests.labelTest (Label.top S.cubeSystem n (Nat.le_of_succ_le hn))
      (𝔇.c.historyTests.torusReference hn V) ≠ 0)
    (h : (S.historyDensity 𝔇 β x n (Nat.le_of_succ_le hn)).HasContinuousPositiveTopTerm
      (Nat.le_of_succ_le hn) (S.topReach 𝔇 β x n (Nat.le_of_succ_le hn))
      (𝔇.c.historyTests.torusReference hn V))
    (hV : 𝔇.c.historyTests.torusReference hn V ∈
      S.topReach 𝔇 β x n (Nat.le_of_succ_le hn)) :
    (𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
        (historyCoeff β x n)).HasContinuousPositiveTopTerm hn (S.topReach 𝔇 β x (n + 1) hn) V := by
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
    Density.integrand_term_mulFactor_step_univ_pos_of_blockField σ _ hΛ (hF i)
      (S.isPositive_historyDensity 𝔇 β x n _ i) hχV (hi ▸ hχc) (hi ▸ hχ) (hc _ hV) hpos
      (DensityTerm.toBlock_blockEquiv_symm _ _ _)⟩

/-- **The step keeps a term with the label of `ℓ₀` continuous on the region of the fluctuations and
positive at the trivial field** (Core, `lem:step-term`, `def:step-operation`, `thm:step-density`;
[WL] `sec:reference-gas`): if a term of `ϱ^h_n` with the label of `ℓ₀` is continuous on
`topReach n` and positive at `V_n = 1` in its block coordinate, and `1 ∈ topReach n`, a term of the
fresh density `F_{n+1} T ϱ^h_n` with the label of `ℓ₀` is continuous on `topReach (n + 1)` and
positive at `V_{n+1} = 1` in its block coordinate.

It is `hasContinuousPositiveTopTerm_historyFresh_of_blockField` at `V = 1`, whose field `V^{(n)}` is
trivial (`MinimiserSetting.torusReference_one`). -/
theorem hasContinuousPositiveTopTerm_historyFresh (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n + 1 ≤ S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (h : (S.historyDensity 𝔇 β x n (Nat.le_of_succ_le hn)).HasContinuousPositiveTopTerm
      (Nat.le_of_succ_le hn) (S.topReach 𝔇 β x n (Nat.le_of_succ_le hn)) 1)
    (h1 : 1 ∈ S.topReach 𝔇 β x n (Nat.le_of_succ_le hn)) :
    (𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
        (historyCoeff β x n)).HasContinuousPositiveTopTerm hn (S.topReach 𝔇 β x (n + 1) hn) 1 := by
  have hS := (hnum n le_rfl).minimiserSetting
  have hκ := (hnum n le_rfl).stepIdentityHyp.choose_spec.numbers.κs_pos
  have hε := (hnum n le_rfl).stepIdentityHyp.choose_spec.numbers.ε_pos
  have h𝔱 := hS.torusReference_one
    ((hnum n le_rfl).usesMeanTransports.transport_eq ▸ TransportRule.mean_transportsOne _ _) hn
  refine S.hasContinuousPositiveTopTerm_historyFresh_of_blockField 𝔇 β x hR hop hx hn hnum
    ((hS.regionTest_one hκ (n + 1) hn _).trans_ne one_ne_zero) ?_ ?_ ?_ ?_ <;> rw [h𝔱]
  · exact continuousAt_const.congr
      ((hS.eventually_labelTest_eq_one hκ hε _).mono fun _ hV ↦ hV.symm)
  · exact (hS.labelTest_one hκ _).trans_ne one_ne_zero
  · exact h
  · exact h1

/-- **The term of the trivial term is continuous on the region of the fluctuations and positive at
the trivial field** ([WL] `sec:reference-gas`: "its reference data, the trivial field, lie in the
support of all its test functions"; `eq:flat-value-ratio`: `N_j[1](1; ℓ₀) = exp A_j(1) > 0`): some
term of `ϱ^h_n` with the label of `ℓ₀` has, read in its block coordinate (`historyBlockEquiv`), an
integrand continuous at every block field of `topReach n` and positive at `V_n = 1`
(`Density.HasContinuousPositiveTopTerm`).

The source's value is that of the whole part with the label `ℓ₀`; here one term is asked to be
positive, the others being nonnegative, from which the value of a representative of the flat sum is
positive (`Density.flatSum_representative_pos`).  The term is that of the trivial term
(`Density.HistoryIndexing.HasSmallFieldTerm`, `Core/LabelNumbers.lean`), which passes through no
treated component, so that its integrand reads no data determined only almost everywhere and its
continuity can be asked pointwise.  The proof is an induction on the order: at the order `0` it is
the term of `ϱ₀`, continuous everywhere (`Density.hasContinuousPositiveTopTerm_initial`); the step
gives a term of the fresh density (`hasContinuousPositiveTopTerm_historyFresh`, at the trivial
field, whose field `V^{(n)}` is trivial, `MinimiserSetting.torusReference_one`, and lies in the
region, `one_mem_topReach`, which rests on the null level sets
`StepIdentitySetting.ae_plaqDev_stepField_ne`), and the operation, which treats no component
of a term without large fields, keeps it (its weight `384^0 = 1`,
`RunData.hasContinuousPositiveTopTerm_next`). -/
theorem hasContinuousPositiveTopTerm_historyDensity [ConnectedSpace G.carrier] (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n ≤ S.k)
    (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j) :
    (S.historyDensity 𝔇 β x n hn).HasContinuousPositiveTopTerm hn (S.topReach 𝔇 β x n hn) 1 := by
  induction n with
  | zero => exact Density.hasContinuousPositiveTopTerm_initial _ hn _
  | succ n ih =>
    exact 𝔇.hasContinuousPositiveTopTerm_next
      (S.hasContinuousPositiveTopTerm_historyFresh 𝔇 β x hR hop hx hn
        (fun j hj ↦ hnum j (Nat.lt_succ_of_le hj))
        (ih (Nat.le_of_succ_le hn) fun j hj ↦ hnum j (Nat.lt_succ_of_lt hj))
        (S.one_mem_topReach 𝔇 β x (Nat.le_of_succ_le hn)))

end ParameterConstants.TubeSetting

end WilsonLoop

end CoreLean
