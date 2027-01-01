module

public import CoreLean.WilsonLoop.Core.StageComponentIntegralContinuity
public import CoreLean.WilsonLoop.Core.TrivialTermRepresentative
public import CoreLean.WilsonLoop.Proof.BoxContinuity
public import CoreLean.WilsonLoop.Proof.TrivialTermValue

/-!
# Continuous representatives along the run of a history

The terms of the densities `ϱ^h_n` of a history with the label of `ℓ₀` have densities continuous at
the trivial field ([WL] `Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`,
`sec:reference-gas`, `eq:flat-value-ratio`; Supplement `S-prop:flat-values`).  This is carried
along the run `ϱ^h_{n+1} = 𝐑 F_{n+1} T ϱ^h_n` as an almost everywhere defined property
(`ExpansionTerm.HasContinuousRepresentativeOn`) on the regions `topReach n`, which contain the
trivial field.  The step and the operation are proved here on the terms which come from a term with
the label of `ℓ₀`.  The terms which the operation forms by treating all the components of a term
with large fields are one statement on the operation, a `sorry`.

## Main statements

* `RunData.hasContinuousRepresentativeOn_term_next`: the operation keeps the representatives of the
  terms of `F T ϱ` with the label of `ℓ₀`.
* `TubeSetting.hasContinuousRepresentativeOn_term_historyFresh`: the step carries the
  representatives of the terms of `ϱ^h_n` with the label of `ℓ₀` from `topReach n` to
  `topReach (n + 1)`.
* `TubeSetting.hasContinuousRepresentativeOn_term_historyDensity_succ_of_ne_top`: the terms which
  the operation forms by treating all the components of a term with large fields have
  representatives continuous on `topReach (n + 1)` (`sorry`).
* `TubeSetting.hasContinuousRepresentativeOn_term_historyDensity`: every term of `ϱ^h_n` with the
  label of `ℓ₀` has a representative continuous on `topReach n`, by induction on the order.
* `TubeSetting.exists_continuousAt_ae_eq_integrand_historyDensity_top`: the integrands of these
  terms are almost everywhere equal to functions continuous at the trivial field.

## Implementation notes

* **A representative continuous at the trivial field is asked of every term.**  The source asserts
  the value of the whole part, `exp A_j(1)` (Supplement `S-prop:flat-values`: the density of the
  part at `V_j = 1`); that each of its terms has a density continuous at the trivial field is
  stronger.  The value is that of one representative of the flat sum
  (`Density.hasLabelValue_flatSum`, `Density.flatSum_representative_pos`), and the representatives
  of the single terms serve only to produce it (`Density.exists_continuousAt_ae_eq_flatSum`).  The
  continuity is asked of a representative, not of the integrand itself: the integrands of the terms
  formed by the `𝐑`-operation with components in the first class read data which
  `ROperationData.IsConstruction` determines only almost everywhere, and their values at the single
  trivial field depend on the choice of these data.
* **The conditions of `lem:operation-tests`.**  The weight `w^r_X(V_n)` of a treated component is
  set to `0` where the logarithm of the data of the box or the background field `U_{n,X}(V_n)` is
  not defined.  Its cut-off vanishes there, and the weight is continuous, only if the numbers `M₀`,
  `ε_n` of the operation are small against the constants of the box; and the sharp tests of the
  operation at `2 a_⋆` equal one on the support of the others only if `δ̄_n ≤ 2 a_⋆`.  The Core has
  both from its choice of the constants (`eq:relic-data-room`, `lem:operation-tests`,
  `prop:box-background`); here they are the hypothesis `TubeSetting.IsTestedOperationNumbers`, which
  the run data of the construction satisfy (`RunFamily.IsWLRun.isTestedOperationNumbers`).  What can
  fail without them is the induction, which asks the continuity on the whole of `topReach n`: the
  weight can jump at fields of this region, those whose data of the box have `‖V' - 1‖ = 1` or lie
  on the frontier of the domain of `U_{n,X}`.  They are away from the trivial field, so the
  continuity there is not what these conditions decide.

## References

* [WL] `sec:reference-gas`, `eq:flat-value-ratio`; Supplement `S-prop:flat-values`; Core
  `lem:step-term`, `thm:step-density`, `def:r-operation`, `thm:r-operation`, `lem:operation-tests`,
  `prop:preparatory`, `prop:history-regular`, `thm:inductive`(i).
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-- **The operation keeps the continuous representatives of the terms with the label of `ℓ₀`**
(Core, `def:r-operation`; [WL] `sec:reference-gas`): a term of `𝐑 F T ϱ` formed from a term of
`F T ϱ` with the label of `ℓ₀` has a representative continuous on `U` if that term has one, the
operation of the order `n + 1` treating none of its components
(`Density.hasContinuousRepresentativeOn_term_rCoreMeanOn`). -/
theorem RunData.hasContinuousRepresentativeOn_term_next {C : CubeSystem} (𝔇 : RunData C G) {n : ℕ}
    {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm} {hk : n < C.k}
    {𝔥 : ϱ.TermMarks hk.le} {a : ℝ} (p : (𝔇.next f hk 𝔥 a).Index)
    (hp : ((𝔇.fresh f hk a).term p.1).label = Label.top C (n + 1) hk)
    {U : Set (GField G (C.cellNum (n + 1)))}
    (h : ((𝔇.fresh f hk a).term p.1).HasContinuousRepresentativeOn U) :
    ((𝔇.next f hk 𝔥 a).term p).HasContinuousRepresentativeOn U :=
  Density.hasContinuousRepresentativeOn_term_rCoreMeanOn (F := 𝔇.freshForm f hk a) _ _ _ _ _ _ _
    Density.markedOldComponents_subset p ⟨𝔇.nextForm f hk 𝔥 a p⟩ hp h

/-- **The step carries the continuous representatives of the terms with the label of `ℓ₀`** (Core,
`lem:step-term`, `thm:step-density`; [WL] `sec:reference-gas`; Supplement `S-prop:flat-values`): if
every term of `ϱ^h_n` with the label of `ℓ₀` has a representative continuous on `topReach n`, every
term of the fresh density `F_{n+1} T ϱ^h_n` with that label has one continuous on
`topReach (n + 1)`, the region which the fluctuations of these steps carry to `topReach n`
(`mem_topReach_succ`), for the numbers of the steps up to `n`. -/
theorem ParameterConstants.TubeSetting.hasContinuousRepresentativeOn_term_historyFresh {L : ℕ}
    {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
    (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n + 1 ≤ S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (h : ∀ i, ((S.historyDensity 𝔇 β x n (Nat.le_of_succ_le hn)).term i).label =
        Label.top S.cubeSystem n (Nat.le_of_succ_le hn) →
      ((S.historyDensity 𝔇 β x n (Nat.le_of_succ_le hn)).term i).HasContinuousRepresentativeOn
        (S.topReach 𝔇 β x n (Nat.le_of_succ_le hn)))
    (p : (𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn (historyCoeff β x n)).Index)
    (hp : ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term p).label = Label.top S.cubeSystem (n + 1) hn) :
    ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term p).HasContinuousRepresentativeOn
        (S.topReach 𝔇 β x (n + 1) hn) := by
  have hF := S.stepData_factorHyp_historyDensity 𝔇 β x hR hop hx hn hnum
  have hU := fun V ↦ (S.mem_topReach_succ 𝔇 β x hn (V := V)).1
  revert p hp
  dsimp only [RunData.fresh]
  cases hσ : 𝔇.stepData (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn with
  | none => exact fun p ↦ p.elim
  | some σ =>
    exact Density.hasContinuousRepresentativeOn_term_mulFactor_step σ _ (hF σ hσ)
      (fun i hi φ V hV ↦ hU V hV σ hσ i hi φ) h

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
  (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)

/-- **The terms which the operation forms by treating all the components of a term have continuous
representatives** (Core, `thm:r-operation`, with `prop:preparatory` and `prop:history-regular`;
Supplement `S-prop:flat-values`): a term of `ϱ^h_{n+1} = 𝐑 F_{n+1} T ϱ^h_n` with the label of `ℓ₀`
which the operation forms from a term of `F_{n+1} T ϱ^h_n` with another label, that is, with large
fields all of whose components it treats in the first class (`Label.rLabel`), has a representative
continuous on `topReach (n + 1)`.

`sorry`.  In each component `X` the operation integrates the old term with the factors `Π^Θ_X` over
the old fields and the field in the box, and gives the new field in the box the density
`w^r_X / 𝒩^r_X`; the soft test `χ_{n+1}(X^{∼-6})` stands before it, since `X` is in the first class
(Core `def:r-operation`, `eq:r-component`; `ROperationData.rCoreTerm`).  What enters is

* `prop:preparatory`: the factors which the stages remove, with the coordinates of a stage
  (`lem:stage-coordinates`) and the slice of the box (`lem:box-slice`), in which the integral over
  the old fields is one over a fixed domain with a Jacobian smooth in `V_{n+1}`;
* `prop:history-regular`: the data on the support of the tests are regular in the layers, so that
  the minimisers and logarithms which the term reads are defined and continuous there;
* `thm:r-operation`: the operation and its integrals (`lem:r-integrals`), with
  `lem:operation-tests` and `prop:box-background`, the hypothesis `htest`, by which the sharp tests
  equal one on the support of the soft ones and the weight `w^r_X` is continuous.

The source has no separate statement of the continuity.  It is asked on `topReach (n + 1)` only,
which is what the step at the next order reads.  On paper it holds at every field, since no factor
jumps where the others do not vanish:

* *The new field.*  Every cube of `𝗌_{n+1}` carries a soft test of `V_{n+1}`: those of `Ω_{n+1}` and
  of `X \ W_n^{∼4}` the tests of the old term, whose cubes `□^{∼4}` miss the box `Λ_X`
  (`Label.IsSmallOld.disjoint_cubeSupport_treatedBox_of_notMem`), and those of
  `X^{∼-6} = W_n^{∼4}` the test `χ_{n+1}(X^{∼-6})`.  Where they do not vanish, all the plaquettes of
  `V_{n+1}` are at most `2 (1 + κ_s) ε_{n+1} ≤ 4 (1 + κ_s) ε̂`, with `ε̂` the bound of `ε_n` in
  `lem:old-tests` (`CubeTestParams.plaqDev_le_of_testProduct_ne_zero`).  This is below the levels at
  which a factor can jump, `ε' = 2 L² (1 + κ_s) ε̂` of the regular set and `a^v_1 ≥ 4 B₃ ε'` of the
  minimisers, so the term vanishes near every field with a plaquette at one of them.
* *The weight of the box.*  Where the integral over the old fields does not vanish, `V^r_Λ` is
  defined; where the cut-off of `w^r_X` does not vanish either, the plaquettes in the box are at
  most `(5 B₈ M⁶ + 4 (1 + κ_s) M₀) ε_{n+1}`, inside the domain of `U_{n+1,X}`
  (`eq:relic-data-room`).  The quotient `w^r_X / 𝒩^r_X` is bounded (`prop:box-denominator`).
* *The old fields.*  At fixed coordinates of the stages, the sharp factors of `Π^Θ_X` equal one
  where the soft ones do not vanish, and so do those of the label which read the new field.  The
  tests of the scale `h` which remain next to `χ_{h,1/2}` (the remark after `prop:preparatory`)
  read the old fields only, and do not move with `V_{n+1}`.  The frontiers which remain,
  `‖B'(b)‖ = δ'_{n+1}`, the level `a_⋆` of the data of `χ_{h,1/2}` and the spheres of the
  coordinates `B_j` and of the fluctuation fields, are null sets of the old fields for every
  `V_{n+1}`.
* *The lower orders.*  A plaquette of `V_j` which no test of the order `j` controls has no corner in
  `Ω_j`, so that its bonds do not move with the field of the next order: whether a minimiser which
  reads it is defined does not depend on `V_{n+1}`. -/
theorem hasContinuousRepresentativeOn_term_historyDensity_succ_of_ne_top
    [ConnectedSpace G.carrier] (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) (hreg : S.HasRegularHistories 𝔇)
    (htest : S.IsTestedOperationNumbers 𝔇) {n : ℕ} (hn : n + 1 ≤ S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (p : (𝔇.next (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (S.historyMarks 𝔇 β x n (Nat.le_of_succ_le hn)) (historyCoeff β x n)).Index)
    (hp : ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term p.1).label ≠ Label.top S.cubeSystem (n + 1) hn)
    (h : ((S.historyDensity 𝔇 β x (n + 1) hn).term p).label =
      Label.top S.cubeSystem (n + 1) hn) :
    ((S.historyDensity 𝔇 β x (n + 1) hn).term p).HasContinuousRepresentativeOn
      (S.topReach 𝔇 β x (n + 1) hn) := by
  -- the sharp tests equal one where the soft ones do not vanish, and the background of the box is
  -- defined there (`lem:operation-tests`, `prop:box-background`)
  have _ := @IsTestedOperationNumbers.operationFactorsEqOne _ _ _ _ _ _ S 𝔇 htest hR hop x hx
  have _ := IsTestedOperationNumbers.exists_boxBackgroundProperty htest hR hop hx
  -- the box factors are continuous where the new soft tests do not vanish; after the integration
  -- the representative is extended across the zeros of the tests
  have _ := @IsTestedOperationNumbers.continuousAt_boxTestFactorAt
  have _ := @IsTestedOperationNumbers.continuousAt_boxDensity
  have _ := @ExpansionTerm.HasContinuousRepresentativeOn.of_isBigO.{0, 0}
  -- the coordinates of the stages, the old fields and their density are continuous in the new field
  have _ := @MinimiserConstants.IsStageNumbers.continuousAt_stageMap_of_le
  have _ := @MinimiserConstants.IsStageNumbers.continuousOn_stageChain_uncurry
  have _ := @MinimiserConstants.IsStageNumbers.continuousOn_stagePoint
  have _ := @MinimiserConstants.IsStageNumbers.continuousOn_stageJacobian
  sorry

/-- **The terms of `ϱ^h_n` with the label of `ℓ₀` have representatives continuous on the region of
the fluctuations** ([WL] `sec:reference-gas`; Supplement `S-prop:flat-values`; Core
`thm:inductive`(i)), by induction on the order: the term of `ϱ₀` is continuous everywhere
(`Density.hasContinuousRepresentativeOn_term_initial`).  At the order `n + 1` the term comes by the
operation from a term of `F_{n+1} T ϱ^h_n`.  If that term has the label of `ℓ₀`, the step gives its
representative (`hasContinuousRepresentativeOn_term_historyFresh`) and the operation, which treats
none of its components, keeps it (`RunData.hasContinuousRepresentativeOn_term_next`).  If not, the
operation treats all of its components
(`hasContinuousRepresentativeOn_term_historyDensity_succ_of_ne_top`, `sorry`).

The four parts go together.  The step at the order `n` asks a representative on `topReach n` of
*every* term of `ϱ^h_n` with the label of `ℓ₀`, also of those which the operation formed at an
earlier order by treating all the components of a term with large fields.  So already the terms
which come at every order from a term with this label rest on the last part, once the operation is
active. -/
theorem hasContinuousRepresentativeOn_term_historyDensity [ConnectedSpace G.carrier]
    (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇) (hx : S.tube.IsHistory S.K S.k x)
    (hreg : S.HasRegularHistories 𝔇) (htest : S.IsTestedOperationNumbers 𝔇) {n : ℕ} (hn : n ≤ S.k)
    (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (i : (S.historyDensity 𝔇 β x n hn).Index)
    (h : ((S.historyDensity 𝔇 β x n hn).term i).label = Label.top S.cubeSystem n hn) :
    ((S.historyDensity 𝔇 β x n hn).term i).HasContinuousRepresentativeOn
      (S.topReach 𝔇 β x n hn) := by
  induction n with
  | zero => exact Density.hasContinuousRepresentativeOn_term_initial _ i _
  | succ n ih =>
    have hnum' : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j :=
      fun j hj ↦ hnum j (Nat.lt_succ_of_le hj)
    by_cases hp : ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
        (historyCoeff β x n)).term i.1.1).label = Label.top S.cubeSystem (n + 1) hn
    · exact 𝔇.hasContinuousRepresentativeOn_term_next i hp
        (S.hasContinuousRepresentativeOn_term_historyFresh 𝔇 β x hR hop hx hn hnum'
          (ih (Nat.le_of_succ_le hn) fun j hj ↦ hnum j (Nat.lt_succ_of_lt hj)) i.1.1 hp)
    · exact S.hasContinuousRepresentativeOn_term_historyDensity_succ_of_ne_top 𝔇 β x hR hop hx hreg
        htest hn hnum' i hp h

/-- **The terms of `ϱ^h_n` with the label of `ℓ₀` have densities continuous at the trivial field**
(Supplement `S-prop:flat-values`: `N_j[1](1; ℓ₀)` is "the density, with respect to the Haar measure
of `V_j`, of the part of it which carries the label `ℓ₀`, at `V_j = 1`"; [WL] `sec:reference-gas`,
the proof of `lem:flat-values`; Core `thm:inductive`(i)): the integrand of every term with the label
of `ℓ₀`, read in its block coordinate (`historyBlockEquiv`), is almost everywhere equal to a
function continuous at `V_n = 1`.

The representative is that of `hasContinuousRepresentativeOn_term_historyDensity`, continuous on the
region `topReach n`, which contains the trivial field (`one_mem_topReach`).

This is stronger than the source, which asserts the density of the whole part at
`V_n = 1`: it asks it of each of the Lean terms which carry the part (see the module docstring).
It is stated through a representative, not as the continuity of the integrand itself, because the
integrand of a term which the `𝐑`-operation forms by treating all the components of a term in the
first class (`ROperationData.rCoreTerm`) reads the densities of the integrals of the operation
(`HasROperationData.data`), which `ROperationData.IsConstruction` determines only almost
everywhere.  The group is connected, as in the source ([WL]: `G` compact,
connected and simple; the standing setting of the Core), which the regularity of the region of the
fluctuations needs (`ae_stepField_mem_topReach`). -/
theorem exists_continuousAt_ae_eq_integrand_historyDensity_top [ConnectedSpace G.carrier]
    (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇) (hx : S.tube.IsHistory S.K S.k x)
    (hreg : S.HasRegularHistories 𝔇) (htest : S.IsTestedOperationNumbers 𝔇) {n : ℕ} (hn : n ≤ S.k)
    (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (i : (S.historyDensity 𝔇 β x n hn).Index)
    (h : ((S.historyDensity 𝔇 β x n hn).term i).label = Label.top S.cubeSystem n hn) :
    ∃ g : GField G (S.cubeSystem.cellNum n) → ℂ,
      (fun V ↦ ((S.historyDensity 𝔇 β x n hn).term i).integrand
        ((S.historyBlockEquiv 𝔇 β x hn i h).symm V)) =ᵐ[haarField G _] g ∧ ContinuousAt g 1 := by
  obtain ⟨g, -, hae, hc⟩ := (DensityTerm.hasContinuousRepresentativeOn_iff _
    (Label.Z_eq_empty_of_eq_top h) ⟨S.historyForm 𝔇 β x n hn i⟩ _).1
      (S.hasContinuousRepresentativeOn_term_historyDensity 𝔇 β x hR hop hx hreg htest hn hnum i h)
  exact ⟨g, hae, hc 1 (S.one_mem_topReach 𝔇 β x hn)⟩

end ParameterConstants.TubeSetting

end WilsonLoop

end CoreLean
