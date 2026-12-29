module

public import CoreLean.WilsonLoop.Core.BlockMeanTransports
public import CoreLean.WilsonLoop.Core.PairMeanTransports
public import CoreLean.WilsonLoop.Core.StepCoordinateSetting

/-!
# The transports read by the form of a step are means: `lem:group-mean` at the background

In the setting of a step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:step-setting`), the form of the unit lattice `Δ^{(n)}` (`def:unit-form`) is read at the
background pair `(U_{n+1}, J(U_{n+1}))`, "a pair at which the operators exist and the transports
`V^{(n)}(y, x)`, `y ∈ Γ_{n+1}`, are defined".  This file proves that condition: the transports of
the averages `M^j(U_{n+1})` read by the operators of the old sequence are the means of
`lem:group-mean` (`PairConcrete.Data.HasMeanTransports`), and so are the transports of the blocks
of the sites of `Γ_{n+1}` of the average `V^{(n)} = M^n(U_{n+1})`
(`Config.HasBlockMeanTransports`); together, `UnitFormData.HasMeanTransports`.  The argument
reads the background through its plaquettes only, so it is stated first at every gauge field with
small plaquettes; this is how it applies to the steps `j ≤ n` at the background of the step `n`
(`eventually_hasMeanTransports_levelUnitData_levelMinimiser_of_le`, `Core/ZeroCouplingCovariance`).

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.stepData_hasMeanTransports_of_hasSmallPlaquettes`, with its halves
  `stepData_pair_hasMeanTransports_of_hasSmallPlaquettes` and
  `stepData_hasBlockMeanTransports_of_hasSmallPlaquettes`: at a gauge field `U` whose plaquettes in
  `Ω_i` are at most `a (a₀/a_i)²`, `i ≤ n`, `2a ≤ α`, the transports read by the form of the step
  `n` at `(U, J)` are means.
* `CoreLean.WilsonLoop.DomainSeq.hasBlockMeanTransports_stepBackground_of_le`: the general form:
  under `0 ≤ B_3`, data regular with a constant `ε₁ ≤ a^v_1` and `2 B_3 ε₁ ≤ α`, the transports
  of `V^{(n)}` at the blocks of every set of sites which are first ends of bonds of `𝖼(𝒪)` are
  means.
* `CoreLean.WilsonLoop.DomainSeq.stepBackgroundData_hasBlockMeanTransports`: the Core's form,
  under `1 ≤ B_3` and `2 B_3 a^v_1 ≤ α`, at the blocks of `Γ_{n+1}`.
* `CoreLean.WilsonLoop.DomainSeq.stepBackgroundData_pair_hasMeanTransports_of_le`,
  `CoreLean.WilsonLoop.DomainSeq.stepBackgroundData_pair_hasMeanTransports`: the transports read
  by the operators of the old sequence at the background are means, in the general form and in
  the Core's.
* `CoreLean.WilsonLoop.DomainSeq.stepBackgroundData_hasMeanTransports`: `lem:group-mean` at the
  background of a step, the condition `UnitFormData.HasMeanTransports` of `def:unit-form`.

## Implementation notes

* **The proof** is that of `lem:moved-transports`(iii) on the plaquettes of the Core's proof of
  `prop:unit-linearising`(iv): `U_{n+1} ∈ 𝔘(B_3 ε₁)` (`thm:minimiser`(i),
  `axialMinimiser_mem_regularFields`), the plaquettes of `V^{(n)}` with corners in the two blocks
  of a bond `c ∈ 𝖼(𝒪)` are at most `2 B_3 ε₁` (`prop:regular-averages`(ii),
  `DomainSeq.plaqBoundHS_fieldAverage_blockPair`), and the transports of a gauge field with small
  plaquettes on a block are means (`Config.hasBlockMeanTransports_of_plaqBoundHS`).  A site
  `y ∈ Γ_{n+1}` lies in `𝒪 = Ω_{n+1}`, so that every bond from `y` lies in `𝖼(𝒪)`.  For the
  operators of the old sequence the same argument runs on the cones below the layers of
  `D.truncate n` (`DomainSeq.hasMeanTransports_pairData`, `Core/PairMeanTransports.lean`).
* **The hypotheses** are those of `DomainSeq.exists_isNearTrivialWith_stepBackground_of_le` and
  `DomainSeq.exists_isNearTrivialWith_stepBackground` (`Core/StepCoordinateSetting.lean`), for the
  same reasons: `L ≤ M_c` and `B_3 ≥ 1` are facts of the Core's setting which `IsStepSetting` does
  not record, and the statements hold for every transport rule.  They are bundled in the filters
  `StepPoint.smallRegularSteps` (the general forms) and `StepPoint.smallSteps` (the Core's forms,
  by `StepPoint.smallSteps_le_smallRegularSteps`).  The number `α` depends on `L`, `G` and `r`
  only: it is `meanTransportConst G r L` (`Core/PairMeanTransports.lean`).
* **The group.**  The statements do not assume the group connected; the Core's group is compact and
  connected (`sec:group`).  Where `thm:minimiser` enters, it is the hypothesis `MinimalOrbit`,
  directly or through the setting of a step (`IsStepSetting`), which `exists_isMinimalOrbit`
  provides for a connected group.

## References

* Core, `def:unit-form`, `def:group-mean`, `lem:group-mean`, `lem:moved-transports`(iii),
  `lem:block-holonomies`, `lem:layer-bonds`, `prop:unit-linearising`(iv) (proof),
  `thm:minimiser`(i), `prop:regular-averages`(ii), `def:step-setting`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

namespace DomainSeq

open BlockHolonomies

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-! ### The transports read by the form at a field with small plaquettes -/

section SmallPlaquettes

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) [NeZero R]
  (hr : G.IsLogRadius r) (hRM : 2 * S.L ≤ R * S.L ^ e) {n : ℕ} (hn : n + 1 ≤ S.k)
  {U : GField G S.size} {a : ℝ} (ha : 0 ≤ a) (hα : 2 * a ≤ meanTransportConst G r S.L)
include hr hRM ha hα

/-- **The transports of the blocks of `V^{(n)}` at the bonds of `𝖼(𝒪)` are means at a field with
small plaquettes** (Core, `lem:moved-transports`(iii) and `lem:group-mean`, with the bound on the
plaquettes of the proof of `prop:unit-linearising`(iv), at a gauge field `U` in the place of the
background): for a sequence with `2L ≤ RM` and a gauge field `U` whose plaquettes with corners in
`Ω_n` are at most `a (a₀/a_n)²`, `0 ≤ a`, `2a ≤ meanTransportConst G r L`, for every current `J`
and every set `ys` of sites of `T^{(n+1)}` each of which is the first end of a bond of `𝖼(𝒪)`, the
transports of the average `V^{(n)} = M^n(U)` of the data of the step at `(U, J)` at the blocks of
`ys` are the means of `lem:group-mean`.  The plaquettes of `M^n(U)` in the two blocks of a bond of
`𝖼(𝒪)` are at most `2a` (`plaqBoundHS_fieldAverage_blockPair`), and the transports of a gauge
field with small plaquettes on a block are means
(`Config.hasBlockMeanTransports_of_plaqBoundHS`). -/
theorem stepData_hasBlockMeanTransports_of_hasSmallPlaquettes (hU : D.HasSmallPlaquettes n U a)
    (J : Form1 N S.size) {ys : Finset (Site (S.cellNum (n + 1)))}
    (hys : ∀ y ∈ ys, ∃ μ, (μ, y) ∈ (D.stepCoordinateSets n hn).coarse) :
    (D.stepData r n hn U.toConfig J).config.HasBlockMeanTransports S.L ys := by
  rw [D.config_stepData_toConfig hr n hn U J]
  refine Config.hasBlockMeanTransports_of_plaqBoundHS (GField.isGField_toConfig _).gauge S.odd_L
    (fun y hy ↦ ?_) (mul_le_one_of_le_meanTransportConst S.L_pos hα)
  obtain ⟨μ, hc⟩ := hys y hy
  exact (D.plaqBoundHS_fieldAverage_blockPair hr hRM hn ha (le_regAvgSmallConst_of_two_mul_le hα)
    hU hc).mono
    (fun z hz ↦ blockPair_of_mem_regB S.odd_L (S.two_mul_L_add_two_le hn) (Or.inl hz)) le_rfl

/-- **The transports read by the operators of the old sequence are means at a field with small
plaquettes** (Core, `def:unit-form`: "a pair at which the operators `G_1` and `H_1` [...] of the
old sequence exist"; `lem:moved-transports`(iii), `lem:group-mean`, with
`prop:regular-averages`(ii) at every scale `j ≤ n`, at a gauge field `U` in the place of the
background): for a sequence with `2L ≤ RM` and a gauge field `U` whose plaquettes with corners in
`Ω_i` are at most `a (a₀/a_i)²` for every `i ≤ n`, `0 ≤ a`, `2a ≤ meanTransportConst G r L`, for
every current `J` the transports of the averages `M^j(U)` which the operators of the pair of the
data of the step at `(U, J)` read are means (`PairConcrete.Data.HasMeanTransports`).  The old
sequence is that of `D.truncate n` (`stepData_pair_of_truncate`), whose domains lie in those of
`D` up to the order `n` and are empty above it (`DomainSeq.hasMeanTransports_pairData`). -/
theorem stepData_pair_hasMeanTransports_of_hasSmallPlaquettes
    (hU : ∀ i ≤ n, D.HasSmallPlaquettes i U a) (J : Form1 N S.size) :
    (D.stepData r n hn U.toConfig J).pair.HasMeanTransports :=
  D.stepData_pair_of_truncate r n hn (fun _ d ↦ d.HasMeanTransports) fun J' ↦
    (D.truncate n).hasMeanTransports_pairData hr hRM ha hα (fun i _ ↦ by
      rcases le_or_gt i n with hi | hi
      · exact (hU i hi).of_Ω_subset (truncate_Ω_subset n i)
      · exact hasSmallPlaquettes_of_Ω_eq_empty (truncate_Ω_of_lt hi)) J' 1

/-- **`lem:group-mean` at a field with small plaquettes** (Core, `def:unit-form`,
`lem:moved-transports`(iii), `lem:group-mean`): for a sequence with `2L ≤ RM` and a gauge field `U`
whose plaquettes with corners in `Ω_i` are at most `a (a₀/a_i)²` for every `i ≤ n`, `0 ≤ a`,
`2a ≤ meanTransportConst G r L`, all the transports which the form of the unit lattice of the step
reads at `(U, J)` are means (`UnitFormData.HasMeanTransports`), for every current `J`: those read
by the operators of the old sequence
(`stepData_pair_hasMeanTransports_of_hasSmallPlaquettes`) and those of `V^{(n)}` at the blocks of
`Γ_{n+1}` (`stepData_hasBlockMeanTransports_of_hasSmallPlaquettes`; a site of `Γ_{n+1}` lies in
`Ω_{n+1}`, so that its bonds lie in `𝖼(𝒪)`).  The case of the background of a step is
`stepBackgroundData_hasMeanTransports`. -/
theorem stepData_hasMeanTransports_of_hasSmallPlaquettes
    (hU : ∀ i ≤ n, D.HasSmallPlaquettes i U a) (J : Form1 N S.size) :
    (D.stepData r n hn U.toConfig J).HasMeanTransports :=
  ⟨D.stepData_pair_hasMeanTransports_of_hasSmallPlaquettes hr hRM hn ha hα hU J,
    D.stepData_hasBlockMeanTransports_of_hasSmallPlaquettes hr hRM hn ha hα (hU n le_rfl) J
      fun _ hy ↦ ⟨0, by
        rw [coarse_stepCoordinateSets, Scales.mem_bondsMeeting]
        exact Or.inl (Finset.mem_sdiff.1 (D.mem_layer.1 hy)).1⟩⟩

end SmallPlaquettes

/-! ### The transports read by the form at the background -/

/-- **The transports of the blocks of `V^{(n)}` at the bonds of `𝖼(𝒪)` are means, the general
form** (Core, `lem:moved-transports`(iii) and `lem:group-mean` in the setting of a step, with the
bound on the plaquettes of the proof of `prop:unit-linearising`(iv)): there is
a number `α > 0`, depending on `L`, `G` and `r` only, such that in the setting of a step with
`L ≤ M_c`, `0 ≤ B_3`, data regular with a constant `ε₁ ≤ a^v_1` and `2 B_3 ε₁ ≤ α`, for every
transport rule and every set `ys` of sites of `T^{(n+1)}` each of which is the first end of a bond
of `𝖼(𝒪)`, the transports of the average `V^{(n)}` of the background at the blocks of `ys` are
the means of `lem:group-mean`. -/
theorem hasBlockMeanTransports_stepBackground_of_le
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∀ᶠ p : StepPoint G in StepPoint.smallRegularSteps hr hG L,
      ∀ ys : Finset (Site (p.S.cellNum (p.n + 1))),
        (∀ y ∈ ys, ∃ μ, (μ, y) ∈ (p.D.stepCoordinateSets p.n p.succ_le_k).coarse) →
        (p.backgroundData hr hG).config.HasBlockMeanTransports p.S.L ys := by
  rw [StepPoint.eventually_smallRegularSteps_iff]
  by_cases hL : 0 < L
  swap
  · exact ⟨1, one_pos, fun p hS ↦ absurd (hS ▸ p.S.L_pos) hL⟩
  refine ⟨meanTransportConst G r L, meanTransportConst_pos G hr.pos hL,
    fun p hS Mc hset hLMc hB₃ hε₁ hα ys hys ↦ ?_⟩
  subst hS
  exact p.D.stepData_hasBlockMeanTransports_of_hasSmallPlaquettes hr (hset.two_mul_L_le hLMc)
    p.succ_le_k (mul_nonneg hB₃ hset.nonneg) (by linarith)
    (hset.hasSmallPlaquettes_stepBackgroundField hLMc hB₃ hε₁ p.𝔱 p.n_le_k) _ hys

/-- **The transports of the blocks of `Γ_{n+1}` at the background of a step are means** (Core,
`def:unit-form`: "the transports `V^{(n)}(y, x)`, `y ∈ Γ_{n+1}`, [...] are defined";
`lem:moved-transports`(iii), `lem:group-mean`): there is a number `α > 0`,
depending on `L`, `G` and `r` only, such that in the setting of a step with `L ≤ M_c`, `1 ≤ B_3`
and `2 B_3 a^v_1 ≤ α`, for every transport rule, the transports of the average `V^{(n)}` of the
background at the blocks of the sites of `𝐆^{(2)}`, the layer `Γ_{n+1}`, are the means of
`lem:group-mean`: the second half of `UnitFormData.HasMeanTransports`.

This is the case `ε₁ ≤ a^v_1` (`IsStepSetting.le_a₁v_of_one_le`) of
`hasBlockMeanTransports_stepBackground_of_le`, for `ys = Γ_{n+1}`: a site of `Γ_{n+1}` lies in
`𝒪 = Ω_{n+1}`, so that its bonds lie in `𝖼(𝒪)`. -/
theorem stepBackgroundData_hasBlockMeanTransports
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∀ᶠ p : StepPoint G in StepPoint.smallSteps hr hG L,
      (p.backgroundData hr hG).config.HasBlockMeanTransports p.S.L
        (p.backgroundData hr hG).gaugeSites :=
  ((hasBlockMeanTransports_stepBackground_of_le hr hG L).filter_mono
    StepPoint.smallSteps_le_smallRegularSteps).mono fun p h ↦ h _ fun _ hy ↦ ⟨0, by
      rw [coarse_stepCoordinateSets, Scales.mem_bondsMeeting]
      exact Or.inl (Finset.mem_sdiff.1 (p.D.mem_layer.1 hy)).1⟩

/-- **The transports read by the operators of the old sequence at the background of a step are
means, the general form** (Core, `def:unit-form`: "a pair at which the operators `G_1` and `H_1`
[...] of the old sequence exist"; `lem:moved-transports`(iii), `lem:group-mean`, with
`prop:regular-averages`(ii) at every scale `j ≤ n`): there is a number
`α > 0`, depending on `L`, `G` and `r` only, such that in the setting of a step with `L ≤ M_c`,
`0 ≤ B_3`, data regular with a constant `ε₁ ≤ a^v_1` and `2 B_3 ε₁ ≤ α`, for every transport rule,
the transports of the averages `M^j(U_{n+1})` which the operators `Q`, `Q^*`, `𝖢^{(2)}`, `Q'`,
`Q'^*` of the pair read are the means of `lem:group-mean`, and the loops of the averages read by
`Q` lie in the ball of radius `r` (`𝒪_c`, `lem:average-domain`(i))
(`PairConcrete.Data.HasMeanTransports`).

The old sequence is the sequence of `D.truncate n` (`stepData_pair_of_truncate`), whose
domains lie in those of `D`; the background has the plaquettes of `𝔘(B_3 ε₁)`
(`IsStepSetting.hasSmallPlaquettes_stepBackgroundField`), and the transports read by the
operators of a pair of such a field are means (`DomainSeq.hasMeanTransports_pairData`).  The
number is `α = meanTransportConst G r L`. -/
theorem stepBackgroundData_pair_hasMeanTransports_of_le
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∀ᶠ p : StepPoint G in StepPoint.smallRegularSteps hr hG L,
      (p.backgroundData hr hG).pair.HasMeanTransports := by
  rw [StepPoint.eventually_smallRegularSteps_iff]
  by_cases hL : 0 < L
  swap
  · exact ⟨1, one_pos, fun p hS ↦ absurd (hS ▸ p.S.L_pos) hL⟩
  refine ⟨meanTransportConst G r L, meanTransportConst_pos G hr.pos hL,
    fun p hS Mc hset hLMc hB₃ hε₁ hα ↦ ?_⟩
  subst hS
  exact p.D.stepData_pair_hasMeanTransports_of_hasSmallPlaquettes hr (hset.two_mul_L_le hLMc)
    p.succ_le_k (mul_nonneg hB₃ hset.nonneg) (by linarith)
    (fun _ hi ↦ hset.hasSmallPlaquettes_stepBackgroundField hLMc hB₃ hε₁ p.𝔱 (hi.trans p.n_le_k)) _

/-- **The transports read by the operators of the old sequence at the background of a step are
means** (Core, `def:unit-form`: "a pair at which the operators `G_1` and `H_1` [...] of the old
sequence exist"; `lem:moved-transports`(iii), `lem:group-mean`, with `prop:regular-averages`(ii)
at every scale `j ≤ n`): there is a number `α > 0`, depending on `L`, `G` and
`r` only, such that in the setting of a step with `L ≤ M_c`, `1 ≤ B_3` and `2 B_3 a^v_1 ≤ α`, for
every transport rule, the transports of the averages `M^j(U_{n+1})` which the operators `Q`, `Q^*`,
`𝖢^{(2)}`, `Q'`, `Q'^*` of the pair read are the means of `lem:group-mean`, and the loops of the
averages read by `Q` lie in the ball of radius `r` (`𝒪_c`, `lem:average-domain`(i))
(`PairConcrete.Data.HasMeanTransports`): the first half of `UnitFormData.HasMeanTransports`.

This is the case `ε₁ ≤ a^v_1` (`IsStepSetting.le_a₁v_of_one_le`) of
`stepBackgroundData_pair_hasMeanTransports_of_le`. -/
theorem stepBackgroundData_pair_hasMeanTransports
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∀ᶠ p : StepPoint G in StepPoint.smallSteps hr hG L,
      (p.backgroundData hr hG).pair.HasMeanTransports :=
  (stepBackgroundData_pair_hasMeanTransports_of_le hr hG L).filter_mono
    StepPoint.smallSteps_le_smallRegularSteps

/-- **`lem:group-mean` at the background of a step** (Core, `def:unit-form`: the background
`(U_{n+1}, J(U_{n+1}))` is "a pair at which the operators exist and the transports are defined";
`lem:moved-transports`(iii), `lem:group-mean`): there is a number `α > 0`,
depending on `L`, `G` and `r` only, such that in the setting of a step with `L ≤ M_c`, `1 ≤ B_3`
and `2 B_3 a^v_1 ≤ α`, for every transport rule, all the transports which the form of the unit
lattice reads at the background are the means of `lem:group-mean`
(`UnitFormData.HasMeanTransports`): those read by the operators of the old sequence
(`stepBackgroundData_pair_hasMeanTransports`), where moreover the loops of the averages read by
`Q` lie in the ball of radius `r` (`𝒪_c`, `lem:average-domain`(i)), and those of `V^{(n)}` at the
blocks of `Γ_{n+1}` (`stepBackgroundData_hasBlockMeanTransports`). -/
theorem stepBackgroundData_hasMeanTransports
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∀ᶠ p : StepPoint G in StepPoint.smallSteps hr hG L,
      (p.backgroundData hr hG).HasMeanTransports :=
  ((stepBackgroundData_pair_hasMeanTransports hr hG L).and
    (stepBackgroundData_hasBlockMeanTransports hr hG L)).mono fun _ h ↦ ⟨h.1, h.2⟩

end DomainSeq

end WilsonLoop

end CoreLean
