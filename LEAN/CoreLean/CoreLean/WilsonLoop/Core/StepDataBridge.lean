module

public import CoreLean.RetainedUnitLinearisingStep
public import CoreLean.WilsonLoop.Core.MeanChainsRegular
public import CoreLean.WilsonLoop.Core.TorusProblemBridge
public import CoreLean.WilsonLoop.Core.StepUnitFormSetting

@[expose] public section

/-!
# Our setting of a step as upstream's step — upstream's data of a step, the coordinate setting

Upstream formalises the setting of a step of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:step-setting`) as `RetainedUnit.IsStepSequence`
and `RetainedUnit.StepData` (`RetainedStepSetting.lean`), on the sequence `S : SeqDom` of domains
of the torus, and proves `prop:unit-linearising`(iv), the step, in those terms
(`RetainedUnit.retained_unit_linearising_step`): the sets `𝖻(𝒪)`, `𝖼(𝒪)`, the data on the layer
`Γ_n` and `V^{(n)} = M^n(U_{n+1})` form a setting of the coordinates.  Ours is
`DomainSeq.IsStepSetting` (`Core/StepPoint.lean`) with the background `U_{n+1}`
(`DomainSeq.stepBackground`, the minimiser of the torus in the axial gauge of a transport rule).

This file reads our setting of a step in upstream's terms: the sequence `D.toSeqDom` is a step
(`IsStepSetting.isStepSequence`), the background is upstream's regular field with the constant
`B₃ ε₁` and has the data `V` on the layers (`IsStepSetting.regularField_stepBackground`,
`IsStepSetting.layerData_stepBackground`), and it is upstream's minimal and critical field.  For
the mean rule `TransportRule.mean S hr hG` of the step, the background is in upstream's axial
gauge of the mean transports (`IsStepSetting.axialOnBlock_stepBackground`), so that our setting
of a step is upstream's data of a step (`IsStepSetting.toStepData`).  Upstream's step
(`RetainedUnit.retained_unit_linearising_step_of_regularField`) gives a setting of the coordinates
at every field of `𝔘(α)` (`exists_coordSetting_of_mem_regularFields`, the setting of the step at
the field, `CoordSetting.IsStepAt`), in particular at the background
(`exists_coordSetting_stepBackground`), for every transport rule.  With
`Core/StepUnitFormSetting.lean` our form of the unit lattice of the step and our `Q̃` are upstream's
at that setting (`CoordSetting.IsStepAt.unitForm_stepData_eq_unitForm`,
`IsStepAt.unitQ_stepData_eq_Qt`).

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.isStepSequence_toSeqDom`,
  `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.isStepSequence`: a sequence of domains of a step,
  and our setting of a step of the order `n`, make `D.toSeqDom` upstream's step of the order `n`.
* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.regularField_stepBackground`: the background is
  upstream's regular field with the constant `B₃ ε₁` (`thm:minimiser`(i)).
* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.layerData_stepBackground`: upstream's data of the
  background on the bonds of the layers are `V`.
* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.criticalField_stepBackground`,
  `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.minimalField_stepBackground`: the background is
  upstream's critical field, and upstream's minimal field for `0 ≤ a^v_0 ≤ c₂`.
* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.meanChains_stepBackgroundField`: along the chains
  of the background the averages and the mean transports are defined (`def:axial-gauge`).
* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.axialOnBlock_stepBackground`: the background of
  the mean rule is in upstream's axial gauge `AxialOnBlock` of the mean transports;
  `CoreLean.WilsonLoop.DomainSeq.eventually_meanChains_stepBackground`,
  `CoreLean.WilsonLoop.DomainSeq.eventually_axialOnBlock_stepBackground`: the two statements at
  the steps with small regular data.
* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.toStepData`: our setting of a step, with the mean
  rule, as upstream's `RetainedUnit.StepData` (`def:step-setting`(iii));
  `CoreLean.WilsonLoop.DomainSeq.eventually_exists_stepData_stepBackground`: the same at the
  steps with small data.
* `CoreLean.WilsonLoop.DomainSeq.exists_coordSetting_of_mem_regularFields`:
  `prop:unit-linearising`(iv) at every field `U` of `𝔘(α)`, `α` small: a setting of the
  coordinates of radius `r₀(r_G/(16L))` which is the setting of the step at `U`
  (`RetainedUnit.CoordSetting.IsStepAt`: the sets `𝖼(𝒪)`, `𝖻(𝒪)`, the data of `U` on `Γ_n`,
  `σ.Vref = M^n(U)` and `u_c(z_c) = V^{(n)}(γ_c)`).
* `CoreLean.WilsonLoop.DomainSeq.exists_coordSetting_of_mem_regularFields_of_mul_le`: the same
  at `U ∈ 𝔘(α)` with `M α` small, with `α ≤ c₂` and the small plaquettes of `U`: the set-up of
  the proofs of `thm:unit-lattice`(i), (ii).
* `CoreLean.WilsonLoop.DomainSeq.cast_current_spacing_zero`: the current of the pair of a step is
  upstream's current.
* `CoreLean.WilsonLoop.DomainSeq.exists_coordSetting_stepBackground_of_le`,
  `CoreLean.WilsonLoop.DomainSeq.exists_coordSetting_stepBackground`: `prop:unit-linearising`(iv)
  at the background of our step, for every transport rule: a setting of the coordinates of radius
  `r₀(r_G/(16L))` which is the setting of the step at the background, with the fixed field `V`
  on `Γ_n`.

## Implementation notes

* **Upstream's `StepData`.**  Upstream states `prop:unit-linearising`(iv) for
  `RetainedUnit.StepData`, whose fields are the data `V` and their regularity, the bound
  `ε₁ ≤ ε_BF` of `thm:background-field`, the regularity of `U_{n+1}`, its data, minimality and
  criticality, and its axial gauge for the *mean* transports (`RetainedGaugedBound.AxialOnBlock`,
  upstream's `.mean`, read with upstream's holomorphic averages).  At our background the fields
  of the data and of the regularity, the data, the minimality and the criticality of `U_{n+1}`
  follow from `IsStepSetting`, for every transport rule, under `1 ≤ B₃`, `B₃ ε₁ ≤ c₂` (the
  regularity of the data with upstream's averages, and the data of `U_{n+1}`), `0 ≤ a^v_0 ≤ c₂`
  (the minimality, a bound which the numbers of `thm:minimiser` satisfy) and `ε₁ ≤ ε_BF`, a
  parameter of upstream's structure which `IsStepSetting` does not record.  The axial gauge
  holds for the Core's rule of the step, the mean rule `TransportRule.mean S hr hG`
  (`Core/MeanTransport.lean`): the background is in our axial gauge of its rule
  (`IsStepSetting.isAxialGauge_stepBackgroundField`), and its plaquettes are small, so that along
  its chains the averages and the mean transports are defined
  (`IsStepSetting.meanChains_stepBackgroundField`, `Core/MeanChainsRegular.lean`) and
  `Core/MeanTransportBridge.lean` turns our axial gauge into upstream's.  This needs
  `B₃ ε₁ ≤ c₂`, the Core's smallness of the regular fields (the rule and the averages read the
  same `r`).  So `IsStepSetting.toStepData` takes no hypothesis on the axial gauge.  Upstream's
  own route, `RetainedUnit.exists_stepData` (`RetainedStepFamily.lean`), builds a `StepData` for
  given regular data with upstream's minimiser; ours is our background.
* **No `StepData` is needed for the setting of the coordinates.**  Upstream's proof of
  `prop:unit-linearising`(iv) reads only the regularity of `U_{n+1}` and its data, and is stated
  for those (`RetainedUnit.retained_unit_linearising_step_of_regularField`); the setting of the
  coordinates of this file is obtained from that form, for every transport rule.
* **The number.**  The number `a` of `exists_coordSetting_of_mem_regularFields` is
  `min(α_ul/2, c₂)`, upstream's `α_ul` at `h = (L - 1)/2` and `r_M = r_G/(16L)` (`avgHoloRadius`);
  the statement records `a ≤ c₂`, which gives `B₃ ε₁ ≤ c₂` for the data of the background at the
  same number in `exists_coordSetting_stepBackground_of_le`, and `α ≤ c₂` for the operators of
  the pair in the identifications of the forms
  (`CoordSetting.IsStepAt.unitForm_stepData_eq_unitForm`); the proof of
  `eventually_exists_stepData_stepBackground` takes `2 c₂`.  The statements hold eventually for
  the filters `StepPoint.smallSteps` and `StepPoint.smallRegularSteps` (`Core/StepPoint.lean`).
* **The group.**  The statements do not assume the group connected; the Core's group is compact and
  connected (`sec:group`).  Where `thm:minimiser` enters, it is the hypothesis `MinimalOrbit`,
  directly or through the setting of a step (`IsStepSetting`), which `exists_isMinimalOrbit`
  provides for a connected group.

## References

* Core, `def:step-setting`, `def:axial-gauge`, `def:transports`, `def:coordinate-setting`,
  `prop:unit-linearising`(iv), `thm:minimiser`(i), `def:regular-fields`, `def:minimal`,
  `lem:average-domain`(i), `prop:regular-averages`(ii), `def:unit-form`, `eq:unit-form`.
-/

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open MultiscaleAverages Lattices SequenceIndex SequenceAverages RetainedGauge RetainedGaugedBound
  RetainedUnit RetainedVariational

/-! ### The setting of a step in upstream's terms -/

namespace DomainSeq

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} [NeZero R]
  {hG : G.LieInput} {a₀v a₁v B₃ ε₁ : ℝ} {Mc n : ℕ} {V : Data G S}

variable (D) in
/-- **A sequence of domains of a step is upstream's step** (Core, `def:step-setting`): a sequence
of domains with `n < k`, `Ω_{n+2} = ∅` (so `Ω_j = ∅` for `j > n + 1`), the block size
`M = L^e ≥ M_c` and the separation `R ≥ 27` makes `D.toSeqDom` upstream's step of the order `n`
(`RetainedUnit.IsStepSequence`). -/
theorem isStepSequence_toSeqDom (hn : n + 1 ≤ S.k) (hΩ : D.Ω (n + 2) = ∅) (hMc : Mc ≤ S.L ^ e)
    (hR : 27 ≤ R) : IsStepSequence D.toSeqDom n Mc where
  lt_k := hn
  empty _ hj :=
    (congrArg S.toTorus (Finset.subset_empty.1 (hΩ ▸ D.Ω_anti hj))).trans S.toTorus_empty
  block := hMc
  sep := hR

omit [NeZero N] in
/-- **Our setting of a step is upstream's step** (Core, `def:step-setting`): in the setting of a
step of the order `n < k`, the sequence `D.toSeqDom` has `n < k`, `Ω_j = ∅` for `j > n + 1`, the
block size `M = L^e ≥ M_c` and the separation `R ≥ 27` (`RetainedUnit.IsStepSequence`;
`isStepSequence_toSeqDom`). -/
theorem IsStepSetting.isStepSequence (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁)
    (hn : n + 1 ≤ S.k) : IsStepSequence D.toSeqDom n Mc :=
  D.isStepSequence_toSeqDom hn hset.Ω_eq_empty hset.blockSize_le hset.twentySeven_le_R

omit [NeZero N] in
/-- **The background of a step is upstream's regular field with the constant `B₃ ε₁`** (Core,
`thm:minimiser`(i): `U_{n+1} ∈ 𝔘(B₃ ε₁)`): in the setting of a step with
`L ≤ M_c`, `0 ≤ B₃` and `ε₁ ≤ a^v_1`, for every transport rule
(`IsStepSetting.mem_regularFields_stepBackgroundField`, `restrict_univ_mem_regularFields_iff`). -/
theorem IsStepSetting.regularField_stepBackground
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hB₃ : 0 ≤ B₃)
    (hε₁ : ε₁ ≤ a₁v) (𝔱 : TransportRule G S) :
    RegularField D.toSeqDom hG ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast D.size_eq_N0)
      (B₃ * ε₁) :=
  (restrict_univ_mem_regularFields_iff hG (mul_nonneg hB₃ hset.nonneg) _).1
    (hset.mem_regularFields_stepBackgroundField hLMc hε₁ 𝔱)

/-- **The background of a step has the data `V`** (Core, `def:step-setting`(iii), `def:minimal`:
`U_{n+1} ∈ 𝔙(V)`): in the setting of a step with `L ≤ M_c`, `0 ≤ B₃`,
`ε₁ ≤ a^v_1` and `B₃ ε₁ ≤ c₂`, for every transport rule, upstream's data `layerData` of the
background on the bonds of the layers of `D.toSeqDom` are `V`.  The constraints of `𝔙(V)` are
read with the Core's averages; on `𝔘(B₃ ε₁)` they are upstream's (`layerData_eq_toLayer_iff`). -/
theorem IsStepSetting.layerData_stepBackground
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hB₃ : 0 ≤ B₃)
    (hε₁ : ε₁ ≤ a₁v) (hc : B₃ * ε₁ ≤ regAvgSmallConst G r S.L) (𝔱 : TransportRule G S) :
    layerData D.toSeqDom ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast D.size_eq_N0) =
      V.toLayer D := by
  have hU := hset.mem_regularFields_stepBackgroundField hLMc hε₁ 𝔱
  have hmin := hset.isMinimal_stepBackgroundField hLMc hε₁ 𝔱
  rw [stepBackgroundField, SupportField.restrict_extend] at hU hmin
  rw [stepBackground, ← GField.toConfig_cast, stepBackgroundField, layerData_eq_toLayer_iff hr
    (D.containsLayerBlocks_univ.extend_mem_layerAvgDomain hr (hset.two_mul_L_le hLMc) hG
      (mul_nonneg hB₃ hset.nonneg) hc hU V.background)]
  exact fun j hj b hb ↦ hmin.1.2 j hj b hb (Finset.mem_univ _) (Finset.mem_univ _)

/-- **The background of a step is upstream's critical field** (Core, `def:minimal`(i),
`thm:minimiser`(ii)): in the setting of a step with `L ≤ M_c` and
`ε₁ ≤ a^v_1`, for every transport rule, the background is stationary against the real variations
in the kernel of upstream's average (`RetainedVariational.CriticalField`).  The minimal fields are
critical under the minimal orbit of `thm:minimiser` (`MinimalOrbit.isCritical_of_isMinimal`). -/
theorem IsStepSetting.criticalField_stepBackground
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hε₁ : ε₁ ≤ a₁v)
    (𝔱 : TransportRule G S) :
    CriticalField D.toSeqDom hG ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast D.size_eq_N0) :=
  (hset.minimalOrbit.isCritical_of_isMinimal hset.nonneg hε₁ hset.isRegularData
    (hset.isMinimal_stepBackgroundField hLMc hε₁ 𝔱)).criticalField_cast

/-- **The background of a step is upstream's minimal field** (Core, `def:minimal`(ii),
`def:step-setting`(iii)): in the setting of a step with `L ≤ M_c`,
`ε₁ ≤ a^v_1` and `0 ≤ a^v_0 ≤ c₂`, for every transport rule, the background is minimal in
upstream's `DataFibre ∩ RegularField a^v_0` with the data `V` (`RetainedVariational.MinimalField`).
The bound `a^v_0 ≤ c₂` (which the numbers of `thm:minimiser` satisfy,
`MinimiserConstants.Fits.a₀v_le_regAvgSmallConst`) makes the class `𝔘(a^v_0) ∩ 𝔙(V)` read with
the Core's averages upstream's, read with its holomorphic averages
(`isMinimal_restrict_univ_iff`). -/
theorem IsStepSetting.minimalField_stepBackground
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hε₁ : ε₁ ≤ a₁v)
    (ha₀ : 0 ≤ a₀v) (hc₀ : a₀v ≤ regAvgSmallConst G r S.L) (𝔱 : TransportRule G S) :
    MinimalField D.toSeqDom hG a₀v (V.toLayer D)
      ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast D.size_eq_N0) :=
  (isMinimal_restrict_univ_iff hr (hset.two_mul_L_le hLMc) hG ha₀ hc₀ _).1
    (hset.isMinimal_stepBackgroundField hLMc hε₁ 𝔱)

/-! ### The axial gauge of the mean rule and upstream's data of a step -/

/-- **The averages and the mean transports are defined along the chains at the background of a
step** (Core, `def:axial-gauge`: "gauge fields for which the averages and the transports below
are defined"; `thm:minimiser`(i), `prop:regular-averages`(ii), `lem:average-domain`(i),
`lem:block-holonomies`): in the setting of a step with `L ≤ M_c`, `0 ≤ B₃`,
`ε₁ ≤ a^v_1` and `B₃ ε₁ ≤ c₂` (`regAvgSmallConst`), for every transport rule, the background
`U_{n+1}` has `DomainSeq.MeanChains`: its plaquettes in `Ω_i` are at most `B₃ ε₁ (a₀/a_i)²`
(`IsStepSetting.hasSmallPlaquettes_stepBackgroundField`), and
`DomainSeq.meanChains_of_plaqDev_le`. -/
theorem IsStepSetting.meanChains_stepBackgroundField
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hB₃ : 0 ≤ B₃)
    (hε₁ : ε₁ ≤ a₁v) (hc : B₃ * ε₁ ≤ regAvgSmallConst G r S.L) (𝔱 : TransportRule G S) :
    D.MeanChains hr (stepBackgroundField hr D Finset.univ hG 𝔱 a₀v a₁v V) :=
  meanChains_of_plaqDev_le (mul_nonneg hB₃ hset.nonneg) hc fun _ _ ↦
    hset.hasSmallPlaquettes_stepBackgroundField hLMc hB₃ hε₁ 𝔱

/-- **The background of a step is in upstream's axial gauge of the mean transports** (Core,
`def:step-setting`(iii) with the mean transports, "Throughout this subsection the mean transports
are used, 𝔱 = m"; `def:axial-gauge`): in the setting of a step with
`L ≤ M_c`, `0 ≤ B₃`, `ε₁ ≤ a^v_1` and `B₃ ε₁ ≤ c₂`, the background `U_{n+1}` of the mean rule
`TransportRule.mean S hr hG` satisfies upstream's axial equations
`CoreLean.RetainedGaugedBound.AxialOnBlock` on every block of the determining set: it is in our
axial gauge of the mean rule (`IsStepSetting.isAxialGauge_stepBackgroundField`), the averages and
the mean transports are defined along its chains (`IsStepSetting.meanChains_stepBackgroundField`),
and `DomainSeq.axialOnBlock_of_isAxialGauge_mean_of_meanChains`. -/
theorem IsStepSetting.axialOnBlock_stepBackground
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hB₃ : 0 ≤ B₃)
    (hε₁ : ε₁ ≤ a₁v) (hc : B₃ * ε₁ ≤ regAvgSmallConst G r S.L) (p : BPt D.toSeqDom) :
    AxialOnBlock D.toSeqDom p
      ((D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V).cast D.size_eq_N0) :=
  axialOnBlock_of_isAxialGauge_mean_of_meanChains
    (hset.isAxialGauge_stepBackgroundField hLMc hε₁ _)
    (hset.meanChains_stepBackgroundField hLMc hB₃ hε₁ hc _) p

/-- **The mean chains at the steps with small regular data** (Core, `def:axial-gauge`,
`def:step-setting`): there is a number `α > 0`, depending on `L`, `G` and `r`
only, such that at every step with `L ≤ M_c`, `0 ≤ B₃`, `ε₁ ≤ a^v_1` and `2 B₃ ε₁ ≤ α`, for every
transport rule, the averages and the mean transports are defined along the chains of the
background (`IsStepSetting.meanChains_stepBackgroundField`; the proof takes
`α = 2 c₂`). -/
theorem eventually_meanChains_stepBackground
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∀ᶠ p : StepPoint G in StepPoint.smallRegularSteps hr hG L,
      p.D.MeanChains hr (stepBackgroundField hr p.D Finset.univ hG p.𝔱 p.a₀v p.a₁v p.V) := by
  rw [StepPoint.eventually_smallRegularSteps_iff]
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨1, one_pos, fun p hSL ↦ absurd hSL p.S.L_pos.ne'⟩
  refine ⟨2 * regAvgSmallConst G r L, two_mul_regAvgSmallConst_pos G hr.pos hL,
    fun p hSL Mc hset hLMc hB₃ hε₁ hα ↦ ?_⟩
  subst hSL
  exact hset.meanChains_stepBackgroundField hLMc hB₃ hε₁ (by linarith) p.𝔱

/-- **Upstream's axial gauge of the mean transports at the steps with small regular data** (Core,
`def:axial-gauge`, `def:step-setting`(iii) with the mean transports): there is
a number `α > 0`, depending on `L`, `G` and `r` only, such that at every step with `L ≤ M_c`,
`0 ≤ B₃`, `ε₁ ≤ a^v_1` and `2 B₃ ε₁ ≤ α` whose transport rule is the mean rule
`TransportRule.mean S hr hG`, the background is in upstream's axial gauge `AxialOnBlock` on every
block of the determining set (`IsStepSetting.axialOnBlock_stepBackground`; the proof takes
`α = 2 c₂`). -/
theorem eventually_axialOnBlock_stepBackground
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∀ᶠ p : StepPoint G in StepPoint.smallRegularSteps hr hG L,
      p.𝔱 = TransportRule.mean p.S hr hG →
        ∀ q : BPt p.seqDom, AxialOnBlock p.seqDom q ((p.background hr hG).cast p.D.size_eq_N0) := by
  rw [StepPoint.eventually_smallRegularSteps_iff]
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨1, one_pos, fun p hSL ↦ absurd hSL p.S.L_pos.ne'⟩
  refine ⟨2 * regAvgSmallConst G r L, two_mul_regAvgSmallConst_pos G hr.pos hL,
    fun p hSL Mc hset hLMc hB₃ hε₁ hα h𝔱 ↦ ?_⟩
  subst hSL
  rw [StepPoint.background, h𝔱]
  exact hset.axialOnBlock_stepBackground hLMc hB₃ hε₁ (by linarith)

/-- **Our setting of a step as upstream's data of a step** (Core, `def:step-setting`(iii), with
the mean transports of the step): in the setting of a step with `L ≤ M_c`, `1 ≤ B₃`,
`B₃ ε₁ ≤ c₂`, `0 ≤ a^v_0 ≤ c₂` and `ε₁ ≤ ε_BF`, upstream's
`RetainedUnit.StepData` with the data `V`, the constant `ε₁` and the minimal configuration
`U_{n+1}`, the background of the mean rule `TransportRule.mean S hr hG`.

The fields: the regularity of the data with upstream's averages
(`isRegularData_univ_iff_of_le_avgDomainConst`, from `ε₁ ≤ B₃ ε₁ ≤ c₂ ≤ α_M`),
`IsStepSetting.regularField_stepBackground`, `IsStepSetting.minimalField_stepBackground`,
`IsStepSetting.criticalField_stepBackground`, and the axial gauge of the mean transports
`IsStepSetting.axialOnBlock_stepBackground`.  The bound `B₃ ε₁ ≤ c₂` also puts the quotients of
the paths of the blocks of the averages in the domain of the mean rule; `ε_BF` is a parameter of
upstream's structure which `IsStepSetting` does not record. -/
@[simps -fullyApplied V ε₁ U]
def IsStepSetting.toStepData (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc)
    (hB₃ : 1 ≤ B₃) (hc : B₃ * ε₁ ≤ regAvgSmallConst G r S.L) (ha₀ : 0 ≤ a₀v)
    (hc₀ : a₀v ≤ regAvgSmallConst G r S.L) {εBF : ℝ} (hεBF : ε₁ ≤ εBF) :
    StepData hG D.toSeqDom a₀v a₁v B₃ εBF where
  V := V.toLayer D
  ε₁ := ε₁
  ε₁_nonneg := hset.nonneg
  ε₁_BF := hεBF
  ε₁_small := hset.four_mul_le
  V_G _ := (V _ _ _).2
  regular := (isRegularData_univ_iff_of_le_avgDomainConst hr (hset.two_mul_L_le hLMc)
      ((le_mul_of_one_le_left hset.nonneg hB₃).trans
        (hc.trans (regAvgSmallConst_le_avgDomainConst G)))).1 hset.isRegularData
  U := (D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V).cast D.size_eq_N0
  U_regular := hset.regularField_stepBackground hLMc (by linarith)
    (hset.le_a₁v_of_one_le hB₃) _
  minimal := hset.minimalField_stepBackground hLMc (hset.le_a₁v_of_one_le hB₃) ha₀ hc₀ _
  critical := hset.criticalField_stepBackground hLMc (hset.le_a₁v_of_one_le hB₃) _
  axial := hset.axialOnBlock_stepBackground hLMc (by linarith) (hset.le_a₁v_of_one_le hB₃)
    hc

/-- **Upstream's data of a step at the steps with small data** (Core, `def:step-setting`(iii),
with the mean transports): there is a number `α > 0`, depending on `L`, `G`
and `r` only, such that at every step with `L ≤ M_c`, `1 ≤ B₃` and `2 B₃ a^v_1 ≤ α` whose transport
rule is the mean rule `TransportRule.mean S hr hG`, with `0 ≤ a^v_0 ≤ c₂`, and for every
`ε_BF ≥ ε₁`, there is upstream's `RetainedUnit.StepData` with the data `V`, the constant `ε₁`
and the minimal configuration `U_{n+1}`, the background (`IsStepSetting.toStepData`) (the proof
takes `α = 2 c₂`). -/
theorem eventually_exists_stepData_stepBackground
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∀ᶠ p : StepPoint G in StepPoint.smallSteps hr hG L,
      p.𝔱 = TransportRule.mean p.S hr hG → 0 ≤ p.a₀v → p.a₀v ≤ regAvgSmallConst G r p.S.L →
        ∀ εBF : ℝ, p.ε₁ ≤ εBF → ∃ sd : StepData hG p.seqDom p.a₀v p.a₁v p.B₃ εBF,
          sd.V = p.V.toLayer p.D ∧ sd.ε₁ = p.ε₁ ∧
            sd.U = (p.background hr hG).cast p.D.size_eq_N0 := by
  rw [StepPoint.eventually_smallSteps_iff]
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨1, one_pos, fun p hSL ↦ absurd hSL p.S.L_pos.ne'⟩
  refine ⟨2 * regAvgSmallConst G r L, two_mul_regAvgSmallConst_pos G hr.pos hL,
    fun p hSL Mc hset hLMc hB₃ hα h𝔱 ha₀ hc₀ εBF hεBF ↦ ?_⟩
  subst hSL
  rw [StepPoint.background, h𝔱]
  have hε₁ := hset.le_a₁v_of_one_le hB₃
  have h2 : p.B₃ * p.ε₁ ≤ regAvgSmallConst G r p.S.L := by nlinarith [hset.nonneg]
  exact ⟨hset.toStepData hLMc hB₃ h2 ha₀ hc₀ hεBF, rfl, rfl, rfl⟩

omit [NeZero N] [CompactSpace G.carrier] in
variable (D) in
/-- **The current of the pair of a step is upstream's current** (Core, `def:step-setting`,
`def:unit-form`): the current `J(U)` at the spacing `a₀` of the fine lattice, transported to the
fine lattice of the old sequence of `D.toSeqDom`, is upstream's current `J(U)` at its spacing
`PairConcrete.aC`, at the transported field. -/
theorem cast_current_spacing_zero (hG : G.LieInput) (n : ℕ) (U : Config N S.size) :
    Form1.cast (D.size_eq_N0_oldSeq n) (current (S.spacing 0 : ℂ) hG U) =
      current (PairConcrete.aC D.toSeqDom) hG (U.cast D.size_eq_N0) := by
  rw [Form1.cast_current, PairConcrete.aC, D.a0_toSeqDom]
  rfl

/-! ### The setting of the coordinates at a field of `𝔘(α)` -/

/-- **`prop:unit-linearising`(iv) at the fields of `𝔘(α)`** (Core, `def:coordinate-setting`,
`def:step-setting`, `prop:unit-linearising`(iv) and its proof, the step, which reads of the
background only `U_{n+1} ∈ 𝔘(B₃ ε₁)` and its data): there is a number `a > 0`, depending on `L`,
`G` and `r` only, such that for every sequence of domains of a step (the scale factor `L`,
`R ≥ 27`, the block size `M = L^e ≥ L`, `Ω_{n+2} = ∅`, `n < k`) and every gauge field `U` of the
torus in `𝔘(α)`, `0 ≤ α ≤ a`, there is a setting `σ` of the coordinates of the order `n`
(upstream's `CoordSetting`) of radius `r₀(r_G/(16L))` which is the setting of the step at `U`
(`CoordSetting.IsStepAt`): its coarse and fine bonds are `𝖼(𝒪)` and `𝖻(𝒪)` of `D.toSeqDom`, its
fixed field is upstream's data `layerData` of `U` on the bonds of the layer `Γ_n`, its reference
configuration is `V^{(n)} = M^n(U)` (with upstream's holomorphic averages, `averaged`), and
`u_c(z_c) = V^{(n)}(γ_c)`.  At such a setting our form of the unit lattice and our `Q̃` are
upstream's (`IsStepAt.unitForm_stepData_eq_unitForm`, `IsStepAt.unitForm_stepData_eq_unitBil`,
`IsStepAt.unitQ_stepData_eq_Qt`, `Core/StepUnitFormSetting.lean`).

Upstream's `retained_unit_linearising_step_of_regularField` in the form
`RetainedUnit.exists_isStepAt_of_regularField`, at `U`, which is upstream's regular
field (`restrict_univ_mem_regularFields_iff`) and whose data take their values in `G`
(`DomainSeq.layerData_mem`, `𝔘(α)` lying in the domain of the averages of the constraints for
`α ≤ c₂`).  The number is `a = min(α_ul/2, c₂)`, `α_ul` upstream's number at `h = (L - 1)/2` and
`r_M = r_G/(16L)` (`avgHoloRadius`), and the statement records `a ≤ c₂` (for a scale factor
`L ≥ 3`, the only ones of a sequence of scales).  At the background of a step this is
`exists_coordSetting_stepBackground_of_le`. -/
theorem exists_coordSetting_of_mem_regularFields (hr : G.IsLogRadius r) (hG : G.LieInput)
    (L : ℕ) :
    ∃ a > (0 : ℝ), ∀ {S : Scales}, S.L = L → a ≤ regAvgSmallConst G r L ∧
      ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
      (D : DomainSeq S e he R) {n : ℕ}, n + 1 ≤ S.k → 27 ≤ R → S.L ≤ S.L ^ e →
      D.Ω (n + 2) = ∅ → ∀ {α : ℝ}, 0 ≤ α → α ≤ a → ∀ U : GField G S.size,
      SupportField.restrict Finset.univ U ∈ regularFields D Finset.univ hG α →
      ∃ σ : CoordSetting G (r0 (hS D.toSeqDom) (avgHoloRadius r D.toSeqDom.L))
          (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n,
        σ.IsStepAt D.toSeqDom (U.toConfig.cast D.size_eq_N0) := by
  by_cases hL : 3 ≤ L
  swap
  · exact ⟨1, one_pos, fun {S} hSL ↦ absurd (hSL ▸ S.three_le_L) hL⟩
  have hrM : 0 < avgHoloRadius r L := div_pos hr.pos (by positivity)
  obtain ⟨αul, hαul, -, hstep⟩ := exists_isStepAt_of_regularField G hG
    ((L - 1) / 2) (by omega) (avgHoloRadius r L) hrM
  refine ⟨min (αul / 2) (regAvgSmallConst G r L),
    lt_min (half_pos hαul) (regAvgSmallConst_pos G hr.pos (by omega)),
    fun {S} hSL ↦ ⟨min_le_right _ _, fun {e he R} _ D n hn hR hLe hΩ α hα hαa U hU ↦ ?_⟩⟩
  subst hSL
  have hc : α ≤ regAvgSmallConst G r S.L := hαa.trans (min_le_right _ _)
  have hRM := S.two_mul_L_le_mul_pow (R := R) (by omega) hLe
  have hUL : U ∈ layerAvgDomain hr D Finset.univ := by
    simpa only [SupportField.extend_restrict] using
      D.containsLayerBlocks_univ.extend_mem_layerAvgDomain hr hRM hG hα hc hU U
  have hV := D.layerData_mem hr hUL
  rw [GField.toConfig_cast] at hV
  exact hstep D.toSeqDom rfl (D.isStepSequence_toSeqDom hn hΩ le_rfl hR) hLe _
    ((restrict_univ_mem_regularFields_iff hG hα U).1 hU) hα
    (by linarith [hαa.trans (min_le_left _ _)]) hV

/-- **The setting of the step at a field of `𝔘(α)` with `M α` small** (Core, `def:step-setting`,
`prop:unit-linearising`(iv)): the form of `exists_coordSetting_of_mem_regularFields` in which the
statements of `thm:unit-lattice` take it.  There is a number `a > 0`, depending on `L`, `G` and
`r` only, such that for every sequence of domains of a step (the scale factor `L`, `R ≥ 27`,
`M = L^e ≥ L`, `Ω_{n+2} = ∅`, `n < k`) and every gauge field `U ∈ 𝔘(α)` of the torus with
`0 ≤ α` and `M α ≤ a`: `α ≤ c₂`, the plaquettes of `U` on every `Ω_i`, `i ≤ n`, are at most
`α (a₀/a_i)²` (`HasSmallPlaquettes`), and there is a setting `σ` of the coordinates of radius
`r₀(r_G/(16L))` which is the setting of the step at `U`. -/
theorem exists_coordSetting_of_mem_regularFields_of_mul_le (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ a > (0 : ℝ), ∀ {S : Scales}, S.L = L →
      ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
      (D : DomainSeq S e he R) {n : ℕ}, n + 1 ≤ S.k → 27 ≤ R → S.L ≤ S.L ^ e →
      D.Ω (n + 2) = ∅ → ∀ {α : ℝ}, 0 ≤ α → ((S.L ^ e : ℕ) : ℝ) * α ≤ a → ∀ U : GField G S.size,
      SupportField.restrict Finset.univ U ∈ regularFields D Finset.univ hG α →
      α ≤ regAvgSmallConst G r S.L ∧ (∀ i ≤ n, D.HasSmallPlaquettes i U α) ∧
      ∃ σ : CoordSetting G (r0 (hS D.toSeqDom) (avgHoloRadius r D.toSeqDom.L))
          (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n,
        σ.IsStepAt D.toSeqDom (U.toConfig.cast D.size_eq_N0) := by
  obtain ⟨a, ha, hset⟩ := exists_coordSetting_of_mem_regularFields hr hG L
  refine ⟨a, ha, fun {S} hSL e he R _ D n hn hR hLe hΩ α hα hMα U hU ↦ ?_⟩
  obtain ⟨hac, hset⟩ := hset hSL
  have hαa : α ≤ a := (le_mul_of_one_le_left hα
    (by exact_mod_cast Nat.one_le_pow _ _ S.L_pos)).trans hMα
  exact ⟨hαa.trans (hSL ▸ hac),
    fun _ hi ↦ .of_restrict_mem_regularFields_univ hG hα hU (by omega),
    hset D hn hR hLe hΩ hα hαa U hU⟩

/-! ### The setting of the coordinates at the background -/

/-- **`prop:unit-linearising`(iv) at the background of a step, the general form** (Core,
`def:coordinate-setting`, `def:step-setting`, `prop:unit-linearising`(iv) and its proof, the
step): there is a number `α > 0`, depending on `L`, `G` and `r` only, such
that in the setting of a step with `L ≤ M_c`, `0 ≤ B₃`, data regular with a constant
`ε₁ ≤ a^v_1` and `2 B₃ ε₁ ≤ α`, for every transport rule, there is a setting `σ` of the
coordinates of the order `n` (upstream's `CoordSetting`) of radius `r₀(r_G/(16L))` which is the
setting of the step at the background (`CoordSetting.IsStepAt`: the sets `𝖼(𝒪)` and `𝖻(𝒪)` of
`D.toSeqDom`, `σ.Vref = V^{(n)} = M^n(U_{n+1})` with upstream's holomorphic averages,
`u_c(z_c) = V^{(n)}(γ_c)`), and whose fixed field is the data `V` on the bonds of the layer `Γ_n`.

The case of the background of `exists_coordSetting_of_mem_regularFields`: the background lies in
`𝔘(B₃ ε₁)` (`IsStepSetting.mem_regularFields_stepBackgroundField`) and has the data `V`
(`IsStepSetting.layerData_stepBackground`).  The Core's form is
`exists_coordSetting_stepBackground`. -/
theorem exists_coordSetting_stepBackground_of_le
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∀ᶠ p : StepPoint G in StepPoint.smallRegularSteps hr hG L,
      ∃ σ : CoordSetting G (r0 (hS p.seqDom) (avgHoloRadius r p.seqDom.L))
          (hS p.seqDom) p.seqDom.mT p.seqDom.k p.n,
        σ.IsStepAt p.seqDom ((p.background hr hG).cast p.D.size_eq_N0) ∧
          σ.fixed = layerConfig p.seqDom (p.V.toLayer p.D) p.n := by
  rw [StepPoint.eventually_smallRegularSteps_iff]
  obtain ⟨a, ha, h⟩ := exists_coordSetting_of_mem_regularFields hr hG L
  refine ⟨a, ha, fun p hSL Mc hset hLMc hB₃ hε₁ hα ↦ ?_⟩
  subst hSL
  obtain ⟨hac, h⟩ := h rfl
  have hB := mul_nonneg hB₃ hset.nonneg
  have hc : p.B₃ * p.ε₁ ≤ regAvgSmallConst G r p.S.L := by linarith
  obtain ⟨σ, hσ⟩ := h p.D p.succ_le_k hset.twentySeven_le_R (hLMc.trans hset.blockSize_le)
    hset.Ω_eq_empty hB (by linarith) _
    (hset.mem_regularFields_stepBackgroundField hLMc hε₁ p.𝔱)
  exact ⟨σ, hσ, hσ.fixed_eq.trans (congrArg (layerConfig p.seqDom · p.n)
    (hset.layerData_stepBackground hLMc hB₃ hε₁ hc p.𝔱))⟩

/-- **`prop:unit-linearising`(iv) at the background of a step** (Core, `def:coordinate-setting`,
`def:step-setting`, `prop:unit-linearising`(iv) and its proof, the step): the conclusion of
`exists_coordSetting_stepBackground_of_le` in the setting of a step with `L ≤ M_c`, `1 ≤ B₃` and
`2 B₃ a^v_1 ≤ α`: a setting `σ` of the coordinates of radius `r₀(r_G/(16L))` which is the setting
of the step at the background, with the fixed field `V` on `Γ_n`.  At it our form of the unit
lattice is upstream's (`unitForm_stepBackgroundData_eq_unitForm`,
`unitForm_stepBackgroundData_eq_unitBil`, `Core/StepUnitFormSetting.lean`).  The same clause of
`prop:unit-linearising`(iv) in our coordinates of the unit lattice is
`exists_isNearTrivialWith_stepBackground`. -/
theorem exists_coordSetting_stepBackground
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∀ᶠ p : StepPoint G in StepPoint.smallSteps hr hG L,
      ∃ σ : CoordSetting G (r0 (hS p.seqDom) (avgHoloRadius r p.seqDom.L))
          (hS p.seqDom) p.seqDom.mT p.seqDom.k p.n,
        σ.IsStepAt p.seqDom ((p.background hr hG).cast p.D.size_eq_N0) ∧
          σ.fixed = layerConfig p.seqDom (p.V.toLayer p.D) p.n :=
  (exists_coordSetting_stepBackground_of_le hr hG L).filter_mono
    StepPoint.smallSteps_le_smallRegularSteps

end DomainSeq

end WilsonLoop

end CoreLean
