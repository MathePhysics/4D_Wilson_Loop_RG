module

public import CoreLean.WilsonLoop.Core.PairConcreteCongr
public import CoreLean.WilsonLoop.Core.StepMeanTransports

/-!
# The operators of the Core's pairs are upstream's: the averages agree on the cones

The operators of a pair of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:operators`,
`def:landau-operators`) are built on the average `M` of `def:average`, whose logarithm is taken on
the ball of radius `r_G` (`pairData`: upstream's `PairConcrete.Data` with `Average.InBall r` and
`Average.logU`); off the ball `M` takes the second branch `U([c])` of `eq:average`.  Upstream's
analytic bounds on these operators are stated for the holomorphic average (`inN = True`, the series
`LogM`; upstream's `WalkLocal.retainedFunctionalData`).  The two averages agree at a bond whose
loops lie in the ball (`MultiscaleAverages.Mpow_LogM_apply_of_cone`,
`CoreLean.WilsonLoop.fieldAverage_apply_eq_Mpow_LogM`), and the operators read the averages only on
the cones of the layers (`Core/PairConcreteCongr.lean`).  This file proves that on these cones the
loops do lie in the ball when the field has the plaquettes of a regular field with a small constant
(`lem:average-domain`(i) with `prop:regular-averages`(ii)), and so at the background of a step:
there the operators of the Core's pair are upstream's.

## Main statements

* `CoreLean.WilsonLoop.Scales.agreeCone_centresIn`: on the domain of the averages read on a union
  `W` of cells of `T^{(J)}`, the sets `centresIn W l` form a cone of agreement of the two
  averages up to the scale `J`.
* `CoreLean.WilsonLoop.Scales.agreeCone_centresIn_of_plaqDev_le`: the same from bounds on the
  plaquettes of the fine field on `W`.
* `CoreLean.WilsonLoop.DomainSeq.HasSmallPlaquettes.agreeCone_centresIn`: the same for a field with
  small plaquettes on `Ω_{J-1}` (`DomainSeq.HasSmallPlaquettes`) and a union `W ⊆ Ω_{J-1}`.
* `CoreLean.WilsonLoop.DomainSeq.HasSmallPlaquettes.agreeCone_sitesWithBlocksIn` gives agreement
  on the family of blocks used for the mean transports in `Core/PairMeanTransports.lean`.
* `CoreLean.WilsonLoop.DomainSeq.agreeOnLayerCones_pairData`: for a field with the plaquettes of a
  regular field with a small constant, the two averages agree on the cones of the layers of the
  sequence, so that every operator of the Core's pair is the operator of upstream's holomorphic
  pair (`PairConcrete.G1_withAverages`, …).
* `CoreLean.WilsonLoop.DomainSeq.stepData_pair_agreesWithHolomorphic_of_hasSmallPlaquettes`,
  `CoreLean.WilsonLoop.DomainSeq.stepData_pair_agreesWithHolomorphic_of_mem_regularFields`
  give agreement on the cones of the layers of the old sequence for every current and
  every field with the plaquette bounds of `𝔘(α)` on `Ω_i`, `i ≤ n`, with `α ≤ c₂`.
* `CoreLean.WilsonLoop.DomainSeq.stepBackgroundData_pair_agreesWithHolomorphic_of_le`,
  `CoreLean.WilsonLoop.DomainSeq.stepBackgroundData_pair_agreesWithHolomorphic`: at the background
  of a step, the averages of the pair of the old sequence agree with upstream's on the cones of its
  layers (`PairConcrete.Data.AgreesWithHolomorphic`), with the number `α` of the mean transports.
* `CoreLean.WilsonLoop.DomainSeq.stepBackgroundData_pair_hasMeanTransports_and_agrees` gives
  the mean transports and agreement together.

## Implementation notes

* **The radius.**  The loops of a bond lie in the ball of radius `r_G` when the plaquettes of the
  two blocks of the bond are at most `α` with `√N · 4L² α ≤ r_G`
  (`GField.avgLoopsAt_of_plaqBoundHS`, `lem:average-domain`(i)); the plaquettes of the averages
  `M^l(𝐔)` on the cones are at most `2a` (`prop:regular-averages`(ii)).  The constant `c₂` of
  `prop:regular-averages` is at most the constant `α_M = avgDomainConst N r L` of
  `lem:average-domain`, so `a ≤ c₂` gives
  `√N · 4L² (2a) ≤ r_G` (`sqrt_mul_two_mul_le_of_le_regAvgSmallConst`), and the step asks the
  bound `2 B_3 ε₁ ≤ meanTransportConst G r L` of the mean transports, nothing more.  The same
  bound on upstream's lattices is `RelativeAverage.loopsIn_of_plaqBoundHS`, by which the cone
  conditions of the mean transports ask the loops in the ball (`Core/PairMeanTransports.lean`).
* **The quantifier** over the steps with small data is that of the filters
  `StepPoint.smallRegularSteps` and `StepPoint.smallSteps` (`Core/StepPoint.lean`), as in
  `Core/StepMeanTransports.lean`.
* **The group.**  The statements do not assume the group connected; the Core's group is compact and
  connected (`sec:group`).  Where `thm:minimiser` enters, it is the hypothesis `MinimalOrbit`,
  directly or through the setting of a step (`IsStepSetting`), which `exists_isMinimalOrbit`
  provides for a connected group.

## References

* Core, `def:average`, `lem:average`(ii), `lem:average-domain`(i), `def:regular-fields`(i),
  `prop:regular-averages`(ii), `lem:layer-bonds`, `def:operators`, `def:landau-operators`,
  `def:unit-form`, `def:step-setting`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WilsonLoop

open MultiscaleAverages Lattices SequenceIndex SequenceAverages

/-! ### Cones of agreement below a union of cells -/

namespace Scales

variable {S : Scales} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ}
  (hr : G.IsLogRadius r)

omit [CompactSpace G.carrier] [NeZero N] in
/-- A bond of `T^{(j)}` of `S`, read on upstream's lattice, has both ends in `centresIn W j` iff
the centres of its ends lie in `W`. -/
theorem cast_mem_bondsIn_centresIn_iff {W : Finset (Site S.size)} {j : ℕ} (hj : j ≤ S.k)
    {κ : Fin 4} {y : Site (S.cellNum j)} :
    (κ, y.cast (cellNum_eq_nn hj)) ∈ Form1.bondsIn (· ∈ S.centresIn W j) ↔
      (S.cells j hj).centre y ∈ W ∧ (S.cells j hj).centre (y + unit _ κ) ∈ W := by
  rw [Form1.mem_bondsIn, ← Site.cast_add_unit, cast_mem_centresIn_iff hj,
    cast_mem_centresIn_iff hj]
  rfl

omit [NeZero N] in
include hr in
/-- **The averages agree on the cone below a union of cells** (Core, `def:average`,
`lem:average`(ii)): if `W` is a union of cells of `T^{(J)}`, `J ≤ k`, and the fine field `V` lies
in the domain of the averages read on `W` (`fineAvgDomainOn`: the loops of the bonds with both
ends in `W` lie in the ball of radius `r` at every order below `J`), then the sets `centresIn W l`
form a cone of agreement up to `J` (`AgreeCone`) of the iterated averages with the logarithm on the
ball (the Core's `M`) and of upstream's holomorphic iterated averages. -/
theorem agreeCone_centresIn {W : Finset (Site S.size)} {J : ℕ} (hJ : J ≤ S.k)
    (hW : (S.cells J hJ).IsUnion W) {V : GField G S.size}
    (hV : V ∈ fineAvgDomainOn S hr W J hJ) :
    AgreeCone S.blockRadius S.mT S.k (Average.InBall r) (fun _ ↦ True) Average.logU
      (fun W ↦ LogM (W : Mat)) (V.cast S.size_eq_nn).toConfig J (S.centresIn W) where
  isBlockClosed := isBlockClosed_centresIn hJ hW
  Mpow_eq l hl b hb := by
    obtain ⟨μ, z⟩ := b
    have hlk := hl.le.trans hJ
    obtain ⟨y, rfl⟩ := Site.cast_surjective (cellNum_eq_nn hlk) z
    obtain ⟨h₁, h₂⟩ := (cast_mem_bondsIn_centresIn_iff hlk).1 hb
    rw [← fieldAverage_apply_eq_Mpow_LogM S hr hJ hW hV hl.le μ y h₁ h₂,
      ← toConfig_fieldAverage_cast hr S hlk, GField.toConfig_cast, Config.cast_apply_cast,
      GField.toConfig_apply]

include hr in
/-- **The averages agree on the cone below a union of cells, from the plaquettes** (Core,
`lem:average-domain`(i) with `prop:regular-averages`(ii) at every order of the cone): if `W` is a
union of cells of `T^{(J)}`, `J ≤ k`, on which the plaquettes of the fine gauge field `V` are at
most `a (a₀/a_{J-1})²`, with `0 ≤ a ≤ c₂` (`regAvgSmallConst`), then the sets `centresIn W l`
form a cone of agreement up to `J` of the Core's iterated averages and of upstream's holomorphic
ones.  The plaquettes of the averages on the cone are at most `2a`, and `a ≤ c₂ ≤ α_M` puts their
loops in the ball (`sqrt_mul_two_mul_le_of_le_regAvgSmallConst`). -/
theorem agreeCone_centresIn_of_plaqDev_le {W : Finset (Site S.size)} {J : ℕ} (hJ : J ≤ S.k)
    (hW : (S.cells J hJ).IsUnion W) {V : GField G S.size} {a : ℝ} (ha : 0 ≤ a)
    (hc : a ≤ regAvgSmallConst G r S.L)
    (hV : ∀ x ν ρ, plaqCorners x ν ρ ⊆ W →
      (plaqDev V (x, ν, ρ) : ℝ) ≤ a * (S.spacing 0 / S.spacing (J - 1)) ^ 2) :
    AgreeCone S.blockRadius S.mT S.k (Average.InBall r) (fun _ ↦ True) Average.logU
      (fun W ↦ LogM (W : Mat)) (V.cast S.size_eq_nn).toConfig J (S.centresIn W) :=
  agreeCone_centresIn hr hJ hW <| mem_fineAvgDomainOn_of_plaqDev_le_of_cells S hr hJ hW ha hc hV

end Scales

/-! ### The pairs of a sequence -/

namespace DomainSeq

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) [NeZero R]

omit [NeZero R] in
variable {D} in
/-- **At a field with small plaquettes the averages agree on the cone below a union of cells**
(Core, `lem:average-domain`(i) with `prop:regular-averages`(ii) up to the scale `J`): if the
plaquettes of the fine gauge field `U` with corners in `Ω_{J-1}` are at most `α (a₀/a_{J-1})²`
(`DomainSeq.HasSmallPlaquettes`), `0 ≤ α ≤ c₂` (`regAvgSmallConst`), then below every union
`W ⊆ Ω_{J-1}` of cells of `T^{(J)}`, `J ≤ k`, the sets `centresIn W l` form a cone of agreement up
to `J` of the Core's iterated averages of `U` and of upstream's holomorphic ones
(`Scales.agreeCone_centresIn_of_plaqDev_le`).  The cones of the layers of `Γ_J`
(`agreeOnLayerCones_pairData`), and those up to the scale `n + 1` read by the form of the unit
lattice of a step (`J = n + 1`, `Core/StepUnitFormSetting.lean`), are of this kind. -/
theorem HasSmallPlaquettes.agreeCone_centresIn (hr : G.IsLogRadius r) {U : GField G S.size}
    {α : ℝ} {J : ℕ} (hU : D.HasSmallPlaquettes (J - 1) U α) (hα : 0 ≤ α)
    (hc : α ≤ regAvgSmallConst G r S.L) (hJ : J ≤ S.k) {W : Finset (Site S.size)}
    (hW : (S.cells J hJ).IsUnion W) (hWΩ : W ⊆ D.Ω (J - 1)) :
    AgreeCone S.blockRadius S.mT S.k (Average.InBall r) (fun _ ↦ True) Average.logU
      (fun W ↦ LogM (W : Mat)) (U.toConfig.cast S.size_eq_nn) J (S.centresIn W) := by
  rw [← GField.toConfig_cast]
  exact S.agreeCone_centresIn_of_plaqDev_le hr hJ hW hα hc fun _ _ _ hx ↦
    hU.plaqDev_le (hx.trans hWΩ)

omit [NeZero R] in
variable {D} in
/-- **Agreement of the averages on sites whose blocks lie in a union of cells**
(Core, `lem:average-domain`(i), `prop:regular-averages`(ii)). Suppose the plaquettes of the
fine field `U` with corners in `Ω_{J-1}` are at most `α (a₀/a_{J-1})²`, with `0 ≤ α ≤ c₂`
(`regAvgSmallConst`). For any union `W ⊆ Ω_{J-1}` of cells of `T^{(J)}`, `J ≤ k`, the sites
whose blocks lie in `W` form a cone of agreement through `J` of the Core's iterated averages
and upstream's holomorphic averages. For the blocks of a layer bond, `agreeOnLayerCones_pairData`
obtains the inclusion `hWΩ` from `lem:layer-bonds`(ii). -/
theorem HasSmallPlaquettes.agreeCone_sitesWithBlocksIn (hr : G.IsLogRadius r) {U : GField G S.size}
    {α : ℝ} {J : ℕ} (hU : D.HasSmallPlaquettes (J - 1) U α) (hα : 0 ≤ α)
    (hc : α ≤ regAvgSmallConst G r S.L) (hJ : J ≤ S.k) {W : Finset (Site S.size)}
    (hW : (S.cells J hJ).IsUnion W) (hWΩ : W ⊆ D.Ω (J - 1)) :
    AgreeCone S.blockRadius S.mT S.k (Average.InBall r) (fun _ ↦ True) Average.logU
      (fun W ↦ LogM (W : Mat)) (U.toConfig.cast S.size_eq_nn) J
      (sitesWithBlocksIn S.torusSeqDom (Site.cast S.size_eq_nn '' ↑W)) :=
  (hU.agreeCone_centresIn hr hα hc hJ hW hWΩ).congr_family fun _ hl ↦
    Scales.centresIn_eq_sitesWithBlocksIn hJ hW hl

/-- **The Core's averages agree with upstream's on the cones of the layers** (Core,
`def:average`, `lem:average-domain`(i), `prop:regular-averages`(ii), `lem:layer-bonds`): for a
sequence of domains with `2L ≤ RM` and a fine gauge field `V` whose plaquettes with corners in
`Ω_i` are at most `a (a₀/a_i)²` for every `i ≤ k` (the plaquettes of `𝔘(a)`,
`def:regular-fields`(i)), with `0 ≤ a ≤ c₂`, the iterated averages with
the logarithm on the ball of radius `r` and upstream's holomorphic iterated averages of `V` agree
on the cones of the layers.  Hence every operator of the Core's pair `(V, 𝐉)` of `D`
(`pairData`) is the operator of upstream's pair with the holomorphic average
(`PairConcrete.G1_withAverages`, `PairConcrete.H1_withAverages`, …), for every current `𝐉` and
every constant `𝖺`.

The cone below a bond `c` of the layer `Γ_j` lies in the blocks `B^j(c₋) ∪ B^j(c₊)`, a union of
cells of `T^{(j)}` inside `Ω_{j-1}` (`DomainSeq.bondCells_subset_Ω_pred`); the cone below a point
of `Γ_j` lies in `Ω_j`, a union of cells of `T^{(j)}` (`DomainSeq.isUnion_cells`). -/
theorem agreeOnLayerCones_pairData (hr : G.IsLogRadius r) (hRM : 2 * S.L ≤ R * S.L ^ e)
    {V : GField G S.size} {a : ℝ} (ha : 0 ≤ a) (hc : a ≤ regAvgSmallConst G r S.L)
    (hV : ∀ i ≤ S.k, D.HasSmallPlaquettes i V a) :
    AgreeOnLayerCones D.toSeqDom (Average.InBall r) (fun _ ↦ True) Average.logU
      (fun W ↦ LogM (W : Mat)) (V.toConfig.cast D.size_eq_N0) := by
  refine ⟨fun c ↦ ?_, fun y ↦ ?_⟩
  · have hj : c.scale ≤ S.k := c.2.1
    have hb := D.mem_layerBonds_lbondSite c
    have hcrd : crd D.toSeqDom c.1.1 c.1.2.1 = (D.lbondSite c).cast (Scales.cellNum_eq_nn hj) :=
      (Site.cast_cast_symm _ _).symm
    refine ⟨_, (hV _ (by omega)).agreeCone_sitesWithBlocksIn hr ha hc hj (S.isUnion_bondCells hj _)
      (D.bondCells_subset_Ω_pred hRM hj hb), ?_⟩
    rw [hcrd]
    exact (Scales.cast_mem_bondsIn_sitesWithBlocksIn_iff hj (c.1.2.2, D.lbondSite c)).2
      (Finset.Subset.refl _)
  · have hj : y.1.1 ≤ S.k := y.2.1
    refine ⟨_, (hV _ (by omega)).agreeCone_sitesWithBlocksIn hr ha hc hj (D.isUnion_cells hj)
      (D.Ω_anti (by omega)), ?_⟩
    rw [D.crd_eq_cast_bptSite]
    exact (Scales.cast_mem_sitesWithBlocksIn_iff hj _).2
      (((D.isUnion_cells hj).centre_mem_iff _).1 (Finset.mem_sdiff.1 (D.centre_bptSite_mem y)).1)

/-- **At a field with small plaquettes the averages of the pair of a step agree with upstream's on
the cones** (Core, `def:unit-form`, `lem:average-domain`(i) with `prop:regular-averages`(ii) at
every scale `j ≤ n`): for a sequence of domains with `2L ≤ RM`, a gauge field `U` of the torus whose
plaquettes with corners in `Ω_i` are at most `α (a₀/a_i)²` for every `i ≤ n` (the plaquettes of
`𝔘(α)`, `def:regular-fields`(i)), `0 ≤ α ≤ c₂` (`regAvgSmallConst`), and every current `𝐉`, the
averages of the pair of the old sequence of the data of the step at `(U, 𝐉)` agree with upstream's
holomorphic averages on the cones of its layers (`PairConcrete.Data.AgreesWithHolomorphic`).  Every
operator of that pair is then upstream's operator at the holomorphic pair
(`PairConcrete.G1_withAverages`, …; `AgreesWithHolomorphic.blockOperator_torus`,
`AgreesWithHolomorphic.H1_torus`).

The old sequence is the sequence of `D.truncate n` (`stepData_pair_of_truncate`), whose domains lie
in those of `D` and are empty beyond `n`. -/
theorem stepData_pair_agreesWithHolomorphic_of_hasSmallPlaquettes (hr : G.IsLogRadius r)
    (hRM : 2 * S.L ≤ R * S.L ^ e) {α : ℝ} (hα : 0 ≤ α) (hc : α ≤ regAvgSmallConst G r S.L)
    {U : GField G S.size} {n : ℕ} (hU : ∀ i ≤ n, D.HasSmallPlaquettes i U α) (hn : n + 1 ≤ S.k)
    (J : Form1 N S.size) : (D.stepData r n hn U.toConfig J).pair.AgreesWithHolomorphic :=
  D.stepData_pair_of_truncate r n hn (fun _ d ↦ d.AgreesWithHolomorphic) fun _ ↦
    (D.truncate n).agreeOnLayerCones_pairData hr hRM hα hc fun i _ ↦ by
      by_cases hi : i ≤ n
      · exact (hU i hi).of_Ω_subset (truncate_Ω_subset n i)
      · exact hasSmallPlaquettes_of_Ω_eq_empty (by simp [truncate_Ω, hi])

/-- **At a field of `𝔘(α)` the averages of the pair of a step agree with upstream's on the cones**
(Core, `def:unit-form`, `def:regular-fields`(i)): the case of
`stepData_pair_agreesWithHolomorphic_of_hasSmallPlaquettes` at a gauge field `U` of the torus in
`𝔘(α)`, which has the plaquettes (`HasSmallPlaquettes.of_restrict_mem_regularFields_univ`). -/
theorem stepData_pair_agreesWithHolomorphic_of_mem_regularFields (hr : G.IsLogRadius r)
    (hRM : 2 * S.L ≤ R * S.L ^ e) (hG : G.LieInput) {α : ℝ} (hα : 0 ≤ α)
    (hc : α ≤ regAvgSmallConst G r S.L) {U : GField G S.size}
    (hU : SupportField.restrict Finset.univ U ∈ regularFields D Finset.univ hG α) {n : ℕ}
    (hn : n + 1 ≤ S.k) (J : Form1 N S.size) :
    (D.stepData r n hn U.toConfig J).pair.AgreesWithHolomorphic :=
  D.stepData_pair_agreesWithHolomorphic_of_hasSmallPlaquettes hr hRM hα hc
    (fun _ hi ↦ .of_restrict_mem_regularFields_univ hG hα hU (by omega)) hn J

/-! ### The background of a step -/

/-- **The Core's averages agree with upstream's on the cones of the old sequence at the
background of a step, the general form** (Core, `def:unit-form`, `lem:average-domain`(i) with
`prop:regular-averages`(ii) at every scale `j ≤ n`): there is a number
`α > 0`, depending on `L`, `G` and `r` only, such that in the setting of a step with `L ≤ M_c`,
`0 ≤ B_3`, data regular with a constant `ε₁ ≤ a^v_1` and `2 B_3 ε₁ ≤ α`, for every transport rule,
the averages of the pair of the old sequence at the background (`M` of `def:average`) agree with
upstream's holomorphic averages on the cones of the layers
(`PairConcrete.Data.AgreesWithHolomorphic`).  Every operator of that pair is then upstream's
operator at the holomorphic pair (`PairConcrete.G1_withAverages`, …).

The old sequence is the sequence of `D.truncate n` (`stepData_pair_of_truncate`); the background
has the plaquettes of `𝔘(B_3 ε₁)` (`IsStepSetting.hasSmallPlaquettes_stepBackgroundField`).  The
number is `α = meanTransportConst G r L`, that of
`stepBackgroundData_pair_hasMeanTransports_of_le`. -/
theorem stepBackgroundData_pair_agreesWithHolomorphic_of_le
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∀ᶠ p : StepPoint G in StepPoint.smallRegularSteps hr hG L,
      (p.backgroundData hr hG).pair.AgreesWithHolomorphic := by
  rw [StepPoint.eventually_smallRegularSteps_iff]
  by_cases hL : 0 < L
  swap
  · exact ⟨1, one_pos, fun p hS ↦ absurd (hS ▸ p.S.L_pos) hL⟩
  refine ⟨meanTransportConst G r L, meanTransportConst_pos G hr.pos hL,
    fun p hS Mc hset hLMc hB₃ hε₁ hα ↦ ?_⟩
  subst hS
  exact p.D.stepData_pair_agreesWithHolomorphic_of_mem_regularFields hr (hset.two_mul_L_le hLMc) hG
    (mul_nonneg hB₃ hset.nonneg) (le_regAvgSmallConst_of_two_mul_le (by linarith))
    (hset.mem_regularFields_stepBackgroundField hLMc hε₁ p.𝔱) p.succ_le_k _

/-- **The Core's averages agree with upstream's on the cones of the old sequence at the
background of a step** (Core, `def:unit-form`, `lem:average-domain`(i) with
`prop:regular-averages`(ii) at every scale `j ≤ n`): there is a number
`α > 0`, depending on `L`, `G` and `r` only, such that in the setting of a step with `L ≤ M_c`,
`1 ≤ B_3` and `2 B_3 a^v_1 ≤ α`, for every transport rule, the averages of the pair of the old
sequence at the background agree with upstream's holomorphic averages on the cones of the layers;
so `G_1`, `H_1`, `(Q G_1 Q^*)^{-1}` and every other operator of that pair are upstream's operators
at the holomorphic pair (`PairConcrete.G1_withAverages`, …).

This is the case `ε₁ ≤ a^v_1` (`IsStepSetting.le_a₁v_of_one_le`) of
`stepBackgroundData_pair_agreesWithHolomorphic_of_le`. -/
theorem stepBackgroundData_pair_agreesWithHolomorphic
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∀ᶠ p : StepPoint G in StepPoint.smallSteps hr hG L,
      (p.backgroundData hr hG).pair.AgreesWithHolomorphic :=
  (stepBackgroundData_pair_agreesWithHolomorphic_of_le hr hG L).filter_mono
    StepPoint.smallSteps_le_smallRegularSteps

/-- **At the background of a step the pair of the old sequence has mean transports and its
averages are upstream's on the cones** (Core, `def:unit-form`: the background is "a pair at which
the operators exist and the transports are defined"; `lem:group-mean`, `lem:average-domain`(i),
`prop:regular-averages`(ii)): one number `α > 0`, depending on `L`, `G` and `r` only, serves both
`stepBackgroundData_pair_hasMeanTransports` and `stepBackgroundData_pair_agreesWithHolomorphic`,
so that upstream's statements about the holomorphic pair apply to the pair of the step. -/
theorem stepBackgroundData_pair_hasMeanTransports_and_agrees
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∀ᶠ p : StepPoint G in StepPoint.smallSteps hr hG L,
      (p.backgroundData hr hG).pair.HasMeanTransports ∧
        (p.backgroundData hr hG).pair.AgreesWithHolomorphic :=
  (stepBackgroundData_pair_hasMeanTransports hr hG L).and
    (stepBackgroundData_pair_agreesWithHolomorphic hr hG L)

end DomainSeq

end WilsonLoop

end CoreLean
