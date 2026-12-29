module

public import CoreLean.WilsonLoop.Core.CoordSettingStepAt
public import CoreLean.WilsonLoop.Core.PairConeAverages
public import CoreLean.WilsonLoop.Core.StepUnitFormBridge

/-!
# Upstream's setting of a step is the coordinate setting of our form

Upstream's form of the unit lattice `RetainedUnit.unitBil` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:unit-form`, `eq:unit-form`) takes a coordinate
setting `σ` as an argument independent of the pair; upstream's setting of a step
(`RetainedUnit.retained_unit_linearising_step`, `prop:unit-linearising`(iv)) has the coarse bonds
`𝖼(𝒪)` and the reference configuration `σ.Vref = V^{(n)} = M^n(U_{n+1})` with upstream's
holomorphic averages (`RetainedUnit.averaged`: `inN = True`, the series `LogM`).  Our form reads
`V^{(n)}` with the averages of the Core (`Average.InBall r`, `Average.logU`), and only on the blocks
`B¹(c)`, `c ∈ 𝖼(𝒪)`, and `B(L y)`, `y ∈ Γ_{n+1}` (`CoordSetting.IsUnitFormSetting`).

This file proves that at every fine field `U` whose plaquettes on `Ω_n` are at most
`α (a₀/a_n)²`, `α ≤ c₂` (in particular at every field of `𝔘(α)`, and at the background `U_{n+1}` of
a step), the two averages agree on these blocks (`lem:average-domain`(i) with
`prop:regular-averages`(ii) on the cones up to the scale `n + 1`), so that every coordinate setting
of radius `r₀(r_G/(16L))` with the coarse bonds `𝖼(𝒪)` and the reference configuration `V^{(n)}`
of upstream is a coordinate setting of our data of the step; and it concludes that at every field
with these plaquettes on every `Ω_i`, `i ≤ n` (in particular at every field of `𝔘(α)`), and every
current, our form of the unit lattice of the step is upstream's form at such a setting, on the
functions on `𝖻(𝒪)`, the background of a step being a case.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.Mpow_eq_averaged_of_inBc`, `Mpow_eq_averaged_of_bm`: at a field
  with small plaquettes on `Ω_n`, the two averages `V^{(n)}` agree on the blocks `B¹(c)`,
  `c ∈ 𝖼(𝒪)`, and `B(L y)`, `y ∈ Γ_{n+1}`.
* `CoreLean.WilsonLoop.DomainSeq.isUnitFormSetting_of_hasSmallPlaquettes`: at such a field, a
  setting of radius `r₀(r_G/(16L))` with the coarse bonds `𝖼(𝒪)` and upstream's reference
  configuration `M^n(U)` is a coordinate setting of the data of the step.
* `CoreLean.WilsonLoop.DomainSeq.isUnitFormSetting_of_mem_regularFields`: the same at a field of
  `𝔘(α)`, `α ≤ c₂`.
* `CoreLean.WilsonLoop.DomainSeq.unitForm_stepData_cast_eq_unitBil_of_hasSmallPlaquettes`,
  `unitForm_stepData_cast_eq_unitForm_of_hasSmallPlaquettes`: at a field with small plaquettes on
  every `Ω_i`, `i ≤ n`, and such a setting, and at every current, our form of the step on the
  functions on `𝖻(𝒪)` is the symmetrisation of upstream's `unitBil`, and upstream's `unitForm` on
  the diagonal; `_of_mem_regularFields`: the same at a field of `𝔘(α)`.
* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.agreeCone_stepBackground`: at the background of a
  step, the Core's averages and upstream's holomorphic ones agree on the cone up to the scale
  `n + 1` below every union `W ⊆ Ω_n` of cells of `T^{(n+1)}`.
* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.isUnitFormSetting`: the same at the background.
* `CoreLean.WilsonLoop.DomainSeq.isUnitFormSetting_stepBackground_of_le`,
  `isUnitFormSetting_stepBackground`: at the background of a step, these settings are coordinate
  settings of the data of the step.
* `CoreLean.WilsonLoop.DomainSeq.stepBackground_agrees_and_isUnitFormSetting`: at the background,
  with one number `α`, the operators of the pair are upstream's and the settings above are
  coordinate settings of the data.
* `CoreLean.WilsonLoop.DomainSeq.unitForm_stepBackgroundData_eq_unitBil`,
  `unitForm_stepBackgroundData_eq_unitForm`: at the background of a step, our form of the unit
  lattice is the symmetrisation of upstream's `unitBil`, and upstream's `unitForm` on the diagonal,
  at such a setting, on the functions on `𝖻(𝒪)` (the case of the field-level statements).
* `CoreLean.RetainedUnit.CoordSetting.IsStepAt.isUnitFormSetting`,
  `IsStepAt.unitQ_stepData_eq_Qt`, `IsStepAt.unitForm_stepData_eq_unitBil`,
  `IsStepAt.unitForm_stepData_eq_unitForm`: the statements above at the setting of the step at a
  field (`CoordSetting.IsStepAt`, `Core/CoordSettingStepAt.lean`).
* `CoreLean.RetainedUnit.CoordSetting.IsStepAt.GamR_eq_toMatrix'_unitGamma`,
  `IsStepAt.toMatrix'_unitCovariance_eq_inv_GamR`: at that setting, upstream's `GamR` and
  `GamR⁻¹` are the matrices of our `Γ` and `C^{(n)}` of the step in upstream's coordinates of
  `𝖻^*(Λ)`, for every `Λ`.

## Implementation notes

* **The hypotheses on the field.**  The settings and the averages of `V^{(n)}` read only the
  plaquettes of `U` on `Ω_n` (`DomainSeq.HasSmallPlaquettes`); the operators of the pair of the old
  sequence read those on every `Ω_j`, `j ≤ n`.  The statements about the form take these
  plaquettes, not the bound on the current of `𝔘(α)`; the fields of `𝔘(α)` (`regularFields` of the
  torus, the hypothesis of `thm:unit-lattice`(i),
  `exists_le_unitForm_stepData_of_mem_regularFields`) have them.
* **Every current.**  The identification of the forms holds at every current `𝐉`, not only at
  `J(U)`: the averages and the settings do not read the current.

* **One more scale.**  `Core/PairConeAverages.lean` compares the averages on the cones of the
  layers of the old sequence, up to the scale `n`.  The blocks read by the form are blocks of
  points of `T^{(n+1)}`, so the cones here go up to the scale `n + 1`; they lie below the blocks of
  the bonds of `𝖼(𝒪)` (which lie in `Ω_n`, `lem:layer-bonds`(i)) and below `Ω_{n+1}`.  The
  plaquettes of the background there are at most `B_3 ε₁ (a₀/a_n)²` (`thm:minimiser`(i)).
* **The radius.**  The setting is asked to have the radius `r₀(r_M)` with `r_M = r_G/(16L)`
  (`IsUnitFormSetting.of_r0`); upstream's `retained_unit_linearising_step` provides a setting of
  radius `r₀(r_M)` for every `r_M > 0`.
* **The setting is a hypothesis of the statements, not a construction.**  The statements quantify
  over the settings `σ` with the two properties which `retained_unit_linearising_step` gives
  (`σ.cset = 𝖼(𝒪)`, `σ.Vref = V^{(n)}`).  That such a setting exists at every field of `𝔘(α)`,
  `α` small, is `exists_coordSetting_of_mem_regularFields` (`Core/StepDataBridge.lean`), which
  gives the setting of the step at the field (`CoordSetting.IsStepAt`); the identifications at it
  are the dot lemmas `IsStepAt.unitForm_stepData_eq_unitForm`, `IsStepAt.unitQ_stepData_eq_Qt`
  (at the background, `exists_coordSetting_stepBackground` with
  `unitForm_stepBackgroundData_eq_unitForm`).
* **The group.**  The statements do not assume the group connected; the Core's group is compact and
  connected (`sec:group`).  Where `thm:minimiser` enters, it is the hypothesis `MinimalOrbit`,
  directly or through the setting of a step (`IsStepSetting`), which `exists_isMinimalOrbit`
  provides for a connected group.

## References

* Core, `def:average`, `lem:average`(ii), `lem:average-domain`(i), `prop:regular-averages`(ii),
  `lem:layer-bonds`(i), `thm:minimiser`(i), `def:step-setting`, `def:coordinate-setting`,
  `prop:unit-linearising`(iv), `def:unit-form`, `eq:unit-form`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WilsonLoop

open MultiscaleAverages Lattices SequenceIndex SequenceAverages RetainedGauge RetainedUnit
  PairConcrete

namespace DomainSeq

/-! ### The averages at a field with small plaquettes on `Ω_n`, up to the scale `n + 1` -/

section Field

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) [NeZero R] {n : ℕ}
  {U : GField G S.size} {α : ℝ}

include hr

/-- **The two averages `V^{(n)}` of a field with small plaquettes on `Ω_n` agree on the blocks
`B¹(c)`, `c ∈ 𝖼(𝒪)`** (Core, `lem:average-domain`(i) with `prop:regular-averages`(ii) up to the
scale `n + 1`, `lem:layer-bonds`(i)): for a sequence of domains with `2L ≤ RM` and a fine gauge
field `U` whose plaquettes with corners in `Ω_n` are at most `α (a₀/a_n)²`
(`DomainSeq.HasSmallPlaquettes`), `0 ≤ α ≤ c₂` (`regAvgSmallConst`; the fields of `𝔘(α)`,
`HasSmallPlaquettes.of_restrict_mem_regularFields_univ`), at
every bond of the two blocks `B¹(c)` of a bond `c` of upstream's `𝖼(𝒪)` of `D.toSeqDom`, the
average `M^n(U)` of the Core is upstream's holomorphic `averaged`.  The blocks of the ends of `c`
are a union `W ⊆ Ω_n` of cells of `T^{(n+1)}`, and the sets `centresIn W l` form a cone of
agreement up to `n + 1` (`HasSmallPlaquettes.agreeCone_centresIn`) containing `B¹(c)`. -/
theorem Mpow_eq_averaged_of_inBc (hRM : 2 * S.L ≤ R * S.L ^ e) (hα : 0 ≤ α)
    (hc : α ≤ regAvgSmallConst G r S.L)
    (hU : D.HasSmallPlaquettes n U α)
    (hn : n + 1 ≤ S.k) {c : Fin 4 × Site (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k (n + 1))}
    (hcO : c ∈ cO D.toSeqDom n)
    {b : Fin 4 × Site (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n)}
    (hb : b ∈ Form1.bondsIn (InBc (cm (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n c)
      (hS D.toSeqDom) c.1)) :
    Mpow (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k (Average.InBall r) Average.logU
        (U.toConfig.cast (D.size_eq_N0_oldSeq n)) n b.1 b.2 =
      averaged D.toSeqDom (U.toConfig.cast D.size_eq_N0) n b.1 b.2 := by
  obtain ⟨μ, y⟩ := c
  obtain ⟨y, rfl⟩ := Site.cast_surjective (D.cellNum_eq_nn hn) y
  have hc' := (D.cast_mem_cO_iff hn (μ, y)).1 hcO
  have hX := hU.agreeCone_centresIn hr hα hc hn (S.isUnion_bondCells hn (μ, y))
    (D.bondCells_subset_Ω_pred_of_mem_bondsMeeting hRM hn hc')
  have hy : y.cast (Scales.cellNum_eq_nn hn) ∈ S.centresIn (S.bondCells hn (μ, y)) (n + 1) :=
    (Scales.cast_mem_centresIn_iff hn).2 (S.centre_mem_bondCells_left hn (μ, y))
  have hy' : y.cast (Scales.cellNum_eq_nn hn) + unit _ μ ∈
      S.centresIn (S.bondCells hn (μ, y)) (n + 1) := by
    rw [← Site.cast_add_unit]
    exact (Scales.cast_mem_centresIn_iff hn).2 (S.centre_mem_bondCells_right hn (μ, y))
  exact hX.Mpow_eq_of_inBoxB hn (Nat.lt_succ_self n) hy hy' hb

/-- **The two averages `V^{(n)}` of a field with small plaquettes on `Ω_n` agree on the blocks
`B(L y)`, `y ∈ Γ_{n+1}`** (Core, `lem:average-domain`(i)): under the hypotheses of
`DomainSeq.Mpow_eq_averaged_of_inBc` (without `2L ≤ RM`), at every bond of the block `B(L y)` of a
point `y` of upstream's layer `Γ_{n+1}` of `D.toSeqDom`, the average `M^n(U)` of the Core is
upstream's `averaged`.  The block lies in the cone below `Ω_{n+1}`, a union of cells of `T^{(n+1)}`
inside `Ω_n`. -/
theorem Mpow_eq_averaged_of_bm (hα : 0 ≤ α) (hc : α ≤ regAvgSmallConst G r S.L)
    (hU : D.HasSmallPlaquettes n U α)
    (hn : n + 1 ≤ S.k) {y : Site (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k (n + 1))}
    (hy : y ∈ stepLayerSites D.toSeqDom n)
    {b : Fin 4 × Site (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n)}
    (hb : b ∈ Form1.bondsIn
      (AxialReference.Bm (up (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n y) (hS D.toSeqDom))) :
    Mpow (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k (Average.InBall r) Average.logU
        (U.toConfig.cast (D.size_eq_N0_oldSeq n)) n b.1 b.2 =
      averaged D.toSeqDom (U.toConfig.cast D.size_eq_N0) n b.1 b.2 := by
  obtain ⟨y, rfl⟩ := Site.cast_surjective (D.cellNum_eq_nn hn) y
  have hyΓ := (D.levelPoint_cast_mem_Γ_iff hn y).1 (mem_stepLayerSites.1 hy)
  have hX := hU.agreeCone_centresIn hr hα hc hn (D.isUnion_cells hn) (D.Ω_anti (Nat.le_succ n))
  have hy' : y.cast (Scales.cellNum_eq_nn hn) ∈ S.centresIn (D.Ω (n + 1)) (n + 1) :=
    (Scales.cast_mem_centresIn_iff hn).2 (Finset.mem_sdiff.1 (D.mem_layer.1 hyΓ)).1
  exact hX.Mpow_eq_of_bm (Nat.lt_succ_self n) hy' hb

/-- **Upstream's setting of a step at a field with small plaquettes on `Ω_n` is a coordinate
setting of our data of the step** (Core, `def:coordinate-setting`, `def:unit-form`,
`prop:unit-linearising`(iv)): under the hypotheses of `DomainSeq.Mpow_eq_averaged_of_inBc`, a
coordinate setting `σ` of radius `r₀(r_G/(16L))` whose coarse bonds are `𝖼(𝒪)` and whose
reference configuration is upstream's `V^{(n)} = M^n(U)` (`averaged`, the holomorphic averages) is
a coordinate setting of the data of the step at `U` (`CoordSetting.IsUnitFormSetting`; the setting
does not depend on the current): there the holomorphic `V^{(n)}` is the Core's on the blocks which
the form reads
(`DomainSeq.Mpow_eq_averaged_of_inBc`, `DomainSeq.Mpow_eq_averaged_of_bm`), and the radius gives the
rest (`IsUnitFormSetting.of_r0`).  Only the plaquettes on `Ω_n` are read; the fields of `𝔘(α)` have
them (`HasSmallPlaquettes.of_restrict_mem_regularFields_univ`). -/
theorem isUnitFormSetting_of_hasSmallPlaquettes (hRM : 2 * S.L ≤ R * S.L ^ e) (hα : 0 ≤ α)
    (hc : α ≤ regAvgSmallConst G r S.L)
    (hU : D.HasSmallPlaquettes n U α)
    (hn : n + 1 ≤ S.k)
    (σ : CoordSetting G (r0 (hS D.toSeqDom) (avgHoloRadius r D.toSeqDom.L)) (hS D.toSeqDom)
      D.toSeqDom.mT D.toSeqDom.k n)
    (hcset : ∀ c, c ∈ σ.cset ↔ c ∈ cO D.toSeqDom n)
    (hVref : σ.Vref = averaged D.toSeqDom (U.toConfig.cast D.size_eq_N0) n) :
    σ.IsUnitFormSetting hn r (U.toConfig.cast (D.size_eq_N0_oldSeq n))
      ((D.stepCoordinateSets n hn).cast D.toSeqDom_L.symm (D.cellNum_eq_nn hn)) :=
  CoordSetting.IsUnitFormSetting.of_r0 hr σ (fun c hcσ ↦ (hcset c).1 hcσ)
    (Finset.ext fun c ↦ (hcset c).trans (D.mem_coarse_cast_stepCoordinateSets hn).symm)
    (fun c hcσ b hb ↦ by
      rw [hVref]
      exact (D.Mpow_eq_averaged_of_inBc hr hRM hα hc hU hn ((hcset c).1 hcσ) hb).symm)
    (fun y hy b hb ↦ by
      rw [hVref]
      exact (D.Mpow_eq_averaged_of_bm hr hα hc hU hn hy hb).symm)

/-- **At a field of `𝔘(α)` upstream's settings of the step are settings of our data** (Core,
`def:coordinate-setting`, `def:unit-form`, `prop:unit-linearising`(iv), `lem:average-domain`(i)):
for a sequence of domains with `2L ≤ RM` and a gauge field `U` of the torus in `𝔘(α)`,
`0 ≤ α ≤ c₂` (`regAvgSmallConst`), a coordinate setting `σ` of radius `r₀(r_G/(16L))` whose coarse
bonds are `𝖼(𝒪)` and whose reference configuration is upstream's `V^{(n)} = M^n(U)` (`averaged`) is
a coordinate setting of the data of the step at `U` (the setting does not depend on the current;
`DomainSeq.isUnitFormSetting_of_hasSmallPlaquettes`, with the plaquettes of `𝔘(α)` on `Ω_n`,
`HasSmallPlaquettes.of_restrict_mem_regularFields_univ`). -/
theorem isUnitFormSetting_of_mem_regularFields (hG : G.LieInput) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hα : 0 ≤ α) (hc : α ≤ regAvgSmallConst G r S.L)
    (hU : SupportField.restrict Finset.univ U ∈ regularFields D Finset.univ hG α)
    (hn : n + 1 ≤ S.k)
    (σ : CoordSetting G (r0 (hS D.toSeqDom) (avgHoloRadius r D.toSeqDom.L)) (hS D.toSeqDom)
      D.toSeqDom.mT D.toSeqDom.k n)
    (hcset : ∀ c, c ∈ σ.cset ↔ c ∈ cO D.toSeqDom n)
    (hVref : σ.Vref = averaged D.toSeqDom (U.toConfig.cast D.size_eq_N0) n) :
    σ.IsUnitFormSetting hn r (U.toConfig.cast (D.size_eq_N0_oldSeq n))
      ((D.stepCoordinateSets n hn).cast D.toSeqDom_L.symm (D.cellNum_eq_nn hn)) :=
  D.isUnitFormSetting_of_hasSmallPlaquettes hr hRM hα hc
    (.of_restrict_mem_regularFields_univ hG hα hU (by omega)) hn σ hcset hVref

/-- **At a field with small plaquettes our form of the unit lattice of a step is the
symmetrisation of upstream's `unitBil`** (Core, `def:unit-form`, `eq:unit-form`,
`prop:unit-linearising`(iv)): for a sequence of domains with `2L ≤ RM`, a fine gauge field `U`
whose plaquettes with corners in `Ω_i` are at most `α (a₀/a_i)²` for every `i ≤ n`,
`0 ≤ α ≤ c₂` (`regAvgSmallConst`), and a coordinate setting `σ` of radius `r₀(r_G/(16L))` whose
coarse bonds are `𝖼(𝒪)` and whose reference configuration is upstream's `V^{(n)} = M^n(U)`, at
every current `𝐉`, our form of the unit lattice of the step at `(U, 𝐉)`, at two functions on
`𝖻(𝒪)` (forms of upstream's `T^{(n)}` vanishing off `𝖻(𝒪)`, read on the unit lattice of
`T^{(n+1)}`), is the symmetrisation of upstream's `unitBil` of the torus at the pair `(U, 𝐉)` and
`σ`.  The operators of the pair are upstream's
(`stepData_pair_agreesWithHolomorphic_of_hasSmallPlaquettes`); the current is not read. -/
theorem unitForm_stepData_cast_eq_unitBil_of_hasSmallPlaquettes (hG : G.LieInput)
    (hRM : 2 * S.L ≤ R * S.L ^ e) (hα : 0 ≤ α) (hc : α ≤ regAvgSmallConst G r S.L)
    (hU : ∀ i ≤ n, D.HasSmallPlaquettes i U α) (hn : n + 1 ≤ S.k)
    {σ : CoordSetting G (r0 (hS D.toSeqDom) (avgHoloRadius r D.toSeqDom.L)) (hS D.toSeqDom)
      D.toSeqDom.mT D.toSeqDom.k n}
    (hcset : ∀ c, c ∈ σ.cset ↔ c ∈ cO D.toSeqDom n)
    (hVref : σ.Vref = averaged D.toSeqDom (U.toConfig.cast D.size_eq_N0) n) (J : Form1 N S.size)
    {X X' : Form1 N (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n)}
    (hX : ∀ b ∉ bO D.toSeqDom n, X b.1 b.2 = 0) (hX' : ∀ b ∉ bO D.toSeqDom n, X' b.1 b.2 = 0) :
    unitForm hG (D.stepData r n hn U.toConfig J)
        (Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn) X)
        (Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn) X') =
      (2 : ℂ)⁻¹ * (unitBil hG D.toSeqDom n Set.univ (U.toConfig.cast (D.size_eq_N0_oldSeq n))
          (Form1.cast (D.size_eq_N0_oldSeq n) J) σ X X' +
        unitBil hG D.toSeqDom n Set.univ (U.toConfig.cast (D.size_eq_N0_oldSeq n))
          (Form1.cast (D.size_eq_N0_oldSeq n) J) σ X' X) :=
  have hagree := D.stepData_pair_agreesWithHolomorphic_of_hasSmallPlaquettes hr hRM hα hc hU hn J
  D.unitForm_stepData_cast_eq_unitBil hG (hagree.blockOperator_torus hG rfl rfl).symm
    (hagree.H1_torus hG rfl rfl).symm
    (D.isUnitFormSetting_of_hasSmallPlaquettes hr hRM hα hc (hU n le_rfl) hn σ hcset hVref) hX hX'

/-- **`eq:unit-form` at a field with small plaquettes: our form of the unit lattice of a step is
upstream's `unitForm` on the diagonal** (Core, `def:unit-form`, `eq:unit-form`), on the functions
on `𝖻(𝒪)`, at every current, under the hypotheses of
`unitForm_stepData_cast_eq_unitBil_of_hasSmallPlaquettes`. -/
theorem unitForm_stepData_cast_eq_unitForm_of_hasSmallPlaquettes (hG : G.LieInput)
    (hRM : 2 * S.L ≤ R * S.L ^ e) (hα : 0 ≤ α) (hc : α ≤ regAvgSmallConst G r S.L)
    (hU : ∀ i ≤ n, D.HasSmallPlaquettes i U α) (hn : n + 1 ≤ S.k)
    {σ : CoordSetting G (r0 (hS D.toSeqDom) (avgHoloRadius r D.toSeqDom.L)) (hS D.toSeqDom)
      D.toSeqDom.mT D.toSeqDom.k n}
    (hcset : ∀ c, c ∈ σ.cset ↔ c ∈ cO D.toSeqDom n)
    (hVref : σ.Vref = averaged D.toSeqDom (U.toConfig.cast D.size_eq_N0) n) (J : Form1 N S.size)
    {X : Form1 N (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n)}
    (hX : ∀ b ∉ bO D.toSeqDom n, X b.1 b.2 = 0) :
    unitForm hG (D.stepData r n hn U.toConfig J)
        (Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn) X)
        (Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn) X) =
      RetainedUnit.unitForm hG D.toSeqDom n Set.univ (U.toConfig.cast (D.size_eq_N0_oldSeq n))
        (Form1.cast (D.size_eq_N0_oldSeq n) J) σ X :=
  have hagree := D.stepData_pair_agreesWithHolomorphic_of_hasSmallPlaquettes hr hRM hα hc hU hn J
  D.unitForm_stepData_cast_eq_unitForm hG (hagree.blockOperator_torus hG rfl rfl).symm
    (hagree.H1_torus hG rfl rfl).symm
    (D.isUnitFormSetting_of_hasSmallPlaquettes hr hRM hα hc (hU n le_rfl) hn σ hcset hVref) hX

/-- **At a field of `𝔘(α)` our form of the unit lattice of a step is the symmetrisation of
upstream's `unitBil`** (Core, `def:unit-form`, `eq:unit-form`, `def:regular-fields`(i)): the case
of `unitForm_stepData_cast_eq_unitBil_of_hasSmallPlaquettes` at a gauge field of the torus in
`𝔘(α)` (`HasSmallPlaquettes.of_restrict_mem_regularFields_univ`). -/
theorem unitForm_stepData_cast_eq_unitBil_of_mem_regularFields (hG : G.LieInput)
    (hRM : 2 * S.L ≤ R * S.L ^ e) (hα : 0 ≤ α) (hc : α ≤ regAvgSmallConst G r S.L)
    (hU : SupportField.restrict Finset.univ U ∈ regularFields D Finset.univ hG α)
    (hn : n + 1 ≤ S.k)
    {σ : CoordSetting G (r0 (hS D.toSeqDom) (avgHoloRadius r D.toSeqDom.L)) (hS D.toSeqDom)
      D.toSeqDom.mT D.toSeqDom.k n}
    (hcset : ∀ c, c ∈ σ.cset ↔ c ∈ cO D.toSeqDom n)
    (hVref : σ.Vref = averaged D.toSeqDom (U.toConfig.cast D.size_eq_N0) n) (J : Form1 N S.size)
    {X X' : Form1 N (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n)}
    (hX : ∀ b ∉ bO D.toSeqDom n, X b.1 b.2 = 0) (hX' : ∀ b ∉ bO D.toSeqDom n, X' b.1 b.2 = 0) :
    unitForm hG (D.stepData r n hn U.toConfig J)
        (Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn) X)
        (Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn) X') =
      (2 : ℂ)⁻¹ * (unitBil hG D.toSeqDom n Set.univ (U.toConfig.cast (D.size_eq_N0_oldSeq n))
          (Form1.cast (D.size_eq_N0_oldSeq n) J) σ X X' +
        unitBil hG D.toSeqDom n Set.univ (U.toConfig.cast (D.size_eq_N0_oldSeq n))
          (Form1.cast (D.size_eq_N0_oldSeq n) J) σ X' X) :=
  D.unitForm_stepData_cast_eq_unitBil_of_hasSmallPlaquettes hr hG hRM hα hc
    (fun _ hi ↦ .of_restrict_mem_regularFields_univ hG hα hU (by omega)) hn hcset hVref J hX hX'

/-- **`eq:unit-form` at a field of `𝔘(α)`: our form of the unit lattice of a step is upstream's
`unitForm` on the diagonal** (Core, `def:unit-form`, `eq:unit-form`), the case of
`unitForm_stepData_cast_eq_unitForm_of_hasSmallPlaquettes` at a gauge field of the torus in
`𝔘(α)`. -/
theorem unitForm_stepData_cast_eq_unitForm_of_mem_regularFields (hG : G.LieInput)
    (hRM : 2 * S.L ≤ R * S.L ^ e) (hα : 0 ≤ α) (hc : α ≤ regAvgSmallConst G r S.L)
    (hU : SupportField.restrict Finset.univ U ∈ regularFields D Finset.univ hG α)
    (hn : n + 1 ≤ S.k)
    {σ : CoordSetting G (r0 (hS D.toSeqDom) (avgHoloRadius r D.toSeqDom.L)) (hS D.toSeqDom)
      D.toSeqDom.mT D.toSeqDom.k n}
    (hcset : ∀ c, c ∈ σ.cset ↔ c ∈ cO D.toSeqDom n)
    (hVref : σ.Vref = averaged D.toSeqDom (U.toConfig.cast D.size_eq_N0) n) (J : Form1 N S.size)
    {X : Form1 N (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n)}
    (hX : ∀ b ∉ bO D.toSeqDom n, X b.1 b.2 = 0) :
    unitForm hG (D.stepData r n hn U.toConfig J)
        (Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn) X)
        (Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn) X) =
      RetainedUnit.unitForm hG D.toSeqDom n Set.univ (U.toConfig.cast (D.size_eq_N0_oldSeq n))
        (Form1.cast (D.size_eq_N0_oldSeq n) J) σ X :=
  D.unitForm_stepData_cast_eq_unitForm_of_hasSmallPlaquettes hr hG hRM hα hc
    (fun _ hi ↦ .of_restrict_mem_regularFields_univ hG hα hU (by omega)) hn hcset hVref J hX

end Field

/-! ### The averages at the background of a step, up to the scale `n + 1` -/

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} [NeZero R]
  {hG : G.LieInput} {a₀v a₁v B₃ ε₁ : ℝ} {Mc n : ℕ} {V : Data G S}

/-- **At the background of a step the averages agree on the cone below a union of cells of
`T^{(n+1)}` inside `Ω_n`** (Core, `lem:average-domain`(i) with `prop:regular-averages`(ii), up to
the scale `n + 1`): in the setting of a step with `L ≤ M_c`, `0 ≤ B_3`,
`ε₁ ≤ a^v_1` and `B_3 ε₁ ≤ c₂` (`regAvgSmallConst`), for every transport rule and every union
`W ⊆ Ω_n` of cells of `T^{(n+1)}`, the sets `centresIn W l` form a cone of agreement up to `n + 1`
of the iterated averages of the background `U_{n+1}` with the logarithm on the ball (the Core's
`M`) and of upstream's holomorphic iterated averages.  The plaquettes of the background on `Ω_n`
are at most `B_3 ε₁ (a₀/a_n)²` (`IsStepSetting.hasSmallPlaquettes_stepBackgroundField`), and this
is `HasSmallPlaquettes.agreeCone_centresIn` at the background. -/
theorem IsStepSetting.agreeCone_stepBackground
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hB₃ : 0 ≤ B₃)
    (hε₁ : ε₁ ≤ a₁v) (hc : B₃ * ε₁ ≤ regAvgSmallConst G r S.L) (𝔱 : TransportRule G S)
    (hn : n + 1 ≤ S.k) {W : Finset (Site S.size)} (hW : (S.cells (n + 1) hn).IsUnion W)
    (hWΩ : W ⊆ D.Ω n) :
    AgreeCone S.blockRadius S.mT S.k (Average.InBall r) (fun _ ↦ True) Average.logU
      (fun W ↦ LogM (W : Mat)) ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast S.size_eq_nn) (n + 1)
      (S.centresIn W) :=
  (hset.hasSmallPlaquettes_stepBackgroundField hLMc hB₃ hε₁ 𝔱 (by omega)).agreeCone_centresIn
    hr (mul_nonneg hB₃ hset.nonneg) hc hn hW hWΩ

/-! ### Upstream's setting of a step -/

/-- **Upstream's setting of a step is a coordinate setting of our data of the step** (Core,
`def:coordinate-setting`, `def:unit-form`, `prop:unit-linearising`(iv)): in the
setting of a step with `L ≤ M_c`, `0 ≤ B_3`, `ε₁ ≤ a^v_1` and `B_3 ε₁ ≤ c₂`, for every
transport rule, a coordinate setting `σ` of radius `r₀(r_G/(16L))` whose coarse bonds are `𝖼(𝒪)`
and whose reference configuration is upstream's `V^{(n)} = M^n(U_{n+1})` (`averaged`, the
holomorphic averages), as in `RetainedUnit.retained_unit_linearising_step`, is a coordinate
setting of the data of the step at the background (`CoordSetting.IsUnitFormSetting`): there the
holomorphic `V^{(n)}` is the Core's on the blocks which the form reads
(`DomainSeq.Mpow_eq_averaged_of_inBc`, `DomainSeq.Mpow_eq_averaged_of_bm`), and the radius gives
the rest (`IsUnitFormSetting.of_r0`); it is the case of
`DomainSeq.isUnitFormSetting_of_hasSmallPlaquettes` at the background. -/
theorem IsStepSetting.isUnitFormSetting
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hB₃ : 0 ≤ B₃)
    (hε₁ : ε₁ ≤ a₁v) (hc : B₃ * ε₁ ≤ regAvgSmallConst G r S.L) (𝔱 : TransportRule G S)
    (hn : n + 1 ≤ S.k)
    (σ : CoordSetting G (r0 (hS D.toSeqDom) (avgHoloRadius r D.toSeqDom.L)) (hS D.toSeqDom)
      D.toSeqDom.mT D.toSeqDom.k n)
    (hcset : ∀ c, c ∈ σ.cset ↔ c ∈ cO D.toSeqDom n)
    (hVref : σ.Vref =
      averaged D.toSeqDom ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast D.size_eq_N0) n) :
    σ.IsUnitFormSetting hn r
      ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast (D.size_eq_N0_oldSeq n))
      ((D.stepCoordinateSets n hn).cast D.toSeqDom_L.symm (D.cellNum_eq_nn hn)) :=
  D.isUnitFormSetting_of_hasSmallPlaquettes hr (hset.two_mul_L_le hLMc)
    (mul_nonneg hB₃ hset.nonneg) hc
    (hset.hasSmallPlaquettes_stepBackgroundField hLMc hB₃ hε₁ 𝔱 (by omega)) hn σ hcset hVref

/-! ### The form of the unit lattice of a step at the background -/

/-- **At the background of a step, upstream's settings of the step are settings of our data, the
general form** (Core, `def:unit-form`, `def:coordinate-setting`, `prop:unit-linearising`(iv),
`lem:average-domain`(i)): there is a number `α > 0`, depending on `L`, `G` and
`r` only, such that in the setting of a step with `L ≤ M_c`, `0 ≤ B_3`, data regular with a
constant `ε₁ ≤ a^v_1` and `2 B_3 ε₁ ≤ α`, for every transport rule, every coordinate setting `σ`
of radius `r₀(r_G/(16L))` with the coarse bonds `𝖼(𝒪)` and upstream's reference configuration
`V^{(n)} = M^n(U_{n+1})` is a coordinate setting of the data of the step
(`IsStepSetting.isUnitFormSetting`).  The number is `α = meanTransportConst G r L`. -/
theorem isUnitFormSetting_stepBackground_of_le
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∀ᶠ p : StepPoint G in StepPoint.smallRegularSteps hr hG L,
      ∀ σ : CoordSetting G (r0 (hS p.seqDom) (avgHoloRadius r p.seqDom.L))
          (hS p.seqDom) p.seqDom.mT p.seqDom.k p.n,
        (∀ c, c ∈ σ.cset ↔ c ∈ cO p.seqDom p.n) →
        σ.Vref = averaged p.seqDom ((p.background hr hG).cast p.D.size_eq_N0) p.n →
        σ.IsUnitFormSetting p.succ_le_k r ((p.background hr hG).cast (p.D.size_eq_N0_oldSeq p.n))
          ((p.D.stepCoordinateSets p.n p.succ_le_k).cast p.D.toSeqDom_L.symm
            (p.D.cellNum_eq_nn p.succ_le_k)) := by
  rw [StepPoint.eventually_smallRegularSteps_iff]
  by_cases hL : 0 < L
  swap
  · exact ⟨1, one_pos, fun p hSL ↦ absurd (hSL ▸ p.S.L_pos) hL⟩
  refine ⟨meanTransportConst G r L, meanTransportConst_pos G hr.pos hL,
    fun p hSL Mc hset hLMc hB₃ hε₁ hα σ hcset hVref ↦ ?_⟩
  subst hSL
  exact hset.isUnitFormSetting hLMc hB₃ hε₁
    (le_regAvgSmallConst_of_two_mul_le (by linarith)) p.𝔱 p.succ_le_k σ hcset hVref

/-- **At the background of a step, upstream's settings of the step are settings of our data**
(Core, `def:unit-form`, `def:coordinate-setting`, `prop:unit-linearising`(iv),
`lem:average-domain`(i)): there is a number `α > 0`, depending on `L`, `G` and
`r` only, such that in the setting of a step with `L ≤ M_c`, `1 ≤ B_3` and `2 B_3 a^v_1 ≤ α`, for
every transport rule, every coordinate setting `σ` of radius `r₀(r_G/(16L))` with the coarse bonds
`𝖼(𝒪)` and upstream's reference configuration `V^{(n)} = M^n(U_{n+1})` is a coordinate setting of
the data of the step.  This is the case `ε₁ ≤ a^v_1` (`IsStepSetting.le_a₁v_of_one_le`) of
`isUnitFormSetting_stepBackground_of_le`. -/
theorem isUnitFormSetting_stepBackground
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∀ᶠ p : StepPoint G in StepPoint.smallSteps hr hG L,
      ∀ σ : CoordSetting G (r0 (hS p.seqDom) (avgHoloRadius r p.seqDom.L))
          (hS p.seqDom) p.seqDom.mT p.seqDom.k p.n,
        (∀ c, c ∈ σ.cset ↔ c ∈ cO p.seqDom p.n) →
        σ.Vref = averaged p.seqDom ((p.background hr hG).cast p.D.size_eq_N0) p.n →
        σ.IsUnitFormSetting p.succ_le_k r ((p.background hr hG).cast (p.D.size_eq_N0_oldSeq p.n))
          ((p.D.stepCoordinateSets p.n p.succ_le_k).cast p.D.toSeqDom_L.symm
            (p.D.cellNum_eq_nn p.succ_le_k)) :=
  (isUnitFormSetting_stepBackground_of_le hr hG L).filter_mono
    StepPoint.smallSteps_le_smallRegularSteps

/-- **At the background of a step, upstream's settings of the step are settings of our data, and
the operators of the pair are upstream's** (Core, `def:unit-form`, `def:coordinate-setting`,
`prop:unit-linearising`(iv), `lem:average-domain`(i)): there is a number
`α > 0`, depending on `L`, `G` and `r` only, such that in the setting of a step with `L ≤ M_c`,
`1 ≤ B_3` and `2 B_3 a^v_1 ≤ α`, for every transport rule, the averages of the pair of the old
sequence at the background agree with upstream's holomorphic ones on the cones of the layers
(`stepBackgroundData_pair_agreesWithHolomorphic`), and every coordinate setting `σ` of radius
`r₀(r_G/(16L))` with the coarse bonds `𝖼(𝒪)` and upstream's reference configuration
`V^{(n)} = M^n(U_{n+1})` is a coordinate setting of the data of the step
(`isUnitFormSetting_stepBackground`). -/
theorem stepBackground_agrees_and_isUnitFormSetting
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∀ᶠ p : StepPoint G in StepPoint.smallSteps hr hG L,
      (p.backgroundData hr hG).pair.AgreesWithHolomorphic ∧
      ∀ σ : CoordSetting G (r0 (hS p.seqDom) (avgHoloRadius r p.seqDom.L))
          (hS p.seqDom) p.seqDom.mT p.seqDom.k p.n,
        (∀ c, c ∈ σ.cset ↔ c ∈ cO p.seqDom p.n) →
        σ.Vref = averaged p.seqDom ((p.background hr hG).cast p.D.size_eq_N0) p.n →
        σ.IsUnitFormSetting p.succ_le_k r ((p.background hr hG).cast (p.D.size_eq_N0_oldSeq p.n))
          ((p.D.stepCoordinateSets p.n p.succ_le_k).cast p.D.toSeqDom_L.symm
            (p.D.cellNum_eq_nn p.succ_le_k)) :=
  (stepBackgroundData_pair_agreesWithHolomorphic hr hG L).and
    (isUnitFormSetting_stepBackground hr hG L)

/-- **At the background of a step our form of the unit lattice is the symmetrisation of upstream's
`unitBil`** (Core, `def:unit-form`, `eq:unit-form`, `prop:unit-linearising`(iv)): there is a number
`α > 0`, depending on `L`, `G` and `r` only, such that in the setting of a step with `L ≤ M_c`, `1 ≤
B_3` and `2 B_3 a^v_1 ≤ α`, for every transport rule and every coordinate setting `σ` of radius
`r₀(r_G/(16L))` with the coarse bonds `𝖼(𝒪)` and upstream's reference configuration `V^{(n)} =
M^n(U_{n+1})` (the settings of `RetainedUnit.retained_unit_linearising_step`), our form of the unit
lattice of the step at the background, at two functions on `𝖻(𝒪)` (forms of upstream's `T^{(n)}`
vanishing off `𝖻(𝒪)`, read on the unit lattice of `T^{(n+1)}`), is the symmetrisation of upstream's
`unitBil` of the torus at the background pair `(U_{n+1}, J(U_{n+1}))` and `σ`. -/
theorem unitForm_stepBackgroundData_eq_unitBil
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∀ᶠ p : StepPoint G in StepPoint.smallSteps hr hG L,
      ∀ σ : CoordSetting G (r0 (hS p.seqDom) (avgHoloRadius r p.seqDom.L))
          (hS p.seqDom) p.seqDom.mT p.seqDom.k p.n,
        (∀ c, c ∈ σ.cset ↔ c ∈ cO p.seqDom p.n) →
        σ.Vref = averaged p.seqDom ((p.background hr hG).cast p.D.size_eq_N0) p.n →
        ∀ X X' : Form1 N (nn (hS p.seqDom) p.seqDom.mT p.seqDom.k p.n),
          (∀ b ∉ bO p.seqDom p.n, X b.1 b.2 = 0) →
          (∀ b ∉ bO p.seqDom p.n, X' b.1 b.2 = 0) →
          unitForm hG (p.backgroundData hr hG)
              (Form1.cast (p.D.nn_toSeqDom_eq_L_mul_cellNum p.succ_le_k) X)
              (Form1.cast (p.D.nn_toSeqDom_eq_L_mul_cellNum p.succ_le_k) X') =
            (2 : ℂ)⁻¹ *
              (unitBil hG p.seqDom p.n Set.univ
                  ((p.background hr hG).cast (p.D.size_eq_N0_oldSeq p.n))
                  (Form1.cast (p.D.size_eq_N0_oldSeq p.n) (p.current hr hG)) σ X X' +
                unitBil hG p.seqDom p.n Set.univ
                  ((p.background hr hG).cast (p.D.size_eq_N0_oldSeq p.n))
                  (Form1.cast (p.D.size_eq_N0_oldSeq p.n) (p.current hr hG)) σ X' X) :=
  (StepPoint.eventually_mem_regularFields_stepBackgroundField.filter_mono
    StepPoint.smallSteps_le_smallRegularSteps).mono
    fun p ⟨hRM, hα, hc, hU⟩ σ hcset hVref _ _ hX hX' ↦ by
      rw [p.backgroundData_eq hr hG]
      exact p.D.unitForm_stepData_cast_eq_unitBil_of_mem_regularFields hr hG hRM hα hc hU
        p.succ_le_k hcset hVref _ hX hX'

/-- **`eq:unit-form` at the background of a step: our form of the unit lattice is upstream's
`unitForm` on the diagonal** (Core, `def:unit-form`, `eq:unit-form`), at the settings of
`RetainedUnit.retained_unit_linearising_step`, on the functions on `𝖻(𝒪)`, under the hypotheses of
`unitForm_stepBackgroundData_eq_unitBil`.  Upstream's statements about `RetainedUnit.unitForm` at
such a setting are so statements about our form of the step. -/
theorem unitForm_stepBackgroundData_eq_unitForm
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∀ᶠ p : StepPoint G in StepPoint.smallSteps hr hG L,
      ∀ σ : CoordSetting G (r0 (hS p.seqDom) (avgHoloRadius r p.seqDom.L))
          (hS p.seqDom) p.seqDom.mT p.seqDom.k p.n,
        (∀ c, c ∈ σ.cset ↔ c ∈ cO p.seqDom p.n) →
        σ.Vref = averaged p.seqDom ((p.background hr hG).cast p.D.size_eq_N0) p.n →
        ∀ X : Form1 N (nn (hS p.seqDom) p.seqDom.mT p.seqDom.k p.n),
          (∀ b ∉ bO p.seqDom p.n, X b.1 b.2 = 0) →
          unitForm hG (p.backgroundData hr hG)
              (Form1.cast (p.D.nn_toSeqDom_eq_L_mul_cellNum p.succ_le_k) X)
              (Form1.cast (p.D.nn_toSeqDom_eq_L_mul_cellNum p.succ_le_k) X) =
            RetainedUnit.unitForm hG p.seqDom p.n Set.univ
              ((p.background hr hG).cast (p.D.size_eq_N0_oldSeq p.n))
              (Form1.cast (p.D.size_eq_N0_oldSeq p.n) (p.current hr hG)) σ X :=
  (StepPoint.eventually_mem_regularFields_stepBackgroundField.filter_mono
    StepPoint.smallSteps_le_smallRegularSteps).mono
    fun p ⟨hRM, hα, hc, hU⟩ σ hcset hVref _ hX ↦ by
      rw [p.backgroundData_eq hr hG]
      exact p.D.unitForm_stepData_cast_eq_unitForm_of_mem_regularFields hr hG hRM hα hc hU
        p.succ_le_k hcset hVref _ hX

end DomainSeq

end WilsonLoop

/-! ### The settings of the step at a field: the identifications -/

namespace RetainedUnit.CoordSetting.IsStepAt

open WilsonLoop MultiscaleAverages SequenceAverages

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} [NeZero R] {n : ℕ} {U : GField G S.size}
  {α : ℝ} {σ : CoordSetting G (r0 (hS D.toSeqDom) (avgHoloRadius r D.toSeqDom.L)) (hS D.toSeqDom)
    D.toSeqDom.mT D.toSeqDom.k n}

/-- **The setting of the step at a field with small plaquettes on `Ω_n` is a coordinate setting of
our data of the step** (Core, `def:coordinate-setting`, `def:unit-form`,
`prop:unit-linearising`(iv)): for a sequence of domains with `2L ≤ RM` and a fine gauge field `U`
whose plaquettes with corners in `Ω_n` are at most `α (a₀/a_n)²`, `0 ≤ α ≤ c₂`, the setting of the
step at `U` of radius `r₀(r_G/(16L))` is a coordinate setting of the data of the step at `U`, at
every current (`DomainSeq.isUnitFormSetting_of_hasSmallPlaquettes`). -/
theorem isUnitFormSetting (hσ : σ.IsStepAt D.toSeqDom (U.toConfig.cast D.size_eq_N0))
    (hr : G.IsLogRadius r) (hRM : 2 * S.L ≤ R * S.L ^ e) (hα : 0 ≤ α)
    (hc : α ≤ regAvgSmallConst G r S.L) (hU : D.HasSmallPlaquettes n U α) (hn : n + 1 ≤ S.k) :
    σ.IsUnitFormSetting hn r (U.toConfig.cast (D.size_eq_N0_oldSeq n))
      ((D.stepCoordinateSets n hn).cast D.toSeqDom_L.symm (D.cellNum_eq_nn hn)) :=
  D.isUnitFormSetting_of_hasSmallPlaquettes hr hRM hα hc hU hn σ hσ.mem_cset_iff hσ.Vref_eq

/-- **Our `Q̃` of a step is `σ.Qt` at the setting of the step** (Core, `def:unit-average`(i),
`def:unit-form`): under the hypotheses of `IsStepAt.isUnitFormSetting`, at every current `𝐉` and
every bond `c` of `𝖼(𝒪)`, `(Q̃ X)(c)` of the average `V^{(n)}` of our data of the step at `(U, 𝐉)`,
at a form `X` of upstream's `T^{(n)}` read on the unit lattice of `T^{(n+1)}`, is `σ.Qt X` at `c`
read on upstream's lattice of the level `n + 1` (`DomainSeq.unitQ_stepData_cast_eq_Qt`). -/
theorem unitQ_stepData_eq_Qt (hσ : σ.IsStepAt D.toSeqDom (U.toConfig.cast D.size_eq_N0))
    (hr : G.IsLogRadius r) (hRM : 2 * S.L ≤ R * S.L ^ e) (hα : 0 ≤ α)
    (hc : α ≤ regAvgSmallConst G r S.L) (hU : D.HasSmallPlaquettes n U α) (hn : n + 1 ≤ S.k)
    (J : Form1 N S.size) (X : Form1 N (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n))
    {c : Fin 4 × Site (S.cellNum (n + 1))} (hcO : c ∈ (D.stepCoordinateSets n hn).coarse) :
    unitQ r S.L (D.stepData r n hn U.toConfig J).config
        (Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn) X) c.1 c.2 =
      σ.Qt X (c.1, c.2.cast (D.cellNum_eq_nn hn)) :=
  D.unitQ_stepData_cast_eq_Qt r J (hσ.isUnitFormSetting hr hRM hα hc hU hn) X hcO

/-- **Our form of the unit lattice of a step is the symmetrisation of upstream's `unitBil` at the
setting of the step** (Core, `def:unit-form`, `eq:unit-form`, `prop:unit-linearising`(iv)): for a
sequence of domains with `2L ≤ RM`, a fine gauge field `U` whose plaquettes with corners in `Ω_i`
are at most `α (a₀/a_i)²` for every `i ≤ n` (the plaquettes of `𝔘(α)`), `0 ≤ α ≤ c₂`, and the
setting `σ` of the step at `U` of radius `r₀(r_G/(16L))`, at every current `𝐉`, our form of the
unit lattice of the step at `(U, 𝐉)`, at two functions on `𝖻(𝒪)`, is the symmetrisation of
upstream's `unitBil` of the torus at `(U, 𝐉)` and `σ`
(`DomainSeq.unitForm_stepData_cast_eq_unitBil_of_hasSmallPlaquettes`). -/
theorem unitForm_stepData_eq_unitBil (hσ : σ.IsStepAt D.toSeqDom (U.toConfig.cast D.size_eq_N0))
    (hr : G.IsLogRadius r) (hG : G.LieInput) (hRM : 2 * S.L ≤ R * S.L ^ e) (hα : 0 ≤ α)
    (hc : α ≤ regAvgSmallConst G r S.L) (hU : ∀ i ≤ n, D.HasSmallPlaquettes i U α)
    (hn : n + 1 ≤ S.k) (J : Form1 N S.size)
    {X X' : Form1 N (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n)}
    (hX : ∀ b ∉ bO D.toSeqDom n, X b.1 b.2 = 0) (hX' : ∀ b ∉ bO D.toSeqDom n, X' b.1 b.2 = 0) :
    WilsonLoop.unitForm hG (D.stepData r n hn U.toConfig J)
        (Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn) X)
        (Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn) X') =
      (2 : ℂ)⁻¹ * (unitBil hG D.toSeqDom n Set.univ (U.toConfig.cast (D.size_eq_N0_oldSeq n))
          (Form1.cast (D.size_eq_N0_oldSeq n) J) σ X X' +
        unitBil hG D.toSeqDom n Set.univ (U.toConfig.cast (D.size_eq_N0_oldSeq n))
          (Form1.cast (D.size_eq_N0_oldSeq n) J) σ X' X) :=
  D.unitForm_stepData_cast_eq_unitBil_of_hasSmallPlaquettes hr hG hRM hα hc hU hn
    hσ.mem_cset_iff hσ.Vref_eq J hX hX'

/-- **`eq:unit-form`: our form of the unit lattice of a step is upstream's `unitForm` at the
setting of the step** (Core, `def:unit-form`, `eq:unit-form`), on the diagonal, on the functions
on `𝖻(𝒪)`, at every current, under the hypotheses of `IsStepAt.unitForm_stepData_eq_unitBil`
(`DomainSeq.unitForm_stepData_cast_eq_unitForm_of_hasSmallPlaquettes`).  Upstream's statements
about `RetainedUnit.unitForm` at the settings of its step are so statements about our form at
every field with the plaquettes of `𝔘(α)`, in particular at every field of `𝔘(α)`. -/
theorem unitForm_stepData_eq_unitForm (hσ : σ.IsStepAt D.toSeqDom (U.toConfig.cast D.size_eq_N0))
    (hr : G.IsLogRadius r) (hG : G.LieInput) (hRM : 2 * S.L ≤ R * S.L ^ e) (hα : 0 ≤ α)
    (hc : α ≤ regAvgSmallConst G r S.L) (hU : ∀ i ≤ n, D.HasSmallPlaquettes i U α)
    (hn : n + 1 ≤ S.k) (J : Form1 N S.size)
    {X : Form1 N (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n)}
    (hX : ∀ b ∉ bO D.toSeqDom n, X b.1 b.2 = 0) :
    WilsonLoop.unitForm hG (D.stepData r n hn U.toConfig J)
        (Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn) X)
        (Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn) X) =
      RetainedUnit.unitForm hG D.toSeqDom n Set.univ (U.toConfig.cast (D.size_eq_N0_oldSeq n))
        (Form1.cast (D.size_eq_N0_oldSeq n) J) σ X :=
  D.unitForm_stepData_cast_eq_unitForm_of_hasSmallPlaquettes hr hG hRM hα hc hU hn
    hσ.mem_cset_iff hσ.Vref_eq J hX

variable (hG : G.LieInput) {Λ : Set (Tor (Lattices.ellT D.toSeqDom.L D.toSeqDom.mT))}

/-- **Upstream's `Γ_R` at the setting of the step at a field is the matrix of our `Γ`** (Core,
`def:unit-form`(ii)-(iii)): at a field with small plaquettes on every `Ω_i`, `i ≤ n`, at every
current `𝐉` and on every `Λ`, upstream's real matrix `GamR` of the step is the matrix, in
upstream's orthonormal coordinates of `𝖻^*(Λ)`, of `Γ_T = C^* Δ^{(n)} C` of our data of the step,
transported to upstream's lattice, on `T = 𝖻^*(Λ)` (`PairConcrete.Data.AgreesWithHolomorphic`: the
averages of the pair are the holomorphic ones). -/
theorem GamR_eq_toMatrix'_unitGamma
    (hσ : σ.IsStepAt D.toSeqDom (U.toConfig.cast D.size_eq_N0)) (hr : G.IsLogRadius r)
    (hRM : 2 * S.L ≤ R * S.L ^ e) (hα : 0 ≤ α) (hc : α ≤ regAvgSmallConst G r S.L)
    (hU : ∀ i ≤ n, D.HasSmallPlaquettes i U α) (hn : n + 1 ≤ S.k) (J : Form1 N S.size) :
    GamR hG D.toSeqDom n Set.univ (U.toConfig.cast (D.size_eq_N0_oldSeq n))
        (Form1.cast (D.size_eq_N0_oldSeq n) J) σ Λ =
      LinearMap.toMatrix' ((unitCoords hG D.toSeqDom n hn σ Λ).toLinearMap ∘ₗ
        unitGamma hG ((D.stepData r n hn U.toConfig J).cast D.toSeqDom_L.symm (D.cellNum_eq_nn hn))
          (bStarLUnit D.toSeqDom n hn σ Λ) ∘ₗ
          (unitCoords hG D.toSeqDom n hn σ Λ).symm.toLinearMap) := by
  have hagree := D.stepData_pair_agreesWithHolomorphic_of_hasSmallPlaquettes hr hRM hα hc hU hn J
  rw [D.stepData_cast]
  exact RetainedUnit.GamR_eq_toMatrix'_unitGamma (hagree.blockOperator_torus hG rfl rfl).symm
    (hagree.H1_torus hG rfl rfl).symm (hσ.isUnitFormSetting hr hRM hα hc (hU n le_rfl) hn)
    (mem_bO_of_mem_bStarL_of_bset fun b hb ↦ (hσ.mem_bset_iff b).1 hb)

/-- **The inverse of upstream's `Γ_R` at the setting of the step at a field is the matrix of our
covariance** (Core, `def:unit-form`(iii), `lem:kernel-inverse`): under the hypotheses of
`GamR_eq_toMatrix'_unitGamma`, `GamR⁻¹` is the matrix of `C^{(n)} = Γ_T⁻¹` of our data of the
step, transported (`RetainedUnit.toMatrix'_unitCovariance_eq_inv`). -/
theorem toMatrix'_unitCovariance_eq_inv_GamR
    (hσ : σ.IsStepAt D.toSeqDom (U.toConfig.cast D.size_eq_N0)) (hr : G.IsLogRadius r)
    (hRM : 2 * S.L ≤ R * S.L ^ e) (hα : 0 ≤ α) (hc : α ≤ regAvgSmallConst G r S.L)
    (hU : ∀ i ≤ n, D.HasSmallPlaquettes i U α) (hn : n + 1 ≤ S.k) (J : Form1 N S.size) :
    LinearMap.toMatrix' ((unitCoords hG D.toSeqDom n hn σ Λ).toLinearMap ∘ₗ
        unitCovariance hG
          ((D.stepData r n hn U.toConfig J).cast D.toSeqDom_L.symm (D.cellNum_eq_nn hn))
          (bStarLUnit D.toSeqDom n hn σ Λ) ∘ₗ
          (unitCoords hG D.toSeqDom n hn σ Λ).symm.toLinearMap) =
      (GamR hG D.toSeqDom n Set.univ (U.toConfig.cast (D.size_eq_N0_oldSeq n))
        (Form1.cast (D.size_eq_N0_oldSeq n) J) σ Λ)⁻¹ := by
  exact (toMatrix'_unitCovariance_eq_inv _).trans
    (congrArg (·⁻¹) (hσ.GamR_eq_toMatrix'_unitGamma hG hr hRM hα hc hU hn J).symm)

end RetainedUnit.CoordSetting.IsStepAt

end CoreLean
