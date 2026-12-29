module

public import CoreLean.RetainedUnitForm
public import CoreLean.WilsonLoop.GaugeGroup.Logarithm

/-!
# The setting of the coordinates of a step at a field

Upstream's coordinate settings (`RetainedUnit.CoordSetting`, Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:coordinate-setting`) carry a radius `r₀` and data
(the transformations `u_c`, the forms `A_c`) which the objects of `def:unit-average` do not read:
`Q̃`, `C̃`, `C̃^{(2)}`, `q_c` read only the reference configuration `V^{ref}`, and the map `h` reads
in addition the coarse bonds `c'`.  This file records this, so that upstream's form of the unit
lattice (`RetainedUnit.unitForm`, `eq:unit-form`) and `σ.Qt` are the same at two settings with
the same coarse bonds and reference configuration, of any radii; and it names the setting of the
step at a field (`def:step-setting`, `prop:unit-linearising`(iv)), the conclusion of upstream's
`retained_unit_linearising_step_of_support`.

The file imports upstream's library only, so that the statements in upstream's terms which use the
setting of a step (`Core/UnitLatticeKernel.lean`) can be worked on inside it.

## Main definitions

* `CoreLean.RetainedUnit.CoordSetting.IsStepAt`: a coordinate setting is the setting of the step
  at a field `U` (the sets `𝖼(𝒪)`, `𝖻(𝒪)`, `σ.Vref = M^n(U)`, the data of `U` on `Γ_n`,
  `u_c(z_c) = V^{(n)}(γ_c)`).

## Main statements

* `CoreLean.RetainedUnit.CoordSetting.Qt_congr`, `Ct_congr`, `Ct2_congr`, `q_congr`, `qinv_congr`,
  `hmap_congr`: the objects of `def:unit-average` at two settings with the same reference
  configuration (and, for `h`, the same coarse bonds) are equal, whatever the radii.
* `CoreLean.RetainedUnit.unitForm_congr`: so is upstream's form of the unit lattice.
* `CoreLean.RetainedUnit.CoordSetting.IsStepAt.unitForm_eq`, `IsStepAt.Qt_eq`: at two settings of
  the step at the same field, of any radii, the form and `Q̃` are the same.
* `CoreLean.RetainedUnit.exists_isStepAt_of_regularField`: at every regular field with a small
  constant whose data are `G`-valued there is a setting of the step at the field, of every radius
  `r₀(r_M)`, `r_M > 0` (upstream's `retained_unit_linearising_step_of_support`).

## References

* Core, `def:step-setting`, `def:coordinate-setting`, `def:unit-average`, `def:unit-form`,
  `eq:unit-form`, `prop:unit-linearising`(iv).
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace RetainedUnit

open Lattices MultiscaleAverages SequenceAverages RetainedGauge

variable {N : ℕ}

/-! ### The objects of `def:unit-average` read only `V^{ref}` and `c'` -/

namespace CoordSetting

variable {G : GaugeGroup N} {h m k j : ℕ} {r₀ r₀' : ℝ} {σ : CoordSetting G r₀ h m k j}
  {σ' : CoordSetting G r₀' h m k j}

/-- `Q̃` of a setting reads only its reference configuration (Core, `def:unit-average`(i)). -/
theorem Qt_congr (hV : σ.Vref = σ'.Vref) : σ.Qt = σ'.Qt := by
  ext B c
  simp only [Qt, hV]

/-- `C̃` of a setting reads only its reference configuration. -/
theorem Ct_congr (hV : σ.Vref = σ'.Vref) : σ.Ct = σ'.Ct := by
  ext B c
  simp only [Ct, hV]

/-- `C̃^{(2)}` of a setting reads only its reference configuration. -/
theorem Ct2_congr (hV : σ.Vref = σ'.Vref) : σ.Ct2 = σ'.Ct2 := by
  ext B c
  simp only [Ct2, hV]

/-- `q_c` of a setting reads only its reference configuration. -/
theorem q_congr (hV : σ.Vref = σ'.Vref) : σ.q = σ'.q := by
  ext c
  simp only [q, hV]

/-- `(Lq_c)⁻¹` of a setting reads only its reference configuration. -/
theorem qinv_congr (hV : σ.Vref = σ'.Vref) : σ.qinv = σ'.qinv := by
  ext c
  simp only [qinv, q_congr hV]

/-- The map `h` of a setting (Core, `def:unit-average`(ii)) reads only its coarse bonds and its
reference configuration. -/
theorem hmap_congr (hc : σ.cset = σ'.cset) (hV : σ.Vref = σ'.Vref) : σ.hmap = σ'.hmap := by
  ext D
  simp only [hmap, hc, qinv_congr hV]

end CoordSetting

/-- **Upstream's form of the unit lattice reads the setting only through its coarse bonds and its
reference configuration** (Core, `def:unit-form`, `eq:unit-form`): at two coordinate settings `σ`,
`σ'` of the order `n`, of possibly different radii, with `σ.cset = σ'.cset` and
`σ.Vref = σ'.Vref`, the forms `RetainedUnit.unitForm` are equal. -/
theorem unitForm_congr [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) (n : ℕ)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 (oldSeq S n)))
    (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) {rM rM' : ℝ}
    {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n}
    {σ' : CoordSetting G (r0 (hS S) rM') (hS S) S.mT S.k n} (hc : σ.cset = σ'.cset)
    (hV : σ.Vref = σ'.Vref) : unitForm hG S n ΩD U J σ = unitForm hG S n ΩD U J σ' := by
  ext B
  simp only [unitForm, hV, CoordSetting.hmap_congr hc hV, CoordSetting.Ct2_congr hV]

/-! ### The setting of the coordinates of a step at a field -/

/-- **The setting of the coordinates of a step at a field** (Core, `def:coordinate-setting`,
`def:step-setting`, `prop:unit-linearising`(iv) and its proof): a coordinate setting `σ` of the
order `n` of a sequence of domains `S` (upstream's `CoordSetting`, of any radius) is the setting
of the step at a gauge field `U` of the torus if its coarse and fine bonds are `𝖼(𝒪)` and `𝖻(𝒪)`,
its reference configuration is `V^{(n)} = M^n(U)` (upstream's holomorphic averages, `averaged`),
its fixed field is upstream's data of `U` on the bonds of the layer `Γ_n` (`layerData`), and
`u_c(z_c) = V^{(n)}(γ_c)` at its coarse bonds.

These are the clauses of the conclusion of upstream's
`retained_unit_linearising_step_of_support`, which provides such a setting at every regular
field with a small constant whose data take their values in `G`
(`exists_isStepAt_of_regularField`).  The predicate is a property of one coordinate setting at
one field; our `WilsonLoop.DomainSeq.IsStepSetting` is instead the setting of a whole step of the
Core (the data, the background `U_{n+1}`, the numbers).  The form `RetainedUnit.unitForm` and
`σ.Qt` read the setting only through `σ.cset` and `σ.Vref`, so they are the same at all the
settings of the step at `U` (`IsStepAt.unitForm_eq`, `IsStepAt.Qt_eq`). -/
structure CoordSetting.IsStepAt {G : GaugeGroup N} {r₀ : ℝ} (S : SeqDom) {n : ℕ}
    (U : Config N (SequenceAverages.N0 S)) (σ : CoordSetting G r₀ (hS S) S.mT S.k n) : Prop where
  /-- The coarse bonds are `𝖼(𝒪)`. -/
  mem_cset_iff : ∀ c, c ∈ σ.cset ↔ c ∈ cO S n
  /-- The fine bonds are `𝖻(𝒪)`. -/
  mem_bset_iff : ∀ b, b ∈ σ.bset ↔ b ∈ bO S n
  /-- The reference configuration is `V^{(n)} = M^n(U)`. -/
  Vref_eq : σ.Vref = averaged S U n
  /-- The fixed field is the data of `U` on the bonds of the layer `Γ_n`. -/
  fixed_eq : σ.fixed = layerConfig S (layerData S U) n
  /-- At the coarse bonds, `u_c(z_c) = V^{(n)}(γ_c)`. -/
  u_zc_eq : ∀ c ∈ σ.cset, σ.u c (zc (cm (hS S) S.mT S.k n c) c.1 (hS S)) =
    (averaged S U n).hol (LatticePaths.segZ c.1 (cm (hS S) S.mT S.k n c) (hS S))

namespace CoordSetting.IsStepAt

variable {G : GaugeGroup N} {S : SeqDom} {n : ℕ} {U : Config N (SequenceAverages.N0 S)}
  {r₀ r₀' : ℝ} {σ : CoordSetting G r₀ (hS S) S.mT S.k n} {σ' : CoordSetting G r₀' (hS S) S.mT S.k n}

/-- Two settings of the step at the same field have the same coarse bonds. -/
theorem cset_eq (hσ : σ.IsStepAt S U) (hσ' : σ'.IsStepAt S U) : σ.cset = σ'.cset :=
  Finset.ext fun c ↦ (hσ.mem_cset_iff c).trans (hσ'.mem_cset_iff c).symm

/-- Two settings of the step at the same field have the same reference configuration. -/
theorem Vref_eq_Vref (hσ : σ.IsStepAt S U) (hσ' : σ'.IsStepAt S U) : σ.Vref = σ'.Vref :=
  hσ.Vref_eq.trans hσ'.Vref_eq.symm

/-- **`Q̃` is the same at all the settings of the step at a field**, of any radii
(`CoordSetting.Qt_congr`). -/
theorem Qt_eq (hσ : σ.IsStepAt S U) (hσ' : σ'.IsStepAt S U) : σ.Qt = σ'.Qt :=
  CoordSetting.Qt_congr (hσ.Vref_eq_Vref hσ')

/-- **Upstream's form of the unit lattice is the same at all the settings of the step at a
field**, of any radii (`unitForm_congr`). -/
theorem unitForm_eq [NeZero N] (hG : G.LieInput) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U' : Config N (SequenceAverages.N0 (oldSeq S n)))
    (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) {rM rM' : ℝ}
    {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n}
    {σ' : CoordSetting G (r0 (hS S) rM') (hS S) S.mT S.k n} (hσ : σ.IsStepAt S U)
    (hσ' : σ'.IsStepAt S U) : unitForm hG S n ΩD U' J σ = unitForm hG S n ΩD U' J σ' :=
  unitForm_congr hG S n ΩD U' J (hσ.cset_eq hσ') (hσ.Vref_eq_Vref hσ')

end CoordSetting.IsStepAt

/-- **The setting of the step at a regular field** (Core, `prop:unit-linearising`(iv), the step;
`def:step-setting`, `def:coordinate-setting`): for a compact gauge group `G`, `h ≥ 1`
(`L = 2h + 1`) and `r_M > 0`, there is `α_ul > 0`, depending on `L`, `G` and `r_M`, with
`α_ul ≤ r₀²/(224√N L⁴)`, such that for every sequence of domains `S` of a step of the order `n`
with the scale factor `L` and the block size `M ≥ M_c ≥ L` (`IsStepSequence`), and every field `U`
regular with a constant `0 ≤ α₀`, `2α₀ ≤ α_ul`, whose data on the bonds of the layers take their
values in `G`, there is a setting of the coordinates of the step at `U` of the radius `r₀(r_M)`
(`CoordSetting.IsStepAt`).

This is upstream's `retained_unit_linearising_step_of_support` at the data `V = layerData U`,
its conclusion bundled. -/
theorem exists_isStepAt_of_regularField [NeZero N] (G : GaugeGroup N) [CompactSpace G.carrier]
    (hG : G.LieInput) (h : ℕ) (hh : 1 ≤ h) (rM : ℝ) (hrM : 0 < rM) :
    ∃ αul : ℝ, 0 < αul ∧ αul ≤ r0 h rM ^ 2 / (224 * Real.sqrt N * Lr h ^ 4) ∧
      ∀ S : SeqDom, hS S = h → ∀ {n Mc : ℕ}, IsStepSequence S n Mc → S.L ≤ Mc →
        ∀ (U : Config N (SequenceAverages.N0 S)) {α₀ : ℝ}, RegularField S hG U α₀ → 0 ≤ α₀ →
        2 * α₀ ≤ αul → (∀ c, layerData S U c ∈ G.carrier) →
        ∃ σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n, σ.IsStepAt S U := by
  obtain ⟨αul, hαul, hle, H⟩ :=
    retained_unit_linearising_step_of_support G G.isClosed_mats hG h hh rM hrM
  refine ⟨αul, hαul, hle, fun S hSh n Mc hstep hLMc U α₀ hU hα₀ h2α hV ↦ ?_⟩
  obtain ⟨σ, hc, hb, hVref, hfixed, hu⟩ := H S hSh hstep hLMc (W := Set.univ) (fun _ _ _ _ => Set.mem_univ _) U hU.1
    (RetainedSmallField.regularField_baseBounds S U hα₀ hU) hα₀ h2α _ hV rfl
  exact ⟨σ, hc, hb, hVref, hfixed, hu⟩

end RetainedUnit

end CoreLean
