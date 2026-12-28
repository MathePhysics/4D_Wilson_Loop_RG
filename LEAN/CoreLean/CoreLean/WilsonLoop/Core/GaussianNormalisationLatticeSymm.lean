module

public import CoreLean.WilsonLoop.Core.UnitFormTermsTransport
public import CoreLean.WilsonLoop.Core.TorusUnitDataLatticeSymm
public import CoreLean.WilsonLoop.Core.UnitDataDilation

/-!
# `Z^{(n)}` and the symmetries of `T^{(n+1)}`

The normalisation `Z = ∫ δ(L Q̃ B) exp[-½ ⟨B, Δ B⟩] dB` of [WL] `eq:gaussian-normalisation`
(`unitGaussianNormalisation`) is invariant under the symmetries of the block lattice.  For a
symmetry `h` of the block lattice, acting on the unit lattice as `k = h.scale L`
(`x ↦ O x + L t`), and data `d'` whose average is the pull-back `kV` of the average `V` of the
data `d`, the argument is that of the gauge invariance (`unitGaussianNormalisation_gauge`), with
the pull-back of the fields in the place of the adjoint action:

* the changes of variables `B ↦ k^*_V B` on the functions on the bonds of the unit lattice with
  values in `𝔤`, the weighted permutation with `-Ad_{V(k_* b)}⁻¹` at the reversed bonds (Core
  `def:grid-maps`(iii), `LatticeSymm.lieFormPullback`), and `μ ↦ h^*_{M V} μ` on the functions on
  the bonds of the block lattice, at the average `M(V)`, preserve the Lebesgue measures
  (`LatticeSymm.measurePreserving_lieFormPullback`);
* the constraint is covariant, `L Q̃(kV) k^*_V B = h^*_{M V} L Q̃(V) B`
  (`unitConstraint_lieFormPullback`, from `unitQ_pullback`, the derivative of `lem:average`(iv));
* the form is invariant when the complex form of `d'` is the pull-back of that of `d`
  (`unitFineForm_lieFormPullback`).

So `Z' = Z` (`unitGaussianNormalisation_eq_of_pullback`,
`LinearMap.constrainedGaussianIntegral_eq_of_equiv`).  On the torus, for a symmetry `h` of
`T^{(n+1)}` lifted to the fine lattice as `ĥ = (S.cells (n + 1)).liftSymm h` (the isometries
`x ↦ O x + L^{n+1} t` of the torus which preserve the grids), the data of the step at the pull-back
`ĥU`, `(ĥU)(b) = U(ĥb)`, have the average `k V^{(n)}(U)` (`config_torusUnitData_act`, Core
`lem:average`(iv); `Scales.cast_refineSymm_cells`: `T^{(n)}` is the unit lattice of `T^{(n+1)}`)
and their form is the pull-back of that at `U` (`unitForm_torusUnitData_act`), so that
`Z^{(n)}(ĥU) = Z^{(n)}(U)` (`gaussianNormalisation_latticeSymm`,
`Core/ZeroCouplingCovariance.lean`).  This is the step of the proof of Core
`prop:polarisation`(ii) at which the normalisation is moved.

## Main statements

* `CoreLean.WilsonLoop.unitConstraint_lieFormPullback`, `unitFineForm_lieFormPullback`,
  `unitGaussianNormalisation_eq_of_pullback`: the constraint is covariant, the form invariant, and
  `Z' = Z`.
* `CoreLean.WilsonLoop.unitForm_torusUnitData_act`: the form of the torus data is invariant, from
  the covariance of its terms (`Core/TorusUnitDataLatticeSymm.lean`,
  `Core/UnitMapsLatticeSymm.lean`): the averages of the pair are carried by the isometries
  (`Core/SignedPermSequenceAverages.lean`), and so is the compressed Hessian
  (`Core/HessianLatticeSymmStabilizer.lean`).

The covariance `Q̃(kV) k^*_V B = h^*_{M V} Q̃(V) B` of the linearised average (`unitQ_pullback`) is
in `Core/UnitMapsLatticeSymm.lean`, and the average of the torus data at `ĥU`
(`config_torusUnitData_act`, `Scales.cast_refineSymm_cells`) in
`Core/TorusUnitDataLatticeSymm.lean`.

## Implementation notes

* **The hypotheses.**  The statements take the radius `r` of the averages to be a logarithm radius
  of the group (`G.IsLogRadius r`), as the Core does (`def:average`, `lem:logarithm`): then the
  averages of a gauge field with values in `G` have their values in `G`
  (`Config.blockAverage_mem_of_isGField`), so that the weights `-Ad_{V(b)}⁻¹` of the changes of
  variables are isometries of `𝔤`, and the averages commute with the symmetries of the lattice
  (`fieldAverage_pullback_refineSymm`, `lem:average`(iv)).  This is the standing setting of the
  source (`G` compact and connected, `r = r_G`), in which `Z^{(n)}` is defined.
* **The regime.**  The covariance of the linearised average (`unitQ_pullback`) and of the form
  (`unitForm_torusUnitData_act`) is stated where the loops of the average lie strictly inside the
  ball of `def:average` (`Config.AvgLoopsLtIn`), through the covariance of the left side of
  `eq:unit-average` (`LatticeSymm.IsUnitAvgLogCovariant`, which holds at every configuration for
  the translations).  The source states these covariances at the real
  pairs only (`lem:permuted-grid-maps`, the remark after `def:grid-maps`), whose loops lie within
  `r_G/2` of `1` (`lem:average-domain`(i)): at a complex configuration the tests of the ball at a
  bond and at its reversal differ, and the derivatives at `V` read the complex configurations near
  `V`.
* **The sets.**  The fine and coarse bonds of `d'` are given as the pre-images of those of `d`
  (`LatticeSymm.lieFormPullback` takes two sets), not as the same sets: those of the torus data at
  `ĥU` and at `U` are equal (all the positive bonds, `fine_torusUnitData`,
  `coarse_torusUnitData`), but checking that by unfolding the data runs into the configurations.

## References

* [WL] `eq:gaussian-normalisation`; Core `def:unit-form`, `def:unit-average`, `lem:average`(iv),
  `lem:average-domain`(i), `def:grid-maps`(iii) and the remark after it, `lem:permuted-grid-maps`,
  `lem:norms`(iii), the proof of `prop:polarisation`(ii).
-/

@[expose] public section

open Finset MeasureTheory

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open GaugeGroup

/-! ### The normalisation of the unit lattice under the symmetries of the block lattice -/

section Unit

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {L m : ℕ} [NeZero m] [NeZero (L * m)]
  {d d' : UnitFormData N L m} (hr : G.IsLogRadius d.r) (hV : LatticeKappa.IsGField G d.config)
  {h : LatticeSymm m} (hF : h.IsUnitAvgLogCovariant d.r L d.config)
  (hT : ∀ b, (h.scale L).imageBond b ∈ d.sets.fine ↔ b ∈ d'.sets.fine)
  (hT' : ∀ c, h.imageBond c ∈ d.sets.coarse ↔ c ∈ d'.sets.coarse)

omit [NeZero N] in
include hr hF in
/-- **The constraint is covariant under the symmetries of the block lattice** ([WL]
`eq:gaussian-normalisation`; Core `def:unit-average`(i), `lem:average`(iv)): for data `d'` whose
average is the pull-back `V' = kV` of that of `d` along `k = h.scale L`, with the same radius,
`L Q̃(V') (k^*_V B) = h^*_{M V} (L Q̃(V) B)` for the functions `B` on the fine bonds of `d` with
values in `𝔤`, the fine bonds of `d'` being the pre-image of those of `d` and its coarse bonds the
pre-image of those of `d`, wherever `h` carries the left side of `eq:unit-average` at the average
of `d` (`LatticeSymm.IsUnitAvgLogCovariant`; `unitQ_pullback`). -/
theorem unitConstraint_lieFormPullback (hrr : d'.r = d.r)
    (hcfg : d'.config = AverageHolo.act (h.scale L).bond d.config) (B : d.sets.fine → LieSpace hG) :
    unitConstraint hG d' ((h.scale L).lieFormPullback hG hV d.sets.fine d'.sets.fine hT B) =
      h.lieFormPullback hG (hV.blockAverage hG hr) d.sets.coarse
        d'.sets.coarse hT' (unitConstraint hG d B) := by
  funext c
  rw [unitConstraint_apply, LatticeSymm.lieForm_lieFormPullback, hrr, hcfg,
    smul_apply, unitQ_pullback hF, ← map_smul, h.formPullback_apply_eq_formWeight,
    LatticeSymm.lieFormPullback_apply, unitConstraint_apply, LatticeSymm.coe_bondPermOn_apply,
    smul_apply, LatticeSymm.pullbackWeight_proj_eq_formWeight]

omit [NeZero m] in
/-- **The real form is invariant under the change of variables** `B ↦ k^*_V B` when the complex
form of `d'` is the pull-back of that of `d`: `⟨k^*_V B, Δ' k^*_V B⟩ = ⟨B, Δ B⟩`. -/
theorem unitFineForm_lieFormPullback
    (hform : ∀ X X' : Form1 N (L * m), unitForm hG d' ((h.scale L).formPullback d.config X)
      ((h.scale L).formPullback d.config X') = unitForm hG d X X')
    (B : d.sets.fine → LieSpace hG) :
    unitFineForm hG d' ((h.scale L).lieFormPullback hG hV d.sets.fine d'.sets.fine hT B) =
      unitFineForm hG d B := by
  rw [unitFineForm_apply, unitFineForm_apply, LatticeSymm.lieForm_lieFormPullback, hform]

include hr hV hF hT hT' in
/-- **The Gaussian normalisation is invariant under the symmetries of the block lattice** ([WL]
`eq:gaussian-normalisation`; Core `def:grid-maps`(iii), `lem:average`(iv), the proof of
`prop:polarisation`(ii)): if `h` carries the left side of `eq:unit-average` at the average `V` of
`d` (`LatticeSymm.IsUnitAvgLogCovariant`), and the data `d'` have the radius of `d`, the average
`kV`, the pull-back of the average `V` of `d` along `k = h.scale L`, the pre-images of the sets of
`d`, and the
pull-back of the form of `d`, then `Z' = Z`.  The changes of variables `B ↦ k^*_V B` and
`μ ↦ h^*_{M V} μ` preserve the Lebesgue measures (`LatticeSymm.measurePreserving_lieFormPullback`)
and carry the constraint and the form of `d` to those of `d'` (`unitConstraint_lieFormPullback`,
`unitFineForm_lieFormPullback`; `LinearMap.constrainedGaussianIntegral_eq_of_equiv`). -/
theorem unitGaussianNormalisation_eq_of_pullback (hrr : d'.r = d.r)
    (hcfg : d'.config = AverageHolo.act (h.scale L).bond d.config)
    (hform : ∀ X X' : Form1 N (L * m), unitForm hG d' ((h.scale L).formPullback d.config X)
      ((h.scale L).formPullback d.config X') = unitForm hG d X X') :
    unitGaussianNormalisation hG d' = unitGaussianNormalisation hG d :=
  LinearMap.constrainedGaussianIntegral_eq_of_equiv volume volume volume volume
    ((h.scale L).lieFormPullback hG hV d.sets.fine d'.sets.fine hT).toContinuousLinearEquiv
    (LatticeSymm.measurePreserving_lieFormPullback hG _ hV _ _ hT)
    (h.lieFormPullback hG (hV.blockAverage hG hr) d.sets.coarse d'.sets.coarse
      hT').toContinuousLinearEquiv
    (LatticeSymm.measurePreserving_lieFormPullback hG _ _ _ _ hT')
    (unitConstraint_lieFormPullback hG hr hV hF hT hT' hrr hcfg)
    (unitFineForm_lieFormPullback hG hV hT hform)

end Unit

/-! ### The data of the torus at the transformed configuration -/

section Torus

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : Scales} {e : ℕ} {he : e ≤ S.mT}
  {R : ℕ} [NeZero R] {r : ℝ} {n : ℕ} {hn : n + 1 ≤ S.k}

variable [CompactSpace G.carrier] (hr : G.IsLogRadius r)

include hr in
/-- **The form of the torus data is carried by the pull-backs along the lift of a symmetry of
`T^{(n+1)}` whenever the operators of the pairs are** (Core `def:unit-form`,
`lem:permuted-grid-maps`, `lem:average`(iv), `def:grid-maps`(iii)): at a gauge field `U` with
values in `G` at whose average `V = V^{(n)}(U)` the symmetry `h` carries the left side of
`eq:unit-average` (`LatticeSymm.IsUnitAvgLogCovariant`: where the loops of `V` lie strictly inside
the ball, and for the translations at every `U`) and whose transports read by the form are means,
if the pairs at `U` and at `ĥU` are related by a transport
(`PairConcrete.Data.Transport`) whose maps on the fine `1`-forms and on the functions on the bonds
of the layers are the pull-backs `ĥ^*_U` (`torusFinePullback`) and `ĥ` (`torusLayerPullback`),
then `Δ^{(n)}_{ĥU}(k^*_V X, k^*_V X') = Δ^{(n)}_U(X, X')`, `k = h.scale L`.  Such a transport is
`transport_torusUnitData_act` for every symmetry (`unitForm_torusUnitData_act`), and
`transport_torusUnitData_translate` for the translations, at every `ĥU`
(`unitForm_torusUnitData_liftTranslation`).

The proof, as for `unitForm_gauge`, carries each term of `eq:unit-form` to itself
(`unitForm_apply_map`): the first two terms by the transport
(`unitFormBlock_torusUnitData_act_of_transport`, `unitFormCurrent_torusUnitData_act_of_transport`),
and `𝐆^{(2)}` is invariant by hypothesis (`hG2`: where the transports are means,
`unitGaugeForm_pullback`; for the translations at every configuration,
`unitGaugeForm_pullback_translation`). -/
theorem unitForm_torusUnitData_act_of_transport {U : Config N S.size}
    (hU : LatticeKappa.IsGField G U) {h : LatticeSymm (S.cellNum (n + 1))}
    (hF : h.IsUnitAvgLogCovariant r S.L (torusUnitData hG S e he R r n hn U).config)
    (hG2 : ∀ B B' : Form1 N (S.L * S.cellNum (n + 1)),
      unitGaugeForm S.L (AverageHolo.act (h.scale S.L).bond
          (torusUnitData hG S e he R r n hn U).config) univ
        ((h.scale S.L).formPullback (torusUnitData hG S e he R r n hn U).config B)
        ((h.scale S.L).formPullback (torusUnitData hG S e he R r n hn U).config B') =
      unitGaugeForm S.L (torusUnitData hG S e he R r n hn U).config univ B B') {e₀ eB}
    (ht : PairConcrete.Data.Transport (S := torusOldSeq S e he R n hn) hG
      (torusUnitData hG S e he R r n hn U).pair
      (torusUnitData hG S e he R r n hn
        (AverageHolo.act ((S.cells (n + 1) hn).liftSymm h).bond U)).pair
      e₀ (torusFinePullback S e he R n hn h U).toLinearEquiv eB
      (torusLayerPullback S e he R r n hn h U))
    (X X' : Form1 N (S.L * S.cellNum (n + 1))) :
    unitForm hG (torusUnitData hG S e he R r n hn
        (AverageHolo.act ((S.cells (n + 1) hn).liftSymm h).bond U))
        ((h.scale S.L).formPullback (torusUnitData hG S e he R r n hn U).config X)
        ((h.scale S.L).formPullback (torusUnitData hG S e he R r n hn U).config X') =
      unitForm hG (torusUnitData hG S e he R r n hn U) X X' := by
  have hcfg := config_torusUnitData_act (e := e) (he := he) (R := R) (hn := hn) hG hr hU h
  -- the first two terms are carried by the transport, the third is invariant
  refine unitForm_apply_map hG _ (unitFormBlock_torusUnitData_act_of_transport hG ht)
    (unitFormCurrent_torusUnitData_act_of_transport hG hr hU hF ht) (fun B B' ↦ ?_) X X'
  rw [gaugeSites_torusUnitData hG, gaugeSites_torusUnitData hG, hcfg]
  exact hG2 B B'

include hr in
/-- **The form of the torus data is invariant under the symmetries of `T^{(n+1)}`** (Core
`def:unit-form`, `lem:permuted-grid-maps` for the operators of `def:unit-form`, `lem:average`(iv),
`def:grid-maps`(iii), the covariance of the terms in the proof of `prop:polarisation`(ii)): at a
gauge field `U` with values in `G` at which the loops of `V = V^{(n)}(U)` lie strictly inside the
ball and the transports read by the form are means, at `U` and at `ĥU`, for every symmetry `h` of
`T^{(n+1)}`, `Δ^{(n)}_{ĥU}(k^*_V X, k^*_V X') = Δ^{(n)}_U(X, X')`, `k = h.scale L`.  The analogue
of `unitForm_gauge` (Core `thm:unit-lattice`(iv)).

The source states the covariance of the operators of a step under permuted grid maps at the real
pairs only (`lem:permuted-grid-maps`; the remark after `def:grid-maps`: at a complex configuration
the bounds at the plaquettes depend on their orientation), whose loops lie within `r_G/2` of `1`
(`lem:average-domain`(i)).  The statement takes that regime, the loops of `V` strictly inside the
ball (`Config.AvgLoopsLtIn`), as `unitQ_pullback` does: the form reads the derivatives of the
average at `V` (`C̃^{(2)}`, `h`), whose tests of the ball at a bond and at its reversal agree near
`V` only there.  The meanness at `ĥU` is a hypothesis, as in `gaussianNormalisation_latticeSymm`:
Lean's condition is not invariant under the permutations of the axes
(`exists_hasBlockMeanTransports_not_permute`); only the covariance of the operators of the pair
reads it (`transport_torusUnitData_act`; for the translations it is not needed,
`unitForm_torusUnitData_liftTranslation`).

The terms are carried to each other as in `unitForm_torusUnitData_act_of_transport`, the operators
of the pair being covariant (`transport_torusUnitData_act`) because their inputs are: the
averages `Q'`, `Q`, `𝖢^{(2)}` of the pair are carried by the pull-backs
(`averagesTransport_torusUnitData_act`, from `SignedPerm.averagesTransport_of_hasMeanTransports`),
and so is the compressed Hessian at the gauge field `U`
(`SignedPerm.piF1_hessLin_isoForm_of_mem_lieCStabilizer`, from the expansion of the action along
`e^{isaA}U`, `SignedPerm.hessOp_compress_config_of_mem_lieCStabilizer`). -/
theorem unitForm_torusUnitData_act {U : Config N S.size} (hU : LatticeKappa.IsGField G U)
    (hl : (torusUnitData hG S e he R r n hn U).config.AvgLoopsLtIn r S.L)
    (hd : (torusUnitData hG S e he R r n hn U).HasMeanTransports)
    (h : LatticeSymm (S.cellNum (n + 1)))
    (hd' : (torusUnitData hG S e he R r n hn
      (AverageHolo.act ((S.cells (n + 1) hn).liftSymm h).bond U)).HasMeanTransports)
    (X X' : Form1 N (S.L * S.cellNum (n + 1))) :
    unitForm hG (torusUnitData hG S e he R r n hn
        (AverageHolo.act ((S.cells (n + 1) hn).liftSymm h).bond U))
        ((h.scale S.L).formPullback (torusUnitData hG S e he R r n hn U).config X)
        ((h.scale S.L).formPullback (torusUnitData hG S e he R r n hn U).config X') =
      unitForm hG (torusUnitData hG S e he R r n hn U) X X' :=
  unitForm_torusUnitData_act_of_transport hG hr hU
    (unitAvgLog_pullback hr (isGField_config_torusUnitData hG hr hU) hl h)
    (fun B B' ↦ unitGaugeForm_pullback h (fun _ ↦ by simp only [mem_univ])
      (by simpa only [gaugeSites_torusUnitData] using hd.gaugeSites) B B')
    (transport_torusUnitData_act hG hr hU hd h hd') X X'

end Torus

end WilsonLoop

end CoreLean
