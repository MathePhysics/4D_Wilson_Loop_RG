import CoreLean.WilsonLoop.Core.AverageLatticeSymm
import CoreLean.WilsonLoop.Core.AvgLoopsLtIn
import CoreLean.WilsonLoop.Core.AxialTransport
import CoreLean.WilsonLoop.Core.FormPullback
import CoreLean.WilsonLoop.Core.GaussianNormalisation
import CoreLean.WilsonLoop.Core.LatticeSymmSignedPerm
import CoreLean.WilsonLoop.Core.MeanBaseChange
import CoreLean.WilsonLoop.Core.UnitAverageLatticeSymm
import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.EquivGerm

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

* `CoreLean.WilsonLoop.unitQ_pullback`: `Q̃(kV) k^*_V B = h^*_{M V} Q̃(V) B`.
* `CoreLean.WilsonLoop.unitConstraint_lieFormPullback`, `unitFineForm_lieFormPullback`,
  `unitGaussianNormalisation_eq_of_pullback`: the constraint is covariant, the form invariant, and
  `Z' = Z`.
* `CoreLean.WilsonLoop.Scales.cast_refineSymm_cells`: a symmetry of `T^{(n+1)}` acts on `T^{(n)}`,
  read as the unit lattice of `T^{(n+1)}`, as `h.scale L`.
* `CoreLean.WilsonLoop.config_torusUnitData_act`: `V^{(n)}(ĥU) = k V^{(n)}(U)`.
* `CoreLean.WilsonLoop.unitForm_torusUnitData_act` (owed): the form of the torus data is invariant.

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
  ball of `def:average` (`Config.AvgLoopsLtIn`).  The source states these covariances at the real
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

open Finset MeasureTheory

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open GaugeGroup

/-! ### The symmetries of `T^{(n+1)}` on its unit lattice -/

/-- **A symmetry of `T^{(n+1)}` acts on `T^{(n)}`, read as the unit lattice of `T^{(n+1)}`, as
`x ↦ O x + L t`** (`LatticeSymm.scale`): its refinement to the grid of the cells of the order `n`
(`CubeGrid.refineSymm`) has the shift `L t`, the centre of the block of `t`
(`Scales.centreChild_eq_cast_scaleSite`). -/
theorem Scales.cast_refineSymm_cells {S : Scales} {n : ℕ} (hn : n + 1 ≤ S.k)
    (h : LatticeSymm (S.cellNum (n + 1))) :
    (CubeGrid.refineSymm (S.cells n (by omega)) (S.cells (n + 1) hn) h).cast
      (S.L_mul_cellNum_succ (by omega)).symm = h.scale S.L := by
  ext μ
  · rfl
  · rfl
  · have e := Scales.centreChild_eq_cast_scaleSite (S := S) (n := n) hn h.shift
    change (S.centreChild n hn h.shift).cast (S.L_mul_cellNum_succ (by omega)).symm μ =
      scaleSite S.L h.shift μ
    rw [e, Site.cast_cast, Site.cast_rfl]

/-! ### The linearised average and the symmetries of the lattice -/

/-- **The average of a configuration with values in `G` is a configuration with values in `G`**
(Core `lem:average`(i), `Config.blockAverage_mem_of_isGField`). -/
theorem _root_.CoreLean.LatticeKappa.IsGField.blockAverage {n L : ℕ} [NeZero (L * n)]
    {G : GaugeGroup N} (hG : G.LieInput) {r : ℝ} (hr : G.IsLogRadius r) {V : Config N (L * n)}
    (hV : LatticeKappa.IsGField G V) : LatticeKappa.IsGField G (V.blockAverage r L) :=
  Config.blockAverage_mem_of_isGField hG hr L hV

/-- **`Q̃` is covariant under the symmetries of the block lattice** (Core `def:unit-average`(i),
the derivative at `B = 0` of `lem:average`(iv)): for a symmetry `h` of the block lattice, acting
on the unit lattice as `k = h.scale L`, and a configuration `V` of the unit lattice with values in
`G`, `Q̃(kV) k^*_V B = h^*_{M V} Q̃(V) B`, the pull-backs of the forms being taken at `V` and at its
average `M(V)` (`LatticeSymm.formPullback`).

The derivative at `0` of the covariance of `F` (`unitAvgLog_pullback`, from the symmetry of the
average at the complex configurations `e^{iB} V`, `Config.blockAverage_act_scale`): near `B = 0`,
`F(kV; k^*_V B)(c) = w_c F(V; B)(h_* c)`, the weight `w_c` (`LatticeSymm.formWeight`) being the
identity where `h` keeps the orientation of `c` and `-Ad_{M(V)(h_* c)}⁻¹` where it reverses it;
`k^*_V` and `w_c` are continuous linear equivalences (`LatticeSymm.formPullbackCLE`), so the
derivatives at `0` of the two sides agree with no differentiability of `F`
(`ContinuousLinearEquiv.fderiv_apply_of_comp_eventuallyEq_comp`), for every `L`, and `Q̃` is
`L⁻¹` times the derivative of `F` at `0`.

The source states this covariance at the real pairs only (`lem:permuted-grid-maps`, for the
operators of `def:unit-average` and the averages; the remark after `def:grid-maps`: at a complex
configuration the bounds at the plaquettes depend on their orientation), whose loops lie within
`r_G/2` of `1` (`lem:average-domain`(i)).  The statement takes that regime: the loops of `V` lie
strictly inside the ball (`Config.AvgLoopsLtIn`).  The ball of `def:average` is tested on the loops
of `e^{iB} V` and on those of the transformed configuration, and at a reversed bond the two tests
differ for complex `B`; with the loops of `V` strictly inside, both pass for `B` near `0`. -/
theorem unitQ_pullback {m L : ℕ} [NeZero m] [NeZero (L * m)] {G : GaugeGroup N} {r : ℝ}
    (hr : G.IsLogRadius r) {V : Config N (L * m)} (hV : LatticeKappa.IsGField G V)
    (hl : V.AvgLoopsLtIn r L) (h : LatticeSymm m) (B : Form1 N (L * m)) :
    unitQ r L (AverageHolo.act (h.scale L).bond V) ((h.scale L).formPullback V B) =
      h.formPullback (V.blockAverage r L) (unitQ r L V B) := by
  funext μ y
  set c := h.imageBond (μ, y)
  set w := h.formWeight (V.blockAverage r L) (μ, y)
  have hfg : (fun B' ↦ unitAvgLog r L (AverageHolo.act (h.scale L).bond V) B' μ y) ∘
      (h.scale L).formPullbackCLE V =ᶠ[𝓝 0] w ∘ fun B' ↦ unitAvgLog r L V B' c.1 c.2 :=
    (unitAvgLog_pullback hr hV hl h).mono fun B' hB' ↦ by
      simp only [Function.comp_apply, LatticeSymm.formPullbackCLE_apply, hB']
      exact h.formPullback_apply_eq_formWeight _ _ (μ, y)
  have hd := ContinuousLinearEquiv.fderiv_apply_of_comp_eventuallyEq_comp _ _ hfg B
  rw [map_zero, LatticeSymm.formPullbackCLE_apply] at hd
  rw [unitQ_apply, hd, ← map_smul]
  exact (h.formPullback_apply_eq_formWeight (V.blockAverage r L) (unitQ r L V B) (μ, y)).symm

/-! ### The normalisation of the unit lattice under the symmetries of the block lattice -/

section Unit

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {L m : ℕ} [NeZero m] [NeZero (L * m)]
  {d d' : UnitFormData N L m} (hr : G.IsLogRadius d.r) (hV : LatticeKappa.IsGField G d.config)
  (hl : d.config.AvgLoopsLtIn d.r L) (h : LatticeSymm m)
  (hT : ∀ b, (h.scale L).imageBond b ∈ d.sets.fine ↔ b ∈ d'.sets.fine)
  (hT' : ∀ c, h.imageBond c ∈ d.sets.coarse ↔ c ∈ d'.sets.coarse)

omit [NeZero N] in
include hr hl in
/-- **The constraint is covariant under the symmetries of the block lattice** ([WL]
`eq:gaussian-normalisation`; Core `def:unit-average`(i), `lem:average`(iv)): for data `d'` whose
average is the pull-back `V' = kV` of that of `d` along `k = h.scale L`, with the same radius,
`L Q̃(V') (k^*_V B) = h^*_{M V} (L Q̃(V) B)` for the functions `B` on the fine bonds of `d` with
values in `𝔤`, the fine bonds of `d'` being the pre-image of those of `d` and its coarse bonds the
pre-image of those of `d`, where the loops of the average of `d` lie strictly inside the ball
(`unitQ_pullback`). -/
theorem unitConstraint_lieFormPullback (hrr : d'.r = d.r)
    (hcfg : d'.config = AverageHolo.act (h.scale L).bond d.config) (B : d.sets.fine → LieSpace hG) :
    unitConstraint hG d' ((h.scale L).lieFormPullback hG hV d.sets.fine d'.sets.fine hT B) =
      h.lieFormPullback hG (hV.blockAverage hG hr) d.sets.coarse
        d'.sets.coarse hT' (unitConstraint hG d B) := by
  funext c
  rw [unitConstraint_apply, LatticeSymm.lieForm_lieFormPullback, hrr, hcfg,
    smul_apply, unitQ_pullback hr hV hl, ← map_smul, h.formPullback_apply_eq_formWeight,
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

include hr hV hl hT hT' in
/-- **The Gaussian normalisation is invariant under the symmetries of the block lattice** ([WL]
`eq:gaussian-normalisation`; Core `def:grid-maps`(iii), `lem:average`(iv), the proof of
`prop:polarisation`(ii)): if the loops of the average `V` of `d` lie strictly inside the ball, and
the data `d'` have the radius of `d`, the average `kV`, the pull-back
of the average `V` of `d` along `k = h.scale L`, the pre-images of the sets of `d`, and the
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
    (unitConstraint_lieFormPullback hG hr hV hl h hT hT' hrr hcfg)
    (unitFineForm_lieFormPullback hG hV h hT hform)

end Unit

/-! ### The data of the torus at the transformed configuration -/

section Torus

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : Scales} {e : ℕ} {he : e ≤ S.mT}
  {R : ℕ} [NeZero R] {r : ℝ} {n : ℕ} {hn : n + 1 ≤ S.k}

omit [NeZero N] in
/-- The fine set of the torus data is the set of all the positive bonds of `T^{(n)}`. -/
@[simp]
theorem fine_torusUnitData (U : Config N S.size) :
    (torusUnitData hG S e he R r n hn U).sets.fine = univ := by
  refine eq_univ_of_forall fun b ↦ mem_union_left _ ?_
  rw [DomainSeq.torus_Ω_of_le le_rfl, Scales.bondsMeeting_univ, map_univ_equiv]
  exact mem_univ b

omit [NeZero N] in
/-- The coarse set of the torus data is the set of all the positive bonds of `T^{(n+1)}`. -/
@[simp]
theorem coarse_torusUnitData (U : Config N S.size) :
    (torusUnitData hG S e he R r n hn U).sets.coarse = univ := by
  change S.bondsMeeting (n + 1) hn ((DomainSeq.torus S e he R (n + 1) hn).Ω (n + 1)) = univ
  rw [DomainSeq.torus_Ω_of_le le_rfl, Scales.bondsMeeting_univ]

variable [CompactSpace G.carrier] (hr : G.IsLogRadius r)

omit [NeZero N] in
include hr in
/-- **The average `V^{(n)}` of a gauge field with values in `G` has its values in `G`** (Core
`lem:average`(i)). -/
theorem isGField_config_torusUnitData {U : Config N S.size} (hU : LatticeKappa.IsGField G U) :
    LatticeKappa.IsGField G (torusUnitData hG S e he R r n hn U).config := by
  rw [show U = (GField.ofConfig U hU).toConfig from rfl, torusUnitData,
    DomainSeq.config_stepData_toConfig hr]
  exact fun μ x ↦ (_ : G.carrier).2

omit [NeZero N] in
include hr in
/-- **`V^{(n)}(ĥU) = k V^{(n)}(U)`** (Core `lem:average`(iv) for the averages of the order `n`): for
a symmetry `h` of `T^{(n+1)}`, lifted to the fine lattice as `ĥ`, the average of the order `n` of
the pull-back `ĥU` is the pull-back of that of `U` along `k = h.scale L`
(`fieldAverage_pullback_refineSymm`, `Scales.cast_refineSymm_cells`). -/
theorem config_torusUnitData_act {U : Config N S.size} (hU : LatticeKappa.IsGField G U)
    (h : LatticeSymm (S.cellNum (n + 1))) :
    (torusUnitData hG S e he R r n hn
        (AverageHolo.act ((S.cells (n + 1) hn).liftSymm h).bond U)).config =
      AverageHolo.act (h.scale S.L).bond (torusUnitData hG S e he R r n hn U).config := by
  set W := GField.ofConfig U hU
  change ((DomainSeq.torus S e he R (n + 1) hn).stepData r n hn
      (((S.cells (n + 1) hn).liftSymm h).pullback W).toConfig _).config =
    AverageHolo.act (h.scale S.L).bond
      ((DomainSeq.torus S e he R (n + 1) hn).stepData r n hn W.toConfig _).config
  rw [DomainSeq.config_stepData_toConfig hr, DomainSeq.config_stepData_toConfig hr,
    fieldAverage_pullback_refineSymm S hr (Nat.le_succ n) hn h W]
  -- `rw` fails here: `h` is a symmetry of `(S.cells (n + 1) hn).num`, which is `S.cellNum (n + 1)`
  -- only up to unfolding
  erw [LatticeSymm.cast_pullback, Scales.cast_refineSymm_cells]
  rfl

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
(`exists_hasBlockMeanTransports_not_permute`).

Owed.  The argument, as for `unitForm_gauge`: the data at `ĥU` are the pull-back of those at `U`:
the average `V^{(n)}` (`config_torusUnitData_act`) and the current (`LatticeSymm.current_act`),
the averages `M^j(ĥU) = h_j M^j(U)` of the pair (`fieldAverage_pullback_refineSymm`), so that the
operators `G_1`, `H_1` and `(Q G_1 Q^*)^{-1}` of the pair are conjugated by the pull-backs of the
functions on the bonds of the layers (the analogue of `Data.H1_gauge`, `Data.blockOperator_gauge`,
from the symmetry of the averages and of the Landau operators), the maps `C̃^{(2)}`, `h` of the unit
lattice are covariant (the derivatives of `lem:average`(iv), as `unitQ_pullback`), and `𝐆^{(2)}` is
invariant. -/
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
      unitForm hG (torusUnitData hG S e he R r n hn U) X X' := by
  -- the regime `hl` at `ĥU`: the loops of the average stay strictly inside the ball under the
  -- symmetries
  have _ := @Config.AvgLoopsLtIn.act
  -- planned: removes `hd'` (one-sided base change of the group mean; the image-side `GoodAt` of
  -- upstream's Landau/IsoPairs lemmas remains to be removed)
  have _ := @MeanTransports.mean_family_eq_of_norm_expsRel_le
  have _ := @RetainedSmallField.SignedPerm.trans_config_of_goodAt
  -- planned: the domain of the logarithm at the image (the first clause of the image-side
  -- `GoodAt`) follows from the smallness at the source
  have _ := @MeanTransports.norm_sub_one_lt_of_norm_expsRel_le
  -- planned: the bridge to upstream's covariance under signed permutations
  -- (thm:unit-lattice(iv)(b)): the pull-backs along `ĥ` and `k` are upstream's transports along the
  -- isometries of their inverses, on the configurations, the forms and the bonds of the layers
  have _ := @LatticeSymm.act_bond_eq_config
  have _ := @LatticeSymm.formPullback_eq_isoForm
  have _ := @LatticeSymm.formPullbackCLE_eq_isoFormCLE
  have _ := @LatticeSymm.layerEmbed_formPullback
  have _ := @LatticeSymm.pairForm1_formPullback
  have _ := @RetainedSmallField.SignedPerm.pairLB_isoLBCLE
  -- planned: the weight of upstream's transport `isoLB` at the layer `n` is `V^{(n)}`, the
  -- hypothesis of `LatticeSymm.layerEmbed_formPullback`
  have _ := agreesAtLayer_torusUnitData hG hr hU hl hd
  sorry

end Torus

end WilsonLoop

end CoreLean
