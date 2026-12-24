module

public import CoreLean.WilsonLoop.Core.AverageLatticeSymm
public import CoreLean.WilsonLoop.Core.GaussianNormalisationCovariance
public import CoreLean.WilsonLoop.Core.GaussianNormalisationLatticeSymm
public import CoreLean.WilsonLoop.Core.MeanTransportsGauge
public import CoreLean.WilsonLoop.Core.MinimiserLatticeSymm
public import CoreLean.WilsonLoop.Core.PolarisationSymmetry
public import CoreLean.WilsonLoop.Core.StepBackgroundCovariance
public import CoreLean.WilsonLoop.Core.StepMeanTransports
public import CoreLean.WilsonLoop.Core.ZeroCoupling
public import CoreLean.WilsonLoop.Core.ZeroCouplingStep

@[expose] public section

/-!
# The symmetries of the functionals `B ↦ log Z^{(j)}(U_{j+1}(e^{iB}))` of the levels

The coefficient `b_{n+1}` at zero coupling is the limit of the polarisation coefficients of the
functions `F_m(B) = log Z^{(n)}_{𝕋_m}(U_{n+1}(e^{iB}))` of the unit fields `B` of `T^{(n+1)}`
(`zeroCouplingFunction`, `Core/ZeroCoupling.lean`), and the proof of Supplement
`S-prop:gaussian-total` reads the polarisations of the functionals
`f_{j+1}(B) = log Z^{(j)}(U_{j+1}(e^{iB}))` of the levels `j + 1 ≤ n + 1` on the same torus
(`ZeroCouplingSetting.levelFunction`; `F_m` is the last).  The API of the polarisation reads two
symmetries of these functions near `0`: the constant gauge transformations
(`polarisation_single_single`: `Π` is a multiple of the trace form) and the isometries of the torus
which preserve `T^{(j+1)}` (`polarisationCoeff_latticeSymm`: `Π(hb, hb') = Π(b, b')`, Core
`prop:polarisation`(ii)).  Both are proved at every level; the statements about `F_m` are their
last level.

The constant gauge transformations are proved here.  For `w ∈ G`:

* the data `e^{i Ad_w B}` are the transform of the data `e^{iB}` by the constant `w`
  (`Data.expLayer_adField`);
* the background of a step is covariant under the constant gauge transformations
  (`DomainSeq.stepBackground_gauge_const`, `Core/StepBackgroundCovariance.lean`), so
  `U_{j+1}(e^{i Ad_w B}) = U_{j+1}(e^{iB})^w` (`torusMovedMinimiser_adField`);
* `Z^{(j)}` is gauge invariant at the configurations at which the transports read by the form are
  means (`gaussianNormalisation_gauge`).

The transports of every step `j ≤ i` at `U_{i+1}(e^{iB})` are means for `B` near `0`
(`eventually_hasMeanTransports_levelUnitData_levelMinimiser_of_le`): the point of the step at the
data `e^{iB}` (`ZeroCouplingSetting.levelStepPoint`) is then in the setting of a step
(`ZeroCouplingSetting.exists_eventually_levelStepPoint`), where the background `U_{i+1}(e^{iB})` has
small plaquettes (`thm:minimiser`(i)), and `lem:group-mean` holds at every field with small
plaquettes (`Core/StepMeanTransports.lean`).  There the loops of the average `V^{(j)}` lie strictly
inside the ball as well (`eventually_avgLoopsLtIn_levelUnitData_levelMinimiser_of_le`,
`lem:average-domain`(i), `lem:unit-average-bond`), the regime of the invariance of `Z^{(j)}` under
the symmetries of the lattice.  The steps `j < i` enter the Gaussian total
(`Core/GaussianTotal.lean`), whose terms are `log Z^{(j)}(U_{n+1}(e^{iB}))`.

The invariance under the symmetries `h` of `T^{(j+1)}` (`levelFunction_comp_latticeSymm`) is
proved as in the proof of Core `prop:polarisation`(ii), `ĥ` being the lift of `h` to the fine
lattice (`CubeGrid.liftSymm`), from

* `U_{j+1}(e^{i hB}) = (ĥ⁻¹U_{j+1}(e^{iB}))^u` with `u ∈ 𝒢_𝐁`
  (`torusMovedMinimiser_latticeSymm`: the data `e^{i hB}` are the pull-back of `e^{iB}` along
  `h⁻¹`, `Data.expLayer_fieldEquiv`, and the problem of the torus sequence is symmetric,
  `DomainSeq.torus_stepBackgroundField_pullback`, `Core/MinimiserLatticeSymm.lean`);
* `Z^{(j)}(ĥU) = Z^{(j)}(U)` (`gaussianNormalisation_latticeSymm`, from the invariance of the
  form `unitForm_torusUnitData_act` of `Core/GaussianNormalisationLatticeSymm.lean`, where the
  transports are means at `U` and at `ĥU`);

with the gauge invariance of `Z^{(j)}` at `U_{j+1}(e^{i hB})`.  The translations are its special
case (`levelFunction_comp_translateBond`).

## Main statements

* `CoreLean.WilsonLoop.Data.expLayer_adField`: `e^{i Ad_w B} = (e^{iB})^w` on a layer `j ≤ k`.
* `CoreLean.WilsonLoop.torusMovedMinimiser_adField`, `ZeroCouplingSetting.levelMinimiser_adField`,
  `ZeroCouplingSetting.levelMinimiserField_adField`: `U_{j+1}(e^{i Ad_w B}) = U_{j+1}(e^{iB})^w`.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.exists_eventually_levelStepPoint`: a property of the
  steps with small regular data holds at the point of the step at the data `e^{iB}`, `B` near `0`.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.eventually_hasSmallPlaquettes_levelMinimiserField`: the
  plaquettes of `U_{i+1}(e^{iB})` are small for `B` near `0`.
* `CoreLean.WilsonLoop.eventually_hasMeanTransports_levelUnitData_levelMinimiser_of_le`: the
  transports read by the form of the step `j` are means at `U_{i+1}(e^{iB})`, `j ≤ i`, for `B` near
  `0`; `eventually_avgLoopsLtIn_levelUnitData_levelMinimiser_of_le`: the loops of `V^{(j)}` lie
  strictly inside the ball there; `eventually_hasMeanTransports_levelUnitData_levelMinimiser`,
  `eventually_avgLoopsLtIn_levelUnitData_levelMinimiser`: their cases `i = j`.
* `CoreLean.WilsonLoop.levelFunction_comp_adField`: `f_{j+1} ∘ Ad_w = f_{j+1}` near `0`;
  `zeroCouplingFunction_comp_adField`: the same for `F_m`.
* `CoreLean.WilsonLoop.LatticeSymm.expChart_fieldEquiv`, `Data.expLayer_fieldEquiv`: `e^{i hB}` is
  the pull-back of `e^{iB}` along `h⁻¹`.
* `CoreLean.WilsonLoop.torusMovedMinimiser_latticeSymm`,
  `ZeroCouplingSetting.levelMinimiser_latticeSymm`: `U_{j+1}(e^{i hB}) = (ĥ⁻¹U_{j+1}(e^{iB}))^u`.
* `CoreLean.WilsonLoop.gaussianNormalisation_latticeSymm`: `Z^{(n)}(ĥU) = Z^{(n)}(U)`, for a
  compact group and a logarithm radius, where the loops of `V^{(n)}(U)` lie strictly inside the
  ball and the transports are means at `U` and at `ĥU`.
* `CoreLean.WilsonLoop.levelNormalisation_levelMinimiser_comp_latticeSymm`:
  `Z^{(j)}(U_{i+1}(e^{i hB})) = Z^{(j)}(U_{i+1}(e^{iB}))` near `0`, `j ≤ i`, for the symmetries `h`
  of `T^{(i+1)}`, from `gaussianNormalisation_latticeSymm` at the refinement of `h⁻¹` to
  `T^{(j+1)}`.
* `CoreLean.WilsonLoop.levelFunction_comp_latticeSymm`: `f_{j+1} ∘ h = f_{j+1}` near `0` for the
  symmetries `h` of `T^{(j+1)}`, its case `i = j`;
  `levelFunction_comp_translateBond`: the translations; `zeroCouplingFunction_comp_latticeSymm`,
  `zeroCouplingFunction_comp_translateBond`: the same for `F_m`.

## Implementation notes

* **Every setting.**  The symmetries hold for every `ZeroCouplingSetting`, near `B = 0`: they
  need neither `a^v_1` small nor `M` large, so they are stated for every setting rather than in the
  regime (`ZeroCouplingSetting.regime`).
* **The group.**  The statements do not assume the group connected; the Core's group is compact and
  connected (`sec:group`).  Where `thm:minimiser` enters, it is the hypothesis `MinimalOrbit`,
  directly or through the setting of the zero coupling (`ZeroCouplingSetting.isMinimalOrbit`), which
  `exists_isMinimalOrbit` provides for a connected group.

## References

* Core `def:polarisation` and the remark after it ("the terms and the minimiser are covariant
  under constant gauge transformations"), `prop:polarisation`(ii), `lem:problem-covariance`,
  `lem:axial-representative`, `thm:minimiser`(ii), `thm:unit-lattice`(iv);
  [WL] `lem:zero-coupling-family`, `eq:gaussian-normalisation`.
-/

open Filter
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

/-! ### The data `e^{i Ad_w B}` -/

namespace Data

variable {G : GaugeGroup N} {S : Scales} (hG : G.LieInput)

/-- **`e^{i Ad_w B} = (e^{iB})^w`**: on a layer `j ≤ k`, the data of `Ad_w B` are the transform
of the data of `B` by the constant gauge transformation `w` (`LieSpace.expChart_adHom`; the other
layers are trivial, and `w 1 w⁻¹ = 1`).  `Data.gauge` acts on the layers `i ≤ k` only, whence
`j ≤ k`. -/
theorem expLayer_adField {j : ℕ} (hj : j ≤ S.k) (w : G.carrier)
    (B : Fin 4 × Site (S.cellNum j) → LieSpace hG) :
    expLayer (S := S) hG j (adField hG _ w B) = (expLayer hG j B).gauge fun _ ↦ w := by
  funext i μ x
  by_cases hi : i ≤ S.k
  · rw [gauge_apply_of_le _ _ hi]
    rcases eq_or_ne i j with rfl | hij
    · simp only [expLayer_eq_ofLayer, ofLayer_same, GField.gauge, adField_apply,
        LieSpace.expChart_adHom]
    · simp [expLayer_eq_ofLayer, hij, GField.gauge]
  · rw [gauge_apply_of_not_le _ _ hi]
    have hij : i ≠ j := by omega
    simp [expLayer_eq_ofLayer, hij]

end Data

/-! ### The data `e^{i hB}` -/

namespace LatticeSymm

variable {n : ℕ} [NeZero n] {G : GaugeGroup N} {hG : G.LieInput}

omit [NeZero n] in
/-- **The gauge field `e^{iB}` at an oriented bond** is `e^{iB(b)}`, with the convention
`B(b⁻¹) = -B(b)` (`orientedVal`; `e^{-iX} = (e^{iX})⁻¹`). -/
theorem val_expChart (B : Fin 4 × Site n → LieSpace hG) (b : Bond n) :
    GField.val (fun μ x ↦ LieSpace.expChart (B (μ, x))) b =
      LieSpace.expChart (orientedVal B b) := by
  obtain ⟨x, μ, _ | _⟩ := b
  · rw [GField.val_neg, orientedVal_mk_false, LieSpace.expChart_neg]
  · rw [GField.val_pos, orientedVal_mk_true]

/-- **`e^{i hB}` is the pull-back of `e^{iB}` along `h⁻¹`** (Core, the proof of
`prop:polarisation`(ii): `(rB)(rb) = B(b)` with `B(b⁻¹) = -B(b)`): the pull-back of `e^{i hB}` along
`h` is `e^{iB}`, by `LatticeSymm.orientedVal_fieldEquiv_bond`. -/
theorem expChart_fieldEquiv (h : LatticeSymm n) (B : Fin 4 × Site n → LieSpace hG) :
    (fun μ x ↦ LieSpace.expChart (h.fieldEquiv (LieSpace hG) B (μ, x)) : GField G n) =
      h⁻¹.pullback fun μ x ↦ LieSpace.expChart (B (μ, x)) := by
  have key : h.pullback (fun μ x ↦ LieSpace.expChart (h.fieldEquiv (LieSpace hG) B (μ, x)) :
      GField G n) = fun μ x ↦ LieSpace.expChart (B (μ, x)) := by
    funext μ x
    change GField.val _ (h.bond ⟨x, μ, true⟩) = _
    rw [val_expChart, orientedVal_fieldEquiv_bond, orientedVal_mk_true]
  rw [← key, ← pullback_mul, mul_inv_cancel, pullback_one]

end LatticeSymm

namespace Data

variable {G : GaugeGroup N} {S : Scales} (hG : G.LieInput)

/-- **The data `e^{i hB}` on the layer `j` are the pull-back of the data `e^{iB}` along
`h⁻¹`**, for a symmetry `h` of `T^{(j)}` (Core, the proof of `prop:polarisation`(ii);
`LatticeSymm.expChart_fieldEquiv`). -/
theorem expLayer_fieldEquiv {j : ℕ} (h : LatticeSymm (S.cellNum j))
    (B : Fin 4 × Site (S.cellNum j) → LieSpace hG) :
    expLayer (S := S) hG j (h.fieldEquiv (LieSpace hG) B) j =
      h⁻¹.pullback (expLayer (S := S) hG j B j) := by
  rw [expLayer_eq_ofLayer, expLayer_eq_ofLayer, ofLayer_same, ofLayer_same,
    LatticeSymm.expChart_fieldEquiv]

end Data

/-! ### The moved minimiser at the trivial base -/

section Moved

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {a₀v a₁v B₃ : ℝ}
  {n : ℕ} {hn : n + 1 ≤ S.k}

omit [NeZero N] in
/-- **`U_{n+1}(e^{i Ad_w B}) = U_{n+1}(e^{iB})^w`** (Core, remark after `def:polarisation`): the
moved minimiser at the trivial base on the torus is covariant under the constant gauge
transformations `w ∈ G` (`Data.expLayer_adField`, `DomainSeq.stepBackground_gauge_const`), under
the hypotheses of `thm:minimiser` on the torus. -/
theorem torusMovedMinimiser_adField (hRM : 2 * S.L ≤ R * S.L ^ e)
    (H : MinimalOrbit hr (DomainSeq.torus S e he R (n + 1) hn) Finset.univ hG a₀v a₁v B₃)
    (ha₁ : 0 ≤ a₁v) (w : G.carrier) (B : Fin 4 × Site (S.cellNum (n + 1)) → LieSpace hG) :
    torusMovedMinimiser hr hG S e he R a₀v a₁v n hn (adField hG _ w B) =
      (torusMovedMinimiser hr hG S e he R a₀v a₁v n hn B).gauge
        fun _ ↦ (w : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
  rw [torusMovedMinimiser_eq, torusMovedMinimiser_eq, Data.expLayer_adField hG hn,
    DomainSeq.stepBackground_gauge_const hRM H ha₁]

/-- **`U_{n+1}(e^{i hB})` is the transform of `U_{n+1}(e^{iB})` by `ĥ⁻¹`, up to `𝒢_𝐁`** (Core, the
proof of `prop:polarisation`(ii): "by `lem:average`(iv) for the averages of all orders,
`rU_j(e^{iB})` has the data `e^{irB}`; it is minimal for them, the action and the sets `𝔘(ε₀)` of
the sequence, all of whose domains are the torus, being invariant under `r`; so it is in the orbit
of `U_j(e^{irB})` under `𝒢_𝐁`, by `thm:minimiser`(ii) and the remark after it"): for every symmetry
`h` of `T^{(n+1)}`, lifted to the fine lattice as `ĥ = (S.cells (n + 1)).liftSymm h`,
`x ↦ O x + L^{n+1} t`, there is `u ∈ 𝒢_𝐁` with `U_{n+1}(e^{i hB}) = (ĥ⁻¹ U_{n+1}(e^{iB}))^u`, under
the hypotheses of `thm:minimiser` on the torus.  In the convention of `LatticeSymm.pullback` the
data `e^{i hB}` are the pull-back of `e^{iB}` along `h⁻¹`, and `ĥ⁻¹U` is `b ↦ U(ĥ⁻¹ b)`
(`AverageHolo.act`, `GField.toConfig_pullback`).

The statement is for every `B`, stronger than the source's, which takes `B` near `0`.  It holds
for every `B` because off the data regular with the constant `a^v_1` both sides are the junk value
`1` (`axialMinimiser_of_not_isRegularData`; the transformed data are regular if and only if the
data are), and `MinimalOrbit` gives the minimal orbit at all the data regular with that constant.

The proof is `DomainSeq.torus_stepBackgroundField_pullback` (`Core/MinimiserLatticeSymm.lean`)
for `g = h⁻¹`: the data of `e^{i hB}` on the layer `Γ_{n+1}` are the pull-back of those of `e^{iB}`
along `h⁻¹` (`Data.expLayer_fieldEquiv`), the problem of the torus sequence is symmetric (the
action, the plaquettes, the current, `LatticeSymm.norm_current_pullback`, and the averages,
`fieldAverage_pullback`), and the minimal orbit is unique (`MinimalOrbit`).  The rule of the axial
gauge is not symmetric off the domain of the mean, which is why the statement allows the
transformation `u`. -/
theorem torusMovedMinimiser_latticeSymm (hRM : 2 * S.L ≤ R * S.L ^ e)
    (H : MinimalOrbit hr (DomainSeq.torus S e he R (n + 1) hn) Finset.univ hG a₀v a₁v B₃)
    (ha₁ : 0 ≤ a₁v) (h : LatticeSymm (S.cellNum (n + 1)))
    (B : Fin 4 × Site (S.cellNum (n + 1)) → LieSpace hG) :
    ∃ u ∈ (DomainSeq.torus S e he R (n + 1) hn).detGauges G,
      torusMovedMinimiser hr hG S e he R a₀v a₁v n hn (h.fieldEquiv (LieSpace hG) B) =
        (AverageHolo.act ((S.cells (n + 1) hn).liftSymm h)⁻¹.bond
          (torusMovedMinimiser hr hG S e he R a₀v a₁v n hn B)).gauge
          fun x ↦ (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
  obtain ⟨u, hu, e⟩ := DomainSeq.torus_stepBackgroundField_pullback
    (𝔱 := TransportRule.mean S hr hG) hr hRM H ha₁ h⁻¹ (Data.expLayer_fieldEquiv hG h B)
  refine ⟨u, hu, ?_⟩
  -- `rw [← CubeGrid.liftSymm_inv]` fails here: `(S.cells (n + 1)).num` is `S.cellNum (n + 1)`
  -- only up to unfolding
  rw [show ((S.cells (n + 1) hn).liftSymm h)⁻¹ = (S.cells (n + 1) hn).liftSymm h⁻¹ from
    (CubeGrid.liftSymm_inv (S.cells (n + 1) hn) h).symm]
  exact congrArg GField.toConfig e

end Moved

/-! ### `Z^{(n)}` and the symmetries of `T^{(n+1)}` -/

section Normalisation

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : Scales} {e : ℕ} {he : e ≤ S.mT}
  {R : ℕ} [NeZero R] {r : ℝ} {n : ℕ} {hn : n + 1 ≤ S.k}

/-- **`Z^{(n)}` is invariant under the symmetries of `T^{(n+1)}`**
([WL] `eq:gaussian-normalisation`; Core `def:unit-form`, `lem:average`(iv), `def:grid-maps`(iii),
the covariance of the terms in the proof of `prop:polarisation`(ii)): for every symmetry `h` of
`T^{(n+1)}`, lifted to the fine lattice as `ĥ = (S.cells (n + 1)).liftSymm h`,
`Z^{(n)}(ĥU) = Z^{(n)}(U)` at every gauge field `U` with values in `G` at which the transports
read by the form are means, at `U` and at `ĥU`, and the loops of the average `V^{(n)}(U)` lie
strictly inside the ball of `def:average`.  The torus sequence, its layer
`Γ_{n+1} = T^{(n+1)}` and the set `𝖼(𝕋)` are invariant under `ĥ`, and the averages of all orders
`j ≤ n + 1` are symmetric (`fieldAverage_pullback_refineSymm`).

The group is compact and the radius `r` of the averages is a logarithm radius of it
(`G.IsLogRadius r`): this is the standing setting of the source, in which `Z^{(n)}` is defined
(the Core takes `G` compact and connected and `r = r_G`, `def:average`, `lem:logarithm`; here, as
in the setting `ZeroCouplingSetting`, `P.isLogRadius`).  Then the averages of `U` take their
values in `G` (`isGField_config_torusUnitData`), and the proof is the change of variables
`B ↦ k^*_V B` of `def:grid-maps`(iii), `k = h.scale L`, `V = V^{(n)}(U)`: the average is covariant
(`config_torusUnitData_act`), the weighted permutation of the bonds of `T^{(n)}`, with
`-Ad_{V(b)}⁻¹` on the reversed bonds, preserves the measures
(`LatticeSymm.measurePreserving_lieFormPullback`) and carries the constraint at `U` to that at
`ĥU` (`unitConstraint_lieFormPullback`, from `unitQ_pullback`), and the form is invariant
(`unitForm_torusUnitData_act`, the operators of the pair being covariant with their averages and
their compressed Hessian); so `Z' = Z` (`unitGaussianNormalisation_eq_of_pullback`).

The meanness at `ĥU` (`hd'`) is a domain hypothesis: the source takes `Z^{(n)}(ĥU)` to be defined,
the transports at `ĥU` being the images of those at `U` (the remark after `def:grid-maps`: a
permuted grid map maps `𝐆(y, x)` onto `𝐆(τ(y), τ(x))`, "hence it carries the mean transports of
Definition `def:group-mean`").  Lean's condition (`UnitFormData.HasMeanTransports`, through
upstream's `RelativeAverage.GoodAt`) takes the relative exponents with respect to the first path
of an arbitrary enumeration of `𝐆(y, x)`, with the strict radius `ϱ_m`; it is preserved by the
translations and the reflections but not by the permutations of the axes
(`exists_hasBlockMeanTransports_not_permute`, `Counterexamples/BlockMeanTransportsPermute.lean`),
so it cannot be derived from the meanness at `U`.  A domain which does not depend on the choice
of the first path (the bounds for every pair of paths of `𝐆(y, x)`) would be invariant and remove
the hypothesis.

The loops of `V^{(n)}(U)` strictly inside the ball (`Config.AvgLoopsLtIn`) are the regime of the
source's statement: the Core states the covariance of the averages and of the operators of a step
under the permuted grid maps at the real pairs only (`lem:permuted-grid-maps`, the remark after
`def:grid-maps`), whose loops lie within `r_G/2` of `1` (`lem:average-domain`(i)); the user
`levelFunction_comp_latticeSymm` has them for `B` near `0`
(`eventually_avgLoopsLtIn_levelUnitData_levelMinimiser`).  The grids `π^M_j` of the torus
sequence do not enter: its domains are `𝕋` or `∅`, and the parameters `M = L^e` and `R` of
upstream's old sequence are read by no definition but `RetainedUnit.oldSeq`, which copies them
(ledger #243).

It is used at every level `j + 1 ≤ n + 1` of the torus of the step `n + 1`
(`levelFunction_comp_latticeSymm`), that is with `n + 1 < S.k` as well: the proof does not assume
`S.k = n + 1`.  The normalisation reads no scale above `n + 1` (the old sequence empties the
domains above `n`, and the layers and the sets of the step are at the scales `≤ n + 1`).

Implementation note (tentative): without the two hypotheses the statement may fail, and the proof
above does not apply.  Without `G.IsLogRadius r` the averages of `U` need not take their values in
`G`, the weights `-Ad_{V(b)}⁻¹` then do not preserve `𝔤`, and the symmetry of the averages in the
direction of a reflected bond (`lem:average`(i), `log W⁻¹ = -log W`) is not available; a finite
cyclic group `G`, with the principal logarithm read beyond its radius, is a candidate for a
counterexample, not checked. -/
theorem gaussianNormalisation_latticeSymm [CompactSpace G.carrier] (hr : G.IsLogRadius r)
    {U : Config N S.size} (hU : LatticeKappa.IsGField G U)
    (hd : (torusUnitData hG S e he R r n hn U).HasMeanTransports)
    (hl : (torusUnitData hG S e he R r n hn U).config.AvgLoopsLtIn r S.L)
    (h : LatticeSymm (S.cellNum (n + 1)))
    (hd' : (torusUnitData hG S e he R r n hn
      (AverageHolo.act ((S.cells (n + 1) hn).liftSymm h).bond U)).HasMeanTransports) :
    gaussianNormalisation hG S e he R r n hn
        (AverageHolo.act ((S.cells (n + 1) hn).liftSymm h).bond U) =
      gaussianNormalisation hG S e he R r n hn U :=
  unitGaussianNormalisation_eq_of_pullback (d := torusUnitData hG S e he R r n hn U)
    (d' := torusUnitData hG S e he R r n hn
      (AverageHolo.act ((S.cells (n + 1) hn).liftSymm h).bond U))
    hG hr (isGField_config_torusUnitData hG hr hU) hl h
    (by simp) (by simp) rfl (config_torusUnitData_act hG hr hU h)
    (unitForm_torusUnitData_act hG hr hU hl hd h hd')

end Normalisation

/-! ### The setting -/

namespace ZeroCouplingSetting

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- **`U_{j+1}(e^{i Ad_w B}) = U_{j+1}(e^{iB})^w`** at every level of the tori of the chain which
admit the step (`torusMovedMinimiser_adField`): the sequences of the torus fit the numbers of the
setting (`fitsBlock_of_admitsStep`), which gives the minimal orbit of the torus
(`IsMinimalOrbit.minimalOrbit_univ`) and `4L ≤ RM`. -/
theorem levelMinimiser_adField {n m j : ℕ} (h : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1))
    (hj : j ≤ n) (w : G.carrier)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) → LieSpace G.lieInput_of_compactSpace) :
    P.levelMinimiser n m j hj (adField G.lieInput_of_compactSpace _ w B) =
      (P.levelMinimiser n m j hj B).gauge fun _ ↦ (w : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
  have hK : P.K.Fits (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (j + 1)
      (Nat.succ_le_succ hj)) := P.fitsBlock_of_admitsStep h _
  exact torusMovedMinimiser_adField hK.two_mul_L_le (P.isMinimalOrbit.minimalOrbit_univ hK)
    P.K.a₁v_pos.le w B

/-- **`U_{j+1}(e^{i Ad_w B}) = U_{j+1}(e^{iB})^w`** for `w ∈ G`, as gauge fields, at every level
of the tori of the chain which admit the step (Core, the remark after `def:polarisation`;
`levelMinimiser_adField`). -/
theorem levelMinimiserField_adField {n m j : ℕ}
    (h : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)) (hj : j ≤ n) (w : G.carrier)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) → LieSpace G.lieInput_of_compactSpace) :
    P.levelMinimiserField n m j hj (adField G.lieInput_of_compactSpace _ w B) =
      (P.levelMinimiserField n m j hj B).gauge fun _ ↦ w :=
  GField.toConfig_injective <| by
    rw [GField.toConfig_gauge, toConfig_levelMinimiserField, toConfig_levelMinimiserField,
      P.levelMinimiser_adField h hj]

/-- **`U_{n+1}(e^{i Ad_w B}) = U_{n+1}(e^{iB})^w`** for `w ∈ G`, as gauge fields, on a torus of the
chain which admits the step: the last level of `levelMinimiserField_adField`. -/
theorem chainMinimiserField_adField {n m : ℕ}
    (h : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)) (w : G.carrier)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    P.chainMinimiserField n m (adField G.lieInput_of_compactSpace _ w B) =
      (P.chainMinimiserField n m B).gauge fun _ ↦ w :=
  P.levelMinimiserField_adField h le_rfl w B

/-- **`U_{j+1}(e^{i hB}) = (ĥ⁻¹ U_{j+1}(e^{iB}))^u` with `u ∈ 𝒢_𝐁`** (Core, the proof of
`prop:polarisation`(ii), `thm:minimiser`(ii)) at every level of the tori of the chain which admit
the step (`torusMovedMinimiser_latticeSymm`): the sequences of the torus fit the numbers of the
setting (`fitsBlock_of_admitsStep`). -/
theorem levelMinimiser_latticeSymm {n m j : ℕ}
    (hm : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)) (hj : j ≤ n)
    (h : LatticeSymm ((P.chainScales n m).cellNum (j + 1)))
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) → LieSpace G.lieInput_of_compactSpace) :
    ∃ u ∈ (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (j + 1)
        (Nat.succ_le_succ hj)).detGauges G,
      P.levelMinimiser n m j hj (h.fieldEquiv _ B) =
        (AverageHolo.act
          (((P.chainScales n m).cells (j + 1) (Nat.succ_le_succ hj)).liftSymm h)⁻¹.bond
          (P.levelMinimiser n m j hj B)).gauge fun x ↦ (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
  have hK : P.K.Fits (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (j + 1)
      (Nat.succ_le_succ hj)) := P.fitsBlock_of_admitsStep hm _
  exact torusMovedMinimiser_latticeSymm hK.two_mul_L_le (P.isMinimalOrbit.minimalOrbit_univ hK)
    P.K.a₁v_pos.le h B

end ZeroCouplingSetting

/-! ### The symmetries of the functionals of the levels -/

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- **A property of the steps with small regular data holds at the point of the step at the data
`e^{iB}`, for `B` near `0`** (Core, `def:step-setting`, `def:polarisation`): for every setting, at
every level `j + 1 ≤ n + 1` of every torus of the chain which admits the step `n + 1`, a property
which holds eventually along `StepPoint.smallRegularSteps` holds at the point of the step at the
data `e^{iB}` (`ZeroCouplingSetting.levelStepPoint`) for `B` near `0`, for some constant `ε` of the
regularity of the data.  The data `e^{iB}` are regular with every constant `ε > 0` for `B` near
`0`, and with `ε` so small that `4 B₃ ε ≤ a^v_1` and `2 B₃ ε ≤ α`, `α` the number of the property,
that point is in the setting of a step for `M_c = L^e`
(`ZeroCouplingSetting.eventually_isStepSetting_levelStepPoint`). -/
theorem ZeroCouplingSetting.exists_eventually_levelStepPoint (P : ZeroCouplingSetting G L)
    {Q : StepPoint G → Prop}
    (hQ : ∀ᶠ p in StepPoint.smallRegularSteps P.isLogRadius G.lieInput_of_compactSpace L, Q p)
    {n m j : ℕ} (hm : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)) (hj : j ≤ n) :
    ∃ ε : ℝ, ∀ᶠ B in 𝓝 0, Q (P.levelStepPoint n m j hj B ε) := by
  obtain ⟨α, hα, h⟩ := StepPoint.eventually_smallRegularSteps_iff.1 hQ
  have hB₃ : 0 < P.K.B₃ := P.K.B₃_pos
  -- the constant of the regularity of the data
  set ε := min (P.K.a₁v / (4 * P.K.B₃)) (α / (2 * P.K.B₃))
  have hε : 0 < ε := lt_min (div_pos P.K.a₁v_pos (by positivity)) (div_pos hα (by positivity))
  have h₄ : 4 * P.K.B₃ * ε ≤ P.K.a₁v := by
    have := min_le_left (P.K.a₁v / (4 * P.K.B₃)) (α / (2 * P.K.B₃))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have h₂ : 2 * P.K.B₃ * ε ≤ α := by
    have := min_le_right (P.K.a₁v / (4 * P.K.B₃)) (α / (2 * P.K.B₃))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hLe : L ≤ L ^ P.e := Nat.le_self_pow (by have := P.eM₁_le; have := P.K.two_le_eM₁; omega) L
  refine ⟨ε, ?_⟩
  filter_upwards [P.eventually_isStepSetting_levelStepPoint hm hj le_rfl hε h₄] with B hB
  have hεa : ε ≤ P.K.a₁v := by nlinarith [P.K.one_le_B₃]
  exact h (P.levelStepPoint n m j hj B ε) rfl _ hB hLe hB₃.le hεa h₂

/-- **`U_{i+1}(e^{iB})` has small plaquettes for `B` near `0`** (Core `thm:minimiser`(i) at the data
`e^{iB}`, `def:regular-fields`(i)), for every setting, at every level `i + 1 ≤ n + 1` of every torus
of the chain which admits the step `n + 1`, and every `a > 0`: for `B` near `0`, the moved
minimiser `U_{i+1}(e^{iB})`, as a gauge field (`levelMinimiserField`), has its plaquettes with
corners in `Ω_l` at most `a (a₀/a_l)²` at every order `l ≤ k` (`Ω_l = 𝕋` for `l ≤ i + 1`, `∅`
above).  For `B` near `0` the point of the step at the data
`e^{iB}` is in the setting of a step with small regular data
(`ZeroCouplingSetting.exists_eventually_levelStepPoint`), where the background has small plaquettes
(`StepPoint.eventually_hasSmallPlaquettes_stepBackgroundField`).  This is the input of the
statements about the forms of every step `j ≤ i` at `U_{i+1}(e^{iB})`. -/
theorem ZeroCouplingSetting.eventually_hasSmallPlaquettes_levelMinimiserField
    (P : ZeroCouplingSetting G L) {n m i : ℕ}
    (hm : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)) (hi : i ≤ n) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ B in 𝓝 0, ∀ l ≤ (P.chainScales n m).k,
      (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (i + 1)
        (Nat.succ_le_succ hi)).HasSmallPlaquettes l (P.levelMinimiserField n m i hi B) a := by
  obtain ⟨ε, h⟩ := P.exists_eventually_levelStepPoint
    (StepPoint.eventually_hasSmallPlaquettes_stepBackgroundField ha) hm hi
  exact h.mono fun _ hB ↦ hB.2

/-- **The domains of the torus sequences increase with the order**: `Ω_l` of the torus sequence of
the order `p` lies in `Ω_l` of that of the order `q ≥ p` (both are `𝕋` up to their orders, `∅`
above). -/
theorem DomainSeq.torus_Ω_subset_of_le {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {p q : ℕ}
    {hp : p ≤ S.k} {hq : q ≤ S.k} (h : p ≤ q) (l : ℕ) :
    (DomainSeq.torus S e he R p hp).Ω l ⊆ (DomainSeq.torus S e he R q hq).Ω l := by
  rw [← DomainSeq.truncate_torus hq h]
  exact DomainSeq.truncate_Ω_subset p l

/-- **The transports read by the form of the step `j` are means at `U_{i+1}(e^{iB})`, `j ≤ i`, for
`B` near `0`** (Core `def:unit-form`, `lem:moved-transports`(iii), `lem:group-mean` at the
configuration `U_{i+1}(e^{iB})`), for every setting, at every level `i + 1 ≤ n + 1` of every torus
of the chain which admits the step `n + 1`: the hypothesis of the gauge invariance of `Z^{(j)}`
(`gaussianNormalisation_gauge`) at the moved minimiser of a higher level, as in the Gaussian total
(`gaussianTotal`, `i = n`).  For `B` near `0` the plaquettes of `U_{i+1}(e^{iB})` are at most
`α/2`, `α = meanTransportConst G r L` (`eventually_hasSmallPlaquettes_levelMinimiserField`), and
the transports read by the form of a step at a field with small plaquettes are means
(`DomainSeq.stepData_hasMeanTransports_of_hasSmallPlaquettes`).  The neighbourhood of `0` depends on
the setting, which is all the statement asks. -/
theorem eventually_hasMeanTransports_levelUnitData_levelMinimiser_of_le
    (P : ZeroCouplingSetting G L) {n m i j : ℕ}
    (hm : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)) (hi : i ≤ n) (hj : j ≤ i) :
    ∀ᶠ B in 𝓝 0, (P.levelUnitData n m j (hj.trans hi)
      (P.levelMinimiser n m i hi B)).HasMeanTransports := by
  have hα := meanTransportConst_pos G P.isLogRadius.pos (P.chainScales n m).L_pos
  have hK : P.K.Fits (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (j + 1)
      (Nat.succ_le_succ (hj.trans hi))) := P.fitsBlock_of_admitsStep hm _
  have hjk : j + 1 ≤ (P.chainScales n m).k := Nat.succ_le_succ (hj.trans hi)
  filter_upwards [P.eventually_hasSmallPlaquettes_levelMinimiserField hm hi (half_pos hα)] with B hB
  exact DomainSeq.stepData_hasMeanTransports_of_hasSmallPlaquettes _ P.isLogRadius
    hK.two_mul_L_le hjk (half_pos hα).le (by linarith)
    (fun l hl ↦ (hB l (by omega)).of_Ω_subset
      (DomainSeq.torus_Ω_subset_of_le (Nat.succ_le_succ hj) l)) _

/-- **The transports read by the form of the step are means at `U_{j+1}(e^{iB})`, for `B` near
`0`** (Core `def:unit-form`, `lem:moved-transports`(iii), `lem:group-mean` at the background of the
data `e^{iB}`), for every setting, at every level `j + 1 ≤ n + 1` of every torus of the chain which
admits the step `n + 1`: the hypothesis of the gauge invariance of `Z^{(j)}`
(`gaussianNormalisation_gauge`).  The case `i = j` of
`eventually_hasMeanTransports_levelUnitData_levelMinimiser_of_le`. -/
theorem eventually_hasMeanTransports_levelUnitData_levelMinimiser (P : ZeroCouplingSetting G L)
    {n m j : ℕ} (hm : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)) (hj : j ≤ n) :
    ∀ᶠ B in 𝓝 0, (P.levelUnitData n m j hj (P.levelMinimiser n m j hj B)).HasMeanTransports :=
  eventually_hasMeanTransports_levelUnitData_levelMinimiser_of_le P hm hj le_rfl

/-- **The loops of the average `V^{(j)}` of `U_{i+1}(e^{iB})`, `j ≤ i`, lie strictly inside the
ball, for `B` near `0`** (Core `lem:average-domain`(i), `lem:unit-average-bond` at the configuration
`U_{i+1}(e^{iB})`, the regime of `lem:permuted-grid-maps`), for every setting, at every level
`i + 1 ≤ n + 1` of every torus of the chain which admits the step `n + 1`: the hypothesis of the
invariance of `Z^{(j)}` under the symmetries of the lattice (`gaussianNormalisation_latticeSymm`)
at the moved minimiser of a higher level, as in the Gaussian total (`gaussianTotal`, `i = n`).  For
`B` near `0` the plaquettes of `U_{i+1}(e^{iB})` are small
(`eventually_hasSmallPlaquettes_levelMinimiserField`), so that at every bond of `𝖼(𝕋)`, which are
all the bonds of `T^{(j+1)}`, the average `V^{(j)}` satisfies the hypothesis of
`lem:unit-average-bond` (`DomainSeq.exists_isNearTrivialWith_stepData`), and its loops lie strictly
inside the ball (`IsNearTrivialWith.avgLoopsLtAt`). -/
theorem eventually_avgLoopsLtIn_levelUnitData_levelMinimiser_of_le (P : ZeroCouplingSetting G L)
    {n m i j : ℕ} (hm : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)) (hi : i ≤ n)
    (hj : j ≤ i) :
    ∀ᶠ B in 𝓝 0, (P.levelUnitData n m j (hj.trans hi)
      (P.levelMinimiser n m i hi B)).config.AvgLoopsLtIn P.r (P.chainScales n m).L := by
  obtain ⟨β, hβ, hstep⟩ := DomainSeq.exists_isNearTrivialWith_stepData (G := G) (N := N)
    P.isLogRadius L
  have hjk : j + 1 ≤ (P.chainScales n m).k := Nat.succ_le_succ (hj.trans hi)
  have hK : P.K.Fits (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (j + 1)
      hjk) := P.fitsBlock_of_admitsStep hm _
  filter_upwards [P.eventually_hasSmallPlaquettes_levelMinimiserField hm hi hβ] with B hB μ y
  obtain ⟨u, A, hnear, -⟩ := hstep rfl _ hK.two_mul_L_le hjk _ hβ.le le_rfl
    ((hB j (by omega)).of_Ω_subset
      (DomainSeq.torus_Ω_subset_of_le (hp := hjk) (Nat.succ_le_succ hj) j)) _ (μ, y) (by simp)
  exact hnear.avgLoopsLtAt P.isLogRadius (P.chainScales n m).odd_L
    ((P.chainScales n m).two_le_cellNum _)
    (unitNearRadius_le_unitRadius P.isLogRadius.pos (P.chainScales n m).L_pos)

/-- **The loops of the average `V^{(j)}` of `U_{j+1}(e^{iB})` lie strictly inside the ball, for `B`
near `0`** (Core `lem:average-domain`(i), `lem:unit-average-bond` at the background of the data
`e^{iB}`, the regime of `lem:permuted-grid-maps`), for every setting, at every level
`j + 1 ≤ n + 1` of every torus of the chain which admits the step `n + 1`: the hypothesis of the
invariance of `Z^{(j)}` under the symmetries of the lattice (`gaussianNormalisation_latticeSymm`).
The case `i = j` of `eventually_avgLoopsLtIn_levelUnitData_levelMinimiser_of_le`. -/
theorem eventually_avgLoopsLtIn_levelUnitData_levelMinimiser (P : ZeroCouplingSetting G L)
    {n m j : ℕ} (hm : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)) (hj : j ≤ n) :
    ∀ᶠ B in 𝓝 0, (P.levelUnitData n m j hj (P.levelMinimiser n m j hj B)).config.AvgLoopsLtIn
      P.r (P.chainScales n m).L :=
  eventually_avgLoopsLtIn_levelUnitData_levelMinimiser_of_le P hm hj le_rfl

/-- **The functionals of the levels are invariant under the constant gauge transformations** near
`0`, for every setting, at every level `j + 1 ≤ n + 1` of every torus of the chain which admits the
step `n + 1`: the hypothesis of `polarisation_single_single`.  This is the invariance of the
function itself, stronger than the source's statement, which is about its polarisation (Core
`def:polarisation`(ii): `Π` is a multiple of the trace form).  The data `e^{i Ad_w B}` are the
transform of `e^{iB}` by the constant `w`, so `U_{j+1}(e^{i Ad_w B})` is the transform of
`U_{j+1}(e^{iB})` by `w` (`ZeroCouplingSetting.levelMinimiser_adField`), and `Z^{(j)}` is invariant
under it where the transports are means (`gaussianNormalisation_gauge`,
`eventually_hasMeanTransports_levelUnitData_levelMinimiser`). -/
theorem levelFunction_comp_adField (P : ZeroCouplingSetting G L) {n m : ℕ}
    (hm : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)) (j : Fin (n + 1)) (w : G.carrier) :
    P.levelFunction n m j ∘ adField G.lieInput_of_compactSpace _ w =ᶠ[𝓝 0]
      P.levelFunction n m j := by
  filter_upwards [eventually_hasMeanTransports_levelUnitData_levelMinimiser P hm j.is_le]
    with B hB
  simp only [Function.comp_apply, ZeroCouplingSetting.levelFunction_apply]
  rw [P.levelMinimiser_adField hm j.is_le]
  exact congrArg Real.log (gaussianNormalisation_gauge _ hB fun _ ↦ w.2)

/-- **`F_m` is invariant under the constant gauge transformations** near `0`, for every setting,
on every torus of the chain which admits the step `n + 1`: the last level of
`levelFunction_comp_adField`. -/
theorem zeroCouplingFunction_comp_adField (P : ZeroCouplingSetting G L) {n m : ℕ}
    (hm : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)) (w : G.carrier) :
    P.chainFunction n m ∘ adField G.lieInput_of_compactSpace _ w =ᶠ[𝓝 0] P.chainFunction n m :=
  levelFunction_comp_adField P hm (Fin.last n) w

/-- **`Z^{(j)}(U_{i+1}(e^{iB}))`, `j ≤ i`, is invariant under the symmetries of `T^{(i+1)}`** near
`0` (Core, the proof of `prop:polarisation`(ii), at the step `j` and the level `i + 1`), for every
setting, at every level `i + 1 ≤ n + 1` of every torus of the chain which admits the step `n + 1`:
for every isometry `h` of the lattice `T^{(i+1)}` (`LatticeSymm`), acting on the unit fields by
`LatticeSymm.fieldEquiv`, `Z^{(j)}(U_{i+1}(e^{i hB})) = Z^{(j)}(U_{i+1}(e^{iB}))` for `B` near `0`.
The case `j = i` is the invariance of the functional of the level
(`levelFunction_comp_latticeSymm`), the case `i = n` that of the terms of the Gaussian total
(`gaussianTotal_comp_latticeSymm`).

The proof is the Core's: `U_{i+1}(e^{i hB}) = (ĥ⁻¹U_{i+1}(e^{iB}))^u` with `u ∈ 𝒢_𝐁`
(`ZeroCouplingSetting.levelMinimiser_latticeSymm`), `ĥ` the lift of `h` to the fine lattice
(`CubeGrid.liftSymm`); `Z^{(j)}` is gauge invariant (`gaussianNormalisation_gauge`, at
`U_{i+1}(e^{i hB})`, where the transports are means since `hB` is near `0`,
`eventually_hasMeanTransports_levelUnitData_levelMinimiser_of_le`) and invariant under `ĥ⁻¹`
(`gaussianNormalisation_latticeSymm`, at `U_{i+1}(e^{iB})`, where moreover the loops of `V^{(j)}`
lie strictly inside the ball, `eventually_avgLoopsLtIn_levelUnitData_levelMinimiser_of_le`; the
transports are means at `ĥ⁻¹U_{i+1}(e^{iB})` since they are at its gauge transform
`U_{i+1}(e^{i hB})`, `hasMeanTransports_torusUnitData_gauge_iff`).  The
symmetry `ĥ⁻¹` of the fine lattice is the lift of a symmetry of `T^{(j+1)}`: the refinement of
`h⁻¹` to the cells of the order `j + 1` (`CubeGrid.refineSymm`), which has the same lift
(`CubeGrid.liftSymm_refineSymm`; the cells of the order `j + 1` refine those of the order `i + 1`,
`Scales.cells_side_dvd_cells`). -/
theorem levelNormalisation_levelMinimiser_comp_latticeSymm (P : ZeroCouplingSetting G L)
    {n m i j : ℕ} (hm : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)) (hi : i ≤ n)
    (hj : j ≤ i) (h : LatticeSymm ((P.chainScales n m).cellNum (i + 1))) :
    (fun B ↦ P.levelNormalisation n m j (hj.trans hi) (P.levelMinimiser n m i hi B)) ∘
        h.fieldEquiv (LieSpace G.lieInput_of_compactSpace) =ᶠ[𝓝 0]
      fun B ↦ P.levelNormalisation n m j (hj.trans hi) (P.levelMinimiser n m i hi B) := by
  have hmean := eventually_hasMeanTransports_levelUnitData_levelMinimiser_of_le P hm hi hj
  have hcont : Tendsto (h.fieldEquiv (LieSpace G.lieInput_of_compactSpace)) (𝓝 0) (𝓝 0) := by
    simpa using (h.fieldEquiv (LieSpace G.lieInput_of_compactSpace)).continuous.tendsto 0
  filter_upwards [hmean, hcont.eventually hmean,
    eventually_avgLoopsLtIn_levelUnitData_levelMinimiser_of_le P hm hi hj] with B h₁ h₂ h₃
  obtain ⟨u, -, hU⟩ := P.levelMinimiser_latticeSymm hm hi h B
  simp only [Function.comp_apply]
  rw [hU] at h₂ ⊢
  have e := gaussianNormalisation_gauge _ h₂ (u := fun x ↦ ((u x : G.carrier) : _)⁻¹)
    fun x ↦ G.carrier.inv_mem (u x).2
  rw [RelativeAverage.gauge_gauge_inv] at e
  refine e.symm.trans ?_
  -- the transports are means at `ĥ⁻¹U_{i+1}(e^{iB})`, since they are at its gauge transform
  replace h₂ := (hasMeanTransports_torusUnitData_gauge_iff _ fun x ↦ (u x).2).1 h₂
  -- `ĥ⁻¹` is the lift of the refinement of `h⁻¹` to the cells of the order `j + 1`; the grids are
  -- given explicitly, since `(S.cells p).num` is `S.cellNum p` only up to unfolding
  have hd : ((P.chainScales n m).cells (j + 1) (Nat.succ_le_succ (hj.trans hi))).side ∣
      ((P.chainScales n m).cells (i + 1) (Nat.succ_le_succ hi)).side :=
    (P.chainScales n m).cells_side_dvd_cells _ _ (Nat.succ_le_succ hj)
  rw [show (((P.chainScales n m).cells (i + 1) (Nat.succ_le_succ hi)).liftSymm h)⁻¹ =
      ((P.chainScales n m).cells (j + 1) (Nat.succ_le_succ (hj.trans hi))).liftSymm
        (CubeGrid.refineSymm _ ((P.chainScales n m).cells (i + 1) (Nat.succ_le_succ hi)) h⁻¹) by
    rw [CubeGrid.liftSymm_refineSymm _ hd]
    exact (CubeGrid.liftSymm_inv ((P.chainScales n m).cells (i + 1) (Nat.succ_le_succ hi)) h).symm]
    at h₂ ⊢
  exact gaussianNormalisation_latticeSymm _ P.isLogRadius (GField.isGField_toConfig _) h₁ h₃ _ h₂

/-- **The functionals of the levels are invariant under the symmetries of their lattices** near
`0` (Core `prop:polarisation`(ii), at every level), for every setting: at every level
`j + 1 ≤ n + 1` of every torus of the chain which admits the step `n + 1`, for every isometry
`h(x) = O x + t` of the lattice `T^{(j+1)}` (`LatticeSymm`), `f_{j+1} ∘ h = f_{j+1}` near `0`, `h`
acting on the unit fields by `LatticeSymm.fieldEquiv`; the hypothesis of
`polarisationCoeff_latticeSymm`.  This is the
invariance of the function itself, stronger than the source's statement, which is about its
polarisation (Core `prop:polarisation`(ii): "`Π(rb, rb') = Π(b, b')` for the isometries `r` of
the torus which preserve `T^{(j)}`").  These are the symmetries of `T^{(j+1)}`, lifted to the fine
lattice as `ĥ(x) = O x + L^{j+1} t` (`CubeGrid.liftSymm`): the cells of every scale `i ≤ j + 1`
are centred at the multiples of `L^i` (`L` odd), which the lift preserves (`CubeGrid.refineSymm`).

The proof is the Core's (`levelNormalisation_levelMinimiser_comp_latticeSymm` at `i = j`):
`U_{j+1}(e^{i hB}) = (ĥ⁻¹U_{j+1}(e^{iB}))^u` with `u ∈ 𝒢_𝐁`
(`ZeroCouplingSetting.levelMinimiser_latticeSymm`), `Z^{(j)}` is gauge invariant
(`gaussianNormalisation_gauge`, at `U_{j+1}(e^{i hB})`, where the transports are means since `hB`
is near `0`) and invariant under `ĥ⁻¹` (`gaussianNormalisation_latticeSymm`, at
`U_{j+1}(e^{iB})`).  The translations need no independence of `Z^{(j)}` from the placement of
the grids `π^M_j` (ledger #243): the domains of the torus sequence are `𝕋` or `∅`.  As in the
source (the proof of Supplement `S-prop:gaussian-total`), the level `j + 1` lives on the torus `𝕋`
of the step `n + 1`. -/
theorem levelFunction_comp_latticeSymm (P : ZeroCouplingSetting G L) {n m : ℕ}
    (hm : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)) (j : Fin (n + 1))
    (h : LatticeSymm ((P.chainScales n m).cellNum (j + 1))) :
    P.levelFunction n m j ∘ h.fieldEquiv (LieSpace G.lieInput_of_compactSpace) =ᶠ[𝓝 0]
      P.levelFunction n m j :=
  (levelNormalisation_levelMinimiser_comp_latticeSymm P hm j.is_le le_rfl h).mono fun B hB ↦ by
    simpa only [Function.comp_apply, ZeroCouplingSetting.levelFunction_apply] using
      congrArg Real.log hB

/-- **`F_m` is invariant under the symmetries of `T^{(n+1)}`** near `0`, for every setting, on
every torus of the chain which admits the step `n + 1`: the last level of
`levelFunction_comp_latticeSymm`. -/
theorem zeroCouplingFunction_comp_latticeSymm (P : ZeroCouplingSetting G L) {n m : ℕ}
    (hm : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1))
    (h : LatticeSymm ((P.chainScales n m).cellNum (n + 1))) :
    P.chainFunction n m ∘ h.fieldEquiv (LieSpace G.lieInput_of_compactSpace) =ᶠ[𝓝 0]
      P.chainFunction n m :=
  levelFunction_comp_latticeSymm P hm (Fin.last n) h

/-- **The functionals of the levels are invariant under the translations** near `0` (Core
`prop:polarisation`(ii) for the translations), for every setting, at every level `j + 1 ≤ n + 1` of
every torus of the chain which admits the step `n + 1`: the hypothesis of
`polarisationCoeff_translate`; the case of the translations of `levelFunction_comp_latticeSymm`
(`LatticeSymm.fieldEquiv_translation`). -/
theorem levelFunction_comp_translateBond (P : ZeroCouplingSetting G L) {n m : ℕ}
    (hm : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)) (j : Fin (n + 1))
    (a : Site ((P.chainScales n m).cellNum (j + 1))) :
    P.levelFunction n m j ∘ permField _ (translateBond a) 1 =ᶠ[𝓝 0] P.levelFunction n m j := by
  simpa only [LatticeSymm.fieldEquiv_translation] using
    levelFunction_comp_latticeSymm P hm j (LatticeSymm.translation a)

/-- **`F_m` is invariant under the translations of `T^{(n+1)}`** near `0`, for every setting, on
every torus of the chain which admits the step `n + 1`: the last level of
`levelFunction_comp_translateBond`. -/
theorem zeroCouplingFunction_comp_translateBond (P : ZeroCouplingSetting G L) {n m : ℕ}
    (hm : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1))
    (a : Site ((P.chainScales n m).cellNum (n + 1))) :
    P.chainFunction n m ∘ permField _ (translateBond a) 1 =ᶠ[𝓝 0] P.chainFunction n m :=
  levelFunction_comp_translateBond P hm (Fin.last n) a

end CoreLean.WilsonLoop
