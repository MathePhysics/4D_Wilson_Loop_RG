module

public import CoreLean.WilsonLoop.Core.BlochNormalisationDilation
public import CoreLean.WilsonLoop.Core.BlochNormalisationGauge
public import CoreLean.WilsonLoop.Core.BlochNormalisationTranslation
public import CoreLean.WilsonLoop.Core.LevelBlochTranslations
public import CoreLean.WilsonLoop.Core.LevelOperatorCovariance

/-!
# The terms of the current of the chain at translated and gauge transformed configurations

Supplement `S-sec:symbols` ("Cosets": "every operator above is a translation-covariant function of
the background"), `S-prop:current-total` ("The lift": "the functional `𝒥^{(j)}` is invariant under
the gauge transformations with values in `G`") and Step 2 of `S-prop:one-loop-window`: the term
`𝒥^{(j)}_𝒪 = log Z^{(j)}_𝒪 - (F_{j+1,𝒪} - F_{j,𝒪})` of the current of the level `j` of the chain
on a Bloch block (`levelBlochCurrentTerm`) is unchanged when the configuration of the fine lattice
is moved by the lift of a translation of `T^{(j+1)}`, or by a gauge transformation whose
conjugations commute with the translations `T_p` of the cosets, where the normalisation of the
step on the block is.  The data of the levels at the moved configuration are conjugate to those
at the configuration (`isLevelConjugate_translate`, `isLevelConjugate_gauge`), so the functionals
of the levels on the blocks agree (`IsLevelConjugate.blochCurrentTerm_eq`).

The translations of `T^{(J)}` act on every level `T^{(i)}`, `i ≤ J`, of upstream's tower through
the centres of the cells (`Scales.towerCentreHom`, from `Scales.cellCentreHom`); the steps carry
them to each other (`Scales.up_towerCentreHom`), and the lift of the translation by `a` to the
fine lattice is the translation by `towerCentreHom 0 a` of the configuration read on the tower
(`ZeroCouplingSetting.towerConfig_liftTranslate`).

## Main definitions

* `CoreLean.WilsonLoop.Scales.towerCentreHom S hJ i`: the translations of `T^{(J)}` read on the
  lattice `T^{(i)}` of upstream's tower, `i ≤ J ≤ k`; `0` above `J`.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.fineTranslationHom P n m`: the translations of
  `T^{(n+1)}` read on the fine lattice.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.liftTranslate P n m hJ a U`: the fine configuration `U`
  moved by the lift of the translation by `a ∈ T^{(J)}`.

## Main statements

* `ZeroCouplingSetting.levelBlochCurrentTerm_liftTranslate`: `𝒥^{(j)}_𝒪` at the
  lift of a translation of `T^{(j+1)}`.
* `ZeroCouplingSetting.levelBlochCurrentTerm_gauge`, `levelBlochCurrentTerm_gauge_const`:
  `𝒥^{(j)}_𝒪` at a gauge transform, and at a constant one.
* `ZeroCouplingSetting.levelBlochLogNormalisation_gauge`, `levelBlochLogNormalisation_gauge_const`:
  the restriction of `log Z^{(j)}` to a block at a gauge transform whose conjugation commutes with
  `T_p`, and at a constant one; `levelBlochLogNormalisation_gauge_of_add_centre`, the hypothesis
  read on the fine lattice (`UnitFormData.blochLogNormalisation_gauge`; the values of the gauge
  transformation at the sites of the levels are translation covariant,
  `Scales.unitGauge_add_scaleSite`).
* `ZeroCouplingSetting.levelBlochLogNormalisation_liftTranslate`: the restrictions of
  `log Z^{(j)}` to the blocks are invariant under the lifts of the translations
  (`blochLogNormalisation_torusUnitData_liftTranslation`).

At the configuration in the Landau gauge near `0` their users combine these with
`eventually_levelLandauConfig_adField` (it is covariant under the constant gauge transformations,
`Core/LevelLandauConfigAd.lean`) and
`ZeroCouplingSetting.eventually_stepTransportsGood_levelLandauConfig` (the steps of the levels read
means, `Core/LevelLandauConfigMeans.lean`).

## References

* Supplement `S-sec:symbols` ("Cosets"), `S-eq:current-term`, `S-prop:current-total`,
  `S-prop:one-loop-window` (Step 2).
* Core `def:lattices`, `lem:average`(iii), (iv), `thm:background-field`.
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup MultiscaleAverages StraightExtension

/-! ### The translations of a coarse lattice on the tower -/

namespace Scales

variable (S : Scales) {i J : ℕ}

/-- **The translations of `T^{(J)}` read on the lattice `T^{(i)}` of upstream's tower**
(Core `def:lattices`; Supplement `S-sec:symbols`, "Cosets"): for `i ≤ J ≤ k`, the point of
`T^{(i)}` at the centre of the cell of `a ∈ T^{(J)}` (`Scales.cellCentreHom`), which is
`L^{J-i} a`, read on the lattice `nn i` of the tower; `0` above `J`.  The steps carry the family
to itself (`up_towerCentreHom`), and on the fine lattice it is the centre of the cell of `a`
(`towerCentreHom_zero`). -/
def towerCentreHom (hJ : J ≤ S.k) (i : ℕ) :
    Site (S.cellNum J) →+ Site (nn S.blockRadius S.mT S.k i) :=
  if hi : i ≤ J then
    (Site.castAddEquiv (S.cellNum_eq_nn (hi.trans hJ))).toAddMonoidHom.comp
      (S.cellCentreHom hi hJ)
  else 0

/-- `towerCentreHom i a`, `i ≤ J`, is the point of `T^{(i)}` at the centre of the cell of `a`. -/
theorem towerCentreHom_apply (hJ : J ≤ S.k) (hi : i ≤ J) (a : Site (S.cellNum J)) :
    S.towerCentreHom hJ i a = (S.cellCentreHom hi hJ a).cast (S.cellNum_eq_nn (hi.trans hJ)) := by
  simp only [towerCentreHom, hi, ↓reduceDIte]
  rfl

/-- **The steps carry the translations of `T^{(J)}` on the levels to each other**: `L` times the
reading on `T^{(i+1)}` is the reading on `T^{(i)}`, `i < J` (`up_cast_cellCentreHom_succ`). -/
theorem up_towerCentreHom (hJ : J ≤ S.k) (hi : i < J) (a : Site (S.cellNum J)) :
    up S.blockRadius S.mT S.k i (S.towerCentreHom hJ (i + 1) a) = S.towerCentreHom hJ i a := by
  rw [S.towerCentreHom_apply hJ hi, S.towerCentreHom_apply hJ hi.le]
  exact S.up_cast_cellCentreHom_succ hi hJ a

/-- **On the fine lattice the reading of `a` is the centre of its cell**, read on the lattice
`T^{(0)}` of the tower along `size = nn 0`. -/
theorem towerCentreHom_zero (hJ : J ≤ S.k) (a : Site (S.cellNum J)) :
    S.towerCentreHom hJ 0 a = ((S.cells J hJ).centre a).cast S.size_eq_nn := by
  have hx : S.cellCentreHom (Nat.zero_le J) hJ a =
      ((S.cells J hJ).centre a).cast S.cellNum_zero.symm :=
    (S.eq_cellCentreHom_iff.2 (S.centre_cells_zero_cast _)).symm
  rw [S.towerCentreHom_apply hJ (Nat.zero_le J), hx, Site.cast_cast]

/-- **The values of a gauge transformation at the sites of `T^{(n)}` are translation covariant**:
at the site `x + L a` of the unit lattice of `T^{(n+1)}`, `a ∈ T^{(n+1)}`, the values of `u` at
the centres of the cells of the order `n` (`Scales.unitGauge`) are those of the translate of `u` by
the centre of the cell of `a` at `x` (`CubeGrid.centre_add`, `centre_scaleSite`). -/
theorem unitGauge_add_scaleSite {α : Type*} {n : ℕ} (hn : n + 1 ≤ S.k) (u : Site S.size → α)
    (x : Site (S.L * S.cellNum (n + 1))) (a : Site (S.cellNum (n + 1))) :
    S.unitGauge n hn u (x + scaleSite S.L a) =
      S.unitGauge n hn (fun z ↦ u (z + (S.cells (n + 1) hn).centre a)) x := by
  refine congrArg u ?_
  have hc : S.L * S.cellNum (n + 1) = (S.cells n (by omega)).num := S.L_mul_cellNum_succ (by omega)
  change (S.cells n (by omega)).centre ((x + scaleSite S.L a).cast hc) =
    (S.cells n (by omega)).centre (x.cast hc) + _
  rw [Site.cast_add, CubeGrid.centre_add, Site.cast_eq_natCast_val hc (scaleSite S.L a)]
  exact congrArg _ (centre_scaleSite n hn a)

end Scales

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-- **The translations of `T^{(n+1)}` on the tower are the readings of the centres of the top
lattice** (`Scales.towerCentreHom` at `J = n + 1`). -/
theorem towerTranslationHom_eq_towerCentreHom (n m : ℕ) :
    P.towerTranslationHom n m =
      (P.chainScales n m).towerCentreHom (P.succ_le_chainScales_k m (Fin.last n)) :=
  rfl

/-- **The translations of `T^{(n+1)}` read on the fine lattice** of the torus `𝕋_m` of the chain of
the step `n + 1`: the centres `a ↦ L^{n+1} a` of the cells (`Scales.cellCentreHom_apply`). -/
abbrev fineTranslationHom (n m : ℕ) :
    Site ((P.chainScales n m).cellNum (n + 1)) →+ Site ((P.chainScales n m).cellNum 0) :=
  (P.chainScales n m).cellCentreHom (Nat.zero_le (n + 1)) (P.succ_le_chainScales_k m (Fin.last n))

/-- **The translations of `T^{(n+1)}` on the lattice of the tower at the level `0` are those on the
fine lattice**: `towerTranslationHom n m 0`, which reads the centres of the cells on the lattice
`levelSize n m 0` of upstream's tower, is `fineTranslationHom n m` followed by the identification
of the fine lattice of the chain with that lattice (`Site.castAddEquiv`); the pointwise form through
the centres of the cells is `towerTranslationHom_zero`. -/
theorem towerTranslationHom_zero_eq_comp (n m : ℕ) :
    P.towerTranslationHom n m 0 =
      (Site.castAddEquiv (Scales.cellNum_eq_nn (P.le_chainScales_k m (Nat.zero_le (n + 1))))
        ).toAddMonoidHom.comp (P.fineTranslationHom n m) :=
  dite_eq_left (Nat.zero_le _)

/-! ### The levels at the lift of a translation -/

/-- **The lift of the translation by `a ∈ T^{(J)}` acting on a fine configuration** (Core
`def:lattices`; Supplement `S-sec:symbols`, "Cosets"): the pull-back of `U` along the inverse of
the lift `ĥ` of the translation to the fine lattice (`CubeGrid.liftSymm`), which is the translate
of `U` by the centre of the cell of `a` (`liftTranslate_eq_translate`).  It is the configuration
which `levelLandauConfig_translate` produces from the translated field. -/
def liftTranslate (n m : ℕ) {J : ℕ} (hJ : J ≤ (P.chainScales n m).k)
    (a : Site ((P.chainScales n m).cellNum J)) (U : Config N (P.chainScales n m).size) :
    Config N (P.chainScales n m).size :=
  AverageHolo.act (((P.chainScales n m).cells J hJ).liftSymm (LatticeSymm.translation a))⁻¹.bond U

/-- **The lift of a translation is the translate by the centre of the cell of its vector**
(`CubeGrid.act_liftSymm_translation_inv`). -/
theorem liftTranslate_eq_translate {n m J : ℕ} (hJ : J ≤ (P.chainScales n m).k)
    (a : Site ((P.chainScales n m).cellNum J)) (U : Config N (P.chainScales n m).size) :
    P.liftTranslate n m hJ a U = translate U (((P.chainScales n m).cells J hJ).centre a) := by
  have e := CubeGrid.act_liftSymm_translation_inv ((P.chainScales n m).cells J hJ) a U
  rw [liftTranslate, e]

/-- **The lift of a translation of `T^{(J)}` translates the configuration read on the tower** by
the reading of its vector on the fine lattice of the tower (`Scales.towerCentreHom_zero`). -/
@[simp]
theorem towerConfig_liftTranslate {n m J : ℕ} (hJ : J ≤ (P.chainScales n m).k)
    (a : Site ((P.chainScales n m).cellNum J)) (U : Config N (P.chainScales n m).size) :
    P.towerConfig n m (P.liftTranslate n m hJ a U) =
      translate (P.towerConfig n m U) ((P.chainScales n m).towerCentreHom hJ 0 a) := by
  rw [liftTranslate_eq_translate, towerConfig, Config.cast_translate, Scales.towerCentreHom_zero]

variable {H : Type*} [AddCommGroup H]

/-- **The data of the levels `i ≤ J` at the lift of a translation of `T^{(J)}` are conjugate to
those at `U`** (Supplement `S-sec:symbols`, "Cosets"; `isLevelConjugate_translate` along the
readings of the centres `Scales.towerCentreHom`), for every family `ψ` of translations of the
levels through which the cosets are taken. -/
theorem isLevelConjugate_liftTranslate {n m J : ℕ}
    (hJ : J ≤ (P.chainScales n m).k) (a : Site ((P.chainScales n m).cellNum J))
    (U : Config N (P.chainScales n m).size) (ψ : ∀ i, H →+ Site (P.levelSize n m i))
    (ψ₀ : AddChar H ℂ) :
    IsLevelConjugate (fun i ↦ bondTranslationRep (ψ i) G.lieInput_of_compactSpace)
      (fun i ↦ siteTranslationRep (ψ i) G.lieInput_of_compactSpace) ψ₀ J
      (P.chainGaugeInvariantHessian n m U)
      (P.chainGaugeInvariantHessian n m (P.liftTranslate n m hJ a U))
      (P.chainLevelGaugeAction n m U) (P.chainLevelGaugeAction n m (P.liftTranslate n m hJ a U))
      (P.chainLevelStep n m U) (P.chainLevelStep n m (P.liftTranslate n m hJ a U)) := by
  have hc := isLevelConjugate_translate G.lieInput_of_compactSpace ψ ψ₀
    (inN := Average.InBall P.r) (log := Average.logU) hJ ((P.chainScales n m).towerCentreHom hJ)
    (fun i hi a ↦ (P.chainScales n m).up_towerCentreHom hJ hi a) (P.towerConfig n m U) a
  rw [← P.towerConfig_liftTranslate hJ a U] at hc
  exact hc

variable [Fintype H]

/-- **The term of the current on a block at the lift of a translation of `T^{(j+1)}`**
(Supplement `S-sec:symbols`, "Cosets", and Step 2 of `S-prop:one-loop-window`): if the
restriction of `log Z^{(j)}` to the block `O` is unchanged by the lift of the translation by `a`,
so is `𝒥^{(j)}_O = log Z^{(j)}_O - (F_{j+1,O} - F_{j,O})`, the data of the levels `i ≤ j + 1` at
the moved configuration being conjugate to those at `U`
(`isLevelConjugate_liftTranslate`). -/
theorem levelBlochCurrentTerm_liftTranslate {n m : ℕ}
    (φ : ∀ j : ℕ, H →+ Site ((P.chainScales n m).cellNum (j + 1)))
    (ψ : ∀ j, H →+ Site (P.levelSize n m j)) (ψ₀ : AddChar H ℂ) {j : ℕ} (hj : j ≤ n)
    (a : Site ((P.chainScales n m).cellNum (j + 1))) (U : Config N (P.chainScales n m).size)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀))
    (hlog : P.levelBlochLogNormalisation n m j hj (φ j) ψ₀
        (P.liftTranslate n m (P.succ_le_chainScales_k m ⟨j, Nat.lt_succ_of_le hj⟩) a U) O =
      P.levelBlochLogNormalisation n m j hj (φ j) ψ₀ U O) :
    P.levelBlochCurrentTerm n m φ ψ ψ₀
        (P.liftTranslate n m (P.succ_le_chainScales_k m ⟨j, Nat.lt_succ_of_le hj⟩) a U) j O =
      P.levelBlochCurrentTerm n m φ ψ ψ₀ U j O :=
  (P.isLevelConjugate_liftTranslate _ a U ψ ψ₀).blochCurrentTerm_eq
    (fun _ ↦ isUnitary_bondTranslationRep) le_rfl (by simpa only [hj, ↓reduceDIte] using hlog)

/-- **The restriction of `log Z^{(j)}` to a block is invariant under the lifts of the translations
of `T^{(j+1)}`** (Supplement `S-sec:symbols`, "Cosets"; Step 2 of `S-prop:one-loop-window`): at a
gauge field `U` with values in `G`.

The lift of the translation by `a` is the pull-back along the lift of the translation by `-a`
(`CubeGrid.liftSymm_inv`, `LatticeSymm.translation_inv`), at which the data of the step have the
translated average and the pulled-back form, so that the maps of the central bonds and the forms
`Γ` at the two configurations are conjugate by translations, which commute with `T_p`
(`blochLogNormalisation_torusUnitData_liftTranslation`).  Neither a bound on the loops of the
average nor mean transports are needed: a translation keeps the orientation of every bond and
carries every path of the blocks, so it carries the left side of `eq:unit-average` and the
gauge-fixing form at every configuration (`isUnitAvgLogCovariant_translation`,
`unitGaugeForm_pullback_translation`).

The hypothesis `hU` is not in the source: the source's configurations take their values in `G`
throughout, and the average of the step is that of a gauge field with values in `G`
(`config_torusUnitData_act`, which reads the average through `GField.ofConfig`).  The statement is
expected to hold without it, a translation acting on the data by a pure shift (tentative). -/
theorem levelBlochLogNormalisation_liftTranslate {n m j : ℕ} (hj : j ≤ n)
    (φ : H →+ Site ((P.chainScales n m).cellNum (j + 1))) (ψ₀ : AddChar H ℂ)
    (a : Site ((P.chainScales n m).cellNum (j + 1))) {U : Config N (P.chainScales n m).size}
    (hU : LatticeKappa.IsGField G U) (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    P.levelBlochLogNormalisation n m j hj φ ψ₀
        (P.liftTranslate n m (P.succ_le_chainScales_k m ⟨j, Nat.lt_succ_of_le hj⟩) a U) O =
      P.levelBlochLogNormalisation n m j hj φ ψ₀ U O := by
  have e : P.liftTranslate n m (P.succ_le_chainScales_k m ⟨j, Nat.lt_succ_of_le hj⟩) a U =
      AverageHolo.act (((P.chainScales n m).cells (j + 1) (Nat.succ_le_succ hj)).liftSymm
        (LatticeSymm.translation (-a))).bond U := by
    rw [liftTranslate, ← CubeGrid.liftSymm_inv]
    exact congrArg (fun h ↦ AverageHolo.act (CubeGrid.liftSymm _ h).bond U)
      (LatticeSymm.translation_inv a)
  rw [e]
  exact blochLogNormalisation_torusUnitData_liftTranslation G.lieInput_of_compactSpace
    P.isLogRadius hU (-a) φ ψ₀ _ _ O

/-! ### The levels at a gauge transform -/

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The term of the current on a block at a gauge transform** (Supplement
`S-prop:current-total`, "The lift"; `S-prop:bare-polarisation`, Step 4, at every level): for a
gauge transformation `u` with values in `G` whose conjugations of the levels `i ≤ j + 1` commute
with the translations `T_p` (`hu`), at a configuration whose steps below `j + 1` read means, if
the restriction of `log Z^{(j)}` to the block `O` is unchanged by `u`, so is `𝒥^{(j)}_O`
(`isLevelConjugate_gauge`). -/
theorem levelBlochCurrentTerm_gauge {n m : ℕ}
    (φ : ∀ j : ℕ, H →+ Site ((P.chainScales n m).cellNum (j + 1)))
    (ψ : ∀ j, H →+ Site (P.levelSize n m j)) (ψ₀ : AddChar H ℂ) {j : ℕ} (hj : j ≤ n)
    {U : Config N (P.chainScales n m).size} (u : Site (P.chainScales n m).size → G.carrier)
    (hU : StepTransportsGood (Average.InBall P.r) Average.logU (P.towerConfig n m U) (j + 1))
    (hu : ∀ i ≤ j + 1, ∀ t ∈ ψ₀.ker, ∀ x,
      LieSpace.adHom G.lieInput_of_compactSpace (u ((SFCov.ups _ _ _ i (x + ψ i t)).cast
          (P.chainScales n m).size_eq_nn.symm)) =
        LieSpace.adHom G.lieInput_of_compactSpace
          (u ((SFCov.ups _ _ _ i x).cast (P.chainScales n m).size_eq_nn.symm)))
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀))
    (hlog : P.levelBlochLogNormalisation n m j hj (φ j) ψ₀ (U.gauge fun x ↦ (u x : GLN)) O =
      P.levelBlochLogNormalisation n m j hj (φ j) ψ₀ U O) :
    P.levelBlochCurrentTerm n m φ ψ ψ₀ (U.gauge fun x ↦ (u x : GLN)) j O =
      P.levelBlochCurrentTerm n m φ ψ ψ₀ U j O := by
  have e : P.towerConfig n m (U.gauge fun x ↦ (u x : GLN)) =
      (P.towerConfig n m U).gauge fun y ↦
        (u (y.cast (P.chainScales n m).size_eq_nn.symm) : GLN) :=
    Config.cast_gauge _ _ _
  have hc := isLevelConjugate_gauge G.lieInput_of_compactSpace P.r (P.towerConfig n m U)
    (fun y ↦ u (y.cast (P.chainScales n m).size_eq_nn.symm)) ψ ψ₀
    (P.succ_le_chainScales_k m ⟨j, Nat.lt_succ_of_le hj⟩) hU hu
  rw [← e] at hc
  exact hc.blochCurrentTerm_eq (fun _ ↦ isUnitary_bondTranslationRep) le_rfl
    (by simpa only [hj, ↓reduceDIte] using hlog)

/-- **The term of the current on a block at a constant gauge transform** (Supplement
`S-prop:current-total`, "The lift"): `levelBlochCurrentTerm_gauge` at `u = w`, whose conjugation
commutes with all the translations. -/
theorem levelBlochCurrentTerm_gauge_const {n m : ℕ}
    (φ : ∀ j : ℕ, H →+ Site ((P.chainScales n m).cellNum (j + 1)))
    (ψ : ∀ j, H →+ Site (P.levelSize n m j)) (ψ₀ : AddChar H ℂ) {j : ℕ} (hj : j ≤ n)
    {U : Config N (P.chainScales n m).size} (w : G.carrier)
    (hU : StepTransportsGood (Average.InBall P.r) Average.logU (P.towerConfig n m U) (j + 1))
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀))
    (hlog : P.levelBlochLogNormalisation n m j hj (φ j) ψ₀ (U.gauge fun _ ↦ (w : GLN)) O =
      P.levelBlochLogNormalisation n m j hj (φ j) ψ₀ U O) :
    P.levelBlochCurrentTerm n m φ ψ ψ₀ (U.gauge fun _ ↦ (w : GLN)) j O =
      P.levelBlochCurrentTerm n m φ ψ ψ₀ U j O :=
  P.levelBlochCurrentTerm_gauge φ ψ ψ₀ hj (fun _ ↦ w) hU (fun _ _ _ _ _ ↦ rfl) O hlog

/-- **The restriction of `log Z^{(j)}` to a block is invariant under the gauge transformations
with values in `G` whose conjugations commute with `T_p`** (Supplement `S-prop:current-total`,
"The lift": "invariant under the gauge transformations with values in `G`"; on the cosets only
those which commute with the translations `T_p` preserve the blocks): for `u` whose conjugation
`Ad_v` at the centres of the cells of order `j` (`Scales.unitGauge`, the values `v` of `u` at the
sites of the unit lattice of the step) is invariant under the translations `L φ(ker ψ₀)`, at a
configuration `U` in the domain of the form of the step, where the transports it reads are means
(`HasMeanTransports`, the domain of Core `def:unit-form`).  The hypothesis on `u` reads only its
values at the centres of the cells; `levelBlochLogNormalisation_gauge_of_add_centre` states it on
the fine lattice, and at a constant `u` this is `levelBlochLogNormalisation_gauge_const`.

The data of the step at `U^u` are those at `U` transformed by `u` (`torusUnitData_gauge`), whose
values at the sites of `T^{(j)}` are `v` (`siteGauge_torusUnitData`), so that
`UnitFormData.blochLogNormalisation_gauge` applies. -/
theorem levelBlochLogNormalisation_gauge {n m j : ℕ} (hj : j ≤ n)
    (φ : H →+ Site ((P.chainScales n m).cellNum (j + 1))) (ψ₀ : AddChar H ℂ)
    (u : Site (P.chainScales n m).size → G.carrier)
    (hu : ∀ t ∈ ψ₀.ker, ∀ x, LieSpace.adHom G.lieInput_of_compactSpace
        ((P.chainScales n m).unitGauge j (Nat.succ_le_succ hj) u
          (x + scaleSite (P.chainScales n m).L (φ t))) =
      LieSpace.adHom G.lieInput_of_compactSpace
        ((P.chainScales n m).unitGauge j (Nat.succ_le_succ hj) u x))
    {U : Config N (P.chainScales n m).size} (hd : (P.levelUnitData n m j hj U).HasMeanTransports)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    P.levelBlochLogNormalisation n m j hj φ ψ₀ (U.gauge fun x ↦ (u x : GLN)) O =
      P.levelBlochLogNormalisation n m j hj φ ψ₀ U O := by
  have hu' : ∀ x, ((u x : G.carrier) : GLN) ∈ G.carrier := fun x ↦ (u x).2
  have hk : (P.levelUnitData n m j hj U).n ≤ (P.levelUnitData n m j hj U).S.k := by
    change j ≤ (P.chainScales n m).k
    have hjk : j + 1 ≤ (P.chainScales n m).k := Nat.succ_le_succ hj
    omega
  have hv := siteGauge_torusUnitData G.lieInput_of_compactSpace (e := P.e)
    (he := Scales.le_mT_torusChain) (R := P.R) (r := P.r) (hn := Nat.succ_le_succ hj) U
    fun x ↦ (u x : GLN)
  have e := torusUnitData_gauge G.lieInput_of_compactSpace (S := P.chainScales n m) (e := P.e)
    (he := Scales.le_mT_torusChain) (R := P.R) (r := P.r) (n := j) (hn := Nat.succ_le_succ hj)
    (U := U) hu'
  refine (UnitFormData.blochLogNormalisation_congr _ φ ψ₀ O (congrArg UnitFormData.r e)
    (congrArg UnitFormData.config e) (congrArg UnitFormData.sets e)
    (congrArg (unitForm G.lieInput_of_compactSpace) e) _ _).trans
    (UnitFormData.blochLogNormalisation_gauge hd (fun _ ↦ hu' _) hk (fun t ht x ↦ ?_) O)
  convert hu t ht x using 2 <;> exact Subtype.ext (congrFun hv _)

/-- **`levelBlochLogNormalisation_gauge` with its hypothesis read on the fine lattice**: for `u`
whose conjugation `Ad_u` on the fine lattice is invariant under the lifts of the translations
`φ(ker ψ₀)` of `T^{(j+1)}` (the translates by the centres of their cells).  The translation by
`L φ(t)` of the unit lattice of the step is that by the centre of the cell of `φ(t)` at the centres
of the cells of order `j` (`Scales.unitGauge_add_scaleSite`). -/
theorem levelBlochLogNormalisation_gauge_of_add_centre {n m j : ℕ} (hj : j ≤ n)
    (φ : H →+ Site ((P.chainScales n m).cellNum (j + 1))) (ψ₀ : AddChar H ℂ)
    (u : Site (P.chainScales n m).size → G.carrier)
    (hu : ∀ t ∈ ψ₀.ker, ∀ x, LieSpace.adHom G.lieInput_of_compactSpace
        (u (x + ((P.chainScales n m).cells (j + 1)
          (P.succ_le_chainScales_k m ⟨j, Nat.lt_succ_of_le hj⟩)).centre (φ t))) =
      LieSpace.adHom G.lieInput_of_compactSpace (u x))
    {U : Config N (P.chainScales n m).size} (hd : (P.levelUnitData n m j hj U).HasMeanTransports)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    P.levelBlochLogNormalisation n m j hj φ ψ₀ (U.gauge fun x ↦ (u x : GLN)) O =
      P.levelBlochLogNormalisation n m j hj φ ψ₀ U O := by
  refine P.levelBlochLogNormalisation_gauge hj φ ψ₀ u (fun t ht x ↦ ?_) hd O
  exact (congrArg _ (Scales.unitGauge_add_scaleSite _ _ u x (φ t))).trans (hu t ht _)

/-- **The restriction of `log Z^{(j)}` to a block is invariant under the constant gauge
transformations with values in `G`** (Supplement `S-prop:current-total`, "The lift";
`levelBlochLogNormalisation_gauge` at a constant `u`), at a configuration in the domain of the
form of the step (`HasMeanTransports`, the domain of Core `def:unit-form`). -/
theorem levelBlochLogNormalisation_gauge_const {n m j : ℕ} (hj : j ≤ n)
    (φ : H →+ Site ((P.chainScales n m).cellNum (j + 1))) (ψ₀ : AddChar H ℂ) (w : G.carrier)
    {U : Config N (P.chainScales n m).size} (hd : (P.levelUnitData n m j hj U).HasMeanTransports)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    P.levelBlochLogNormalisation n m j hj φ ψ₀ (U.gauge fun _ ↦ (w : GLN)) O =
      P.levelBlochLogNormalisation n m j hj φ ψ₀ U O :=
  P.levelBlochLogNormalisation_gauge hj φ ψ₀ (fun _ ↦ w) (fun _ _ _ ↦ rfl) hd O

end ZeroCouplingSetting

end CoreLean.WilsonLoop
