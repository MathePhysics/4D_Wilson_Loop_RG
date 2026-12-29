module

public import CoreLean.WilsonLoop.Core.LevelBlochTranslations
public import CoreLean.WilsonLoop.Core.LevelCurrents
public import CoreLean.WilsonLoop.Core.TorusStepFormTranslation
public import CoreLean.WilsonLoop.Core.BlochNormalisationTranslation
public import CoreLean.WilsonLoop.Core.UnitBondGammaTranslation

/-!
# The operators of the steps of the chain commute with the translations of the top lattice

On the torus `𝕋_m` of the chain for the step `n + 1`, a translation `a` of the top lattice
`T^{(n+1)}` acts on the fine lattice of the level `j ≤ n` by the centre of its cell
(`levelFineTranslationHom`), an isometry of the old sequence of the level
(`isoData_levelFineTranslationHom`).  At a configuration `U` invariant under the lift of `a`
(`IsTopTranslationInvariant`) and a current `c` of the level invariant under `a`, the operators
`G₁(U, c)`, `H₁(U, c)` and `(Q G₁(U, c) Q^*)ᴰ - 𝖺` of the step of the level (Supplement
`S-eq:g-one-inverse`, `S-eq:step-form`) commute with the translation by `a`
(`stepG1_levelUnitData_commute`, `stepH1_levelUnitData_eq_arrowCongr`,
`blockOperatorOf_stepG1_levelUnitData_commute`): Supplement `S-sec:symbols` ("Cosets": "a
`T_p`-invariant background preserves them").  So does the operator `Γ^{(j)}(U, c)` of the form of
the step, on the star bonds, at every gauge field with values in `G`
(`levelStepGamma_commute_starRep`): the data of the level are invariant
(`IsTopTranslationInvariant.isInvariant_levelUnitData`), the form of the step is invariant under
the translation (`stepUnitForm_torusUnitData_formPullback_translation`), and `Γ = C^* Δ C`
commutes with the translations of the star bonds (`UnitFormData.starGammaOf_commute_starRep`).
So `Γ^{(j)}(U, c)` preserves the Bloch blocks of a subgroup fixing `U` and `c`
(`isKerIntertwining_levelStepGamma`): this is the first step of the analyticity of the operator
of the step on the Bloch blocks (`eventually_analyticAt_levelStepGamma_chainLandauConfig`).

## Main statements

* `ZeroCouplingSetting.IsTopTranslationInvariant.translate_centre`: an invariant configuration
  is fixed by the translation by the centre.
* `ZeroCouplingSetting.isoData_levelFineTranslationHom`: the translation by the centre is an
  isometry of the old sequence of the level in upstream's sense.
* `ZeroCouplingSetting.stepG1_levelUnitData_eq_conj`, `stepG1_levelUnitData_commute`,
  `stepH1_levelUnitData_eq_arrowCongr`, `blockOperatorOf_stepG1_levelUnitData_eq_conj`,
  `blockOperatorOf_stepG1_levelUnitData_commute`.
* `GaugeGroup.LieSpace.translateForm_valForm1L2_eq_self`: a current of `ℓ²` invariant under a
  translation gives an invariant `1`-form.
* `ZeroCouplingSetting.IsTopTranslationInvariant.act_levelTranslationHom`,
  `ZeroCouplingSetting.shift_inv_torusFineSymm_levelTranslationHom`,
  `ZeroCouplingSetting.torusFinePullback_levelTranslationHom_apply_eq_self`: the lift of the
  translation of a level, read on the configuration and on the currents.
* `ZeroCouplingSetting.IsTopTranslationInvariant.isInvariant_levelUnitData`: the data of the
  level are invariant under the translation.
* `ZeroCouplingSetting.levelStepGamma_commute_starRep`: `Γ^{(j)}(U, c)` commutes with the
  translations of the star bonds.
* `ZeroCouplingSetting.isKerIntertwining_levelStepGamma`: `Γ^{(j)}(U, c)` intertwines the
  translations of a subgroup fixing `U` and `c`, so preserves their Bloch blocks.

## References

* Supplement `S-sec:symbols` ("Cosets"), `S-eq:g-one-inverse`, `S-eq:step-form`.
* Core `def:landau-operators`, `def:grid-maps`(iii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open StraightExtension PairConcrete RetainedSmallField SignedPerm _root_.CoreLean.GaugeGroup

variable {N : ℕ}

/-- **A current of `ℓ²` invariant under a translation `t` gives a `1`-form invariant under `t`**:
if `f(μ, t + z) = f(μ, z)` for every bond, then `θ_t (val f) = val f`. -/
theorem _root_.CoreLean.GaugeGroup.LieSpace.translateForm_valForm1L2_eq_self {G : GaugeGroup N}
    {hG : G.LieInput} {n : ℕ} {t : Site n} {f : LieSpace.L2 hG (Fin 4 × Site n)}
    (hf : ∀ μ z, f.ofLp (μ, t + z) = f.ofLp (μ, z)) :
    translateForm t (LieSpace.valForm1L2 hG n f) = LieSpace.valForm1L2 hG n f := by
  funext μ z
  rw [translateForm_apply, LieSpace.valForm1L2_apply, LieSpace.valForm1L2_apply, ← hf μ (z - t),
    add_sub_cancel]

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L) {n m : ℕ}

/-- **A configuration invariant under the lift of a translation `a` of the top lattice is fixed by
the translation by the centre of `a`**: the inverse of the lift is the translate by the centre
(`CubeGrid.act_liftSymm_translation_inv`). -/
theorem IsTopTranslationInvariant.translate_centre {P : ZeroCouplingSetting G L}
    {U : Config N (P.chainScales n m).size} {a : Site ((P.chainScales n m).cellNum (n + 1))}
    (h : P.IsTopTranslationInvariant n m U a) :
    translate U (((P.chainScales n m).cells (n + 1)
      (P.succ_le_chainScales_k m (Fin.last n))).centre a) = U :=
  (CubeGrid.act_liftSymm_translation_inv
    ((P.chainScales n m).cells (n + 1) (P.succ_le_chainScales_k m (Fin.last n))) a U).symm.trans
    ((LatticeSymm.act_inv_eq_self_iff _ _).2 h)

/-- **The translation of the fine lattice of a level by the centre of a cell of the top lattice is
an isometry of the old sequence of the level** in upstream's sense (`SignedPerm.IsoData` for
`idPerm`): the centre lies in `T^{(n+1)} ⊆ T^{(j+1)}` (`isoData_torusOldSeq`). -/
theorem isoData_levelFineTranslationHom {j : ℕ} (hj : j ≤ n)
    (a : Site ((P.chainScales n m).cellNum (n + 1))) :
    idPerm.IsoData (P.levelSeq n m j hj) j (P.levelFineTranslationHom n m j hj a) :=
  isoData_torusOldSeq _ _ _ _ _ _ idPerm <| by
    rw [levelFineTranslationHom_apply]
    exact TL_anti _ (Nat.succ_le_succ hj)
      (DomainSeq.ef_cast_centre_mem_TL _ (P.succ_le_chainScales_k m (Fin.last n)) a)

/-- At a configuration invariant under the lift of `a`, the translation by `a` read on the fine
lattice of a level fixes the configuration. -/
theorem IsTopTranslationInvariant.translate_levelFineTranslationHom {P : ZeroCouplingSetting G L}
    {j : ℕ} (hj : j ≤ n) {U : Config N (P.chainScales n m).size}
    {a : Site ((P.chainScales n m).cellNum (n + 1))} (h : P.IsTopTranslationInvariant n m U a) :
    translate U ((P.levelFineTranslationHom n m j hj a).cast
      ((P.levelTorus n m j hj).size_eq_N0_oldSeq j).symm) = U := by
  rw [levelFineTranslationHom_apply, Site.cast_cast, Site.cast_rfl]
  exact h.translate_centre

variable {P}

/-- **`G₁(U, c)` of a level commutes with the translations of the top lattice which fix `U` and
`c`** (Supplement `S-eq:g-one-inverse`, `S-sec:symbols`, "Cosets"): at a configuration invariant
under the lift of `a` and a current of the level `j ≤ n` invariant under the translation by `a`,
`G₁(U, c) = θ G₁(U, c) θ⁻¹`, `θ` the translation of the `1`-forms of the fine lattice of the level
(`stepG1_torusUnitData_translate_of_eq`). -/
theorem stepG1_levelUnitData_eq_conj {j : ℕ} (hj : j ≤ n) {U : Config N (P.chainScales n m).size}
    {a : Site ((P.chainScales n m).cellNum (n + 1))} (hU : P.IsTopTranslationInvariant n m U a)
    {c : Form1 N (SequenceAverages.N0 (P.levelSeq n m j hj))}
    (hc : translateForm (P.levelFineTranslationHom n m j hj a) c = c) :
    (P.levelUnitData n m j hj U).pair.stepG1 G.lieInput_of_compactSpace c =
      (translateForm (P.levelFineTranslationHom n m j hj a)).toLinearEquiv.conj
        ((P.levelUnitData n m j hj U).pair.stepG1 G.lieInput_of_compactSpace c) :=
  stepG1_torusUnitData_translate_of_eq (P.isoData_levelFineTranslationHom hj a)
    (hU.translate_levelFineTranslationHom hj) hc

/-- **`G₁(U, c)` of a level commutes with the translations of the top lattice which fix `U` and
`c`**, as a commutation of linear maps (`stepG1_levelUnitData_eq_conj`). -/
theorem stepG1_levelUnitData_commute {j : ℕ} (hj : j ≤ n) {U : Config N (P.chainScales n m).size}
    {a : Site ((P.chainScales n m).cellNum (n + 1))} (hU : P.IsTopTranslationInvariant n m U a)
    {c : Form1 N (SequenceAverages.N0 (P.levelSeq n m j hj))}
    (hc : translateForm (P.levelFineTranslationHom n m j hj a) c = c) :
    Commute ((P.levelUnitData n m j hj U).pair.stepG1 G.lieInput_of_compactSpace c)
      (translateForm (P.levelFineTranslationHom n m j hj a)).toLinearEquiv.toLinearMap :=
  LinearEquiv.commute_of_eq_conj (stepG1_levelUnitData_eq_conj hj hU hc)

/-- **`H₁(U, c)` of a level intertwines the translations of the top lattice which fix `U` and
`c`** (Supplement `S-prop:current-terms`, `S-sec:symbols`, "Cosets"): `H₁(U, c) θ = θ H₁(U, c)`,
`θ` acting on the functions on the bonds of the layers of the level (`rowsTranslate`) and on the
`1`-forms (`stepH1_torusUnitData_translate_of_eq`). -/
theorem stepH1_levelUnitData_eq_arrowCongr {j : ℕ} (hj : j ≤ n)
    {U : Config N (P.chainScales n m).size} {a : Site ((P.chainScales n m).cellNum (n + 1))}
    (hU : P.IsTopTranslationInvariant n m U a)
    {c : Form1 N (SequenceAverages.N0 (P.levelSeq n m j hj))}
    (hc : translateForm (P.levelFineTranslationHom n m j hj a) c = c) :
    (P.levelUnitData n m j hj U).pair.stepH1 G.lieInput_of_compactSpace c =
      (rowsTranslate (P.isoData_levelFineTranslationHom hj a)).toLinearEquiv.arrowCongr
        (translateForm (P.levelFineTranslationHom n m j hj a)).toLinearEquiv
        ((P.levelUnitData n m j hj U).pair.stepH1 G.lieInput_of_compactSpace c) :=
  stepH1_torusUnitData_translate_of_eq (P.isoData_levelFineTranslationHom hj a)
    (hU.translate_levelFineTranslationHom hj) hc

/-- **`(Q G₁(U, c) Q^*)ᴰ - 𝖺` of a level commutes with the translations of the top lattice which
fix `U` and `c`** (Supplement `S-eq:step-form`, `S-sec:symbols`, "Cosets"), on the functions on the
bonds of the layers of the level (`blockOperatorOf_stepG1_torusUnitData_translate_of_eq`). -/
theorem blockOperatorOf_stepG1_levelUnitData_eq_conj {j : ℕ} (hj : j ≤ n)
    {U : Config N (P.chainScales n m).size} {a : Site ((P.chainScales n m).cellNum (n + 1))}
    (hU : P.IsTopTranslationInvariant n m U a)
    {c : Form1 N (SequenceAverages.N0 (P.levelSeq n m j hj))}
    (hc : translateForm (P.levelFineTranslationHom n m j hj a) c = c) :
    blockOperatorOf G.lieInput_of_compactSpace _ (P.levelUnitData n m j hj U).pair
        ((P.levelUnitData n m j hj U).pair.stepG1 G.lieInput_of_compactSpace c) =
      (rowsTranslate (P.isoData_levelFineTranslationHom hj a)).toLinearEquiv.conj
        (blockOperatorOf G.lieInput_of_compactSpace _ (P.levelUnitData n m j hj U).pair
          ((P.levelUnitData n m j hj U).pair.stepG1 G.lieInput_of_compactSpace c)) :=
  blockOperatorOf_stepG1_torusUnitData_translate_of_eq (P.isoData_levelFineTranslationHom hj a)
    (hU.translate_levelFineTranslationHom hj) hc

/-- **`(Q G₁(U, c) Q^*)ᴰ - 𝖺` of a level commutes with the translations of the top lattice which
fix `U` and `c`**, as a commutation of linear maps
(`blockOperatorOf_stepG1_levelUnitData_eq_conj`). -/
theorem blockOperatorOf_stepG1_levelUnitData_commute {j : ℕ} (hj : j ≤ n)
    {U : Config N (P.chainScales n m).size} {a : Site ((P.chainScales n m).cellNum (n + 1))}
    (hU : P.IsTopTranslationInvariant n m U a)
    {c : Form1 N (SequenceAverages.N0 (P.levelSeq n m j hj))}
    (hc : translateForm (P.levelFineTranslationHom n m j hj a) c = c) :
    Commute (blockOperatorOf G.lieInput_of_compactSpace _ (P.levelUnitData n m j hj U).pair
        ((P.levelUnitData n m j hj U).pair.stepG1 G.lieInput_of_compactSpace c))
      (rowsTranslate (P.isoData_levelFineTranslationHom hj a)).toLinearEquiv.toLinearMap :=
  LinearEquiv.commute_of_eq_conj (blockOperatorOf_stepG1_levelUnitData_eq_conj hj hU hc)

/-! ### The form of the step and `Γ^{(j)}` -/

/-- **A configuration invariant under the lift of a translation `a` of the top lattice is invariant
under the lift of its translation `ψ_j a` of the level** `j ≤ n`: both lifts are the translation by
the centre of `a` (`centre_levelTranslationHom`, `CubeGrid.liftSymm_translation`). -/
theorem IsTopTranslationInvariant.act_levelTranslationHom {P : ZeroCouplingSetting G L} {j : ℕ}
    (hj : j ≤ n) {U : Config N (P.chainScales n m).size}
    {a : Site ((P.chainScales n m).cellNum (n + 1))} (h : P.IsTopTranslationInvariant n m U a) :
    AverageHolo.act (((P.chainScales n m).cells (j + 1) (Nat.succ_le_succ hj)).liftSymm
      (LatticeSymm.translation (P.levelTranslationHom n m j a) :
        LatticeSymm ((P.chainScales n m).cellNum (j + 1)))).bond U = U :=
  -- both lifts are translations by a centre (`CubeGrid.liftSymm_translation`, which is `rfl`)
  (congrArg (fun t ↦ AverageHolo.act (LatticeSymm.translation t).bond U)
    (P.centre_levelTranslationHom m ⟨j, Nat.lt_succ_of_le hj⟩ a)).trans h

variable (P) in
/-- **The inverse of the lift of the translation `ψ_j a` of a level is the translation by `-a` of
its fine lattice**: the shift of the inverse of the lift is minus the centre of `a`
(`cast_shift_inv_torusFineSymm`, `CubeGrid.centre_neg`, `centre_levelTranslationHom`). -/
theorem shift_inv_torusFineSymm_levelTranslationHom {j : ℕ} (hj : j ≤ n)
    (a : Site ((P.chainScales n m).cellNum (n + 1))) :
    (torusFineSymm (P.chainScales n m) P.e Scales.le_mT_torusChain P.R j (Nat.succ_le_succ hj)
      (LatticeSymm.translation (P.levelTranslationHom n m j a)))⁻¹.shift =
      -P.levelFineTranslationHom n m j hj a := by
  have h := cast_shift_inv_torusFineSymm (P.chainScales n m) P.e Scales.le_mT_torusChain P.R j
    (Nat.succ_le_succ hj) (LatticeSymm.translation (P.levelTranslationHom n m j a))
  simp only [LatticeSymm.shift_inv, LatticeSymm.invSite_translation, add_zero] at h ⊢
  have h' := h.trans ((CubeGrid.centre_neg _).trans
    (congrArg Neg.neg (P.centre_levelTranslationHom m ⟨j, Nat.lt_succ_of_le hj⟩ a)))
  rw [levelFineTranslationHom_apply, ← Site.cast_neg, ← h']
  exact ((Site.cast_cast _ _ _).trans (Site.cast_rfl _)).symm

variable (P) in
/-- **A current of a level invariant under the translation by `a` is invariant under the pull-back
of the `1`-forms along the lift of `ψ_j a`**, the translation by `-a`
(`torusFinePullback_translation`, `shift_inv_torusFineSymm_levelTranslationHom`). -/
theorem torusFinePullback_levelTranslationHom_apply_eq_self {j : ℕ} (hj : j ≤ n)
    {a : Site ((P.chainScales n m).cellNum (n + 1))} (U : Config N (P.chainScales n m).size)
    {c : Form1 N (SequenceAverages.N0 (P.levelSeq n m j hj))}
    (hc : translateForm (P.levelFineTranslationHom n m j hj a) c = c) :
    torusFinePullback (P.chainScales n m) P.e Scales.le_mT_torusChain P.R j (Nat.succ_le_succ hj)
      (LatticeSymm.translation (P.levelTranslationHom n m j a)) U c = c := by
  refine (DFunLike.congr_fun (torusFinePullback_translation (S := P.chainScales n m) (e := P.e)
    (he := Scales.le_mT_torusChain) (R := P.R) (n := j) (hn := Nat.succ_le_succ hj) _ U) c).trans ?_
  rw [P.shift_inv_torusFineSymm_levelTranslationHom hj a, translateForm_neg_eq_symm,
    ContinuousLinearEquiv.symm_apply_eq]
  exact hc.symm

/-- **The data of a level are invariant under the translation `ψ_j a` when `U` is invariant under
the lift of `a`** (Core `lem:permuted-grid-maps`; Supplement `S-sec:symbols`, "Cosets"): at a
gauge field `U` with values in `G` (`isInvariant_torusUnitData_liftTranslation`,
`act_levelTranslationHom`). -/
theorem IsTopTranslationInvariant.isInvariant_levelUnitData {j : ℕ} (hj : j ≤ n)
    {U : Config N (P.chainScales n m).size} (hUG : LatticeKappa.IsGField G U)
    {a : Site ((P.chainScales n m).cellNum (n + 1))} (hU : P.IsTopTranslationInvariant n m U a) :
    (P.levelUnitData n m j hj U).IsInvariant G.lieInput_of_compactSpace
      (LatticeSymm.translation (P.levelTranslationHom n m j a)) :=
  isInvariant_torusUnitData_liftTranslation G.lieInput_of_compactSpace P.isLogRadius hUG
    (hU.act_levelTranslationHom hj)

/-- **`Γ^{(j)}(U, c)` commutes with the translations of the top lattice which fix `U` and `c`**
(Supplement `S-sec:symbols`, "Cosets": "a `T_p`-invariant background preserves them"; the form of
the step `S-eq:step-form`): at a gauge field `U` with values in `G` invariant under the lift of
`a`, and a current of the level
invariant under the translation by `a`, the operator `Γ^{(j)}(U, c) = C^* Δ C` of the form of the
step commutes with the translation `ψ_j a` of the star bonds (`starRep`, at every `g` with
`φ g = ψ_j a`).

The form `Δ^{(j)}(U, c)` of the step is invariant under the pull-back of the forms along the
translation (`stepUnitForm_torusUnitData_formPullback_translation`: its operators commute with the
translation), the data of the level are invariant
(`IsTopTranslationInvariant.isInvariant_levelUnitData`), and an operator `C^* β C` defined
by an invariant form commutes with the translations of the star bonds
(`UnitFormData.starGammaOf_commute_starRep`). -/
theorem levelStepGamma_commute_starRep {j : ℕ} (hj : j ≤ n) {U : Config N (P.chainScales n m).size}
    (hUG : LatticeKappa.IsGField G U)
    {a : Site ((P.chainScales n m).cellNum (n + 1))} (hU : P.IsTopTranslationInvariant n m U a)
    {c : P.LevelCurrents n m j hj}
    (hc : translateForm (P.levelFineTranslationHom n m j hj a)
      (LieSpace.valForm1L2 G.lieInput_of_compactSpace _ c) =
        LieSpace.valForm1L2 G.lieInput_of_compactSpace _ c)
    {H : Type*} [AddCommGroup H] (φ : H →+ Site ((P.chainScales n m).cellNum (j + 1)))
    {g : Multiplicative H} (hg : φ g.toAdd = P.levelTranslationHom n m j a) :
    Commute (P.levelStepGamma n m j hj U c)
      ((P.levelSets n m j hj).starRep (P.isTranslationInvariant_levelSets n m j hj) φ
        (LieSpace G.lieInput_of_compactSpace) g) :=
  UnitFormData.starGammaOf_commute_starRep (P.isTranslationInvariant_levelSets n m j hj)
    (P.chainScales n m).odd_L (hU.isInvariant_levelUnitData hj hUG)
    (stepUnitForm_torusUnitData_formPullback_translation _ P.isLogRadius hUG
      (hU.act_levelTranslationHom hj)
      (P.torusFinePullback_levelTranslationHom_apply_eq_self hj U hc)) φ hg

/-- **`Γ^{(j)}(U, c)` commutes with the translations `T_p = ker ψ₀`** (Supplement
`S-sec:symbols`, "Cosets"), for translations `θ` of the top lattice which fix `U` and `c`, under
the hypotheses of `levelStepGamma_commute_starRep` (the level form of
`UnitFormData.isKerIntertwining_starGammaOf`): so it preserves the Bloch blocks of the star bonds
(`IsKerIntertwining.mem_blochBlock`). -/
theorem isKerIntertwining_levelStepGamma {j : ℕ} (hj : j ≤ n)
    {U : Config N (P.chainScales n m).size} (hUG : LatticeKappa.IsGField G U)
    {H : Type*} [AddCommGroup H] {θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))}
    {ψ₀ : AddChar H ℂ} (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y))
    {c : P.LevelCurrents n m j hj}
    (hc : ∀ y ∈ ψ₀.ker, translateForm (P.levelFineTranslationHom n m j hj (θ y))
      (LieSpace.valForm1L2 G.lieInput_of_compactSpace _ c) =
        LieSpace.valForm1L2 G.lieInput_of_compactSpace _ c) :
    ((P.levelSets n m j hj).starRep (P.isTranslationInvariant_levelSets n m j hj)
        ((P.levelTranslationHom n m j).comp θ)
          (LieSpace G.lieInput_of_compactSpace)).IsKerIntertwining
      ((P.levelSets n m j hj).starRep (P.isTranslationInvariant_levelSets n m j hj)
        ((P.levelTranslationHom n m j).comp θ) (LieSpace G.lieInput_of_compactSpace)) ψ₀
      (P.levelStepGamma n m j hj U c) :=
  Representation.isKerIntertwining_iff_commute.2 fun y hy ↦
    levelStepGamma_commute_starRep hj hUG (hU y hy) (hc y hy) _ rfl

end ZeroCouplingSetting

end CoreLean.WilsonLoop
