module

public import CoreLean.WilsonLoop.Core.LevelOperatorsComplex
public import CoreLean.WilsonLoop.Core.LevelStepTranslation
public import CoreLean.WilsonLoop.Core.StarFormOperator
public import CoreLean.WilsonLoop.Core.StepInsertionTranslation

/-!
# The insertions of a current into the step operator of a level

The operators on the star bonds, at the trivial configuration, of the parts of the form of the step
linear and quadratic in the current (Supplement `S-prop:current-terms`(d), `S-eq:theta-trace`): the
first derivative of `Γ^{(j)}(1, c)` in the current at `c = 0`, and one order of the two insertions
in the second.

## Main definitions

* `ZeroCouplingSetting.levelCurrentForm`: a real current of a level as a complex form.
* `ZeroCouplingSetting.levelVertexForm`, `ZeroCouplingSetting.levelVertexForm₂`: the forms, at real
  currents of the level.
* `ZeroCouplingSetting.levelRegularForm`, `ZeroCouplingSetting.levelRegularGamma`: the form of the
  step at `U = 1` with the regular gauge parameter, and its operator `Γ̃^{(j)}(1, c)`.
* `ZeroCouplingSetting.levelStarFormOperator`: the operator `Cᵀ M_β C` at `U = 1`.
* `ZeroCouplingSetting.levelInsertion`, `ZeroCouplingSetting.levelInsertion₂`: the operators of the
  two forms.

## Main statements

* `ZeroCouplingSetting.levelCurrentForm_bondTranslationRep`: the form of a translated current is the
  translated form.
* `ZeroCouplingSetting.levelRegularGamma_bondTranslationRep`: `Γ̃^{(j)}(1, c)` at a translated
  current is the translated operator.
* `ZeroCouplingSetting.levelInsertion_bondTranslationRep`,
  `ZeroCouplingSetting.levelInsertion₂_bondTranslationRep`: the insertions at translated currents
  are the translated insertions, for all translations of the top lattice.

## Implementation notes

The operators are built with the regular gauge parameter `φ̃` (`gaugeParameterReg`).  At the fixed
configuration `U = 1` it is the gauge parameter `φ` on the torus
(`gaugeParameterReg_eq_gaugeParameter_of_U_eq_one`), so that `Γ̃^{(j)}(1, c) = Γ^{(j)}(1, c)`
(`levelRegularGamma_eq_levelStepGamma`).  But `φ` jumps in `U` on the constant modes, and at
`U ≠ 1` the two agree on the Bloch cosets `𝒪 ≠ ℤp` only.  With `φ̃` the same insertions serve the
family in `(U, c)`, and the configurations `U ≠ 1`.

## References

* Supplement `S-sec:symbols` ("Cosets"), `S-prop:current-terms`(b), (d), `S-eq:theta-trace`.
-/

@[expose] public section

open LinearMap (BilinForm)
open Filter Finset Representation
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup StraightExtension SequenceAverages PairConcrete CompressedInverse

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L) (n m j : ℕ) (hj : j ≤ n)

/-- **A real current of a level as a complex form** on the lattice of the data of the step: the
argument `j` of the forms of the step (Supplement `S-prop:current-terms`(b), (d)). -/
def levelCurrentForm :
    P.LevelCurrents n m j hj →ₗ[ℝ] Form1 N (SequenceAverages.N0 (P.levelUnitData n m j hj 1).S) :=
  LieSpace.valForm1L2 G.lieInput_of_compactSpace
    (SequenceAverages.N0 (P.levelUnitData n m j hj 1).S)

/-- **The form of the step at `U = 1` and a real current, built with the regular gauge parameter**
`φ̃` and the operator `H₁` frozen in `stepUnitForm` (Supplement `S-prop:current-terms`(b), (d),
`S-sec:symbols`, "Cosets"). -/
def levelRegularForm (c : P.LevelCurrents n m j hj) :
    BilinForm ℂ (Form1 N ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1))) :=
  unitFormWith (P.levelUnitData n m j hj 1)
    (PairConcrete.blockOperatorOf G.lieInput_of_compactSpace (P.levelUnitData n m j hj 1).S
      (P.levelUnitData n m j hj 1).pair
      ((P.levelUnitData n m j hj 1).pair.stepG1With G.lieInput_of_compactSpace
        ((P.levelUnitData n m j hj 1).pair.gaugeParameterReg G.lieInput_of_compactSpace)
        (P.levelCurrentForm n m j hj c)))
    ((P.levelUnitData n m j hj 1).pair.stepH1 G.lieInput_of_compactSpace
      (P.levelUnitData n m j hj 1).J)
    (P.levelCurrentForm n m j hj c)

/-- **The part of the form of the step at `U = 1` linear in the current** (`stepVertexForm`), at a
real current of the level, built with the regular gauge parameter and the operator `H₁` frozen in
`stepUnitForm` (Supplement `S-prop:current-terms`(d), `V`). -/
def levelVertexForm (c : P.LevelCurrents n m j hj) :
    BilinForm ℂ (Form1 N ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1))) :=
  stepVertexForm G.lieInput_of_compactSpace (P.levelUnitData n m j hj 1)
    ((P.levelUnitData n m j hj 1).pair.gaugeParameterReg G.lieInput_of_compactSpace)
    ((P.levelUnitData n m j hj 1).pair.stepH1 G.lieInput_of_compactSpace
      (P.levelUnitData n m j hj 1).J)
    (P.levelCurrentForm n m j hj c)

/-- **The two insertions of the current into the form of the step at `U = 1`** (`stepVertexForm₂`),
at real currents of the level (Supplement `S-prop:current-terms`(d), `V_2`). -/
def levelVertexForm₂ (c c' : P.LevelCurrents n m j hj) :
    BilinForm ℂ (Form1 N ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1))) :=
  stepVertexForm₂ G.lieInput_of_compactSpace (P.levelUnitData n m j hj 1)
    ((P.levelUnitData n m j hj 1).pair.gaugeParameterReg G.lieInput_of_compactSpace)
    (P.levelCurrentForm n m j hj c) (P.levelCurrentForm n m j hj c')

/-- **The operator `Cᵀ M_β C` on the star bonds of the level, at `U = 1`**, of a complex bilinear
form `β` of the unit lattice (`UnitFormData.starFormOperator`), not symmetrised. -/
def levelStarFormOperator
    (β : BilinForm ℂ (Form1 N ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1)))) :
    Module.End ℝ (PiLp 2 fun _ : (P.levelSets n m j hj).starBonds ↦
      LieSpace G.lieInput_of_compactSpace) :=
  (P.levelUnitData n m j hj 1).starFormOperator G.lieInput_of_compactSpace β

/-- **`Γ̃^{(j)}(1, c)`**, the operator `Cᵀ Δ̃(1, c) C` on the star bonds of the form of the step
built with the regular gauge parameter (Supplement `S-prop:current-terms`(b), `S-sec:symbols`,
"Cosets").  It is `Γ^{(j)}(1, c)` (`levelRegularGamma_eq_levelStepGamma`). -/
def levelRegularGamma (c : P.LevelCurrents n m j hj) :
    Module.End ℝ (PiLp 2 fun _ : (P.levelSets n m j hj).starBonds ↦
      LieSpace G.lieInput_of_compactSpace) :=
  P.levelStarFormOperator n m j hj (P.levelRegularForm n m j hj c)

/-- **The insertion of a current into the step operator at `U = 1`** (Supplement
`S-prop:current-terms`(d), `S-eq:theta-trace`): the operator `Cᵀ V C` on the star bonds. -/
def levelInsertion (c : P.LevelCurrents n m j hj) :
    Module.End ℝ (PiLp 2 fun _ : (P.levelSets n m j hj).starBonds ↦
      LieSpace G.lieInput_of_compactSpace) :=
  P.levelStarFormOperator n m j hj (P.levelVertexForm n m j hj c)

/-- **The two insertions of currents into the step operator at `U = 1`, `c` first** (Supplement
`S-prop:current-terms`(d), `S-eq:theta-trace`): the operator
`Cᵀ H_hᵀ X(1, c') C_G X(1, c) H_h C` on the star bonds. -/
def levelInsertion₂ (c c' : P.LevelCurrents n m j hj) :
    Module.End ℝ (PiLp 2 fun _ : (P.levelSets n m j hj).starBonds ↦
      LieSpace G.lieInput_of_compactSpace) :=
  P.levelStarFormOperator n m j hj (P.levelVertexForm₂ n m j hj c c')

variable {P n m j}

section Covariance

variable (g : Multiplicative (Site ((P.chainScales n m).cellNum (n + 1))))

/-- **The form of a translated current is the translated form** (Supplement `S-sec:symbols`,
"Cosets"), for the translations of the top lattice. -/
theorem levelCurrentForm_bondTranslationRep (c : P.LevelCurrents n m j hj) :
    P.levelCurrentForm n m j hj
        (bondTranslationRep (P.levelFineTranslationHom n m j hj) G.lieInput_of_compactSpace g c) =
      translateForm (torusFineSymm (P.chainScales n m) P.e Scales.le_mT_torusChain P.R j
          (Nat.succ_le_succ hj)
          (LatticeSymm.translation (P.levelTranslationHom n m j g.toAdd)))⁻¹.shift
        (P.levelCurrentForm n m j hj c) := by
  rw [P.shift_inv_torusFineSymm_levelTranslationHom hj]
  exact (valForm1L2_bondTranslationRep (P.levelFineTranslationHom n m j hj) rfl 1 c).trans
    ((LatticeSymm.formPullback_translation_apply _ 1 _).trans
      (translateForm_neg_eq_add_left _ _).symm)

/-- The translations of the top lattice fix `U = 1`, a configuration with values in `G`. -/
private theorem isGField_one_and_act_one :
    LatticeKappa.IsGField G (1 : Config N (P.chainScales n m).size) ∧
      AverageHolo.act (((P.chainScales n m).cells (j + 1) (Nat.succ_le_succ hj)).liftSymm
        (LatticeSymm.translation (P.levelTranslationHom n m j g.toAdd) :
          LatticeSymm ((P.chainScales n m).cellNum (j + 1)))).bond
            (1 : Config N (P.chainScales n m).size) = 1 :=
  ⟨fun _ _ ↦ G.carrier.one_mem,
    (P.isTopTranslationInvariant_one n m g.toAdd).act_levelTranslationHom hj⟩

/-- **The form with the regular gauge parameter is covariant** under the translations of the top
lattice (Supplement `S-sec:symbols`, "Cosets"), as `levelVertexForm_formPullback_translation`. -/
theorem levelRegularForm_formPullback_translation (c : P.LevelCurrents n m j hj)
    (X X' : Form1 N ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1))) :
    P.levelRegularForm n m j hj
        (bondTranslationRep (P.levelFineTranslationHom n m j hj) G.lieInput_of_compactSpace g c)
        (((LatticeSymm.translation (P.levelTranslationHom n m j g.toAdd)).scale
          (P.chainScales n m).L).formPullback (P.levelUnitData n m j hj 1).config X)
        (((LatticeSymm.translation (P.levelTranslationHom n m j g.toAdd)).scale
          (P.chainScales n m).L).formPullback (P.levelUnitData n m j hj 1).config X') =
      P.levelRegularForm n m j hj c X X' := by
  obtain ⟨hG1, h1⟩ := isGField_one_and_act_one hj g
  have h := unitFormWith_gaugeParameterReg_torusUnitData_formPullback_translation
    (hG := G.lieInput_of_compactSpace) (e := P.e) (he := Scales.le_mT_torusChain) (R := P.R)
    (r := P.r) (hn := Nat.succ_le_succ hj) P.isLogRadius hG1 h1
    (P.levelCurrentForm n m j hj c) X X'
  rw [levelRegularForm, levelRegularForm, levelCurrentForm_bondTranslationRep]
  convert h using 1

/-- **The part of the form linear in the current is covariant** under the translations of the top
lattice (Supplement `S-sec:symbols`, "Cosets"): at the translated current and the translated fields
it has the same value. -/
theorem levelVertexForm_formPullback_translation (c : P.LevelCurrents n m j hj)
    (X X' : Form1 N ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1))) :
    P.levelVertexForm n m j hj
        (bondTranslationRep (P.levelFineTranslationHom n m j hj) G.lieInput_of_compactSpace g c)
        (((LatticeSymm.translation (P.levelTranslationHom n m j g.toAdd)).scale
          (P.chainScales n m).L).formPullback (P.levelUnitData n m j hj 1).config X)
        (((LatticeSymm.translation (P.levelTranslationHom n m j g.toAdd)).scale
          (P.chainScales n m).L).formPullback (P.levelUnitData n m j hj 1).config X') =
      P.levelVertexForm n m j hj c X X' := by
  obtain ⟨hG1, h1⟩ := isGField_one_and_act_one hj g
  have h := stepVertexForm_torusUnitData_formPullback_translation
    (hG := G.lieInput_of_compactSpace) (e := P.e) (he := Scales.le_mT_torusChain) (R := P.R)
    (r := P.r) (hn := Nat.succ_le_succ hj) P.isLogRadius hG1 h1
    (P.levelCurrentForm n m j hj c) X X'
  rw [levelVertexForm, levelVertexForm, levelCurrentForm_bondTranslationRep]
  convert h using 1

/-- **One order of the part quadratic in the current is covariant** under the translations of the
top lattice (Supplement `S-sec:symbols`, "Cosets"), as
`levelVertexForm_formPullback_translation`. -/
theorem levelVertexForm₂_formPullback_translation (c c' : P.LevelCurrents n m j hj)
    (X X' : Form1 N ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1))) :
    P.levelVertexForm₂ n m j hj
        (bondTranslationRep (P.levelFineTranslationHom n m j hj) G.lieInput_of_compactSpace g c)
        (bondTranslationRep (P.levelFineTranslationHom n m j hj) G.lieInput_of_compactSpace g c')
        (((LatticeSymm.translation (P.levelTranslationHom n m j g.toAdd)).scale
          (P.chainScales n m).L).formPullback (P.levelUnitData n m j hj 1).config X)
        (((LatticeSymm.translation (P.levelTranslationHom n m j g.toAdd)).scale
          (P.chainScales n m).L).formPullback (P.levelUnitData n m j hj 1).config X') =
      P.levelVertexForm₂ n m j hj c c' X X' := by
  have h := stepVertexForm₂_torusUnitData_formPullback_translation
    (hG := G.lieInput_of_compactSpace) (e := P.e) (he := Scales.le_mT_torusChain) (R := P.R)
    (r := P.r) (hn := Nat.succ_le_succ hj) (isGField_one_and_act_one hj g).2
    (P.levelCurrentForm n m j hj c) (P.levelCurrentForm n m j hj c') X X'
  rw [levelVertexForm₂, levelVertexForm₂, levelCurrentForm_bondTranslationRep,
    levelCurrentForm_bondTranslationRep]
  convert h using 1

/-- **The operator of a translated form is the translated operator** (Supplement
`S-sec:symbols`), for the translations of the top lattice: `O_{β'} T = T O_β` if the pull-back of
the forms along the translation carries `β'` to `β`. -/
theorem levelStarFormOperator_levelStarRep
    {β β' : BilinForm ℂ (Form1 N ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1)))}
    (hβ : ∀ X X', β' (((LatticeSymm.translation (P.levelTranslationHom n m j g.toAdd)).scale
          (P.chainScales n m).L).formPullback (P.levelUnitData n m j hj 1).config X)
        (((LatticeSymm.translation (P.levelTranslationHom n m j g.toAdd)).scale
          (P.chainScales n m).L).formPullback (P.levelUnitData n m j hj 1).config X') = β X X')
    (f : PiLp 2 fun _ : (P.levelSets n m j hj).starBonds ↦ LieSpace G.lieInput_of_compactSpace) :
    P.levelStarFormOperator n m j hj β'
        (P.levelStarRep n m j hj (P.levelTranslationHom n m j) g f) =
      P.levelStarRep n m j hj (P.levelTranslationHom n m j) g
        (P.levelStarFormOperator n m j hj β f) := by
  have hG1 := (isGField_one_and_act_one hj g).1
  exact UnitFormData.starFormOperator_starRep (d := P.levelUnitData n m j hj 1)
    (P.isTranslationInvariant_levelSets n m j hj)
    ((P.isTopTranslationInvariant_one n m g.toAdd).isInvariant_levelUnitData hj hG1)
    (P.chainScales n m).odd_L hβ (P.levelTranslationHom n m j) rfl f

/-- **`Γ̃^{(j)}(1, c)` is covariant** (Supplement `S-sec:symbols`), for all the translations of the
top lattice. -/
theorem levelRegularGamma_bondTranslationRep (c : P.LevelCurrents n m j hj)
    (f : PiLp 2 fun _ : (P.levelSets n m j hj).starBonds ↦ LieSpace G.lieInput_of_compactSpace) :
    P.levelRegularGamma n m j hj
        (bondTranslationRep (P.levelFineTranslationHom n m j hj) G.lieInput_of_compactSpace g c)
        (P.levelStarRep n m j hj (P.levelTranslationHom n m j) g f) =
      P.levelStarRep n m j hj (P.levelTranslationHom n m j) g (P.levelRegularGamma n m j hj c f) :=
  levelStarFormOperator_levelStarRep hj g (levelRegularForm_formPullback_translation hj g c) f

/-- **The insertion of a current is covariant** (Supplement `S-sec:symbols`): the insertion of the
translated current is the translated insertion, for all the translations of the top lattice. -/
theorem levelInsertion_bondTranslationRep (c : P.LevelCurrents n m j hj)
    (f : PiLp 2 fun _ : (P.levelSets n m j hj).starBonds ↦ LieSpace G.lieInput_of_compactSpace) :
    P.levelInsertion n m j hj
        (bondTranslationRep (P.levelFineTranslationHom n m j hj) G.lieInput_of_compactSpace g c)
        (P.levelStarRep n m j hj (P.levelTranslationHom n m j) g f) =
      P.levelStarRep n m j hj (P.levelTranslationHom n m j) g (P.levelInsertion n m j hj c f) :=
  levelStarFormOperator_levelStarRep hj g (levelVertexForm_formPullback_translation hj g c) f

/-- **The two ordered insertions are covariant** (Supplement `S-sec:symbols`), for all the
translations of the top lattice. -/
theorem levelInsertion₂_bondTranslationRep (c c' : P.LevelCurrents n m j hj)
    (f : PiLp 2 fun _ : (P.levelSets n m j hj).starBonds ↦ LieSpace G.lieInput_of_compactSpace) :
    P.levelInsertion₂ n m j hj
        (bondTranslationRep (P.levelFineTranslationHom n m j hj) G.lieInput_of_compactSpace g c)
        (bondTranslationRep (P.levelFineTranslationHom n m j hj) G.lieInput_of_compactSpace g c')
        (P.levelStarRep n m j hj (P.levelTranslationHom n m j) g f) =
      P.levelStarRep n m j hj (P.levelTranslationHom n m j) g
        (P.levelInsertion₂ n m j hj c c' f) :=
  levelStarFormOperator_levelStarRep hj g (levelVertexForm₂_formPullback_translation hj g c c')
    f

end Covariance

end ZeroCouplingSetting

end CoreLean.WilsonLoop
