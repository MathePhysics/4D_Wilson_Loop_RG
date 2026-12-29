module

public import CoreLean.WilsonLoop.Core.RegularGaugeParameterCosets
public import CoreLean.WilsonLoop.Core.StepFormCurrentDeriv
public import CoreLean.WilsonLoop.Core.TorusStepFormTranslation

/-!
# The insertions of the current are covariant under the translations of the torus

At a configuration fixed by a translation of the block lattice, the insertions of a current in the
block operator of the step, and the parts of the form of the step linear and quadratic in the
current, at the translated current are the pull-backs of those at the current
(Supplement `S-sec:symbols`, "Cosets").  No condition on the current: at the currents fixed by the
translation the forms are invariant, and at the currents `e^{ip·x} c` they shift the quasi-momentum
by `p`.

## Main statements

* `stepInsertion_torusUnitData_translate`, `stepInsertion₂_torusUnitData_translate`: the
  operators on the bonds of the layers.
* `stepVertexForm_torusUnitData_formPullback_translation`,
  `stepVertexForm₂_torusUnitData_formPullback_translation`: the forms.

## References

* Supplement `S-sec:symbols`, `S-prop:current-terms`(b), (d); Core `lem:permuted-grid-maps`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open StraightExtension Lattices SequenceIndex MultiscaleAverages ConcretePairing SequenceAverages
  CompressedInverse SequenceOperators PairConcrete RetainedSmallField SignedPerm

/-! ### Covariance of the forms of the insertions on the torus -/

section Torus

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : Scales}
  {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {r : ℝ} {n : ℕ} {hn : n + 1 ≤ S.k}

section Pair

variable {t : Site (SequenceAverages.N0 (torusOldSeq S e he R n hn))}
  (hd : idPerm.IsoData (torusOldSeq S e he R n hn) n t) {U : Config N S.size}
  (hU : translate U (t.cast ((DomainSeq.torus S e he R (n + 1) hn).size_eq_N0_oldSeq n).symm) = U)
include hU

/-- The insertion of the current is covariant under the translations which fix `U`. -/
theorem stepInsertion_torusUnitData_translate
    (c : Form1 N (SequenceAverages.N0 (torusOldSeq S e he R n hn))) :
    (torusUnitData hG S e he R r n hn U).pair.stepInsertion hG
        ((torusUnitData hG S e he R r n hn U).pair.gaugeParameterReg hG) (translateForm t c) =
      (rowsTranslate hd).toLinearEquiv.conj
        ((torusUnitData hG S e he R r n hn U).pair.stepInsertion hG
          ((torusUnitData hG S e he R r n hn U).pair.gaugeParameterReg hG) c) := by
  have ht := transport_torusUnitData_translate hG r hd hU
  exact ht.stepInsertion_eq (ht.gaugeParameterReg_map (sumConst_translateForm0 _))
    (hessLin_torusUnitData_translate hU) c

/-- The two ordered insertions of the current are covariant under the translations which fix
`U`. -/
theorem stepInsertion₂_torusUnitData_translate
    (c c' : Form1 N (SequenceAverages.N0 (torusOldSeq S e he R n hn))) :
    (torusUnitData hG S e he R r n hn U).pair.stepInsertion₂ hG
        ((torusUnitData hG S e he R r n hn U).pair.gaugeParameterReg hG) (translateForm t c)
          (translateForm t c') =
      (rowsTranslate hd).toLinearEquiv.conj
        ((torusUnitData hG S e he R r n hn U).pair.stepInsertion₂ hG
          ((torusUnitData hG S e he R r n hn U).pair.gaugeParameterReg hG) c c') := by
  have ht := transport_torusUnitData_translate hG r hd hU
  exact ht.stepInsertion₂_eq (ht.gaugeParameterReg_map (sumConst_translateForm0 _))
    (hessLin_torusUnitData_translate hU) c c'

end Pair

variable [CompactSpace G.carrier]

/-- **The form of the step built with the regular gauge parameter is covariant** under the
translations which fix the configuration (Supplement `S-sec:symbols`, `S-prop:current-terms`(b)),
the current being translated with the fields
(`unitFormWith_torusUnitData_formPullback_translation`). -/
theorem unitFormWith_gaugeParameterReg_torusUnitData_formPullback_translation (hr : G.IsLogRadius r)
    {U : Config N S.size} (hU : LatticeKappa.IsGField G U) {b : Site (S.cellNum (n + 1))}
    (hinv : AverageHolo.act ((S.cells (n + 1) hn).liftSymm
      (LatticeSymm.translation b : LatticeSymm (S.cellNum (n + 1)))).bond U = U)
    (c : Form1 N (SequenceAverages.N0 (torusOldSeq S e he R n hn)))
    (X X' : Form1 N (S.L * S.cellNum (n + 1))) :
    unitFormWith (torusUnitData hG S e he R r n hn U)
        (blockOperatorOf hG (torusUnitData hG S e he R r n hn U).S
          (torusUnitData hG S e he R r n hn U).pair
          ((torusUnitData hG S e he R r n hn U).pair.stepG1With hG
            ((torusUnitData hG S e he R r n hn U).pair.gaugeParameterReg hG)
            (translateForm (torusFineSymm S e he R n hn (LatticeSymm.translation b))⁻¹.shift c)))
        ((torusUnitData hG S e he R r n hn U).pair.stepH1 hG (torusUnitData hG S e he R r n hn U).J)
        (translateForm (torusFineSymm S e he R n hn (LatticeSymm.translation b))⁻¹.shift c)
        (((LatticeSymm.translation b).scale S.L).formPullback
          (torusUnitData hG S e he R r n hn U).config X)
        (((LatticeSymm.translation b).scale S.L).formPullback
          (torusUnitData hG S e he R r n hn U).config X') =
      unitFormWith (torusUnitData hG S e he R r n hn U)
        (blockOperatorOf hG (torusUnitData hG S e he R r n hn U).S
          (torusUnitData hG S e he R r n hn U).pair
          ((torusUnitData hG S e he R r n hn U).pair.stepG1With hG
            ((torusUnitData hG S e he R r n hn U).pair.gaugeParameterReg hG) c))
        ((torusUnitData hG S e he R r n hn U).pair.stepH1 hG (torusUnitData hG S e he R r n hn U).J)
        c X X' := by
  have hU₀ := translate_shift_inv_torusFineSymm_translation (e := e) (he := he) (R := R) hinv
  have ht := transport_torusUnitData_translate hG r
    (isoData_torusFineSymm_translation S e he R n hn b) hU₀
  have hB := ht.blockOperatorOf_eq (ht.stepG1With_eq
    (ht.gaugeParameterReg_map (sumConst_translateForm0 _)) (hessLin_torusUnitData_translate hU₀) c)
  refine unitFormWith_torusUnitData_formPullback_translation hG hr hU hinv ?_ c X X'
  exact hB

/-- **The part of the form of the step linear in the current is covariant** under the translations
which fix the configuration (Supplement `S-sec:symbols`, `S-prop:current-terms`(d)): the pull-back
of the forms carries it to that at the translated current. -/
theorem stepVertexForm_torusUnitData_formPullback_translation (hr : G.IsLogRadius r)
    {U : Config N S.size} (hU : LatticeKappa.IsGField G U) {b : Site (S.cellNum (n + 1))}
    (hinv : AverageHolo.act ((S.cells (n + 1) hn).liftSymm
      (LatticeSymm.translation b : LatticeSymm (S.cellNum (n + 1)))).bond U = U)
    (c : Form1 N (SequenceAverages.N0 (torusOldSeq S e he R n hn)))
    (X X' : Form1 N (S.L * S.cellNum (n + 1))) :
    stepVertexForm hG (torusUnitData hG S e he R r n hn U)
        ((torusUnitData hG S e he R r n hn U).pair.gaugeParameterReg hG)
        ((torusUnitData hG S e he R r n hn U).pair.stepH1 hG (torusUnitData hG S e he R r n hn U).J)
        (translateForm (torusFineSymm S e he R n hn (LatticeSymm.translation b))⁻¹.shift c)
        (((LatticeSymm.translation b).scale S.L).formPullback
          (torusUnitData hG S e he R r n hn U).config X)
        (((LatticeSymm.translation b).scale S.L).formPullback
          (torusUnitData hG S e he R r n hn U).config X') =
      stepVertexForm hG (torusUnitData hG S e he R r n hn U)
        ((torusUnitData hG S e he R r n hn U).pair.gaugeParameterReg hG)
        ((torusUnitData hG S e he R r n hn U).pair.stepH1 hG (torusUnitData hG S e he R r n hn U).J)
        c X X' := by
  have hd₀ := isoData_torusFineSymm_translation S e he R n hn b
  have hU₀ := translate_shift_inv_torusFineSymm_translation (e := e) (he := he) (R := R) hinv
  have hJ := J_torusUnitData_act (S := S) (e := e) (he := he) (R := R) (r := r) (n := n) (hn := hn)
    hG hU (LatticeSymm.translation b)
  rw [hinv, torusFinePullback_translation] at hJ
  have hB := stepInsertion_torusUnitData_translate (hG := hG) (r := r) hd₀ hU₀ c
  have hH := stepH1_torusUnitData_translate_of_eq (hG := hG) (r := r) hd₀ hU₀ hJ.symm
  simp only [stepVertexForm, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.BilinForm.flip_apply]
  refine congrArg₂ (· - ·) ?_ (congrArg₂ (· + ·) ?_ ?_)
  · refine unitFormBlockWith_torusUnitData_formPullback_translation hG hinv ?_ X X'
    exact hB
  · refine unitFormCurrentWith_torusUnitData_formPullback_translation hG hr hU hinv ?_ c X X'
    exact hH
  · refine unitFormCurrentWith_torusUnitData_formPullback_translation hG hr hU hinv ?_ c X' X
    exact hH

omit [CompactSpace G.carrier] in
/-- **The two ordered insertions are covariant** under the translations which fix the
configuration (Supplement `S-sec:symbols`, `S-prop:current-terms`(d)). -/
theorem stepVertexForm₂_torusUnitData_formPullback_translation
    {U : Config N S.size} {b : Site (S.cellNum (n + 1))}
    (hinv : AverageHolo.act ((S.cells (n + 1) hn).liftSymm
      (LatticeSymm.translation b : LatticeSymm (S.cellNum (n + 1)))).bond U = U)
    (c c' : Form1 N (SequenceAverages.N0 (torusOldSeq S e he R n hn)))
    (X X' : Form1 N (S.L * S.cellNum (n + 1))) :
    stepVertexForm₂ hG (torusUnitData hG S e he R r n hn U)
        ((torusUnitData hG S e he R r n hn U).pair.gaugeParameterReg hG)
        (translateForm (torusFineSymm S e he R n hn (LatticeSymm.translation b))⁻¹.shift c)
        (translateForm (torusFineSymm S e he R n hn (LatticeSymm.translation b))⁻¹.shift c')
        (((LatticeSymm.translation b).scale S.L).formPullback
          (torusUnitData hG S e he R r n hn U).config X)
        (((LatticeSymm.translation b).scale S.L).formPullback
          (torusUnitData hG S e he R r n hn U).config X') =
      stepVertexForm₂ hG (torusUnitData hG S e he R r n hn U)
        ((torusUnitData hG S e he R r n hn U).pair.gaugeParameterReg hG) c c' X X' := by
  have hB := stepInsertion₂_torusUnitData_translate (hG := hG) (r := r)
    (isoData_torusFineSymm_translation S e he R n hn b)
    (translate_shift_inv_torusFineSymm_translation (e := e) (he := he) (R := R) hinv) c c'
  refine unitFormBlockWith_torusUnitData_formPullback_translation hG hinv ?_ X X'
  exact hB

end Torus

end CoreLean.WilsonLoop
