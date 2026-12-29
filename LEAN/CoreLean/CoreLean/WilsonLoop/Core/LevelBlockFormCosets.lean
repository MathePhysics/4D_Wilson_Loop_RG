module

public import CoreLean.WilsonLoop.Core.LevelStepTranslation
public import CoreLean.WilsonLoop.Core.RegularGaugeParameterCosets
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochInvariants

/-!
# On the Bloch cosets, the first term of the form of a level does not see the regularisation

Supplement `S-sec:symbols` ("Cosets").  On the torus `𝕋_m` of the chain for the step `n + 1`, at
the level `j ≤ n`, let a finite group `K` of translations `τ k` of the top lattice fix the
configuration `U` and the current `c`.  The translations act on the `0`- and `1`-forms by
representations (`StraightExtension.translateForm0Rep`, `StraightExtension.translateFormRep`), and
their lifts are transports of the pair of the level to itself
(`transport_torusUnitData_translate`) which intertwine its Hessian
(`hessLin_torusUnitData_translate`) and `Σ` (`SequenceOperators.sumConst_translateForm0`); `Σ` is
invariant (`SequenceOperators.sumConst_translateForm0_eq`), so that it vanishes on the `0`-forms
of zero average (`Representation.map_eq_zero_of_mem_ker_averageMap`).  So on the functions on the
bonds of the layers whose sum over the translations vanishes, `(Q G₁(U, c) Q^*)ᴰ - 𝖺` built with
the regular gauge parameter `φ̃` is the operator of the step
(`blockOperatorOf_stepG1Reg_torusUnitData_apply_eq` on the tori, for any finite group of
isometric translations; `ZeroCouplingSetting.blockOperatorOf_stepG1Reg_levelUnitData_apply_eq` at
the levels; both from `PairConcrete.Data.blockOperatorOf_stepG1With_gaugeParameterReg_apply_eq`).

The embedding of the chart `C v` of a vector `v` of a Bloch block of a coset `𝒪 ≠ ℤp` is such a
function, for `K = T_p = ker ψ₀`: the chart and the embedding are covariant
(`UnitFormData.proj_lieForm_starRep`, `embed_torusUnitData_act`), and the sum over `T_p` of the
translates of `v` vanishes (`Representation.sum_ker_apply_eq_zero_of_mem_blochBlock`):
`embed_proj_lieForm_mem_sumKer_of_mem_blochBlock`.

## Main statements

* `UnitFormData.proj_lieForm_starRep`: the chart intertwines the translations of the star bonds
  with the pull-back of the forms along the translations.
* `blockOperatorOf_stepG1Reg_torusUnitData_apply_eq`,
  `ZeroCouplingSetting.blockOperatorOf_stepG1Reg_levelUnitData_apply_eq`: on the functions of
  zero sum over a finite group of translations fixing `U` and `c`, the first terms built with `φ̃`
  and with `φ` agree.
* `ZeroCouplingSetting.embed_proj_lieForm_starRep`: the embedded chart of a level intertwines the
  translations of the star bonds with those of the functions on the bonds of the layers.
* `ZeroCouplingSetting.embed_proj_lieForm_mem_sumKer_of_mem_blochBlock`: the embedded charts of
  the vectors of the Bloch blocks of the cosets `𝒪 ≠ ℤp` have zero sum over `T_p`.

## References

* Supplement `S-sec:symbols` ("Cosets"), `S-prop:current-terms`(b), (c), `S-eq:g-one-inverse`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WilsonLoop

open StraightExtension Lattices SequenceIndex SequenceAverages PairConcrete CompressedInverse
  SequenceOperators RetainedSmallField SignedPerm _root_.CoreLean.GaugeGroup

/-! ### The chart and the translations -/

namespace UnitFormData

variable [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {L m : ℕ} [NeZero m] [NeZero (L * m)]
  {d : UnitFormData N L m}

/-- **The chart intertwines the translations of the star bonds with the pull-back of the forms
along the translations under which the data are invariant**: `C(B̃(· + L a)) = k^*_V (C B̃)`,
`k = (translation a).scale L`.  The translation of the star bonds is the pull-back along `k`
(`CoordinateSets.starRep_eq_lieFormPullbackL2`), which `lieForm` carries to that of the forms
(`LatticeSymm.lieForm_lieFormPullback`), and `C` is covariant (`IsInvariant.proj_formPullback`).  No
real setting and no bound on the loops are needed. -/
theorem proj_lieForm_starRep (hS : d.sets.IsTranslationInvariant)
    (hVG : LatticeKappa.IsGField G d.config) {a : Site m}
    (ha : d.IsInvariant hG (LatticeSymm.translation a)) (hL : Odd L) {H : Type*}
    [AddCommGroup H] (φ : H →+ Site m) {g : Multiplicative H} (hg : φ g.toAdd = a)
    (f : PiLp 2 fun _ : d.sets.starBonds ↦ LieSpace hG) :
    d.proj (lieForm hG _ (d.sets.starRep hS φ _ g f).ofLp) =
      ((LatticeSymm.translation a).scale L).formPullback d.config
        (d.proj (lieForm hG _ f.ofLp)) := by
  subst hg
  rw [show (d.sets.starRep hS φ _ g f).ofLp = ((LatticeSymm.translation (φ g.toAdd)).scale
      L).lieFormPullback hG hVG _ _ (hS.imageBond_mem_starBonds_iff _) f.ofLp from
    congrArg WithLp.ofLp (LinearMap.congr_fun
      (CoordinateSets.starRep_eq_lieFormPullbackL2 hS hG φ g hVG) f),
    LatticeSymm.lieForm_lieFormPullback]
  exact IsInvariant.proj_formPullback hS hL ha _

end UnitFormData

/-! ### The first term of the form of a level off the invariant functions -/

section Torus

variable [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} [NeZero R] {n : ℕ} {hn : n + 1 ≤ S.k}

/-- **On the functions on the bonds of the layers of zero sum over a finite group of translations
fixing `U` and `c`, `(Q G₁(U, c) Q^*)ᴰ - 𝖺` of a pair of the torus built with the regular gauge
parameter is the operator of the step** (Supplement `S-sec:symbols`, "Cosets"), where the
compressed `D^*D + Σ`, `G₁(U, c)⁻¹` and `Q G₁(U, c) Q^*` built with `φ̃` are invertible
(`PairConcrete.Data.RegInvertible`): the translations are transports of the pair to itself
(`transport_torusUnitData_translate`), which intertwine the Hessian
(`hessLin_torusUnitData_translate`) and `Σ` (`sumConst_translateForm0`), fix `c`, and on whose
`0`-forms of zero average `Σ` vanishes, being invariant (`sumConst_translateForm0_eq`;
`Data.blockOperatorOf_stepG1With_gaugeParameterReg_apply_eq`). -/
theorem blockOperatorOf_stepG1Reg_torusUnitData_apply_eq {U : Config N S.size} {K : Type*}
    [AddCommGroup K] [Fintype K] {τ : K →+ Site (SequenceAverages.N0 (torusOldSeq S e he R n hn))}
    (hd : ∀ k, idPerm.IsoData (torusOldSeq S e he R n hn) n (τ k))
    (hU : ∀ k, translate U ((τ k).cast
      ((DomainSeq.torus S e he R (n + 1) hn).size_eq_N0_oldSeq n).symm) = U)
    {c : Form1 N (SequenceAverages.N0 (torusOldSeq S e he R n hn))}
    (hc : ∀ k, translateForm (τ k) c = c)
    (hR : (torusUnitData hG S e he R r n hn U).pair.RegInvertible hG c)
    {μ : LBond (torusOldSeq S e he R n hn) → Mat}
    (hμ : μ ∈ sumKer (R := ℂ) fun k ↦ (rowsTranslate (hd k)).toLinearEquiv.toLinearMap) :
    blockOperatorOf hG (torusOldSeq S e he R n hn) (torusUnitData hG S e he R r n hn U).pair
        ((torusUnitData hG S e he R r n hn U).pair.stepG1With hG
          ((torusUnitData hG S e he R r n hn U).pair.gaugeParameterReg hG) c) μ =
      blockOperatorOf hG (torusOldSeq S e he R n hn) (torusUnitData hG S e he R r n hn U).pair
        ((torusUnitData hG S e he R r n hn U).pair.stepG1 hG c) μ := by
  let : Invertible (Fintype.card (Multiplicative K) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  let ρ₀ : Representation ℂ (Multiplicative K) (Form0 N _) :=
    (translateForm0Rep N _).comp τ.toMultiplicative
  let ρ₁ : Representation ℂ (Multiplicative K) (Form1 N _) :=
    (translateFormRep N _).comp τ.toMultiplicative
  have h₁ (g : Multiplicative K) :
      ρ₁.toLinearEquiv g = (translateForm (τ g.toAdd)).toLinearEquiv :=
    LinearEquiv.ext fun _ ↦ rfl
  exact Data.blockOperatorOf_stepG1With_gaugeParameterReg_apply_eq (S := torusOldSeq S e he R n hn)
    (e₀ := fun g ↦ (translateForm0 (τ g.toAdd)).toLinearEquiv) (ρ₁ := ρ₁)
    (eB := fun g ↦ (bptTranslate (hd g.toAdd)).toLinearEquiv)
    (eL := fun g ↦ (rowsTranslate (hd g.toAdd)).toLinearEquiv)
    (fun g ↦ by rw [h₁]; exact transport_torusUnitData_translate hG r (hd _) (hU _))
    (fun g A ↦ hessLin_torusUnitData_translate (hU g.toAdd) A)
    (fun g l ↦ sumConst_translateForm0 _ l)
    (fun _ hl ↦ ρ₀.map_eq_zero_of_mem_ker_averageMap (fun g l ↦ sumConst_translateForm0_eq _ l)
      ((sumKer_eq_ker_averageMap ρ₀).le hl))
    (fun g ↦ hc g.toAdd) hR
    (mem_sumKer.2 ((Fintype.sum_equiv Multiplicative.toAdd _ _ fun _ ↦ rfl).trans
      (mem_sumKer.1 hμ)))

end Torus

namespace ZeroCouplingSetting

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  {P : ZeroCouplingSetting G L} {n m : ℕ}

/-- **On the functions on the bonds of the layers of zero sum over a finite group of translations
of the top lattice fixing `U` and `c`, `(Q G₁(U, c) Q^*)ᴰ - 𝖺` of a level built with the regular
gauge parameter is the operator of the step** (Supplement `S-sec:symbols`, "Cosets"), where the
compressed `D^*D + Σ`, `G₁(U, c)⁻¹` and `Q G₁(U, c) Q^*` built with `φ̃` are invertible
(`blockOperatorOf_stepG1Reg_torusUnitData_apply_eq`). -/
theorem blockOperatorOf_stepG1Reg_levelUnitData_apply_eq {j : ℕ} (hj : j ≤ n)
    {U : Config N (P.chainScales n m).size} {K : Type*} [AddCommGroup K] [Fintype K]
    {τ : K →+ Site ((P.chainScales n m).cellNum (n + 1))}
    (hU : ∀ k, P.IsTopTranslationInvariant n m U (τ k))
    {c : Form1 N (SequenceAverages.N0 (P.levelSeq n m j hj))}
    (hc : ∀ k, translateForm (P.levelFineTranslationHom n m j hj (τ k)) c = c)
    (hR : (P.levelUnitData n m j hj U).pair.RegInvertible G.lieInput_of_compactSpace c)
    {μ : LBond (P.levelUnitData n m j hj U).S → Mat}
    (hμ : μ ∈ sumKer (R := ℂ) fun k ↦
      (rowsTranslate (P.isoData_levelFineTranslationHom hj (τ k))).toLinearEquiv.toLinearMap) :
    blockOperatorOf G.lieInput_of_compactSpace _ (P.levelUnitData n m j hj U).pair
        ((P.levelUnitData n m j hj U).pair.stepG1With G.lieInput_of_compactSpace
          ((P.levelUnitData n m j hj U).pair.gaugeParameterReg G.lieInput_of_compactSpace) c) μ =
      blockOperatorOf G.lieInput_of_compactSpace _ (P.levelUnitData n m j hj U).pair
        ((P.levelUnitData n m j hj U).pair.stepG1 G.lieInput_of_compactSpace c) μ := by
  have key := blockOperatorOf_stepG1Reg_torusUnitData_apply_eq
    (hG := G.lieInput_of_compactSpace) (r := P.r) (τ := (P.levelFineTranslationHom n m j hj).comp τ)
    (fun k ↦ P.isoData_levelFineTranslationHom hj (τ k))
    (fun k ↦ (hU k).translate_levelFineTranslationHom hj) hc hR (μ := μ) hμ
  -- `exact` unfolds the data of the level (maximum recursion); `convert` matches the parts
  dsimp only [levelUnitData_S]
  convert key using 2

/-- **The embedded chart of a level intertwines the translations of the star bonds with those of
the functions on the bonds of the layers** (Supplement `S-sec:symbols`, "Cosets"), at a
configuration invariant under the lift of `a`: `ι C(g • f) = θ_{-a} (ι C f)` for `φ g = ψ_j a`,
`θ_{-a}` the translation by `-a`
of the fine lattice of the level (`UnitFormData.proj_lieForm_starRep`, `embed_torusUnitData_act`,
`torusLayerPullback_translation`). -/
theorem embed_proj_lieForm_starRep {j : ℕ} (hj : j ≤ n) {U : Config N (P.chainScales n m).size}
    (hUG : LatticeKappa.IsGField G U) {a : Site ((P.chainScales n m).cellNum (n + 1))}
    (hU : P.IsTopTranslationInvariant n m U a)
    {H : Type*} [AddCommGroup H] (φ : H →+ Site ((P.chainScales n m).cellNum (j + 1)))
    {g : Multiplicative H} (hg : φ g.toAdd = P.levelTranslationHom n m j a)
    (f : PiLp 2 fun _ : (P.levelSets n m j hj).starBonds ↦ LieSpace G.lieInput_of_compactSpace) :
    (P.levelUnitData n m j hj U).embed ((P.levelUnitData n m j hj U).proj
      (lieForm G.lieInput_of_compactSpace _ ((P.levelSets n m j hj).starRep
        (P.isTranslationInvariant_levelSets n m j hj) φ _ g f).ofLp)) =
      rowsTranslate (P.isoData_levelFineTranslationHom hj (-a))
        ((P.levelUnitData n m j hj U).embed ((P.levelUnitData n m j hj U).proj
          (lieForm G.lieInput_of_compactSpace _ f.ofLp))) := by
  have hp : (P.levelUnitData n m j hj U).proj (lieForm G.lieInput_of_compactSpace _
      ((P.levelSets n m j hj).starRep (P.isTranslationInvariant_levelSets n m j hj) φ _ g f).ofLp) =
      ((LatticeSymm.translation (P.levelTranslationHom n m j a)).scale
        (P.chainScales n m).L).formPullback (P.levelUnitData n m j hj U).config
        ((P.levelUnitData n m j hj U).proj (lieForm G.lieInput_of_compactSpace _ f.ofLp)) :=
    UnitFormData.proj_lieForm_starRep (P.isTranslationInvariant_levelSets n m j hj)
      (isGField_config_torusUnitData G.lieInput_of_compactSpace P.isLogRadius hUG)
      (hU.isInvariant_levelUnitData hj hUG) (P.chainScales n m).odd_L φ hg f
  have e := embed_torusUnitData_act G.lieInput_of_compactSpace (S := P.chainScales n m)
    (e := P.e) (he := Scales.le_mT_torusChain) (R := P.R) (r := P.r) (n := j)
    (hn := Nat.succ_le_succ hj) (LatticeSymm.translation (P.levelTranslationHom n m j a)) U
    ((P.levelUnitData n m j hj U).proj (lieForm G.lieInput_of_compactSpace _ f.ofLp))
  rw [hU.act_levelTranslationHom hj] at e
  refine (congrArg _ hp).trans (e.trans ((DFunLike.congr_fun (torusLayerPullback_translation
    (S := P.chainScales n m) (e := P.e) (he := Scales.le_mT_torusChain) (R := P.R) (r := P.r)
    (n := j) (hn := Nat.succ_le_succ hj) _ U) _).trans
      (DFunLike.congr_fun (rowsTranslate_congr _ _ ?_) _)))
  rw [P.shift_inv_torusFineSymm_levelTranslationHom hj a, map_neg]

/-- **The embedded charts of the vectors of the Bloch blocks of the cosets `𝒪 ≠ ℤp` have zero sum
over the translations of `T_p = ker ψ₀`** (Supplement `S-sec:symbols`, "Cosets"), at a
configuration invariant under the lifts of `T_p`: the embedded chart intertwines the translations
(`embed_proj_lieForm_starRep`), and the sum over `T_p` of the translates of a vector of the block
vanishes (`Representation.sum_ker_apply_eq_zero_of_mem_blochBlock`). -/
theorem embed_proj_lieForm_mem_sumKer_of_mem_blochBlock {j : ℕ} (hj : j ≤ n)
    {U : Config N (P.chainScales n m).size} (hUG : LatticeKappa.IsGField G U)
    {H : Type*} [AddCommGroup H]
    [Fintype H] {θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))} {ψ₀ : AddChar H ℂ}
    [Fintype ψ₀.ker] (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y))
    {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)} (hO : O ≠ ψ₀.blochPair 0)
    {w : PiLp 2 fun _ : (P.levelSets n m j hj).starBonds ↦ LieSpace G.lieInput_of_compactSpace}
    (hw : w ∈ ((P.levelSets n m j hj).starRep (P.isTranslationInvariant_levelSets n m j hj)
      ((P.levelTranslationHom n m j).comp θ) (LieSpace G.lieInput_of_compactSpace)).blochBlock
        ψ₀ O) :
    (P.levelUnitData n m j hj U).embed ((P.levelUnitData n m j hj U).proj
        (lieForm G.lieInput_of_compactSpace _ w.ofLp)) ∈
      sumKer (R := ℂ) fun y : ψ₀.ker ↦
        (rowsTranslate (P.isoData_levelFineTranslationHom hj (θ y))).toLinearEquiv.toLinearMap := by
  dsimp only [levelUnitData_S]
  rw [mem_sumKer]
  -- reindex by `y ↦ -y`, and read each translate of the chart as the chart of a translate
  rw [← Fintype.sum_equiv (Equiv.neg ψ₀.ker) _ _ fun _ ↦ rfl]
  have h (y : ψ₀.ker) := embed_proj_lieForm_starRep hj hUG (hU y y.2)
    ((P.levelTranslationHom n m j).comp θ) (g := Multiplicative.ofAdd (y : H)) rfl w
  refine (Finset.sum_congr rfl fun y _ ↦ (DFunLike.congr_fun (rowsTranslate_congr _ _ ?_) _).trans
    (h y).symm).trans ?_
  · rw [Equiv.neg_apply, AddSubgroup.coe_neg, map_neg, map_neg]
  have hz : (P.levelUnitData n m j hj U).embed ((P.levelUnitData n m j hj U).proj
      (lieForm G.lieInput_of_compactSpace _ (∑ y : ψ₀.ker, (P.levelSets n m j hj).starRep
        (P.isTranslationInvariant_levelSets n m j hj) ((P.levelTranslationHom n m j).comp θ) _
          (Multiplicative.ofAdd (y : H)) w).ofLp)) =
      ∑ y : ψ₀.ker, (P.levelUnitData n m j hj U).embed ((P.levelUnitData n m j hj U).proj
        (lieForm G.lieInput_of_compactSpace _ ((P.levelSets n m j hj).starRep
          (P.isTranslationInvariant_levelSets n m j hj) ((P.levelTranslationHom n m j).comp θ) _
            (Multiplicative.ofAdd (y : H)) w).ofLp)) := by
    simp only [WithLp.ofLp_sum, map_sum]
  refine hz.symm.trans ?_
  rw [Representation.sum_ker_apply_eq_zero_of_mem_blochBlock hO hw, WithLp.ofLp_zero, map_zero,
    map_zero, map_zero]
  rfl

end ZeroCouplingSetting

end WilsonLoop

end CoreLean
