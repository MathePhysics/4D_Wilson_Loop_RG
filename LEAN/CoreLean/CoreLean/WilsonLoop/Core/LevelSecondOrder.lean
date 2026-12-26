module

public import CoreLean.WilsonLoop.Core.LevelConfigAgreement
public import CoreLean.WilsonLoop.Core.LevelLayerCovariance
public import CoreLean.WilsonLoop.Core.SecondOrderLocality

/-!
# The second-order part of the averages of a level

Core `def:landau-operators`(iii): the averages of the old sequence of a level, as functions of a
`1`-form `A` at a configuration `U`, have the second-order part `𝖢^{(2)}(U)(A₁, A₂)`, a bilinear map
with values on the bonds of the layer.  This file reads it on the `𝔤`-valued `ℓ²` functions of the
lattices of the chain, and shows that its value at a bond of the cell `a` depends only on the
configuration and the two forms on a box around the centre of the cell, in the same way on all the
tori of the chain which contain the box.

## Main definitions

* `PairConcrete.Data.secondOrderL2`: the real compression of `𝖢^{(2)}`.
* `ZeroCouplingSetting.levelSecondOrderAt`: that of the old sequence of a level, on the bonds of
  the unit lattice of the level.

## Main statements

* `ZeroCouplingSetting.levelSecondOrderAt_eq`: in terms of upstream's `PairConcrete.C2`.
* `ZeroCouplingSetting.levelSecondOrderAt_apply`: a row, as a second derivative at `0` of the
  dimensionless form `B^{(j)}`.
* `ZeroCouplingSetting.levelSecondOrderAt_agree`: **locality**, with the same finite range on every
  torus.

## References

Core `def:landau-operators`(ii)–(iii), `prop:relative-average-order`(i), `def:unit-form`.
Supplement `S-sec:symbols`, `S-prop:current-terms`(d).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open GaugeGroup GaugeGroup.LieSpace Lattices SequenceIndex

/-- **The real compression of `𝖢^{(2)}`** (Core `def:landau-operators`(iii)): the second-order part
of the averages at the configuration of the pair, on `𝔤`-valued `1`-forms, projected onto `𝔤`. -/
def PairConcrete.Data.secondOrderL2 {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
    (d : PairConcrete.Data S N) (hG : G.LieInput) :
    LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S)) →ₗ[ℝ]
      LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S)) →ₗ[ℝ] LieSpace.L2 hG (LBond S) :=
  ((PairConcrete.C2 S d.inN d.log d.U).restrictScalars₁₂ ℝ ℝ).compl₁₂
    (valForm1L2 hG _) (valForm1L2 hG _) |>.compr₂ (projL2 hG _)

namespace WilsonLoop.ZeroCouplingSetting

open GridMaps LatticePaths MultiscaleAverages SequenceAverages
open scoped TowerAction LevelAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n m m' j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace

variable (n m j) in
/-- **The second-order part `𝖢^{(2)}(V)` of the averages of the old sequence of a level** (Core
`def:landau-operators`(iii)), read on the bonds of the unit lattice of the level, as the average
`levelLayerAverageAt`. -/
def levelSecondOrderAt (hj : j ≤ n) (V : Config N (P.levelSize n m 0)) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) →ₗ[ℝ]
        LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j)) :=
  ((P.levelUnitDataAt n m j hj V).pair.secondOrderL2 (S := P.levelSeq n m j hj) h𝔤).compr₂
    (((P.isFull_levelSeq n m j hj).lbondL2 h𝔤).trans
      (P.levelUnitForm1L2 n m j hj).symm).toLinearMap

/-- The second-order part of the averages in terms of upstream's `𝖢^{(2)}` at the configuration `V`,
through the two encodings of the layer bonds (Core `def:landau-operators`(iii)). -/
theorem levelSecondOrderAt_eq (hj : j ≤ n) (V : Config N (P.levelSize n m 0))
    (A₁ A₂ : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    P.levelSecondOrderAt n m j hj V A₁ A₂ =
      ((P.isFull_levelSeq n m j hj).lbondL2 h𝔤).trans (P.levelUnitForm1L2 n m j hj).symm
        (LieSpace.projL2 h𝔤 _ (PairConcrete.C2 (P.levelSeq n m j hj) (Average.InBall P.r)
          Average.logU V (LieSpace.valForm1L2 h𝔤 _ A₁) (LieSpace.valForm1L2 h𝔤 _ A₂))) := by
  have hC : ((P.levelUnitDataAt n m j hj V).pair.secondOrderL2 (S := P.levelSeq n m j hj) h𝔤) =
      (pairData (P.levelSeq n m j hj) P.r V 0 1).secondOrderL2 (S := P.levelSeq n m j hj) h𝔤 := by
    simp only [levelUnitDataAt, levelUnitData_pair, pairData, Config.cast_cast]
    exact congrArg (fun V ↦ (pairData (P.levelSeq n m j hj) P.r V 0 1).secondOrderL2
      (S := P.levelSeq n m j hj) h𝔤) (Config.cast_rfl V)
  rw [levelSecondOrderAt, hC]
  rfl

/-- **A row of the second-order part of the averages** (Core `def:landau-operators`(iii)): at the
offset `d` of the cell `a` it is `(2 a_j)⁻¹` times the second derivative at `0` of the
dimensionless form `B^{(j)}` of `a₀ A` at that offset from the centre of the cell. -/
theorem levelSecondOrderAt_apply (hj : j ≤ n) (U : Config N (P.levelSize n m 0))
    (A₁ A₂ : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)))
    (a : Site ((P.chainScales n m).cellNum (n + 1)))
    (d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) :
    (P.levelSecondOrderAt n m j hj U A₁ A₂).ofLp ((P.levelBondChart n m j hj).equiv (a, d)) =
      LieSpace.proj h𝔤 ((((2 * sp L (n + 1) j : ℝ) : ℂ))⁻¹ •
        fderiv ℂ (fderiv ℂ fun A ↦ PairConcrete.Bseq (P.chainScales n m).blockRadius
          (P.chainScales n m).mT (P.chainScales n m).k (Average.InBall P.r) Average.logU U
          (((eta L (n + 1) : ℝ) : ℂ) • A) j d.1
          (ofs (P.towerTranslationHom n m j a) fun i ↦ blockOffset _ (d.2 i))) 0
          (LieSpace.valForm1L2 h𝔤 _ A₁) (LieSpace.valForm1L2 h𝔤 _ A₂)) := by
  have hS := P.isFull_levelSeq n m j hj
  let c := Site.bondCastEquiv (P.levelSize_eq_L_mul_cellNum n m j hj)
  let t := (P.towerBondChart n m j (hj.trans n.le_succ)).equiv (a, d)
  have ht : hS.lbondEquiv (hS.lbondEquiv.symm t) = t := hS.lbondEquiv.apply_symm_apply t
  rw [levelSecondOrderAt_eq, P.levelBondChart_eq_map_towerBondChart n m j hj, levelUnitForm1L2,
    LieSpace.castForm1L2, LinearIsometryEquiv.piLpCongrLeft_symm]
  change LieSpace.proj h𝔤 (PairConcrete.C2 (P.levelSeq n m j hj) (Average.InBall P.r) Average.logU
    U (LieSpace.valForm1L2 h𝔤 _ A₁) (LieSpace.valForm1L2 h𝔤 _ A₂)
      (hS.lbondEquiv.symm (c.symm (c t)))) = _
  rw [c.symm_apply_apply]
  have ht₂ : crd (P.levelSeq n m j hj) j (hS.lbondEquiv.symm t).1.2.1 =
      ofs (P.towerTranslationHom n m j a) fun i ↦ blockOffset _ (d.2 i) := by
    refine (congrArg Prod.snd ht).trans ?_
    simp only [t, towerBondChart, AddAction.FundamentalChart.prodSnd_equiv_apply,
      towerChart_equiv_apply, Site.cast_intCast]
    rfl
  rw [← ht₂]
  rfl

/-- **Locality of the second-order part of the averages** (Core `def:landau-operators`(iii),
`prop:relative-average-order`(i)): its value at a bond of the cell `a` is determined by the
configuration and the two forms on the box of the radius `radL_j (L^{n+1-j})` around the centre of
the cell, in the same way on all the tori of the chain larger than the box. -/
theorem levelSecondOrderAt_agree (hj : j ≤ n)
    (hm : 2 * radL ((L - 1) / 2) j (L ^ (n + 1 - j)) < P.levelSize n m 0)
    (hm' : 2 * radL ((L - 1) / 2) j (L ^ (n + 1 - j)) < P.levelSize n m' 0)
    {U : Config N (P.levelSize n m 0)} {U' : Config N (P.levelSize n m' 0)}
    {A₁ A₂ : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))}
    {A₁' A₂' : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m' 0))}
    {a : Site ((P.chainScales n m).cellNum (n + 1))}
    {a' : Site ((P.chainScales n m').cellNum (n + 1))}
    (hU : AgreeOn U U' (P.towerTranslationHom n m 0 a) (P.towerTranslationHom n m' 0 a')
      (radL ((L - 1) / 2) j (L ^ (n + 1 - j))))
    (h₁ : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (radL ((L - 1) / 2) j (L ^ (n + 1 - j)) : ℤ)) → ∀ μ,
      A₁'.ofLp (μ, ofs (P.towerTranslationHom n m' 0 a') v) =
        A₁.ofLp (μ, ofs (P.towerTranslationHom n m 0 a) v))
    (h₂ : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (radL ((L - 1) / 2) j (L ^ (n + 1 - j)) : ℤ)) → ∀ μ,
      A₂'.ofLp (μ, ofs (P.towerTranslationHom n m' 0 a') v) =
        A₂.ofLp (μ, ofs (P.towerTranslationHom n m 0 a) v))
    (d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) :
    (P.levelSecondOrderAt n m' j hj U' A₁' A₂').ofLp
        ((P.levelBondChart n m' j hj).equiv (a', d)) =
      (P.levelSecondOrderAt n m j hj U A₁ A₂).ofLp ((P.levelBondChart n m j hj).equiv (a, d)) := by
  have ht := hj.trans n.le_succ
  rw [levelSecondOrderAt_apply, levelSecondOrderAt_apply]
  refine congrArg (fun X ↦ LieSpace.proj h𝔤 ((((2 * sp L (n + 1) j : ℝ) : ℂ))⁻¹ • X)) ?_
  have e := P.upN_towerTranslationHom (m := m) ht a
  have e' := P.upN_towerTranslationHom (m := m') ht a'
  refine fderiv_fderiv_Bseq_agree (P.chainScales n m).blockRadius (Average.InBall P.r)
    Average.logU U U' (P.le_chainScales_k m ht) (P.le_chainScales_k m' ht)
    (P.towerTranslationHom n m j a) (P.towerTranslationHom n m' j a') (L ^ (n + 1 - j)) hm hm'
    ?_ ?_ ?_ _ (fun i ↦ ?_) d.1
  · rw [e]; erw [e']; exact hU
  · rw [e]; erw [e']; exact fun v hv μ ↦ congrArg LieSpace.val (h₁ v hv μ)
  · rw [e]; erw [e']; exact fun v hv μ ↦ congrArg LieSpace.val (h₂ v hv μ)
  · rw [Int.abs_eq_natAbs]
    have := natAbs_blockOffset_le P.odd_L.pow (d.2 i)
    omega

end WilsonLoop.ZeroCouplingSetting

end CoreLean
