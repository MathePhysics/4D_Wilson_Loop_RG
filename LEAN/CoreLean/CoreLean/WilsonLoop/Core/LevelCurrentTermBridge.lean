module

public import CoreLean.WilsonLoop.Core.FullSeqReFormOperator
public import CoreLean.WilsonLoop.Core.LevelCurrentTermOne
public import CoreLean.WilsonLoop.Core.LevelStepOperatorBridge

/-!
# The current term of the step in terms of the operators of the pair

The operator of the second term `⟨H₁ h C̃^{(2)}(B, B'), c⟩` of the form of the unit lattice of a
level (Core `eq:unit-form`) at the trivial configuration, with `H₁` at the current `0` and the
pairing with a free current `c`, is `levelCurrentTermOne`.

## Main statements

* `ZeroCouplingSetting.stepH1_levelUnitData_one_valL2`: `H₁(1, 0)` is `levelMinimiserOne` on the
  `𝔤`-valued functions.
* `ZeroCouplingSetting.reFormL2Operator_unitFormCurrentWith_levelUnitData_one`: the operator of the
  current term.

## References

Core `def:unit-form`, `eq:unit-form`, `def:landau-operators`(iv).  Supplement
`S-prop:current-terms`(b).
-/

@[expose] public section

open scoped Ring RealInnerProductSpace

noncomputable section

namespace CoreLean

open CompressedInverse GaugeGroup GaugeGroup.LieSpace Lattices MultiscaleAverages PairConcrete
  SequenceIndex SequenceAverages SequenceOperators WilsonLoop

/-- The current of the pair of the data is that of the data. -/
theorem WilsonLoop.UnitFormData.pair_J {N L m : ℕ} (d : UnitFormData N L m) : d.pair.J = d.J :=
  rfl

/-- **`H₁(U, J)` of the data of the unit lattice on the `𝔤`-valued functions** (Core
`def:landau-operators`(iv)): `Lattices.SeqDom.IsFull.stepH1_valL2` with the current of the
data. -/
theorem WilsonLoop.UnitFormData.stepH1_valL2 {N : ℕ} [NeZero N] {G : GaugeGroup N}
    (hG : G.LieInput) {L m p : ℕ} (d : UnitFormData N L m) (h : d.S.IsFull p)
    (hQ : PreservesLie G (Qseq d.S d.pair.inN d.pair.log d.pair.U ∘ₗ
      (LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4)
        (Site (SequenceAverages.N0 d.S))).toLinearMap))
    (hΩ : d.pair.ΩD = Set.univ) {G₁ : Module.End ℂ (Form1 N (SequenceAverages.N0 d.S))}
    {Gr : Module.End ℝ (LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 d.S)))}
    (hG₁ : ∀ A, G₁ (valForm1L2 hG _ A) = valForm1L2 hG _ (Gr A)) (hJ : d.pair.stepG1 hG d.J = G₁)
    {q : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 d.S)) →ₗ[ℝ] LieSpace.L2 hG (LBond d.S)}
    (hq : q = layerAverageL2 d.S hG d.pair.inN d.pair.log d.pair.U)
    (hu : IsUnit (q ∘ₗ Gr ∘ₗ q.adjoint)) {f : LieSpace.L2 hG (LBond d.S)}
    {g : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 d.S))}
    (hg : (Gr ∘ₗ q.adjoint ∘ₗ (q ∘ₗ Gr ∘ₗ q.adjoint)⁻¹ʳ) f = g) :
    d.pair.stepH1 hG d.J (valL2 hG _ f) = valForm1L2 hG _ g := by
  rw [← UnitFormData.pair_J] at hJ ⊢
  exact h.stepH1_valL2 hG hQ (d.pair.stepG1_piF1_univ hG hΩ hJ) hG₁ hJ hq hu hg

namespace WilsonLoop.ZeroCouplingSetting

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n m j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace

/-- **`H₁(1, 0)` of the pair of a level** (Core `def:landau-operators`(iv)) is `levelMinimiserOne`
on the `𝔤`-valued functions, the bonds of the layer read on the unit lattice of the level. -/
theorem stepH1_levelUnitData_one_valL2 (hj : j ≤ n)
    (B : LieSpace.L2 G.lieInput_of_compactSpace (LBond (P.levelSeq n m j hj))) :
    (P.levelUnitData n m j hj 1).pair.stepH1 h𝔤 (P.levelUnitData n m j hj 1).J
        (valL2 h𝔤 _ B) =
      valForm1L2 h𝔤 _ (P.levelMinimiserOne n m j hj
        (((P.isFull_levelSeq n m j hj).lbondL2 h𝔤).trans
          (P.levelUnitForm1L2 n m j hj).symm B)) := by
  have ha := pow_ne_zero 2 ((P.chainScales n m).spacing_pos 0).ne'
  have hj' := hj.trans n.le_succ
  let u := ((P.isFull_levelSeq n m j hj).lbondL2 h𝔤).trans (P.levelUnitForm1L2 n m j hj).symm
  obtain ⟨q, hq⟩ : ∃ q : LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0)) →ₗ[ℝ]
      LieSpace.L2 h𝔤 (LBond (P.levelSeq n m j hj)), q = layerAverageL2 (P.levelSeq n m j hj) h𝔤
    (P.levelUnitData n m j hj 1).pair.inN (P.levelUnitData n m j hj 1).pair.log
      (P.levelUnitData n m j hj 1).pair.U := ⟨_, rfl⟩
  have hQ : P.levelLayerAverageAt n m j hj 1 = u.toLinearEquiv.toLinearMap ∘ₗ q := by
    rw [hq]
    unfold levelLayerAverageAt levelUnitDataAt
    rw [Config.cast_one]
  have hs : Function.Surjective q := fun x ↦ by
    obtain ⟨A, hA⟩ := P.surjective_levelLayerAverageAt_one hj (u x)
    rw [hQ] at hA
    exact ⟨A, u.injective hA⟩
  obtain ⟨Gr, hGr⟩ : ∃ Gr, Gr = (P.levelStepOperatorOne n m j hj 0)⁻¹ʳ := ⟨_, rfl⟩
  have hT : Gr = (P.chainScales n m).spacing 0 ^ 2 • (P.levelDeltaAOne n m j)⁻¹ʳ := by
    rw [hGr, levelStepOperatorOne_zero, Ring.inverse_smul (inv_ne_zero ha), inv_inv]
  have hu : IsUnit (q ∘ₗ Gr ∘ₗ q.adjoint) := by
    rw [hT, LinearMap.smul_comp, LinearMap.comp_smul, ← Units.smul_mk0 ha]
    exact ((P.isPositive_levelDeltaAOne hj').isUnit_averageCovariance
      (P.isUnit_levelDeltaAOne hj') hs).smul _
  have hc : IsUnit (P.levelStepOperatorOne n m j hj 0) := by
    rw [levelStepOperatorOne_zero, ← Units.smul_mk0 (inv_ne_zero ha)]
    exact (P.isUnit_levelDeltaAOne hj').smul _
  obtain ⟨c, hc0⟩ : ∃ c : LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0)), c = 0 := ⟨_, rfl⟩
  have hJ : valForm1L2 h𝔤 (P.levelSize n m 0) c = (P.levelUnitData n m j hj 1).J := by
    have h0 : (P.levelUnitData n m j hj 1).pair.J = 0 := by
      rw [levelUnitData_one_pair]
      rfl
    refine Eq.trans ?_ (Eq.symm h0)
    rw [hc0]
    exact map_zero (valForm1L2 h𝔤 (P.levelSize n m 0))
  rw [← hc0] at hGr hc
  have h1 := LinearMap.congr_fun (LinearMap.comp_ringInverse_eq_constrainedMinimiser ha one_ne_zero
    (hGr ▸ hT) (one_smul ℝ q.adjoint).symm) B
  have h2 : P.levelMinimiserOne n m j hj (u B) =
      LinearMap.constrainedMinimiser (P.levelDeltaAOne n m j) q B := by
    rw [levelMinimiserOne, hQ]
    exact LinearMap.congr_fun
      (LinearMap.constrainedMinimiser_isometry_comp (P.levelDeltaAOne n m j) q u) B
  exact (P.levelUnitData n m j hj 1).stepH1_valL2 h𝔤 (P.isFull_levelSeq n m j hj)
    (PairConcrete.Data.preservesLie_qseq_of_U_eq_one h𝔤 (P.levelUnitData_one_U n m j hj)
      (by rw [levelUnitData_one_pair]; exact Average.logU_one))
    (by rw [levelUnitData_one_pair]; rfl) (Gr := (P.levelStepOperatorOne n m j hj c)⁻¹ʳ)
    (P.stepG1With_levelUnitData_one_valForm1L2 hj hc)
    (congrArg (fun J ↦ (P.levelUnitData n m j hj 1).pair.stepG1 h𝔤 J) hJ.symm) hq (hGr ▸ hu)
    (h1.trans h2.symm)

/-- **`H₁(1, 0)` on the `1`-forms of the unit lattice**: the embedding into the functions on the
bonds of the layers carries the unit `a_j⁻¹` of the `1`-forms of the level. -/
theorem stepH1_levelUnitData_one_embed_valForm1L2 (hj : j ≤ n)
    (A : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j))) :
    (P.levelUnitData n m j hj 1).pair.stepH1 h𝔤 (P.levelUnitData n m j hj 1).J
        ((P.levelUnitData n m j hj 1).embed (valForm1L2 h𝔤 _ A)) =
      valForm1L2 h𝔤 _
        (((P.chainScales n m).spacing j)⁻¹ • P.levelMinimiserOne n m j hj A) := by
  have hx := (P.isFull_levelSeq n m j hj).layerEmbed_valForm1L2_mem h𝔤
    (P.levelSize_eq_L_mul_cellNum n m j hj) A
  have hy := LinearMap.congr_fun (P.projL2_levelUnitData_embed_valForm1L2 n m j hj 1) A
  let u := ((P.isFull_levelSeq n m j hj).lbondL2 h𝔤).trans (P.levelUnitForm1L2 n m j hj).symm
  have hu : u (projL2 h𝔤 _ ((P.levelUnitData n m j hj 1).embed (valForm1L2 h𝔤 _ A))) =
      ((P.chainScales n m).spacing j)⁻¹ • A := by
    have hy' : projL2 h𝔤 _ ((P.levelUnitData n m j hj 1).embed (valForm1L2 h𝔤 _ A)) =
        ((P.chainScales n m).spacing j)⁻¹ • u.symm A := hy
    rw [← u.apply_symm_apply A, ← map_smul, u.apply_symm_apply A]
    exact congrArg u hy'
  have h := P.stepH1_levelUnitData_one_valL2 hj
    (projL2 h𝔤 _ ((P.levelUnitData n m j hj 1).embed (valForm1L2 h𝔤 _ A)))
  rw [← map_smul, ← hu]
  refine Eq.trans ?_ h
  exact congrArg _ (valL2_projL2_of_mem hx).symm

/-- **The operator of the current term `⟨H₁ h C̃^{(2)}(B, B'), c⟩`** of Core `eq:unit-form` in a
free current `c` (Supplement `S-prop:current-terms`(b)). -/
theorem reFormL2Operator_unitFormCurrentWith_levelUnitData_one (hj : j ≤ n)
    (c : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    reFormL2Operator h𝔤 (unitFormCurrentWith (P.levelUnitData n m j hj 1)
        ((P.levelUnitData n m j hj 1).pair.stepH1 h𝔤 (P.levelUnitData n m j hj 1).J)
        (valForm1L2 h𝔤 _ c)) =
      P.levelCurrentTermOne n m j hj c := by
  refine LinearMap.ext fun B ↦ ext_inner_right ℝ fun B' ↦ ?_
  have hm : 2 ≤ (P.chainScales n m).cellNum (j + 1) :=
    Nat.le_of_succ_le ((P.chainScales n m).three_le_cellNum_succ (Nat.succ_le_succ hj))
  have hS := valForm1L2_unitSecondOrderL2_one (m := (P.chainScales n m).cellNum (j + 1)) h𝔤
    P.isLogRadius (P.chainScales n m).odd_L hm B B'
  have hH := P.stepH1_levelUnitData_one_embed_valForm1L2 (m := m) hj
    (unitSecondOrderL2 P.r (P.chainScales n m).L 1 h𝔤 B B')
  rw [hS] at hH
  rw [inner_reFormL2Operator_apply, inner_levelCurrentTermOne, unitFormCurrentWith_apply,
    P.config_levelUnitData_one, levelUnitData_sets, coarse_levelSets]
  refine (congrArg (fun F ↦ (ConcretePairing.pairForm1
    (aC (P.levelUnitData n m j hj 1).S) F (valForm1L2 h𝔤 _ c)).re)
    hH).trans ?_
  have ha : aC (P.levelUnitData n m j hj 1).S = ((P.chainScales n m).spacing 0 : ℂ) :=
    congrArg Complex.ofReal (P.a0_levelSeq n m j hj)
  rw [ConcretePairing.pairForm1_apply, ha, pair1_valForm1L2, real_inner_smul_left]
  norm_cast
  ring

end WilsonLoop.ZeroCouplingSetting

end CoreLean
