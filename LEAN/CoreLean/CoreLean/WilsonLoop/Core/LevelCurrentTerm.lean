module

public import CoreLean.WilsonLoop.Core.LevelBlockFormVertices
public import CoreLean.WilsonLoop.Core.LevelG1Minimiser
public import CoreLean.WilsonLoop.Core.LevelUnitSecondOrderVertices

/-!
# The current term of the form of a step on the `𝔤`-valued forms

The second term of the form of the unit lattice of a level (Core `eq:unit-form`) is
`⟨H₁ h C̃^{(2)}(B, B'), 𝐉⟩`, at the pair `(V, 𝐉(V))` of the old sequence and at the average
`V̄ = M^j(V)`.  Its real part on the `𝔤`-valued `1`-forms of the level is the form of the operator
`a₀⁴ a_j⁻¹ S(V̄, H₁ᵀ 𝐉)ᵀ`, where `S(V̄, w)` is the pairing of `h C̃^{(2)}(V̄)` with a field `w` on
the bonds of the level and `H₁` is the constrained minimiser `levelG1MinimiserAt`.  The operator is
defined for any configuration `V`, any linear map `H` in place of `H₁` and any current `c`.

## Main definitions

* `ZeroCouplingSetting.levelLayerIsometry`: the bonds of the layer read on the unit lattice.
* `ZeroCouplingSetting.levelCurrentTermAt`: the operator `a₀⁴ a_j⁻¹ S(V̄, Hᵀ c)ᵀ`.

## Main statements

* `ZeroCouplingSetting.reFormL2Operator_unitFormCurrentWith_levelUnitDataAt`: the operator of
  `⟨H₁ h C̃^{(2)}(B, B'), c⟩` at a configuration `V`, for any `H₁` which is real on the `𝔤`-valued
  functions and any `𝔤`-valued current `c`.
* `ZeroCouplingSetting.H1_levelUnitDataAt_valL2`: `H₁` of the pair on the `𝔤`-valued functions.
* `ZeroCouplingSetting.reFormL2Operator_unitFormCurrentWith_H1`: the operator of the current term
  at `H₁` of the pair, in a free current; `levelReFormOperatorAt_unitFormCurrent`: at its own
  current.
* `ZeroCouplingSetting.eventually_levelReFormOperatorAt_unitFormCurrent`: **the operator of the
  current term near the trivial configuration**, in the regime.

## References

Core `def:unit-form`, `eq:unit-form`, `def:landau-operators`(iv), `thm:landau-operators`(iv).
Supplement `S-prop:current-terms`(b), (d).
-/

@[expose] public section

open Filter
open scoped Topology RealInnerProductSpace LinearMap.ModuleTopology

noncomputable section

namespace CoreLean

open CompressedInverse ConcretePairing GaugeGroup GaugeGroup.LieSpace Lattices MultiscaleAverages
  PairConcrete SequenceIndex SequenceAverages SequenceOperators WalkLocal WilsonLoop

/-- **The real part of the current term in a `𝔤`-valued current** (Core `eq:unit-form`): the pairing
of the current with the projection onto the `𝔤`-valued forms. -/
theorem WilsonLoop.re_unitFormCurrentWith_valForm1L2 {N L m : ℕ} [NeZero N] [NeZero (L * m)]
    {G : GaugeGroup N} (hG : G.LieInput) (d : UnitFormData N L m)
    (H₁ : (LBond d.S → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] Form1 N (SequenceAverages.N0 d.S))
    (c : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 d.S))) {a : ℝ}
    (ha : aC d.S = (a : ℂ)) (B B' : Form1 N (L * m)) :
    (unitFormCurrentWith d H₁ (valForm1L2 hG _ c) B B').re =
      a ^ 4 * ⟪c, projForm1L2 hG _ (H₁ (d.embed
        (unitH d.r L d.config d.sets.coarse (unitC2Bilin d.r L d.config B B'))))⟫ := by
  rw [unitFormCurrentWith_apply, ha, pairForm1_symm]
  exact re_pairForm1_valForm1L2_proj hG a c _

/-- **`H₁` reads only the projection of a function onto `𝔤^c`** (Core
`def:landau-operators`(iv)). -/
theorem PairConcrete.apply_piFun_of_eq_H1 {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
    {hG : G.LieInput} {d : PairConcrete.Data S N}
    {T : (LBond S → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] Form1 N (SequenceAverages.N0 S)}
    (h : T = H1 S hG d) (C : LBond S → Matrix (Fin N) (Fin N) ℂ) :
    T (piFun hG (LBond S) C) = T C := by
  rw [h]
  simp only [H1, Hop, LinearMap.comp_apply, cinv_P (piFun_idem hG (LBond _))]

namespace WilsonLoop.ZeroCouplingSetting

open scoped TowerAction LevelAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n m j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace

variable (n m j) in
/-- **The operator of the current term `⟨H h C̃^{(2)}(B, B'), c⟩`** of Core `eq:unit-form` at the
configuration `V`, for a linear map `H` from the fields on the bonds of the level to the fine
`1`-forms and a current `c`: the transpose of the pairing of `h C̃^{(2)}(M^j(V))` with the field
`Hᵀ c` (`inner_levelCurrentTermAt`).  The factor `a₀⁴ a_j⁻¹` comes from the pairing of the fine
forms and from the embedding of the forms of the unit lattice in the layer. -/
def levelCurrentTermAt (hj : j ≤ n) (V : Config N (P.levelSize n m 0))
    (H : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)))
    (c : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j))) :=
  ((P.chainScales n m).spacing 0 ^ 4 * ((P.chainScales n m).spacing j)⁻¹) •
    LinearMap.adjoint ((P.levelUnitSecondOrderAt n m j hj V).pairingOperator (H.adjoint c))

/-- The form of the current term. -/
theorem inner_levelCurrentTermAt (hj : j ≤ n) (V : Config N (P.levelSize n m 0))
    (H : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)))
    (c : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)))
    (B B' : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j))) :
    ⟪P.levelCurrentTermAt n m j hj V H c B, B'⟫ =
      (P.chainScales n m).spacing 0 ^ 4 * ((P.chainScales n m).spacing j)⁻¹ *
        ⟪H (P.levelUnitSecondOrderAt n m j hj V B B'), c⟫ := by
  rw [levelCurrentTermAt, LinearMap.smul_apply, real_inner_smul_left,
    LinearMap.adjoint_inner_left, real_inner_comm, LinearMap.inner_pairingOperator_left,
    LinearMap.adjoint_inner_left, real_inner_comm]

variable (n m j) in
/-- The bonds of the layer of the old sequence of a level, read as those of the unit lattice of the
level. -/
def levelLayerIsometry (hj : j ≤ n) :
    LieSpace.L2 G.lieInput_of_compactSpace (LBond (P.levelSeq n m j hj)) ≃ₗᵢ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j)) :=
  ((P.isFull_levelSeq n m j hj).lbondL2 h𝔤).trans (P.levelUnitForm1L2 n m j hj).symm

/-- The projection of the embedding of a form of the unit lattice of a level in the layer is
`a_j⁻¹` times the projection of the form (Core `def:unit-form`). -/
theorem levelLayerIsometry_projL2_embed (hj : j ≤ n) (V : Config N (P.levelSize n m 0))
    (A : Form1 N (P.levelFineSize n m j)) :
    P.levelLayerIsometry n m j hj (projL2 h𝔤 _ ((P.levelUnitDataAt n m j hj V).embed A)) =
      ((P.chainScales n m).spacing j)⁻¹ • projForm1L2 h𝔤 _ A := by
  have h := (P.isFull_levelSeq n m j hj).projL2_layerEmbed
    (P.levelSize_eq_L_mul_cellNum n m j hj) h𝔤 A
  rw [P.sp_levelSeq n m j hj] at h
  refine (congrArg (P.levelLayerIsometry n m j hj) h).trans ?_
  rw [map_smul]
  exact congrArg _ ((P.levelLayerIsometry n m j hj).apply_symm_apply (projForm1L2 h𝔤 _ A))

/-- A linear map `H₁` from the functions on the bonds of the layer to the fine `1`-forms which is
`H` on the `𝔤`-valued functions and reads only the projection onto `𝔤^c` is `H` after the
projections onto the `𝔤`-valued functions. -/
theorem projForm1L2_apply_eq_levelLayerIsometry (hj : j ≤ n)
    {H₁ : (LBond (P.levelSeq n m j hj) → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ]
      Form1 N (SequenceAverages.N0 (P.levelSeq n m j hj))}
    {H : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))}
    (hH : ∀ B, H₁ (valL2 h𝔤 _ B) = valForm1L2 h𝔤 _ (H (P.levelLayerIsometry n m j hj B)))
    (hπ : ∀ C, H₁ (piFun h𝔤 _ C) = H₁ C)
    (C : LBond (P.levelSeq n m j hj) → Matrix (Fin N) (Fin N) ℂ) :
    projForm1L2 h𝔤 _ (H₁ C) = H (P.levelLayerIsometry n m j hj (projL2 h𝔤 _ C)) :=
  projL2_apply_of_valL2
    (H := H ∘ₗ (P.levelLayerIsometry n m j hj).toLinearEquiv.toLinearMap)
    (T := (LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4) (Site _)).symm.toLinearMap ∘ₗ H₁)
    (fun B ↦ congrArg (LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4) (Site _)).symm (hH B))
    (fun C ↦ congrArg (LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4) (Site _)).symm (hπ C))
    C

/-- **The operator of the current term `⟨H₁ h C̃^{(2)}(B, B'), c⟩`** of Core `eq:unit-form`, at any
configuration `V` and in a free `𝔤`-valued current `c`, for a linear map `H₁` which is real on the
`𝔤`-valued functions and reads only the projection onto `𝔤^c`.  The second-order part
`h C̃^{(2)}(M^j(V))` need not be real. -/
theorem reFormL2Operator_unitFormCurrentWith_levelUnitDataAt (hj : j ≤ n)
    (V : Config N (P.levelSize n m 0))
    {H₁ : (LBond (P.levelSeq n m j hj) → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ]
      Form1 N (SequenceAverages.N0 (P.levelSeq n m j hj))}
    {H : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))}
    (hH : ∀ B, H₁ (valL2 h𝔤 _ B) = valForm1L2 h𝔤 _ (H (P.levelLayerIsometry n m j hj B)))
    (hπ : ∀ C, H₁ (piFun h𝔤 _ C) = H₁ C)
    (c : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    reFormL2Operator h𝔤 (unitFormCurrentWith (P.levelUnitDataAt n m j hj V) H₁
        (valForm1L2 h𝔤 _ c)) = P.levelCurrentTermAt n m j hj V H c := by
  refine LinearMap.ext fun B ↦ ext_inner_right ℝ fun B' ↦ ?_
  rw [inner_reFormL2Operator_apply, inner_levelCurrentTermAt]
  refine (re_unitFormCurrentWith_valForm1L2 h𝔤 (P.levelUnitDataAt n m j hj V) H₁ c
    (congrArg Complex.ofReal (P.a0_levelSeq n m j hj)) _ _).trans ?_
  rw [mul_assoc]
  refine congrArg _ ?_
  have h (A : Form1 N (P.levelFineSize n m j)) :
      projForm1L2 h𝔤 _ (H₁ ((P.levelUnitDataAt n m j hj V).embed A)) =
        ((P.chainScales n m).spacing j)⁻¹ • H (projForm1L2 h𝔤 _ A) :=
    (P.projForm1L2_apply_eq_levelLayerIsometry hj hH hπ _).trans
      ((congrArg H (P.levelLayerIsometry_projL2_embed hj V A)).trans (map_smul _ _ _))
  rw [P.levelUnitSecondOrderAt_apply, real_inner_comm, ← real_inner_smul_right]
  exact congrArg (fun x ↦ ⟪c, x⟫) (h _)

/-- **The operator `H₁` of the pair of a level on the `𝔤`-valued functions** (Core
`def:landau-operators`(iv)) is `levelG1MinimiserAt`, the bonds of the layer read on the unit
lattice of the level. -/
theorem H1_levelUnitDataAt_valL2 (hj : j ≤ n) {V : Config N (P.levelSize n m 0)}
    (ha : (P.levelUnitDataAt n m j hj V).pair.AgreesWithHolomorphic)
    (hr : RetainedLandauRealAt (S := P.levelSeq n m j hj) h𝔤 Set.univ
      (P.levelUnitDataAt n m j hj V).pair.U (P.levelUnitDataAt n m j hj V).pair.J)
    (hK : (P.levelUnitDataAt n m j hj V).pair.LandauInvertible (S := P.levelSeq n m j hj) h𝔤)
    (B : LieSpace.L2 G.lieInput_of_compactSpace (LBond (P.levelSeq n m j hj))) :
    H1 (P.levelSeq n m j hj) h𝔤 (P.levelUnitDataAt n m j hj V).pair (valL2 h𝔤 _ B) =
      valForm1L2 h𝔤 _ (P.levelG1MinimiserAt n m j hj V (P.levelLayerIsometry n m j hj B)) := by
  have h := (P.isFull_levelSeq n m j hj).Hop_valL2 ha hr hK.isUnit_G1
    (Data.cinv_G1_mem_retainedRealForms ha rfl rfl hr) B
  rw [← P.levelG1InverseAt_eq_compressForm1L2 hj V] at h
  refine Eq.trans h ?_
  exact congrArg (valForm1L2 h𝔤 _) (LinearMap.congr_fun
    (LinearMap.constrainedMinimiser_isometry_comp (P.levelG1InverseAt n m j hj V) _
      (P.levelLayerIsometry n m j hj)) B).symm

/-- **The operator of the current term `⟨H₁ h C̃^{(2)}(B, B'), c⟩` at the minimiser `H₁` of the
pair** (Core `eq:unit-form`, `def:landau-operators`(iv)): at a configuration `V` where the operators
of the pair `(V, 𝐉(V))` are real and exist, in a free `𝔤`-valued current `c`, it is
`levelCurrentTermAt` at `H₁(V)`.  These are the least hypotheses; at the configurations of
`IsRealLevelConfig` this is `IsRealLevelConfig.reFormL2Operator_unitFormCurrentWith_stepH1`. -/
theorem reFormL2Operator_unitFormCurrentWith_H1 (hj : j ≤ n) {V : Config N (P.levelSize n m 0)}
    (ha : (P.levelUnitDataAt n m j hj V).pair.AgreesWithHolomorphic)
    (hr : RetainedLandauRealAt (S := P.levelSeq n m j hj) h𝔤 Set.univ
      (P.levelUnitDataAt n m j hj V).pair.U (P.levelUnitDataAt n m j hj V).pair.J)
    (hK : (P.levelUnitDataAt n m j hj V).pair.LandauInvertible (S := P.levelSeq n m j hj) h𝔤)
    (c : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    reFormL2Operator h𝔤 (unitFormCurrentWith (P.levelUnitDataAt n m j hj V)
        (H1 (P.levelSeq n m j hj) h𝔤 (P.levelUnitDataAt n m j hj V).pair) (valForm1L2 h𝔤 _ c)) =
      P.levelCurrentTermAt n m j hj V (P.levelG1MinimiserAt n m j hj V) c :=
  P.reFormL2Operator_unitFormCurrentWith_levelUnitDataAt hj V
    (P.H1_levelUnitDataAt_valL2 hj ha hr hK) (PairConcrete.apply_piFun_of_eq_H1 rfl) c

/-- **The operator of the current term of the form of a step at its own current** (Core
`eq:unit-form`): at a configuration `V` with values in `G` where the operators of the pair
`(V, 𝐉(V))` are real and exist, it is `levelCurrentTermAt` at `H₁(V)` and `𝐉(V)`
(`reFormL2Operator_unitFormCurrentWith_H1`). -/
theorem levelReFormOperatorAt_unitFormCurrent (hj : j ≤ n) {V : Config N (P.levelSize n m 0)}
    (hV : LatticeKappa.IsGField G V)
    (ha : (P.levelUnitDataAt n m j hj V).pair.AgreesWithHolomorphic)
    (hr : RetainedLandauRealAt (S := P.levelSeq n m j hj) h𝔤 Set.univ
      (P.levelUnitDataAt n m j hj V).pair.U (P.levelUnitDataAt n m j hj V).pair.J)
    (hK : (P.levelUnitDataAt n m j hj V).pair.LandauInvertible (S := P.levelSeq n m j hj) h𝔤) :
    P.levelReFormOperatorAt (unitFormCurrent h𝔤) n m j hj V =
      P.levelCurrentTermAt n m j hj V (P.levelG1MinimiserAt n m j hj V)
        (P.levelCurrentAt n m V) := by
  have hJ : valForm1L2 h𝔤 _ (P.levelCurrentAt n m V) = (P.levelUnitDataAt n m j hj V).J :=
    (valForm1L2_projForm1L2_of_mem (current_mem_lie_of_isGField h𝔤 (by simp) hV)).trans
      (P.levelUnitDataAt_pair_J n m j hj V).symm
  rw [levelReFormOperatorAt_def, unitFormCurrent_eq_unitFormCurrentWith, ← hJ]
  exact P.reFormL2Operator_unitFormCurrentWith_H1 hj ha hr hK _

/-- **The operator of the current term near the trivial configuration** (Core `eq:unit-form`,
`thm:landau-operators`(iv)): in the regime, at the configurations `exp(iz)` for `z` near `0`, on
every torus of the chain. -/
theorem eventually_levelReFormOperatorAt_unitFormCurrent [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m j : ℕ, ∀ hj : j ≤ n, ∀ᶠ z in 𝓝 0,
      let V := (expField h𝔤 1 z).toConfig
      P.levelReFormOperatorAt (unitFormCurrent h𝔤) n m j hj V =
        P.levelCurrentTermAt n m j hj V (P.levelG1MinimiserAt n m j hj V)
          (P.levelCurrentAt n m V) := by
  filter_upwards [eventually_retainedLandauRealAt_levelUnitDataAt_expField] with P h n m j hj
  filter_upwards [h n m j hj, P.eventually_landauInvertible_levelUnitData_of_tendsto n m j hj
    (P.tendsto_cast_toConfig_expField n m)] with z hz hK
  exact P.levelReFormOperatorAt_unitFormCurrent hj (GField.isGField_toConfig _) hz.1 hz.2 hK

end WilsonLoop.ZeroCouplingSetting

end CoreLean
