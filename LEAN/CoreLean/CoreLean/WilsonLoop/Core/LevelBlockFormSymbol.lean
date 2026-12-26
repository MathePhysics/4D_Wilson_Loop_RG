module

public import CoreLean.WilsonLoop.Core.FibreSymbolSubtype
public import CoreLean.WilsonLoop.Core.FullSeqReFormOperator
public import CoreLean.WilsonLoop.Core.LevelBlockOperatorSymbol
public import CoreLean.WilsonLoop.Core.LevelCoordinateCharts
public import CoreLean.WilsonLoop.Core.LevelDeltaAOnePositive
public import CoreLean.WilsonLoop.Core.LevelFormOperators
public import CoreLean.WilsonLoop.Core.LevelOperatorsChainOne

/-!
# The symbol of the first term of the form of a level at `U = 1`

The first term `⟨B, ((Q G_1 Q^*)⁻¹ - 𝖺) B'⟩` of the form of the unit lattice of the level `j`
(Core `eq:unit-form`, `UnitFormData.unitFormBlock`) has at `U = 1` the operator
`M_block(1) = L^{2j} U⁻¹ B̃ U` on the `𝔤`-valued `ℓ²` `1`-forms of the unit lattice
(`levelReFormOperatorAt_unitFormBlock_one`), with `B̃ = (Q̃ Δ_𝖺(1)⁻¹ Q̃ᵀ)⁻¹ - L^{-2j}` the block
operator of the level in the units of the levels (`levelBlockOperatorOne`) and `U` the reading of
the unit lattice as `T^{(j)}` (`levelUnitForm1L2`).  On the full old sequence of the level the
pairing of the layers is `a_j⁴` times the scalar product, the embedding of the unit lattice is
`a_j⁻¹ U` (`Lattices.SeqDom.IsFull.inner_reFormL2Operator_compl₁₂_layerEmbed`), and
`(Q G_1 Q^*)⁻¹ - 𝖺` is `a₀⁻² B̃`
(`compressL2_blockOperator_levelUnitData_one_eq_levelBlockOperatorOne`); the factor is
`a_j² a₀⁻² = L^{2j}` (`chainScales_spacing_sq`), and `B̃` is symmetric
(`isSymmetric_levelBlockOperatorOne`).

The chart of the bonds of the unit lattice is the chart of the bonds of `T^{(j)}` read along the
equality of the sizes (`levelBondChart_eq_map_towerBondChart`), and `U` is that reading, so the
fibres of `M_block(1)` are `L^{2j}` times those of `B̃` (`hasFibreSymbol_map_iff`,
`RealForm.piLp_extend_conj_piLpCongrLeft`): its symbol is continuous and periodic with that of `B̃`
(`exists_hasFibreSymbol_levelBlockOperatorOne`).

The identity holds at every configuration for every operator `T` of the bonds of the layer which
is `a₀⁻²` times an operator `K` of the `1`-forms of `T^{(j)}`: the operator of `⟨B, T B'⟩` is
`L^{2j} U⁻¹ Kᵀ U` (`reFormL2Operator_unitFormBlockWith_levelUnitData`); `M_block(1)` is its
instance at `U = 1`.

## Main statements

* `ZeroCouplingSetting.reFormL2Operator_unitFormBlockWith_levelUnitData`: the operator of
  `⟨B, T B'⟩` is `L^{2j} U⁻¹ Kᵀ U` where `T` is `a₀⁻² K` on the bonds of the layer.
* `ZeroCouplingSetting.levelReFormOperatorAt_unitFormBlock_one`: `M_block(1) = L^{2j} U⁻¹ B̃ U`;
  `ZeroCouplingSetting.isSymmetric_levelReFormOperatorAt_unitFormBlock_one`: it is symmetric.
* `ZeroCouplingSetting.exists_hasFibreSymbol_extend_levelReFormOperatorAt_unitFormBlock_one`: the
  fibres of `M_block(1)` on the cells of `T^{(n+1)}` have a continuous periodic symbol along the
  chain.

## References

* Core `def:unit-form`, `eq:unit-form`; Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols`
  ("Symbols").
-/

@[expose] public section

open Filter AddAction

open scoped RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup _root_.CoreLean.GaugeGroup.LieSpace

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- The real form `PiLp 2 (D → 𝔤)` of the `𝔤^c`-valued functions on a cell `D`. -/
local notation "cellForm" D =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

/-- The complexified Lie algebra `𝔤^c`, the values of the complex fields. -/
local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace

namespace ZeroCouplingSetting

open scoped LevelAction TowerAction LinearMap.ModuleTopology

variable (P : ZeroCouplingSetting G L)

/-- The change of units of the bonds of a layer: for a linear isometric equivalence `e` and
`a ≠ 0`, `c a ⟪e⁻¹ x, e⁻¹ (a⁻¹ K) e e⁻¹ y⟫ = c ⟪x, K y⟫`.  Stated on abstract spaces, where
`LinearEquiv.conj` unfolds at once. -/
private theorem mul_inner_conj_inv_smul {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F)
    (K : Module.End ℝ F) (c : ℝ) {a : ℝ} (ha : a ≠ 0) (x y : F) :
    c * a * ⟪e.symm x, e.symm.toLinearEquiv.conj (a⁻¹ • K) (e.symm y)⟫ = c * ⟪x, K y⟫ := by
  simp only [LinearEquiv.conj_apply_apply, LinearIsometryEquiv.coe_toLinearEquiv,
    LinearIsometryEquiv.toLinearEquiv_symm, LinearEquiv.symm_symm, LinearMap.smul_apply,
    map_smul, LinearIsometryEquiv.apply_symm_apply, real_inner_smul_right]
  field_simp
  exact congrArg _ (e.symm.inner_map_map _ _)

/-- The matrix elements of `c e⁻¹ Kᵀ e` for a linear isometric equivalence `e`:
`⟪c e⁻¹ Kᵀ e f, f'⟫ = c ⟪e f, K (e f')⟫`.  Stated on abstract spaces, where `LinearEquiv.conj`
unfolds at once. -/
private theorem inner_smul_conj_adjoint {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (K : Module.End ℝ F) (c : ℝ) (f f' : E) :
    ⟪(c • e.symm.toLinearEquiv.conj K.adjoint) f, f'⟫ = c * ⟪e f, K (e f')⟫ := by
  rw [LinearMap.smul_apply, real_inner_smul_left]
  change c * ⟪e.symm (K.adjoint (e f)), f'⟫ = _
  rw [← e.inner_map_map, e.apply_symm_apply, LinearMap.adjoint_inner_left]

/-- **The operator of the first term of the form of a level, for an operator `T`** (Core
`eq:unit-form`, `def:unit-form`(ii)): if `T` acts on the functions on the bonds of the layer of the
level `j` as `a₀⁻²` times an operator `K` of the `1`-forms of `T^{(j)}`, read on the bonds of the
layer (`lbondL2`), then the operator of the real part of the form `(B, B') ↦ ⟨B, T B'⟩` of the
unit lattice of the data of the level at any configuration `U` (`unitFormBlockWith`)
is `L^{2j} U⁻¹ Kᵀ U`, with `U` the reading of the unit lattice as `T^{(j)}` (`levelUnitForm1L2`).

On the full old sequence of the level the pairing of the layers is `a_j⁴` times the scalar product
and the embedding of the unit lattice is `a_j⁻¹ U`
(`Lattices.SeqDom.IsFull.inner_reFormL2Operator_compl₁₂_layerEmbed`), and
`a_j² a₀⁻² = L^{2j}` (`chainScales_spacing_sq`).  At `U = 1`, with `T` the block operator of the
pair and `K` the symmetric `levelBlockOperatorOne`, this is
`levelReFormOperatorAt_unitFormBlock_one`. -/
theorem reFormL2Operator_unitFormBlockWith_levelUnitData (n m j : ℕ) (hj : j ≤ n)
    (U : Config N (P.chainScales n m).size)
    {T : Module.End ℂ (SequenceIndex.LBond (P.levelSeq n m j hj) → Matrix (Fin N) (Fin N) ℂ)}
    {K : Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace
      (Fin 4 × Site (P.levelSize n m j)))}
    (hT : compressL2 G.lieInput_of_compactSpace (T.restrictScalars ℝ) =
      ((P.isFull_levelSeq n m j hj).lbondL2 G.lieInput_of_compactSpace).symm.toLinearEquiv.conj
        (((P.chainScales n m).spacing 0 ^ 2)⁻¹ • K)) :
    reFormL2Operator G.lieInput_of_compactSpace
        (unitFormBlockWith (P.levelUnitData n m j hj U) T) =
      ((L : ℝ) ^ (2 * j)) • (P.levelUnitForm1L2 n m j hj).symm.toLinearEquiv.conj K.adjoint := by
  refine LinearMap.ext fun f ↦ ext_inner_right ℝ fun f' ↦ ?_
  refine ((P.isFull_levelSeq n m j hj).inner_reFormL2Operator_compl₁₂_layerEmbed
    G.lieInput_of_compactSpace (P.levelSize_eq_L_mul_cellNum n m j hj) T f f').trans ?_
  rw [hT, P.sp_levelSeq n m j hj, P.chainScales_spacing_sq n m j]
  exact (mul_inner_conj_inv_smul _ _ _ (pow_ne_zero 2 ((P.chainScales n m).spacing_pos 0).ne') _
    _).trans (inner_smul_conj_adjoint (P.levelUnitForm1L2 n m j hj) _ _ f f').symm

/-- **`M_block(1) = L^{2j} U⁻¹ B̃ U`** (Core `eq:unit-form` at `U = 1`): the operator of the real
part of the first term `⟨B, ((Q G_1 Q^*)⁻¹ - 𝖺) B'⟩` of the form of the level `j` at the trivial
configuration is `L^{2j}` times the block operator `B̃ = (Q̃ Δ_𝖺(1)⁻¹ Q̃ᵀ)⁻¹ - L^{-2j}` of the level
in the units of the levels (`levelBlockOperatorOne`), read on the unit lattice
(`levelUnitForm1L2`): `(Q G_1 Q^*)⁻¹ - 𝖺` is `a₀⁻² B̃`
(`compressL2_blockOperator_levelUnitData_one_eq_levelBlockOperatorOne`) and `B̃` is symmetric
(`isSymmetric_levelBlockOperatorOne`), so that `reFormL2Operator_unitFormBlockWith_levelUnitData`
applies. -/
theorem levelReFormOperatorAt_unitFormBlock_one (n m j : ℕ) (hj : j ≤ n) :
    P.levelReFormOperatorAt (unitFormBlock G.lieInput_of_compactSpace) n m j hj 1 =
      ((L : ℝ) ^ (2 * j)) •
        (P.levelUnitForm1L2 n m j hj).symm.toLinearEquiv.conj (P.levelBlockOperatorOne n m j) := by
  rw [levelReFormOperatorAt_def, levelUnitDataAt, Config.cast_one,
    unitFormBlock_eq_unitFormBlockWith,
    ← (P.isSymmetric_levelBlockOperatorOne (by omega)).adjoint_eq]
  exact P.reFormL2Operator_unitFormBlockWith_levelUnitData n m j hj 1
    (P.compressL2_blockOperator_levelUnitData_one_eq_levelBlockOperatorOne n m j hj)

/-- **`M_block(1)` is symmetric**: it is `L^{2j} U⁻¹ B̃ U` with `B̃` symmetric
(`levelReFormOperatorAt_unitFormBlock_one`, `isSymmetric_levelBlockOperatorOne`). -/
theorem isSymmetric_levelReFormOperatorAt_unitFormBlock_one (n m j : ℕ) (hj : j ≤ n) :
    LinearMap.IsSymmetric
      (P.levelReFormOperatorAt (unitFormBlock G.lieInput_of_compactSpace) n m j hj 1) := by
  -- `LinearMap.isSymmetric_linearIsometryEquiv_conj_iff` times out (at `whnf`) when applied
  -- directly to the concrete spaces of the level; on abstract spaces `LinearEquiv.conj` unfolds
  -- to its composite at once
  have key {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
      [InnerProductSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) {K : Module.End ℝ F} (hK : K.IsSymmetric) :
      (e.symm.toLinearEquiv.conj K).IsSymmetric :=
    (LinearMap.isSymmetric_linearIsometryEquiv_conj_iff K e.symm).2 hK
  rw [P.levelReFormOperatorAt_unitFormBlock_one n m j hj]
  exact .smul (conj_trivial _)
    (key (P.levelUnitForm1L2 n m j hj) (P.isSymmetric_levelBlockOperatorOne (by omega)))

/-- **The fibres of `M_block(1)` have a continuous symbol along the chain** (Supplement
`S-sec:symbols`, "Symbols"; Core `eq:unit-form`): for every step `n + 1` and level `j ≤ n`, the
fibres on the cells of `T^{(n+1)}` (`levelBondChart`) of the complex extension of the operator of
the first term of the form of the level at `U = 1` are on the tori of the chain of large side a
function of the momentum alone, continuous and periodic: `L^{2j}` times the symbol of the block
operator `B̃` of the level (`levelReFormOperatorAt_unitFormBlock_one`,
`exists_hasFibreSymbol_levelBlockOperatorOne`), the chart of the bonds being that of `T^{(j)}` read
along the equality of the sizes (`levelBondChart_eq_map_towerBondChart`). -/
theorem exists_hasFibreSymbol_extend_levelReFormOperatorAt_unitFormBlock_one (n j : ℕ)
    (hj : j ≤ n) :
    ∃ g : EuclideanSpace ℝ (Fin 4) →
        Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ),
      Continuous g ∧ MomentumPeriodic g ∧
      HasFibreSymbol atTop (fun m ↦ P.levelBondChart n m j hj) (fun m ↦ P.levelBondChart n m j hj)
        (fun m ↦ (cellForm (Fin 4 × Site (P.levelFineSize n m j))).extend
          (P.levelReFormOperatorAt (unitFormBlock G.lieInput_of_compactSpace) n m j hj 1)) g := by
  obtain ⟨g, hg, hgp, -, hs⟩ := P.exists_hasFibreSymbol_levelBlockOperatorOne n j hj
  refine ⟨fun p ↦ ((L : ℂ) ^ (2 * j)) • g p, hg.const_smul ((L : ℂ) ^ (2 * j)), hgp.comp _, ?_⟩
  rw [show (fun m ↦ P.levelBondChart n m j hj) = _ from
    funext fun m ↦ P.levelBondChart_eq_map_towerBondChart n m j hj, hasFibreSymbol_map_iff]
  have key (m : ℕ) :
      LinearMap.funLeft ℂ 𝔤ᶜ (Site.bondCastEquiv (P.levelSize_eq_L_mul_cellNum n m j hj)) ∘ₗ
      (cellForm (Fin 4 × Site (P.levelFineSize n m j))).extend
        (P.levelReFormOperatorAt (unitFormBlock G.lieInput_of_compactSpace) n m j hj 1) ∘ₗ
      LinearMap.funLeft ℂ 𝔤ᶜ (Site.bondCastEquiv (P.levelSize_eq_L_mul_cellNum n m j hj)).symm =
        ((L : ℂ) ^ (2 * j)) • (cellForm (Fin 4 × Site (P.levelSize n m j))).extend
          (P.levelBlockOperatorOne n m j) := by
    rw [levelReFormOperatorAt_unitFormBlock_one, RealForm.extend_smul]
    simp only [levelUnitForm1L2, castForm1L2, LinearIsometryEquiv.piLpCongrLeft_symm,
      RealForm.piLp_extend_conj_piLpCongrLeft, LinearMap.comp_smul, LinearMap.smul_comp,
      ← LinearMap.comp_assoc, ← LinearMap.funLeft_comp]
    simp only [LinearMap.comp_assoc, ← LinearMap.funLeft_comp, Site.bondCastEquiv_symm,
      ← Equiv.coe_trans, Site.bondCastEquiv_trans, Site.bondCastEquiv_rfl, Equiv.coe_refl]
    push_cast
    rfl
  simp only [key]
  exact hs.smul _

end ZeroCouplingSetting

end CoreLean.WilsonLoop
