module

public import CoreLean.WilsonLoop.Core.CurrentDeterminant
public import CoreLean.WilsonLoop.Core.LandauBlochNormalisation
public import CoreLean.WilsonLoop.Core.LevelBlockFormSymbol
public import CoreLean.WilsonLoop.Core.LevelPlainSetting
public import CoreLean.WilsonLoop.Core.LevelStepBlockOperator
public import CoreLean.WilsonLoop.Core.LevelStepLie
public import CoreLean.WilsonLoop.Core.LevelUnitGaugeAverage
public import CoreLean.WilsonLoop.Core.MeanDomain
public import CoreLean.WilsonLoop.Core.ReFormL2OperatorLinear
public import CoreLean.WilsonLoop.Core.TorusUnitDataLatticeSymm
public import CoreLean.WilsonLoop.Core.UnitGaugeFixingMap
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.AdjointIsometry
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.UnitsNearOne

/-!
# The top representation of the step on the whole torus

Supplement `S-lem:top-representation` writes the form of the step `j + 1` at the current `0`
through the form `Δ_j` of the level:

`⟨B', Δ^{(k)}(U, 0) B'⟩ = ⟨B', Δ_k B'⟩ + 𝐆^{(2)}(B')`

(`S-prop:current-terms`(b)), so that on the star bonds, through the parametrisation `𝒫 = C` of the
constraint, `Γ^{(j)}(U, 0) = 𝒫ᵀ (L^{2j} B̃(U) + Aᵀ A) 𝒫`, with `B̃(U) = (Q̃ Δ_𝖺(U)ᴰ Q̃ᵀ)ᴰ - L^{-2j}`
the block operator of the level (`levelBlockOperator`), whose blocks on the cosets `𝒪 ≠ ℤp` are the
forms `Δ_{j,O}`, and `A` the axial gauge fixing (`levelAxialGaugeFixing`).  This file proves the
identity on the whole torus, at every configuration where

* the average of the data of the level is real (`IsRealUnitAverage`), so that `Γ = Cᵀ M C` with
  `M` the operator of the real part of the form
  (`UnitFormData.starGammaOf_eq_adjoint_comp_of_isSymm`);
* the transports of the blocks preserve `𝔤` (`UnitTransportsPreserveLie`), so that the operator of
  `𝐆^{(2)}` is the Gram operator of the gauge-fixing map (`reFormL2Operator_unitGaugeForm`);
* the block operator `(Q G₁(U, 0) Q^*)^♯ - 𝖺` of the step is `a₀⁻² B̃(U)` on the bonds of the layer,

(`stepGamma_zero_levelUnitData_eq`), and near `B = 0` at the fields `U(B)` of the window, where the
three hold (`eventually_stepGamma_zero_levelUnitData_windowConfig`).  The first term of the form is
`L^{2j}` times `B̃(U)` read on the unit lattice (`reFormL2Operator_unitFormBlockWith_levelUnitData`,
with `B̃(U)` symmetric, `isSymmetric_levelBlockOperator`), the second vanishes at the current `0`
(`reFormL2Operator_unitFormSumWith_zero`), and the Gram operator of the gauge-fixing map of the unit
lattice is that of the axial gauge fixing of the level, the reading of the gauge parameters on
`T^{(j)}` and the axial extension being isometries
(`adjoint_levelAxialGaugeFixing_comp_levelAxialGaugeFixing`).

The transports of the blocks preserve `𝔤` at the configurations with values in `G` near `1`
(`eventually_unitTransportsPreserveLie_nhds_one`), and the configurations of the data of the levels
at `U(B)` tend to `1` as `B → 0`
(`eventually_unitTransportsPreserveLie_levelUnitData_windowConfig`).

## Main statements

* `eventually_unitTransportsPreserveLie_nhds_one`: the transports of the blocks of a configuration
  with values in `G` near `1` preserve `𝔤`.
* `ZeroCouplingSetting.reFormL2Operator_stepUnitForm_zero_levelUnitData`: the operator of the
  real part of `Δ^{(k)}(U, 0)` is `U⁻¹ (L^{2j} B̃(U) + Aᵀ A) U`.
* `ZeroCouplingSetting.stepGamma_zero_levelUnitData_eq`: **the top representation on the whole
  torus**, `Γ^{(j)}(U, 0) = 𝒫ᵀ (L^{2j} B̃(U) + Aᵀ A) 𝒫`.
* `ZeroCouplingSetting.eventually_stepGamma_zero_levelUnitData_windowConfig`: the same near `B = 0`
  at `U(B)`.

## References

* Supplement `S-lem:top-representation`, `S-prop:current-terms`(b), `S-eq:step-form`.
* Core `def:unit-form`, `eq:unit-form`, `eq:unit-gauge-fixing`, `def:unit-average`(iii).
-/

@[expose] public section

open Filter Finset
open scoped Topology RealInnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup _root_.CoreLean.GaugeGroup.LieSpace RelativeAverage BlockPaths

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### Transports near the trivial field -/

/-- **The transports of a configuration with values in `G` near `1` preserve `𝔤`** (Core
`def:unit-form`(i), `eq:unit-gauge-fixing`): for a closed gauge group `G`, every configuration `V`
of the unit lattice near `1` with values in `G` has transports of the blocks of every set `ys` which
preserve `𝔤`.  At `V = 1` the quotients `V(Γ_i) V(Γ_0)⁻¹` of the paths of the blocks are `1`; they
are finitely many continuous functions of `V` (`RelativeAverage.continuous_quotG`), and near `1`
they lie within the radius of `exists_unitTransportsPreserveLie`. -/
theorem eventually_unitTransportsPreserveLie_nhds_one [NeZero N] {G : GaugeGroup N}
    (hGc : IsClosed G.mats) (L : ℕ) {m : ℕ} [NeZero (L * m)] (ys : Finset (Site m)) :
    ∀ᶠ V in 𝓝 (1 : Config N (L * m)), LatticeKappa.IsGField G V →
      UnitTransportsPreserveLie G L V ys := by
  obtain ⟨r, hr, h⟩ := exists_unitTransportsPreserveLie (G := G) hGc
  have hq (y : Site m) (x : Pts (L / 2)) (i : Fin (nG (L / 2) x)) :
      ∀ᶠ V in 𝓝 (1 : Config N (L * m)),
        ‖((quotG V (scaleSite L y) (L / 2) x i : Matˣ) : Mat) - 1‖ < r :=
    (continuous_quotG _ _ x i).continuousAt.eventually_norm_units_val_sub_one_lt
      (by simp [quotG, holG]) hr
  filter_upwards [(eventually_all_finset ys).2 fun y _ ↦
    (eventually_all_finset (blockPtsNonCentre L)).2 fun x _ ↦ eventually_all.2 (hq y x)]
    with V hV hGV
  exact h V ys hGV fun y hy x hx i ↦ hV y hy x hx i

/-! ### Isometries and Gram operators -/

/-- `Cᵀ (e⁻¹ X e) C = (e C)ᵀ X (e C)` for a linear isometric equivalence `e`.  Stated on abstract
spaces, where `LinearEquiv.conj` unfolds at once. -/
private theorem adjoint_comp_conj_symm_comp {W E F : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (e : E ≃ₗᵢ[ℝ] F) (X : Module.End ℝ F)
    (C : W →ₗ[ℝ] E) :
    C.adjoint ∘ₗ e.symm.toLinearEquiv.conj X ∘ₗ C =
      (e.toLinearEquiv.toLinearMap ∘ₗ C).adjoint ∘ₗ X ∘ₗ e.toLinearEquiv.toLinearMap ∘ₗ C := by
  rw [LinearMap.adjoint_comp, LinearIsometryEquiv.adjoint_toLinearMap_eq_symm]
  rfl

/-- `e⁻¹ ((Γ e⁻¹)ᵀ (Γ e⁻¹)) e = Γᵀ Γ` for a linear isometric equivalence `e`.  Stated on abstract
spaces, where `LinearEquiv.conj` unfolds at once. -/
private theorem conj_symm_adjoint_comp_symm_comp {E F W : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (e : E ≃ₗᵢ[ℝ] F) (Γ : E →ₗ[ℝ] W) :
    e.symm.toLinearEquiv.conj
        ((Γ ∘ₗ e.symm.toLinearEquiv.toLinearMap).adjoint ∘ₗ Γ ∘ₗ e.symm.toLinearEquiv.toLinearMap) =
      Γ.adjoint ∘ₗ Γ := by
  refine LinearMap.ext fun f ↦ ?_
  rw [LinearMap.adjoint_comp, LinearIsometryEquiv.adjoint_toLinearMap_eq_symm]
  simp [LinearEquiv.conj_apply_apply]

/-- A linear isometric equivalence carries symmetric operators to symmetric operators.  Stated on
abstract spaces, where `LinearEquiv.conj` unfolds at once. -/
private theorem IsSymmetric.conj_symm {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F)
    {X : Module.End ℝ F} (hX : X.IsSymmetric) : (e.symm.toLinearEquiv.conj X).IsSymmetric :=
  (LinearMap.isSymmetric_linearIsometryEquiv_conj_iff X e.symm).2 hX

namespace ZeroCouplingSetting

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n m j : ℕ} (hj : j ≤ n)

/-- The Lie input of the compact group. -/
local notation "hG" => G.lieInput_of_compactSpace

/-! ### The Gram operator of the axial gauge fixing -/

/-- **The Gram operator of the axial gauge fixing is that of the gauge-fixing map of the level**,
`Aᵀ A = A_Vᵀ A_V` (Supplement `S-prop:current-terms`(b), the axial slice): the axial extension
of the values on the pairs `(y, x)` (`axialExtendL2`, `norm_axialExtendL2`) and the reading of the
gauge parameters of the unit lattice on `T^{(j)}` (`levelUnitL2`) are isometries
(`LinearIsometry.adjoint_comp_self_comp`). -/
theorem adjoint_levelAxialGaugeFixing_comp_levelAxialGaugeFixing
    (U : Config N (P.chainScales n m).size) :
    (P.levelAxialGaugeFixing n m j hj U).adjoint ∘ₗ P.levelAxialGaugeFixing n m j hj U =
      (P.levelGaugeFixingMap hj U).adjoint ∘ₗ P.levelGaugeFixingMap hj U := by
  let e : LieSpace.L2 hG (↥(univ : Finset (Site ((P.chainScales n m).cellNum (j + 1)))) ×
        ↥(blockPtsNonCentre (P.chainScales n m).L)) →ₗᵢ[ℝ]
      LieSpace.L2 hG (Site ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1))) :=
    ⟨axialExtendL2 hG (P.chainScales n m).L univ, norm_axialExtendL2 hG (P.chainScales n m).odd_L⟩
  rw [levelAxialGaugeFixing, (P.levelUnitL2 n m j hj).adjoint_comp_self_comp]
  exact e.adjoint_comp_self_comp _

/-! ### The top representation on the whole torus -/

variable {P hj} {U : Config N (P.chainScales n m).size}

/-- **The operator of the form of the step at the current `0` on `T^{(j)}`** (Supplement
`S-lem:top-representation`, `S-prop:current-terms`(b): "`⟨B', Δ^{(k)}(U, 0) B'⟩ = ⟨B', Δ_k B'⟩ +
𝐆^{(2)}(B')`"; Core `eq:unit-form`, `eq:unit-gauge-fixing`): where the transports of the blocks of
the unit lattice of the level preserve `𝔤` and the block operator `(Q G₁(U, 0) Q^*)^♯ - 𝖺` of the
step is `a₀⁻²` times the block operator `B̃(U)` of the level on the bonds of the layer, the operator
of the real part of `Δ^{(k)}(U, 0)` (`stepUnitForm` at `0`) is `U⁻¹ (L^{2j} B̃(U) + A_Vᵀ A_V) U`,
with `U` the reading of the unit lattice on `T^{(j)}` (`levelUnitForm1L2`) and `A_V` the
gauge-fixing map of the level (`levelGaugeFixingMap`).

At the current `0` the current term of the form vanishes
(`reFormL2Operator_unitFormSumWith_zero`); the first term is
`reFormL2Operator_unitFormBlockWith_levelUnitData` with `B̃(U)` symmetric
(`isSymmetric_levelBlockOperator`), the gauge-fixing form is the Gram operator of the gauge-fixing
map (`reFormL2Operator_unitGaugeForm`, all the sites of the block lattice by
`gaugeSites_torusUnitData`), and the sum is symmetric, so that it is the operator of the
symmetrisation `Δ^{(k)}(U, 0)` (`reFormL2Operator_unitFormWith_of_isSymmetric`). -/
theorem reFormL2Operator_stepUnitForm_zero_levelUnitData
    (hV : UnitTransportsPreserveLie G (P.chainScales n m).L (P.levelUnitData n m j hj U).config
      univ)
    (hT : compressL2 hG ((PairConcrete.blockOperatorOf hG (P.levelSeq n m j hj)
        (P.levelUnitData n m j hj U).pair
        ((P.levelUnitData n m j hj U).pair.stepG1 hG 0)).restrictScalars ℝ) =
      ((P.isFull_levelSeq n m j hj).lbondL2 hG).symm.toLinearEquiv.conj
        (((P.chainScales n m).spacing 0 ^ 2)⁻¹ • P.levelBlockOperator n m j U)) :
    reFormL2Operator hG (stepUnitForm hG (P.levelUnitData n m j hj U) 0) =
      (P.levelUnitForm1L2 n m j hj).symm.toLinearEquiv.conj
        ((L : ℝ) ^ (2 * j) • P.levelBlockOperator n m j U +
          (P.levelGaugeFixingMap hj U).adjoint ∘ₗ P.levelGaugeFixingMap hj U) := by
  have hs : (P.levelUnitData n m j hj U).gaugeSites = univ := gaugeSites_torusUnitData ..
  have hsum : reFormL2Operator hG (unitFormSumWith (P.levelUnitData n m j hj U)
      (PairConcrete.blockOperatorOf hG (P.levelSeq n m j hj) (P.levelUnitData n m j hj U).pair
        ((P.levelUnitData n m j hj U).pair.stepG1 hG 0))
      ((P.levelUnitData n m j hj U).pair.stepH1 hG (P.levelUnitData n m j hj U).J) 0) =
      (P.levelUnitForm1L2 n m j hj).symm.toLinearEquiv.conj
        ((L : ℝ) ^ (2 * j) • P.levelBlockOperator n m j U +
          (P.levelGaugeFixingMap hj U).adjoint ∘ₗ P.levelGaugeFixingMap hj U) := by
    refine (reFormL2Operator_unitFormSumWith_zero hG _ _ _).trans ?_
    rw [map_add, map_smul]
    congr 1
    · have hb := P.reFormL2Operator_unitFormBlockWith_levelUnitData n m j hj U hT
      rwa [(P.isSymmetric_levelBlockOperator n m j U).adjoint_eq] at hb
    · rw [hs, reFormL2Operator_unitGaugeForm hG hV, levelGaugeFixingMap,
        conj_symm_adjoint_comp_symm_comp]
  refine (reFormL2Operator_unitFormWith_of_isSymmetric hG _ _ _ _ ?_).trans hsum
  exact (congrArg LinearMap.IsSymmetric hsum).mpr (IsSymmetric.conj_symm _
    (((P.isSymmetric_levelBlockOperator n m j U).smul (conj_trivial _)).add
      (LinearMap.isSymmetric_adjoint_comp_self _)))

/-- **The top representation on the whole torus** (Supplement `S-lem:top-representation`,
`S-prop:current-terms`(b); Core `def:unit-average`(iii)): where the average of the data of the level
is real, the transports of its blocks preserve `𝔤` and the block operator of the step is `a₀⁻²`
times that of the level, the operator `Γ^{(j)}(U, 0) = Cᵀ Δ^{(k)}(U, 0) C` of the form of the step
at the current `0` on the star bonds (`UnitFormData.stepGamma`) is

`Γ^{(j)}(U, 0) = 𝒫ᵀ (L^{2j} B̃(U) + Aᵀ A) 𝒫`,

with `𝒫 = U C` the parametrisation of the plain constraint (`levelPlainParametrisation`), `B̃(U)`
the block operator of the level (`levelBlockOperator`) and `A` the axial gauge fixing
(`levelAxialGaugeFixing`).  The average being real, `Γ = Cᵀ M C` with `M` the operator of the real
part of the symmetric form (`UnitFormData.starGammaOf_eq_adjoint_comp_of_isSymm`), which is
`U⁻¹ (L^{2j} B̃(U) + A_Vᵀ A_V) U` (`reFormL2Operator_stepUnitForm_zero_levelUnitData`), and
`A_Vᵀ A_V = Aᵀ A` (`adjoint_levelAxialGaugeFixing_comp_levelAxialGaugeFixing`). -/
theorem stepGamma_zero_levelUnitData_eq
    (hR : IsRealUnitAverage G (P.levelUnitData n m j hj U).r (P.chainScales n m).L
      (P.levelUnitData n m j hj U).config (P.levelUnitData n m j hj U).sets.coarse)
    (hV : UnitTransportsPreserveLie G (P.chainScales n m).L (P.levelUnitData n m j hj U).config
      univ)
    (hT : compressL2 hG ((PairConcrete.blockOperatorOf hG (P.levelSeq n m j hj)
        (P.levelUnitData n m j hj U).pair
        ((P.levelUnitData n m j hj U).pair.stepG1 hG 0)).restrictScalars ℝ) =
      ((P.isFull_levelSeq n m j hj).lbondL2 hG).symm.toLinearEquiv.conj
        (((P.chainScales n m).spacing 0 ^ 2)⁻¹ • P.levelBlockOperator n m j U)) :
    (P.levelUnitData n m j hj U).stepGamma hG 0 =
      (P.levelPlainParametrisation n m j hj U).adjoint ∘ₗ
        ((L : ℝ) ^ (2 * j) • P.levelBlockOperator n m j U +
          (P.levelAxialGaugeFixing n m j hj U).adjoint ∘ₗ P.levelAxialGaugeFixing n m j hj U) ∘ₗ
        P.levelPlainParametrisation n m j hj U := by
  rw [UnitFormData.stepGamma, UnitFormData.starGammaOf_eq_adjoint_comp_of_isSymm hG _
      (isSymm_stepUnitForm hG _ 0) hR, reFormL2Operator_stepUnitForm_zero_levelUnitData hV hT,
    adjoint_levelAxialGaugeFixing_comp_levelAxialGaugeFixing]
  exact adjoint_comp_conj_symm_comp (P.levelUnitForm1L2 n m j hj) _ _

end ZeroCouplingSetting

/-! ### Near `B = 0` -/

open ZeroCouplingSetting

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- **The transports of the blocks of the levels preserve `𝔤` near `B = 0`** (Core
`def:unit-form`(i), `eq:unit-gauge-fixing`; Supplement `S-prop:current-terms`(b)): in the regime,
on every torus of the chain, for every label `q` of `T^{(n+1)}` and the fields `U(B)` of the
window with `B` near `0` (`windowConfig`), the transports of all the blocks of the unit lattice of
every level `j ≤ n` preserve `𝔤` at the configuration `V^{(j)} = M^j(U(B))` of its data.  The
configurations have their values in `G` (`eventually_isBlockRegular_levelUnitData_windowConfig`)
and tend to `1` as `B → 0` (`eventually_tendsto_Mpow_chainLandauConfig`), near which the
transports preserve `𝔤` (`eventually_unitTransportsPreserveLie_nhds_one`). -/
theorem eventually_unitTransportsPreserveLie_levelUnitData_windowConfig
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), ∀ᶠ B in 𝓝 0, ∀ j (hj : j ≤ n),
          UnitTransportsPreserveLie G (P.chainScales n m).L
            (P.levelUnitData n m j hj (P.windowConfig n m q B)).config univ := by
  filter_upwards [eventually_isBlockRegular_levelUnitData_windowConfig,
    eventually_tendsto_Mpow_chainLandauConfig] with P hreg hM n m q
  have hw := tendsto_planeWaveAverage_nhds_zero (LieSpace G.lieInput_of_compactSpace) q
  have hj (j : Fin (n + 1)) : ∀ᶠ B in 𝓝 0, LatticeKappa.IsGField G
      (P.levelUnitData n m j j.is_le (P.windowConfig n m q B)).config →
      UnitTransportsPreserveLie G (P.chainScales n m).L
        (P.levelUnitData n m j j.is_le (P.windowConfig n m q B)).config univ := by
    have ht : Tendsto (fun B ↦ (P.levelUnitData n m j j.is_le (P.windowConfig n m q B)).config)
        (𝓝 0) (𝓝 1) :=
      ((Config.continuous_cast (P.levelSize_eq_L_mul_cellNum n m j j.is_le)).tendsto' 1 1
        (Config.cast_one _)).comp ((hM n m j (by omega)).comp hw)
    exact ht.eventually (eventually_unitTransportsPreserveLie_nhds_one G.isClosed_mats _ univ)
  filter_upwards [hreg n m q, eventually_all.2 hj] with B hB hT j hj
  exact hT ⟨j, Nat.lt_succ_of_le hj⟩ (hB j hj).isGField

/-- **The top representation on the whole torus near `B = 0`** (Supplement
`S-lem:top-representation`, `S-prop:current-terms`(b)): in the regime, on every torus of the chain,
at every level `j ≤ n` and every label `q` of `T^{(n+1)}`, near `B = 0` at `U = U(B)`
(`windowConfig`), `Γ^{(j)}(U, 0) = 𝒫ᵀ (L^{2j} B̃(U) + Aᵀ A) 𝒫` (`stepGamma_zero_levelUnitData_eq`):
the average of the data of the level is real
(`eventually_isRealRegime_levelUnitData_chainLandauConfig`), the transports of its blocks preserve
`𝔤` (`eventually_unitTransportsPreserveLie_levelUnitData_windowConfig`), and the block operator of
the step is `a₀⁻²` times that of the level
(`eventually_compressL2_blockOperatorOf_stepG1_zero_windowConfig`). -/
theorem eventually_stepGamma_zero_levelUnitData_windowConfig [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ j (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1))), ∀ᶠ B in 𝓝 0,
          (P.levelUnitData n m j hj (P.windowConfig n m q B)).stepGamma
              G.lieInput_of_compactSpace 0 =
            (P.levelPlainParametrisation n m j hj (P.windowConfig n m q B)).adjoint ∘ₗ
              ((L : ℝ) ^ (2 * j) • P.levelBlockOperator n m j (P.windowConfig n m q B) +
                (P.levelAxialGaugeFixing n m j hj (P.windowConfig n m q B)).adjoint ∘ₗ
                  P.levelAxialGaugeFixing n m j hj (P.windowConfig n m q B)) ∘ₗ
              P.levelPlainParametrisation n m j hj (P.windowConfig n m q B) := by
  filter_upwards [eventually_isRealRegime_levelUnitData_chainLandauConfig,
    eventually_unitTransportsPreserveLie_levelUnitData_windowConfig,
    eventually_compressL2_blockOperatorOf_stepG1_zero_windowConfig] with P hR hV hT n m j hj q
  filter_upwards [(tendsto_planeWaveAverage_nhds_zero _ q).eventually
      (hR n m ⟨j, Nat.lt_succ_of_le hj⟩), hV n m q, hT n m j hj q] with B hRB hVB hTB
  exact stepGamma_zero_levelUnitData_eq hRB.isRealUnitAverage (hVB j hj) hTB

end CoreLean.WilsonLoop
